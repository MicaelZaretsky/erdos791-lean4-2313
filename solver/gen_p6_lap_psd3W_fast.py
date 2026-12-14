import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import json
import sys
import time
from fractions import Fraction
from math import ceil, gcd
import numpy as np
from scipy.optimize import linprog
from scipy import sparse

if hasattr(sys.stdout, "reconfigure"):
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_p6_lap_psd3W_certs as base

t0 = time.time()


def verify_lean_env_boxes(env_data):
    """Exact mirror of Lean 4.24.0 EnvAnchorWit using 13! polyC/polyS and 12! polyE."""
    D_box = 10**6
    D_E = base.D_E
    D_tay = 6227020800
    D_etay = 479001600
    polyC = [6227020800, 0, -3113510400, 0, 259459200, 0, -8648640, 0, 154440, 0, -1716, 0, 13]
    polyS = [0, 6227020800, 0, -1037836800, 0, 51891840, 0, -1235520, 0, 17160, 0, -156, 0, 1]
    polyE = [479001600, -479001600, 239500800, -79833600, 19958400, -3991680, 665280, -95040, 11880, -1320, 132, -12, 1]

    e0_num = env_data["e0_E_num"]
    aE_num = env_data["aE_num"]
    bE_num = env_data["bE_num"]
    B_up_num = env_data["B_up_num"]
    K_grid = env_data["K_grid"]

    def ediv(a, b):
        return a // b

    def pEvalBox(xN, xD, p):
        if not p:
            return (0, 0)
        lo, hi = pEvalBox(xN, xD, p[1:])
        return (p[0] + ediv(xN * lo, xD), p[0] + ediv(xN * hi + xD - 1, xD))

    def scBox(Ds, b):
        return (ediv(b[0] * D_box, Ds), ediv(b[1] * D_box + Ds - 1, Ds))

    def bAdd(a, b): return (a[0] + b[0], a[1] + b[1])
    def bSub(a, b): return (a[0] - b[1], a[1] - b[0])
    def bMul(a, b):
        ps = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
        return (ediv(min(ps), D_box), ediv(max(ps) + D_box - 1, D_box))
    def bScE(cf, a):
        ps = (cf*a[0], cf*a[1])
        return (ediv(min(ps), D_E), ediv(max(ps) + D_E - 1, D_E))
    def bQMul(x, y):
        return (bSub(bMul(x[0], y[0]), bMul(x[1], y[1])), bAdd(bMul(x[0], y[1]), bMul(x[1], y[0])))
    def bFuncE(z1):
        z2 = bQMul(z1, z1)
        z3 = bQMul(z1, z2)
        z4 = bQMul(z1, z3)
        e0b = (e0_num * 100, e0_num * 100)
        t1 = bAdd(bScE(aE_num[0], z1[0]), bScE(bE_num[0], z1[1]))
        t2 = bAdd(bScE(aE_num[1], z2[0]), bScE(bE_num[1], z2[1]))
        t3 = bAdd(bScE(aE_num[2], z3[0]), bScE(bE_num[2], z3[1]))
        t4 = bAdd(bScE(aE_num[3], z4[0]), bScE(bE_num[3], z4[1]))
        return bAdd(bAdd(e0b, bAdd(t1, t2)), bAdd(t3, t4))

    w6B = (scBox(base.D6_NUM, (base.C6_NUM, base.C6_NUM)), scBox(base.D6_NUM, (base.S6_NUM, base.S6_NUM)))
    ebB = scBox(base.E_BASE_DEN, (base.E_BASE_NUM, base.E_BASE_NUM))
    thresh = D_box - ediv((B_up_num + 100) + K_grid - 1, K_grid) - 40
    max_g1 = -10**18
    max_g2 = -10**18
    for j in range(K_grid):
        cB = scBox(D_tay, pEvalBox(j * base.ALPHA6_NUM, K_grid * 1000000, polyC))
        sB = scBox(D_tay, pEvalBox(j * base.ALPHA6_NUM, K_grid * 1000000, polyS))
        eB = scBox(D_etay, pEvalBox(j * 1, K_grid * 2, polyE))
        wzB = bQMul(w6B, (cB, sB))
        fe1 = bFuncE((cB, sB))
        fe2 = bFuncE(wzB)
        ebE = bMul(ebB, eB)
        g1 = bMul(eB, fe1)
        g2 = bMul(ebE, fe2)
        max_g1 = max(max_g1, g1[1])
        max_g2 = max(max_g2, g2[1])
        assert g1[1] <= thresh and g2[1] <= thresh, f"Box fail at j={j}: g1={g1[1]}, g2={g2[1]} > {thresh}"
    print(f"[LEAN ENV BOX PASS] K_grid={K_grid}, thresh={thresh}, max_g1={max_g1}, max_g2={max_g2} (margin={thresh - max(max_g1, max_g2)})", flush=True)


def make_psd3W_solver_fast(R, RW, env_data):
    """
    Accelerated sparse HiGHS + universal cross-leaf warm-start cut-pool solver for
    Laplace(1/2) + 3x3 Sylvester PSD Q_r + W(x).
    Every eigenvector cut v^T Q_r v >= 0 is mathematically cone-independent, so active
    cuts from prior leaves warm-start subsequent leaves in 5-15 iterations instead of 70+!
    """
    sigma = -float(base.LAM_FR)
    thetas = np.arange(1, R + 1) / float(base.P_GLOBAL)
    I0 = float(np.real(base.I_hat_z(sigma)))
    I_vals = np.array([base.I_hat_z(sigma + 2j * np.pi * th) for th in thetas])
    I_abs, I_re, I_im = np.abs(I_vals), np.real(I_vals), np.imag(I_vals)

    grids = {}
    for tag, (nu, nt, nx, ng) in [("coarse", (181, 361, 181, 36)), ("fine", (361, 721, 361, 64))]:
        ug = np.linspace(0.0, 1.0, nu)
        Cu = np.cos(2.0 * np.pi * np.outer(ug, thetas))
        tmax = (6.0 / np.pi) * np.arctan(7.0 / 4.0)
        tg = np.linspace(0.0, tmax, nt)
        thg = (np.pi / 3.0) * tg
        Eg = np.full_like(thg, env_data["e0_E_num"] / base.D_E)
        for k in range(1, base.DEG_E + 1):
            Eg += (env_data["aE_num"][k - 1] / base.D_E) * np.cos(k * thg) + (env_data["bE_num"][k - 1] / base.D_E) * np.sin(k * thg)
        Ct = np.cos(np.outer(thg, np.arange(1, R + 1)))
        St = np.sin(np.outer(thg, np.arange(1, R + 1)))
        xmax = (6.0 / np.pi) * np.arctan(7.0 / 12.0)
        xg = np.linspace(0.0, xmax, nx)
        Cx = np.cos(2.0 * np.pi * np.outer(xg, thetas[:RW]))
        Sx = np.sin(2.0 * np.pi * np.outer(xg, thetas[:RW]))
        ph = 2.0 * np.pi * np.arange(ng) / ng
        sc = 2.0 * np.cos(np.pi / ng)
        grids[tag] = (nu, nt, nx, ng, Cu, Eg, Ct, St, Cx, Sx, np.cos(ph), np.sin(ph), sc)

    # Persistent universal cut vectors per harmonic ri: list of (v0, v1, v2)
    base_cut_vecs = [[] for _ in range(RW)]
    for ri in range(RW):
        for a in np.linspace(0, np.pi, 18, endpoint=False):
            base_cut_vecs[ri].append((0.0, float(np.cos(a)), float(np.sin(a))))
        for s1 in (-1.0, 1.0):
            base_cut_vecs[ri].append((1.0, s1, 0.0))
            base_cut_vecs[ri].append((1.0, 0.0, s1))
            base_cut_vecs[ri].append((1.0, 0.7 * s1, 0.7 * s1))
            base_cut_vecs[ri].append((1.0, 0.7 * s1, -0.7 * s1))

    warm_cut_vecs = [[] for _ in range(RW)]
    MAX_WARM_PER_R = 40

    def build_cuts_sparse(cut_list, nv, i_s, i_p, i_q, i_wm, i_u, i_v):
        n_c = len(cut_list)
        rows = np.empty(6 * n_c, dtype=np.int32)
        cols = np.empty(6 * n_c, dtype=np.int32)
        vals = np.empty(6 * n_c, dtype=np.float64)
        for k, (ri, v0, v1, v2) in enumerate(cut_list):
            o = 6 * k
            rows[o : o + 6] = k
            cols[o] = i_s + ri
            cols[o + 1] = i_p + ri
            cols[o + 2] = i_q + ri
            cols[o + 3] = i_wm + ri
            cols[o + 4] = i_u + ri
            cols[o + 5] = i_v + ri
            vals[o] = -v0 * v0
            vals[o + 1] = -v0 * v1
            vals[o + 2] = -v0 * v2
            vals[o + 3] = -2.0 * (v1 * v1 + v2 * v2)
            vals[o + 4] = -(v2 * v2 - v1 * v1)
            vals[o + 5] = 2.0 * v1 * v2
        return sparse.csc_matrix((vals, (rows, cols)), shape=(n_c, nv))

    def solve(cones, fine=True, eig_tol=-2e-7, max_cuts1=80, max_cuts2=30):
        cl = sorted(cones.keys())
        C_cnt = len(cl)
        i_w0, i_M, i_W = 0, 1, 2
        i_wp, i_wm, i_u, i_v = 3, 3 + R, 3 + 2 * R, 3 + 3 * R
        i_s, i_p, i_q = 3 + 4 * R, 3 + 4 * R + RW, 3 + 4 * R + 2 * RW
        i_a, i_b = i_q + RW, i_q + RW + C_cnt
        nv = i_b + C_cnt

        c = np.zeros(nv)
        c[i_M] = 1.0
        A_eq = np.zeros((1, nv))
        A_eq[0, i_w0] = -I0
        A_eq[0, i_W] = -I0
        A_eq[0, i_s : i_s + RW] = -I0
        A_eq[0, i_M] = 1.0
        for r in range(1, R + 1):
            if r not in cones:
                A_eq[0, i_wp + r - 1] = -2.0 * I_abs[r - 1]
        A_eq[0, i_u : i_u + R] = I_re
        A_eq[0, i_v : i_v + R] = I_im
        for i, r in enumerate(cl):
            A_eq[0, i_a + i] = -I_re[r - 1]
            A_eq[0, i_b + i] = -I_im[r - 1]
        A_eq_sp = sparse.csc_matrix(A_eq)

        def make_base_sp(tag):
            nu, nt, nx, ng, Cu, Eg, Ct, St, Cx, Sx, cph, sph, sc = grids[tag]
            A1 = np.zeros((nu, nv))
            A1[:, i_w0] = -1.0
            A1[:, i_wp : i_wp + R] = -2.0 * Cu
            A1[:, i_wm : i_wm + R] = 2.0 * Cu
            A2 = np.zeros((nt, nv))
            A2[:, i_w0] = 1.0
            A2[:, i_W] = 1.0
            A2[:, i_s : i_s + RW] = 1.0
            A2[:, i_M] = -Eg
            for r in range(1, R + 1):
                if r not in cones:
                    A2[:, i_wp + r - 1] = 2.0
            A2[:, i_u : i_u + R] = -Ct
            A2[:, i_v : i_v + R] = -St
            for i, r in enumerate(cl):
                A2[:, i_a + i] = Ct[:, r - 1]
                A2[:, i_b + i] = St[:, r - 1]
            Aw0 = np.zeros((1, nv))
            Aw0[0, i_w0] = -1.0
            Aw0[0, i_W] = -1.0
            Aw0[0, i_s : i_s + RW] = -1.0
            A3 = np.zeros((nx, nv))
            A3[:, i_W] = -1.0
            A3[:, i_p : i_p + RW] = Cx
            A3[:, i_q : i_q + RW] = Sx
            blocks = [sparse.csc_matrix(A1), sparse.csc_matrix(A2), sparse.csc_matrix(Aw0), sparse.csc_matrix(A3)]
            if R > RW:
                n_ad = (R - RW) * ng
                r_idx = np.repeat(np.arange(n_ad, dtype=np.int32), 3)
                c_idx = np.empty(3 * n_ad, dtype=np.int32)
                v_arr = np.empty(3 * n_ad, dtype=np.float64)
                for k in range(R - RW):
                    ri = RW + k
                    base_k = 3 * k * ng
                    c_idx[base_k : base_k + 3 * ng : 3] = i_wm + ri
                    c_idx[base_k + 1 : base_k + 3 * ng : 3] = i_u + ri
                    c_idx[base_k + 2 : base_k + 3 * ng : 3] = i_v + ri
                    v_arr[base_k : base_k + 3 * ng : 3] = -sc
                    v_arr[base_k + 1 : base_k + 3 * ng : 3] = cph
                    v_arr[base_k + 2 : base_k + 3 * ng : 3] = sph
                blocks.append(sparse.csc_matrix((v_arr, (r_idx, c_idx)), shape=(n_ad, nv)))
            if C_cnt > 0:
                A4 = np.zeros((2 * C_cnt, nv))
                for i, r in enumerate(cl):
                    (x1, y1, d1), (x2, y2, d2) = cones[r]
                    A4[2 * i, i_wp + r - 1] = 2.0
                    A4[2 * i, i_a + i] = -x1 / d1
                    A4[2 * i, i_b + i] = -y1 / d1
                    A4[2 * i + 1, i_wp + r - 1] = 2.0
                    A4[2 * i + 1, i_a + i] = -x2 / d2
                    A4[2 * i + 1, i_b + i] = -y2 / d2
                blocks.append(sparse.csc_matrix(A4))
            return sparse.vstack(blocks, format="csc")

        cut_list = []
        for ri in range(RW):
            for v in base_cut_vecs[ri]:
                cut_list.append((ri, v[0], v[1], v[2]))
            for v in warm_cut_vecs[ri]:
                cut_list.append((ri, v[0], v[1], v[2]))

        bounds = [(None, None), (0.0, None), (None, None)]
        bounds += [(0.0, None)] * (2 * R) + [(None, None)] * (2 * R)
        bounds += [(0.0, 50.0)] * RW + [(-50.0, 50.0)] * (2 * RW) + [(None, None)] * (2 * C_cnt)

        # Stage 1: coarse grid
        base1 = make_base_sp("coarse")
        tol1 = max(eig_tol, -1e-6) if not fine else eig_tol
        min_eig = -1.0
        n_base1 = base1.shape[0]
        iters1 = 0
        for it in range(max_cuts1):
            iters1 = it + 1
            A_cuts = build_cuts_sparse(cut_list, nv, i_s, i_p, i_q, i_wm, i_u, i_v)
            A_all = sparse.vstack([base1, A_cuts], format="csc")
            res = linprog(c, A_ub=A_all, b_ub=np.zeros(A_all.shape[0]), A_eq=A_eq_sp, b_eq=np.array([1.0]),
                          bounds=bounds, method="highs", options={"time_limit": 20.0})
            assert res.status == 0, f"PSD3W Stage-1 LP failed: {res.status}"
            x = res.x
            added = 0
            min_eig = 1e9
            for ri in range(RW):
                Qr = np.array([[x[i_s + ri], 0.5 * x[i_p + ri], 0.5 * x[i_q + ri]],
                               [0.5 * x[i_p + ri], 2 * x[i_wm + ri] - x[i_u + ri], -x[i_v + ri]],
                               [0.5 * x[i_q + ri], -x[i_v + ri], 2 * x[i_wm + ri] + x[i_u + ri]]])
                ev, evec = np.linalg.eigh(Qr)
                if ev[0] < min_eig:
                    min_eig = float(ev[0])
                if ev[0] < tol1:
                    v0, v1, v2 = float(evec[0, 0]), float(evec[1, 0]), float(evec[2, 0])
                    cut_list.append((ri, v0, v1, v2))
                    added += 1
                    if ev[1] < tol1:
                        u0, u1, u2 = float(evec[0, 1]), float(evec[1, 1]), float(evec[2, 1])
                        cut_list.append((ri, u0, u1, u2))
                        added += 1
            if added == 0:
                break

        # Save tight/binding cuts from Stage 1 into universal warm pool!
        A_cuts = build_cuts_sparse(cut_list, nv, i_s, i_p, i_q, i_wm, i_u, i_v)
        slacks = -(A_cuts @ x)
        tight_by_r = [[] for _ in range(RW)]
        for idx_c, (ri, v0, v1, v2) in enumerate(cut_list):
            if slacks[idx_c] < 1e-4:
                tight_by_r[ri].append((slacks[idx_c], (v0, v1, v2)))
        for ri in range(RW):
            if tight_by_r[ri]:
                tight_by_r[ri].sort(key=lambda t: t[0])
                existing = warm_cut_vecs[ri]
                for _, vec in tight_by_r[ri][:12]:
                    # Deduplicate by dot product
                    if all(abs(vec[0]*e[0] + vec[1]*e[1] + vec[2]*e[2]) < 0.9995 for e in existing):
                        existing.append(vec)
                if len(existing) > MAX_WARM_PER_R:
                    warm_cut_vecs[ri] = existing[-MAX_WARM_PER_R:]

        if not fine:
            return res.x, res.fun / 2.0, min_eig

        # Prune very loose non-base cuts before fine stage
        n_init = sum(len(base_cut_vecs[ri]) for ri in range(RW))
        pruned_cuts = []
        for idx_c, item in enumerate(cut_list):
            if idx_c < n_init or slacks[idx_c] < 5e-3:
                pruned_cuts.append(item)
        cut_list = pruned_cuts

        # Stage 2: fine grid with warm cuts!
        base2 = make_base_sp("fine")
        for _ in range(max_cuts2):
            A_cuts = build_cuts_sparse(cut_list, nv, i_s, i_p, i_q, i_wm, i_u, i_v)
            A_all = sparse.vstack([base2, A_cuts], format="csc")
            res = linprog(c, A_ub=A_all, b_ub=np.zeros(A_all.shape[0]), A_eq=A_eq_sp, b_eq=np.array([1.0]),
                          bounds=bounds, method="highs", options={"time_limit": 25.0})
            assert res.status == 0, f"PSD3W Stage-2 LP failed: {res.status}"
            x = res.x
            added = 0
            min_eig = 1e9
            for ri in range(RW):
                Qr = np.array([[x[i_s + ri], 0.5 * x[i_p + ri], 0.5 * x[i_q + ri]],
                               [0.5 * x[i_p + ri], 2 * x[i_wm + ri] - x[i_u + ri], -x[i_v + ri]],
                               [0.5 * x[i_q + ri], -x[i_v + ri], 2 * x[i_wm + ri] + x[i_u + ri]]])
                ev, evec = np.linalg.eigh(Qr)
                if ev[0] < min_eig:
                    min_eig = float(ev[0])
                if ev[0] < eig_tol:
                    v0, v1, v2 = float(evec[0, 0]), float(evec[1, 0]), float(evec[2, 0])
                    cut_list.append((ri, v0, v1, v2))
                    added += 1
                    if ev[1] < eig_tol:
                        u0, u1, u2 = float(evec[0, 1]), float(evec[1, 1]), float(evec[2, 1])
                        cut_list.append((ri, u0, u1, u2))
                        added += 1
            if added == 0:
                break
        return res.x, res.fun / 2.0, min_eig

    return solve


def grow_tree_plain_fast(R, max_leaves, env_data, split_order=(6, 12, 18, 24, 9, 15), time_budget=90.0):
    """Grow cone tree rapidly via plain Laplace LP (<20s for 64L), avoiding Trap K completely!"""
    eval_plain = base.make_plain_lap_solver(R, env_data, n_u=161, n_t=321, n_gon=32)
    root = base.Node({}, eval_plain({}))
    tg = time.time()
    while (time.time() - tg) < time_budget:
        leaves = base.get_leaves(root)
        leaves.sort(key=lambda nd: -nd.C_val)
        worst = leaves[0]
        if len(leaves) >= max_leaves:
            break
        cands = []
        for r in sorted(worst.cones.keys()):
            e1, e2 = worst.cones[r]
            try:
                mid = base.nearest_pyth_mid(e1, e2, bias=0.5)
            except AssertionError:
                continue
            c1 = dict(worst.cones); c1[r] = (e1, mid)
            c2 = dict(worst.cones); c2[r] = (mid, e2)
            cands.append(("bisect", r, mid, [c1, c2]))
        if len(leaves) + 3 <= max_leaves:
            for r in split_order:
                if r <= R and r not in worst.cones:
                    cands.append(("split4", r, None, [{**worst.cones, r: q} for q in base.Q4_STD]))
                    cands.append(("split4_rot", r, None, [{**worst.cones, r: q} for q in base.Q4_ROT]))
                    break
        best_act, best_score, best_fb = None, 1e9, None
        for tag, r, mid, ch_list in cands:
            if len(leaves) - 1 + len(ch_list) > max_leaves:
                continue
            ch_Cs = [eval_plain(ch) for ch in ch_list]
            mc = max(ch_Cs)
            if best_fb is None or mc < best_fb[0]:
                best_fb = (mc, tag, r, mid, list(zip(ch_list, ch_Cs)))
            gain = (worst.C_val - mc) / (len(ch_list) - 1)
            if gain > 1e-6 and (-gain) < best_score:
                best_score = -gain
                best_act = (tag, r, mid, list(zip(ch_list, ch_Cs)))
        chosen = best_act if best_act is not None else (best_fb[1:] if best_fb else None)
        if chosen is None:
            break
        tag, r, mid, ch_pairs = chosen
        worst.kind, worst.split_r, worst.mid_ray = tag, r, mid
        worst.children = [base.Node(cd, cv) for cd, cv in ch_pairs]

    leaves = base.get_leaves(root)
    print(f"Plain-LP tree grown: {len(leaves)}L, worst_plain={max(nd.C_val for nd in leaves):.6f} ({time.time()-tg:.1f}s)", flush=True)
    return root


def main():
    R_GLOBAL = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    RW_GLOBAL = int(sys.argv[2]) if len(sys.argv) > 2 else 15
    MAX_LEAVES = int(sys.argv[3]) if len(sys.argv) > 3 else 32
    OUT_PATH = sys.argv[4] if len(sys.argv) > 4 else f"cert_p6_r{R_GLOBAL}_rw{RW_GLOBAL}_lap_psd3W_{MAX_LEAVES}L.json"
    SPLIT_STR = sys.argv[5] if len(sys.argv) > 5 else "6,12,18,24,9,15"
    split_order = tuple(int(x) for x in SPLIT_STR.split(","))

    env_data = base.build_p6_envelope_cert()
    verify_lean_env_boxes(env_data)
    I0_ub_num, I_re_num, I_im_num, I_abs_ub_num = base.build_I_table(R_GLOBAL)
    # Also assert two-sided bracket compatibility: 2 * (10^9 - 606530659) <= 100 * I0_ub_num!
    assert 2 * (1000000000 - 606530659) <= 100 * I0_ub_num, f"I0_ub={I0_ub_num} fails lower e^-1/2 bracket!"
    print(f"I0_ub_num={I0_ub_num} (passes both 606530659 and 606530660 brackets!)", flush=True)

    root = grow_tree_plain_fast(R_GLOBAL, MAX_LEAVES, env_data, split_order=split_order)
    all_leaves_nd = base.get_leaves(root)
    worst_ref = max(nd.C_val for nd in all_leaves_nd)

    solve_psd = make_psd3W_solver_fast(R_GLOBAL, RW_GLOBAL, env_data)
    solve_plain_fine = base.make_plain_lap_solver(R_GLOBAL, env_data, n_u=361, n_t=721, n_gon=64)

    t_cert = time.time()
    leaf_certs = []
    tree_json = base.serialize_tree(
        root, leaf_certs, R_GLOBAL, RW_GLOBAL, env_data, solve_psd, solve_plain_fine, worst_ref,
        I0_ub_num, I_re_num, I_im_num, I_abs_ub_num,
    )
    print(f"Leaf certification took {time.time() - t_cert:.1f}s ({(time.time()-t_cert)/len(leaf_certs):.2f}s/leaf)", flush=True)
    base.audit_tree_and_certs(tree_json, leaf_certs, R_GLOBAL)

    n_psd_active = sum(1 for c in leaf_certs if c["psd3_active"])
    worst_exact = max(c["exact_C_float"] for c in leaf_certs)
    worst_plain = max(c["plain_lp_C_float"] for c in leaf_certs)
    worst_frac = max(Fraction(int(c["exact_C_num"]), int(c["exact_C_den"])) for c in leaf_certs)
    rec_num = ceil(worst_frac * 100000)
    if Fraction(rec_num, 100000) <= worst_frac:
        rec_num += 1

    print(f"\n=== ALL {len(leaf_certs)} P=6 LAPLACE(1/2)+PSD3W LEAVES CERTIFIED IN {time.time()-t0:.1f}s ===", flush=True)
    print(f"ACTIVE PSD3W LEAVES: {n_psd_active}/{len(leaf_certs)}", flush=True)
    print(f"WORST PLAIN LAPLACE LP = {worst_plain:.8f}", flush=True)
    print(f"WORST EXACT PSD3W C    = {worst_exact:.8f}  (NET GAIN vs plain LP: {worst_exact - worst_plain:+.8f})", flush=True)
    print(f"RECOMMENDED CLAIM: {rec_num}/100000 = {rec_num/100000:.5f} (g^2/n >= {100000/rec_num:.6f})", flush=True)

    assert n_psd_active >= max(1, len(leaf_certs) // 2), f"Anti-Collapse Gate FAILED: {n_psd_active}/{len(leaf_certs)}"

    payload = {
        "P": base.P_GLOBAL,
        "R": R_GLOBAL,
        "RW": RW_GLOBAL,
        "lam": [base.LAM_NUM, base.LAM_DEN],
        "alpha6": [base.ALPHA6_NUM, base.ALPHA6_DEN],
        "w6": [base.C6_NUM, base.S6_NUM, base.D6_NUM],
        "e_base": [base.E_BASE_NUM, base.E_BASE_DEN],
        "D_coeff": base.D_COEFF,
        "D_E": base.D_E,
        "D_Mbase": base.D_MBASE,
        "D_G_coeff": base.D_G_COEFF,
        "D_wm": base.D_WM,
        "D_I": base.D_I,
        "I0_ub_num": I0_ub_num,
        "I_re_num": I_re_num,
        "I_im_num": I_im_num,
        "I_abs_ub_num": I_abs_ub_num,
        "env": env_data,
        "num_leaves": len(leaf_certs),
        "n_psd3_active": n_psd_active,
        "worst_plain_lp_C": worst_plain,
        "worst_exact_C": worst_exact,
        "recommended_num": rec_num,
        "recommended_den": 100000,
        "tree": tree_json,
        "leaves": leaf_certs,
    }
    os.makedirs(os.path.dirname(OUT_PATH) or ".", exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8", newline="\n") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved to {OUT_PATH}", flush=True)


if __name__ == "__main__":
    main()
