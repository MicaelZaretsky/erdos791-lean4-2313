import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import copy
import json
import sys
import time
from fractions import Fraction
from math import ceil, gcd
import numpy as np

if hasattr(sys.stdout, "reconfigure"):
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import gen_p6_lap_psd3W_certs as base
import gen_p6_lap_psd3W_fast as fast

t0 = time.time()


def load_tree_from_json(tree_json, eval_plain, active=None):
    if active is None:
        active = {}
    nd = base.Node(dict(active), eval_plain(active))
    k = tree_json["kind"]
    if k == "leaf":
        return nd
    elif k in ("split4", "split4_rot"):
        r = tree_json["r"]
        Q4 = base.Q4_STD if k == "split4" else base.Q4_ROT
        nd.kind = k
        nd.split_r = r
        nd.children = [
            load_tree_from_json(ch, eval_plain, {**active, r: q})
            for q, ch in zip(Q4, tree_json["children"])
        ]
        return nd
    elif k == "bisect":
        r = tree_json["r"]
        e1 = tuple(tree_json["e1"])
        m = tuple(tree_json["m"])
        e2 = tuple(tree_json["e2"])
        nd.kind = "bisect"
        nd.split_r = r
        nd.mid_ray = m
        nd.children = [
            load_tree_from_json(tree_json["left"], eval_plain, {**active, r: (e1, m)}),
            load_tree_from_json(tree_json["right"], eval_plain, {**active, r: (m, e2)}),
        ]
        return nd
    else:
        raise ValueError(f"Unknown tree kind: {k}")


def get_collapsible_parents(node, out=None):
    """Return all internal nodes whose children are all leaves (can be collapsed to save len(ch)-1 leaves)."""
    if out is None:
        out = []
    if node.kind == "leaf":
        return out
    if all(ch.kind == "leaf" for ch in node.children):
        out.append(node)
    else:
        for ch in node.children:
            get_collapsible_parents(ch, out)
    return out


def optimize_tree_plain_prune_resplit(root, R, max_leaves, eval_plain,
                                      split_order=(6, 12, 18, 24, 30),
                                      biases=(0.4, 0.5, 0.6),
                                      max_rounds=25, time_budget=90.0):
    """
    Prune-and-resplit local search on the cone tree under lam=1/2 plain LP:
    Repeatedly collapse the easiest leaf-parent (whose parent C_val is far below minimax)
    and re-split the current worst leaf, keeping leaf count <= max_leaves!
    """
    tg = time.time()
    best_max = max(nd.C_val for nd in base.get_leaves(root))
    print(f"[TreeOpt] Start: {len(base.get_leaves(root))}L, worst_plain={best_max:.6f}", flush=True)

    for rd in range(max_rounds):
        if time.time() - tg > time_budget:
            break
        leaves = base.get_leaves(root)
        leaves.sort(key=lambda nd: -nd.C_val)
        worst = leaves[0]
        cur_max = worst.C_val
        cur_L = len(leaves)

        # Find best candidate split of `worst`
        cands = []
        seen_mids = set()
        for r in sorted(worst.cones.keys()):
            e1, e2 = worst.cones[r]
            for b in biases:
                try:
                    mid = base.nearest_pyth_mid(e1, e2, bias=b)
                except AssertionError:
                    continue
                if (r, mid) in seen_mids:
                    continue
                seen_mids.add((r, mid))
                c1 = dict(worst.cones); c1[r] = (e1, mid)
                c2 = dict(worst.cones); c2[r] = (mid, e2)
                cands.append(("bisect", r, mid, [c1, c2]))
        for r in split_order:
            if r <= R and r not in worst.cones:
                cands.append(("split4", r, None, [{**worst.cones, r: q} for q in base.Q4_STD]))
                cands.append(("split4_rot", r, None, [{**worst.cones, r: q} for q in base.Q4_ROT]))
                break

        best_split2 = None
        best_split4 = None
        for tag, r, mid, ch_list in cands:
            ch_Cs = [eval_plain(ch) for ch in ch_list]
            mc = max(ch_Cs)
            item = (mc, tag, r, mid, list(zip(ch_list, ch_Cs)))
            if len(ch_list) == 2:
                if best_split2 is None or mc < best_split2[0]:
                    best_split2 = item
            else:
                if best_split4 is None or mc < best_split4[0]:
                    best_split4 = item

        # Check how many leaves we can free by collapsing easy leaf-parents
        coll = [p for p in get_collapsible_parents(root) if p is not worst and p.C_val < cur_max - 1e-4]
        coll.sort(key=lambda p: p.C_val)

        # Try 4-way split if it's strictly much better AND we can free 3 leaves safely
        chosen = None
        to_collapse = []
        if best_split4 is not None and best_split4[0] < cur_max - 1e-5:
            need4 = max(0, (cur_L + 3) - max_leaves)
            freed = 0
            picked4 = []
            for p in coll:
                if freed >= need4:
                    break
                if p.C_val < max(best_split4[0], cur_max - 2e-4):
                    picked4.append(p)
                    freed += len(p.children) - 1
            if freed >= need4:
                # Check if 4-way beats 2-way (or 2-way unavailable)
                if best_split2 is None or best_split4[0] < best_split2[0] - 0.00015:
                    chosen = best_split4
                    to_collapse = picked4

        if chosen is None and best_split2 is not None and best_split2[0] < cur_max - 1e-5:
            need2 = max(0, (cur_L + 1) - max_leaves)
            freed = 0
            picked2 = []
            for p in coll:
                if freed >= need2:
                    break
                if p.C_val < cur_max - 1e-4:
                    picked2.append(p)
                    freed += len(p.children) - 1
            if freed >= need2:
                chosen = best_split2
                to_collapse = picked2

        if chosen is None:
            print(f"[TreeOpt] Converged at round {rd}: {cur_L}L, worst_plain={cur_max:.6f}", flush=True)
            break

        # Apply collapses & split
        for p in to_collapse:
            p.kind = "leaf"
            p.split_r = None
            p.mid_ray = None
            p.children = []
        mc, tag, r, mid, ch_pairs = chosen
        worst.kind, worst.split_r, worst.mid_ray = tag, r, mid
        worst.children = [base.Node(cd, cv) for cd, cv in ch_pairs]

        # If we freed extra leaves (e.g. collapsed a split4 to do a bisect), fill them greedily!
        while len(base.get_leaves(root)) < max_leaves:
            ls = base.get_leaves(root)
            ls.sort(key=lambda nd: -nd.C_val)
            w2 = ls[0]
            best_b = None
            for r2 in sorted(w2.cones.keys()):
                e1, e2 = w2.cones[r2]
                for b in biases:
                    try:
                        m2 = base.nearest_pyth_mid(e1, e2, bias=b)
                    except AssertionError:
                        continue
                    c1 = dict(w2.cones); c1[r2] = (e1, m2)
                    c2 = dict(w2.cones); c2[r2] = (m2, e2)
                    v1, v2 = eval_plain(c1), eval_plain(c2)
                    if best_b is None or max(v1, v2) < best_b[0]:
                        best_b = (max(v1, v2), r2, m2, [(c1, v1), (c2, v2)])
            if best_b is None:
                break
            _, r2, m2, cp2 = best_b
            w2.kind, w2.split_r, w2.mid_ray = "bisect", r2, m2
            w2.children = [base.Node(cd, cv) for cd, cv in cp2]

        new_max = max(nd.C_val for nd in base.get_leaves(root))
        print(f"  [TreeOpt rd={rd:2d}] {tag:10s} r={r:2d} (collapsed {len(to_collapse)}): {cur_max:.6f} -> child_max={mc:.6f} | tree_max={new_max:.6f} (L={len(base.get_leaves(root))})", flush=True)
        if new_max >= cur_max - 1e-7 and len(to_collapse) > 0:
            pass

    leaves = base.get_leaves(root)
    vals = sorted([nd.C_val for nd in leaves], reverse=True)
    print(f"[TreeOpt] Done in {time.time()-tg:.1f}s: {len(leaves)}L, worst_plain={vals[0]:.6f}, top12={[round(v,6) for v in vals[:12]]}", flush=True)
    return root


def build_leaf_cert_fixed(R, RW, cones, env_data, solve_psd, solve_plain_fine,
                          I0_ub_num, I_re_num, I_im_num, I_abs_ub_num,
                          use_psd=True, slack_C=0.0, fine_psd=True, eig_tol=-2e-7,
                          p_thresh=2e-6):
    e0_E_num = env_data["e0_E_num"]
    aE_num = env_data["aE_num"]
    bE_num = env_data["bE_num"]
    cl = sorted(cones.keys())
    C_cnt = len(cl)

    if use_psd:
        x, lp_c, min_eig = solve_psd(cones, fine=fine_psd, eig_tol=eig_tol)
        i_wp, i_wm, i_u, i_v = 3, 3 + R, 3 + 2 * R, 3 + 3 * R
        i_s, i_p, i_q = 3 + 4 * R, 3 + 4 * R + RW, 3 + 4 * R + 2 * RW
        i_a, i_b = i_q + RW, i_q + RW + C_cnt
        wp_f = x[i_wp : i_wp + R]
        wm_f = x[i_wm : i_wm + R]
        ur_f = x[i_u : i_u + R]
        vr_f = x[i_v : i_v + R]
        sr_f = np.zeros(R); pr_f = np.zeros(R); qr_f = np.zeros(R)
        sr_f[:RW] = x[i_s : i_s + RW]
        pr_f[:RW] = x[i_p : i_p + RW]
        qr_f[:RW] = x[i_q : i_q + RW]
        ar_f = np.zeros(R); br_f = np.zeros(R)
        for idx, r in enumerate(cl):
            ar_f[r - 1] = x[i_a + idx]
            br_f[r - 1] = x[i_b + idx]
    else:
        x, lp_c = solve_plain_fine(cones, return_x=True)
        min_eig = 0.0
        wp_f = x[2 : 2 + R]; wm_f = x[2 + R : 2 + 2 * R]
        ur_f = x[2 + 2 * R : 2 + 3 * R]; vr_f = x[2 + 3 * R : 2 + 4 * R]
        sr_f = np.zeros(R); pr_f = np.zeros(R); qr_f = np.zeros(R)
        ar_f = np.zeros(R); br_f = np.zeros(R)
        for idx, r in enumerate(cl):
            ar_f[r - 1] = x[2 + 4 * R + idx]
            br_f[r - 1] = x[2 + 4 * R + C_cnt + idx]

    D_COEFF = base.D_COEFF
    D_WM = base.D_WM
    D_E = base.D_E
    D_MBASE = base.D_MBASE
    D_G_COEFF = base.D_G_COEFF
    D_I = base.D_I
    DEG_E = base.DEG_E

    def qint(v):
        return int(round(v * D_COEFF))

    wp_num = [max(0, qint(wp_f[i])) if wp_f[i] > 1e-7 else 0 for i in range(R)]
    wm_num = [max(0, qint(wm_f[i])) if wm_f[i] > 1e-7 else 0 for i in range(R)]
    ur_num = [qint(ur_f[i]) if wm_num[i] > 0 else 0 for i in range(R)]
    vr_num = [qint(vr_f[i]) if wm_num[i] > 0 else 0 for i in range(R)]
    sr_num = [0] * R
    pr_num = [0] * R
    qr_num = [0] * R

    if use_psd:
        for i in range(RW):
            # CRITICAL FIX defeating Micro-Basin L: gate on |p| or |q|, NEVER on sr_f > 1e-6!
            if wm_num[i] > 0 and (abs(pr_f[i]) > p_thresh or abs(qr_f[i]) > p_thresh):
                pi = qint(pr_f[i])
                qi = qint(qr_f[i])
                if pi == 0 and qi == 0:
                    continue
                ui = ur_num[i]
                vi = vr_num[i]
                wm0 = wm_num[i]
                best = None
                for dw in (0, 1, 2, 3, 4, 6, 8, 12, 20, 40, 80, 150, 300, 600, 1500):
                    wt = wm0 + dw
                    dt_ = 4 * wt - 2 * ui
                    ft_ = 4 * wt + 2 * ui
                    et_ = -2 * vi
                    den2 = dt_ * ft_ - et_ * et_
                    if dt_ <= 0 or den2 <= 0:
                        continue
                    ns = pi * pi * ft_ - 2 * pi * qi * et_ + qi * qi * dt_
                    st = max(1, (ns + 2 * den2 - 1) // (2 * den2))
                    while (2 * st) * dt_ - pi * pi <= 0 or base.det3_int(st, pi, qi, wt, ui, vi) < 0:
                        st += 1
                    cost = 2 * dw + st
                    if best is None or cost < best[0]:
                        best = (cost, wt, st)
                assert best is not None, f"Could not round 3x3 PSD at r={i+1}"
                _, wm_num[i], sr_num[i] = best
                pr_num[i] = pi
                qr_num[i] = qi

    for i in range(R):
        if sr_num[i] == 0 and wm_num[i] > 0:
            while ur_num[i] ** 2 + vr_num[i] ** 2 > (2 * wm_num[i]) ** 2:
                wm_num[i] += 1

    ar_num = [qint(ar_f[i]) if (i + 1) in cones else 0 for i in range(R)]
    br_num = [qint(br_f[i]) if (i + 1) in cones else 0 for i in range(R)]
    for r in cl:
        i = r - 1
        (x1, y1, d1), (x2, y2, d2) = cones[r]
        bx = x1 * d2 + x2 * d1
        by = y1 * d2 + y2 * d1
        gb = gcd(abs(bx), abs(by))
        if gb > 0:
            bx //= gb
            by //= gb
        sb = max(1, int(np.hypot(bx, by) / 2))
        sx = int(round(bx / sb))
        sy = int(round(by / sb))
        if sx * x1 + sy * y1 <= 0 or sx * x2 + sy * y2 <= 0:
            sx, sy = bx, by
        guard = 0
        while ar_num[i] * x1 + br_num[i] * y1 < 2 * wp_num[i] * d1 or ar_num[i] * x2 + br_num[i] * y2 < 2 * wp_num[i] * d2:
            ar_num[i] += sx
            br_num[i] += sy
            guard += 1
            assert guard < 10000

    u_eff_num = [ur_num[i] - ar_num[i] for i in range(R)]
    v_eff_num = [vr_num[i] - br_num[i] for i in range(R)]
    diff_w_num = [2 * (wp_num[i] - wm_num[i]) for i in range(R)]

    if slack_C > 0.005 and not use_psd:
        D_pqK = D_pqG = 10**5
        D_pqW = 10**6
        slack_sos = 2e-4
    elif slack_C > 0.002:
        D_pqK = D_pqG = D_pqW = 10**6
        slack_sos = 2e-5
    else:
        D_pqK = D_pqG = D_pqW = 10**7
        slack_sos = 5e-6

    # 1. Pure-real K(u) SOS on [0, pi/3]
    us = np.linspace(0.0, 1.0, 40001)
    K_vals = np.zeros_like(us)
    for r in range(1, R + 1):
        if diff_w_num[r - 1] != 0:
            K_vals += (diff_w_num[r - 1] / D_COEFF) * np.cos((np.pi / 3.0) * r * us)
    w0_base = Fraction(int(ceil((-float(np.min(K_vals)) + slack_sos) * D_WM)), D_WM)
    PK, QK, tot_K = base.arc_trig_sos_raw(w0_base, diff_w_num, [0] * R, "K", D_pq=D_pqK, denom_in=D_COEFF)
    assert all(b == 0 for _, b in PK) and all(b == 0 for _, b in QK)
    PKr = [a for a, _ in PK]
    QKr = [a for a, _ in QK]
    sc_wm_K = (D_pqK * D_pqK) // D_WM
    w0_num = (tot_K + sc_wm_K - 1) // sc_wm_K
    assert tot_K <= w0_num * sc_wm_K

    # 2. Complex W(x) <= Wmax SOS on [0, 2*arctan(7/12)]
    has_W = any(p != 0 or q != 0 for p, q in zip(pr_num, qr_num))
    if has_W:
        neg_pr = [-p for p in pr_num]
        neg_qr = [-q for q in qr_num]
        ysW = np.linspace(0.0, 7.0 / 12.0, 40001)
        thsW = 2.0 * np.arctan(ysW)
        W_vals = np.zeros_like(thsW)
        for r in range(1, R + 1):
            if pr_num[r - 1] != 0 or qr_num[r - 1] != 0:
                W_vals += (pr_num[r - 1] / D_COEFF) * np.cos(r * thsW) + (qr_num[r - 1] / D_COEFF) * np.sin(r * thsW)
        Wmax_base = Fraction(int(ceil((float(np.max(W_vals)) + slack_sos) * D_WM)), D_WM)
        PW, QW, tot_W = base.arc_trig_sos_raw(Wmax_base, neg_pr, neg_qr, "W", D_pq=D_pqW, denom_in=D_COEFF)
        sc_wm_W = (D_pqW * D_pqW) // D_WM
        Wmax_num = (tot_W + sc_wm_W - 1) // sc_wm_W
        assert tot_W <= Wmax_num * sc_wm_W
    else:
        PW, QW, Wmax_num, D_pqW = [], [], 0, 10**6

    w0eff_num = w0_num + Wmax_num + sum(sr_num)
    assert w0eff_num > 0, f"w0eff_num={w0eff_num} <= 0!"

    # 3. Complex G_laplace SOS on [0, 2*arctan(7/4)]
    sw_int = sum(wp_num[r - 1] for r in range(1, R + 1) if r not in cones)
    C0_num = w0eff_num + 2 * sw_int
    C0_f = C0_num / D_WM

    ys = np.linspace(0.0, 7.0 / 4.0, 40001)
    ths = 2.0 * np.arctan(ys)
    E_ths = np.full_like(ths, e0_E_num / D_E)
    for k in range(1, DEG_E + 1):
        E_ths += (aE_num[k - 1] / D_E) * np.cos(k * ths) + (bE_num[k - 1] / D_E) * np.sin(k * ths)
    G_ths = np.zeros_like(ths)
    for r in range(1, R + 1):
        if u_eff_num[r - 1] != 0 or v_eff_num[r - 1] != 0:
            G_ths += (u_eff_num[r - 1] / D_COEFF) * np.cos(r * ths) + (v_eff_num[r - 1] / D_COEFF) * np.sin(r * ths)
    M_base_num = max(1, int(ceil(float(np.max((C0_f - G_ths + slack_sos) / E_ths)) * D_MBASE)))

    u_G_num = [100 * u_eff_num[r] + (M_base_num * aE_num[r] if r < DEG_E else 0) for r in range(R)]
    v_G_num = [100 * v_eff_num[r] + (M_base_num * bE_num[r] if r < DEG_E else 0) for r in range(R)]
    c0_base_G_int = M_base_num * e0_E_num - 100 * C0_num
    c0_G_base = Fraction(c0_base_G_int, D_G_COEFF) + Fraction(1, 200000 if D_pqG >= 10**7 else (50000 if D_pqG >= 10**6 else 5000))
    PG, QG, tot_G = base.arc_trig_sos_raw(c0_G_base, u_G_num, v_G_num, "G", D_pq=D_pqG, denom_in=D_G_COEFF)
    sc_G = (D_pqG * D_pqG) // D_G_COEFF
    rhs_dM = tot_G - c0_base_G_int * sc_G
    denom_dM = 100 * sc_G
    delta_M_num = max(0, (rhs_dM + denom_dM - 1) // denom_dM)
    c0_G_cert = c0_base_G_int + 100 * delta_M_num
    assert tot_G <= c0_G_cert * sc_G

    M_fin_num = 100 * M_base_num + delta_M_num
    su_int = sum(abs(u_eff_num[i]) + abs(v_eff_num[i]) for i in range(R))
    sumWpIabs_int = sum(wp_num[r - 1] * I_abs_ub_num[r - 1] for r in range(1, R + 1) if r not in cones)
    BI_int = sum(u_eff_num[r] * I_re_num[r] + v_eff_num[r] * I_im_num[r] for r in range(R))

    lhs13 = 10**7 * M_fin_num
    rhs13 = (
        2 * (10**7 * M_fin_num - w0eff_num * I0_ub_num - 2 * sumWpIabs_int + BI_int)
        - 20 * w0eff_num
        - 80 * sw_int
        - 40 * su_int
        - (10 * M_fin_num + 20 * sw_int + 10 * su_int)
    )
    assert rhs13 > 0
    ratio_exact = Fraction(lhs13, rhs13)

    return {
        "R": R,
        "RW": RW,
        "psd3_active": bool(has_W),
        "cones": [[r, list(cones[r][0]), list(cones[r][1])] for r in cl],
        "D_pqK": D_pqK,
        "D_pqG": D_pqG,
        "D_pqW": D_pqW,
        "w0_num": w0_num,
        "Wmax_num": Wmax_num,
        "M_base_num": M_base_num,
        "delta_M_num": delta_M_num,
        "wp_num": wp_num,
        "wm_num": wm_num,
        "ur_num": ur_num,
        "vr_num": vr_num,
        "sr_num": sr_num,
        "pr_num": pr_num,
        "qr_num": qr_num,
        "ar_num": ar_num,
        "br_num": br_num,
        "u_eff_num": u_eff_num,
        "v_eff_num": v_eff_num,
        "PKr": PKr,
        "QKr": QKr,
        "PG": [[a, b] for a, b in PG],
        "QG": [[a, b] for a, b in QG],
        "PW": [[a, b] for a, b in PW],
        "QW": [[a, b] for a, b in QW],
        "exact_C_float": float(ratio_exact),
        "exact_C_num": str(ratio_exact.numerator),
        "exact_C_den": str(ratio_exact.denominator),
        "lp_C_float": float(lp_c),
        "min_eig": float(min_eig),
    }


def export_tree_structure(node, leaf_nodes):
    if node.kind == "leaf":
        lid = len(leaf_nodes)
        leaf_nodes.append(node)
        return {"kind": "leaf", "leaf_id": lid}
    elif node.kind in ("split4", "split4_rot"):
        return {
            "kind": node.kind,
            "r": node.split_r,
            "children": [export_tree_structure(ch, leaf_nodes) for ch in node.children],
        }
    else:
        e1, e2 = node.cones[node.split_r]
        return {
            "kind": "bisect",
            "r": node.split_r,
            "e1": list(e1),
            "m": list(node.mid_ray),
            "e2": list(e2),
            "left": export_tree_structure(node.children[0], leaf_nodes),
            "right": export_tree_structure(node.children[1], leaf_nodes),
        }


def main():
    R_GLOBAL = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    RW_GLOBAL = int(sys.argv[2]) if len(sys.argv) > 2 else 15
    MAX_LEAVES = int(sys.argv[3]) if len(sys.argv) > 3 else 64
    OUT_PATH = sys.argv[4] if len(sys.argv) > 4 else f"cert_hybrid_{MAX_LEAVES}L.json"
    MAX_PSD_LEAVES = int(sys.argv[5]) if len(sys.argv) > 5 else 20
    OPT_ROUNDS = int(sys.argv[6]) if len(sys.argv) > 6 else 25

    env_data = base.build_p6_envelope_cert()
    fast.verify_lean_env_boxes(env_data)
    I0_ub_num, I_re_num, I_im_num, I_abs_ub_num = base.build_I_table(R_GLOBAL)
    assert 2 * (1000000000 - 606530659) <= 100 * I0_ub_num
    assert 2 * (1000000000 - 606530660) <= 100 * I0_ub_num

    eval_plain_coarse = base.make_plain_lap_solver(R_GLOBAL, env_data, n_u=161, n_t=321, n_gon=32)
    solve_plain_fine = base.make_plain_lap_solver(R_GLOBAL, env_data, n_u=361, n_t=721, n_gon=64)
    solve_psd = fast.make_psd3W_solver_fast(R_GLOBAL, RW_GLOBAL, env_data)

    # Warm-start from R4's proven 64L tree, then optimize under lam=1/2 via prune-and-resplit!
    with open("cert_p6_r36_lap_64L.json", "r", encoding="utf-8") as f:
        r4_data = json.load(f)
    root = load_tree_from_json(r4_data["tree"], eval_plain_coarse)
    if OPT_ROUNDS > 0:
        root = optimize_tree_plain_prune_resplit(
            root, R_GLOBAL, MAX_LEAVES, eval_plain_coarse, max_rounds=OPT_ROUNDS, time_budget=55.0
        )

    leaf_nodes = []
    tree_json = export_tree_structure(root, leaf_nodes)
    worst_coarse = max(nd.C_val for nd in leaf_nodes)

    # Stage 1: Certify ALL leaves with fast exact plain Laplace LP (~15-25s)
    t_plain = time.time()
    leaf_certs = []
    plain_exact_Cs = []
    for idx, nd in enumerate(leaf_nodes):
        slack = max(0.0, worst_coarse - nd.C_val)
        c_plain = build_leaf_cert_fixed(
            R_GLOBAL, RW_GLOBAL, nd.cones, env_data, solve_psd, solve_plain_fine,
            I0_ub_num, I_re_num, I_im_num, I_abs_ub_num,
            use_psd=False, slack_C=slack,
        )
        if c_plain["exact_C_float"] > worst_coarse - 0.001 and c_plain["D_pqG"] < 10**6:
            c_plain = build_leaf_cert_fixed(
                R_GLOBAL, RW_GLOBAL, nd.cones, env_data, solve_psd, solve_plain_fine,
                I0_ub_num, I_re_num, I_im_num, I_abs_ub_num,
                use_psd=False, slack_C=0.003,
            )
        c_plain["plain_exact_C_float"] = c_plain["exact_C_float"]
        leaf_certs.append(c_plain)
        plain_exact_Cs.append(c_plain["exact_C_float"])
    worst_plain_exact = max(plain_exact_Cs)
    print(f"\n[Stage 1 PLAIN] Certified {len(leaf_certs)}L in {time.time()-t_plain:.1f}s | worst_plain_exact = {worst_plain_exact:.8f}", flush=True)
    top_plain = sorted(enumerate(plain_exact_Cs), key=lambda kv: -kv[1])[:20]
    print("  Top 15 plain exact leaves:", [(i, round(v, 6)) for i, v in top_plain[:15]], flush=True)

    # Stage 2: Selective Water-Filling PSD3W ONLY on current worst bottleneck leaves!
    t_psd = time.time()
    tried_psd = set()
    n_improved = 0
    for step in range(MAX_PSD_LEAVES):
        # Pick current worst untried leaf
        cands = [(leaf_certs[i]["exact_C_float"], i) for i in range(len(leaf_certs)) if i not in tried_psd]
        if not cands:
            break
        cands.sort(reverse=True)
        cur_val, lid = cands[0]
        cur_global_max = max(c["exact_C_float"] for c in leaf_certs)
        # Stop if this untried leaf is already strictly below the global max of already-tried leaves!
        tried_max = max((leaf_certs[i]["exact_C_float"] for i in tried_psd), default=0.0)
        if tried_psd and cur_val < tried_max - 1e-6:
            print(f"  [Water-fill STOP] Untried max {cur_val:.6f} < bottleneck {tried_max:.6f} (already optimal on this tree!)", flush=True)
            break
        tried_psd.add(lid)
        t_leaf = time.time()
        c_psd = build_leaf_cert_fixed(
            R_GLOBAL, RW_GLOBAL, leaf_nodes[lid].cones, env_data, solve_psd, solve_plain_fine,
            I0_ub_num, I_re_num, I_im_num, I_abs_ub_num,
            use_psd=True, slack_C=0.0, fine_psd=True, eig_tol=-2e-7, p_thresh=2e-6,
        )
        c_psd["plain_exact_C_float"] = plain_exact_Cs[lid]
        dt_l = time.time() - t_leaf
        if c_psd["psd3_active"] and c_psd["exact_C_float"] < leaf_certs[lid]["exact_C_float"]:
            gain = c_psd["exact_C_float"] - leaf_certs[lid]["exact_C_float"]
            leaf_certs[lid] = c_psd
            n_improved += 1
            new_max = max(c["exact_C_float"] for c in leaf_certs)
            print(f"  [PSD {step+1:2d}/{MAX_PSD_LEAVES}] L{lid:02d} KEPT PSD3W (|PW|={len(c_psd['PW']):2d}): plain={plain_exact_Cs[lid]:.6f} -> psd={c_psd['exact_C_float']:.6f} ({gain:+.6f}) | global_max={new_max:.6f} ({dt_l:.1f}s)", flush=True)
        else:
            diff = c_psd["exact_C_float"] - leaf_certs[lid]["exact_C_float"]
            print(f"  [PSD {step+1:2d}/{MAX_PSD_LEAVES}] L{lid:02d} kept PLAIN (psd={c_psd['exact_C_float']:.6f}, diff={diff:+.6f}) | global_max={cur_global_max:.6f} ({dt_l:.1f}s)", flush=True)

    print(f"[Stage 2 PSD3W] Tried {len(tried_psd)} leaves, kept {n_improved} PSD3W in {time.time()-t_psd:.1f}s", flush=True)
    base.audit_tree_and_certs(tree_json, leaf_certs, R_GLOBAL)

    n_psd_active = sum(1 for c in leaf_certs if c["psd3_active"])
    n_non6_wp = sum(1 for c in leaf_certs if any(c["wp_num"][r - 1] > 0 for r in range(1, R_GLOBAL + 1) if r % 6 != 0))
    worst_exact = max(c["exact_C_float"] for c in leaf_certs)
    worst_frac = max(Fraction(int(c["exact_C_num"]), int(c["exact_C_den"])) for c in leaf_certs)
    rec_num = ceil(worst_frac * 100000)
    if Fraction(rec_num, 100000) <= worst_frac:
        rec_num += 1

    print(f"\n=== HYBRID {len(leaf_certs)}L SUMMARY ({time.time()-t0:.1f}s) ===", flush=True)
    print(f"ACTIVE PSD3W LEAVES : {n_psd_active}/{len(leaf_certs)}", flush=True)
    print(f"ACTIVE NON-6 wp_r   : {n_non6_wp}/{len(leaf_certs)}", flush=True)
    print(f"WORST PLAIN EXACT C : {worst_plain_exact:.8f}", flush=True)
    print(f"WORST HYBRID EXACT C: {worst_exact:.8f} (NET GAIN: {worst_exact - worst_plain_exact:+.8f})", flush=True)
    print(f"RECOMMENDED CLAIM   : {rec_num}/100000 = {rec_num/100000:.5f} (g^2/n >= {100000/rec_num:.6f})", flush=True)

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
        "n_non6_wp_leaves": n_non6_wp,
        "worst_plain_exact_C": worst_plain_exact,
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
