import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import json
import sys
import time
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import gcd, ceil
import mpmath as mp

if hasattr(sys.stdout, "reconfigure"):
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass

mp.mp.dps = 60
t0 = time.time()

# === Exact Rational Global Constants: Period-6 (P=6) + Laplace Tilt (lam=1/2) + 3x3 PSD Q_r + W(x) ===
P_GLOBAL = 6
LAM_NUM, LAM_DEN = 1, 2
LAM_FR = Fraction(LAM_NUM, LAM_DEN)

ALPHA6_NUM = 1047197
ALPHA6_DEN = 1000000
ALPHA6_RAT = Fraction(ALPHA6_NUM, ALPHA6_DEN)  # < pi/3

# Pell unit point w6 = stereoQi(2911/5042) ≈ e^{i*pi/3}
C6_NUM = 16947843
S6_NUM = 29354524
D6_NUM = 33895685
assert C6_NUM * C6_NUM + S6_NUM * S6_NUM == D6_NUM * D6_NUM

# e^{-1/2} = 0.6065306597126334236...
E_BASE_NUM = 606530660
E_BASE_DEN = 1000000000
E_BASE_FR = Fraction(E_BASE_NUM, E_BASE_DEN)

# Fixed power-of-10 denominators (D_coeff = 10^6, D_wm = 10^6, <= 15-digit squares everywhere!)
D_COEFF = 1000000     # 10^6 for wp, wm, ur, vr, sr, pr, qr, ar, br, u_eff, v_eff
D_E = 10000           # 10^4 for deg-4 E_trig coeffs (e0, aE, bE)
D_MBASE = 10000       # 10^4 for M_base
D_G_COEFF = 100000000 # 10^8 = D_MBASE * D_E
D_WM = 1000000        # 10^6 for w0, Wmax, delta_M, M_final
D_I = 10000000        # 10^7 for Laplace integral table I_lam6(r)
DEG_E = 4


def I_hat_z(z):
    if abs(z) < 1e-12:
        return 1.0 + 0.0j
    return (np.exp(z) - 1.0) / z


def det3_int(s, p, q, wm, u, v):
    a = 2 * s
    b = p
    c = q
    d = 4 * wm - 2 * u
    e = -2 * v
    f = 4 * wm + 2 * u
    return a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)


def hex_pow_int(r):
    m = r % 6
    if m == 0:
        return D6_NUM, 0
    elif m == 1:
        return C6_NUM, S6_NUM
    elif m == 2:
        return -C6_NUM, S6_NUM
    elif m == 3:
        return -D6_NUM, 0
    elif m == 4:
        return -C6_NUM, -S6_NUM
    else:
        return C6_NUM, -S6_NUM


def I_lam6_exact_rat(r):
    hr, hi = hex_pow_int(r)
    wr = Fraction(hr, D6_NUM)
    wi = Fraction(hi, D6_NUM)
    ar = E_BASE_FR * wr - 1
    ai = E_BASE_FR * wi
    w = r * ALPHA6_RAT
    den = LAM_FR * LAM_FR + w * w
    return ((-ar * LAM_FR + ai * w) / den, (-ar * w - ai * LAM_FR) / den)


def build_I_table(R):
    I0_exact = (1 - E_BASE_FR) / LAM_FR
    I0_ub_num = int(mp.ceil(mp.mpf(I0_exact.numerator) / I0_exact.denominator * D_I))
    while Fraction(I0_ub_num, D_I) < I0_exact:
        I0_ub_num += 1
    # (1 - E_BASE) / (1/2) <= I0_ub / 10^7 <=> 2 * (10^9 - E_BASE_NUM) <= 100 * I0_ub_num
    assert 2 * (E_BASE_DEN - E_BASE_NUM) <= 100 * I0_ub_num

    I_re_num, I_im_num, I_abs_ub_num = [], [], []
    for r in range(1, R + 1):
        ir, ii = I_lam6_exact_rat(r)
        rn = int(mp.nint(mp.mpf(ir.numerator) / ir.denominator * D_I))
        in_ = int(mp.nint(mp.mpf(ii.numerator) / ii.denominator * D_I))
        err_sq = (ir - Fraction(rn, D_I)) ** 2 + (ii - Fraction(in_, D_I)) ** 2
        assert err_sq <= Fraction(1, D_I) ** 2, f"I_approx err too large at r={r}"

        # Exact integer clearing-denominator check matching Lean 4 (lam = 1/2 = 500000 / 10^6)!
        hr, hi = hex_pow_int(r)
        dx = (-500000 * rn - ALPHA6_NUM * r * in_) * D6_NUM - 10000 * (E_BASE_NUM * hr - E_BASE_DEN * D6_NUM)
        dy = (-500000 * in_ + ALPHA6_NUM * r * rn) * D6_NUM - 10000 * (E_BASE_NUM * hi)
        rhs = (500000 * 500000 + (ALPHA6_NUM * r) * (ALPHA6_NUM * r)) * (D6_NUM * D6_NUM)
        assert dx * dx + dy * dy <= rhs, f"Int I_lam6 check failed at r={r}"

        rad = mp.sqrt((mp.mpf(rn) / D_I) ** 2 + (mp.mpf(in_) / D_I) ** 2)
        ub = int(mp.ceil(rad * D_I))
        while ub * ub < rn * rn + in_ * in_:
            ub += 1
        I_re_num.append(rn)
        I_im_num.append(in_)
        I_abs_ub_num.append(ub)
    return I0_ub_num, I_re_num, I_im_num, I_abs_ub_num


# === Pythagorean Rays & Cone Helpers ===
def build_pyth_rays(max_m=10):
    rays_set = {}

    def add_ray(x, y, d):
        g = gcd(gcd(abs(x), abs(y)), d)
        x, y, d = x // g, y // g, d // g
        assert x * x + y * y == d * d
        rays_set[(x, y, d)] = np.arctan2(y, x) % (2 * np.pi)

    for pt in [(1, 0, 1), (0, 1, 1), (-1, 0, 1), (0, -1, 1)]:
        add_ray(*pt)
    for m in range(2, max_m + 1):
        for n in range(1, m):
            if gcd(m, n) == 1 and (m - n) % 2 == 1:
                a, b, c = m * m - n * n, 2 * m * n, m * m + n * n
                for sx in (1, -1):
                    for sy in (1, -1):
                        add_ray(sx * a, sy * b, c)
                        add_ray(sx * b, sy * a, c)
    return sorted(rays_set.items(), key=lambda kv: kv[1])


PYTH_RAYS = build_pyth_rays(max_m=10)
Q4_STD = [
    ((1, 0, 1), (0, 1, 1)),
    ((0, 1, 1), (-1, 0, 1)),
    ((-1, 0, 1), (0, -1, 1)),
    ((0, -1, 1), (1, 0, 1)),
]
Q4_ROT = [
    ((21, 20, 29), (-20, 21, 29)),
    ((-20, 21, 29), (-21, -20, 29)),
    ((-21, -20, 29), (20, -21, 29)),
    ((20, -21, 29), (21, 20, 29)),
]


def nearest_pyth_mid(e1, e2, bias=0.5):
    x1, y1, d1 = e1
    x2, y2, d2 = e2
    a1 = np.arctan2(y1, x1) % (2 * np.pi)
    a2 = np.arctan2(y2, x2) % (2 * np.pi)
    da = (a2 - a1) % (2 * np.pi)
    if da <= 1e-12:
        da = 2 * np.pi
    target_ang = (a1 + bias * da) % (2 * np.pi)
    tx, ty = np.cos(target_ang), np.sin(target_ang)
    best, best_dot = None, -2.0
    for (rx, ry, rd), _ in PYTH_RAYS:
        if (x1 * ry - y1 * rx) > 0 and (rx * y2 - ry * x2) > 0:
            dot = (rx / rd) * tx + (ry / rd) * ty
            if dot > best_dot:
                best_dot = dot
                best = (rx, ry, rd)
    assert best is not None
    return best


# === Fejer-Riesz-Lukacs Unit-Circle Arc SOS Engine (K, G, W) ===
def poly_mul_r(p, q):
    out = [mp.mpf(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add_r(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else mp.mpf(0)) + (q[i] if i < len(q) else mp.mpf(0)) for i in range(n)]


def poly_sub_r(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else mp.mpf(0)) - (q[i] if i < len(q) else mp.mpf(0)) for i in range(n)]


def poly_mul_c(p, q):
    out = [mp.mpc(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_add_c(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else mp.mpc(0)) + (q[i] if i < len(q) else mp.mpc(0)) for i in range(n)]


def poly_pow_c(p, e):
    out = [mp.mpc(1)]
    for _ in range(e):
        out = poly_mul_c(out, p)
    return out


def aberth_roots_complex(L_coeffs):
    c_np = np.array([complex(cf) for cf in L_coeffs], dtype=complex)
    zs = [mp.mpc(z.real, z.imag) for z in np.roots(c_np)]
    d = len(L_coeffs) - 1
    dcoeffs = [L_coeffs[i] * (d - i) for i in range(d)]

    def eval_L(z):
        v = L_coeffs[0]
        for cf in L_coeffs[1:]:
            v = v * z + cf
        return v

    def eval_dL(z):
        v = dcoeffs[0]
        for cf in dcoeffs[1:]:
            v = v * z + cf
        return v

    for _ in range(85):
        ms = mp.mpf(0)
        for i in range(len(zs)):
            pz = eval_L(zs[i])
            if abs(pz) < mp.mpf("1e-50"):
                continue
            dpz = eval_dL(zs[i])
            if abs(dpz) < mp.mpf("1e-55"):
                continue
            w = pz / dpz
            s = sum(1 / (zs[i] - zs[j]) for j in range(len(zs)) if j != i)
            step = w / (1 - w * s)
            zs[i] -= step
            if abs(step) > ms:
                ms = abs(step)
        if ms < mp.mpf("1e-44"):
            break
    return zs


def trig_sq_fast_int(P_pairs):
    """Exact mirror of Lean 4 trigSqGo (half-cross: |P|^2 = p0 + 2*evalTrig ps)."""
    n = len(P_pairs)
    c0 = sum(a * a + b * b for a, b in P_pairs)
    cs = [(0, 0)] * max(0, n - 1)
    for r in range(1, n):
        ca, sa = 0, 0
        for j in range(n - r):
            a0, b0 = P_pairs[j]
            ar, br = P_pairs[j + r]
            ca += a0 * ar + b0 * br
            sa += b0 * ar - a0 * br
        cs[r - 1] = (ca, sa)
    return c0, cs


def mul_lin_trig_fast_int(ha, hb, g, q0, qs):
    out_len = len(qs) + 2
    sh = [[0, 0] for _ in range(out_len)]
    for idx, (u, v) in enumerate(qs):
        sh[idx][0] += ha * u + hb * v
        sh[idx][1] += ha * v - hb * u
        sh[idx + 1][0] += g * u
        sh[idx + 1][1] += g * v
        sh[idx + 2][0] += ha * u - hb * v
        sh[idx + 2][1] += ha * v + hb * u
    if not qs:
        return g * q0, [(ha * q0, hb * q0)]
    c0 = g * q0 + 2 * sh[0][0]
    rest = [(a, b) for a, b in sh[1:]]
    if rest:
        rest[0] = (rest[0][0] + ha * q0, rest[0][1] + hb * q0)
    else:
        rest = [(ha * q0, hb * q0)]
    return c0, rest


def pair_add_int(p, q):
    n = max(len(p), len(q))
    return [
        (
            (p[i][0] if i < len(p) else 0) + (q[i][0] if i < len(q) else 0),
            (p[i][1] if i < len(p) else 0) + (q[i][1] if i < len(q) else 0),
        )
        for i in range(n)
    ]


def trig_err_l1_fast_int(hsc, ts, us, vs):
    n = max(len(ts), len(us))
    acc = 0
    for i in range(n):
        c, s = ts[i] if i < len(ts) else (0, 0)
        u = us[i] if i < len(us) else 0
        v = vs[i] if i < len(vs) else 0
        acc += abs(c - hsc * u) + abs(s - hsc * v)
    return acc


def arc_trig_sos_raw(c0_base, u_list, v_list, arc_mode, D_pq, denom_in):
    """Build Fejer-Riesz-Lukacs arc SOS matching Lean 4 checkTrigArcReal (K) or checkTrigArcGen (G, W)."""
    nz = [r for r in range(1, len(u_list) + 1) if u_list[r - 1] != 0 or v_list[r - 1] != 0]
    if not nz:
        return [], [], 0

    R_eff = max(nz)
    for attempt in range(10):
        c0_try = c0_base + Fraction(attempt, 50000)
        L_coeffs = [mp.mpc(0)] * (2 * R_eff + 1)
        L_coeffs[R_eff] = mp.mpf(c0_try.numerator) / c0_try.denominator
        for r in range(1, R_eff + 1):
            ur = mp.mpf(u_list[r - 1]) / denom_in
            vr = mp.mpf(v_list[r - 1]) / denom_in
            L_coeffs[R_eff - r] = mp.mpc(ur, -vr) / 2
            L_coeffs[R_eff + r] = mp.mpc(ur, vr) / 2
        zs = aberth_roots_complex(L_coeffs)
        unit_rts = [rt for rt in zs if abs(abs(rt) - 1) < mp.mpf("1e-10")]
        in_rts = [rt for rt in zs if abs(rt) < 1 - mp.mpf("1e-10")]
        out_rts = [rt for rt in zs if abs(rt) > 1 + mp.mpf("1e-10")]
        if len(in_rts) == len(out_rts) and len(unit_rts) % 2 == 0:
            break
    else:
        raise RuntimeError(f"Root classification failed for {arc_mode}")

    if arc_mode == "K":
        used = [False] * len(unit_rts)
        a_list = []
        for i in range(len(unit_rts)):
            if used[i]:
                continue
            rt = unit_rts[i]
            bj, bd = -1, mp.mpf("1e9")
            for j in range(i + 1, len(unit_rts)):
                if not used[j]:
                    d = abs(unit_rts[j] - mp.conj(rt))
                    if d < bd:
                        bd = d
                        bj = j
            assert bj >= 0 and bd < mp.mpf("1e-9"), f"Unpaired unit root in K: {rt}"
            used[i] = used[bj] = True
            a_val = 1 - 2 * rt.real
            assert a_val > 0, f"Root of K inside [-pi/3, pi/3]: cos={rt.real}"
            a_list.append(a_val)
        U_w = [mp.mpf(1)]
        V_w = []
        for a in a_list:
            sa = mp.sqrt(a)
            u_t1 = [sa * c for c in U_w]
            u_t2 = ([mp.mpf(0)] + list(V_w)) if V_w else []
            new_U = poly_add_r(u_t1, u_t2)
            v_t2 = [sa * c for c in V_w] if V_w else []
            new_V = poly_sub_r(U_w, v_t2)
            while len(new_U) > 1 and abs(new_U[-1]) < mp.mpf("1e-50"):
                new_U.pop()
            while len(new_V) > 0 and abs(new_V[-1]) < mp.mpf("1e-50"):
                new_V.pop()
            U_w, V_w = new_U, new_V

        def pullback_w(poly_w):
            if not poly_w:
                return []
            dw = len(poly_w) - 1
            p_w = [mp.mpc(1), mp.mpc(-1), mp.mpc(1)]
            p_z = [mp.mpc(0), mp.mpc(1)]
            out = [mp.mpc(0)]
            for k, cf in enumerate(poly_w):
                term = [cf * c for c in poly_mul_c(poly_pow_c(p_w, k), poly_pow_c(p_z, dw - k))]
                out = poly_add_c(out, term)
            return out

        P_U = pullback_w(U_w)
        P_V = pullback_w(V_w)
        ha, hb, g = 1, 0, -1
        th_test = mp.mpf("0.3")
    else:
        if arc_mode == "G":
            a0_s, b0_s, ha, hb, g, pv_scale, th_test = 4, 7, 4, 7, -8, mp.mpf(2), mp.mpf("0.5")
        else:  # "W": 24*cos + 14*sin - 24 >= 0 on [0, 2*arctan(7/12)]
            a0_s, b0_s, ha, hb, g, pv_scale, th_test = 12, 7, 12, 7, -24, mp.sqrt(12), mp.mpf("0.3")
        s_neg, s_gt1, inf_cnt = [], [], 0
        for rt in unit_rts:
            if abs(rt + 1) < mp.mpf("1e-10"):
                inf_cnt += 1
            else:
                yk = ((rt - 1) / (mp.mpc(0, 1) * (rt + 1))).real
                sk = (mp.mpf(a0_s) / b0_s) * yk
                assert sk < 0 or sk > 1, f"Unit root inside arc ({arc_mode}): sk={sk}"
                if sk < 0:
                    s_neg.append(-sk)
                else:
                    s_gt1.append(sk - 1)
        extra_p_in = []
        while inf_cnt >= 2:
            extra_p_in.append(mp.mpc(-1))
            inf_cnt -= 2
        quad_factors = []
        while len(s_neg) >= 2:
            a1, a2 = s_neg.pop(), s_neg.pop()
            u0 = mp.sqrt(a1 * a2)
            u1 = mp.sqrt((1 + a1) * (1 + a2))
            v0 = abs(mp.sqrt(a1 * (1 + a2)) - mp.sqrt(a2 * (1 + a1)))
            quad_factors.append(([u0, u1 - u0], [v0]))
        while len(s_gt1) >= 2:
            b1, b2 = s_gt1.pop(), s_gt1.pop()
            u0 = mp.sqrt((1 + b1) * (1 + b2))
            u1 = mp.sqrt(b1 * b2)
            v0 = abs(mp.sqrt(b1 * (1 + b2)) - mp.sqrt(b2 * (1 + b1)))
            quad_factors.append(([u0, u1 - u0], [v0]))
        if len(s_neg) == 1 and len(s_gt1) == 1:
            a, b = s_neg.pop(), s_gt1.pop()
            u0 = mp.sqrt(a * (1 + b))
            u1 = mp.sqrt((1 + a) * b)
            v0 = mp.sqrt(1 + (u1 - u0) ** 2)
            quad_factors.append(([u0, u1 - u0], [v0]))
        elif inf_cnt == 1 and len(s_neg) == 1:
            a = s_neg.pop()
            inf_cnt -= 1
            quad_factors.append(([mp.sqrt(a), mp.sqrt(a + 1) - mp.sqrt(a)], [mp.sqrt(a + 1) - mp.sqrt(a)]))
        elif inf_cnt == 1 and len(s_gt1) == 1:
            b = s_gt1.pop()
            inf_cnt -= 1
            quad_factors.append(([mp.sqrt(b + 1), mp.sqrt(b) - mp.sqrt(b + 1)], [mp.sqrt(b + 1) - mp.sqrt(b)]))
        assert not s_neg and not s_gt1 and inf_cnt == 0
        U_s, V_s, w_s = [mp.mpf(1)], [], [mp.mpf(0), mp.mpf(1), mp.mpf(-1)]
        for u_f, v_f in quad_factors:
            new_U = poly_sub_r(poly_mul_r(U_s, u_f), poly_mul_r(w_s, poly_mul_r(V_s, v_f)) if V_s else [])
            new_V = poly_add_r(poly_mul_r(U_s, v_f), poly_mul_r(V_s, u_f) if V_s else [])
            U_s, V_s = new_U, new_V
        m_half = len(quad_factors)
        p_num = [mp.mpc(-a0_s), mp.mpc(a0_s)]
        p_den = [mp.mpc(0, b0_s), mp.mpc(0, b0_s)]
        if m_half == 0:
            P_U, P_V = [mp.mpc(1)], []
        else:
            P_U = [mp.mpc(0)]
            for k, cf in enumerate(U_s):
                P_U = poly_add_c(P_U, [cf * c for c in poly_mul_c(poly_pow_c(p_num, k), poly_pow_c(p_den, m_half - k))])
            P_V = [mp.mpc(0)]
            for k, cf in enumerate(V_s):
                P_V = poly_add_c(P_V, [cf * c for c in poly_mul_c(poly_pow_c(p_num, k), poly_pow_c(p_den, m_half - 1 - k))])
            P_V = [pv_scale * c for c in P_V]
        in_rts = list(in_rts) + extra_p_in

    P_in = [mp.mpc(1)]
    for rt in in_rts:
        P_in = poly_mul_c(P_in, [-rt, mp.mpc(1)])
    P_raw = poly_mul_c(P_U, P_in)
    Q_raw = poly_mul_c(P_V, P_in) if P_V else []

    def eval_c(poly, z):
        v, zp = mp.mpc(0), mp.mpc(1)
        for cf in poly:
            v += cf * zp
            zp *= z
        return v

    zt = mp.exp(1j * th_test)
    ft = mp.mpf(c0_try.numerator) / c0_try.denominator + sum(
        (mp.mpf(u_list[r - 1]) / denom_in) * mp.cos(r * th_test)
        + (mp.mpf(v_list[r - 1]) / denom_in) * mp.sin(r * th_test)
        for r in range(1, R_eff + 1)
    )
    dt = 2 * ha * zt.real + 2 * hb * zt.imag + g
    rhst = abs(eval_c(P_raw, zt)) ** 2 + (dt * abs(eval_c(Q_raw, zt)) ** 2 if Q_raw else 0)
    sc_mp = mp.sqrt(ft / rhst)
    P_pairs = [(int(mp.nint((c * sc_mp).real * D_pq)), int(mp.nint((c * sc_mp).imag * D_pq))) for c in P_raw]
    Q_pairs = [(int(mp.nint((c * sc_mp).real * D_pq)), int(mp.nint((c * sc_mp).imag * D_pq))) for c in Q_raw]

    D2 = D_pq * D_pq
    assert D2 % (2 * denom_in) == 0, f"D2={D2} not div by 2*denom_in={2*denom_in}"
    hsc = D2 // (2 * denom_in)
    p0, ps = trig_sq_fast_int(P_pairs)
    q0, qs = trig_sq_fast_int(Q_pairs)
    m0, ms = mul_lin_trig_fast_int(ha, hb, g, q0, qs)
    t0_int = p0 + m0
    ts = pair_add_int(ps, ms)
    err = trig_err_l1_fast_int(hsc, ts, u_list, v_list)
    return P_pairs, Q_pairs, t0_int + 2 * err


def build_p6_envelope_cert():
    """
    Build deg-4 E_trig(t) in the P=6 trig basis cos/sin(k * alpha6 * t) (D_E = 10^4)
    for lam = 1/2, achieving min_g >= 0.9997 and K_grid = 16!
    """
    lam = float(LAM_FR)
    alpha6_f = float(ALPHA6_RAT)
    t = np.linspace(0.0, 2.0, 4001)
    Phi = np.zeros((len(t), 1 + 2 * DEG_E))
    Phi[:, 0] = 1.0
    for k in range(1, DEG_E + 1):
        Phi[:, k] = np.cos(k * alpha6_f * t)
        Phi[:, DEG_E + k] = np.sin(k * alpha6_f * t)
    w = np.exp(-lam * t)
    WPhi = w[:, None] * Phi
    c = np.zeros(2 + 2 * DEG_E)
    c[0] = 1.0
    res = linprog(
        c,
        A_ub=np.vstack([np.hstack([np.zeros((len(t), 1)), WPhi]), np.hstack([-np.ones((len(t), 1)), -WPhi])]),
        b_ub=np.concatenate([np.ones(len(t)), -np.ones(len(t))]),
        bounds=[(0.0, None)] + [(None, None)] * (1 + 2 * DEG_E),
        method="highs",
        options={"time_limit": 15.0},
    )
    assert res.status == 0, f"E_trig LP failed: {res.status}"
    raw = res.x[1:]
    # Shift down slightly so 1 - max(g) >= 1.8e-4 -> K_grid = 16 passes cleanly!
    e0_num = int(round((raw[0] - 2.0e-4) * D_E))
    aE_num = [int(round(raw[k] * D_E)) for k in range(1, DEG_E + 1)]
    bE_num = [int(round(raw[DEG_E + k] * D_E)) for k in range(1, DEG_E + 1)]

    tf = np.linspace(0.0, 2.0, 40001)
    Ef = np.full_like(tf, e0_num / D_E)
    for k in range(1, DEG_E + 1):
        Ef += (aE_num[k - 1] / D_E) * np.cos(k * alpha6_f * tf) + (bE_num[k - 1] / D_E) * np.sin(k * alpha6_f * tf)
    gf = np.exp(-lam * tf) * Ef
    if float(np.max(gf)) > 1.0 - 1.6e-4:
        sh = int(ceil((float(np.max(gf)) - (1.0 - 2.0e-4)) * D_E))
        e0_num -= sh
        Ef -= sh / D_E
        gf = np.exp(-lam * tf) * Ef

    # Exact rational coeffs of H_neg(z) = B_up - (alpha6*E'(z) - (1/2)*E(z)) >= 0 over D_H = 10^10
    D_H = 10**10
    D_pq_env = 10**6
    u_H = [500000 * aE_num[k - 1] - k * ALPHA6_NUM * bE_num[k - 1] for k in range(1, DEG_E + 1)]
    v_H = [500000 * bE_num[k - 1] + k * ALPHA6_NUM * aE_num[k - 1] for k in range(1, DEG_E + 1)]
    ys = np.linspace(0.0, 7.0 / 4.0, 40001)
    ths = 2.0 * np.arctan(ys)
    deriv_arc = np.full_like(ths, -(500000 * e0_num) / D_H)
    for k in range(1, DEG_E + 1):
        deriv_arc -= (u_H[k - 1] / D_H) * np.cos(k * ths) + (v_H[k - 1] / D_H) * np.sin(k * ths)
    max_deriv_arc = float(np.max(deriv_arc))
    B_up_base = Fraction(int(ceil((max(0.0, max_deriv_arc) + 3e-4) * D_WM)), D_WM)
    c0_H_base = B_up_base + Fraction(500000 * e0_num, D_H)
    P_env, Q_env, tot_H = arc_trig_sos_raw(c0_H_base, u_H, v_H, "G", D_pq=D_pq_env, denom_in=D_H)
    D2_env = D_pq_env * D_pq_env  # 10^12
    sc_wm_env = D2_env // D_WM    # 10^6
    rhs_B = tot_H - 50000000 * e0_num
    B_up_num = max(1, (rhs_B + sc_wm_env - 1) // sc_wm_env)
    assert tot_H <= (B_up_num * 10000 + 500000 * e0_num) * 100

    B_up_f = B_up_num / D_WM
    gap_min = 1.0 - float(np.max(gf))
    K_grid = 16
    while K_grid < 256 and (B_up_f + 1e-4) / K_grid + 5e-5 >= gap_min:
        K_grid *= 2

    L1_E = abs(e0_num) + sum(abs(a) + abs(b) for a, b in zip(aE_num, bE_num))
    L_E_d = sum(k * (abs(a) + abs(b)) for k, (a, b) in enumerate(zip(aE_num, bE_num), 1))
    L_E_d2 = sum(k * k * (abs(a) + abs(b)) for k, (a, b) in enumerate(zip(aE_num, bE_num), 1))
    L_E_lip = sum(w_k * (abs(a) + abs(b)) for w_k, (a, b) in zip((1, 3, 4, 6), zip(aE_num, bE_num)))
    assert L1_E <= 6 * D_E, f"L1_E={L1_E/D_E} > 6"
    assert L_E_d <= 6 * D_E, f"L_E_d={L_E_d/D_E} > 6"
    assert L_E_d2 <= 8 * D_E, f"L_E_d2={L_E_d2/D_E} > 8"
    assert L_E_lip <= 20 * D_E, f"L_E_lip={L_E_lip/D_E} > 20"

    # Mirror Lean's exact integer box-interval check on K_grid anchors!
    D_box = 10**6
    D_tay = 479001600
    polyC = [479001600, 0, -239500800, 0, 19958400, 0, -665280, 0, 11880, 0, -132, 0, 1]
    polyS = [0, 479001600, 0, -79833600, 0, 3991680, 0, -95040, 0, 1320, 0, -12]
    polyE = [479001600, -479001600, 239500800, -79833600, 19958400, -3991680, 665280, -95040, 11880, -1320, 132, -12, 1]

    def pEvalBox(xN, xD, p):
        if not p:
            return (0, 0)
        lo, hi = pEvalBox(xN, xD, p[1:])
        return (p[0] + (xN * lo) // xD, p[0] + (xN * hi + xD - 1) // xD)

    def scBox(Ds, b):
        return ((b[0] * D_box) // Ds, (b[1] * D_box + Ds - 1) // Ds)

    def bAdd(a, b): return (a[0] + b[0], a[1] + b[1])
    def bSub(a, b): return (a[0] - b[1], a[1] - b[0])
    def bMul(a, b):
        ps = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
        return (min(ps) // D_box, (max(ps) + D_box - 1) // D_box)
    def bScE(cf, a):
        ps = (cf*a[0], cf*a[1])
        return (min(ps) // D_E, (max(ps) + D_E - 1) // D_E)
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

    w6B = (scBox(D6_NUM, (C6_NUM, C6_NUM)), scBox(D6_NUM, (S6_NUM, S6_NUM)))
    ebB = scBox(E_BASE_DEN, (E_BASE_NUM, E_BASE_NUM))
    while K_grid <= 128:
        thresh = D_box - ((B_up_num + 100) + K_grid - 1) // K_grid - 40
        ok = True
        for j in range(K_grid):
            cB = scBox(D_tay, pEvalBox(j * ALPHA6_NUM, K_grid * 1000000, polyC))
            sB = scBox(D_tay, pEvalBox(j * ALPHA6_NUM, K_grid * 1000000, polyS))
            eB = scBox(D_tay, pEvalBox(j, K_grid * 2, polyE))
            g1 = bMul(eB, bFuncE((cB, sB)))
            g2 = bMul(bMul(ebB, eB), bFuncE(bQMul(w6B, (cB, sB))))
            if g1[1] > thresh or g2[1] > thresh:
                ok = False
                break
        if ok:
            break
        K_grid *= 2
    assert ok, "Lean box check failed for E_trig!"

    print(
        f"P=6 lam=1/2 E_trig (deg={DEG_E}, D_E={D_E}): max_g={float(np.max(gf)):.6f} min_g={float(np.min(gf)):.6f} "
        f"B_up={B_up_f:.5f} K_grid={K_grid} L1={L1_E/D_E:.2f} L'={L_E_d/D_E:.2f} L''={L_E_d2/D_E:.2f} L_lip={L_E_lip/D_E:.2f}",
        flush=True,
    )
    return {
        "deg_E": DEG_E,
        "D_E": D_E,
        "e0_E_num": e0_num,
        "aE_num": aE_num,
        "bE_num": bE_num,
        "D_pq_env": D_pq_env,
        "B_up_num": B_up_num,
        "K_grid": K_grid,
        "P_env": [[a, b] for a, b in P_env],
        "Q_env": [[a, b] for a, b in Q_env],
        "max_g": float(np.max(gf)),
        "min_g": float(np.min(gf)),
    }


def make_plain_lap_solver(R, env_data, n_u=161, n_t=321, n_gon=32):
    sigma = -float(LAM_FR)
    thetas = np.arange(1, R + 1) / float(P_GLOBAL)
    I0 = float(np.real(I_hat_z(sigma)))
    I_vals = np.array([I_hat_z(sigma + 2j * np.pi * th) for th in thetas])
    I_abs, I_re, I_im = np.abs(I_vals), np.real(I_vals), np.imag(I_vals)

    u_grid = np.linspace(0.0, 1.0, n_u)
    C_u = np.cos(2.0 * np.pi * np.outer(u_grid, thetas))
    t_max = (6.0 / np.pi) * np.arctan(7.0 / 4.0)
    t_grid = np.linspace(0.0, t_max, n_t)
    th_grid = (np.pi / 3.0) * t_grid
    E_grid = np.full_like(th_grid, env_data["e0_E_num"] / D_E)
    for k in range(1, DEG_E + 1):
        E_grid += (env_data["aE_num"][k - 1] / D_E) * np.cos(k * th_grid) + (env_data["bE_num"][k - 1] / D_E) * np.sin(k * th_grid)
    C_t = np.cos(np.outer(th_grid, np.arange(1, R + 1)))
    S_t = np.sin(np.outer(th_grid, np.arange(1, R + 1)))
    phis = 2.0 * np.pi * np.arange(n_gon) / n_gon
    scale = 2.0 * np.cos(np.pi / n_gon)
    c_phis, s_phis = np.cos(phis), np.sin(phis)
    cache = {}

    def solve(cones, return_x=False):
        key = tuple(sorted(cones.items()))
        if not return_x and key in cache:
            return cache[key]
        cl = sorted(cones.keys())
        C_cnt = len(cl)
        nv = 2 + 4 * R + 2 * C_cnt
        c = np.zeros(nv)
        c[1] = 1.0
        A_eq = np.zeros((1, nv))
        A_eq[0, 0] = -I0
        A_eq[0, 1] = 1.0
        for r in range(1, R + 1):
            if r not in cones:
                A_eq[0, 2 + r - 1] = -2.0 * I_abs[r - 1]
        A_eq[0, 2 + 2 * R : 2 + 3 * R] = I_re
        A_eq[0, 2 + 3 * R : 2 + 4 * R] = I_im
        for i, r in enumerate(cl):
            A_eq[0, 2 + 4 * R + i] = -I_re[r - 1]
            A_eq[0, 2 + 4 * R + C_cnt + i] = -I_im[r - 1]
        A1 = np.zeros((n_u, nv))
        A1[:, 0] = -1.0
        A1[:, 2 : 2 + R] = -2.0 * C_u
        A1[:, 2 + R : 2 + 2 * R] = 2.0 * C_u
        A2 = np.zeros((n_t, nv))
        A2[:, 0] = 1.0
        A2[:, 1] = -E_grid
        for r in range(1, R + 1):
            if r not in cones:
                A2[:, 2 + r - 1] = 2.0
        A2[:, 2 + 2 * R : 2 + 3 * R] = -C_t
        A2[:, 2 + 3 * R : 2 + 4 * R] = -S_t
        for i, r in enumerate(cl):
            A2[:, 2 + 4 * R + i] = C_t[:, r - 1]
            A2[:, 2 + 4 * R + C_cnt + i] = S_t[:, r - 1]
        A3 = np.zeros((R * n_gon, nv))
        for i in range(R):
            A3[i * n_gon : (i + 1) * n_gon, 2 + R + i] = -scale
            A3[i * n_gon : (i + 1) * n_gon, 2 + 2 * R + i] = c_phis
            A3[i * n_gon : (i + 1) * n_gon, 2 + 3 * R + i] = s_phis
        blocks = [A1, A2, A3]
        if C_cnt > 0:
            A4 = np.zeros((2 * C_cnt, nv))
            for i, r in enumerate(cl):
                (x1, y1, d1), (x2, y2, d2) = cones[r]
                A4[2 * i, 2 + r - 1] = 2.0
                A4[2 * i, 2 + 4 * R + i] = -x1 / d1
                A4[2 * i, 2 + 4 * R + C_cnt + i] = -y1 / d1
                A4[2 * i + 1, 2 + r - 1] = 2.0
                A4[2 * i + 1, 2 + 4 * R + i] = -x2 / d2
                A4[2 * i + 1, 2 + 4 * R + C_cnt + i] = -y2 / d2
            blocks.append(A4)
        bounds = [(0.0, None), (0.0, None)] + [(0.0, None)] * (2 * R) + [(None, None)] * (2 * R + 2 * C_cnt)
        res = linprog(
            c, A_ub=np.vstack(blocks), b_ub=np.zeros(sum(b.shape[0] for b in blocks)),
            A_eq=A_eq, b_eq=np.array([1.0]), bounds=bounds, method="highs", options={"time_limit": 20.0}
        )
        assert res.status == 0, f"Plain LP failed: status={res.status}"
        val = res.fun / 2.0
        cache[key] = val
        return (res.x, val) if return_x else val

    return solve


def make_psd3W_solver(R, RW, env_data):
    """2-stage coarse-to-fine cutting-plane solver for Laplace(1/2) + 3x3 Sylvester PSD Q_r + W(x)."""
    sigma = -float(LAM_FR)
    thetas = np.arange(1, R + 1) / float(P_GLOBAL)
    I0 = float(np.real(I_hat_z(sigma)))
    I_vals = np.array([I_hat_z(sigma + 2j * np.pi * th) for th in thetas])
    I_abs, I_re, I_im = np.abs(I_vals), np.real(I_vals), np.imag(I_vals)

    # Precompute coarse & fine trig matrices once!
    grids = {}
    for tag, (nu, nt, nx, ng) in [("coarse", (161, 321, 161, 32)), ("fine", (361, 721, 361, 64))]:
        ug = np.linspace(0.0, 1.0, nu)
        Cu = np.cos(2.0 * np.pi * np.outer(ug, thetas))
        tmax = (6.0 / np.pi) * np.arctan(7.0 / 4.0)
        tg = np.linspace(0.0, tmax, nt)
        thg = (np.pi / 3.0) * tg
        Eg = np.full_like(thg, env_data["e0_E_num"] / D_E)
        for k in range(1, DEG_E + 1):
            Eg += (env_data["aE_num"][k - 1] / D_E) * np.cos(k * thg) + (env_data["bE_num"][k - 1] / D_E) * np.sin(k * thg)
        Ct = np.cos(np.outer(thg, np.arange(1, R + 1)))
        St = np.sin(np.outer(thg, np.arange(1, R + 1)))
        xmax = (6.0 / np.pi) * np.arctan(7.0 / 12.0)
        xg = np.linspace(0.0, xmax, nx)
        Cx = np.cos(2.0 * np.pi * np.outer(xg, thetas[:RW]))
        Sx = np.sin(2.0 * np.pi * np.outer(xg, thetas[:RW]))
        ph = 2.0 * np.pi * np.arange(ng) / ng
        sc = 2.0 * np.cos(np.pi / ng)
        grids[tag] = (nu, nt, nx, ng, Cu, Eg, Ct, St, Cx, Sx, np.cos(ph), np.sin(ph), sc)

    def solve(cones, fine=True, eig_tol=-2e-7, max_cuts1=90, max_cuts2=35):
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

        def make_base(tag):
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
            blocks = [A1, A2, Aw0, A3]
            if R > RW:
                AD = np.zeros(((R - RW) * ng, nv))
                for k in range(R - RW):
                    ri = RW + k
                    AD[k * ng : (k + 1) * ng, i_wm + ri] = -sc
                    AD[k * ng : (k + 1) * ng, i_u + ri] = cph
                    AD[k * ng : (k + 1) * ng, i_v + ri] = sph
                blocks.append(AD)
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
                blocks.append(A4)
            return np.vstack(blocks)

        cuts = []

        def add_cut(ri, vec):
            v0, v1, v2 = vec
            row = np.zeros(nv)
            row[i_s + ri] = -v0 * v0
            row[i_p + ri] = -v0 * v1
            row[i_q + ri] = -v0 * v2
            row[i_wm + ri] = -2.0 * (v1 * v1 + v2 * v2)
            row[i_u + ri] = -(v2 * v2 - v1 * v1)
            row[i_v + ri] = 2.0 * v1 * v2
            cuts.append(row)

        for ri in range(RW):
            for a in np.linspace(0, np.pi, 18, endpoint=False):
                add_cut(ri, (0.0, np.cos(a), np.sin(a)))
            for s1 in (-1.0, 1.0):
                add_cut(ri, (1.0, s1, 0.0))
                add_cut(ri, (1.0, 0.0, s1))
                add_cut(ri, (1.0, 0.7 * s1, 0.7 * s1))
                add_cut(ri, (1.0, 0.7 * s1, -0.7 * s1))

        bounds = [(None, None), (0.0, None), (None, None)]
        bounds += [(0.0, None)] * (2 * R) + [(None, None)] * (2 * R)
        bounds += [(0.0, 50.0)] * RW + [(-50.0, 50.0)] * (2 * RW) + [(None, None)] * (2 * C_cnt)

        # Stage 1: coarse grid
        base1 = make_base("coarse")
        tol1 = max(eig_tol, -1e-6) if not fine else eig_tol
        min_eig = -1.0
        for _ in range(max_cuts1):
            A_all = np.vstack([base1, np.array(cuts)])
            res = linprog(c, A_ub=A_all, b_ub=np.zeros(A_all.shape[0]), A_eq=A_eq, b_eq=np.array([1.0]),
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
                    add_cut(ri, evec[:, 0])
                    added += 1
                    if ev[1] < tol1:
                        add_cut(ri, evec[:, 1])
                        added += 1
            if added == 0:
                break

        if not fine:
            return res.x, res.fun / 2.0, min_eig

        # Stage 2: fine grid with warm cuts!
        base2 = make_base("fine")
        for _ in range(max_cuts2):
            A_all = np.vstack([base2, np.array(cuts)])
            res = linprog(c, A_ub=A_all, b_ub=np.zeros(A_all.shape[0]), A_eq=A_eq, b_eq=np.array([1.0]),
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
                    add_cut(ri, evec[:, 0])
                    added += 1
            if added == 0:
                break
        return res.x, res.fun / 2.0, min_eig

    return solve


class Node:
    def __init__(self, cones, C_val):
        self.cones = cones
        self.C_val = C_val
        self.psd_val = None
        self.kind = "leaf"
        self.split_r = None
        self.mid_ray = None
        self.children = []


def get_leaves(node):
    if node.kind == "leaf":
        return [node]
    out = []
    for ch in node.children:
        out.extend(get_leaves(ch))
    return out


def grow_tree_psd_guided(R, RW, max_leaves, env_data, split_order=(6, 12, 18, 24, 9, 15), psd_refine_leaves=12, time_budget=180.0):
    """
    Phase 1: Grow (max_leaves - psd_refine_leaves) leaves rapidly via plain Laplace LP.
    Phase 2: Evaluate top candidate leaves with fast PSD3W, then split ONLY the true PSD3W-worst leaf
             using PSD3W to score the top plain-LP candidate splits!
    """
    eval_plain = make_plain_lap_solver(R, env_data, n_u=161, n_t=321, n_gon=32)
    solve_psd = make_psd3W_solver(R, RW, env_data)
    psd_cache = {}

    def eval_psd_fast(cones):
        key = tuple(sorted(cones.items()))
        if key not in psd_cache:
            _, v, _ = solve_psd(cones, fine=False, eig_tol=-1e-6, max_cuts1=75)
            psd_cache[key] = v
        return psd_cache[key]

    root = Node({}, eval_plain({}))
    tg = time.time()
    phase1_target = max(1, max_leaves - psd_refine_leaves)

    # Phase 1: fast plain-LP tree growth
    while (time.time() - tg) < time_budget * 0.4:
        leaves = get_leaves(root)
        leaves.sort(key=lambda nd: -nd.C_val)
        worst = leaves[0]
        if len(leaves) >= phase1_target:
            break
        cands = []
        for r in sorted(worst.cones.keys()):
            e1, e2 = worst.cones[r]
            try:
                mid = nearest_pyth_mid(e1, e2, bias=0.5)
            except AssertionError:
                continue
            c1 = dict(worst.cones); c1[r] = (e1, mid)
            c2 = dict(worst.cones); c2[r] = (mid, e2)
            cands.append(("bisect", r, mid, [c1, c2]))
        if len(leaves) + 3 <= phase1_target:
            for r in split_order:
                if r <= R and r not in worst.cones:
                    cands.append(("split4", r, None, [{**worst.cones, r: q} for q in Q4_STD]))
                    cands.append(("split4_rot", r, None, [{**worst.cones, r: q} for q in Q4_ROT]))
                    break
        best_act, best_score, best_fb = None, 1e9, None
        for tag, r, mid, ch_list in cands:
            if len(leaves) - 1 + len(ch_list) > phase1_target:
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
        worst.children = [Node(cd, cv) for cd, cv in ch_pairs]

    leaves = get_leaves(root)
    print(f"Phase 1 plain-LP tree: {len(leaves)}L, worst_plain={max(nd.C_val for nd in leaves):.6f} ({time.time()-tg:.1f}s)", flush=True)

    # Phase 2: PSD3W-guided refinement!
    if psd_refine_leaves > 0 and len(leaves) < max_leaves:
        while (time.time() - tg) < time_budget:
            leaves = get_leaves(root)
            if len(leaves) >= max_leaves:
                break
            # Evaluate PSD3W lazily on leaves whose plain LP > current best known PSD worst (or top 12)
            leaves.sort(key=lambda nd: -nd.C_val)
            cur_psd_worst = max((nd.psd_val for nd in leaves if nd.psd_val is not None), default=0.0)
            for nd in leaves:
                if nd.psd_val is None and (nd.C_val > cur_psd_worst - 0.0005 or cur_psd_worst == 0.0):
                    nd.psd_val = eval_psd_fast(nd.cones)
                    if nd.psd_val > cur_psd_worst:
                        cur_psd_worst = nd.psd_val
            scored = [nd for nd in leaves if nd.psd_val is not None]
            scored.sort(key=lambda nd: -nd.psd_val)
            worst = scored[0]
            cands = []
            for r in sorted(worst.cones.keys()):
                e1, e2 = worst.cones[r]
                try:
                    mid = nearest_pyth_mid(e1, e2, bias=0.5)
                except AssertionError:
                    continue
                c1 = dict(worst.cones); c1[r] = (e1, mid)
                c2 = dict(worst.cones); c2[r] = (mid, e2)
                cands.append(("bisect", r, mid, [c1, c2]))
            if len(leaves) + 3 <= max_leaves:
                for r in split_order:
                    if r <= R and r not in worst.cones:
                        cands.append(("split4", r, None, [{**worst.cones, r: q} for q in Q4_STD]))
                        cands.append(("split4_rot", r, None, [{**worst.cones, r: q} for q in Q4_ROT]))
                        break
            # Rank candidate actions quickly by plain LP, then PSD-score top 3!
            ranked = []
            for tag, r, mid, ch_list in cands:
                if len(leaves) - 1 + len(ch_list) > max_leaves:
                    continue
                ch_plain = [eval_plain(ch) for ch in ch_list]
                ranked.append((max(ch_plain), tag, r, mid, ch_list, ch_plain))
            ranked.sort(key=lambda t: t[0])
            best_act, best_score, best_fb = None, 1e9, None
            for _, tag, r, mid, ch_list, ch_plain in ranked[:3]:
                ch_psd = [eval_psd_fast(ch) for ch in ch_list]
                mc = max(ch_psd)
                if best_fb is None or mc < best_fb[0]:
                    best_fb = (mc, tag, r, mid, list(zip(ch_list, ch_plain, ch_psd)))
                gain = (worst.psd_val - mc) / (len(ch_list) - 1)
                if gain > 1e-6 and (-gain) < best_score:
                    best_score = -gain
                    best_act = (tag, r, mid, list(zip(ch_list, ch_plain, ch_psd)))
            chosen = best_act if best_act is not None else (best_fb[1:] if best_fb else None)
            if chosen is None:
                break
            tag, r, mid, ch_triples = chosen
            worst.kind, worst.split_r, worst.mid_ray = tag, r, mid
            worst.children = []
            for cd, cp, cpsd in ch_triples:
                ch_nd = Node(cd, cp)
                ch_nd.psd_val = cpsd
                worst.children.append(ch_nd)
            print(
                f"  PSD-refine -> {len(get_leaves(root)):2d}L (split {tag} r={r}: {worst.psd_val:.6f} -> {max(t[2] for t in ch_triples):.6f})",
                flush=True,
            )

    leaves = get_leaves(root)
    print(f"Final grown tree: {len(leaves)}L ({time.time()-tg:.1f}s)", flush=True)
    return root


def build_leaf_cert(R, RW, cones, env_data, solve_psd, solve_plain_fine, I0_ub_num, I_re_num, I_im_num, I_abs_ub_num, use_psd=True, slack_C=0.0):
    e0_E_num = env_data["e0_E_num"]
    aE_num = env_data["aE_num"]
    bE_num = env_data["bE_num"]
    cl = sorted(cones.keys())
    C_cnt = len(cl)

    if use_psd:
        is_tight = slack_C < 0.002
        x, lp_c, min_eig = solve_psd(cones, fine=is_tight, eig_tol=-2e-7 if is_tight else -1e-6)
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
            if sr_f[i] > 1e-6 and wm_num[i] > 0 and (abs(pr_f[i]) > 1e-5 or abs(qr_f[i]) > 1e-5):
                pi = qint(pr_f[i])
                qi = qint(qr_f[i])
                ui = ur_num[i]
                vi = vr_num[i]
                wm0 = wm_num[i]
                best = None
                for dw in (0, 1, 2, 3, 5, 8, 12, 20, 40, 80, 150, 300, 600, 1500):
                    wt = wm0 + dw
                    dt_ = 4 * wt - 2 * ui
                    ft_ = 4 * wt + 2 * ui
                    et_ = -2 * vi
                    den2 = dt_ * ft_ - et_ * et_
                    if dt_ <= 0 or den2 <= 0:
                        continue
                    ns = pi * pi * ft_ - 2 * pi * qi * et_ + qi * qi * dt_
                    st = max(1, (ns + 2 * den2 - 1) // (2 * den2))
                    while (2 * st) * dt_ - pi * pi <= 0 or det3_int(st, pi, qi, wt, ui, vi) < 0:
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

    D_pqK = 10**6 if slack_C > 0.002 else 10**7
    D_pqG = 10**6 if slack_C > 0.002 else 10**7
    D_pqW = 10**6 if slack_C > 0.002 else 10**7

    # 1. Pure-real K(u) SOS on [0, pi/3]
    us = np.linspace(0.0, 1.0, 40001)
    K_vals = np.zeros_like(us)
    for r in range(1, R + 1):
        if diff_w_num[r - 1] != 0:
            K_vals += (diff_w_num[r - 1] / D_COEFF) * np.cos((np.pi / 3.0) * r * us)
    w0_base = Fraction(int(ceil((-float(np.min(K_vals)) + 3e-5) * D_WM)), D_WM)
    PK, QK, tot_K = arc_trig_sos_raw(w0_base, diff_w_num, [0] * R, "K", D_pq=D_pqK, denom_in=D_COEFF)
    assert all(b == 0 for _, b in PK) and all(b == 0 for _, b in QK)
    PKr = [a for a, _ in PK]
    QKr = [a for a, _ in QK]
    sc_wm_K = (D_pqK * D_pqK) // D_WM
    w0_num = (tot_K + sc_wm_K - 1) // sc_wm_K
    assert tot_K <= w0_num * sc_wm_K

    # 2. Complex W(x) <= Wmax SOS on [0, 2*arctan(7/12)] (24*cos + 14*sin - 24 >= 0)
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
        Wmax_base = Fraction(int(ceil((float(np.max(W_vals)) + 3e-5) * D_WM)), D_WM)
        PW, QW, tot_W = arc_trig_sos_raw(Wmax_base, neg_pr, neg_qr, "W", D_pq=D_pqW, denom_in=D_COEFF)
        sc_wm_W = (D_pqW * D_pqW) // D_WM
        Wmax_num = (tot_W + sc_wm_W - 1) // sc_wm_W
        assert tot_W <= Wmax_num * sc_wm_W
    else:
        PW, QW, Wmax_num, D_pqW = [], [], 0, 10**6

    w0eff_num = w0_num + Wmax_num + sum(sr_num)
    assert w0eff_num > 0, f"w0eff_num={w0eff_num} <= 0!"

    # 3. Complex G_laplace SOS on [0, 2*arctan(7/4)]
    sw_int = sum(wp_num[r - 1] for r in range(1, R + 1) if r not in cones)
    C0_num = w0eff_num + 2 * sw_int  # denom 10^6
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
    M_base_num = max(1, int(ceil(float(np.max((C0_f - G_ths + 3e-5) / E_ths)) * D_MBASE)))

    u_G_num = [100 * u_eff_num[r] + (M_base_num * aE_num[r] if r < DEG_E else 0) for r in range(R)]
    v_G_num = [100 * v_eff_num[r] + (M_base_num * bE_num[r] if r < DEG_E else 0) for r in range(R)]
    c0_base_G_int = M_base_num * e0_E_num - 100 * C0_num  # over 10^8
    c0_G_base = Fraction(c0_base_G_int, D_G_COEFF) + Fraction(1, 50000)
    PG, QG, tot_G = arc_trig_sos_raw(c0_G_base, u_G_num, v_G_num, "G", D_pq=D_pqG, denom_in=D_G_COEFF)
    sc_G = (D_pqG * D_pqG) // D_G_COEFF
    rhs_dM = tot_G - c0_base_G_int * sc_G
    denom_dM = 100 * sc_G
    delta_M_num = max(0, (rhs_dM + denom_dM - 1) // denom_dM)
    c0_G_cert = c0_base_G_int + 100 * delta_M_num
    assert tot_G <= c0_G_cert * sc_G

    # Exact ratio check matching Lean 4 checkRatioInt (10^13-cleared, D_coeff=D_wm=10^6, D_I=10^7!)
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

    # Exact Fraction cross-check
    M_fr = Fraction(M_fin_num, D_WM)
    w0eff_fr = Fraction(w0eff_num, D_WM)
    sw_fr = Fraction(sw_int, D_COEFF)
    su_fr = Fraction(su_int, D_COEFF)
    I0_ub = Fraction(I0_ub_num, D_I)
    swI_fr = Fraction(sumWpIabs_int, D_COEFF * D_I)
    BI_fr = Fraction(BI_int, D_COEFF * D_I)
    B_eff = (
        2 * (M_fr - w0eff_fr * I0_ub - 2 * swI_fr + BI_fr)
        - Fraction(2, 10**6) * w0eff_fr
        - Fraction(8, 10**6) * sw_fr
        - Fraction(4, 10**6) * su_fr
    )
    C_k = M_fr + 2 * sw_fr + su_fr
    assert M_fr / (B_eff - C_k / 10**6) == ratio_exact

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


def serialize_tree(node, leaf_certs, R_global, RW_global, env_data, solve_psd, solve_plain_fine, worst_ref_C, I0_ub_num, I_re_num, I_im_num, I_abs_ub_num):
    if node.kind == "leaf":
        idx = len(leaf_certs)
        ref_v = node.psd_val if node.psd_val is not None else node.C_val
        slack = max(0.0, worst_ref_C - ref_v)
        cert_p = build_leaf_cert(
            R_global, RW_global, node.cones, env_data, solve_psd, solve_plain_fine,
            I0_ub_num, I_re_num, I_im_num, I_abs_ub_num, use_psd=True, slack_C=slack,
        )
        # Also compute plain LP exact on tight leaves (or when checking net gain)
        plain_c = solve_plain_fine(node.cones)
        cert_p["plain_lp_C_float"] = float(plain_c)
        # Keep PSD3W whenever active and strictly beats or matches within slack (never collapse!)
        chosen = cert_p
        if not cert_p["psd3_active"] or (cert_p["exact_C_float"] > worst_ref_C + 0.0005 and plain_c < cert_p["exact_C_float"] - 0.0003):
            cert_d = build_leaf_cert(
                R_global, RW_global, node.cones, env_data, solve_psd, solve_plain_fine,
                I0_ub_num, I_re_num, I_im_num, I_abs_ub_num, use_psd=False, slack_C=slack,
            )
            cert_d["plain_lp_C_float"] = float(plain_c)
            if cert_d["exact_C_float"] < cert_p["exact_C_float"]:
                chosen = cert_d
        leaf_certs.append(chosen)
        tag = f"PSD3W(|PW|={len(chosen['PW'])})" if chosen["psd3_active"] else "PLAIN"
        print(
            f"  Leaf {idx:2d} [{tag:14s}]: plain_LP={plain_c:.6f} | LP={chosen['lp_C_float']:.6f} -> EXACT={chosen['exact_C_float']:.6f} "
            f"(d_vs_plain={chosen['exact_C_float']-plain_c:+.6f}, Dpq={chosen['D_pqG']:.0e}, cones={len(chosen['cones'])})",
            flush=True,
        )
        return {"kind": "leaf", "leaf_id": idx}
    elif node.kind in ("split4", "split4_rot"):
        return {
            "kind": node.kind,
            "r": node.split_r,
            "children": [
                serialize_tree(ch, leaf_certs, R_global, RW_global, env_data, solve_psd, solve_plain_fine, worst_ref_C, I0_ub_num, I_re_num, I_im_num, I_abs_ub_num)
                for ch in node.children
            ],
        }
    else:
        e1, e2 = node.cones[node.split_r]
        return {
            "kind": "bisect",
            "r": node.split_r,
            "e1": list(e1),
            "m": list(node.mid_ray),
            "e2": list(e2),
            "left": serialize_tree(node.children[0], leaf_certs, R_global, RW_global, env_data, solve_psd, solve_plain_fine, worst_ref_C, I0_ub_num, I_re_num, I_im_num, I_abs_ub_num),
            "right": serialize_tree(node.children[1], leaf_certs, R_global, RW_global, env_data, solve_psd, solve_plain_fine, worst_ref_C, I0_ub_num, I_re_num, I_im_num, I_abs_ub_num),
        }


def audit_tree_and_certs(tree, leaves, R):
    seen = set()

    def walk(node, active):
        if node["kind"] == "leaf":
            lid = node["leaf_id"]
            assert lid not in seen
            seen.add(lid)
            c = leaves[lid]
            cone_map = {e[0]: (tuple(e[1]), tuple(e[2])) for e in c["cones"]}
            assert cone_map == active, f"Leaf {lid} cone mismatch!"
            assert c["w0_num"] + c["Wmax_num"] + sum(c["sr_num"]) > 0
            for r in range(1, R + 1):
                i = r - 1
                s1, p1, q1 = c["sr_num"][i], c["pr_num"][i], c["qr_num"][i]
                wp1, wm1 = c["wp_num"][i], c["wm_num"][i]
                u1, v1 = c["ur_num"][i], c["vr_num"][i]
                assert wp1 >= 0 and wm1 >= 0 and s1 >= 0
                if s1 == 0:
                    assert p1 == 0 and q1 == 0 and u1 * u1 + v1 * v1 <= (2 * wm1) ** 2
                else:
                    assert 2 * s1 > 0
                    assert (2 * s1) * (4 * wm1 - 2 * u1) - p1 * p1 > 0
                    assert det3_int(s1, p1, q1, wm1, u1, v1) >= 0
                assert c["u_eff_num"][i] == u1 - c["ar_num"][i]
                assert c["v_eff_num"][i] == v1 - c["br_num"][i]
                if r in cone_map:
                    (x1, y1, d1), (x2, y2, d2) = cone_map[r]
                    assert d1 > 0 and d2 > 0
                    assert x1 * x1 + y1 * y1 == d1 * d1 and x2 * x2 + y2 * y2 == d2 * d2
                    assert x1 * y2 - y1 * x2 > 0
                    assert 2 * wp1 * d1 <= c["ar_num"][i] * x1 + c["br_num"][i] * y1
                    assert 2 * wp1 * d2 <= c["ar_num"][i] * x2 + c["br_num"][i] * y2
                else:
                    assert c["ar_num"][i] == 0 and c["br_num"][i] == 0
        elif node["kind"] in ("split4", "split4_rot"):
            r = node["r"]
            Q4 = Q4_STD if node["kind"] == "split4" else Q4_ROT
            assert len(node["children"]) == 4
            for q, ch in zip(Q4, node["children"]):
                walk(ch, {**active, r: q})
        elif node["kind"] == "bisect":
            r = node["r"]
            e1, m, e2 = tuple(node["e1"]), tuple(node["m"]), tuple(node["e2"])
            assert active[r] == (e1, e2)
            assert m[0] ** 2 + m[1] ** 2 == m[2] ** 2 and m[2] > 0
            assert e1[0] * m[1] - e1[1] * m[0] > 0 and m[0] * e2[1] - m[1] * e2[0] > 0
            walk(node["left"], {**active, r: (e1, m)})
            walk(node["right"], {**active, r: (m, e2)})
        else:
            raise ValueError(node["kind"])

    walk(tree, {})
    assert len(seen) == len(leaves)
    print(f"[AUDIT PASS] All {len(leaves)} P=6 Laplace(1/2)+PSD3W leaves verified!", flush=True)


if __name__ == "__main__":
    R_GLOBAL = int(sys.argv[1]) if len(sys.argv) > 1 else 36
    RW_GLOBAL = int(sys.argv[2]) if len(sys.argv) > 2 else 15
    MAX_LEAVES = int(sys.argv[3]) if len(sys.argv) > 3 else 36
    OUT_PATH = sys.argv[4] if len(sys.argv) > 4 else f"cert_p6_r{R_GLOBAL}_lap_psd3W_{MAX_LEAVES}L.json"
    SPLIT_STR = sys.argv[5] if len(sys.argv) > 5 else "6,12,18,24,9,15"
    PSD_REFINE = int(sys.argv[6]) if len(sys.argv) > 6 else max(0, min(12, MAX_LEAVES // 3))
    split_order = tuple(int(x) for x in SPLIT_STR.split(","))

    env_data = build_p6_envelope_cert()
    I0_ub_num, I_re_num, I_im_num, I_abs_ub_num = build_I_table(R_GLOBAL)

    root = grow_tree_psd_guided(R_GLOBAL, RW_GLOBAL, MAX_LEAVES, env_data, split_order=split_order, psd_refine_leaves=PSD_REFINE)
    all_leaves_nd = get_leaves(root)
    worst_ref = max(nd.psd_val if nd.psd_val is not None else nd.C_val for nd in all_leaves_nd)

    solve_psd = make_psd3W_solver(R_GLOBAL, RW_GLOBAL, env_data)
    solve_plain_fine = make_plain_lap_solver(R_GLOBAL, env_data, n_u=361, n_t=721, n_gon=64)
    leaf_certs = []
    tree_json = serialize_tree(
        root, leaf_certs, R_GLOBAL, RW_GLOBAL, env_data, solve_psd, solve_plain_fine, worst_ref,
        I0_ub_num, I_re_num, I_im_num, I_abs_ub_num,
    )
    audit_tree_and_certs(tree_json, leaf_certs, R_GLOBAL)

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

    # MANDATORY ANTI-COLLAPSE GATE!
    assert n_psd_active >= max(1, len(leaf_certs) // 2), f"Anti-Collapse Gate FAILED: only {n_psd_active}/{len(leaf_certs)} active PSD3W!"
    assert worst_exact < worst_plain, f"Anti-Collapse Gate FAILED: exact PSD3W {worst_exact:.6f} >= plain LP {worst_plain:.6f}!"
    print("[ANTI-COLLAPSE GATE PASS] Strictly active PSD3W with positive net gain over plain Laplace LP!", flush=True)

    payload = {
        "P": P_GLOBAL,
        "R": R_GLOBAL,
        "RW": RW_GLOBAL,
        "lam": [LAM_NUM, LAM_DEN],
        "alpha6": [ALPHA6_NUM, ALPHA6_DEN],
        "w6": [C6_NUM, S6_NUM, D6_NUM],
        "e_base": [E_BASE_NUM, E_BASE_DEN],
        "D_coeff": D_COEFF,
        "D_E": D_E,
        "D_Mbase": D_MBASE,
        "D_G_coeff": D_G_COEFF,
        "D_wm": D_WM,
        "D_I": D_I,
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
    with open(OUT_PATH, "w", encoding="utf-8", newline="\n") as f:
        json.dump(payload, f, indent=2)
    print(f"Saved to {OUT_PATH}", flush=True)
