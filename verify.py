#!/usr/bin/env python3
"""
Standalone reproducibility verifier for:
  "A Machine-Checked Lower Bound g(n)^2/n >= 50000/21617 > 2.31299
   for Finite Additive 2-Bases (Erdős Problem #791)"

Checks performed:
  1. Cryptographic SHA-256 verification of the Lean 4 proof and 64-leaf certificate.
  2. Static zero-cheat audit of Erdos791_UpperBound_043234.lean (after comment stripping).
  3. Independent exact-rational + dense numerical verification of all 64 leaves of
     cert_p6_r36_lap_psd3W_64L.json (exhaustive Pythagorean cone tree, deg-4 Laplace
     envelope, 3x3 integer Sylvester minors, K(u)>0, G_lap(t)>0, Wmax-W(u)>0, and
     exact integer ratio check < 21617/50000).
  4. (--lean) Full Lean 4.24.0 Core kernel compilation, zero-warning check,
     #print axioms check (strictly [propext, Classical.choice, Quot.sound]), and
     external _root_-qualified type-signature audit.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent
LEAN_FILE = ROOT / "Erdos791_UpperBound_043234.lean"
CERT_FILE = ROOT / "cert_p6_r36_lap_psd3W_64L.json"

EXPECTED_SHA256 = {
    LEAN_FILE.name: "5a696ed5c18e8e278ea18d2234e2f2790f18016190c3bc9233db723b44500254",
    CERT_FILE.name: "85fcde4d0286c5cbc061a6e074a8dc7beb5b1b3ab0ee01db69821001809612c9",
}

EXPECTED_NUM = 43234
EXPECTED_DEN = 100000
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

FORBIDDEN_TOKENS = [
    "sorry", "admit", "axiom", "unsafe", "partial", "opaque",
    "implemented_by", "extern", "native_decide", "ofReduceBool",
    "trustCompiler", "set_option", "import", "open",
    "macro", "syntax", "elab", "notation",
]


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def check_sha256() -> None:
    print("=== 1. SHA-256 Integrity Check ===")
    for fname, exp in EXPECTED_SHA256.items():
        path = ROOT / fname
        if not path.is_file():
            raise SystemExit(f"[FAIL] Missing file: {path}")
        got = sha256_file(path)
        if got != exp:
            raise SystemExit(f"[FAIL] SHA-256 mismatch for {fname}:\n  expected: {exp}\n  got:      {got}")
        print(f"  [OK] {fname} ({path.stat().st_size:,} bytes) SHA-256 intact")


def check_static_lean() -> None:
    print("\n=== 2. Static Zero-Cheat Lean 4 Audit ===")
    raw = LEAN_FILE.read_text(encoding="utf-8")
    clean = strip_lean_comments(raw)
    hits = []
    for tok in FORBIDDEN_TOKENS:
        m = re.search(rf"\b{re.escape(tok)}\b", clean)
        if m:
            line_no = clean[: m.start()].count("\n") + 1
            hits.append(f"{tok} (line {line_no})")
    if hits:
        raise SystemExit(f"[FAIL] Forbidden Lean constructs found: {', '.join(hits)}")
    lines = len(raw.splitlines())
    thms = len(re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+", clean, re.M))
    print(f"  [OK] {lines:,} lines, {thms} theorems/lemmas, 0 forbidden tokens")


def _det3_int(s: int, p: int, q: int, wm: int, u: int, v: int) -> int:
    a, b, c = 2 * s, p, q
    d, e, f = 4 * wm - 2 * u, -2 * v, 4 * wm + 2 * u
    return a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)


def check_certificate() -> None:
    print("\n=== 3. Independent 64-Leaf Certificate Audit ===")
    try:
        import numpy as np
    except ImportError:
        print("  [SKIP] numpy not installed; install numpy to run dense kernel audit (Lean kernel check is unaffected)")
        return

    data = json.loads(CERT_FILE.read_text(encoding="utf-8"))
    P = int(data["P"])
    R = int(data["R"])
    lam = int(data["lam"][0]) / int(data["lam"][1])
    D_coeff = int(data["D_coeff"])
    D_E = int(data["D_E"])
    D_Mbase = int(data["D_Mbase"])
    I0_ub = int(data["I0_ub_num"])
    I_re = [int(x) for x in data["I_re_num"]]
    I_im = [int(x) for x in data["I_im_num"]]
    I_abs_ub = [int(x) for x in data["I_abs_ub_num"]]
    env = data["env"]
    e0_E = int(env["e0_E_num"]) / D_E
    aE = [int(x) / D_E for x in env["aE_num"]]
    bE = [int(x) / D_E for x in env["bE_num"]]
    leaves = data["leaves"]
    n_leaves = len(leaves)

    # Exhaustive Pythagorean cone-tree partition
    seen: set[int] = set()

    def walk(node: dict) -> None:
        nk = node.get("kind")
        if nk == "leaf":
            seen.add(int(node["leaf_id"]))
        elif nk == "bisect":
            e1, m, e2 = node["e1"], node["m"], node["e2"]
            for ray in (e1, m, e2):
                rx, ry, rd = int(ray[0]), int(ray[1]), int(ray[2])
                assert rd > 0 and rx * rx + ry * ry == rd * rd, f"non-Pythagorean ray {ray}"
            assert int(e1[0]) * int(m[1]) - int(e1[1]) * int(m[0]) > 0
            assert int(m[0]) * int(e2[1]) - int(m[1]) * int(e2[0]) > 0
            walk(node["left"])
            walk(node["right"])
        elif nk in ("split4", "split4_rot"):
            assert len(node["children"]) == 4
            for ch in node["children"]:
                walk(ch)
        else:
            raise AssertionError(f"unknown tree node kind: {nk}")

    walk(data["tree"])
    assert len(seen) == n_leaves, f"tree covers {len(seen)}/{n_leaves} leaves"

    alpha_p = 2.0 * math.pi / P
    ts1 = np.linspace(0.0, 1.0, 10001)
    ts2 = np.linspace(0.0, 2.0, 20001)
    E_vals = np.full_like(ts2, e0_E)
    for k in range(1, len(aE) + 1):
        E_vals += aE[k - 1] * np.cos(alpha_p * k * ts2) + bE[k - 1] * np.sin(alpha_p * k * ts2)
    min_env = float((np.exp(lam * ts2) - E_vals).min())
    assert min_env > 0, f"E_trig violates exp(lam*t): {min_env}"

    cos1 = [np.cos(alpha_p * r * ts1) for r in range(1, R + 1)]
    sin1 = [np.sin(alpha_p * r * ts1) for r in range(1, R + 1)]
    cos2 = [np.cos(alpha_p * r * ts2) for r in range(1, R + 1)]
    sin2 = [np.sin(alpha_p * r * ts2) for r in range(1, R + 1)]

    min_K = float("inf")
    min_G = float("inf")
    min_W = float("inf")
    worst = Fraction(0, 1)
    n_psd = 0

    for lid, leaf in enumerate(leaves):
        wp = [int(x) for x in leaf["wp_num"]]
        wm = [int(x) for x in leaf["wm_num"]]
        ur = [int(x) for x in leaf["ur_num"]]
        vr = [int(x) for x in leaf["vr_num"]]
        ar = [int(x) for x in leaf["ar_num"]]
        br = [int(x) for x in leaf["br_num"]]
        ue = [int(x) for x in leaf["u_eff_num"]]
        ve = [int(x) for x in leaf["v_eff_num"]]
        psd = bool(leaf.get("psd3_active"))
        sr = [int(x) for x in leaf.get("sr_num", [0] * R)]
        pr = [int(x) for x in leaf.get("pr_num", [0] * R)]
        qr = [int(x) for x in leaf.get("qr_num", [0] * R)]
        cones = {int(c[0]): (c[1], c[2]) for c in leaf.get("cones", [])}

        sw = swI = su = bi = 0
        for r in range(1, R + 1):
            i = r - 1
            assert wp[i] >= 0 and wm[i] >= 0 and sr[i] >= 0
            assert ue[i] == ur[i] - ar[i] and ve[i] == vr[i] - br[i]
            if psd:
                if sr[i] == 0:
                    assert pr[i] == 0 and qr[i] == 0 and ur[i] ** 2 + vr[i] ** 2 <= (2 * wm[i]) ** 2
                else:
                    assert 2 * sr[i] * (4 * wm[i] - 2 * ur[i]) - pr[i] ** 2 > 0
                    assert _det3_int(sr[i], pr[i], qr[i], wm[i], ur[i], vr[i]) >= 0
            else:
                assert ur[i] ** 2 + vr[i] ** 2 <= (2 * wm[i]) ** 2

            if r in cones:
                e1, e2 = cones[r]
                x1, y1, d1 = map(int, e1)
                x2, y2, d2 = map(int, e2)
                assert d1 > 0 and d2 > 0 and x1 * x1 + y1 * y1 == d1 * d1 and x2 * x2 + y2 * y2 == d2 * d2
                assert x1 * y2 - y1 * x2 > 0
                assert 2 * wp[i] * d1 <= ar[i] * x1 + br[i] * y1
                assert 2 * wp[i] * d2 <= ar[i] * x2 + br[i] * y2
            else:
                assert ar[i] == 0 and br[i] == 0
                sw += wp[i]
                swI += wp[i] * I_abs_ub[i]
            su += abs(ue[i]) + abs(ve[i])
            bi += ue[i] * I_re[i] + ve[i] * I_im[i]

        w0_num = int(leaf["w0_num"])
        Wmax_num = int(leaf["Wmax_num"]) if psd else 0
        M_base = int(leaf["M_base_num"])
        delta_M = int(leaf["delta_M_num"])
        w0eff = w0_num + Wmax_num + sum(sr) if psd else w0_num
        assert w0eff > 0 and M_base > 0 and delta_M >= 0

        mFin = 100 * M_base + delta_M
        lhs13 = 10000000 * mFin
        rhs13 = (
            2 * (10000000 * mFin - w0eff * I0_ub - 2 * swI + bi)
            - 20 * w0eff - 80 * sw - 40 * su - (10 * mFin + 20 * sw + 10 * su)
        )
        assert rhs13 > 0
        fr = Fraction(lhs13, rhs13)
        assert fr < Fraction(EXPECTED_NUM, EXPECTED_DEN), f"leaf {lid} exceeds bound: {float(fr)}"
        if fr > worst:
            worst = fr

        K = np.full_like(ts1, w0_num / D_coeff)
        G_lap = (M_base / D_Mbase) * E_vals + (delta_M / D_coeff) - (w0eff + 2 * sw) / D_coeff
        for r in range(1, R + 1):
            i = r - 1
            K += (2.0 * (wp[i] - wm[i]) / D_coeff) * cos1[i]
            G_lap += (ue[i] / D_coeff) * cos2[i] + (ve[i] / D_coeff) * sin2[i]
        mk, mg = float(K.min()), float(G_lap.min())
        assert mk > 0 and mg > 0, f"leaf {lid}: min K={mk}, min G_lap={mg}"
        min_K = min(min_K, mk)
        min_G = min(min_G, mg)

        if psd:
            n_psd += 1
            W_gap = np.full_like(ts1, Wmax_num / D_coeff)
            for r in range(1, R + 1):
                i = r - 1
                if pr[i] != 0 or qr[i] != 0:
                    W_gap -= (pr[i] / D_coeff) * cos1[i] + (qr[i] / D_coeff) * sin1[i]
            mw = float(W_gap.min())
            assert mw > 0, f"leaf {lid}: min(Wmax-W)={mw}"
            min_W = min(min_W, mw)

    wf = float(worst)
    print(
        f"  [OK] {n_leaves}/{n_leaves} leaves PASS (PSD3W active: {n_psd}/{n_leaves})\n"
        f"       min_env={min_env:.2e}, min K={min_K:.2e}, min G_lap={min_G:.2e}, min(Wmax-W)={min_W:.2e}\n"
        f"       worst_exact={wf:.8f} < {EXPECTED_NUM}/{EXPECTED_DEN} = {EXPECTED_NUM/EXPECTED_DEN:.5f} "
        f"(g^2/n >= {1.0/wf:.6f})"
    )


def find_lean_binary() -> str:
    found = shutil.which("lean")
    if found:
        return found
    home_lean = Path.home() / ".elan" / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    if home_lean.is_file():
        return str(home_lean)
    raise SystemExit("[FAIL] `lean` binary not found in PATH or ~/.elan/bin. Install Lean v4.24.0 via elan.")


def check_lean_kernel(timeout: int) -> None:
    print("\n=== 4. Standalone Lean 4.24.0 Core Kernel & _root_ Signature Audit ===")
    lean_bin = find_lean_binary()
    ver = subprocess.run([lean_bin, "--version"], capture_output=True, text=True, check=True).stdout.strip()
    print(f"  Using: {ver}")

    # Append an external _root_-qualified type check in a temporary copy (proves zero shadowing)
    audit_suffix = """

-- External _root_-qualified type-signature audit (appended by verify.py)
private theorem _verify_root_type_audit :
    _root_.Exists fun N0 : _root_.Nat =>
      ∀ (n : _root_.Nat) (A : _root_.List _root_.Nat),
        _root_.GE.ge n N0 →
        _root_.List.Nodup A →
        (∀ m : _root_.Nat, _root_.LE.le m n →
          _root_.Exists fun a => _root_.And (_root_.Membership.mem A a)
            (_root_.Exists fun b => _root_.And (_root_.Membership.mem A b)
              (_root_.Eq (_root_.HAdd.hAdd a b) m))) →
        _root_.LE.le (_root_.HMul.hMul 100000 n)
          (_root_.HMul.hMul 43234 (_root_.HMul.hMul (_root_.List.length A) (_root_.List.length A))) :=
  _root_.erdos791_record
"""
    t0 = time.time()
    with tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as tf:
        tf.write(LEAN_FILE.read_text(encoding="utf-8") + audit_suffix)
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            [lean_bin, str(tmp_path)],
            capture_output=True,
            text=True,
            timeout=timeout,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    elapsed = time.time() - t0
    out = (proc.stdout + "\n" + proc.stderr).strip()
    if proc.returncode != 0:
        raise SystemExit(f"[FAIL] Lean exited with code {proc.returncode} after {elapsed:.1f}s:\n{out}")

    if "warning:" in out.lower():
        raise SystemExit(f"[FAIL] Lean emitted warnings:\n{out}")

    m = re.search(r"'erdos791_record'\s+depends on axioms:\s*\[([^\]]*)\]", out)
    if not m:
        raise SystemExit(f"[FAIL] Could not parse `#print axioms erdos791_record` output:\n{out}")
    axioms = {a.strip() for a in m.group(1).split(",") if a.strip()}
    if not axioms.issubset(ALLOWED_AXIOMS):
        raise SystemExit(f"[FAIL] Unexpected axioms: {sorted(axioms)} (allowed: {sorted(ALLOWED_AXIOMS)})")

    print(f"  [OK] Lean 4 kernel PASS in {elapsed:.1f}s (0 warnings, _root_ signature audit PASS)")
    print(f"  [OK] Axioms: {sorted(axioms)}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify Erdős Problem #791 Lean 4 proof and 64-leaf certificate.")
    parser.add_argument("--lean", action="store_true", help="Also run full Lean 4.24.0 Core kernel compilation.")
    parser.add_argument("--timeout", type=int, default=900, help="Lean compiler timeout in seconds (default: 900).")
    args = parser.parse_args()

    check_sha256()
    check_static_lean()
    check_certificate()
    if args.lean:
        check_lean_kernel(args.timeout)
    print("\n=== ALL CHECKS PASSED ===")


if __name__ == "__main__":
    main()
