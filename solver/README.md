# Certificate Solver Toolkit (`solver/`)

Standalone Python solver scripts that construct the `P=6, R=36, RW=15, lam=1/2` Laplace-tilted Dual-Cone + selective `3x3` Sylvester-minor PSD `Q_r + W(x)` rational certificates (such as `../cert_p6_r36_lap_psd3W_64L.json`).

> **Note:** None of these scripts are part of the trusted computing base. The formal theorem in `../Erdos791_UpperBound_043234.lean` is checked directly from first principles by the Lean 4.24.0 Core kernel with zero dependencies.

## Install
```bash
pip install -r solver/requirements.txt
```

## Files
- `gen_p6_lap_psd3W_certs.py` — Period-6 Laplace (`lam=1/2`) degree-4 `E_trig` envelope, exact rational integral tables, and `3x3` Sylvester-minor PSD certificate builder.
- `gen_p6_lap_psd3W_fast.py` — Sparse CSC HiGHS cutting-plane solver with cone-independent eigenvector warm-start cut pool and exact integer mirror of Lean 4 `EnvAnchorWit`.
- `gen_hybrid_64L_certs.py` — 64-leaf warm-start cone-tree grower + harmonic gating (`max(|p_r|, |q_r|) > 2e-6`) + selective bottleneck water-filling (`min(exact_psd3W, exact_plain_lp)`).
