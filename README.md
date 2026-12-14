# Erdős Problem #791: Machine-Checked Bound $g(n)^2 / n \ge 50000 / 21617 > 2.31299$

[![Verify Lean 4.24.0 Proof](https://github.com/MicaelZaretsky/erdos791-lean4-2313/actions/workflows/verify.yml/badge.svg)](https://github.com/MicaelZaretsky/erdos791-lean4-2313/actions/workflows/verify.yml)
[![Lean 4.24.0](https://img.shields.io/badge/Lean-4.24.0%20Core%20(zero%20Mathlib)-blue)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](./LICENSE)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-teal)](#quick-verification)

A standalone, zero-dependency **Lean 4.24.0 Core** formal proof improving the asymptotic lower bound for **unrestricted finite additive 2-bases** (Rohrbach's problem; [Erdős Problem #791](https://www.erdosproblems.com/791)) from Gang Yu's published 2015 record $g(n)^2/n \ge 2.181\ldots$ ($n(k)/k^2 \le 0.4585$) to:

$$\limsup_{k \to \infty} \frac{n(k)}{k^2} \;\le\; \frac{21617}{50000} \;=\; 0.43234 \qquad\Longleftrightarrow\qquad \liminf_{n \to \infty} \frac{g(n)^2}{n} \;\ge\; \frac{50000}{21617} \;=\; 2.3129944\ldots$$

---

## Main Theorem (Verified Directly by Lean 4.24.0 Core)

In [`Erdos791_UpperBound_043234.lean`](./Erdos791_UpperBound_043234.lean) (zero `import`, zero Mathlib, `8,952` lines, `363` theorems/lemmas, `0` warnings, `0` `set_option`, `0` `native_decide`):

```lean
theorem erdos791_record :
    ∃ N0 : Nat, ∀ (n : Nat) (A : List Nat),
      n ≥ N0 →
      A.Nodup →
      (∀ m : Nat, m ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = m) →
      100000 * n ≤ 43234 * (A.length * A.length) :=
  Erdos791Upper.erdos791_record_tight

#print axioms erdos791_record
-- 'erdos791_record' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Explicit threshold proved inside `Erdos791Upper.erdos791_record_tight`: $N_0 = 3 \cdot 10^{12}$.

---

## Historical Context

| Year | Reference | $\limsup n(k)/k^2 \le$ | $\liminf g(n)^2/n \ge$ | Method |
| :--- | :--- | :---: | :---: | :--- |
| 1937 | H. Rohrbach (*Math. Z.* 42) | `0.4992` | `2.0032` | Combinatorial counting |
| 1960 | L. Moser (*Acta Arith.* 6) | `0.4903` | `2.0396` | First Fourier-analytic method |
| 1969 | Moser, Pounder & Riddell (*JLMS* 44) | `0.4847` | `2.0631` | Refined Fourier moments |
| 1969 | W. Klotz (*Crelle* 238) | `0.4802` | `2.0825` | Hybrid combinatorial–Fourier |
| 2006 | Güntürk & Nathanson (*Acta Arith.* 124) | `0.4789` | `2.0881` | Two-variable Fourier kernel |
| 2015 | **G. Yu (*J. Number Theory* 156)** | **`0.4585`** | **`2.1810`** | Published record (`erdosproblems.com/791`) |
| 2016 | S. M. Alzahrani (M.S. Thesis, Kent State) | `0.45504` | `2.1976` | Unpublished M.S. thesis (advisor: G. Yu) |
| **2026** | **This repository (Lean 4.24.0 Core)** | **`21617/50000 = 0.43234`** | **`2.312994`** | **Period-6 Laplace($\frac{1}{2}$) × 64L Dual-Cone × Selective 3×3 PSD3W** |

> **Note:** On the constructive side, Mrose (1979) achieved $2/7 \approx 0.285714$ ($g^2/n \le 3.5$) and Kohonen (2017) achieved $85/294 \approx 0.289116$ ($g^2/n \le 3.4588$). Continuous primal relaxation barrier: $c^{\ast}_{\mathrm{cont}} \ge 0.4017$ ($g^2/n \le 2.490$).

<p align="center">
  <img src="paper/figures/fig1_record_timeline.png" width="88%" alt="Historical progression of Erdős #791 lower bounds">
</p>

---

## Method Overview

1. **Period-6 Bandwidth ($R = 36$, $\theta_{\max} = 6$) & Adaptive 64-Leaf Pythagorean Dual-Cone:** Phase space of $L_A(z_r)^2$ ($r \in \{6, 12, 18, 24\}$) is partitioned into 64 acute cones bounded by exact integer Pythagorean unit rays $(x, y, d) \in \mathbb{Z}^3$ ($x^2 + y^2 = d^2$, zero square roots), including rotated quadrants `(21, 20, 29)` and active non-multiple-of-6 positive weights on `39/64` leaves.
2. **Single-Sigma Laplace Tilt ($\lambda = 1/2$) + Flat 16-Anchor Box Certification:** Exponential reweighting $\rho_n = (4n-1)/(4n+1)$ suppresses the overflow tail $(n, 2n]$ while preserving a 1D kernel reduction $K(x,y) = e^{-(x+y)/2}\tilde{K}(|x-y|)$ and certifying a degree-4 rational trigonometric lower envelope $E_{\mathrm{trig}}(t) \le e^{t/2}$ via a WHNF-free 16-anchor interval table (`EnvAnchorWit`).
3. **Beyond-LP Selective 3×3 Sylvester-Minor PSD Lifting + Signed Weight Envelope $W(x)$:** Replaces circular Cauchy–Schwarz on negative harmonics ($r \le 15$) with an exact integer 3×3 positive-semidefinite matrix $Q_r$ on $(L_0, \mathrm{Re}\, L_r, \mathrm{Im}\, L_r)$ and folds linear cross-terms into a signed 1D upper bound $W(x) \le W_{\max}$. Deployed selectively via `Option Psd3WData` on the two bottleneck leaves — **`leaf_12`** (`0.43242 -> 0.42900`, $-0.00342$) and **`leaf_57`** (`0.43264 -> 0.43233`, $-0.00030$) — strictly breaking the 64-leaf plain Laplace LP floor (`0.43264`).
4. **Unified Fejér–Riesz–Lukács Unit-Circle Arc SOS in Lean 4 Core:** `checkTrigArcReal` (even cosine kernel $\tilde{K}$) and `checkTrigArcGen` (3-multiplication Gaussian complex cross-correlation for $G_{\mathrm{eff}}$ and $W$), with exact integer final ratio checks (`checkRatioInt`).

<p align="center">
  <img src="paper/figures/fig2_leaf_distribution_psd3w.png" width="92%" alt="64-leaf exact certificate distribution and selective PSD3W drop">
</p>

---

## Quick Verification

### 1. Direct Lean 4.24.0 Kernel Verification (Zero Dependencies)
Install [Lean v4.24.0](https://lean-lang.org/) via `elan` (automatically selected by [`lean-toolchain`](./lean-toolchain)) and run:

```bash
lean Erdos791_UpperBound_043234.lean
```

Expected output (exits with code `0`, `0` warnings, ~6–8 minutes single-threaded on a laptop CPU, ~3–4 minutes on GitHub Actions):
```text
'erdos791_record' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 2. Full Automated Audit (`verify.py`)
```bash
# Fast check (~1s): SHA-256 + static zero-cheat scan + independent 64-leaf certificate audit
python3 verify.py

# Full check: also compiles Lean 4.24.0 + runs external _root_-qualified type-signature audit
python3 verify.py --lean
```

### Cryptographic Digests (SHA-256)
- `Erdos791_UpperBound_043234.lean`: `5a696ed5c18e8e278ea18d2234e2f2790f18016190c3bc9233db723b44500254`
- `cert_p6_r36_lap_psd3W_64L.json`: `85fcde4d0286c5cbc061a6e074a8dc7beb5b1b3ab0ee01db69821001809612c9`

---

## Repository Structure

```text
.
├── Erdos791_UpperBound_043234.lean   # Standalone zero-Mathlib Lean 4.24.0 Core proof (8,952 LOC)
├── cert_p6_r36_lap_psd3W_64L.json    # Exact 64-leaf rational certificate (P=6, R=36, RW=15, lam=1/2)
├── verify.py                         # Independent SHA-256 + static + 64L cert + Lean 4 + _root_ auditor
├── lean-toolchain                    # leanprover/lean4:v4.24.0
├── CITATION.cff                      # Citation metadata (GitHub & Zenodo)
├── LICENSE                           # MIT License
├── .github/workflows/verify.yml      # GitHub Actions CI verifying the Lean 4 proof automatically
├── solver/                           # Standalone Python HiGHS/cutting-plane certificate solvers
│   ├── gen_p6_lap_psd3W_certs.py
│   ├── gen_p6_lap_psd3W_fast.py
│   ├── gen_hybrid_64L_certs.py
│   ├── requirements.txt
│   └── README.md
└── paper/                            # arXiv-ready LaTeX preprint, BibTeX, figures, and PDF preview
    ├── erdos791_preprint.tex
    ├── erdos791_preprint.bib
    ├── erdos791_preprint_preview.pdf
    └── figures/
```

---

## Citation

See [`CITATION.cff`](./CITATION.cff) or cite:

```bibtex
@misc{Zaretsky2026Erdos791,
  author = {Micael Zaretsky},
  title  = {A Machine-Checked Lower Bound $g(n)^2 / n \ge 50000 / 21617 > 2.31299$ for Finite Additive $2$-Bases via Laplace-Tilted Dual-Cone Fourier Analysis and Selective $3\times 3$ Semidefinite Lifting},
  year   = {2026},
  note   = {Standalone Lean 4.24.0 formal proof and 64-leaf rational certificate}
}
```
