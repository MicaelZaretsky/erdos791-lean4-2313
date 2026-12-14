/-
  Erdős Problem #791 — Machine-Checked Asymptotic Upper Bound (Round 6 Final Hybrid Breakthrough)
  Main Theorem (`erdos791_record`):
    For all n ≥ N0 and every finite additive 2-basis A ⊆ Nat covering {0, ..., n},
      100000 * n ≤ 43234 * (A.length * A.length),
    equivalently:
      limsup_{k→∞} n(k)/k^2 ≤ 43234/100000 = 0.432340 < 43310/100000 (Round 6 R4 record),
      liminf_{n→∞} g(n)^2/n ≥ 100000/43234 = 2.312994 > 2.308936.

  Proof Method:
    Period-6 (P=6, R=36, RW=15, theta_max=6.0) Composed Single-Sigma
    Laplace Tilt (lam=1/2, deg-4 P=6 trig lower envelope E_trig certified via discrete-derivative
    Fejér-Riesz-Lukács SOS + WHNF-free 16-anchor EnvAnchorWit interval-box table) x Adaptive Pythagorean
    Dual-Cone Partition (64 leaves) x Hybrid Selective 3x3 Sylvester-Minor PSD Q_r + Signed
    1D Weight Envelope W(x) <= W_max (2/64 active PSD3W bottleneck leaves, remaining
    leaves via fast plain Laplace path skipping W(x) SOS) with 3-mul Gauss fused real-K/complex-G/W SOS.

  Standalone Lean 4.24.0 Core (zero Mathlib, machine-checked, standard axioms only).
-/

namespace Erdos791Upper

/-! ## Section 1: Exact Rational & Gaussian Rational (Qi) Algebra -/

theorem intCast_nonneg {a : Int} (h : (0 : Int) ≤ a) : (0 : Rat) ≤ (a : Rat) := by
  have h0 : ((0 : Int) : Rat) = (0 : Rat) := rfl
  rw [← h0]
  exact Rat.intCast_le_intCast.mpr h

theorem intCast_pos {a : Int} (h : (0 : Int) < a) : (0 : Rat) < (a : Rat) := by
  have hle : (1 : Int) ≤ a := by omega
  have h1 : ((1 : Int) : Rat) ≤ (a : Rat) := Rat.intCast_le_intCast.mpr hle
  have h01 : (0 : Rat) < ((1 : Int) : Rat) := by decide
  grind

theorem natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) := by
  have h : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
  have heq : ((Int.ofNat n) : Rat) = (n : Rat) := rfl
  rw [← heq]
  exact intCast_nonneg h

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  have h : (0 : Int) < Int.ofNat n := Int.ofNat_lt.mpr hn
  have heq : ((Int.ofNat n) : Rat) = (n : Rat) := rfl
  rw [← heq]
  exact intCast_pos h

theorem natCast_le_natCast {a b : Nat} (h : a ≤ b) : (a : Rat) ≤ (b : Rat) := by
  have hi : Int.ofNat a ≤ Int.ofNat b := Int.ofNat_le.mpr h
  exact Rat.intCast_le_intCast.mpr hi

theorem natCast_le_of_rat_le {a b : Nat} (h : (a : Rat) ≤ (b : Rat)) : a ≤ b := by
  have hi : Int.ofNat a ≤ Int.ofNat b := Rat.intCast_le_intCast.mp h
  exact Int.ofNat_le.mp hi

theorem natCast_succ_rat (n : Nat) : ((n + 1 : Nat) : Rat) = (n : Rat) + 1 := by
  have h1 : ((n + 1 : Nat) : Rat) = ((Int.ofNat (n + 1)) : Rat) := rfl
  have h2 : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
  rw [h1, h2, Rat.intCast_add]
  rfl

theorem natCast_add_rat (a b : Nat) : ((a + b : Nat) : Rat) = (a : Rat) + (b : Rat) := by
  have h1 : ((a + b : Nat) : Rat) = ((Int.ofNat (a + b)) : Rat) := rfl
  have h2 : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
  rw [h1, h2, Rat.intCast_add]
  rfl

theorem natCast_mul_rat (a b : Nat) : ((a * b : Nat) : Rat) = (a : Rat) * (b : Rat) := by
  have h1 : ((a * b : Nat) : Rat) = ((Int.ofNat (a * b)) : Rat) := rfl
  have h2 : Int.ofNat (a * b) = Int.ofNat a * Int.ofNat b := rfl
  rw [h1, h2, Rat.intCast_mul]
  rfl

def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => x * ratPow x n

theorem ratPow_zero (x : Rat) : ratPow x 0 = 1 := rfl
theorem ratPow_succ (x : Rat) (n : Nat) : ratPow x (n + 1) = x * ratPow x n := rfl

theorem ratPow_nonneg {x : Rat} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ ratPow x n
  | 0 => by unfold ratPow; grind
  | n + 1 => Rat.mul_nonneg hx (ratPow_nonneg hx n)

theorem ratPow_pos {x : Rat} (hx : 0 < x) : ∀ n : Nat, 0 < ratPow x n
  | 0 => by unfold ratPow; grind
  | n + 1 => Rat.mul_pos hx (ratPow_pos hx n)

theorem ratPow_le_one {x : Rat} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat, ratPow x n ≤ 1
  | 0 => by unfold ratPow; grind
  | n + 1 => by
    rw [ratPow_succ]
    have ih := ratPow_le_one h0 h1 n
    have hn := ratPow_nonneg h0 n
    have h2 : x * ratPow x n ≤ 1 * ratPow x n := by
      have := Rat.mul_le_mul_of_nonneg_left h1 hn
      grind
    grind

theorem ratPow_mono {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) : ∀ n : Nat, ratPow x n ≤ ratPow y n
  | 0 => by unfold ratPow; grind
  | n + 1 => by
    rw [ratPow_succ, ratPow_succ]
    have ih := ratPow_mono hx hxy n
    have hy : 0 ≤ y := by grind
    have h1 : x * ratPow x n ≤ x * ratPow y n := Rat.mul_le_mul_of_nonneg_left ih hx
    have hyn := ratPow_nonneg hy n
    have h2 : x * ratPow y n ≤ y * ratPow y n := by
      have := Rat.mul_le_mul_of_nonneg_left hxy hyn
      grind
    exact Rat.le_trans h1 h2

theorem ratPow_add (x : Rat) : ∀ m n : Nat, ratPow x (m + n) = ratPow x m * ratPow x n
  | 0, n => by simp [ratPow]
  | m + 1, n => by
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, ratPow_succ, ratPow_succ, ratPow_add x m n]
    grind

theorem rat_le_refl (a : Rat) : a ≤ a := by grind

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have hlt : x < 0 := Rat.not_le.mp h
    have hneg : 0 ≤ -x := by grind
    have hmul : 0 ≤ (-x) * (-x) := Rat.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by grind
    grind

theorem rat_le_of_sq_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hlt : y < x := Rat.not_le.mp hxy
    have h1 : 0 < x - y := by grind
    have h2 : 0 < x + y := by grind
    have h3 : 0 < (x - y) * (x + y) := Rat.mul_pos h1 h2
    have h4 : x * x - y * y = (x - y) * (x + y) := by grind
    grind

theorem rat_abs_le_of_sq_le {x y : Rat} (hy : 0 ≤ y) (h : x * x ≤ y * y) : -y ≤ x ∧ x ≤ y := by
  constructor
  · have hneg : (-x) * (-x) ≤ y * y := by
      have : (-x) * (-x) = x * x := by grind
      grind
    have := rat_le_of_sq_le hy hneg
    grind
  · exact rat_le_of_sq_le hy h

theorem rat_sq_le_of_abs_le {x y : Rat} (h1 : -y ≤ x) (h2 : x ≤ y) : x * x ≤ y * y := by
  have ha : 0 ≤ y - x := by grind
  have hb : 0 ≤ y + x := by grind
  have hc : 0 ≤ (y - x) * (y + x) := Rat.mul_nonneg ha hb
  have hd : y * y - x * x = (y - x) * (y + x) := by grind
  grind

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have := Rat.mul_le_mul_of_nonneg_left h hc
  grind

theorem rat_mul_le_mul {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  Rat.le_trans (rat_mul_le_mul_of_nonneg_right hab hc) (Rat.mul_le_mul_of_nonneg_left hcd hb)

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  have hinv : 0 < b⁻¹ := Rat.inv_pos.mpr hb
  exact Rat.mul_nonneg ha (by grind)

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_div_le_div_of_pos {a b c : Rat} (h : a ≤ b) (hc : 0 < c) : a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  have hinv : 0 < c⁻¹ := Rat.inv_pos.mpr hc
  exact rat_mul_le_mul_of_nonneg_right h (by grind)

theorem rat_div_le_iff_le_mul {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    have h2 : a / c * c = a := by rw [Rat.div_def]; have := Rat.inv_mul_cancel c hcne; grind
    grind
  · intro h
    have h1 := rat_div_le_div_of_pos h hc
    have h2 : b * c / c = b := by rw [Rat.div_def]; have := Rat.mul_inv_cancel c hcne; grind
    grind

theorem rat_le_div_iff_mul_le {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hcne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    have h2 : b / c * c = b := by rw [Rat.div_def]; have := Rat.inv_mul_cancel c hcne; grind
    grind
  · intro h
    have h1 := rat_div_le_div_of_pos h hc
    have h2 : a * c / c = a := by rw [Rat.div_def]; have := Rat.mul_inv_cancel c hcne; grind
    grind

theorem rat_le_of_mul_le_mul_left {c a b : Rat} (hc : 0 < c) (h : c * a ≤ c * b) : a ≤ b := by
  have h1 := rat_div_le_div_of_pos h hc
  have hcne : c ≠ 0 := by grind
  have hinv := Rat.mul_inv_cancel c hcne
  have hL : c * a / c = a := by rw [Rat.div_def]; grind
  have hR : c * b / c = b := by rw [Rat.div_def]; grind
  rw [hL, hR] at h1
  exact h1

theorem rat_le_of_mul_le_mul_right {c a b : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b :=
  rat_le_of_mul_le_mul_left hc (by grind)

theorem rat_frac_nonneg {a b : Int} (ha : (0 : Int) ≤ a) (hb : (0 : Int) < b) :
    (0 : Rat) ≤ (a : Rat) / (b : Rat) :=
  rat_div_nonneg (intCast_nonneg ha) (intCast_pos hb)

theorem rat_frac_pos {a b : Int} (ha : (0 : Int) < a) (hb : (0 : Int) < b) :
    (0 : Rat) < (a : Rat) / (b : Rat) :=
  rat_div_pos (intCast_pos ha) (intCast_pos hb)

theorem rat_frac_le {a b c d : Int} (hb : (0 : Int) < b) (hd : (0 : Int) < d)
    (h : a * d ≤ c * b) : (a : Rat) / (b : Rat) ≤ (c : Rat) / (d : Rat) := by
  have hbp : (0 : Rat) < (b : Rat) := intCast_pos hb
  have hdp : (0 : Rat) < (d : Rat) := intCast_pos hd
  have hR := Rat.intCast_le_intCast.mpr h
  rw [Rat.intCast_mul, Rat.intCast_mul] at hR
  have hbd_pos : (0 : Rat) < (b : Rat) * (d : Rat) := Rat.mul_pos hbp hdp
  have hbne : (b : Rat) ≠ 0 := by grind
  have hdne : (d : Rat) ≠ 0 := by grind
  have hcb := Rat.inv_mul_cancel (b : Rat) hbne
  have hcd := Rat.inv_mul_cancel (d : Rat) hdne
  have hL : ((a : Rat) / (b : Rat)) * ((b : Rat) * (d : Rat)) = (a : Rat) * (d : Rat) := by
    rw [Rat.div_def]; grind
  have hRR : ((c : Rat) / (d : Rat)) * ((b : Rat) * (d : Rat)) = (c : Rat) * (b : Rat) := by
    rw [Rat.div_def]; grind
  exact rat_le_of_mul_le_mul_right hbd_pos (by rw [hL, hRR]; exact hR)

theorem int_sq_eq_natAbs_sq (a : Int) : a * a = Int.ofNat a.natAbs * Int.ofNat a.natAbs := by
  cases a with
  | ofNat k => rfl
  | negSucc k => simp [Int.natAbs]; grind

structure Qi where
  re : Rat
  im : Rat
deriving DecidableEq

namespace Qi

def zero : Qi := ⟨0, 0⟩
def one : Qi := ⟨1, 0⟩
def I : Qi := ⟨0, 1⟩
def add (a b : Qi) : Qi := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Qi) : Qi := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : Qi) : Qi := ⟨-a.re, -a.im⟩
def mul (a b : Qi) : Qi := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : Qi) : Qi := ⟨a.re, -a.im⟩
def smul (q : Rat) (a : Qi) : Qi := ⟨q * a.re, q * a.im⟩
def normSq (a : Qi) : Rat := a.re * a.re + a.im * a.im
def dot (a b : Qi) : Rat := a.re * b.re + a.im * b.im

def pow (z : Qi) : Nat → Qi
  | 0 => one
  | n + 1 => mul z (pow z n)

instance : Add Qi := ⟨add⟩
instance : Sub Qi := ⟨sub⟩
instance : Neg Qi := ⟨neg⟩
instance : Mul Qi := ⟨mul⟩

theorem ext {a b : Qi} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp at h1 h2; subst h1; subst h2; rfl

theorem add_re (a b : Qi) : (a + b).re = a.re + b.re := rfl
theorem add_im (a b : Qi) : (a + b).im = a.im + b.im := rfl
theorem sub_re (a b : Qi) : (a - b).re = a.re - b.re := rfl
theorem sub_im (a b : Qi) : (a - b).im = a.im - b.im := rfl
theorem neg_re (a : Qi) : (-a).re = -a.re := rfl
theorem neg_im (a : Qi) : (-a).im = -a.im := rfl
theorem mul_re (a b : Qi) : (a * b).re = a.re * b.re - a.im * b.im := rfl
theorem mul_im (a b : Qi) : (a * b).im = a.re * b.im + a.im * b.re := rfl

theorem add_comm (a b : Qi) : a + b = b + a := ext (by rw [add_re, add_re]; grind) (by rw [add_im, add_im]; grind)
theorem add_assoc (a b c : Qi) : a + b + c = a + (b + c) := ext (by rw [add_re, add_re, add_re, add_re]; grind) (by rw [add_im, add_im, add_im, add_im]; grind)
theorem add_zero (a : Qi) : a + zero = a := ext (by rw [add_re]; change a.re + 0 = a.re; grind) (by rw [add_im]; change a.im + 0 = a.im; grind)
theorem zero_add (a : Qi) : zero + a = a := ext (by rw [add_re]; change 0 + a.re = a.re; grind) (by rw [add_im]; change 0 + a.im = a.im; grind)
theorem mul_comm (a b : Qi) : a * b = b * a := ext (by rw [mul_re, mul_re]; grind) (by rw [mul_im, mul_im]; grind)
theorem mul_assoc (a b c : Qi) : a * b * c = a * (b * c) :=
  ext (by rw [mul_re, mul_re, mul_im, mul_re, mul_re, mul_im]; grind)
      (by rw [mul_im, mul_re, mul_im, mul_im, mul_re, mul_im]; grind)
theorem one_mul (a : Qi) : one * a = a := ext (by rw [mul_re]; change 1 * a.re - 0 * a.im = a.re; grind) (by rw [mul_im]; change 1 * a.im + 0 * a.re = a.im; grind)
theorem mul_one (a : Qi) : a * one = a := ext (by rw [mul_re]; change a.re * 1 - a.im * 0 = a.re; grind) (by rw [mul_im]; change a.re * 0 + a.im * 1 = a.im; grind)
theorem mul_zero (a : Qi) : a * zero = zero := ext (by rw [mul_re]; change a.re * 0 - a.im * 0 = 0; grind) (by rw [mul_im]; change a.re * 0 + a.im * 0 = 0; grind)
theorem zero_mul (a : Qi) : zero * a = zero := ext (by rw [mul_re]; change 0 * a.re - 0 * a.im = 0; grind) (by rw [mul_im]; change 0 * a.im + 0 * a.re = 0; grind)
theorem mul_add (a b c : Qi) : a * (b + c) = a * b + a * c :=
  ext (by rw [mul_re, add_re, add_im, add_re, mul_re, mul_re]; grind)
      (by rw [mul_im, add_re, add_im, add_im, mul_im, mul_im]; grind)
theorem add_mul (a b c : Qi) : (a + b) * c = a * c + b * c :=
  ext (by rw [mul_re, add_re, add_im, add_re, mul_re, mul_re]; grind)
      (by rw [mul_im, add_re, add_im, add_im, mul_im, mul_im]; grind)
theorem mul_sub (a b c : Qi) : a * (b - c) = a * b - a * c :=
  ext (by rw [mul_re, sub_re, sub_im, sub_re, mul_re, mul_re]; grind)
      (by rw [mul_im, sub_re, sub_im, sub_im, mul_im, mul_im]; grind)
theorem sub_mul (a b c : Qi) : (a - b) * c = a * c - b * c :=
  ext (by rw [mul_re, sub_re, sub_im, sub_re, mul_re, mul_re]; grind)
      (by rw [mul_im, sub_re, sub_im, sub_im, mul_im, mul_im]; grind)

theorem smul_add (q : Rat) (a b : Qi) : smul q (a + b) = smul q a + smul q b :=
  ext (by unfold smul; rw [add_re, add_re]; simp; grind) (by unfold smul; rw [add_im, add_im]; simp; grind)
theorem add_smul (q r : Rat) (a : Qi) : smul (q + r) a = smul q a + smul r a :=
  ext (by unfold smul; rw [add_re]; simp; grind) (by unfold smul; rw [add_im]; simp; grind)
theorem sub_smul (q r : Rat) (a : Qi) : smul (q - r) a = smul q a - smul r a :=
  ext (by unfold smul; rw [sub_re]; simp; grind) (by unfold smul; rw [sub_im]; simp; grind)
theorem zero_smul (a : Qi) : smul 0 a = zero :=
  ext (by unfold smul zero; simp) (by unfold smul zero; simp)
theorem one_smul (a : Qi) : smul 1 a = a :=
  ext (by unfold smul; simp) (by unfold smul; simp)
theorem smul_zero (q : Rat) : smul q zero = zero :=
  ext (by unfold smul zero; simp) (by unfold smul zero; simp)
theorem mul_smul_right (a b : Qi) (q : Rat) : a * smul q b = smul q (a * b) :=
  ext (by unfold smul; rw [mul_re, mul_re]; simp; grind) (by unfold smul; rw [mul_im, mul_im]; simp; grind)

theorem pow_zero (z : Qi) : z.pow 0 = one := rfl
theorem pow_succ (z : Qi) (n : Nat) : z.pow (n + 1) = z * z.pow n := rfl

theorem one_pow : ∀ n : Nat, one.pow n = one
  | 0 => rfl
  | n + 1 => by rw [pow_succ, one_pow n, one_mul]

theorem pow_add (z : Qi) : ∀ m n : Nat, z.pow (m + n) = z.pow m * z.pow n
  | 0, n => by simp [pow_zero, one_mul]
  | m + 1, n => by
    have h : m + 1 + n = (m + n) + 1 := by omega
    rw [h, pow_succ, pow_succ, pow_add z m n, mul_assoc]

theorem pow_mul (z : Qi) : ∀ m n : Nat, z.pow (m * n) = (z.pow m).pow n
  | m, 0 => by simp [pow_zero]
  | m, n + 1 => by
    have h : m * (n + 1) = m + m * n := by rw [Nat.mul_succ, Nat.add_comm]
    rw [h, pow_add, pow_succ, pow_mul z m n]

theorem normSq_nonneg (a : Qi) : 0 ≤ a.normSq := by
  unfold normSq
  have h1 := rat_sq_nonneg a.re
  have h2 := rat_sq_nonneg a.im
  grind

theorem normSq_mul (a b : Qi) : (a * b).normSq = a.normSq * b.normSq := by
  unfold normSq; rw [mul_re, mul_im]; grind

theorem normSq_neg (a : Qi) : (-a).normSq = a.normSq := by
  unfold normSq; rw [neg_re, neg_im]; grind

theorem normSq_smul (q : Rat) (a : Qi) : (smul q a).normSq = (q * q) * a.normSq := by
  unfold normSq smul; simp; grind

theorem normSq_pow_one {z : Qi} (hz : z.normSq = 1) : ∀ n : Nat, (z.pow n).normSq = 1
  | 0 => by unfold pow one normSq; grind
  | n + 1 => by rw [pow_succ, normSq_mul, hz, normSq_pow_one hz n]; grind

theorem cauchy_schwarz_sq (a b : Qi) : (dot a b) * (dot a b) ≤ a.normSq * b.normSq := by
  unfold dot normSq
  have h : 0 ≤ (a.re * b.im - a.im * b.re) * (a.re * b.im - a.im * b.re) := rat_sq_nonneg _
  grind

theorem dot_le_of_normSq {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : dot a b ≤ A * B := by
  have hAB : 0 ≤ A * B := Rat.mul_nonneg hA hB
  have h1 : (dot a b) * (dot a b) ≤ a.normSq * b.normSq := cauchy_schwarz_sq a b
  have h2 : a.normSq * b.normSq ≤ (A * A) * (B * B) := by
    have h2a := rat_mul_le_mul_of_nonneg_right ha (normSq_nonneg b)
    have h2b := Rat.mul_le_mul_of_nonneg_left hb (Rat.mul_nonneg hA hA)
    exact Rat.le_trans h2a h2b
  have h3 : (dot a b) * (dot a b) ≤ (A * B) * (A * B) := by
    have heq : (A * A) * (B * B) = (A * B) * (A * B) := by grind
    exact Rat.le_trans h1 (by grind)
  exact rat_le_of_sq_le hAB h3

theorem abs_dot_le_of_normSq {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : -(A * B) ≤ dot a b ∧ dot a b ≤ A * B := by
  constructor
  · have hneg : (-a).normSq ≤ A * A := by rw [normSq_neg]; exact ha
    have h := dot_le_of_normSq hA hB hneg hb
    have hd : dot (-a) b = -(dot a b) := by unfold dot; rw [neg_re, neg_im]; grind
    grind
  · exact dot_le_of_normSq hA hB ha hb

theorem normSq_add_le {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : (a + b).normSq ≤ (A + B) * (A + B) := by
  have hd : dot a b ≤ A * B := dot_le_of_normSq hA hB ha hb
  have hexp : (a + b).normSq = a.normSq + 2 * dot a b + b.normSq := by
    unfold normSq dot; rw [add_re, add_im]; grind
  grind

theorem normSq_sub_le {a b : Qi} {A B : Rat} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a.normSq ≤ A * A) (hb : b.normSq ≤ B * B) : (a - b).normSq ≤ (A + B) * (A + B) := by
  have heq : a - b = a + (-b) := ext (by rw [sub_re, add_re, neg_re]; grind) (by rw [sub_im, add_im, neg_im]; grind)
  rw [heq]
  exact normSq_add_le hA hB ha (by rw [normSq_neg]; exact hb)

theorem pow_unit_diff_le {z w : Qi} {d : Rat} (hz : z.normSq = 1) (hw : w.normSq = 1)
    (hd : 0 ≤ d) (hzw : (z - w).normSq ≤ d * d) :
    ∀ r : Nat, (z.pow r - w.pow r).normSq ≤ ((r : Rat) * d) * ((r : Rat) * d)
  | 0 => by
    have h0 : z.pow 0 - w.pow 0 = zero := ext (by rw [pow_zero, pow_zero, sub_re]; change 1 - 1 = 0; grind)
                                             (by rw [pow_zero, pow_zero, sub_im]; change 0 - 0 = 0; grind)
    rw [h0]; unfold normSq zero; grind
  | r + 1 => by
    have ih := pow_unit_diff_le hz hw hd hzw r
    have hsplit : z.pow (r + 1) - w.pow (r + 1) = z * (z.pow r - w.pow r) + (z - w) * w.pow r := by
      rw [pow_succ, pow_succ, mul_sub, sub_mul]
      exact ext (by rw [sub_re, add_re, sub_re, sub_re]; grind) (by rw [sub_im, add_im, sub_im, sub_im]; grind)
    rw [hsplit]
    have h1 : (z * (z.pow r - w.pow r)).normSq ≤ ((r : Rat) * d) * ((r : Rat) * d) := by
      rw [normSq_mul, hz]; grind
    have h2 : ((z - w) * w.pow r).normSq ≤ d * d := by
      rw [normSq_mul, normSq_pow_one hw r]; grind
    have hr0 : 0 ≤ (r : Rat) * d := Rat.mul_nonneg (natCast_nonneg r) hd
    have h3 := normSq_add_le hr0 hd h1 h2
    have hcast : (((r + 1 : Nat) : Rat) * d) = (r : Rat) * d + d := by
      rw [natCast_succ_rat]; grind
    rw [hcast]
    exact h3

def geomSum (w : Qi) : Nat → Qi
  | 0 => one
  | n + 1 => geomSum w n + w.pow (n + 1)

theorem geomSum_mul (w : Qi) : ∀ n : Nat, (w - one) * geomSum w n = w.pow (n + 1) - one
  | 0 => by
    show (w - one) * one = w * one - one
    rw [mul_one, mul_one]
  | n + 1 => by
    unfold geomSum
    rw [mul_add, geomSum_mul w n, sub_mul, one_mul, ← pow_succ]
    exact ext (by rw [add_re, sub_re, sub_re, sub_re]; grind) (by rw [add_im, sub_im, sub_im, sub_im]; grind)

theorem cheb_step {z : Qi} (hz : z.normSq = 1) (w : Qi) :
    (z * (z * w)).re = 2 * z.re * (z * w).re - w.re := by
  unfold normSq at hz
  rw [mul_re, mul_re, mul_im]
  grind

theorem pow_diff_re {z : Qi} (hz : z.normSq = 1) (a b : Nat) :
    dot (z.pow a) (z.pow b) = (z.pow (if a ≥ b then a - b else b - a)).re := by
  have hcomm : dot (z.pow a) (z.pow b) = dot (z.pow b) (z.pow a) := by unfold dot; grind
  have hge : ∀ x y : Nat, y ≤ x → dot (z.pow x) (z.pow y) = (z.pow (x - y)).re := by
    intro x y hyx
    have hx : x = (x - y) + y := by omega
    rw [hx, pow_add]
    have hy1 := normSq_pow_one hz y
    unfold dot normSq at *
    rw [mul_re, mul_im]
    grind
  by_cases h : a ≥ b
  · simp [h]; exact hge a b h
  · simp [h]; rw [hcomm]; exact hge b a (by omega)

end Qi

/-! ## Section 2: List Int Polynomials & Soundness Lemmas -/

def pSum : List Int → Int
  | [] => 0
  | a :: rest => a + pSum rest

def pTrim : List Int → List Int
  | [] => []
  | a :: rest =>
    match pTrim rest with
    | [] => if a == 0 then [] else [a]
    | r => a :: r

def pAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: pAdd p q

def pSub : List Int → List Int → List Int
  | p, [] => p
  | [], b :: q => (-b) :: pSub [] q
  | a :: p, b :: q => (a - b) :: pSub p q

def pScale (s : Int) : List Int → List Int
  | [] => []
  | a :: p => (s * a) :: pScale s p

def pMul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => pAdd (pScale a q) (0 :: pMul p q)

def pPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => pMul p (pPow p n)

def pAbs : List Int → List Int
  | [] => []
  | a :: rest => Int.ofNat a.natAbs :: pAbs rest

def pEval : List Int → Rat → Rat
  | [], _ => 0
  | a :: p, x => (a : Rat) + x * pEval p x

theorem pEval_nil (x : Rat) : pEval [] x = 0 := rfl
theorem pEval_cons (a : Int) (p : List Int) (x : Rat) : pEval (a :: p) x = (a : Rat) + x * pEval p x := rfl

theorem pEval_trim (p : List Int) (x : Rat) : pEval (pTrim p) x = pEval p x := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    unfold pTrim
    cases h : pTrim rest with
    | nil =>
      rw [h] at ih
      simp [pEval] at ih
      by_cases ha : a == 0
      · simp [ha, pEval]
        have ha0 : a = 0 := beq_iff_eq.mp ha
        subst ha0; rw [← ih]; grind
      · simp [ha, pEval, ih]
    | cons b bs =>
      rw [h] at ih
      rw [pEval_cons, ih]
      rfl

theorem pEval_add (p q : List Int) (x : Rat) : pEval (pAdd p q) x = pEval p x + pEval q x := by
  induction p generalizing q with
  | nil => simp [pAdd, pEval]; grind
  | cons a p ih =>
    cases q with
    | nil => simp [pAdd, pEval]; grind
    | cons b q =>
      simp only [pAdd, pEval, ih, Rat.intCast_add]
      grind

theorem pEval_sub (p q : List Int) (x : Rat) : pEval (pSub p q) x = pEval p x - pEval q x := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [pSub, pEval]; grind
    | cons b q ihq =>
      simp only [pSub, pEval, ihq, Rat.intCast_neg]
      grind
  | cons a p ih =>
    cases q with
    | nil => simp [pSub, pEval]; grind
    | cons b q =>
      simp only [pSub, pEval, ih, Rat.intCast_sub]
      grind

theorem pEval_scale (s : Int) (p : List Int) (x : Rat) : pEval (pScale s p) x = (s : Rat) * pEval p x := by
  induction p with
  | nil => simp [pScale, pEval]
  | cons a p ih =>
    simp only [pScale, pEval, ih, Rat.intCast_mul]
    grind

theorem pEval_mul (p q : List Int) (x : Rat) : pEval (pMul p q) x = pEval p x * pEval q x := by
  induction p with
  | nil => simp [pMul, pEval]
  | cons a p ih =>
    simp only [pMul, pEval_add, pEval_scale, pEval_cons, ih]
    grind

theorem pEval_pow (p : List Int) (x : Rat) : ∀ n : Nat, pEval (pPow p n) x = ratPow (pEval p x) n
  | 0 => by simp [pPow, pEval, ratPow]; grind
  | n + 1 => by simp [pPow, pEval_mul, ratPow, pEval_pow p x n]

theorem pEval_nonneg_of_all_nonneg {p : List Int} {x : Rat}
    (hp : ∀ a ∈ p, (0 : Int) ≤ a) (hx : 0 ≤ x) : 0 ≤ pEval p x := by
  induction p with
  | nil => simp [pEval]; grind
  | cons a rest ih =>
    rw [pEval_cons]
    have haR : (0 : Rat) ≤ (a : Rat) := intCast_nonneg (hp a (by simp))
    have hrest : 0 ≤ pEval rest x := ih (fun b hb => hp b (by simp [hb]))
    have hmul : 0 ≤ x * pEval rest x := Rat.mul_nonneg hx hrest
    grind

theorem pEval_abs_bound {p : List Int} {x B : Rat} (hx0 : 0 ≤ x) (hxB : x ≤ B) :
    -(pEval (pAbs p) B) ≤ pEval p x ∧ pEval p x ≤ pEval (pAbs p) B := by
  induction p with
  | nil => simp [pAbs, pEval]; grind
  | cons a rest ih =>
    simp only [pAbs, pEval_cons]
    have hB : 0 ≤ B := by grind
    have ha1 : -(Int.ofNat a.natAbs : Int) ≤ a ∧ a ≤ (Int.ofNat a.natAbs : Int) := by
      cases a with
      | ofNat k => simp [Int.natAbs]
      | negSucc k => simp [Int.natAbs]; omega
    have haR1 : -((Int.ofNat a.natAbs : Int) : Rat) ≤ (a : Rat) := by
      have := Rat.intCast_le_intCast.mpr ha1.1
      rw [Rat.intCast_neg] at this; exact this
    have haR2 : (a : Rat) ≤ ((Int.ofNat a.natAbs : Int) : Rat) := Rat.intCast_le_intCast.mpr ha1.2
    have hRnn : 0 ≤ pEval (pAbs rest) B := by
      apply pEval_nonneg_of_all_nonneg _ hB
      intro c hc
      -- every entry of pAbs is >= 0
      clear ih ha1 haR1 haR2
      induction rest with
      | nil => cases hc
      | cons d ds ihd =>
        simp [pAbs] at hc
        cases hc with
        | inl h => subst h; exact Int.natCast_nonneg d.natAbs
        | inr h => exact ihd h
    have hmul1 : -(B * pEval (pAbs rest) B) ≤ x * pEval rest x := by
      have h1 : -(x * pEval (pAbs rest) B) ≤ x * pEval rest x := by
        have := Rat.mul_le_mul_of_nonneg_left ih.1 hx0
        grind
      have h2 : x * pEval (pAbs rest) B ≤ B * pEval (pAbs rest) B :=
        rat_mul_le_mul_of_nonneg_right hxB hRnn
      grind
    have hmul2 : x * pEval rest x ≤ B * pEval (pAbs rest) B := by
      have h1 : x * pEval rest x ≤ x * pEval (pAbs rest) B :=
        Rat.mul_le_mul_of_nonneg_left ih.2 hx0
      have h2 : x * pEval (pAbs rest) B ≤ B * pEval (pAbs rest) B :=
        rat_mul_le_mul_of_nonneg_right hxB hRnn
      grind
    grind


def stereoQi (y : Rat) : Qi :=
  ⟨(1 - y * y) / (1 + y * y), (2 * y) / (1 + y * y)⟩

theorem stereoQi_normSq (y : Rat) : (stereoQi y).normSq = 1 := by
  unfold stereoQi Qi.normSq
  simp only []
  have hd : 0 < 1 + y * y := by have := rat_sq_nonneg y; grind
  have hdne : (1 + y * y) ≠ 0 := by grind
  rw [Rat.div_def, Rat.div_def]
  have h1 : (1 - y * y) * (1 + y * y)⁻¹ * ((1 - y * y) * (1 + y * y)⁻¹)
          + (2 * y) * (1 + y * y)⁻¹ * ((2 * y) * (1 + y * y)⁻¹)
          = ((1 - y * y) * (1 - y * y) + (2 * y) * (2 * y)) * ((1 + y * y)⁻¹ * (1 + y * y)⁻¹) := by grind
  have h2 : (1 - y * y) * (1 - y * y) + (2 * y) * (2 * y) = (1 + y * y) * (1 + y * y) := by grind
  have h3 : (1 + y * y) * (1 + y * y)⁻¹ = 1 := Rat.mul_inv_cancel (1 + y * y) hdne
  grind



/-! ## Section 3: Period-6 (P=6, R=36) Laplace-Tilted (lam=1/2, deg-4 E_trig) + Hybrid 3x3 PSD3W Fused Arc SOS & Dual-Cone Engine -/

def D_coeff_int : Int := 1000000
def D_E_int : Int := 10000
def D_Mbase_int : Int := 10000
def D_G_int : Int := 100000000
def D_wm_int : Int := 1000000
def D_I_int : Int := 10000000
def D_H_int : Int := 10000000000
def R_max_nat : Nat := 36

def c6_int : Int := 16947843
def s6_int : Int := 29354524
def d6_int : Int := 33895685
def e_base_num : Int := 606530660
def e_base_den : Int := 1000000000

def e0_E_int : Int := 22120
def aE_list : List Int := [-15681, 3596, 75, -113]
def bE_list : List Int := [1677, 3031, -1078, 66]
def B_up_int : Int := 777
def D_pq_env_int : Int := 1000000
def K_grid_nat : Nat := 16
def P_env_list : List (Int × Int) := [(-70186, -92820), (431003, -32560), (-324109, 624250), (-306455, -511368), (237197, 0)]
def Q_env_list : List (Int × Int) := []

def I0_ub_int : Int := 7869387
def I_re_list : List Int := [6671730, 3778200, 793772, -870207, -868208, 49520, 777780, 717288, 90177, -441169, -428935, 12439, 404096, 388149, 32522, -290028, -283841, 5533, 272626, 265503, 16601, -215620, -211989, 3113, 205647, 201644, 10045, -171513, -169141, 1993, 165072, 162516, 6725, -142360, -140694, 1384]
def I_im_list : List Int := [3467811, 5320658, 4987416, 3215192, 1413574, 622286, 897424, 1512849, 1699799, 1265592, 623466, 312618, 496953, 875710, 1021715, 786485, 399344, 208595, 343324, 615925, 730158, 570374, 293676, 156495, 262206, 474961, 568017, 447399, 232210, 125214, 212081, 386490, 464789, 368037, 192014, 104353]
def I_abs_ub_list : List Int := [7519156, 6525657, 5050188, 3330874, 1658909, 624254, 1187566, 1674281, 1702190, 1340282, 756767, 312866, 640513, 957877, 1022233, 838258, 489941, 208669, 438402, 670713, 730347, 609770, 362195, 156526, 333231, 515993, 568106, 479148, 287281, 125230, 268752, 419269, 464838, 394611, 238043, 104363]

-- Extra Qi & Rat helpers for Laplace tilting
theorem Qi.pow_smul (q : Rat) (z : Qi) : ∀ m : Nat, (Qi.smul q z).pow m = Qi.smul (ratPow q m) (z.pow m)
  | 0 => by
    apply Qi.ext
    · simp [Qi.pow, ratPow, Qi.smul, Qi.one]
    · simp [Qi.pow, ratPow, Qi.smul, Qi.one]
  | m + 1 => by
    rw [Qi.pow_succ, Qi.pow_succ, ratPow_succ, Qi.pow_smul q z m]
    apply Qi.ext
    · unfold Qi.smul; rw [Qi.mul_re, Qi.mul_re]; simp only []; grind
    · unfold Qi.smul; rw [Qi.mul_im, Qi.mul_im]; simp only []; grind

theorem Qi.dot_smul (q1 q2 : Rat) (u v : Qi) :
    Qi.dot (Qi.smul q1 u) (Qi.smul q2 v) = (q1 * q2) * Qi.dot u v := by
  unfold Qi.dot Qi.smul; simp only []; grind

theorem Qi.normSq_sub_comm (u v : Qi) : (u - v).normSq = (v - u).normSq := by
  unfold Qi.normSq; rw [Qi.sub_re, Qi.sub_im, Qi.sub_re, Qi.sub_im]; grind

theorem Qi.sub_smul_split (a b c : Qi) (q : Rat) :
    a - Qi.smul q c = (a - Qi.smul q b) + Qi.smul q (b - c) := by
  apply Qi.ext <;> unfold Qi.smul <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im] <;> grind

theorem Qi.sub_add_cancel_alg (a b c : Qi) : a - c = (a - b) + (b - c) := by
  apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im] <;> grind

theorem Qi.hident_alg (w g s d e a : Qi) (h1 : w * g = d - Qi.one) (h2 : a * s = e - Qi.one) :
    w * (g - s) = (d - e) - (w - a) * s := by
  rw [Qi.mul_sub, h1, Qi.sub_mul, h2]
  apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im] <;> grind

theorem Qi.pow_step_fac_alg (u z : Qi) (k : Rat) :
    (u * z - z) - Qi.smul k (Qi.I * z) = ((u - Qi.one) - ⟨0, k⟩) * z := by
  apply Qi.ext
  · unfold Qi.smul Qi.I Qi.one; simp only [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; grind
  · unfold Qi.smul Qi.I Qi.one; simp only [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; grind

theorem rat_min_le_left (a b : Rat) : min a b ≤ a := by
  show (if a ≤ b then a else b) ≤ a; split <;> grind

theorem rat_min_le_right (a b : Rat) : min a b ≤ b := by
  show (if a ≤ b then a else b) ≤ b; split <;> grind

theorem rat_le_max_left (a b : Rat) : a ≤ max a b := by
  show a ≤ (if a ≤ b then b else a); split <;> grind

theorem rat_le_max_right (a b : Rat) : b ≤ max a b := by
  show b ≤ (if a ≤ b then b else a); split <;> grind

theorem rat_le_min4 (q1 q2 q3 q4 L : Rat) (h1 : L ≤ q1) (h2 : L ≤ q2) (h3 : L ≤ q3) (h4 : L ≤ q4) :
    L ≤ min q1 (min q2 (min q3 q4)) := by
  have m34 : L ≤ min q3 q4 := by show L ≤ (if q3 ≤ q4 then q3 else q4); split <;> grind
  have m234 : L ≤ min q2 (min q3 q4) := by show L ≤ (if q2 ≤ min q3 q4 then q2 else min q3 q4); split <;> grind
  show L ≤ (if q1 ≤ min q2 (min q3 q4) then q1 else min q2 (min q3 q4)); split <;> grind

theorem rat_max4_le (q1 q2 q3 q4 U : Rat) (h1 : q1 ≤ U) (h2 : q2 ≤ U) (h3 : q3 ≤ U) (h4 : q4 ≤ U) :
    max q1 (max q2 (max q3 q4)) ≤ U := by
  have m34 : max q3 q4 ≤ U := by show (if q3 ≤ q4 then q4 else q3) ≤ U; split <;> grind
  have m234 : max q2 (max q3 q4) ≤ U := by show (if q2 ≤ max q3 q4 then max q3 q4 else q2) ≤ U; split <;> grind
  show (if q1 ≤ max q2 (max q3 q4) then max q2 (max q3 q4) else q1) ≤ U; split <;> grind

theorem rat_mul_div_mul {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a * c) / (b * d) = (a / b) * (c / d) := by
  have c1 := Rat.mul_inv_cancel b hb
  have c2 := Rat.mul_inv_cancel d hd
  have c3 := Rat.mul_inv_cancel (b * d) (by grind)
  simp only [Rat.div_def]; grind

theorem rat_div_gap_aux {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h1 : a * b ≤ c * d) (h2 : c * d ≤ (a + 1) * b) :
    0 ≤ c / b - a / d ∧ c / b - a / d ≤ 1 / d := by
  have hinv_nn : 0 ≤ (b * d)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hb hd))
  have cb := Rat.mul_inv_cancel b (by grind)
  have cd := Rat.mul_inv_cancel d (by grind)
  have cbd := Rat.mul_inv_cancel (b * d) (by grind)
  have hinv_sp : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by grind
  have hm1 := rat_mul_le_mul_of_nonneg_right h1 hinv_nn
  have hm2 := rat_mul_le_mul_of_nonneg_right h2 hinv_nn
  rw [hinv_sp] at hm1 hm2
  have ha : (a * b) * (b⁻¹ * d⁻¹) = a * d⁻¹ := by grind
  have hc : (c * d) * (b⁻¹ * d⁻¹) = c * b⁻¹ := by grind
  have ha1 : ((a + 1) * b) * (b⁻¹ * d⁻¹) = a * d⁻¹ + 1 * d⁻¹ := by grind
  rw [ha, hc] at hm1; rw [hc, ha1] at hm2
  simp only [Rat.div_def]; grind

theorem rat_div_add_aux {a b d : Rat} (hb : 0 < b) (hd : 0 < d) (h1 : a * b ≤ d + b) :
    a / d ≤ 1 / b + 1 / d := by
  have hinv_nn : 0 ≤ (b * d)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.mul_pos hb hd))
  have cb := Rat.mul_inv_cancel b (by grind)
  have cd := Rat.mul_inv_cancel d (by grind)
  have cbd := Rat.mul_inv_cancel (b * d) (by grind)
  have hinv_sp : (b * d)⁻¹ = b⁻¹ * d⁻¹ := by grind
  have hm := rat_mul_le_mul_of_nonneg_right h1 hinv_nn
  rw [hinv_sp] at hm
  have hL : (a * b) * (b⁻¹ * d⁻¹) = a * d⁻¹ := by grind
  have hR : (d + b) * (b⁻¹ * d⁻¹) = 1 * b⁻¹ + 1 * d⁻¹ := by grind
  rw [hL, hR] at hm
  simp only [Rat.div_def]; exact hm

theorem funcE_deriv_alg {e0 a1 a2 a3 a4 b1 b2 b3 b4 Bup c1 s1 c2 s2 c3 s3 c4 s4 : Rat}
    (hnn : 0 ≤ (Bup * 10000 + 500000 * e0) / 10000000000
      + ((500000 * a1 - 1 * 1047197 * b1) * c1 + (500000 * b1 + 1 * 1047197 * a1) * s1
      + ((500000 * a2 - 2 * 1047197 * b2) * c2 + (500000 * b2 + 2 * 1047197 * a2) * s2
      + ((500000 * a3 - 3 * 1047197 * b3) * c3 + (500000 * b3 + 3 * 1047197 * a3) * s3
      + ((500000 * a4 - 4 * 1047197 * b4) * c4 + (500000 * b4 + 4 * 1047197 * a4) * s4 + 0)))) / 10000000000) :
    ((1047197 : Rat) / 1000000) * (1 * (b1 / 10000 * c1 - a1 / 10000 * s1) + 2 * (b2 / 10000 * c2 - a2 / 10000 * s2) + 3 * (b3 / 10000 * c3 - a3 / 10000 * s3) + 4 * (b4 / 10000 * c4 - a4 / 10000 * s4))
    - ((1 : Rat) / 2) * (e0 / 10000 + a1 / 10000 * c1 + b1 / 10000 * s1 + a2 / 10000 * c2 + b2 / 10000 * s2 + a3 / 10000 * c3 + b3 / 10000 * s3 + a4 / 10000 * c4 + b4 / 10000 * s4)
    ≤ Bup / 1000000 := by
  have c2i := Rat.mul_inv_cancel (2 : Rat) (by grind)
  have c4i := Rat.mul_inv_cancel (10000 : Rat) (by grind)
  have c6i := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
  have c10i := Rat.mul_inv_cancel (10000000000 : Rat) (by grind)
  have h10pos : (0 : Rat) < 10000000000 := by grind
  have hmul := rat_mul_le_mul_of_nonneg_right hnn (Rat.le_of_lt h10pos)
  apply rat_le_of_mul_le_mul_right h10pos
  have hL : (((1047197 : Rat) / 1000000) * (1 * (b1 / 10000 * c1 - a1 / 10000 * s1) + 2 * (b2 / 10000 * c2 - a2 / 10000 * s2) + 3 * (b3 / 10000 * c3 - a3 / 10000 * s3) + 4 * (b4 / 10000 * c4 - a4 / 10000 * s4))
    - ((1 : Rat) / 2) * (e0 / 10000 + a1 / 10000 * c1 + b1 / 10000 * s1 + a2 / 10000 * c2 + b2 / 10000 * s2 + a3 / 10000 * c3 + b3 / 10000 * s3 + a4 / 10000 * c4 + b4 / 10000 * s4)) * 10000000000
    = 1047197 * (1 * (b1 * c1 - a1 * s1) + 2 * (b2 * c2 - a2 * s2) + 3 * (b3 * c3 - a3 * s3) + 4 * (b4 * c4 - a4 * s4))
    - 500000 * (e0 + a1 * c1 + b1 * s1 + a2 * c2 + b2 * s2 + a3 * c3 + b3 * s3 + a4 * c4 + b4 * s4) := by
    simp only [Rat.div_def]; grind
  have hR : (Bup / 1000000) * 10000000000 = Bup * 10000 := by simp only [Rat.div_def]; grind
  have hH : ((Bup * 10000 + 500000 * e0) / 10000000000
      + ((500000 * a1 - 1 * 1047197 * b1) * c1 + (500000 * b1 + 1 * 1047197 * a1) * s1
      + ((500000 * a2 - 2 * 1047197 * b2) * c2 + (500000 * b2 + 2 * 1047197 * a2) * s2
      + ((500000 * a3 - 3 * 1047197 * b3) * c3 + (500000 * b3 + 3 * 1047197 * a3) * s3
      + ((500000 * a4 - 4 * 1047197 * b4) * c4 + (500000 * b4 + 4 * 1047197 * a4) * s4 + 0)))) / 10000000000) * 10000000000
    = (Bup * 10000 + 500000 * e0)
      + ((500000 * a1 - 1 * 1047197 * b1) * c1 + (500000 * b1 + 1 * 1047197 * a1) * s1
      + ((500000 * a2 - 2 * 1047197 * b2) * c2 + (500000 * b2 + 2 * 1047197 * a2) * s2
      + ((500000 * a3 - 3 * 1047197 * b3) * c3 + (500000 * b3 + 3 * 1047197 * a3) * s3
      + ((500000 * a4 - 4 * 1047197 * b4) * c4 + (500000 * b4 + 4 * 1047197 * a4) * s4 + 0)))) := by
    simp only [Rat.div_def]; grind
  rw [hH] at hmul; rw [hL, hR]; grind

theorem mul_I_lam_alg {ar ai lam w : Rat} (hden : lam * lam + w * w ≠ 0) :
    (⟨-lam, w⟩ : Qi) * ⟨(-ar * lam + ai * w) / (lam * lam + w * w), (-ar * w - ai * lam) / (lam * lam + w * w)⟩ = ⟨ar, ai⟩ := by
  have hc := Rat.mul_inv_cancel (lam * lam + w * w) hden
  apply Qi.ext
  · rw [Qi.mul_re]; simp only [Rat.div_def]; grind
  · rw [Qi.mul_im]; simp only [Rat.div_def]; grind

theorem I_lam_normSq_alg {u v : Qi} {d : Rat} (hd : 0 < d) (huv : u.normSq * v.normSq ≤ 4) (hdu : d * d ≤ u.normSq) :
    v.normSq ≤ (2 / d) * (2 / d) := by
  have hd2 : 0 < d * d := Rat.mul_pos hd hd
  have hcd := Rat.mul_inv_cancel d (by grind)
  have hR : (d * d) * ((2 / d) * (2 / d)) = 4 := by simp only [Rat.div_def]; grind
  have h1 : (d * d) * v.normSq ≤ 4 :=
    Rat.le_trans (rat_mul_le_mul_of_nonneg_right hdu (Qi.normSq_nonneg v)) huv
  exact rat_le_of_mul_le_mul_left hd2 (by rw [hR]; exact h1)

theorem I_table_hRR_alg {d6 r : Rat} :
    (((10000000000000 : Rat) * d6) * ((10000000000000 : Rat) * d6)) *
    ((((1 : Rat) / 2) * ((1 : Rat) / 2) + (r * ((1047197 : Rat) / 1000000)) * (r * ((1047197 : Rat) / 1000000))) *
     (((1 : Rat) / 10000000) * ((1 : Rat) / 10000000)))
    = (500000 * 500000 + (1047197 * r) * (1047197 * r)) * (d6 * d6) := by
  have h1 : ((10000000000000 : Rat) * ((1 : Rat) / 2)) * ((1 : Rat) / 10000000) = 500000 := by
    have c2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have c7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    simp only [Rat.div_def]; grind
  have h2 : ((10000000000000 : Rat) * ((1047197 : Rat) / 1000000)) * ((1 : Rat) / 10000000) = 1047197 := by
    have c6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
    have c7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    simp only [Rat.div_def]; grind
  have hgen : ∀ (S a b s : Rat),
      ((S * d6) * (S * d6)) * ((a * a + (r * b) * (r * b)) * (s * s))
      = ((S * a * s) * (S * a * s) + (S * b * s * r) * (S * b * s * r)) * (d6 * d6) := by
    intro S a b s; grind
  rw [hgen 10000000000000 ((1 : Rat) / 2) ((1047197 : Rat) / 1000000) ((1 : Rat) / 10000000), h1, h2]

theorem smul_div_n_mul_alg {lam r a n : Rat} {z : Qi} (hn : n ≠ 0) :
    (⟨-lam / n, r * (a / n)⟩ : Qi) * Qi.smul n z = (⟨-lam, r * a⟩ : Qi) * z := by
  have hcn := Rat.inv_mul_cancel n hn
  apply Qi.ext
  · unfold Qi.smul; rw [Qi.mul_re, Qi.mul_re]; simp only [Rat.div_def]; grind
  · unfold Qi.smul; rw [Qi.mul_im, Qi.mul_im]; simp only [Rat.div_def]; grind

theorem geomSum_sq_cancel_alg {r a n : Rat} (hr : r ≠ 0) (ha : a ≠ 0) (hn : n ≠ 0) :
    (2 * ((r * (a / n)) * (r * (a / n)))) * (2 * ((r * (a / n)) * (r * (a / n)))) *
    ((n * n) * ((2 / (r * a)) * (2 / (r * a))))
    = (4 * r * (a / n)) * (4 * r * (a / n)) := by
  have hcr := Rat.mul_inv_cancel r hr
  have hca := Rat.mul_inv_cancel a ha
  have hcn := Rat.mul_inv_cancel n hn
  have hcra := Rat.mul_inv_cancel (r * a) (by grind)
  have hinv_ra : (r * a)⁻¹ = r⁻¹ * a⁻¹ := by grind
  simp only [Rat.div_def]; rw [hinv_ra]; grind

theorem Qi.normSq_smul_rat (q : Rat) (u : Qi) :
    (Qi.smul q u).normSq = (q * q) * u.normSq := by
  unfold Qi.normSq Qi.smul; simp only []; grind

structure ConeData where
  x1 : Int
  y1 : Int
  d1 : Int
  x2 : Int
  y2 : Int
  d2 : Int
deriving DecidableEq



structure Psd3WData where
  D_pqW : Int
  Wmax_num : Int
  sr_num : List Int
  pr_num : List Int
  qr_num : List Int
  PW : List (Int × Int)
  QW : List (Int × Int)

structure LeafCert where
  cones : List (Option ConeData)
  D_pqK : Int
  D_pqG : Int
  w0_num : Int
  M_base_num : Int
  delta_M_num : Int
  wp_num : List Int
  wm_num : List Int
  ur_num : List Int
  vr_num : List Int
  ar_num : List Int
  br_num : List Int
  u_eff_num : List Int
  v_eff_num : List Int
  PKr : List Int
  QKr : List Int
  PG : List (Int × Int)
  QG : List (Int × Int)
  psd : Option Psd3WData

def inCone (x1 y1 x2 y2 : Int) (z : Qi) : Prop :=
  0 ≤ (x1 : Rat) * z.im - (y1 : Rat) * z.re ∧
  0 ≤ z.re * (y2 : Rat) - z.im * (x2 : Rat)

def rayQi (x y d : Int) : Qi :=
  ⟨(x : Rat) / (d : Rat), (y : Rat) / (d : Rat)⟩

theorem rayQi_normSq {x y d : Int} (hd : (0 : Int) < d) (hpyth : x * x + y * y = d * d) :
    (rayQi x y d).normSq = 1 := by
  unfold rayQi Qi.normSq; simp only []
  have hd_ne : (d : Rat) ≠ 0 := by have := intCast_pos hd; grind
  have hcd := Rat.mul_inv_cancel (d : Rat) hd_ne
  have hR := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth)
  have hR2 := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth.symm)
  have hEq : (x : Rat) * (x : Rat) + (y : Rat) * (y : Rat) = (d : Rat) * (d : Rat) := by
    simp only [Rat.intCast_add, Rat.intCast_mul] at hR hR2; grind
  rw [Rat.div_def, Rat.div_def]
  have h1 : (x : Rat) * (d : Rat)⁻¹ * ((x : Rat) * (d : Rat)⁻¹)
          + (y : Rat) * (d : Rat)⁻¹ * ((y : Rat) * (d : Rat)⁻¹)
          = ((x : Rat) * (x : Rat) + (y : Rat) * (y : Rat)) * ((d : Rat)⁻¹ * (d : Rat)⁻¹) := by grind
  rw [h1, hEq]; grind

theorem split4_cases (z : Qi) :
    inCone 1 0 0 1 z ∨ inCone 0 1 (-1) 0 z ∨ inCone (-1) 0 0 (-1) z ∨ inCone 0 (-1) 1 0 z := by
  unfold inCone
  by_cases hx : 0 ≤ z.re <;> by_cases hy : 0 ≤ z.im
  · left; grind
  · right; right; right; grind
  · right; left; grind
  · right; right; left; grind

theorem bisect_cases (mx my : Int) {x1 y1 x2 y2 : Int} {z : Qi}
    (h : inCone x1 y1 x2 y2 z) :
    inCone x1 y1 mx my z ∨ inCone mx my x2 y2 z := by
  unfold inCone at *
  by_cases hm : 0 ≤ (mx : Rat) * z.im - (my : Rat) * z.re
  · right; exact ⟨hm, h.2⟩
  · left; exact ⟨h.1, by grind⟩

theorem cone_ray_dot_le {wp d x y a b : Int} (hd : (0 : Int) < d)
    (hc : 2 * wp * d ≤ a * x + b * y) :
    ((2 * wp : Int) : Rat) / (D_coeff_int : Rat)
    ≤ Qi.dot ⟨(a : Rat) / (D_coeff_int : Rat), (b : Rat) / (D_coeff_int : Rat)⟩ (rayQi x y d) := by
  have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
  have hd_pos : (0 : Rat) < (d : Rat) := intCast_pos hd
  have hcd := Rat.mul_inv_cancel (d : Rat) (by grind)
  have hR := Rat.intCast_le_intCast.mpr hc
  simp only [Rat.intCast_add, Rat.intCast_mul] at hR
  have hinv_nn : 0 ≤ (D_coeff_int : Rat)⁻¹ * (d : Rat)⁻¹ :=
    Rat.mul_nonneg (by have := Rat.inv_pos.mpr hDpos; grind) (by have := Rat.inv_pos.mpr hd_pos; grind)
  have hm := rat_mul_le_mul_of_nonneg_right hR hinv_nn
  unfold Qi.dot rayQi; simp only [Rat.div_def, Rat.intCast_mul] at *
  have hL : ((2 : Int) : Rat) * (wp : Rat) * (d : Rat) * ((D_coeff_int : Rat)⁻¹ * (d : Rat)⁻¹)
          = ((2 : Int) : Rat) * (wp : Rat) * (D_coeff_int : Rat)⁻¹ := by grind
  have hRR : ((a : Rat) * (x : Rat) + (b : Rat) * (y : Rat)) * ((D_coeff_int : Rat)⁻¹ * (d : Rat)⁻¹)
           = (a : Rat) * (D_coeff_int : Rat)⁻¹ * ((x : Rat) * (d : Rat)⁻¹)
           + (b : Rat) * (D_coeff_int : Rat)⁻¹ * ((y : Rat) * (d : Rat)⁻¹) := by grind
  rw [hL, hRR] at hm
  exact hm

-- Exact Pythagorean Dual-Cone Inequality (ZERO square roots!):
theorem cone_wp_bound {x1 y1 d1 x2 y2 d2 wp a b : Int} {w : Qi}
    (hd1 : (0 : Int) < d1) (hd2 : (0 : Int) < d2)
    (hp1 : x1 * x1 + y1 * y1 = d1 * d1) (hp2 : x2 * x2 + y2 * y2 = d2 * d2)
    (hdet : (0 : Int) < x1 * y2 - y1 * x2)
    (hwp : (0 : Int) ≤ wp)
    (hc1 : 2 * wp * d1 ≤ a * x1 + b * y1)
    (hc2 : 2 * wp * d2 ≤ a * x2 + b * y2)
    (hcone : inCone x1 y1 x2 y2 (w * w)) :
    ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * w.normSq
    ≤ Qi.dot ⟨(a : Rat) / (D_coeff_int : Rat), (b : Rat) / (D_coeff_int : Rat)⟩ (w * w) := by
  let z := w * w
  let det : Rat := (x1 : Rat) * (y2 : Rat) - (y1 : Rat) * (x2 : Rat)
  have hdet_pos : 0 < det := by
    have h := intCast_pos hdet
    simp only [Rat.intCast_sub, Rat.intCast_mul] at h
    exact h
  have hdet_ne : det ≠ 0 := by grind
  have hcdet := Rat.mul_inv_cancel det hdet_ne
  have hd1_pos : (0 : Rat) < (d1 : Rat) := intCast_pos hd1
  have hd2_pos : (0 : Rat) < (d2 : Rat) := intCast_pos hd2
  have hd1_ne : (d1 : Rat) ≠ 0 := by grind
  have hd2_ne : (d2 : Rat) ≠ 0 := by grind
  have hcd1 := Rat.mul_inv_cancel (d1 : Rat) hd1_ne
  have hcd2 := Rat.mul_inv_cancel (d2 : Rat) hd2_ne
  let t1 : Rat := ((z.re * (y2 : Rat) - z.im * (x2 : Rat)) / det) * (d1 : Rat)
  let t2 : Rat := (((x1 : Rat) * z.im - (y1 : Rat) * z.re) / det) * (d2 : Rat)
  have ht1_nn : 0 ≤ t1 := Rat.mul_nonneg (rat_div_nonneg hcone.2 hdet_pos) (by grind)
  have ht2_nn : 0 ≤ t2 := Rat.mul_nonneg (rat_div_nonneg hcone.1 hdet_pos) (by grind)
  let e1 := rayQi x1 y1 d1
  let e2 := rayQi x2 y2 d2
  have he1 : e1.normSq = 1 := rayQi_normSq hd1 hp1
  have he2 : e2.normSq = 1 := rayQi_normSq hd2 hp2
  have hz_decomp : z = Qi.smul t1 e1 + Qi.smul t2 e2 := by
    apply Qi.ext
    · rw [Qi.add_re]; unfold Qi.smul e1 e2 rayQi; simp only []
      show z.re = t1 * ((x1 : Rat) / (d1 : Rat)) + t2 * ((x2 : Rat) / (d2 : Rat))
      unfold t1 t2; simp only [Rat.div_def]
      have hre_id : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (x1 : Rat)
                  + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (x2 : Rat)
                  = z.re * det := by unfold det; grind
      have hstep : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * det⁻¹ * (d1 : Rat) * ((x1 : Rat) * (d1 : Rat)⁻¹)
                 + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * det⁻¹ * (d2 : Rat) * ((x2 : Rat) * (d2 : Rat)⁻¹)
                 = ((z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (x1 : Rat)
                    + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (x2 : Rat)) * det⁻¹ := by grind
      rw [hstep, hre_id]; grind
    · rw [Qi.add_im]; unfold Qi.smul e1 e2 rayQi; simp only []
      show z.im = t1 * ((y1 : Rat) / (d1 : Rat)) + t2 * ((y2 : Rat) / (d2 : Rat))
      unfold t1 t2; simp only [Rat.div_def]
      have him_id : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (y1 : Rat)
                  + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (y2 : Rat)
                  = z.im * det := by unfold det; grind
      have hstep : (z.re * (y2 : Rat) - z.im * (x2 : Rat)) * det⁻¹ * (d1 : Rat) * ((y1 : Rat) * (d1 : Rat)⁻¹)
                 + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * det⁻¹ * (d2 : Rat) * ((y2 : Rat) * (d2 : Rat)⁻¹)
                 = ((z.re * (y2 : Rat) - z.im * (x2 : Rat)) * (y1 : Rat)
                    + ((x1 : Rat) * z.im - (y1 : Rat) * z.re) * (y2 : Rat)) * det⁻¹ := by grind
      rw [hstep, him_id]; grind
  have hns1 : (Qi.smul t1 e1).normSq ≤ t1 * t1 := by rw [Qi.normSq_smul, he1]; grind
  have hns2 : (Qi.smul t2 e2).normSq ≤ t2 * t2 := by rw [Qi.normSq_smul, he2]; grind
  have hz_ns : z.normSq ≤ (t1 + t2) * (t1 + t2) := by
    rw [hz_decomp]; exact Qi.normSq_add_le ht1_nn ht2_nn hns1 hns2
  have hw_sq : w.normSq * w.normSq ≤ (t1 + t2) * (t1 + t2) := by
    have : z.normSq = w.normSq * w.normSq := Qi.normSq_mul w w
    rw [← this]; exact hz_ns
  have hw_le : w.normSq ≤ t1 + t2 := rat_le_of_sq_le (by grind) hw_sq
  let aQi : Qi := ⟨(a : Rat) / (D_coeff_int : Rat), (b : Rat) / (D_coeff_int : Rat)⟩
  have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
  have hDne : (D_coeff_int : Rat) ≠ 0 := by grind
  have hwp_nn : 0 ≤ ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) :=
    rat_div_nonneg (intCast_nonneg (by omega)) hDpos
  have hdot1 : ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) ≤ Qi.dot aQi e1 :=
    cone_ray_dot_le hd1 hc1
  have hdot2 : ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) ≤ Qi.dot aQi e2 :=
    cone_ray_dot_le hd2 hc2
  have hstep1 : ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * w.normSq
              ≤ ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * (t1 + t2) :=
    Rat.mul_le_mul_of_nonneg_left hw_le hwp_nn
  have hstep2 : ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * t1 ≤ Qi.dot aQi e1 * t1 :=
    rat_mul_le_mul_of_nonneg_right hdot1 ht1_nn
  have hstep3 : ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * t2 ≤ Qi.dot aQi e2 * t2 :=
    rat_mul_le_mul_of_nonneg_right hdot2 ht2_nn
  have hdot_lin : Qi.dot aQi z = Qi.dot aQi e1 * t1 + Qi.dot aQi e2 * t2 := by
    rw [hz_decomp]; unfold Qi.dot Qi.smul; rw [Qi.add_re, Qi.add_im]; simp only []; grind
  change ((2 * wp : Int) : Rat) / (D_coeff_int : Rat) * w.normSq ≤ Qi.dot aQi z
  rw [hdot_lin]; grind



theorem split4_rot_cases (z : Qi) :
    inCone 21 20 (-20) 21 z ∨ inCone (-20) 21 (-21) (-20) z ∨
    inCone (-21) (-20) 20 (-21) z ∨ inCone 20 (-21) 21 20 z := by
  unfold inCone
  by_cases h1 : 0 ≤ (21 : Rat) * z.im - (20 : Rat) * z.re <;>
  by_cases h2 : 0 ≤ (-20 : Rat) * z.im - (21 : Rat) * z.re
  · right; left; grind
  · left; grind
  · right; right; left; grind
  · right; right; right; grind

-- === Shared Unit-Circle Trig Helpers ===

theorem int_mul_unit_le (a : Int) {x : Rat} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    (a : Rat) * x ≤ ((Int.ofNat a.natAbs : Int) : Rat) := by
  have habs : -(Int.ofNat a.natAbs : Int) ≤ a ∧ a ≤ (Int.ofNat a.natAbs : Int) := by
    cases a with
    | ofNat k => simp [Int.natAbs]
    | negSucc k => simp [Int.natAbs]; omega
  have hR1 : -((Int.ofNat a.natAbs : Int) : Rat) ≤ (a : Rat) := by
    have := Rat.intCast_le_intCast.mpr habs.1; rw [Rat.intCast_neg] at this; exact this
  have hR2 : (a : Rat) ≤ ((Int.ofNat a.natAbs : Int) : Rat) := Rat.intCast_le_intCast.mpr habs.2
  have hnn : (0 : Rat) ≤ ((Int.ofNat a.natAbs : Int) : Rat) := intCast_nonneg (Int.natCast_nonneg _)
  have hsq : ((a : Rat) * x) * ((a : Rat) * x) ≤ ((Int.ofNat a.natAbs : Int) : Rat) * ((Int.ofNat a.natAbs : Int) : Rat) := by
    have h1 : (a : Rat) * (a : Rat) ≤ ((Int.ofNat a.natAbs : Int) : Rat) * ((Int.ofNat a.natAbs : Int) : Rat) :=
      rat_sq_le_of_abs_le hR1 hR2
    have h2 : x * x ≤ 1 * 1 := rat_sq_le_of_abs_le hx1 hx2
    have hm := rat_mul_le_mul h1 h2 (rat_sq_nonneg x) (Rat.mul_nonneg hnn hnn)
    grind
  exact rat_le_of_sq_le hnn hsq

theorem unit_pow_abs_le {z : Qi} (hz : z.normSq = 1) (r : Nat) :
    (-1 ≤ (z.pow r).re ∧ (z.pow r).re ≤ 1) ∧ (-1 ≤ (z.pow r).im ∧ (z.pow r).im ≤ 1) := by
  have h1 := Qi.normSq_pow_one hz r
  unfold Qi.normSq at h1
  have hr2 := rat_sq_nonneg (z.pow r).re
  have hi2 := rat_sq_nonneg (z.pow r).im
  exact ⟨rat_abs_le_of_sq_le (by grind) (by grind), rat_abs_le_of_sq_le (by grind) (by grind)⟩

theorem unit_trig_mul {z : Qi} (hz : z.normSq = 1) (r : Nat) (ha hb g u v : Rat) :
    (2 * ha * z.re + 2 * hb * z.im + g) * (u * (z.pow (r + 1)).re + v * (z.pow (r + 1)).im)
    = (ha * u + hb * v) * (z.pow r).re + (ha * v - hb * u) * (z.pow r).im
    + g * u * (z.pow (r + 1)).re + g * v * (z.pow (r + 1)).im
    + (ha * u - hb * v) * (z.pow (r + 2)).re + (ha * v + hb * u) * (z.pow (r + 2)).im := by
  have h1 : 2 * z.re * (z.pow (r + 1)).re = (z.pow (r + 2)).re + (z.pow r).re := by
    have hp1 : z.pow (r + 1) = z * z.pow r := Qi.pow_succ z r
    have hp2 : z.pow (r + 2) = z * z.pow (r + 1) := Qi.pow_succ z (r + 1)
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  have h2 : 2 * z.re * (z.pow (r + 1)).im = (z.pow (r + 2)).im + (z.pow r).im := by
    have hp1 : z.pow (r + 1) = z * z.pow r := Qi.pow_succ z r
    have hp2 : z.pow (r + 2) = z * z.pow (r + 1) := Qi.pow_succ z (r + 1)
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  have h3 : 2 * z.im * (z.pow (r + 1)).re = (z.pow (r + 2)).im - (z.pow r).im := by
    have hp1 : z.pow (r + 1) = z * z.pow r := Qi.pow_succ z r
    have hp2 : z.pow (r + 2) = z * z.pow (r + 1) := Qi.pow_succ z (r + 1)
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  have h4 : 2 * z.im * (z.pow (r + 1)).im = (z.pow r).re - (z.pow (r + 2)).re := by
    have hp1 : z.pow (r + 1) = z * z.pow r := Qi.pow_succ z r
    have hp2 : z.pow (r + 2) = z * z.pow (r + 1) := Qi.pow_succ z (r + 1)
    rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
  grind

-- === PART A: Pure-Real Fused Fejér-Riesz-Lukács Checker for K(u) ===

def evalRealPoly (z : Qi) : List Int → Qi
  | [] => Qi.zero
  | a :: rest => ⟨(a : Rat), 0⟩ + z * evalRealPoly z rest

def evalCosTrig (z : Qi) : Nat → List Int → Rat
  | _, [] => 0
  | r, u :: rest => (u : Rat) * (z.pow r).re + evalCosTrig z (r + 1) rest

def addCrossReal (a0 : Int) : List Int → List Int → List Int
  | [], acc => acc
  | a :: rest, [] => (a0 * a) :: addCrossReal a0 rest []
  | a :: rest, c :: acc => (c + a0 * a) :: addCrossReal a0 rest acc

def trigSqRealGo (c0 : Int) (acc : List Int) : List Int → Int × List Int
  | [] => (c0, acc)
  | a :: rest => trigSqRealGo (c0 + a * a) (addCrossReal a rest acc) rest

def mulLinRealGo (p2 p1 : Int) : List Int → List Int
  | [] => [p2 - p1, p1]
  | q :: rest => (p2 - p1 + q) :: mulLinRealGo p1 q rest

def mulLinReal (q0 : Int) (qs : List Int) : Int × List Int :=
  match mulLinRealGo 0 0 qs with
  | [] => (-q0, [q0])
  | c0 :: rest => (2 * c0 - q0, pAdd [q0] rest)

def trigErrRealTail (sc : Int) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | wp :: wps, wm :: wms => Int.ofNat (sc * (wp - wm)).natAbs + trigErrRealTail sc wps wms

def trigErrReal (sc : Int) : List Int → List Int → List Int → Int
  | [], wps, wms => trigErrRealTail sc wps wms
  | c :: cs, [], [] => Int.ofNat c.natAbs + trigErrReal sc cs [] []
  | c :: cs, wp :: wps, wm :: wms => Int.ofNat (c - sc * (wp - wm)).natAbs + trigErrReal sc cs wps wms
  | _, _, _ => 0

def funcCosDiffInt (z : Qi) : Nat → List Int → List Int → Rat
  | _, [], _ => 0
  | _, _, [] => 0
  | r, wp :: wps, wm :: wms => ((wp - wm : Int) : Rat) * (z.pow r).re + funcCosDiffInt z (r + 1) wps wms

theorem evalCosTrig_pAdd (z : Qi) : ∀ (r : Nat) (p q : List Int),
    evalCosTrig z r (pAdd p q) = evalCosTrig z r p + evalCosTrig z r q
  | _, [], q => by simp [pAdd, evalCosTrig]; grind
  | _, p, [] => by cases p <;> simp [pAdd, evalCosTrig] <;> grind
  | r, a :: p, b :: q => by
    simp only [pAdd, evalCosTrig, evalCosTrig_pAdd z (r + 1) p q, Rat.intCast_add]
    grind

theorem evalCosTrig_addCrossReal (z : Qi) (a0 : Int) :
    ∀ (r : Nat) (ps acc : List Int),
      evalCosTrig z (r + 1) (addCrossReal a0 ps acc) =
      evalCosTrig z (r + 1) acc + Qi.dot ⟨(a0 : Rat), 0⟩ (z.pow (r + 1) * evalRealPoly z ps)
  | _, [], acc => by
    simp only [addCrossReal, evalRealPoly, Qi.mul_zero]
    unfold Qi.dot Qi.zero; simp; grind
  | r, a :: rest, [] => by
    simp only [addCrossReal, evalCosTrig, evalRealPoly]
    rw [evalCosTrig_addCrossReal z a0 (r + 1) rest []]
    simp only [evalCosTrig]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), 0⟩ + z * evalRealPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), 0⟩ + z.pow (r + 2) * evalRealPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), 0⟩ (z.pow (r + 1) * ⟨(a : Rat), 0⟩) = ((a0 * a : Int) : Rat) * (z.pow (r + 1)).re := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]; simp only [Rat.intCast_mul]; grind
    rw [hdot1]; grind
  | r, a :: rest, c :: acc => by
    simp only [addCrossReal, evalCosTrig, evalRealPoly]
    rw [evalCosTrig_addCrossReal z a0 (r + 1) rest acc]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), 0⟩ + z * evalRealPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), 0⟩ + z.pow (r + 2) * evalRealPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), 0⟩ (z.pow (r + 1) * ⟨(a : Rat), 0⟩) = ((a0 * a : Int) : Rat) * (z.pow (r + 1)).re := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]; simp only [Rat.intCast_mul]; grind
    rw [hdot1]; simp only [Rat.intCast_add]; grind

theorem evalRealPoly_normSq_go {z : Qi} (hz : z.normSq = 1) :
    ∀ (ps : List Int) (c0 : Int) (acc : List Int),
      ((trigSqRealGo c0 acc ps).1 : Rat) + 2 * evalCosTrig z 1 (trigSqRealGo c0 acc ps).2 =
      (c0 : Rat) + 2 * evalCosTrig z 1 acc + (evalRealPoly z ps).normSq
  | [], c0, acc => by simp [trigSqRealGo, evalRealPoly, Qi.normSq, Qi.zero]; grind
  | a :: rest, c0, acc => by
    simp only [trigSqRealGo, evalRealPoly]
    rw [evalRealPoly_normSq_go hz rest (c0 + a * a) (addCrossReal a rest acc)]
    rw [evalCosTrig_addCrossReal z a 0 rest acc]
    have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
    rw [hz1]
    have hns : (⟨(a : Rat), 0⟩ + z * evalRealPoly z rest).normSq
             = (a : Rat) * (a : Rat) + 2 * Qi.dot ⟨(a : Rat), 0⟩ (z * evalRealPoly z rest) + (z * evalRealPoly z rest).normSq := by
      unfold Qi.normSq Qi.dot; rw [Qi.add_re, Qi.add_im]; simp only []; grind
    rw [hns, Qi.normSq_mul, hz]
    simp only [Rat.intCast_add, Rat.intCast_mul]; grind

theorem evalRealPoly_normSq {z : Qi} (hz : z.normSq = 1) (ps : List Int) :
    (evalRealPoly z ps).normSq = ((trigSqRealGo 0 [] ps).1 : Rat) + 2 * evalCosTrig z 1 (trigSqRealGo 0 [] ps).2 := by
  have h := evalRealPoly_normSq_go hz ps 0 []
  simp only [evalCosTrig] at h
  have h0 : ((0 : Int) : Rat) = 0 := rfl; rw [h0] at h; grind

theorem evalCosTrig_mulLinRealGo {z : Qi} (hz : z.normSq = 1) :
    ∀ (r : Nat) (p2 p1 : Int) (qs : List Int),
      evalCosTrig z r (mulLinRealGo p2 p1 qs) =
      (p2 : Rat) * (z.pow r).re - (p1 : Rat) * (z.pow r).re + (p1 : Rat) * (z.pow (r + 1)).re
      + (2 * z.re - 1) * evalCosTrig z (r + 1) qs
  | r, p2, p1, [] => by
    simp only [mulLinRealGo, evalCosTrig, Rat.intCast_sub]; grind
  | r, p2, p1, q :: rest => by
    simp only [mulLinRealGo, evalCosTrig]
    rw [evalCosTrig_mulLinRealGo hz (r + 1) p1 q rest]
    have hcheb : 2 * z.re * (z.pow (r + 1)).re = (z.pow (r + 2)).re + (z.pow r).re := by
      have hp1 : z.pow (r + 1) = z * z.pow r := Qi.pow_succ z r
      have hp2 : z.pow (r + 2) = z * z.pow (r + 1) := Qi.pow_succ z (r + 1)
      rw [hp2, hp1]; unfold Qi.normSq at hz; simp only [Qi.mul_re, Qi.mul_im]; grind
    simp only [Rat.intCast_add, Rat.intCast_sub]; grind

theorem evalCosTrig_mulLinReal {z : Qi} (hz : z.normSq = 1) (q0 : Int) (qs : List Int) :
    ((mulLinReal q0 qs).1 : Rat) + 2 * evalCosTrig z 1 (mulLinReal q0 qs).2 =
    (2 * z.re - 1) * ((q0 : Rat) + 2 * evalCosTrig z 1 qs) := by
  have hsh := evalCosTrig_mulLinRealGo hz 0 0 0 qs
  have hz0_re : (z.pow 0).re = 1 := rfl
  have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  rw [h0] at hsh
  unfold mulLinReal
  cases hcase : mulLinRealGo 0 0 qs with
  | nil =>
    rw [hcase] at hsh; simp only [evalCosTrig] at hsh
    simp only [evalCosTrig, hz1, Rat.intCast_neg]; grind
  | cons c0 rest =>
    rw [hcase] at hsh; simp only [evalCosTrig, hz0_re] at hsh
    rw [evalCosTrig_pAdd]
    simp only [evalCosTrig, hz1, Rat.intCast_sub, Rat.intCast_mul]
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind

theorem evalCosTrig_tail_le {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (wps wms : List Int),
      wps.length = wms.length →
      -((sc : Rat) * funcCosDiffInt z r wps wms) ≤ (trigErrRealTail sc wps wms : Rat)
  | _, [], [], _ => by simp [funcCosDiffInt, trigErrRealTail]; grind
  | r, wp :: wps, wm :: wms, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalCosTrig_tail_le hz sc (r + 1) wps wms (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (-(sc * (wp - wm))) hb.1.1 hb.1.2
    have ha1 : (-(sc * (wp - wm))).natAbs = (sc * (wp - wm)).natAbs := Int.natAbs_neg _
    rw [ha1] at h1
    simp only [funcCosDiffInt, trigErrRealTail, Rat.intCast_add, Rat.intCast_neg, Rat.intCast_mul, Rat.intCast_sub] at *
    grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem evalCosTrig_sub_le_err {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (cs wps wms : List Int),
      wps.length = wms.length →
      evalCosTrig z r cs - (sc : Rat) * funcCosDiffInt z r wps wms ≤ (trigErrReal sc cs wps wms : Rat)
  | r, [], wps, wms, hlen => by
    simp only [evalCosTrig, trigErrReal]
    have h := evalCosTrig_tail_le hz sc r wps wms hlen; grind
  | r, c :: cs, [], [], _ => by
    have ih := evalCosTrig_sub_le_err hz sc (r + 1) cs [] [] rfl
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le c hb.1.1 hb.1.2
    simp only [evalCosTrig, funcCosDiffInt, trigErrReal, Rat.intCast_add] at *; grind
  | r, c :: cs, wp :: wps, wm :: wms, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalCosTrig_sub_le_err hz sc (r + 1) cs wps wms (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (c - sc * (wp - wm)) hb.1.1 hb.1.2
    simp only [evalCosTrig, funcCosDiffInt, trigErrReal, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at *; grind
  | _, _ :: _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, _ :: _, [], hlen => by simp at hlen

def checkTrigArcReal (D_pq w0_wm_num : Int) (PK QK wps wms : List Int) : Bool :=
  let D2 := D_pq * D_pq
  let sc_coeff := D2 / D_coeff_int
  let sc_wm := D2 / D_wm_int
  let (p0, ps) := trigSqRealGo 0 [] PK
  let (q0, qs) := trigSqRealGo 0 [] QK
  let (m0, ms) := mulLinReal q0 qs
  let t0 := p0 + m0
  let ts := pAdd ps ms
  let err := trigErrReal sc_coeff ts wps wms
  decide ((0 : Int) < D_pq) &&
  decide (sc_coeff * D_coeff_int = D2) &&
  decide (sc_wm * D_wm_int = D2) &&
  decide (wps.length = wms.length) &&
  decide (t0 + 2 * err ≤ w0_wm_num * sc_wm)

-- === PART B: 3-Mul Gauss Fused Complex Fejér-Riesz-Lukács Checker for G_laplace and E_deriv ===

def evalQiPoly (z : Qi) : List (Int × Int) → Qi
  | [] => Qi.zero
  | (a, b) :: rest => ⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest

def evalTrig (z : Qi) : Nat → List (Int × Int) → Rat
  | _, [] => 0
  | r, (u, v) :: rest => (u : Rat) * (z.pow r).re + (v : Rat) * (z.pow r).im + evalTrig z (r + 1) rest

def funcTrigInt (z : Qi) : Nat → List Int → List Int → Rat
  | _, [], _ => 0
  | _, _, [] => 0
  | r, u :: us, v :: vs => (u : Rat) * (z.pow r).re + (v : Rat) * (z.pow r).im + funcTrigInt z (r + 1) us vs

def pairAdd : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], q => q
  | p, [] => p
  | (a1, b1) :: p, (a2, b2) :: q => (a1 + a2, b1 + b2) :: pairAdd p q

-- 3-mul Gauss complex cross-correlation (25% fewer kernel Int.mul!)
def addCross (a0 s0 d0 : Int) : List (Int × Int) → List (Int × Int) → List (Int × Int)
  | [], acc => acc
  | (a, b) :: rest, [] =>
    let p1 := a0 * (a - b)
    (p1 + b * s0, p1 + a * d0) :: addCross a0 s0 d0 rest []
  | (a, b) :: rest, (c, s) :: acc =>
    let p1 := a0 * (a - b)
    (c + p1 + b * s0, s + p1 + a * d0) :: addCross a0 s0 d0 rest acc

def trigSqGo (c0 : Int) (acc : List (Int × Int)) : List (Int × Int) → Int × List (Int × Int)
  | [] => (c0, acc)
  | (a, b) :: rest => trigSqGo (c0 + a * a + b * b) (addCross a (a + b) (b - a) rest acc) rest

def mulLinTrigLin (ha hb g : Int) (c2 s2 c1 s1 : Int) : List (Int × Int) → List (Int × Int)
  | [] => [(c2, s2), (c1, s1)]
  | (u, v) :: rest =>
    (c2 + ha * u + hb * v, s2 + ha * v - hb * u) ::
    mulLinTrigLin ha hb g (c1 + g * u) (s1 + g * v) (ha * u - hb * v) (ha * v + hb * u) rest

def mulLinTrig (ha hb g q0 : Int) (qs : List (Int × Int)) : Int × List (Int × Int) :=
  match mulLinTrigLin ha hb g 0 0 0 0 qs with
  | [] => (g * q0, [(ha * q0, hb * q0)])
  | (c0, _) :: rest => (g * q0 + 2 * c0, pairAdd [(ha * q0, hb * q0)] rest)

def trigErrTail (sc : Int) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | u :: us, v :: vs => Int.ofNat (sc * u).natAbs + Int.ofNat (sc * v).natAbs + trigErrTail sc us vs

def trigErrL1 (sc : Int) : List (Int × Int) → List Int → List Int → Int
  | [], us, vs => trigErrTail sc us vs
  | (c, s) :: cs, [], [] => Int.ofNat c.natAbs + Int.ofNat s.natAbs + trigErrL1 sc cs [] []
  | (c, s) :: cs, u :: us, v :: vs =>
    Int.ofNat (c - sc * u).natAbs + Int.ofNat (s - sc * v).natAbs + trigErrL1 sc cs us vs
  | _, _, _ => 0

theorem evalTrig_pairAdd (z : Qi) : ∀ (r : Nat) (p q : List (Int × Int)),
    evalTrig z r (pairAdd p q) = evalTrig z r p + evalTrig z r q
  | _, [], q => by simp [pairAdd, evalTrig]; grind
  | _, p, [] => by cases p <;> simp [pairAdd, evalTrig] <;> grind
  | r, (a1, b1) :: p, (a2, b2) :: q => by
    simp only [pairAdd, evalTrig, evalTrig_pairAdd z (r + 1) p q, Rat.intCast_add]
    grind

theorem evalTrig_addCross (z : Qi) (a0 b0 : Int) :
    ∀ (r : Nat) (ps acc : List (Int × Int)),
      evalTrig z (r + 1) (addCross a0 (a0 + b0) (b0 - a0) ps acc) =
      evalTrig z (r + 1) acc + Qi.dot ⟨(a0 : Rat), (b0 : Rat)⟩ (z.pow (r + 1) * evalQiPoly z ps)
  | _, [], acc => by
    simp only [addCross, evalQiPoly, Qi.mul_zero]
    unfold Qi.dot Qi.zero; simp; grind
  | r, (a, b) :: rest, [] => by
    simp only [addCross, evalTrig, evalQiPoly]
    rw [evalTrig_addCross z a0 b0 (r + 1) rest []]
    simp only [evalTrig]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩ + z.pow (r + 2) * evalQiPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), (b0 : Rat)⟩ (z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩)
               = ((a0 * (a - b) + b * (a0 + b0) : Int) : Rat) * (z.pow (r + 1)).re
               + ((a0 * (a - b) + a * (b0 - a0) : Int) : Rat) * (z.pow (r + 1)).im := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [hdot1]; grind
  | r, (a, b) :: rest, (c, s) :: acc => by
    simp only [addCross, evalTrig, evalQiPoly]
    rw [evalTrig_addCross z a0 b0 (r + 1) rest acc]
    have hmul : z.pow (r + 1) * (⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest)
              = z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩ + z.pow (r + 2) * evalQiPoly z rest := by
      rw [Qi.mul_add, ← Qi.mul_assoc]
      have hp : z.pow (r + 1) * z = z.pow (r + 2) := by rw [Qi.mul_comm, ← Qi.pow_succ]
      rw [hp]
    rw [hmul]
    have hdot_add : ∀ c u v : Qi, Qi.dot c (u + v) = Qi.dot c u + Qi.dot c v := by
      intro c u v; unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind
    rw [hdot_add]
    have hdot1 : Qi.dot ⟨(a0 : Rat), (b0 : Rat)⟩ (z.pow (r + 1) * ⟨(a : Rat), (b : Rat)⟩)
               = ((a0 * (a - b) + b * (a0 + b0) : Int) : Rat) * (z.pow (r + 1)).re
               + ((a0 * (a - b) + a * (b0 - a0) : Int) : Rat) * (z.pow (r + 1)).im := by
      unfold Qi.dot; rw [Qi.mul_re, Qi.mul_im]
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [hdot1]; simp only [Rat.intCast_add]; grind

theorem evalQiPoly_normSq_go {z : Qi} (hz : z.normSq = 1) :
    ∀ (ps : List (Int × Int)) (c0 : Int) (acc : List (Int × Int)),
      ((trigSqGo c0 acc ps).1 : Rat) + 2 * evalTrig z 1 (trigSqGo c0 acc ps).2 =
      (c0 : Rat) + 2 * evalTrig z 1 acc + (evalQiPoly z ps).normSq
  | [], c0, acc => by simp [trigSqGo, evalQiPoly, Qi.normSq, Qi.zero]; grind
  | (a, b) :: rest, c0, acc => by
    simp only [trigSqGo, evalQiPoly]
    rw [evalQiPoly_normSq_go hz rest (c0 + a * a + b * b) (addCross a (a + b) (b - a) rest acc)]
    rw [evalTrig_addCross z a b 0 rest acc]
    have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
    rw [hz1]
    have hns : (⟨(a : Rat), (b : Rat)⟩ + z * evalQiPoly z rest).normSq
             = (a : Rat) * (a : Rat) + (b : Rat) * (b : Rat)
               + 2 * Qi.dot ⟨(a : Rat), (b : Rat)⟩ (z * evalQiPoly z rest)
               + (z * evalQiPoly z rest).normSq := by
      unfold Qi.normSq Qi.dot; rw [Qi.add_re, Qi.add_im]; simp only []; grind
    rw [hns, Qi.normSq_mul, hz]
    simp only [Rat.intCast_add, Rat.intCast_mul]; grind

theorem evalQiPoly_normSq {z : Qi} (hz : z.normSq = 1) (ps : List (Int × Int)) :
    (evalQiPoly z ps).normSq = ((trigSqGo 0 [] ps).1 : Rat) + 2 * evalTrig z 1 (trigSqGo 0 [] ps).2 := by
  have h := evalQiPoly_normSq_go hz ps 0 []
  simp only [evalTrig] at h
  have h0 : ((0 : Int) : Rat) = 0 := rfl; rw [h0] at h; grind

theorem evalTrig_mulLinTrigLin {z : Qi} (hz : z.normSq = 1) (ha hb g : Int) :
    ∀ (r : Nat) (c2 s2 c1 s1 : Int) (qs : List (Int × Int)),
      evalTrig z r (mulLinTrigLin ha hb g c2 s2 c1 s1 qs) =
      (c2 : Rat) * (z.pow r).re + (s2 : Rat) * (z.pow r).im
      + (c1 : Rat) * (z.pow (r + 1)).re + (s1 : Rat) * (z.pow (r + 1)).im
      + (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * evalTrig z (r + 1) qs
  | r, c2, s2, c1, s1, [] => by simp [mulLinTrigLin, evalTrig]; grind
  | r, c2, s2, c1, s1, (u, v) :: rest => by
    simp only [mulLinTrigLin, evalTrig]
    rw [evalTrig_mulLinTrigLin hz ha hb g (r + 1) (c1 + g * u) (s1 + g * v) (ha * u - hb * v) (ha * v + hb * u) rest]
    have h1 := unit_trig_mul hz r (ha : Rat) (hb : Rat) (g : Rat) (u : Rat) (v : Rat)
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul]; grind

theorem evalTrig_mulLinTrig {z : Qi} (hz : z.normSq = 1) (ha hb g q0 : Int) (qs : List (Int × Int)) :
    ((mulLinTrig ha hb g q0 qs).1 : Rat) + 2 * evalTrig z 1 (mulLinTrig ha hb g q0 qs).2 =
    (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * ((q0 : Rat) + 2 * evalTrig z 1 qs) := by
  have hsh := evalTrig_mulLinTrigLin hz ha hb g 0 0 0 0 0 qs
  have hz0_re : (z.pow 0).re = 1 := rfl
  have hz0_im : (z.pow 0).im = 0 := rfl
  have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
  have h0 : ((0 : Int) : Rat) = 0 := rfl
  rw [h0] at hsh
  unfold mulLinTrig
  cases hcase : mulLinTrigLin ha hb g 0 0 0 0 qs with
  | nil =>
    rw [hcase] at hsh; simp only [evalTrig] at hsh
    simp only [evalTrig, hz1, Rat.intCast_mul]; grind
  | cons hd rest =>
    rcases hd with ⟨c0, s0⟩
    rw [hcase] at hsh; simp only [evalTrig, hz0_re, hz0_im] at hsh
    rw [evalTrig_pairAdd]
    simp only [evalTrig, hz1, Rat.intCast_add, Rat.intCast_mul]
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind

theorem evalTrig_tail_le {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (us vs : List Int),
      us.length = vs.length →
      -((sc : Rat) * funcTrigInt z r us vs) ≤ (trigErrTail sc us vs : Rat)
  | _, [], [], _ => by simp [funcTrigInt, trigErrTail]; grind
  | r, u :: us, v :: vs, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalTrig_tail_le hz sc (r + 1) us vs (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (-(sc * u)) hb.1.1 hb.1.2
    have h2 := int_mul_unit_le (-(sc * v)) hb.2.1 hb.2.2
    have ha1 : (-(sc * u)).natAbs = (sc * u).natAbs := Int.natAbs_neg _
    have ha2 : (-(sc * v)).natAbs = (sc * v).natAbs := Int.natAbs_neg _
    rw [ha1] at h1; rw [ha2] at h2
    simp only [funcTrigInt, trigErrTail, Rat.intCast_add, Rat.intCast_neg, Rat.intCast_mul] at *; grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem evalTrig_sub_le_trigErrL1 {z : Qi} (hz : z.normSq = 1) (sc : Int) :
    ∀ (r : Nat) (cs : List (Int × Int)) (us vs : List Int),
      us.length = vs.length →
      evalTrig z r cs - (sc : Rat) * funcTrigInt z r us vs ≤ (trigErrL1 sc cs us vs : Rat)
  | r, [], us, vs, hlen => by
    simp only [evalTrig, trigErrL1]
    have h := evalTrig_tail_le hz sc r us vs hlen; grind
  | r, (c, s) :: cs, [], [], _ => by
    have ih := evalTrig_sub_le_trigErrL1 hz sc (r + 1) cs [] [] rfl
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le c hb.1.1 hb.1.2
    have h2 := int_mul_unit_le s hb.2.1 hb.2.2
    simp only [evalTrig, funcTrigInt, trigErrL1, Rat.intCast_add] at *; grind
  | r, (c, s) :: cs, u :: us, v :: vs, hlen => by
    simp only [List.length_cons] at hlen
    have ih := evalTrig_sub_le_trigErrL1 hz sc (r + 1) cs us vs (by omega)
    have hb := unit_pow_abs_le hz r
    have h1 := int_mul_unit_le (c - sc * u) hb.1.1 hb.1.2
    have h2 := int_mul_unit_le (s - sc * v) hb.2.1 hb.2.2
    simp only [evalTrig, funcTrigInt, trigErrL1, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at *; grind
  | _, _ :: _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, _ :: _, [], hlen => by simp at hlen

-- Parametric arc checker over denominator D_den!
def checkTrigArcGen (D_den ha hb g D_pq c0_num : Int)
    (P Q : List (Int × Int)) (us vs : List Int) : Bool :=
  let D2 := D_pq * D_pq
  let hsc := D2 / (2 * D_den)
  let sc := D2 / D_den
  let (p0, ps) := trigSqGo 0 [] P
  let (q0, qs) := trigSqGo 0 [] Q
  let (m0, ms) := mulLinTrig ha hb g q0 qs
  let t0 := p0 + m0
  let ts := pairAdd ps ms
  let err := trigErrL1 hsc ts us vs
  decide ((0 : Int) < D_den) &&
  decide ((0 : Int) < D_pq) &&
  decide (2 * hsc * D_den = D2) &&
  decide (sc * D_den = D2) &&
  decide (us.length = vs.length) &&
  decide (t0 + 2 * err ≤ c0_num * sc)

theorem trigArcGen_nonneg {D_den ha hb g D_pq c0_num : Int}
    {P Q : List (Int × Int)} {us vs : List Int}
    (hchk : checkTrigArcGen D_den ha hb g D_pq c0_num P Q us vs = true)
    {z : Qi} (hz : z.normSq = 1)
    (hd : 0 ≤ 2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) :
    0 ≤ (c0_num : Rat) / (D_den : Rat) + funcTrigInt z 1 us vs / (D_den : Rat) := by
  unfold checkTrigArcGen at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hDden_pos, hDpq_pos⟩, hscC⟩, hscW⟩, hlen⟩, hineq⟩
  let D2 := D_pq * D_pq
  let hsc := D2 / (2 * D_den)
  let sc := D2 / D_den
  let t0 := (trigSqGo 0 [] P).1 + (mulLinTrig ha hb g (trigSqGo 0 [] Q).1 (trigSqGo 0 [] Q).2).1
  let ts := pairAdd (trigSqGo 0 [] P).2 (mulLinTrig ha hb g (trigSqGo 0 [] Q).1 (trigSqGo 0 [] Q).2).2
  have hsos_nn : 0 ≤ (evalQiPoly z P).normSq + (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * (evalQiPoly z Q).normSq := by
    have h1 := Qi.normSq_nonneg (evalQiPoly z P)
    have h2 := Rat.mul_nonneg hd (Qi.normSq_nonneg (evalQiPoly z Q))
    grind
  have hexp : (evalQiPoly z P).normSq + (2 * (ha : Rat) * z.re + 2 * (hb : Rat) * z.im + (g : Rat)) * (evalQiPoly z Q).normSq
            = (t0 : Rat) + 2 * evalTrig z 1 ts := by
    rw [evalQiPoly_normSq hz P, evalQiPoly_normSq hz Q, ← evalTrig_mulLinTrig hz ha hb g]
    unfold t0 ts
    rw [evalTrig_pairAdd, Rat.intCast_add]; grind
  have herr := evalTrig_sub_le_trigErrL1 hz hsc 1 ts us vs hlen
  have hineqR : (t0 : Rat) + 2 * (trigErrL1 hsc ts us vs : Rat) ≤ (c0_num : Rat) * (sc : Rat) := by
    have h := Rat.intCast_le_intCast.mpr hineq
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul] at h
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c] at h; exact h
  have hscaled : 0 ≤ (c0_num : Rat) * (sc : Rat) + 2 * (hsc : Rat) * funcTrigInt z 1 us vs := by grind
  have hD2_pos : (0 : Rat) < (D2 : Rat) := intCast_pos (Int.mul_pos hDpq_pos hDpq_pos)
  have hD2_ne : (D2 : Rat) ≠ 0 := by grind
  have hDd_ne : (D_den : Rat) ≠ 0 := by have := intCast_pos hDden_pos; grind
  have hcD2 := Rat.mul_inv_cancel (D2 : Rat) hD2_ne
  have hcDd := Rat.mul_inv_cancel (D_den : Rat) hDd_ne
  have hscC_R : 2 * (hsc : Rat) * (D_den : Rat) = (D2 : Rat) := by
    have h2c : ((2 : Int) : Rat) = 2 := rfl
    rw [← h2c, ← Rat.intCast_mul, ← Rat.intCast_mul, hscC]
  have hscW_R : (sc : Rat) * (D_den : Rat) = (D2 : Rat) := by rw [← Rat.intCast_mul, hscW]
  have hdiv := rat_div_nonneg hscaled hD2_pos
  have heq_div : ((c0_num : Rat) * (sc : Rat) + 2 * (hsc : Rat) * funcTrigInt z 1 us vs) / (D2 : Rat)
               = (c0_num : Rat) / (D_den : Rat) + funcTrigInt z 1 us vs / (D_den : Rat) := by
    simp only [Rat.div_def]
    have h1 : (sc : Rat) * (D2 : Rat)⁻¹ = (D_den : Rat)⁻¹ := by grind
    have h2 : 2 * (hsc : Rat) * (D2 : Rat)⁻¹ = (D_den : Rat)⁻¹ := by grind
    grind
  rw [heq_div] at hdiv; exact hdiv

-- Kernel K, Envelope E_trig, and Function G_laplace definitions + soundness
def kernelKGo : Nat → Qi → List Int → List Int → Rat
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | r, z, wp :: wps, wm :: wms =>
    ((2 * (wp - wm) : Int) : Rat) / (D_coeff_int : Rat) * (z.pow r).re + kernelKGo (r + 1) z wps wms

def w0Cert (cert : LeafCert) : Rat := (cert.w0_num : Rat) / (D_wm_int : Rat)
def MBaseCert (cert : LeafCert) : Rat := (cert.M_base_num : Rat) / (D_Mbase_int : Rat)
def deltaMCert (cert : LeafCert) : Rat := (cert.delta_M_num : Rat) / (D_wm_int : Rat)
def MFinCert (cert : LeafCert) : Rat := ((100 * cert.M_base_num + cert.delta_M_num : Int) : Rat) / (D_wm_int : Rat)

def kernelK (cert : LeafCert) (z : Qi) : Rat :=
  w0Cert cert + kernelKGo 1 z cert.wp_num cert.wm_num

def funcGGo : Nat → Qi → List Int → List Int → Rat
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | r, z, u :: us, v :: vs =>
    (((u : Rat) / (D_coeff_int : Rat)) * (z.pow r).re + ((v : Rat) / (D_coeff_int : Rat)) * (z.pow r).im) +
    funcGGo (r + 1) z us vs

def funcG (cert : LeafCert) (z : Qi) : Rat :=
  funcGGo 1 z cert.u_eff_num cert.v_eff_num

def funcE (z : Qi) : Rat :=
  (e0_E_int : Rat) / (D_E_int : Rat) + funcTrigInt z 1 aE_list bE_list / (D_E_int : Rat)

def addETrigCoeffs (M_base : Int) : List Int → List Int → List Int
  | [], _ => []
  | u :: us, [] => (100 * u) :: addETrigCoeffs M_base us []
  | u :: us, e :: es => (100 * u + M_base * e) :: addETrigCoeffs M_base us es

theorem addETrigCoeffs_len (M_base : Int) : ∀ (us es : List Int), (addETrigCoeffs M_base us es).length = us.length
  | [], _ => rfl
  | _ :: us, [] => by simp [addETrigCoeffs, addETrigCoeffs_len M_base us []]
  | _ :: us, _ :: es => by simp [addETrigCoeffs, addETrigCoeffs_len M_base us es]

theorem funcTrigInt_addETrig (z : Qi) (M_base : Int) : ∀ (r : Nat) (us vs aes bes : List Int),
    us.length = vs.length → aes.length = bes.length → aes.length ≤ us.length →
    funcTrigInt z r (addETrigCoeffs M_base us aes) (addETrigCoeffs M_base vs bes) =
    100 * funcTrigInt z r us vs + (M_base : Rat) * funcTrigInt z r aes bes
  | _, [], [], [], [], _, _, _ => by simp [addETrigCoeffs, funcTrigInt]; grind
  | r, u :: us, v :: vs, [], [], h1, _, _ => by
    simp only [List.length_cons] at h1
    simp only [addETrigCoeffs, funcTrigInt, funcTrigInt_addETrig z M_base (r + 1) us vs [] [] (by omega) rfl (Nat.zero_le _)]
    simp only [Rat.intCast_mul]; have h100 : ((100 : Int) : Rat) = 100 := rfl; rw [h100]; grind
  | r, u :: us, v :: vs, ae :: aes, be :: bes, h1, h2, h3 => by
    simp only [List.length_cons] at h1 h2 h3
    simp only [addETrigCoeffs, funcTrigInt, funcTrigInt_addETrig z M_base (r + 1) us vs aes bes (by omega) (by omega) (by omega)]
    simp only [Rat.intCast_add, Rat.intCast_mul]; have h100 : ((100 : Int) : Rat) = 100 := rfl; rw [h100]; grind
  | _, [], _ :: _, _, _, h1, _, _ => by simp at h1
  | _, _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _, _, _, [], _ :: _, _, h2, _ => by simp at h2
  | _, _, _, _ :: _, [], _, h2, _ => by simp at h2
  | _, [], [], _ :: _, _ :: _, _, _, h3 => by simp at h3

theorem kernelKGo_eq_funcCosDiffInt (z : Qi) : ∀ (r : Nat) (wps wms : List Int),
    wps.length = wms.length →
    kernelKGo r z wps wms = 2 * funcCosDiffInt z r wps wms / (D_coeff_int : Rat)
  | _, [], [], _ => by simp [kernelKGo, funcCosDiffInt, Rat.div_def]
  | r, wp :: wps, wm :: wms, hlen => by
    simp only [List.length_cons] at hlen
    simp only [kernelKGo, funcCosDiffInt]
    rw [kernelKGo_eq_funcCosDiffInt z (r + 1) wps wms (by omega)]
    rw [Rat.intCast_mul]; have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]
    simp only [Rat.div_def]; grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem funcGGo_eq_funcTrigInt (z : Qi) : ∀ (r : Nat) (us vs : List Int),
    us.length = vs.length →
    funcGGo r z us vs = funcTrigInt z r us vs / (D_coeff_int : Rat)
  | _, [], [], _ => by simp [funcGGo, funcTrigInt, Rat.div_def]
  | r, u :: us, v :: vs, hlen => by
    simp only [List.length_cons] at hlen
    simp only [funcGGo, funcTrigInt]
    rw [funcGGo_eq_funcTrigInt z (r + 1) us vs (by omega)]
    simp only [Rat.div_def]; grind
  | _, [], _ :: _, hlen => by simp at hlen
  | _, _ :: _, [], hlen => by simp at hlen

theorem kernelK_nonneg (cert : LeafCert)
    (hchk : checkTrigArcReal cert.D_pqK cert.w0_num cert.PKr cert.QKr cert.wp_num cert.wm_num = true)
    {z : Qi} (hz : z.normSq = 1) (hre : (1 : Rat) / 2 ≤ z.re) :
    0 ≤ kernelK cert z := by
  unfold checkTrigArcReal at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hDpq_pos, hscC⟩, hscW⟩, hlen⟩, hineq⟩
  let D2 := cert.D_pqK * cert.D_pqK
  let sc_coeff := D2 / D_coeff_int
  let sc_wm := D2 / D_wm_int
  let t0 := (trigSqRealGo 0 [] cert.PKr).1 + (mulLinReal (trigSqRealGo 0 [] cert.QKr).1 (trigSqRealGo 0 [] cert.QKr).2).1
  let ts := pAdd (trigSqRealGo 0 [] cert.PKr).2 (mulLinReal (trigSqRealGo 0 [] cert.QKr).1 (trigSqRealGo 0 [] cert.QKr).2).2
  have hd : 0 ≤ 2 * z.re - 1 := by
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    rw [Rat.div_def] at hre; grind
  have hsos_nn : 0 ≤ (evalRealPoly z cert.PKr).normSq + (2 * z.re - 1) * (evalRealPoly z cert.QKr).normSq := by
    have h1 := Qi.normSq_nonneg (evalRealPoly z cert.PKr)
    have h2 := Rat.mul_nonneg hd (Qi.normSq_nonneg (evalRealPoly z cert.QKr))
    grind
  have hexp : (evalRealPoly z cert.PKr).normSq + (2 * z.re - 1) * (evalRealPoly z cert.QKr).normSq
            = (t0 : Rat) + 2 * evalCosTrig z 1 ts := by
    rw [evalRealPoly_normSq hz cert.PKr, evalRealPoly_normSq hz cert.QKr, ← evalCosTrig_mulLinReal hz]
    unfold t0 ts
    rw [evalCosTrig_pAdd, Rat.intCast_add]; grind
  have herr := evalCosTrig_sub_le_err hz sc_coeff 1 ts cert.wp_num cert.wm_num hlen
  have hineqR : (t0 : Rat) + 2 * (trigErrReal sc_coeff ts cert.wp_num cert.wm_num : Rat) ≤ (cert.w0_num : Rat) * (sc_wm : Rat) := by
    have h := Rat.intCast_le_intCast.mpr hineq
    rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul] at h
    have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c] at h; exact h
  have hscaled : 0 ≤ (cert.w0_num : Rat) * (sc_wm : Rat) + 2 * (sc_coeff : Rat) * funcCosDiffInt z 1 cert.wp_num cert.wm_num := by
    grind
  have hD2_pos : (0 : Rat) < (D2 : Rat) := intCast_pos (Int.mul_pos hDpq_pos hDpq_pos)
  have hD2_ne : (D2 : Rat) ≠ 0 := by grind
  have hDc_ne : (D_coeff_int : Rat) ≠ 0 := by have := intCast_pos (a := D_coeff_int) (by decide); grind
  have hDw_ne : (D_wm_int : Rat) ≠ 0 := by have := intCast_pos (a := D_wm_int) (by decide); grind
  have hcD2 := Rat.mul_inv_cancel (D2 : Rat) hD2_ne
  have hcDc := Rat.mul_inv_cancel (D_coeff_int : Rat) hDc_ne
  have hcDw := Rat.mul_inv_cancel (D_wm_int : Rat) hDw_ne
  have hscC_R : (sc_coeff : Rat) * (D_coeff_int : Rat) = (D2 : Rat) := by rw [← Rat.intCast_mul, hscC]
  have hscW_R : (sc_wm : Rat) * (D_wm_int : Rat) = (D2 : Rat) := by rw [← Rat.intCast_mul, hscW]
  have hdiv := rat_div_nonneg hscaled hD2_pos
  unfold kernelK w0Cert
  rw [kernelKGo_eq_funcCosDiffInt z 1 cert.wp_num cert.wm_num hlen]
  have heq_div : ((cert.w0_num : Rat) * (sc_wm : Rat) + 2 * (sc_coeff : Rat) * funcCosDiffInt z 1 cert.wp_num cert.wm_num) / (D2 : Rat)
               = (cert.w0_num : Rat) / (D_wm_int : Rat) + 2 * funcCosDiffInt z 1 cert.wp_num cert.wm_num / (D_coeff_int : Rat) := by
    simp only [Rat.div_def]
    have h1 : (sc_wm : Rat) * (D2 : Rat)⁻¹ = (D_wm_int : Rat)⁻¹ := by grind
    have h2 : (sc_coeff : Rat) * (D2 : Rat)⁻¹ = (D_coeff_int : Rat)⁻¹ := by grind
    grind
  rw [heq_div] at hdiv; exact hdiv

def checkTrigArcGLaplace (cert : LeafCert) (w0eff_int sw_int : Int) : Bool :=
  let c0_G := cert.M_base_num * e0_E_int + 100 * cert.delta_M_num - 100 * w0eff_int - 200 * sw_int
  let uG := addETrigCoeffs cert.M_base_num cert.u_eff_num aE_list
  let vG := addETrigCoeffs cert.M_base_num cert.v_eff_num bE_list
  checkTrigArcGen D_G_int 4 7 (-8) cert.D_pqG c0_G cert.PG cert.QG uG vG

theorem funcG_laplace_lower (cert : LeafCert) (w0eff_int sw_int : Int)
    (hlen : cert.u_eff_num.length = cert.v_eff_num.length)
    (hge4 : 4 ≤ cert.u_eff_num.length)
    (hchk : checkTrigArcGLaplace cert w0eff_int sw_int = true)
    {z : Qi} (hz : z.normSq = 1) (hd : 0 ≤ 8 * z.re + 14 * z.im - 8) :
    ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert z
      ≤ MBaseCert cert * funcE z + deltaMCert cert := by
  have hd' : 0 ≤ 2 * ((4 : Int) : Rat) * z.re + 2 * ((7 : Int) : Rat) * z.im + ((-8 : Int) : Rat) := by
    have h4 : ((4 : Int) : Rat) = 4 := rfl
    have h7 : ((7 : Int) : Rat) = 7 := rfl
    have hm8 : ((-8 : Int) : Rat) = -8 := rfl
    rw [h4, h7, hm8]; grind
  have hnn := trigArcGen_nonneg hchk hz hd'
  have hae_len : aE_list.length = bE_list.length := by decide
  have hae_le : aE_list.length ≤ cert.u_eff_num.length := by
    have h4 : aE_list.length = 4 := by decide
    omega
  rw [funcTrigInt_addETrig z cert.M_base_num 1 cert.u_eff_num cert.v_eff_num aE_list bE_list hlen hae_len hae_le] at hnn
  unfold MBaseCert deltaMCert funcG funcE
  rw [funcGGo_eq_funcTrigInt z 1 cert.u_eff_num cert.v_eff_num hlen]
  have hcG : (D_G_int : Rat) = 100000000 := rfl
  have hcC : (D_coeff_int : Rat) = 1000000 := rfl
  have hcE : (D_E_int : Rat) = 10000 := rfl
  have hcM : (D_Mbase_int : Rat) = 10000 := rfl
  have hcW : (D_wm_int : Rat) = 1000000 := rfl
  have hinvG := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
  have hinvE := Rat.mul_inv_cancel (10000 : Rat) (by grind)
  have hinvW := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hnn
  have h100 : ((100 : Int) : Rat) = 100 := rfl
  have h200 : ((200 : Int) : Rat) = 200 := rfl
  rw [h100, h200, hcG] at hnn
  rw [hcC, hcE, hcM, hcW]
  simp only [Rat.div_def] at hnn ⊢
  have h2 : (10000 : Rat)⁻¹ * (10000 : Rat)⁻¹ = (100000000 : Rat)⁻¹ := by grind
  have h3 : (1000000 : Rat)⁻¹ = 100 * (100000000 : Rat)⁻¹ := by grind
  rw [h3] at *
  have hMdist : (cert.M_base_num : Rat) * (10000 : Rat)⁻¹ * ((e0_E_int : Rat) * (10000 : Rat)⁻¹ + funcTrigInt z 1 aE_list bE_list * (10000 : Rat)⁻¹)
              = ((cert.M_base_num : Rat) * (e0_E_int : Rat) + (cert.M_base_num : Rat) * funcTrigInt z 1 aE_list bE_list) * (100000000 : Rat)⁻¹ := by grind
  rw [hMdist]
  grind

-- === PART C: 1D Weight Envelope W(x) <= Wmax & 3x3 Sylvester PSD Q_r ===

def WmaxCert (pd : Psd3WData) : Rat := (pd.Wmax_num : Rat) / (D_wm_int : Rat)

def negList : List Int → List Int
  | [] => []
  | a :: rest => (-a) :: negList rest

theorem negList_length : ∀ (ps : List Int), (negList ps).length = ps.length
  | [] => rfl
  | _ :: rest => by simp [negList, negList_length rest]

theorem funcGGo_negList (z : Qi) : ∀ (r : Nat) (ps qs : List Int),
    funcGGo r z (negList ps) (negList qs) = -funcGGo r z ps qs
  | _, [], _ => by simp [negList, funcGGo]; grind
  | _, _ :: _, [] => by simp [negList, funcGGo]; grind
  | r, p :: ps, q :: qs => by
    simp only [negList, funcGGo, funcGGo_negList z (r + 1) ps qs, Rat.intCast_neg, Rat.div_def]
    grind

theorem funcW_upper (pd : Psd3WData)
    (hlen : pd.pr_num.length = pd.qr_num.length)
    (hchk : checkTrigArcGen D_coeff_int 12 7 (-24) pd.D_pqW pd.Wmax_num pd.PW pd.QW (negList pd.pr_num) (negList pd.qr_num) = true)
    {z : Qi} (hz : z.normSq = 1) (hd : 0 ≤ 24 * z.re + 14 * z.im - 24) :
    funcGGo 1 z pd.pr_num pd.qr_num ≤ WmaxCert pd := by
  have hd' : 0 ≤ 2 * ((12 : Int) : Rat) * z.re + 2 * ((7 : Int) : Rat) * z.im + ((-24 : Int) : Rat) := by
    have h12 : ((12 : Int) : Rat) = 12 := rfl
    have h7 : ((7 : Int) : Rat) = 7 := rfl
    have hm24 : ((-24 : Int) : Rat) = -24 := rfl
    rw [h12, h7, hm24]; grind
  have hnn := trigArcGen_nonneg hchk hz hd'
  have hlenNeg : (negList pd.pr_num).length = (negList pd.qr_num).length := by
    rw [negList_length, negList_length, hlen]
  have hheq := funcGGo_eq_funcTrigInt z 1 (negList pd.pr_num) (negList pd.qr_num) hlenNeg
  have hneg := funcGGo_negList z 1 pd.pr_num pd.qr_num
  have hDw : (D_wm_int : Rat) = (D_coeff_int : Rat) := rfl
  unfold WmaxCert; rw [hDw]; grind

def det3Int (s p q wm u v : Int) : Int :=
  let a := 2 * s
  let b := p
  let c := q
  let d := 4 * wm - 2 * u
  let e := -2 * v
  let f := 4 * wm + 2 * u
  a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d)

theorem psd3_int_quad_nonneg {a b c d e f : Int}
    (ha : (0 : Int) < a)
    (hm2 : (0 : Int) < a * d - b * b)
    (hdet : (0 : Int) ≤ a * (d * f - e * e) - b * (b * f - c * e) + c * (b * e - c * d))
    (x y z : Rat) :
    0 ≤ (a : Rat) * (x * x) + (d : Rat) * (y * y) + (f : Rat) * (z * z)
        + 2 * (b : Rat) * x * y + 2 * (c : Rat) * x * z + 2 * (e : Rat) * y * z := by
  let aR : Rat := (a : Rat); let bR : Rat := (b : Rat); let cR : Rat := (c : Rat)
  let dR : Rat := (d : Rat); let eR : Rat := (e : Rat); let fR : Rat := (f : Rat)
  let m2R : Rat := aR * dR - bR * bR
  let detR : Rat := aR * (dR * fR - eR * eR) - bR * (bR * fR - cR * eR) + cR * (bR * eR - cR * dR)
  have haR : 0 < aR := intCast_pos ha
  have hm2R : 0 < m2R := by
    have h := intCast_pos hm2
    simp only [Rat.intCast_sub, Rat.intCast_mul] at h; exact h
  have hdetR : 0 ≤ detR := by
    have h := intCast_nonneg hdet
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at h; exact h
  have hpos : 0 < aR * m2R := Rat.mul_pos haR hm2R
  have h1 : 0 ≤ m2R * ((aR * x + bR * y + cR * z) * (aR * x + bR * y + cR * z)) :=
    Rat.mul_nonneg (by grind) (rat_sq_nonneg _)
  have h2 : 0 ≤ (m2R * y + (aR * eR - bR * cR) * z) * (m2R * y + (aR * eR - bR * cR) * z) :=
    rat_sq_nonneg _
  have h3 : 0 ≤ aR * detR * (z * z) :=
    Rat.mul_nonneg (Rat.mul_nonneg (by grind) hdetR) (rat_sq_nonneg z)
  have hid : aR * m2R * (aR * (x * x) + dR * (y * y) + fR * (z * z)
                         + 2 * bR * x * y + 2 * cR * x * z + 2 * eR * y * z)
           = m2R * ((aR * x + bR * y + cR * z) * (aR * x + bR * y + cR * z))
             + (m2R * y + (aR * eR - bR * cR) * z) * (m2R * y + (aR * eR - bR * cR) * z)
             + aR * detR * (z * z) := by
    unfold m2R detR; grind
  have hmul_nn : 0 ≤ aR * m2R * (aR * (x * x) + dR * (y * y) + fR * (z * z)
                                 + 2 * bR * x * y + 2 * cR * x * z + 2 * eR * y * z) := by
    rw [hid]; grind
  exact rat_le_of_mul_le_mul_left hpos (by grind)

theorem psd3_wm_bound {s p q wm u v : Int} (hwm : (0 : Int) ≤ wm)
    (hpsd : (s = 0 ∧ p = 0 ∧ q = 0 ∧ u * u + v * v ≤ (2 * wm) * (2 * wm)) ∨
            ((0 : Int) < 2 * s ∧ (0 : Int) < (2 * s) * (4 * wm - 2 * u) - p * p ∧ (0 : Int) ≤ det3Int s p q wm u v))
    (k : Rat) (w : Qi) :
    -(((2 * wm : Int) : Rat) / (D_coeff_int : Rat) * w.normSq)
    ≤ ((s : Rat) / (D_coeff_int : Rat)) * (k * k)
      + k * (((p : Rat) / (D_coeff_int : Rat)) * w.re + ((q : Rat) / (D_coeff_int : Rat)) * w.im)
      - Qi.dot ⟨(u : Rat) / (D_coeff_int : Rat), (v : Rat) / (D_coeff_int : Rat)⟩ (w * w) := by
  have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
  have hDne : (D_coeff_int : Rat) ≠ 0 := by grind
  have hcD := Rat.mul_inv_cancel (D_coeff_int : Rat) hDne
  rcases hpsd with ⟨hs0, hp0, hq0, hcirc⟩ | ⟨ha, hm2, hdet⟩
  · subst hs0; subst hp0; subst hq0
    let cQi : Qi := ⟨(u : Rat) / (D_coeff_int : Rat), (v : Rat) / (D_coeff_int : Rat)⟩
    have hc_ns : cQi.normSq ≤ (((2 * wm : Int) : Rat) / (D_coeff_int : Rat)) * (((2 * wm : Int) : Rat) / (D_coeff_int : Rat)) := by
      unfold Qi.normSq cQi; simp only []
      have hcircR := Rat.intCast_le_intCast.mpr hcirc
      simp only [Rat.intCast_add, Rat.intCast_mul] at hcircR
      have hinv_sq : 0 ≤ ((D_coeff_int : Rat)⁻¹) * ((D_coeff_int : Rat)⁻¹) := rat_sq_nonneg _
      rw [Rat.div_def, Rat.div_def, Rat.div_def]
      have hmul := rat_mul_le_mul_of_nonneg_right hcircR hinv_sq; grind
    have hwm_r_nn : 0 ≤ ((2 * wm : Int) : Rat) / (D_coeff_int : Rat) :=
      rat_div_nonneg (intCast_nonneg (by omega)) hDpos
    have hdot := Qi.dot_le_of_normSq hwm_r_nn (Qi.normSq_nonneg w) hc_ns (by rw [Qi.normSq_mul]; exact rat_le_refl _)
    have h0r : ((0 : Int) : Rat) / (D_coeff_int : Rat) = 0 := by
      have : ((0 : Int) : Rat) = 0 := rfl; rw [this, Rat.div_def]; grind
    change -(((2 * wm : Int) : Rat) / (D_coeff_int : Rat) * w.normSq)
         ≤ (((0 : Int) : Rat) / (D_coeff_int : Rat)) * (k * k)
           + k * ((((0 : Int) : Rat) / (D_coeff_int : Rat)) * w.re + (((0 : Int) : Rat) / (D_coeff_int : Rat)) * w.im)
           - Qi.dot cQi (w * w)
    rw [h0r]; grind
  · have hq := psd3_int_quad_nonneg (a := 2 * s) (b := p) (c := q) (d := 4 * wm - 2 * u) (e := -2 * v) (f := 4 * wm + 2 * u)
                 ha hm2 hdet k w.re w.im
    have h2D : (0 : Rat) < 2 * (D_coeff_int : Rat) := by grind
    have hq_eq : ((2 * s : Int) : Rat) * (k * k) + ((4 * wm - 2 * u : Int) : Rat) * (w.re * w.re)
                 + ((4 * wm + 2 * u : Int) : Rat) * (w.im * w.im)
                 + 2 * (p : Rat) * k * w.re + 2 * (q : Rat) * k * w.im + 2 * ((-2 * v : Int) : Rat) * w.re * w.im
               = 2 * (D_coeff_int : Rat) * (
                   ((s : Rat) / (D_coeff_int : Rat)) * (k * k)
                   + k * (((p : Rat) / (D_coeff_int : Rat)) * w.re + ((q : Rat) / (D_coeff_int : Rat)) * w.im)
                   - Qi.dot ⟨(u : Rat) / (D_coeff_int : Rat), (v : Rat) / (D_coeff_int : Rat)⟩ (w * w)
                   + ((2 * wm : Int) : Rat) / (D_coeff_int : Rat) * w.normSq) := by
      unfold Qi.dot Qi.normSq; rw [Qi.mul_re, Qi.mul_im]
      simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.div_def]
      have h2i : ((2 : Int) : Rat) = 2 := rfl
      have h4i : ((4 : Int) : Rat) = 4 := rfl
      rw [h2i, h4i]; grind
    rw [hq_eq] at hq
    have hnn : 0 ≤ ((s : Rat) / (D_coeff_int : Rat)) * (k * k)
        + k * (((p : Rat) / (D_coeff_int : Rat)) * w.re + ((q : Rat) / (D_coeff_int : Rat)) * w.im)
        - Qi.dot ⟨(u : Rat) / (D_coeff_int : Rat), (v : Rat) / (D_coeff_int : Rat)⟩ (w * w)
        + ((2 * wm : Int) : Rat) / (D_coeff_int : Rat) * w.normSq :=
      rat_le_of_mul_le_mul_left h2D (by have h0 : 2 * (D_coeff_int : Rat) * 0 = 0 := (by grind); rw [h0]; exact hq)
    grind




/-! ## Section 5: Finite-Set Combinatorics & Exponential Sum Identities -/

def sumRangeQi (f : Nat → Qi) : Nat → Qi
  | 0 => Qi.zero
  | m + 1 => sumRangeQi f m + f m

def sumRangeRat (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | m + 1 => sumRangeRat f m + f m

def sumRangeNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumRangeNat f m + f m

def sumListQi (L : List Nat) (f : Nat → Qi) : Qi :=
  match L with
  | [] => Qi.zero
  | a :: rest => f a + sumListQi rest f

def sumListRat (L : List Nat) (f : Nat → Rat) : Rat :=
  match L with
  | [] => 0
  | a :: rest => f a + sumListRat rest f

theorem sumRangeQi_eq_geomSum (w : Qi) : ∀ n : Nat, sumRangeQi (fun m => w.pow m) (n + 1) = Qi.geomSum w n
  | 0 => by simp [sumRangeQi, Qi.geomSum, Qi.pow, Qi.zero_add]
  | n + 1 => by rw [sumRangeQi, Qi.geomSum, sumRangeQi_eq_geomSum w n]

theorem sumRangeQi_add (f g : Nat → Qi) : ∀ N : Nat,
    sumRangeQi (fun m => f m + g m) N = sumRangeQi f N + sumRangeQi g N
  | 0 => by simp [sumRangeQi, Qi.add_zero]
  | N + 1 => by
    simp only [sumRangeQi, sumRangeQi_add f g N]
    apply Qi.ext
    · simp only [Qi.add_re]; grind
    · simp only [Qi.add_im]; grind

theorem sumRangeQi_sub (f g : Nat → Qi) : ∀ N : Nat,
    sumRangeQi (fun m => f m - g m) N = sumRangeQi f N - sumRangeQi g N
  | 0 => by
    simp [sumRangeQi]; apply Qi.ext
    · rw [Qi.sub_re]; unfold Qi.zero; simp; grind
    · rw [Qi.sub_im]; unfold Qi.zero; simp; grind
  | N + 1 => by
    simp only [sumRangeQi, sumRangeQi_sub f g N]
    apply Qi.ext
    · rw [Qi.add_re, Qi.sub_re, Qi.sub_re, Qi.sub_re, Qi.add_re, Qi.add_re]; grind
    · rw [Qi.add_im, Qi.sub_im, Qi.sub_im, Qi.sub_im, Qi.add_im, Qi.add_im]; grind

theorem sumRangeQi_split (f : Nat → Qi) (n : Nat) :
    sumRangeQi (fun m => if m ≤ n then f m else Qi.zero) (2 * n + 1) = sumRangeQi f (n + 1) := by
  have hge : ∀ k : Nat, sumRangeQi (fun m => if m ≤ n then f m else Qi.zero) (n + 1 + k) = sumRangeQi f (n + 1) := by
    intro k
    induction k with
    | zero =>
      -- All m < n + 1 satisfy m <= n!
      have heq : ∀ j : Nat, j ≤ n + 1 → sumRangeQi (fun m => if m ≤ n then f m else Qi.zero) j = sumRangeQi f j := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j' ihj =>
          simp only [sumRangeQi, ihj (by omega)]
          have hle : j' ≤ n := by omega
          simp [hle]
      simpa using heq (n + 1) (Nat.le_refl _)
    | succ k' ihk =>
      have hstep : n + 1 + (k' + 1) = (n + 1 + k') + 1 := by omega
      rw [hstep, sumRangeQi, ihk]
      have hgt : ¬(n + 1 + k' ≤ n) := by omega
      simp [hgt, Qi.add_zero]
  have heq2 : 2 * n + 1 = n + 1 + n := by omega
  rw [heq2]; exact hge n

theorem sumRangeQi_smul_const (q : Rat) (f : Nat → Qi) : ∀ N : Nat,
    sumRangeQi (fun m => Qi.smul q (f m)) N = Qi.smul q (sumRangeQi f N)
  | 0 => by simp [sumRangeQi, Qi.smul_zero]
  | N + 1 => by simp [sumRangeQi, sumRangeQi_smul_const q f N, Qi.smul_add]

theorem sumRangeQi_normSq_le {f : Nat → Qi} {g : Nat → Rat} :
    ∀ N : Nat, (∀ m < N, 0 ≤ g m ∧ (f m).normSq ≤ g m * g m) →
      (sumRangeQi f N).normSq ≤ (sumRangeRat g N) * (sumRangeRat g N) ∧ 0 ≤ sumRangeRat g N
  | 0, _ => by simp [sumRangeQi, sumRangeRat, Qi.normSq, Qi.zero]; grind
  | N + 1, h => by
    have ih := sumRangeQi_normSq_le N (fun m hm => h m (by omega))
    have hN := h N (by omega)
    simp only [sumRangeQi, sumRangeRat]
    exact ⟨Qi.normSq_add_le ih.2 hN.1 ih.1 hN.2, by grind⟩

theorem sumRangeNat_cast (f : Nat → Nat) : ∀ N : Nat,
    ((sumRangeNat f N : Nat) : Rat) = sumRangeRat (fun m => (f m : Rat)) N
  | 0 => rfl
  | N + 1 => by rw [sumRangeNat, sumRangeRat, natCast_add_rat, sumRangeNat_cast f N]

theorem sumRangeRat_le {f g : Nat → Rat} :
    ∀ N : Nat, (∀ m < N, f m ≤ g m) → sumRangeRat f N ≤ sumRangeRat g N
  | 0, _ => by simp [sumRangeRat]; grind
  | N + 1, h => by
    have ih := sumRangeRat_le N (fun m hm => h m (by omega))
    have hN := h N (by omega)
    simp only [sumRangeRat]; grind

theorem sumRangeRat_mul_left (c : Rat) (f : Nat → Rat) : ∀ N : Nat,
    sumRangeRat (fun m => c * f m) N = c * sumRangeRat f N
  | 0 => by simp [sumRangeRat]
  | N + 1 => by simp [sumRangeRat, sumRangeRat_mul_left c f N]; grind

theorem sumRangeRat_add (f g : Nat → Rat) : ∀ N : Nat,
    sumRangeRat (fun m => f m + g m) N = sumRangeRat f N + sumRangeRat g N
  | 0 => by simp [sumRangeRat]; grind
  | N + 1 => by simp [sumRangeRat, sumRangeRat_add f g N]; grind

theorem sumRangeQi_dot (c : Qi) (f : Nat → Qi) : ∀ N : Nat,
    Qi.dot c (sumRangeQi f N) = sumRangeRat (fun m => Qi.dot c (f m)) N
  | 0 => by simp [sumRangeQi, sumRangeRat, Qi.dot, Qi.zero]; grind
  | N + 1 => by
    simp only [sumRangeQi, sumRangeRat, ← sumRangeQi_dot c f N]
    unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind

theorem sumRangeQi_single (M x : Nat) (hx : x < M) (f : Nat → Qi) :
    sumRangeQi (fun m => if x = m then f m else Qi.zero) M = f x := by
  induction M with
  | zero => omega
  | succ M' ih =>
    simp only [sumRangeQi]
    by_cases hxm : x = M'
    · subst hxm
      have hz : ∀ k : Nat, k ≤ x → sumRangeQi (fun m => if x = m then f m else Qi.zero) k = Qi.zero := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k' ihk =>
          simp only [sumRangeQi, ihk (by omega)]
          have hne : ¬(x = k') := by omega
          simp [hne, Qi.add_zero]
      rw [hz x (Nat.le_refl x), Qi.zero_add]; simp
    · have hlt : x < M' := by omega
      rw [ih hlt]; simp [hxm, Qi.add_zero]

-- Universal Histogram Identity!
theorem histogram_sumRangeQi (M : Nat) (L : List Nat) (hL : ∀ x ∈ L, x < M) (f : Nat → Qi) :
    sumRangeQi (fun m => Qi.smul ((L.count m : Nat) : Rat) (f m)) M = sumListQi L f := by
  induction L with
  | nil =>
    have hz : ∀ k : Nat, sumRangeQi (fun m => Qi.smul (([].count m : Nat) : Rat) (f m)) k = Qi.zero := by
      intro k; induction k with
      | zero => rfl
      | succ k' ihk =>
        have h0c : ((0 : Nat) : Rat) = 0 := rfl
        rw [sumRangeQi, ihk, List.count_nil, h0c, Qi.zero_smul, Qi.add_zero]
    simpa [sumListQi] using hz M
  | cons x rest ih =>
    have hx : x < M := hL x (by simp)
    have hrest : ∀ y ∈ rest, y < M := fun y hy => hL y (by simp [hy])
    have hcnt : ∀ m, Qi.smul (((x :: rest).count m : Nat) : Rat) (f m)
                   = (if x = m then f m else Qi.zero) + Qi.smul ((rest.count m : Nat) : Rat) (f m) := by
      intro m
      rw [List.count_cons]
      by_cases hxm : x = m
      · subst hxm; simp [natCast_succ_rat, Qi.add_smul, Qi.one_smul, Qi.add_comm]
      · have hbeq : (x == m) = false := beq_false_of_ne hxm
        simp [hxm, hbeq, Qi.zero_add]
    have hfun : (fun m => Qi.smul (((x :: rest).count m : Nat) : Rat) (f m))
              = (fun m => (if x = m then f m else Qi.zero) + Qi.smul ((rest.count m : Nat) : Rat) (f m)) :=
      funext hcnt
    rw [hfun, sumRangeQi_add, sumRangeQi_single M x hx f, ih hrest]
    rfl

theorem histogram_sumRangeNat (M : Nat) (L : List Nat) (hL : ∀ x ∈ L, x < M) :
    sumRangeNat (fun m => L.count m) M = L.length := by
  have hq := histogram_sumRangeQi M L hL (fun _ => Qi.one)
  have h1 : (sumRangeQi (fun m => Qi.smul ((L.count m : Nat) : Rat) Qi.one) M).re
          = ((sumRangeNat (fun m => L.count m) M : Nat) : Rat) := by
    rw [sumRangeNat_cast]
    clear hq hL
    induction M with
    | zero => rfl
    | succ M' ih =>
      simp only [sumRangeQi, sumRangeRat, Qi.add_re, ih]
      unfold Qi.smul Qi.one; simp
  have h2 : (sumListQi L (fun _ => Qi.one)).re = (L.length : Rat) := by
    clear hq hL h1
    induction L with
    | nil => rfl
    | cons a rest ih =>
      simp only [sumListQi, List.length_cons, Qi.add_re, ih, natCast_succ_rat]
      unfold Qi.one; simp; grind
  have hre : (sumRangeQi (fun m => Qi.smul ((L.count m : Nat) : Rat) Qi.one) M).re = (sumListQi L (fun _ => Qi.one)).re :=
    congrArg Qi.re hq
  rw [h1, h2] at hre
  have hle1 : sumRangeNat (fun m => L.count m) M ≤ L.length := natCast_le_of_rat_le (by grind)
  have hle2 : L.length ≤ sumRangeNat (fun m => L.count m) M := natCast_le_of_rat_le (by grind)
  omega

theorem sumListQi_append (L1 L2 : List Nat) (f : Nat → Qi) :
    sumListQi (L1 ++ L2) f = sumListQi L1 f + sumListQi L2 f := by
  induction L1 with
  | nil => simp [sumListQi, Qi.zero_add]
  | cons a rest ih => simp [sumListQi, ih, Qi.add_assoc]

theorem sumListQi_map (L : List Nat) (g : Nat → Nat) (f : Nat → Qi) :
    sumListQi (L.map g) f = sumListQi L (fun x => f (g x)) := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp [sumListQi, ih]

theorem sumListQi_mul_left (c : Qi) (L : List Nat) (f : Nat → Qi) :
    c * sumListQi L f = sumListQi L (fun x => c * f x) := by
  induction L with
  | nil => simp [sumListQi, Qi.mul_zero]
  | cons a rest ih => simp [sumListQi, Qi.mul_add, ih]

theorem sumListQi_flatMap_add (A : List Nat) (w : Qi) :
    sumListQi (A.flatMap (fun a => A.map (fun b => a + b))) (fun m => w.pow m)
    = sumListQi A (fun a => w.pow a) * sumListQi A (fun b => w.pow b) := by
  have hgo : ∀ L : List Nat,
      sumListQi (L.flatMap (fun a => A.map (fun b => a + b))) (fun m => w.pow m)
      = sumListQi L (fun a => w.pow a) * sumListQi A (fun b => w.pow b) := by
    intro L
    induction L with
    | nil => simp [sumListQi, Qi.zero_mul]
    | cons a rest ih =>
      have hmap : sumListQi A (fun b => w.pow (a + b)) = sumListQi A (fun b => w.pow a * w.pow b) := by
        clear ih
        induction A with
        | nil => rfl
        | cons x xs _ => simp [Qi.pow_add]
      simp only [List.flatMap_cons, sumListQi_append, ih, sumListQi, Qi.add_mul]
      rw [sumListQi_map, hmap, ← sumListQi_mul_left]
  exact hgo A

theorem sumListRat_nonneg {L : List Nat} {f : Nat → Rat} (h : ∀ a ∈ L, 0 ≤ f a) :
    0 ≤ sumListRat L f := by
  induction L with
  | nil => simp [sumListRat]; grind
  | cons a rest ih =>
    simp only [sumListRat]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    grind

theorem sumListRat_const (L : List Nat) (c : Rat) :
    sumListRat L (fun _ => c) = (L.length : Rat) * c := by
  induction L with
  | nil => simp [sumListRat]
  | cons a rest ih => simp only [sumListRat, List.length_cons, ih, natCast_succ_rat]; grind

theorem sumListRat_add (L : List Nat) (f g : Nat → Rat) :
    sumListRat L (fun a => f a + g a) = sumListRat L f + sumListRat L g := by
  induction L with
  | nil => simp [sumListRat]; grind
  | cons a rest ih => simp only [sumListRat, ih]; grind

theorem sumListRat_mul_left (c : Rat) (L : List Nat) (f : Nat → Rat) :
    sumListRat L (fun a => c * f a) = c * sumListRat L f := by
  induction L with
  | nil => simp [sumListRat]
  | cons a rest ih => simp only [sumListRat, ih]; grind

theorem sumListQi_dot_right (c : Qi) (L : List Nat) (f : Nat → Qi) :
    Qi.dot c (sumListQi L f) = sumListRat L (fun x => Qi.dot c (f x)) := by
  induction L with
  | nil => simp [sumListQi, sumListRat, Qi.dot, Qi.zero]; grind
  | cons a rest ih =>
    simp only [sumListQi, sumListRat, ← ih]
    unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind

theorem sumListQi_dot_left (L : List Nat) (f : Nat → Qi) (c : Qi) :
    Qi.dot (sumListQi L f) c = sumListRat L (fun x => Qi.dot (f x) c) := by
  induction L with
  | nil => simp [sumListQi, sumListRat, Qi.dot, Qi.zero]; grind
  | cons a rest ih =>
    simp only [sumListQi, sumListRat, ← ih]
    unfold Qi.dot; rw [Qi.add_re, Qi.add_im]; grind

theorem expSum_normSq (A : List Nat) {z : Qi} (hz : z.normSq = 1) (r : Nat) :
    (sumListQi A (fun a => (z.pow r).pow a)).normSq
    = sumListRat A (fun a => sumListRat A (fun b => ((z.pow (if a ≥ b then a - b else b - a)).pow r).re)) := by
  have h1 : (sumListQi A (fun a => (z.pow r).pow a)).normSq
          = Qi.dot (sumListQi A (fun a => (z.pow r).pow a)) (sumListQi A (fun b => (z.pow r).pow b)) := rfl
  rw [h1, sumListQi_dot_left]
  have h2 : ∀ a, Qi.dot ((z.pow r).pow a) (sumListQi A (fun b => (z.pow r).pow b))
               = sumListRat A (fun b => ((z.pow (if a ≥ b then a - b else b - a)).pow r).re) := by
    intro a
    rw [sumListQi_dot_right]
    have h3 : ∀ b, Qi.dot ((z.pow r).pow a) ((z.pow r).pow b)
                 = ((z.pow (if a ≥ b then a - b else b - a)).pow r).re := by
      intro b
      rw [Qi.pow_diff_re (Qi.normSq_pow_one hz r) a b, ← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
    have hfun : (fun b => Qi.dot ((z.pow r).pow a) ((z.pow r).pow b))
              = (fun b => ((z.pow (if a ≥ b then a - b else b - a)).pow r).re) := funext h3
    rw [hfun]
  have hfun2 : (fun a => Qi.dot ((z.pow r).pow a) (sumListQi A (fun b => (z.pow r).pow b)))
             = (fun a => sumListRat A (fun b => ((z.pow (if a ≥ b then a - b else b - a)).pow r).re)) := funext h2
  rw [hfun2]

-- Counting helpers on Nodup lists:
theorem count_ge_one_of_mem {L : List Nat} {x : Nat} (h : x ∈ L) : 1 ≤ L.count x := by
  induction L with
  | nil => cases h
  | cons a rest ih =>
    rw [List.count_cons]
    cases h with
    | head => simp
    | tail _ hmem =>
      have := ih hmem
      omega

theorem count_flatMap_add_ge_two {A : List Nat} (hnd : A.Nodup) {a b m : Nat}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) (hsum : a + b = m) :
    2 ≤ (A.flatMap (fun x => A.map (fun y => x + y))).count m := by
  -- Prove for general outer list L with L.Nodup, a ∈ L, b ∈ L, a ≠ b!
  have hgen : ∀ L : List Nat, L.Nodup → a ∈ L → b ∈ L →
      2 ≤ (L.flatMap (fun x => A.map (fun y => x + y))).count m := by
    intro L hLnd haL hbL
    induction L with
    | nil => cases haL
    | cons x rest ih =>
      rw [List.nodup_cons] at hLnd
      rw [List.flatMap_cons, List.count_append]
      have hmem_a : m ∈ A.map (fun y => a + y) := List.mem_map.mpr ⟨b, hb, hsum⟩
      have hmem_b : m ∈ A.map (fun y => b + y) := List.mem_map.mpr ⟨a, ha, by omega⟩
      cases haL with
      | head =>
        cases hbL with
        | head => exact absurd rfl hne
        | tail _ hbR =>
          have h1 : 1 ≤ (A.map (fun y => a + y)).count m := count_ge_one_of_mem hmem_a
          have h2 : 1 ≤ (rest.flatMap (fun x => A.map (fun y => x + y))).count m := by
            apply count_ge_one_of_mem
            exact List.mem_flatMap.mpr ⟨b, hbR, hmem_b⟩
          omega
      | tail _ haR =>
        cases hbL with
        | head =>
          have h1 : 1 ≤ (A.map (fun y => b + y)).count m := count_ge_one_of_mem hmem_b
          have h2 : 1 ≤ (rest.flatMap (fun x => A.map (fun y => x + y))).count m := by
            apply count_ge_one_of_mem
            exact List.mem_flatMap.mpr ⟨a, haR, hmem_a⟩
          omega
        | tail _ hbR =>
          have h2 := ih hLnd.2 haR hbR
          omega
  exact hgen A hnd ha hb



theorem sumListQi_re (L : List Nat) (f : Nat → Qi) :
    (sumListQi L f).re = sumListRat L (fun a => (f a).re) := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [sumListQi, sumListRat, Qi.add_re, ih]

theorem sumListQi_im (L : List Nat) (f : Nat → Qi) :
    (sumListQi L f).im = sumListRat L (fun a => (f a).im) := by
  induction L with
  | nil => rfl
  | cons a rest ih => simp only [sumListQi, sumListRat, Qi.add_im, ih]

theorem sumListRat_le {L : List Nat} {f g : Nat → Rat} (h : ∀ a ∈ L, f a ≤ g a) :
    sumListRat L f ≤ sumListRat L g := by
  induction L with
  | nil => simp [sumListRat]; grind
  | cons a rest ih =>
    simp only [sumListRat]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    grind

def sumListInt : List Int → Int
  | [] => 0
  | a :: rest => a + sumListInt rest




/-! ## Section 4: Pure-Rational Rotation ζ_n ∈ Q(i), Taylor Tracking & Geometric Sum Bounds -/

def pEval2 : List (List Int) → Rat → Rat → Rat
  | [], _, _ => 0
  | p :: rest, θ, h => pEval p θ + h * pEval2 rest θ h

def pAdd2 : List (List Int) → List (List Int) → List (List Int)
  | [], Q => Q
  | P, [] => P
  | p :: P, q :: Q => pAdd p q :: pAdd2 P Q

def pSub2 : List (List Int) → List (List Int) → List (List Int)
  | P, [] => P
  | [], q :: Q => pSub [] q :: pSub2 [] Q
  | p :: P, q :: Q => pSub p q :: pSub2 P Q

def pScale2 (s : Int) : List (List Int) → List (List Int)
  | [] => []
  | p :: P => pScale s p :: pScale2 s P

def pMulTheta : List (List Int) → List (List Int)
  | [] => []
  | p :: P => (0 :: p) :: pMulTheta P

def pShift : List Int → List (List Int)
  | [] => []
  | a :: rest =>
    let sr := pShift rest
    pAdd2 [[a]] (pAdd2 (pMulTheta sr) ([] :: sr))

theorem pEval2_add (P Q : List (List Int)) (θ h : Rat) :
    pEval2 (pAdd2 P Q) θ h = pEval2 P θ h + pEval2 Q θ h := by
  induction P generalizing Q with
  | nil => simp [pAdd2, pEval2]; grind
  | cons p P ih =>
    cases Q with
    | nil => simp [pAdd2, pEval2]; grind
    | cons q Q =>
      simp only [pAdd2, pEval2, pEval_add, ih]
      grind

theorem pEval2_sub (P Q : List (List Int)) (θ h : Rat) :
    pEval2 (pSub2 P Q) θ h = pEval2 P θ h - pEval2 Q θ h := by
  induction P generalizing Q with
  | nil =>
    induction Q with
    | nil => simp [pSub2, pEval2]; grind
    | cons q Q ihq =>
      simp only [pSub2, pEval2, pEval_sub, pEval_nil, ihq]
      grind
  | cons p P ih =>
    cases Q with
    | nil => simp [pSub2, pEval2]; grind
    | cons q Q =>
      simp only [pSub2, pEval2, pEval_sub, ih]
      grind

theorem pEval2_scale (s : Int) (P : List (List Int)) (θ h : Rat) :
    pEval2 (pScale2 s P) θ h = (s : Rat) * pEval2 P θ h := by
  induction P with
  | nil => simp [pScale2, pEval2]
  | cons p P ih =>
    simp only [pScale2, pEval2, pEval_scale, ih]
    grind

theorem pEval2_mulTheta (P : List (List Int)) (θ h : Rat) :
    pEval2 (pMulTheta P) θ h = θ * pEval2 P θ h := by
  induction P with
  | nil => simp [pMulTheta, pEval2]
  | cons p P ih =>
    simp only [pMulTheta, pEval2, pEval_cons, ih]
    grind

theorem pEval2_shift (p : List Int) (θ h : Rat) :
    pEval p (θ + h) = pEval2 (pShift p) θ h := by
  induction p with
  | nil => simp [pShift, pEval, pEval2]
  | cons a rest ih =>
    simp only [pEval_cons, pShift, pEval2_add, pEval2_mulTheta, ih]
    have h1 : pEval2 [[a]] θ h = (a : Rat) := by simp [pEval2, pEval]; grind
    have h2 : pEval2 ([] :: pShift rest) θ h = h * pEval2 (pShift rest) θ h := by simp [pEval2, pEval]; grind
    rw [h1, h2]
    grind

-- Exact integer evaluation of pEval p (num / den)
def pEvalFracInt (num den : Int) : List Int → Int × Int
  | [] => (0, 1)
  | a :: rest =>
    let (v, d) := pEvalFracInt num den rest
    (a * (den * d) + num * v, den * d)

theorem pEvalFracInt_sound (num den : Int) (hden : (0 : Int) < den) :
    ∀ (p : List Int),
      (0 : Int) < (pEvalFracInt num den p).2 ∧
      ((pEvalFracInt num den p).1 : Rat) = ((pEvalFracInt num den p).2 : Rat) * pEval p ((num : Rat) / (den : Rat))
  | [] => by simp [pEvalFracInt, pEval]
  | a :: rest => by
    have ih := pEvalFracInt_sound num den hden rest
    unfold pEvalFracInt
    simp only [pEval_cons]
    have hd_pos : (0 : Int) < den * (pEvalFracInt num den rest).2 := Int.mul_pos hden ih.1
    constructor
    · exact hd_pos
    · rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, ih.2]
      have hdne : (den : Rat) ≠ 0 := by have := intCast_pos hden; grind
      rw [Rat.div_def]
      have hc := Rat.mul_inv_cancel (den : Rat) hdne
      grind

-- Exact integer evaluation of pEval (pAbs p) (num / den)
def pEvalAbsFracInt (num den : Int) : List Int → Int × Int
  | [] => (0, 1)
  | a :: rest =>
    let (v, d) := pEvalAbsFracInt num den rest
    (Int.ofNat a.natAbs * (den * d) + num * v, den * d)

theorem pEvalAbsFracInt_sound (num den : Int) (hden : (0 : Int) < den) :
    ∀ (p : List Int),
      (0 : Int) < (pEvalAbsFracInt num den p).2 ∧
      ((pEvalAbsFracInt num den p).1 : Rat) = ((pEvalAbsFracInt num den p).2 : Rat) * pEval (pAbs p) ((num : Rat) / (den : Rat))
  | [] => by simp [pEvalAbsFracInt, pAbs, pEval]
  | a :: rest => by
    have ih := pEvalAbsFracInt_sound num den hden rest
    unfold pEvalAbsFracInt
    simp only [pAbs, pEval_cons]
    have hd_pos : (0 : Int) < den * (pEvalAbsFracInt num den rest).2 := Int.mul_pos hden ih.1
    constructor
    · exact hd_pos
    · rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul, Rat.intCast_mul, ih.2]
      have hdne : (den : Rat) ≠ 0 := by have := intCast_pos hden; grind
      rw [Rat.div_def]
      have hc := Rat.mul_inv_cancel (den : Rat) hdne
      grind

-- Horner integer bound on |pEval2 cols θ h| for 0 ≤ θ ≤ tNum/tDen and 0 ≤ h ≤ hNum/hDen
def pEval2BoundInt (tNum tDen hNum hDen : Int) : List (List Int) → Int × Int
  | [] => (0, 1)
  | p :: rest =>
    let (v1, d1) := pEvalAbsFracInt tNum tDen p
    let (v2, d2) := pEval2BoundInt tNum tDen hNum hDen rest
    (v1 * (hDen * d2) + hNum * v2 * d1, d1 * (hDen * d2))

theorem pEval2BoundInt_sound {tNum tDen hNum hDen : Int}
    (htNum : (0 : Int) ≤ tNum) (htDen : (0 : Int) < tDen)
    (hhNum : (0 : Int) ≤ hNum) (hhDen : (0 : Int) < hDen)
    {θ h : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (tNum : Rat) / (tDen : Rat))
    (hh0 : 0 ≤ h) (hh1 : h ≤ (hNum : Rat) / (hDen : Rat)) :
    ∀ cols : List (List Int),
      (0 : Int) < (pEval2BoundInt tNum tDen hNum hDen cols).2 ∧
      -(((pEval2BoundInt tNum tDen hNum hDen cols).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen cols).2 : Rat)) ≤ pEval2 cols θ h ∧
      pEval2 cols θ h ≤ ((pEval2BoundInt tNum tDen hNum hDen cols).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen cols).2 : Rat)
  | [] => by simp [pEval2BoundInt, pEval2]; grind
  | p :: rest => by
    have ih := pEval2BoundInt_sound htNum htDen hhNum hhDen hθ0 hθ1 hh0 hh1 rest
    have hp := pEvalAbsFracInt_sound tNum tDen htDen p
    unfold pEval2BoundInt
    have hd_pos : (0 : Int) < (pEvalAbsFracInt tNum tDen p).2 * (hDen * (pEval2BoundInt tNum tDen hNum hDen rest).2) :=
      Int.mul_pos hp.1 (Int.mul_pos hhDen ih.1)
    have hfrac : (((pEvalAbsFracInt tNum tDen p).1 * (hDen * (pEval2BoundInt tNum tDen hNum hDen rest).2) +
                   hNum * (pEval2BoundInt tNum tDen hNum hDen rest).1 * (pEvalAbsFracInt tNum tDen p).2 : Int) : Rat) /
                 (((pEvalAbsFracInt tNum tDen p).2 * (hDen * (pEval2BoundInt tNum tDen hNum hDen rest).2) : Int) : Rat)
               = pEval (pAbs p) ((tNum : Rat) / (tDen : Rat)) +
                 ((hNum : Rat) / (hDen : Rat)) *
                 (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)) := by
      have hd1ne : ((pEvalAbsFracInt tNum tDen p).2 : Rat) ≠ 0 := by have := intCast_pos hp.1; grind
      have hhDne : (hDen : Rat) ≠ 0 := by have := intCast_pos hhDen; grind
      have hd2ne : ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) ≠ 0 := by have := intCast_pos ih.1; grind
      have hprod_ne : ((pEvalAbsFracInt tNum tDen p).2 : Rat) * ((hDen : Rat) * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)) ≠ 0 := by
        have := intCast_pos hd_pos; rw [Rat.intCast_mul, Rat.intCast_mul] at this; grind
      have hc1 := Rat.mul_inv_cancel ((pEvalAbsFracInt tNum tDen p).2 : Rat) hd1ne
      have hch := Rat.mul_inv_cancel (hDen : Rat) hhDne
      have hc2 := Rat.mul_inv_cancel ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) hd2ne
      have hcp := Rat.mul_inv_cancel (((pEvalAbsFracInt tNum tDen p).2 : Rat) * ((hDen : Rat) * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat))) hprod_ne
      have hinv : (((pEvalAbsFracInt tNum tDen p).2 : Rat) * ((hDen : Rat) * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)))⁻¹
                = ((pEvalAbsFracInt tNum tDen p).2 : Rat)⁻¹ * ((hDen : Rat)⁻¹ * ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)⁻¹) := by
        grind
      simp only [Rat.intCast_add, Rat.intCast_mul]
      rw [hp.2, Rat.div_def, Rat.div_def, Rat.div_def, hinv]
      grind
    refine ⟨hd_pos, ?_, ?_⟩
    · rw [hfrac]; simp only [pEval2]
      have hbp := pEval_abs_bound hθ0 hθ1 (p := p)
      have hBnn : 0 ≤ ((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) := by
        have := ih.2.1; have := ih.2.2; grind
      have hhm1 : -(h * (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat))) ≤ h * pEval2 rest θ h := by
        have := Rat.mul_le_mul_of_nonneg_left ih.2.1 hh0; grind
      have hhm2 : h * (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat))
                ≤ ((hNum : Rat) / (hDen : Rat)) * (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)) :=
        rat_mul_le_mul_of_nonneg_right hh1 hBnn
      grind
    · rw [hfrac]; simp only [pEval2]
      have hbp := pEval_abs_bound hθ0 hθ1 (p := p)
      have hBnn : 0 ≤ ((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat) := by
        have := ih.2.1; have := ih.2.2; grind
      have hhm1 : h * pEval2 rest θ h ≤ h * (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)) :=
        Rat.mul_le_mul_of_nonneg_left ih.2.2 hh0
      have hhm2 : h * (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat))
                ≤ ((hNum : Rat) / (hDen : Rat)) * (((pEval2BoundInt tNum tDen hNum hDen rest).1 : Rat) / ((pEval2BoundInt tNum tDen hNum hDen rest).2 : Rat)) :=
        rat_mul_le_mul_of_nonneg_right hh1 hBnn
      grind


def alpha6_rat : Rat := (1047197 : Rat) / (1000000 : Rat)
def D_tay_int : Int := 6227020800
def polyC_int : List Int := [6227020800, 0, -3113510400, 0, 259459200, 0, -8648640, 0, 154440, 0, -1716, 0, 13]
def polyS_int : List Int := [0, 6227020800, 0, -1037836800, 0, 51891840, 0, -1235520, 0, 17160, 0, -156, 0, 1]

def C_tay (θ : Rat) : Rat := pEval polyC_int θ / (D_tay_int : Rat)
def S_tay (θ : Rat) : Rat := pEval polyS_int θ / (D_tay_int : Rat)
def tayQi (θ : Rat) : Qi := ⟨C_tay θ, S_tay θ⟩

def zetaN (n : Nat) : Qi := stereoQi (alpha6_rat / (2 * (n : Rat)))

theorem zetaN_normSq (n : Nat) : (zetaN n).normSq = 1 := stereoQi_normSq _

def w6 : Qi := ⟨(c6_int : Rat) / (d6_int : Rat), (s6_int : Rat) / (d6_int : Rat)⟩

theorem w6_normSq : w6.normSq = 1 := by
  have hpyth : c6_int * c6_int + s6_int * s6_int = d6_int * d6_int := by decide
  exact rayQi_normSq (x := c6_int) (y := s6_int) (d := d6_int) (by decide) hpyth

def hexPow (r : Nat) : Qi :=
  match r % 6 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨(c6_int : Rat) / (d6_int : Rat), (s6_int : Rat) / (d6_int : Rat)⟩
  | 2 => ⟨-(c6_int : Rat) / (d6_int : Rat), (s6_int : Rat) / (d6_int : Rat)⟩
  | 3 => ⟨-1, 0⟩
  | 4 => ⟨-(c6_int : Rat) / (d6_int : Rat), -(s6_int : Rat) / (d6_int : Rat)⟩
  | _ => ⟨(c6_int : Rat) / (d6_int : Rat), -(s6_int : Rat) / (d6_int : Rat)⟩

theorem hexPow_normSq (r : Nat) : (hexPow r).normSq = 1 := by
  have hw := w6_normSq
  unfold w6 Qi.normSq at hw
  unfold hexPow Qi.normSq
  have hmod : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;> simp only [h] <;> grind

theorem hexPow_step_err (k : Nat) :
    (w6 * hexPow k - hexPow (k + 1)).normSq ≤ ((6 : Rat) / 100000000) * ((6 : Rat) / 100000000) := by
  have hpyth : c6_int * c6_int + s6_int * s6_int = d6_int * d6_int := by decide
  have hpythR : (c6_int : Rat) * (c6_int : Rat) + (s6_int : Rat) * (s6_int : Rat) = (d6_int : Rat) * (d6_int : Rat) := by
    have h1 := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth)
    have h2 := Rat.intCast_le_intCast.mpr (Int.le_of_eq hpyth.symm)
    simp only [Rat.intCast_add, Rat.intCast_mul] at h1 h2; grind
  have hd_pos : (0 : Rat) < (d6_int : Rat) := intCast_pos (by decide)
  have hd_ne : (d6_int : Rat) ≠ 0 := by grind
  have hcd := Rat.mul_inv_cancel (d6_int : Rat) hd_ne
  have hsq_bound : (((c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) * (c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) +
                    (2 * c6_int * s6_int - s6_int * d6_int) * (2 * c6_int * s6_int - s6_int * d6_int)) : Int) * (100000000 * 100000000)
                   ≤ (6 * 6) * ((d6_int * d6_int) * (d6_int * d6_int)) := by decide
  have hsq_rat :
      (((c6_int : Rat) / (d6_int : Rat)) * ((c6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        + ((c6_int : Rat) / (d6_int : Rat))) *
      (((c6_int : Rat) / (d6_int : Rat)) * ((c6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        + ((c6_int : Rat) / (d6_int : Rat)))
      +
      (2 * ((c6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat))) *
      (2 * ((c6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
        - ((s6_int : Rat) / (d6_int : Rat)))
      ≤ ((6 : Rat) / 100000000) * ((6 : Rat) / 100000000) := by
    have hF := rat_frac_le
      (a := (c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) * (c6_int * c6_int - s6_int * s6_int + c6_int * d6_int) +
            (2 * c6_int * s6_int - s6_int * d6_int) * (2 * c6_int * s6_int - s6_int * d6_int))
      (b := (d6_int * d6_int) * (d6_int * d6_int))
      (c := 6 * 6) (d := 100000000 * 100000000) (by decide) (by decide) hsq_bound
    have h18ne : (100000000 : Rat) ≠ 0 := by grind
    have hc18 := Rat.mul_inv_cancel (100000000 : Rat) h18ne
    have hinv18 : ((100000000 : Rat) * (100000000 : Rat))⁻¹ = (100000000 : Rat)⁻¹ * (100000000 : Rat)⁻¹ := by
      have hne : (100000000 : Rat) * (100000000 : Rat) ≠ 0 := by grind
      have := Rat.mul_inv_cancel ((100000000 : Rat) * (100000000 : Rat)) hne; grind
    have hd2_ne : (d6_int : Rat) * (d6_int : Rat) ≠ 0 := by grind
    have hcd2 := Rat.mul_inv_cancel ((d6_int : Rat) * (d6_int : Rat)) hd2_ne
    have hinvd2 : ((d6_int : Rat) * (d6_int : Rat))⁻¹ = (d6_int : Rat)⁻¹ * (d6_int : Rat)⁻¹ := by grind
    have hinvd4 : (((d6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat)))⁻¹
                = ((d6_int : Rat) * (d6_int : Rat))⁻¹ * ((d6_int : Rat) * (d6_int : Rat))⁻¹ := by
      have hne : ((d6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat)) ≠ 0 := by grind
      have := Rat.mul_inv_cancel (((d6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat))) hne; grind
    have hA : ((c6_int : Rat) / (d6_int : Rat)) * ((c6_int : Rat) / (d6_int : Rat))
              - ((s6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
              + ((c6_int : Rat) / (d6_int : Rat))
            = ((c6_int : Rat) * (c6_int : Rat) - (s6_int : Rat) * (s6_int : Rat) + (c6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat))⁻¹ := by
      simp only [Rat.div_def]; rw [hinvd2]; grind
    have hB : 2 * ((c6_int : Rat) / (d6_int : Rat)) * ((s6_int : Rat) / (d6_int : Rat))
              - ((s6_int : Rat) / (d6_int : Rat))
            = (2 * (c6_int : Rat) * (s6_int : Rat) - (s6_int : Rat) * (d6_int : Rat)) * ((d6_int : Rat) * (d6_int : Rat))⁻¹ := by
      simp only [Rat.div_def]; rw [hinvd2]; grind
    rw [hA, hB]
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hF
    have h2 : ((2 : Int) : Rat) = 2 := rfl
    have h6 : ((6 : Int) : Rat) = 6 := rfl
    have h1e8 : ((100000000 : Int) : Rat) = 100000000 := rfl
    rw [h2, h6, h1e8] at hF
    simp only [Rat.div_def] at hF ⊢
    rw [hinv18, hinvd4] at hF
    grind
  have hmod : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · have h1 : (k + 1) % 6 = 1 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have hnn := rat_sq_nonneg ((6 : Rat) / 100000000); grind
  · have h1 : (k + 1) % 6 = 2 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    grind
  · have h1 : (k + 1) % 6 = 3 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have h0_re : (c6_int : Rat) / (d6_int : Rat) * (-(c6_int : Rat) / (d6_int : Rat)) -
                 (s6_int : Rat) / (d6_int : Rat) * ((s6_int : Rat) / (d6_int : Rat)) - (-1) = 0 := by
      simp only [Rat.div_def]; grind
    have h0_im : (c6_int : Rat) / (d6_int : Rat) * ((s6_int : Rat) / (d6_int : Rat)) +
                 (s6_int : Rat) / (d6_int : Rat) * (-(c6_int : Rat) / (d6_int : Rat)) - 0 = 0 := by
      simp only [Rat.div_def]; grind
    rw [h0_re, h0_im]; have := rat_sq_nonneg ((6 : Rat) / 100000000); grind
  · have h1 : (k + 1) % 6 = 4 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have hnn := rat_sq_nonneg ((6 : Rat) / 100000000); grind
  · have h1 : (k + 1) % 6 = 5 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    grind
  · have h1 : (k + 1) % 6 = 0 := by omega
    unfold Qi.normSq w6 hexPow; rw [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im]; simp only [h, h1]
    have h0_re : (c6_int : Rat) / (d6_int : Rat) * ((c6_int : Rat) / (d6_int : Rat)) -
                 (s6_int : Rat) / (d6_int : Rat) * (-(s6_int : Rat) / (d6_int : Rat)) - 1 = 0 := by
      simp only [Rat.div_def]; grind
    have h0_im : (c6_int : Rat) / (d6_int : Rat) * (-(s6_int : Rat) / (d6_int : Rat)) +
                 (s6_int : Rat) / (d6_int : Rat) * ((c6_int : Rat) / (d6_int : Rat)) - 0 = 0 := by
      simp only [Rat.div_def]; grind
    rw [h0_re, h0_im]; have := rat_sq_nonneg ((6 : Rat) / 100000000); grind

theorem w6_pow_near_hexPow : ∀ r : Nat,
    (w6.pow r - hexPow r).normSq ≤ ((r : Rat) * ((6 : Rat) / 100000000)) * ((r : Rat) * ((6 : Rat) / 100000000))
  | 0 => by
    have h0 : w6.pow 0 - hexPow 0 = Qi.zero := by
      apply Qi.ext
      · rw [Qi.sub_re, Qi.pow_zero]; unfold hexPow Qi.one Qi.zero; simp; grind
      · rw [Qi.sub_im, Qi.pow_zero]; unfold hexPow Qi.one Qi.zero; simp; grind
    rw [h0]; unfold Qi.normSq Qi.zero; have h0c : ((0 : Nat) : Rat) = 0 := rfl; rw [h0c]; grind
  | r + 1 => by
    have ih := w6_pow_near_hexPow r
    have hst := hexPow_step_err r
    have hsplit : w6.pow (r + 1) - hexPow (r + 1) = w6 * (w6.pow r - hexPow r) + (w6 * hexPow r - hexPow (r + 1)) := by
      rw [Qi.pow_succ, Qi.mul_sub]
      apply Qi.ext
      · rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind
      · rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind
    rw [hsplit]
    have h1 : (w6 * (w6.pow r - hexPow r)).normSq ≤ ((r : Rat) * ((6 : Rat) / 100000000)) * ((r : Rat) * ((6 : Rat) / 100000000)) := by
      rw [Qi.normSq_mul, w6_normSq]; grind
    have h6_nn : (0 : Rat) ≤ (6 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
    have hc := Qi.normSq_add_le (Rat.mul_nonneg (natCast_nonneg r) h6_nn) h6_nn h1 hst
    have hcast : ((r + 1 : Nat) : Rat) * ((6 : Rat) / 100000000) = (r : Rat) * ((6 : Rat) / 100000000) + ((6 : Rat) / 100000000) := by
      rw [natCast_succ_rat]; grind
    rw [hcast]; exact hc

-- Opaque exact bounds on alpha6_rat = 1047197 / 1000000
theorem alpha6_pos : (0 : Rat) < alpha6_rat :=
  rat_frac_pos (a := 1047197) (b := 1000000) (by decide) (by decide)

theorem alpha6_nonneg : (0 : Rat) ≤ alpha6_rat := by have := alpha6_pos; grind
theorem alpha6_ne_zero : alpha6_rat ≠ 0 := by have := alpha6_pos; grind

theorem alpha6_le_8_5 : alpha6_rat ≤ (8 : Rat) / (5 : Rat) :=
  rat_frac_le (a := 1047197) (b := 1000000) (c := 8) (d := 5) (by decide) (by decide) (by decide)

theorem alpha6_le_two : alpha6_rat ≤ 2 := by
  have h1 := alpha6_le_8_5
  have h2 : (8 : Rat) / (5 : Rat) ≤ 2 := by rw [rat_div_le_iff_le_mul (by grind)]; grind
  exact Rat.le_trans h1 h2

theorem alpha6_sq_le_3 : alpha6_rat * alpha6_rat ≤ 3 := by
  have h1 := alpha6_le_8_5
  have h85_nn : (0 : Rat) ≤ (8 : Rat) / (5 : Rat) := rat_frac_nonneg (by decide) (by decide)
  have h2 := rat_mul_le_mul h1 h1 alpha6_nonneg h85_nn
  have h3 : ((8 : Rat) / (5 : Rat)) * ((8 : Rat) / (5 : Rat)) ≤ 3 := by
    have hc5 := Rat.inv_mul_cancel (5 : Rat) (by grind)
    have heq : ((8 : Rat) / (5 : Rat)) * ((8 : Rat) / (5 : Rat)) * 25 = 64 := by rw [Rat.div_def]; grind
    exact rat_le_of_mul_le_mul_right (by grind : (0 : Rat) < 25) (by rw [heq]; grind)
  exact Rat.le_trans h2 h3

theorem alpha6_const_le : (11 : Rat) / 10000000 ≤ ((99 : Rat) / 100) * alpha6_rat * ((2 : Rat) / 1000000) := by
  have hInt : (11 : Int) * (100 * 1000000 * 1000000) ≤ (99 * 1047197 * 2) * 10000000 := by decide
  have hF := rat_frac_le (a := 11) (b := 10000000) (c := 99 * 1047197 * 2) (d := 100 * 1000000 * 1000000)
               (by decide) (by decide) hInt
  have hEq : ((99 * 1047197 * 2 : Int) : Rat) / ((100 * 1000000 * 1000000 : Int) : Rat)
           = ((99 : Rat) / 100) * alpha6_rat * ((2 : Rat) / 1000000) := by
    unfold alpha6_rat
    have hc1 := Rat.mul_inv_cancel (100 : Rat) (by grind)
    have hc2 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
    have hdn : (100 : Rat) * (1000000 : Rat) * (1000000 : Rat) ≠ 0 := by grind
    have hcd := Rat.mul_inv_cancel ((100 : Rat) * (1000000 : Rat) * (1000000 : Rat)) hdn
    have hinv : ((100 : Rat) * (1000000 : Rat) * (1000000 : Rat))⁻¹
              = (100 : Rat)⁻¹ * (1000000 : Rat)⁻¹ * (1000000 : Rat)⁻¹ := by grind
    simp only [Rat.intCast_mul]
    have h99 : ((99 : Int) : Rat) = 99 := rfl
    have h104 : ((1047197 : Int) : Rat) = 1047197 := rfl
    have h2 : ((2 : Int) : Rat) = 2 := rfl
    have h100 : ((100 : Int) : Rat) = 100 := rfl
    have h1M : ((1000000 : Int) : Rat) = 1000000 := rfl
    rw [h99, h104, h2, h100, h1M]
    rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def, hinv]; grind
  rw [hEq] at hF; exact hF

theorem alpha6_C_tay_ge : (1 : Rat) / 2 + (4 : Rat) / 10000000 ≤ C_tay alpha6_rat := by
  have hpC := pEvalFracInt_sound 1047197 1000000 (by decide) polyC_int
  let vC := (pEvalFracInt 1047197 1000000 polyC_int).1
  let dC := (pEvalFracInt 1047197 1000000 polyC_int).2
  have hInt : (5000004 : Int) * (D_tay_int * dC) ≤ vC * 10000000 := by decide
  have hDpos : (0 : Int) < D_tay_int * dC := Int.mul_pos (by decide) hpC.1
  have hF := rat_frac_le (a := 5000004) (b := 10000000) (c := vC) (d := D_tay_int * dC) (by decide) hDpos hInt
  have hEq : (vC : Rat) / ((D_tay_int * dC : Int) : Rat) = C_tay alpha6_rat := by
    unfold C_tay alpha6_rat
    have hdC_ne : (dC : Rat) ≠ 0 := by have := intCast_pos hpC.1; grind
    have hDt_ne : (D_tay_int : Rat) ≠ 0 := by have := intCast_pos (a := D_tay_int) (by decide); grind
    have hc1 := Rat.mul_inv_cancel (dC : Rat) hdC_ne
    have hc2 := Rat.mul_inv_cancel (D_tay_int : Rat) hDt_ne
    have hDd_ne : (D_tay_int : Rat) * (dC : Rat) ≠ 0 := by grind
    have hc3 := Rat.mul_inv_cancel ((D_tay_int : Rat) * (dC : Rat)) hDd_ne
    have hinv : ((D_tay_int : Rat) * (dC : Rat))⁻¹ = (D_tay_int : Rat)⁻¹ * (dC : Rat)⁻¹ := by grind
    rw [Rat.intCast_mul, Rat.div_def, Rat.div_def, hinv]
    have hpe : (vC : Rat) = (dC : Rat) * pEval polyC_int ((1047197 : Rat) / (1000000 : Rat)) := hpC.2
    rw [hpe]; grind
  have hL : (1 : Rat) / 2 + (4 : Rat) / 10000000 = ((5000004 : Int) : Rat) / ((10000000 : Int) : Rat) := by
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hc1e7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    have h5 : ((5000004 : Int) : Rat) = 5000004 := rfl
    have h10 : ((10000000 : Int) : Rat) = 10000000 := rfl
    rw [h5, h10]; simp only [Rat.div_def]; grind
  rw [hEq] at hF; rw [hL]; exact hF

theorem sq_div_cancel {a b d : Rat} (hd : d ≠ 0) :
    a * a + b * b = ((a * d) * (a * d) + (b * d) * (b * d)) / (d * d) := by
  have hc := Rat.mul_inv_cancel d hd
  have hdn2 : d * d ≠ 0 := by grind
  have hc2 := Rat.mul_inv_cancel (d * d) hdn2
  have hinv2 : (d * d)⁻¹ = d⁻¹ * d⁻¹ := by grind
  rw [Rat.div_def, hinv2]; grind

theorem alpha6_tayQi_near_w6 :
    (tayQi alpha6_rat - w6).normSq ≤ ((60 : Rat) / 100000000) * ((60 : Rat) / 100000000) := by
  have hpC := pEvalFracInt_sound 1047197 1000000 (by decide) polyC_int
  have hpS := pEvalFracInt_sound 1047197 1000000 (by decide) polyS_int
  let vC := (pEvalFracInt 1047197 1000000 polyC_int).1
  let dC := (pEvalFracInt 1047197 1000000 polyC_int).2
  let vS := (pEvalFracInt 1047197 1000000 polyS_int).1
  let dS := (pEvalFracInt 1047197 1000000 polyS_int).2
  let denom : Int := D_tay_int * dC * dS * d6_int
  let reN : Int := vC * dS * d6_int - c6_int * D_tay_int * dC * dS
  let imN : Int := vS * dC * d6_int - s6_int * D_tay_int * dC * dS
  have hInt : (reN * reN + imN * imN) * (100000000 * 100000000) ≤ (60 * 60) * (denom * denom) := by decide
  have hden_pos : (0 : Int) < denom := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) hpC.1) hpS.1) (by decide)
  have hden_sq_pos : (0 : Int) < denom * denom := Int.mul_pos hden_pos hden_pos
  have hF := rat_frac_le (a := reN * reN + imN * imN) (b := denom * denom)
               (c := 60 * 60) (d := 100000000 * 100000000) hden_sq_pos (by decide) hInt
  have hC_eq : (C_tay alpha6_rat - (c6_int : Rat) / (d6_int : Rat)) * (denom : Rat) = (reN : Rat) := by
    unfold C_tay alpha6_rat
    have hDt_ne : (D_tay_int : Rat) ≠ 0 := by have := intCast_pos (a := D_tay_int) (by decide); grind
    have hd6_ne : (d6_int : Rat) ≠ 0 := by have := intCast_pos (a := d6_int) (by decide); grind
    have hcDt := Rat.inv_mul_cancel (D_tay_int : Rat) hDt_ne
    have hcd6 := Rat.inv_mul_cancel (d6_int : Rat) hd6_ne
    have hpe : (vC : Rat) = (dC : Rat) * pEval polyC_int ((1047197 : Rat) / (1000000 : Rat)) := hpC.2
    show (pEval polyC_int ((1047197 : Rat) / (1000000 : Rat)) / (D_tay_int : Rat) - (c6_int : Rat) / (d6_int : Rat)) *
         ((D_tay_int * dC * dS * d6_int : Int) : Rat) = ((vC * dS * d6_int - c6_int * D_tay_int * dC * dS : Int) : Rat)
    simp only [Rat.intCast_sub, Rat.intCast_mul]; rw [Rat.div_def, Rat.div_def, hpe]; grind
  have hS_eq : (S_tay alpha6_rat - (s6_int : Rat) / (d6_int : Rat)) * (denom : Rat) = (imN : Rat) := by
    unfold S_tay alpha6_rat
    have hDt_ne : (D_tay_int : Rat) ≠ 0 := by have := intCast_pos (a := D_tay_int) (by decide); grind
    have hd6_ne : (d6_int : Rat) ≠ 0 := by have := intCast_pos (a := d6_int) (by decide); grind
    have hcDt := Rat.inv_mul_cancel (D_tay_int : Rat) hDt_ne
    have hcd6 := Rat.inv_mul_cancel (d6_int : Rat) hd6_ne
    have hpe : (vS : Rat) = (dS : Rat) * pEval polyS_int ((1047197 : Rat) / (1000000 : Rat)) := hpS.2
    show (pEval polyS_int ((1047197 : Rat) / (1000000 : Rat)) / (D_tay_int : Rat) - (s6_int : Rat) / (d6_int : Rat)) *
         ((D_tay_int * dC * dS * d6_int : Int) : Rat) = ((vS * dC * d6_int - s6_int * D_tay_int * dC * dS : Int) : Rat)
    simp only [Rat.intCast_sub, Rat.intCast_mul]; rw [Rat.div_def, Rat.div_def, hpe]; grind
  have hL : (tayQi alpha6_rat - w6).normSq = ((reN * reN + imN * imN : Int) : Rat) / ((denom * denom : Int) : Rat) := by
    unfold Qi.normSq tayQi w6
    rw [Qi.sub_re, Qi.sub_im]; simp only []
    have hdn : (denom : Rat) ≠ 0 := by have := intCast_pos hden_pos; grind
    have hnum_c : ((reN * reN + imN * imN : Int) : Rat) = (reN : Rat) * (reN : Rat) + (imN : Rat) * (imN : Rat) := by
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_mul]
    have hden_c : ((denom * denom : Int) : Rat) = (denom : Rat) * (denom : Rat) := by
      rw [Rat.intCast_mul]
    rw [hnum_c, hden_c, ← hC_eq, ← hS_eq]
    exact sq_div_cancel hdn
  have hR : ((60 * 60 : Int) : Rat) / ((100000000 * 100000000 : Int) : Rat)
          = ((60 : Rat) / 100000000) * ((60 : Rat) / 100000000) := by
    have hc18 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
    have h182 : (100000000 : Rat) * (100000000 : Rat) ≠ 0 := by grind
    have hc182 := Rat.mul_inv_cancel ((100000000 : Rat) * (100000000 : Rat)) h182
    have hinv : ((100000000 : Rat) * (100000000 : Rat))⁻¹ = (100000000 : Rat)⁻¹ * (100000000 : Rat)⁻¹ := by grind
    simp only [Rat.intCast_mul]
    have h60 : ((60 : Int) : Rat) = 60 := rfl
    have h1e8 : ((100000000 : Int) : Rat) = 100000000 := rfl
    rw [h60, h1e8, Rat.div_def, Rat.div_def, hinv]; grind
  rw [hL, ← hR]; exact hF

def E_re_cols : List (List Int) :=
  let shC := pShift polyC_int
  pSub2
    (pAdd2 (pScale2 4 shC) ([] :: [] :: shC))
    (pSub2 (pSub2 [pScale 4 polyC_int] [[], [], polyC_int]) [[], pScale 4 polyS_int])

def E_im_cols : List (List Int) :=
  let shS := pShift polyS_int
  pSub2
    (pAdd2 (pScale2 4 shS) ([] :: [] :: shS))
    (pAdd2 (pSub2 [pScale 4 polyS_int] [[], [], polyS_int]) [[], pScale 4 polyC_int])

theorem E_re_h0_zero : pTrim (E_re_cols.headD []) = [] := by decide
theorem E_im_h0_zero : pTrim (E_im_cols.headD []) = [] := by decide

def checkStepBound (cols : List (List Int)) (epsNum epsDen : Int) : Bool :=
  match cols with
  | [] => true
  | _ :: rest =>
    let (v, d) := pEval2BoundInt 8 5 1 500000 rest
    decide (v * epsDen ≤ epsNum * (4 * D_tay_int) * d)

theorem cert_Ere_bound : checkStepBound E_re_cols 8 100000000 = true := by decide
theorem cert_Eim_bound : checkStepBound E_im_cols 1 100000000 = true := by decide
theorem pEval2_step_bound {cols : List (List Int)} {epsNum epsDen : Int}
    (h0 : pTrim (cols.headD []) = [])
    (hb : checkStepBound cols epsNum epsDen = true)
    (hepsNum : (0 : Int) ≤ epsNum)
    (hepsDen : (0 : Int) < epsDen)
    {θ h : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (8 : Rat) / (5 : Rat)) (hh0 : 0 ≤ h) (hh1 : h ≤ (1 : Rat) / (500000 : Rat)) :
    -((epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) * h) ≤ pEval2 cols θ h ∧
    pEval2 cols θ h ≤ (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) * h := by
  have h4D_nn : (0 : Rat) ≤ 4 * (D_tay_int : Rat) := Rat.mul_nonneg (by grind) (intCast_nonneg (by decide))
  have heps_nn : 0 ≤ (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) * h :=
    Rat.mul_nonneg (Rat.mul_nonneg (rat_div_nonneg (intCast_nonneg hepsNum) (intCast_pos hepsDen)) h4D_nn) hh0
  cases cols with
  | nil =>
    simp [pEval2]; grind
  | cons col0 rest =>
    simp only [List.headD] at h0
    simp only [pEval2]
    have hc0 : pEval col0 θ = 0 := by rw [← pEval_trim, h0]; rfl
    rw [hc0]
    unfold checkStepBound at hb
    simp only [decide_eq_true_eq] at hb
    have hbd := pEval2BoundInt_sound (tNum := 8) (tDen := 5) (hNum := 1) (hDen := 500000)
                  (by decide) (by decide) (by decide) (by decide) hθ0 hθ1 hh0 hh1 rest
    let v := (pEval2BoundInt 8 5 1 500000 rest).1
    let d := (pEval2BoundInt 8 5 1 500000 rest).2
    have hcmp1 : (v : Rat) / (d : Rat) ≤ ((epsNum * (4 * D_tay_int) : Int) : Rat) / (epsDen : Rat) :=
      rat_frac_le hbd.1 hepsDen hb
    have hcmp : (v : Rat) / (d : Rat) ≤ (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) := by
      have hcast : ((epsNum * (4 * D_tay_int) : Int) : Rat) / (epsDen : Rat)
                 = (epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat)) := by
        simp only [Rat.intCast_mul]; rw [Rat.div_def, Rat.div_def]
        have h4 : ((4 : Int) : Rat) = 4 := rfl
        rw [h4]; grind
      rw [hcast] at hcmp1; exact hcmp1
    have hhi := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbd.2.2 hcmp) hh0
    have hlo := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (by grind : -((epsNum : Rat) / (epsDen : Rat) * (4 * (D_tay_int : Rat))) ≤ -((v : Rat) / (d : Rat))) hbd.2.1) hh0
    grind

theorem taylor_one_step {n : Nat} (hn : 1000000 ≤ n) {θ : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ (8 : Rat) / (5 : Rat)) :
    ((zetaN n) * tayQi θ - tayQi (θ + alpha6_rat / (n : Rat))).normSq
      ≤ (((1 : Rat) / 10000000) * (alpha6_rat / (n : Rat))) * (((1 : Rat) / 10000000) * (alpha6_rat / (n : Rat))) := by
  let h := alpha6_rat / (n : Rat)
  change ((zetaN n) * tayQi θ - tayQi (θ + h)).normSq ≤ (((1 : Rat) / 10000000) * h) * (((1 : Rat) / 10000000) * h)
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
  have hh1 : h ≤ (1 : Rat) / (500000 : Rat) := by
    show alpha6_rat / (n : Rat) ≤ (1 : Rat) / (500000 : Rat)
    rw [rat_div_le_iff_le_mul hn_pos]
    have hnge : (1000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have hα : alpha6_rat ≤ 2 := alpha6_le_two
    have h1 : (2 : Rat) ≤ ((1 : Rat) / (500000 : Rat)) * (1000000 : Rat) := by
      have hc := Rat.inv_mul_cancel (500000 : Rat) (by grind)
      rw [Rat.div_def]; grind
    have h2 : ((1 : Rat) / (500000 : Rat)) * (1000000 : Rat) ≤ ((1 : Rat) / (500000 : Rat)) * (n : Rat) :=
      Rat.mul_le_mul_of_nonneg_left hnge (rat_frac_nonneg (by decide) (by decide))
    grind
  have ht_eq : alpha6_rat / (2 * (n : Rat)) = h / 2 := by
    show alpha6_rat / (2 * (n : Rat)) = (alpha6_rat / (n : Rat)) / 2
    have hn_ne : (n : Rat) ≠ 0 := by grind
    have h2_ne : (2 : Rat) ≠ 0 := by grind
    have h2n_ne : 2 * (n : Rat) ≠ 0 := by grind
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have h1 := Rat.mul_inv_cancel (2 * (n : Rat)) h2n_ne
    have h2 := Rat.mul_inv_cancel (n : Rat) hn_ne
    have h3 := Rat.mul_inv_cancel (2 : Rat) h2_ne
    have hinv : (2 * (n : Rat))⁻¹ = (n : Rat)⁻¹ * (2 : Rat)⁻¹ := by grind
    rw [hinv]; grind
  have hDne : (D_tay_int : Rat) ≠ 0 := by have := intCast_pos (a := D_tay_int) (by decide); grind
  have hDc := Rat.mul_inv_cancel (D_tay_int : Rat) hDne
  have h4h_pos : 0 < 4 + h * h := by have := rat_sq_nonneg h; grind
  have h4h_ne : 4 + h * h ≠ 0 := by grind
  have h1t_eq : 1 + (h / 2) * (h / 2) = (4 + h * h) / 4 := by rw [Rat.div_def, Rat.div_def]; grind
  have h1mt_eq : 1 - (h / 2) * (h / 2) = (4 - h * h) / 4 := by rw [Rat.div_def, Rat.div_def]; grind
  have h2t_eq : 2 * (h / 2) = h := by rw [Rat.div_def]; grind
  have h4ne : (4 : Rat) ≠ 0 := by grind
  have hc4 := Rat.mul_inv_cancel (4 : Rat) h4ne
  have hc4h := Rat.mul_inv_cancel (4 + h * h) h4h_ne
  have hinv_frac : ((4 + h * h) * (4 : Rat)⁻¹)⁻¹ = 4 * (4 + h * h)⁻¹ := by
    have hne : (4 + h * h) * (4 : Rat)⁻¹ ≠ 0 := by grind
    have := Rat.mul_inv_cancel ((4 + h * h) * (4 : Rat)⁻¹) hne
    grind
  -- Exact identities: (4 + h^2) * D_tay * (tayQi(θ+h) - zetaN n * tayQi θ) = (pEval2 E_re_cols θ h, pEval2 E_im_cols θ h)
  have hre_id : (4 + h * h) * (D_tay_int : Rat) * (C_tay (θ + h) - ((zetaN n) * tayQi θ).re) = pEval2 E_re_cols θ h := by
    unfold E_re_cols tayQi C_tay S_tay zetaN stereoQi
    rw [pEval2_sub, pEval2_add, pEval2_scale, pEval2_sub, pEval2_sub]
    have hs1 : pEval2 ([] :: [] :: pShift polyC_int) θ h = h * h * pEval2 (pShift polyC_int) θ h := by
      simp [pEval2, pEval]; grind
    have hs2 : pEval2 [pScale 4 polyC_int] θ h = 4 * pEval polyC_int θ := by
      simp [pEval2, pEval_scale]; grind
    have hs3 : pEval2 [[], [], polyC_int] θ h = h * h * pEval polyC_int θ := by
      simp [pEval2, pEval]; grind
    have hs4 : pEval2 [[], pScale 4 polyS_int] θ h = 4 * h * pEval polyS_int θ := by
      simp [pEval2, pEval, pEval_scale]; grind
    rw [hs1, hs2, hs3, hs4, ← pEval2_shift, Qi.mul_re]
    simp only []
    rw [ht_eq, h1t_eq, h1mt_eq, h2t_eq]
    simp only [Rat.div_def]
    rw [hinv_frac]
    grind
  have him_id : (4 + h * h) * (D_tay_int : Rat) * (S_tay (θ + h) - ((zetaN n) * tayQi θ).im) = pEval2 E_im_cols θ h := by
    unfold E_im_cols tayQi C_tay S_tay zetaN stereoQi
    rw [pEval2_sub, pEval2_add, pEval2_scale, pEval2_add, pEval2_sub]
    have hs1 : pEval2 ([] :: [] :: pShift polyS_int) θ h = h * h * pEval2 (pShift polyS_int) θ h := by
      simp [pEval2, pEval]; grind
    have hs2 : pEval2 [pScale 4 polyS_int] θ h = 4 * pEval polyS_int θ := by
      simp [pEval2, pEval_scale]; grind
    have hs3 : pEval2 [[], [], polyS_int] θ h = h * h * pEval polyS_int θ := by
      simp [pEval2, pEval]; grind
    have hs4 : pEval2 [[], pScale 4 polyC_int] θ h = 4 * h * pEval polyC_int θ := by
      simp [pEval2, pEval, pEval_scale]; grind
    rw [hs1, hs2, hs3, hs4, ← pEval2_shift, Qi.mul_im]
    simp only []
    rw [ht_eq, h1t_eq, h1mt_eq, h2t_eq]
    simp only [Rat.div_def]
    rw [hinv_frac]
    grind
  have hre_b := pEval2_step_bound E_re_h0_zero cert_Ere_bound (by decide) (by decide) hθ0 hθ1 hh0 hh1
  have him_b := pEval2_step_bound E_im_h0_zero cert_Eim_bound (by decide) (by decide) hθ0 hθ1 hh0 hh1
  have hre_sq : (pEval2 E_re_cols θ h) * (pEval2 E_re_cols θ h) ≤
      (((8 : Rat) / 100000000) * (4 * (D_tay_int : Rat)) * h) * (((8 : Rat) / 100000000) * (4 * (D_tay_int : Rat)) * h) :=
    rat_sq_le_of_abs_le hre_b.1 hre_b.2
  have him_sq : (pEval2 E_im_cols θ h) * (pEval2 E_im_cols θ h) ≤
      (((1 : Rat) / 100000000) * (4 * (D_tay_int : Rat)) * h) * (((1 : Rat) / 100000000) * (4 * (D_tay_int : Rat)) * h) :=
    rat_sq_le_of_abs_le him_b.1 him_b.2
  have hscale_ge : 4 * (D_tay_int : Rat) ≤ (4 + h * h) * (D_tay_int : Rat) := by
    have hsq := rat_sq_nonneg h
    have hD : (0 : Rat) ≤ (D_tay_int : Rat) := intCast_nonneg (by decide)
    have := rat_mul_le_mul_of_nonneg_right (by grind : 4 ≤ 4 + h * h) hD
    grind
  have h4D_pos : (0 : Rat) < 4 * (D_tay_int : Rat) := Rat.mul_pos (by grind) (intCast_pos (by decide))
  have hsc_pos : (0 : Rat) < (4 + h * h) * (D_tay_int : Rat) := by grind
  have hsc_sq : (4 * (D_tay_int : Rat)) * (4 * (D_tay_int : Rat)) ≤
                ((4 + h * h) * (D_tay_int : Rat)) * ((4 + h * h) * (D_tay_int : Rat)) :=
    rat_mul_le_mul hscale_ge hscale_ge (by grind) (by grind)
  have hns_scaled : ((4 + h * h) * (D_tay_int : Rat)) * ((4 + h * h) * (D_tay_int : Rat)) *
                    ((zetaN n) * tayQi θ - tayQi (θ + h)).normSq
                  = (pEval2 E_re_cols θ h) * (pEval2 E_re_cols θ h) +
                    (pEval2 E_im_cols θ h) * (pEval2 E_im_cols θ h) := by
    rw [← hre_id, ← him_id]
    unfold Qi.normSq tayQi
    rw [Qi.sub_re, Qi.sub_im]
    simp only []
    grind
  have hsum_le : (pEval2 E_re_cols θ h) * (pEval2 E_re_cols θ h) +
                 (pEval2 E_im_cols θ h) * (pEval2 E_im_cols θ h)
               ≤ (4 * (D_tay_int : Rat)) * (4 * (D_tay_int : Rat)) *
                 ((((1 : Rat) / 10000000) * h) * (((1 : Rat) / 10000000) * h)) := by
    have h10 : (10 : Rat) * ((1 : Rat) / 100000000) = (1 : Rat) / 10000000 := by
      have hc1 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
      have hc2 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
      rw [Rat.div_def, Rat.div_def]; grind
    have hq_sq := rat_sq_nonneg ((1 : Rat) / 100000000)
    have hcoeff : (((8 : Rat) / 100000000) * ((8 : Rat) / 100000000) + ((1 : Rat) / 100000000) * ((1 : Rat) / 100000000))
                ≤ ((1 : Rat) / 10000000) * ((1 : Rat) / 10000000) := by
      rw [← h10]
      have h8q : (8 : Rat) / 100000000 = 8 * ((1 : Rat) / 100000000) := by rw [Rat.div_def, Rat.div_def]; grind
      rw [h8q]; grind
    have hfac_nn : 0 ≤ (4 * (D_tay_int : Rat)) * (4 * (D_tay_int : Rat)) * (h * h) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) (by grind)) (rat_sq_nonneg h)
    have hmul := rat_mul_le_mul_of_nonneg_right hcoeff hfac_nn
    grind
  have hstep1 : ((4 + h * h) * (D_tay_int : Rat)) * ((4 + h * h) * (D_tay_int : Rat)) *
                ((zetaN n) * tayQi θ - tayQi (θ + h)).normSq
              ≤ ((4 + h * h) * (D_tay_int : Rat)) * ((4 + h * h) * (D_tay_int : Rat)) *
                ((((1 : Rat) / 10000000) * h) * (((1 : Rat) / 10000000) * h)) := by
    rw [hns_scaled]
    have hrh_nn : 0 ≤ (((1 : Rat) / 10000000) * h) * (((1 : Rat) / 10000000) * h) := rat_sq_nonneg _
    exact Rat.le_trans hsum_le (rat_mul_le_mul_of_nonneg_right hsc_sq hrh_nn)
  exact rat_le_of_mul_le_mul_left (Rat.mul_pos hsc_pos hsc_pos) hstep1

theorem taylor_track {n : Nat} (hn : 1000000 ≤ n) :
    ∀ m : Nat, m ≤ n →
      ((zetaN n).pow m - tayQi ((m : Rat) * (alpha6_rat / (n : Rat)))).normSq
        ≤ (((1 : Rat) / 10000000) * ((m : Rat) * (alpha6_rat / (n : Rat)))) *
          (((1 : Rat) / 10000000) * ((m : Rat) * (alpha6_rat / (n : Rat))))
  | 0, _ => by
    have h0c : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0c]
    have h0 : (zetaN n).pow 0 - tayQi (0 * (alpha6_rat / (n : Rat))) = Qi.zero := by
      apply Qi.ext
      · rw [Qi.sub_re, Qi.pow_zero]; unfold tayQi C_tay polyC_int D_tay_int Qi.one Qi.zero; simp [pEval]; grind
      · rw [Qi.sub_im, Qi.pow_zero]; unfold tayQi S_tay polyS_int D_tay_int Qi.one Qi.zero; simp [pEval]; grind
    rw [h0]; unfold Qi.normSq Qi.zero; grind
  | m + 1, hm => by
    let h := alpha6_rat / (n : Rat)
    have ih := taylor_track hn m (by omega)
    have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
    have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
    have hm_le : (m : Rat) ≤ (n : Rat) := natCast_le_natCast (by omega)
    have hθ0 : 0 ≤ (m : Rat) * h := Rat.mul_nonneg (natCast_nonneg m) hh0
    have hθ_le_α : (m : Rat) * h ≤ alpha6_rat := by
      have h1 : (m : Rat) * h ≤ (n : Rat) * h := rat_mul_le_mul_of_nonneg_right hm_le hh0
      have hnh : (n : Rat) * h = alpha6_rat := by
        show (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat
        rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) (by grind); grind
      grind
    have hθ1 : (m : Rat) * h ≤ (8 : Rat) / (5 : Rat) := Rat.le_trans hθ_le_α alpha6_le_8_5
    have hstep := taylor_one_step hn hθ0 hθ1
    have hcast : ((m + 1 : Nat) : Rat) * h = (m : Rat) * h + h := by rw [natCast_succ_rat]; grind
    change ((zetaN n).pow (m + 1) - tayQi (((m + 1 : Nat) : Rat) * h)).normSq
         ≤ (((1 : Rat) / 10000000) * (((m + 1 : Nat) : Rat) * h)) * (((1 : Rat) / 10000000) * (((m + 1 : Nat) : Rat) * h))
    rw [hcast]
    have hsplit : (zetaN n).pow (m + 1) - tayQi ((m : Rat) * h + h)
                = (zetaN n) * ((zetaN n).pow m - tayQi ((m : Rat) * h)) +
                  ((zetaN n) * tayQi ((m : Rat) * h) - tayQi ((m : Rat) * h + h)) := by
      rw [Qi.pow_succ, Qi.mul_sub]
      apply Qi.ext
      · rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind
      · rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind
    rw [hsplit]
    have h1 : ((zetaN n) * ((zetaN n).pow m - tayQi ((m : Rat) * h))).normSq
            ≤ (((1 : Rat) / 10000000) * ((m : Rat) * h)) * (((1 : Rat) / 10000000) * ((m : Rat) * h)) := by
      rw [Qi.normSq_mul, zetaN_normSq]; grind
    have h1e7 : (0 : Rat) ≤ (1 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
    have hA0 : 0 ≤ ((1 : Rat) / 10000000) * ((m : Rat) * h) := Rat.mul_nonneg h1e7 hθ0
    have hB0 : 0 ≤ ((1 : Rat) / 10000000) * h := Rat.mul_nonneg h1e7 hh0
    have hcomb := Qi.normSq_add_le hA0 hB0 h1 hstep
    have heq : ((1 : Rat) / 10000000) * ((m : Rat) * h) + ((1 : Rat) / 10000000) * h
             = ((1 : Rat) / 10000000) * ((m : Rat) * h + h) := by grind
    rw [heq] at hcomb
    exact hcomb

-- C_tay(θ) >= 13 / 10000000 on [0, alpha6_rat]
theorem C_tay_lower {θ : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ alpha6_rat) :
    (1 : Rat) / 2 + (4 : Rat) / 10000000 ≤ C_tay θ := by
  let x := θ * θ
  let y := alpha6_rat * alpha6_rat
  have hx0 : 0 ≤ x := rat_sq_nonneg θ
  have hy0 : 0 ≤ y := rat_sq_nonneg alpha6_rat
  have hxy : x ≤ y := rat_mul_le_mul hθ1 hθ1 hθ0 alpha6_nonneg
  have hy3 : y ≤ 3 := alpha6_sq_le_3
  have hx3 : x ≤ 3 := Rat.le_trans hxy hy3
  have hdiff : C_tay θ - C_tay alpha6_rat
             = (y - x) * ( (1 : Rat) / 2
                         - (x + y) / 24
                         + (x * x + x * y + y * y) / 720
                         - (x * x * x + x * x * y + x * y * y + y * y * y) / 40320
                         + (x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y) / 3628800
                         - (x*x*x*x*x + x*x*x*x*y + x*x*x*y*y + x*x*y*y*y + x*y*y*y*y + y*y*y*y*y) / 479001600 ) := by
    unfold C_tay polyC_int D_tay_int
    simp only [pEval]
    have hDne : (6227020800 : Rat) ≠ 0 := by grind
    have hcD := Rat.mul_inv_cancel (6227020800 : Rat) hDne
    have h2 : (2 : Rat) ≠ 0 := by grind
    have h24 : (24 : Rat) ≠ 0 := by grind
    have h720 : (720 : Rat) ≠ 0 := by grind
    have h40320 : (40320 : Rat) ≠ 0 := by grind
    have h3628800 : (3628800 : Rat) ≠ 0 := by grind
    have h479001600 : (479001600 : Rat) ≠ 0 := by grind
    have hc2 := Rat.mul_inv_cancel (2 : Rat) h2
    have hc24 := Rat.mul_inv_cancel (24 : Rat) h24
    have hc720 := Rat.mul_inv_cancel (720 : Rat) h720
    have hc40320 := Rat.mul_inv_cancel (40320 : Rat) h40320
    have hc3628800 := Rat.mul_inv_cancel (3628800 : Rat) h3628800
    have hc479001600 := Rat.mul_inv_cancel (479001600 : Rat) h479001600
    simp only [Rat.div_def]
    grind
  have hxy_nn : 0 ≤ y - x := by grind
  have hx2_nn : 0 ≤ x * x := rat_sq_nonneg x
  have hy2_nn : 0 ≤ y * y := rat_sq_nonneg y
  have hxy0 : 0 ≤ x * y := Rat.mul_nonneg hx0 hy0
  have h3_nn : 0 ≤ (x * x + x * y + y * y) / 720 := rat_div_nonneg (by grind) (by grind)
  have h5_nn : 0 ≤ (x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y) / 3628800 := by
    have h1 : 0 ≤ x*x*x*x := by have := rat_sq_nonneg (x * x); grind
    have h2 : 0 ≤ x*x*x*y := by have := Rat.mul_nonneg hx2_nn hxy0; grind
    have h3 : 0 ≤ x*x*y*y := by have := Rat.mul_nonneg hx2_nn hy2_nn; grind
    have h4 : 0 ≤ x*y*y*y := by have := Rat.mul_nonneg hxy0 hy2_nn; grind
    have h5 : 0 ≤ y*y*y*y := by have := rat_sq_nonneg (y * y); grind
    exact rat_div_nonneg (by grind) (by grind)
  have hx2_le : x * x ≤ 9 := by have := rat_mul_le_mul hx3 hx3 hx0 (by grind); grind
  have hy2_le : y * y ≤ 9 := by have := rat_mul_le_mul hy3 hy3 hy0 (by grind); grind
  have hxy_le : x * y ≤ 9 := by have := rat_mul_le_mul hx3 hy3 hy0 (by grind); grind
  have hx3_le : x * x * x ≤ 27 := by have := rat_mul_le_mul hx2_le hx3 hx0 (by grind); grind
  have hy3_le : y * y * y ≤ 27 := by have := rat_mul_le_mul hy2_le hy3 hy0 (by grind); grind
  have hx2y_le : x * x * y ≤ 27 := by have := rat_mul_le_mul hx2_le hy3 hy0 (by grind); grind
  have hxy2_le : x * y * y ≤ 27 := by have := rat_mul_le_mul hxy_le hy3 hy0 (by grind); grind
  have hx4_le : x * x * x * x ≤ 81 := by have := rat_mul_le_mul hx3_le hx3 hx0 (by grind); grind
  have hy4_le : y * y * y * y ≤ 81 := by have := rat_mul_le_mul hy3_le hy3 hy0 (by grind); grind
  have hx3y_le : x * x * x * y ≤ 81 := by have := rat_mul_le_mul hx3_le hy3 hy0 (by grind); grind
  have hx2y2_le : x * x * y * y ≤ 81 := by have := rat_mul_le_mul hx2y_le hy3 hy0 (by grind); grind
  have hxy3_le : x * y * y * y ≤ 81 := by have := rat_mul_le_mul hxy2_le hy3 hy0 (by grind); grind
  have hx5_le : x*x*x*x*x ≤ 243 := by have := rat_mul_le_mul hx4_le hx3 hx0 (by grind); grind
  have hx4y_le : x*x*x*x*y ≤ 243 := by have := rat_mul_le_mul hx4_le hy3 hy0 (by grind); grind
  have hx3y2_le : x*x*x*y*y ≤ 243 := by have := rat_mul_le_mul hx3y_le hy3 hy0 (by grind); grind
  have hx2y3_le : x*x*y*y*y ≤ 243 := by have := rat_mul_le_mul hx2y2_le hy3 hy0 (by grind); grind
  have hxy4_le : x*y*y*y*y ≤ 243 := by have := rat_mul_le_mul hxy3_le hy3 hy0 (by grind); grind
  have hy5_le : y*y*y*y*y ≤ 243 := by have := rat_mul_le_mul hy4_le hy3 hy0 (by grind); grind
  have ht2 : (x + y) / 24 ≤ (1 : Rat) / 4 := by
    rw [rat_div_le_iff_le_mul (by grind)]; rw [Rat.div_def]; have := Rat.inv_mul_cancel (4 : Rat) (by grind); grind
  have ht4 : (x * x * x + x * x * y + x * y * y + y * y * y) / 40320 ≤ (1 : Rat) / 100 := by
    rw [rat_div_le_iff_le_mul (by grind)]; rw [Rat.div_def]; have := Rat.inv_mul_cancel (100 : Rat) (by grind); grind
  have ht6 : (x*x*x*x*x + x*x*x*x*y + x*x*x*y*y + x*x*y*y*y + x*y*y*y*y + y*y*y*y*y) / 479001600 ≤ (1 : Rat) / 100 := by
    rw [rat_div_le_iff_le_mul (by grind)]; rw [Rat.div_def]; have := Rat.inv_mul_cancel (100 : Rat) (by grind); grind
  have hbr_nn : 0 ≤ (1 : Rat) / 2 - (x + y) / 24 + (x * x + x * y + y * y) / 720
                  - (x * x * x + x * x * y + x * y * y + y * y * y) / 40320
                  + (x*x*x*x + x*x*x*y + x*x*y*y + x*y*y*y + y*y*y*y) / 3628800
                  - (x*x*x*x*x + x*x*x*x*y + x*x*x*y*y + x*x*y*y*y + x*y*y*y*y + y*y*y*y*y) / 479001600 := by
    have hconst : (0 : Rat) ≤ (1 : Rat) / 2 - (1 : Rat) / 4 - (1 : Rat) / 100 - (1 : Rat) / 100 := by
      have hc2 := Rat.inv_mul_cancel (2 : Rat) (by grind)
      have hc4 := Rat.inv_mul_cancel (4 : Rat) (by grind)
      have hc100 := Rat.inv_mul_cancel (100 : Rat) (by grind)
      have hmul : (0 : Rat) ≤ ((1 : Rat) / 2 - (1 : Rat) / 4 - (1 : Rat) / 100 - (1 : Rat) / 100) * 100 := by
        simp only [Rat.div_def]; grind
      exact rat_le_of_mul_le_mul_right (by grind : (0 : Rat) < 100) (by grind)
    grind
  have hge : C_tay alpha6_rat ≤ C_tay θ := by
    have hmul := Rat.mul_nonneg hxy_nn hbr_nn
    grind
  exact Rat.le_trans alpha6_C_tay_ge hge

theorem S_tay_lower {θ : Rat} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ alpha6_rat) :
    θ / 2 ≤ S_tay θ := by
  let x := θ * θ
  have hx0 : 0 ≤ x := rat_sq_nonneg θ
  have hx3 : x ≤ 3 := Rat.le_trans (rat_mul_le_mul hθ1 hθ1 hθ0 alpha6_nonneg) alpha6_sq_le_3
  have hfact : S_tay θ - θ / 2 = θ * ((1 / 2 - x / 6) + (x * x / 120) * (1 - x / 42)
                                     + (x * x * x * x / 362880) * (1 - x / 110)
                                     + x * x * x * x * x * x / 6227020800) := by
    unfold S_tay polyS_int D_tay_int; simp only [pEval]
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hc6 := Rat.mul_inv_cancel (6 : Rat) (by grind)
    have hc120 := Rat.mul_inv_cancel (120 : Rat) (by grind)
    have hc42 := Rat.mul_inv_cancel (42 : Rat) (by grind)
    have hc362880 := Rat.mul_inv_cancel (362880 : Rat) (by grind)
    have hc110 := Rat.mul_inv_cancel (110 : Rat) (by grind)
    have hcD := Rat.mul_inv_cancel (6227020800 : Rat) (by grind)
    simp only [Rat.div_def]
    grind
  have hx2 : 0 ≤ x * x := rat_sq_nonneg x
  have hx4 : 0 ≤ x * x * x * x := by have := rat_sq_nonneg (x * x); grind
  have hx6 : 0 ≤ x * x * x * x * x * x := by have := Rat.mul_nonneg hx4 hx2; grind
  have h0 : 0 ≤ (1 : Rat) / 2 - x / 6 := by
    have : x / 6 ≤ (1 : Rat) / 2 := by
      rw [rat_div_le_iff_le_mul (by grind)]; rw [Rat.div_def]; have := Rat.inv_mul_cancel (2 : Rat) (by grind); grind
    grind
  have h1a : 0 ≤ x * x / 120 := rat_div_nonneg hx2 (by grind)
  have h1b : 0 ≤ 1 - x / 42 := by
    have : x / 42 ≤ 1 := by rw [rat_div_le_iff_le_mul (by grind)]; grind
    grind
  have h2a : 0 ≤ x * x * x * x / 362880 := rat_div_nonneg hx4 (by grind)
  have h2b : 0 ≤ 1 - x / 110 := by
    have : x / 110 ≤ 1 := by rw [rat_div_le_iff_le_mul (by grind)]; grind
    grind
  have h3 : 0 ≤ x * x * x * x * x * x / 6227020800 := rat_div_nonneg hx6 (by grind)
  have h1 : 0 ≤ (x * x / 120) * (1 - x / 42) := Rat.mul_nonneg h1a h1b
  have h2 : 0 ≤ (x * x * x * x / 362880) * (1 - x / 110) := Rat.mul_nonneg h2a h2b
  have hbr : 0 ≤ (1 / 2 - x / 6) + (x * x / 120) * (1 - x / 42)
                + (x * x * x * x / 362880) * (1 - x / 110)
                + x * x * x * x * x * x / 6227020800 := by grind
  have hmul := Rat.mul_nonneg hθ0 hbr
  grind


theorem zetaN_pow_hex1 {n : Nat} (hn : 1000000 ≤ n) {m : Nat} (hm : m ≤ n) :
    (1 : Rat) / 2 < ((zetaN n).pow m).re ∧ ((zetaN n).pow m).re ≤ 1 ∧ 0 ≤ ((zetaN n).pow m).im ∧
    (0 < m → 0 < ((zetaN n).pow m).im) := by
  have htr := taylor_track hn m hm
  let h := alpha6_rat / (n : Rat)
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh_pos : 0 < h := rat_div_pos alpha6_pos hn_pos
  have hθ0 : 0 ≤ (m : Rat) * h := Rat.mul_nonneg (natCast_nonneg m) (by grind)
  have hθ1 : (m : Rat) * h ≤ alpha6_rat := by
    have h1 := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast hm) (by grind : 0 ≤ h)
    have hnh : (n : Rat) * h = alpha6_rat := by
      show (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat
      rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) (by grind); grind
    grind
  have h1e7_nn : (0 : Rat) ≤ (1 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
  have herr_nn : 0 ≤ ((1 : Rat) / 10000000) * ((m : Rat) * h) := Rat.mul_nonneg h1e7_nn hθ0
  have hre_sq : (((zetaN n).pow m).re - C_tay ((m : Rat) * h)) * (((zetaN n).pow m).re - C_tay ((m : Rat) * h))
              ≤ (((1 : Rat) / 10000000) * ((m : Rat) * h)) * (((1 : Rat) / 10000000) * ((m : Rat) * h)) := by
    have hi := rat_sq_nonneg (((zetaN n).pow m).im - S_tay ((m : Rat) * h))
    unfold Qi.normSq tayQi at htr; rw [Qi.sub_re, Qi.sub_im] at htr; simp only [] at htr; grind
  have him_sq : (((zetaN n).pow m).im - S_tay ((m : Rat) * h)) * (((zetaN n).pow m).im - S_tay ((m : Rat) * h))
              ≤ (((1 : Rat) / 10000000) * ((m : Rat) * h)) * (((1 : Rat) / 10000000) * ((m : Rat) * h)) := by
    have hr := rat_sq_nonneg (((zetaN n).pow m).re - C_tay ((m : Rat) * h))
    unfold Qi.normSq tayQi at htr; rw [Qi.sub_re, Qi.sub_im] at htr; simp only [] at htr; grind
  have hre_b := rat_abs_le_of_sq_le herr_nn hre_sq
  have him_b := rat_abs_le_of_sq_le herr_nn him_sq
  have hClo := C_tay_lower hθ0 hθ1
  have hSlo := S_tay_lower hθ0 hθ1
  have herr_small : ((1 : Rat) / 10000000) * ((m : Rat) * h) ≤ (2 : Rat) / 10000000 := by
    have hmul := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hθ1 alpha6_le_two) h1e7_nn
    have heq : ((1 : Rat) / 10000000) * 2 = (2 : Rat) / 10000000 := by rw [Rat.div_def, Rat.div_def]; grind
    grind
  have h2lt4 : (2 : Rat) / 10000000 < (4 : Rat) / 10000000 := by
    have hpos : (0 : Rat) < (2 : Rat) / 10000000 := rat_frac_pos (by decide) (by decide)
    have heq : (4 : Rat) / 10000000 - (2 : Rat) / 10000000 = (2 : Rat) / 10000000 := by
      simp only [Rat.div_def]; grind
    grind
  have hre_le1 : ((zetaN n).pow m).re ≤ 1 := by
    have h1 := Qi.normSq_pow_one (zetaN_normSq n) m
    have hi := rat_sq_nonneg ((zetaN n).pow m).im
    unfold Qi.normSq at h1
    exact (rat_abs_le_of_sq_le (by grind) (by grind : ((zetaN n).pow m).re * ((zetaN n).pow m).re ≤ 1 * 1)).2
  have h1e7_lt_half : ((1 : Rat) / 10000000) < (1 : Rat) / 2 := by
    have hle := rat_frac_le (a := 2) (b := 10000000) (c := 1) (d := 2) (by decide) (by decide) (by decide)
    have hpos := rat_frac_pos (a := 1) (b := 10000000) (by decide) (by decide)
    have h2 : (2 : Rat) / 10000000 = (1 : Rat) / 10000000 + (1 : Rat) / 10000000 := by
      rw [Rat.div_def, Rat.div_def]; grind
    grind
  have him_nn : 0 ≤ ((zetaN n).pow m).im := by
    have hle : ((1 : Rat) / 10000000) * ((m : Rat) * h) ≤ ((1 : Rat) / 2) * ((m : Rat) * h) :=
      rat_mul_le_mul_of_nonneg_right (by grind) hθ0
    have heq : ((m : Rat) * h) / 2 = ((1 : Rat) / 2) * ((m : Rat) * h) := by rw [Rat.div_def, Rat.div_def]; grind
    grind
  refine ⟨by grind, hre_le1, him_nn, ?_⟩
  intro hm_pos
  have hθ_pos : 0 < (m : Rat) * h := Rat.mul_pos (natCast_pos hm_pos) hh_pos
  have hdiff_pos : 0 < ((1 : Rat) / 2 - (1 : Rat) / 10000000) * ((m : Rat) * h) :=
    Rat.mul_pos (by grind) hθ_pos
  have heq : ((m : Rat) * h) / 2 = ((1 : Rat) / 2) * ((m : Rat) * h) := by rw [Rat.div_def, Rat.div_def]; grind
  grind

theorem zetaN_pow_arc6 {n : Nat} (hn : 1000000 ≤ n) {m : Nat} (hm : m ≤ 2 * n) :
    0 ≤ ((zetaN n).pow m).im ∧ -((1 : Rat) / 2) < ((zetaN n).pow m).re := by
  by_cases hle : m ≤ n
  · have hq := zetaN_pow_hex1 hn hle
    have hhalf_pos : (0 : Rat) < (1 : Rat) / 2 := rat_frac_pos (by decide) (by decide)
    exact ⟨hq.2.2.1, by grind⟩
  · let k := m - n
    have hk : k ≤ n := by omega
    have hm_eq : m = n + k := by omega
    rw [hm_eq, Qi.pow_add, Qi.mul_im, Qi.mul_re]
    have hqn := zetaN_pow_hex1 hn (Nat.le_refl n)
    have hqk := zetaN_pow_hex1 hn hk
    have hhalf_pos : (0 : Rat) < (1 : Rat) / 2 := rat_frac_pos (by decide) (by decide)
    have him_nn : 0 ≤ ((zetaN n).pow n).re * ((zetaN n).pow k).im + ((zetaN n).pow n).im * ((zetaN n).pow k).re := by
      have h1 := Rat.mul_nonneg (by grind : 0 ≤ ((zetaN n).pow n).re) hqk.2.2.1
      have h2 := Rat.mul_nonneg hqn.2.2.1 (by grind : 0 ≤ ((zetaN n).pow k).re)
      grind
    have hre_prod : (1 : Rat) / 4 < ((zetaN n).pow n).re * ((zetaN n).pow k).re := by
      have h1 : (1 : Rat) / 2 * ((1 : Rat) / 2) < ((zetaN n).pow n).re * ((zetaN n).pow k).re := by
        have ha : (1 : Rat) / 2 * ((1 : Rat) / 2) < ((zetaN n).pow n).re * ((1 : Rat) / 2) := by
          have := Rat.mul_pos (by grind : 0 < ((zetaN n).pow n).re - (1 : Rat) / 2) hhalf_pos; grind
        have hb : ((zetaN n).pow n).re * ((1 : Rat) / 2) < ((zetaN n).pow n).re * ((zetaN n).pow k).re := by
          have := Rat.mul_pos (by grind : 0 < ((zetaN n).pow n).re) (by grind : 0 < ((zetaN n).pow k).re - (1 : Rat) / 2); grind
        grind
      have hq4 : (1 : Rat) / 2 * ((1 : Rat) / 2) = (1 : Rat) / 4 := by
        have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
        have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
        rw [Rat.div_def, Rat.div_def]; grind
      grind
    have him_n_sq : ((zetaN n).pow n).im * ((zetaN n).pow n).im ≤ (3 : Rat) / 4 := by
      have hns := Qi.normSq_pow_one (zetaN_normSq n) n
      unfold Qi.normSq at hns
      have hre_sq : (1 : Rat) / 4 ≤ ((zetaN n).pow n).re * ((zetaN n).pow n).re := by
        have hle : (1 : Rat) / 2 ≤ ((zetaN n).pow n).re := by grind
        have hmul := rat_mul_le_mul hle hle (by grind : (0 : Rat) ≤ (1 : Rat) / 2) (by grind)
        have hq4 : (1 : Rat) / 2 * ((1 : Rat) / 2) = (1 : Rat) / 4 := by
          have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
          have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
          rw [Rat.div_def, Rat.div_def]; grind
        grind
      have hsum : (1 : Rat) / 4 + (3 : Rat) / 4 = 1 := by
        have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind); rw [Rat.div_def, Rat.div_def]; grind
      grind
    have him_k_sq : ((zetaN n).pow k).im * ((zetaN n).pow k).im ≤ (3 : Rat) / 4 := by
      have hns := Qi.normSq_pow_one (zetaN_normSq n) k
      unfold Qi.normSq at hns
      have hre_sq : (1 : Rat) / 4 ≤ ((zetaN n).pow k).re * ((zetaN n).pow k).re := by
        have hle : (1 : Rat) / 2 ≤ ((zetaN n).pow k).re := by grind
        have hmul := rat_mul_le_mul hle hle (by grind : (0 : Rat) ≤ (1 : Rat) / 2) (by grind)
        have hq4 : (1 : Rat) / 2 * ((1 : Rat) / 2) = (1 : Rat) / 4 := by
          have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
          have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
          rw [Rat.div_def, Rat.div_def]; grind
        grind
      have hsum : (1 : Rat) / 4 + (3 : Rat) / 4 = 1 := by
        have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind); rw [Rat.div_def, Rat.div_def]; grind
      grind
    have him_prod : ((zetaN n).pow n).im * ((zetaN n).pow k).im ≤ (3 : Rat) / 4 := by
      have h34_nn : (0 : Rat) ≤ (3 : Rat) / 4 := rat_frac_nonneg (by decide) (by decide)
      have hsq : (((zetaN n).pow n).im * ((zetaN n).pow k).im) * (((zetaN n).pow n).im * ((zetaN n).pow k).im)
               ≤ ((3 : Rat) / 4) * ((3 : Rat) / 4) := by
        have hm := rat_mul_le_mul him_n_sq him_k_sq (rat_sq_nonneg _) h34_nn
        grind
      exact rat_le_of_sq_le h34_nn hsq
    have hdiff : (1 : Rat) / 4 - (3 : Rat) / 4 = -((1 : Rat) / 2) := by
      have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
      have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    exact ⟨him_nn, by grind⟩

theorem zetaN_pow_arc6_weight {n : Nat} (hn : 1000000 ≤ n) {m : Nat} (hm : m ≤ 2 * n) :
    0 ≤ 8 * ((zetaN n).pow m).re + 14 * ((zetaN n).pow m).im - 8 := by
  have harc := zetaN_pow_arc6 hn hm
  have hns := Qi.normSq_pow_one (zetaN_normSq n) m
  unfold Qi.normSq at hns
  have hre_le1 : ((zetaN n).pow m).re ≤ 1 := by
    have hi := rat_sq_nonneg ((zetaN n).pow m).im
    exact (rat_abs_le_of_sq_le (by grind) (by grind : ((zetaN n).pow m).re * ((zetaN n).pow m).re ≤ 1 * 1)).2
  have h1mr : 0 ≤ 1 - ((zetaN n).pow m).re := by grind
  have hlin : 64 * (1 - ((zetaN n).pow m).re) ≤ 196 * (1 + ((zetaN n).pow m).re) := by
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have h2r : -1 < 2 * ((zetaN n).pow m).re := by
      have := harc.2; rw [Rat.div_def] at this; grind
    grind
  have hsq : (8 * (1 - ((zetaN n).pow m).re)) * (8 * (1 - ((zetaN n).pow m).re))
           ≤ (14 * ((zetaN n).pow m).im) * (14 * ((zetaN n).pow m).im) := by
    have hm := rat_mul_le_mul_of_nonneg_right hlin h1mr
    have him2 : ((zetaN n).pow m).im * ((zetaN n).pow m).im = (1 + ((zetaN n).pow m).re) * (1 - ((zetaN n).pow m).re) := by grind
    grind
  have hle := rat_le_of_sq_le (by have := harc.1; grind) hsq
  grind

theorem zetaN_pow_n_near_w6 {n : Nat} (hn : 1000000 ≤ n) :
    ((zetaN n).pow n - w6).normSq ≤ ((80 : Rat) / 100000000) * ((80 : Rat) / 100000000) := by
  have htr := taylor_track hn n (Nat.le_refl n)
  have hnh : (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat := by
    have hn_ne : (n : Rat) ≠ 0 := by have := natCast_pos (n := n) (by omega); grind
    rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) hn_ne; grind
  rw [hnh] at htr
  have hsplit : (zetaN n).pow n - w6 = ((zetaN n).pow n - tayQi alpha6_rat) + (tayQi alpha6_rat - w6) := by
    apply Qi.ext
    · rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind
    · rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind
  rw [hsplit]
  have h1e7_nn : (0 : Rat) ≤ (1 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
  have h20_nn : (0 : Rat) ≤ (20 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
  have h60_nn : (0 : Rat) ≤ (60 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
  have h1 : ((zetaN n).pow n - tayQi alpha6_rat).normSq ≤ ((20 : Rat) / 100000000) * ((20 : Rat) / 100000000) := by
    have hα : ((1 : Rat) / 10000000) * alpha6_rat ≤ (20 : Rat) / 100000000 := by
      have hm := Rat.mul_le_mul_of_nonneg_left alpha6_le_two h1e7_nn
      have heq : ((1 : Rat) / 10000000) * 2 = (20 : Rat) / 100000000 := by
        have hc1 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
        have hc2 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
        rw [Rat.div_def, Rat.div_def]; grind
      grind
    exact Rat.le_trans htr (rat_mul_le_mul hα hα (Rat.mul_nonneg h1e7_nn alpha6_nonneg) h20_nn)
  have hcomb := Qi.normSq_add_le h20_nn h60_nn h1 alpha6_tayQi_near_w6
  have heq : ((20 : Rat) / 100000000) + ((60 : Rat) / 100000000) = (80 : Rat) / 100000000 := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
  rw [heq] at hcomb; exact hcomb


theorem geomSum_sq_aux {α : Rat} (hα : 0 < α) {n r : Nat} (hn : 0 < n) (hr : 0 < r) :
    (((r : Rat) * (r : Rat)) * ((α / (n : Rat)) * (α / (n : Rat)))) *
    (((r : Rat) * (r : Rat)) * ((α / (n : Rat)) * (α / (n : Rat)))) *
    (((n : Rat) * (n : Rat)) * ((2 / ((r : Rat) * α)) * (2 / ((r : Rat) * α))))
    = (2 * (r : Rat) * (α / (n : Rat))) * (2 * (r : Rat) * (α / (n : Rat))) := by
  have hr_ne : (r : Rat) ≠ 0 := by have := natCast_pos hr; grind
  have hα_ne : α ≠ 0 := by grind
  have hn_ne : (n : Rat) ≠ 0 := by have := natCast_pos hn; grind
  have hrα_ne : (r : Rat) * α ≠ 0 := by grind
  have hnh : (α / (n : Rat)) * (n : Rat) = α := by
    rw [Rat.div_def]; have := Rat.inv_mul_cancel (n : Rat) hn_ne; grind
  have hc := Rat.mul_inv_cancel ((r : Rat) * α) hrα_ne
  have hsimp : ((r : Rat) * (r : Rat)) * ((α / (n : Rat)) * (α / (n : Rat))) * (n : Rat) * (2 / ((r : Rat) * α))
             = 2 * (r : Rat) * (α / (n : Rat)) := by
    rw [Rat.div_def]
    grind
  rw [← hsimp]
  grind

-- Linearized expansion of (zetaN n)^r - 1
theorem zetaN_sub_one_normSq {n : Nat} (hn : 1000000 ≤ n) :
    ((zetaN n) - Qi.one).normSq ≤ (alpha6_rat / (n : Rat)) * (alpha6_rat / (n : Rat)) := by
  let h := alpha6_rat / (n : Rat)
  change ((zetaN n) - Qi.one).normSq ≤ h * h
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  let t := alpha6_rat / (2 * (n : Rat))
  have ht_eq : 2 * t = h := by
    show 2 * (alpha6_rat / (2 * (n : Rat))) = alpha6_rat / (n : Rat)
    have hn_ne : (n : Rat) ≠ 0 := by grind
    have h2_ne : (2 : Rat) ≠ 0 := by grind
    have h2n_ne : 2 * (n : Rat) ≠ 0 := by grind
    rw [Rat.div_def, Rat.div_def]
    have h1 := Rat.mul_inv_cancel (2 * (n : Rat)) h2n_ne
    have h2 := Rat.mul_inv_cancel (n : Rat) hn_ne
    have h3 := Rat.mul_inv_cancel (2 : Rat) h2_ne
    grind
  unfold Qi.normSq zetaN stereoQi Qi.one
  rw [Qi.sub_re, Qi.sub_im]; simp only []
  have h1pt_ge : 1 ≤ 1 + t * t := by have := rat_sq_nonneg t; grind
  have h1pt_ne : 1 + t * t ≠ 0 := by grind
  have hc := Rat.mul_inv_cancel (1 + t * t) h1pt_ne
  have heq : ((1 - t * t) / (1 + t * t) - 1) * ((1 - t * t) / (1 + t * t) - 1)
           + ((2 * t) / (1 + t * t) - 0) * ((2 * t) / (1 + t * t) - 0)
           = (4 * t * t) / (1 + t * t) := by
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  rw [heq, ← ht_eq]
  have h4t : 0 ≤ 4 * t * t := by have := rat_sq_nonneg t; grind
  rw [rat_div_le_iff_le_mul (by grind : 0 < 1 + t * t)]
  have hmul := Rat.mul_le_mul_of_nonneg_left h1pt_ge h4t
  grind

theorem zetaN_pow_linear_err {n : Nat} (hn : 1000000 ≤ n) :
    ∀ r : Nat,
      (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * (alpha6_rat / (n : Rat))⟩).normSq
        ≤ (((r : Rat) * (r : Rat)) * ((alpha6_rat / (n : Rat)) * (alpha6_rat / (n : Rat)))) *
          (((r : Rat) * (r : Rat)) * ((alpha6_rat / (n : Rat)) * (alpha6_rat / (n : Rat))))
  | 0 => by
    have h0c : ((0 : Nat) : Rat) = 0 := rfl
    rw [h0c]
    have h0 : ((zetaN n).pow 0 - Qi.one) - ⟨0, 0 * (alpha6_rat / (n : Rat))⟩ = Qi.zero := by
      apply Qi.ext
      · rw [Qi.sub_re, Qi.sub_re, Qi.pow_zero]; unfold Qi.one Qi.zero; simp; grind
      · rw [Qi.sub_im, Qi.sub_im, Qi.pow_zero]; unfold Qi.one Qi.zero; simp; grind
    rw [h0]; unfold Qi.normSq Qi.zero; grind
  | r + 1 => by
    let h := alpha6_rat / (n : Rat)
    have ih := zetaN_pow_linear_err hn r
    have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
    have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
    have hbase : ((zetaN n - Qi.one) - ⟨0, h⟩).normSq ≤ (h * h) * (h * h) := by
      let t := alpha6_rat / (2 * (n : Rat))
      have ht_eq : 2 * t = h := by
        show 2 * (alpha6_rat / (2 * (n : Rat))) = alpha6_rat / (n : Rat)
        have hn_ne : (n : Rat) ≠ 0 := by grind
        have h2_ne : (2 : Rat) ≠ 0 := by grind
        have h2n_ne : 2 * (n : Rat) ≠ 0 := by grind
        rw [Rat.div_def, Rat.div_def]
        have h1 := Rat.mul_inv_cancel (2 * (n : Rat)) h2n_ne
        have h2 := Rat.mul_inv_cancel (n : Rat) hn_ne
        have h3 := Rat.mul_inv_cancel (2 : Rat) h2_ne
        grind
      unfold Qi.normSq zetaN stereoQi Qi.one
      rw [Qi.sub_re, Qi.sub_im, Qi.sub_re, Qi.sub_im]; simp only []
      have h1pt_ge : 1 ≤ 1 + t * t := by have := rat_sq_nonneg t; grind
      have h1pt_ne : 1 + t * t ≠ 0 := by grind
      have hc := Rat.mul_inv_cancel (1 + t * t) h1pt_ne
      have heq : ((1 - t * t) / (1 + t * t) - 1 - 0) * ((1 - t * t) / (1 + t * t) - 1 - 0)
               + ((2 * t) / (1 + t * t) - 0 - h) * ((2 * t) / (1 + t * t) - 0 - h)
               = (4 * t * t * t * t) / (1 + t * t) := by
        rw [← ht_eq, Rat.div_def, Rat.div_def, Rat.div_def]
        grind
      rw [heq, ← ht_eq]
      rw [rat_div_le_iff_le_mul (by grind : 0 < 1 + t * t)]
      have h16 : 4 * t * t * t * t ≤ (2 * t * (2 * t)) * (2 * t * (2 * t)) := by
        have := rat_sq_nonneg (t * t); grind
      have hmul := Rat.mul_le_mul_of_nonneg_left h1pt_ge (by have := rat_sq_nonneg (t * t); grind : 0 ≤ (2 * t * (2 * t)) * (2 * t * (2 * t)))
      grind
    have hsplit : ((zetaN n).pow (r + 1) - Qi.one) - ⟨0, ((r + 1 : Nat) : Rat) * h⟩
                = (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * h⟩)
                + (((zetaN n - Qi.one) - ⟨0, h⟩) + (zetaN n - Qi.one) * ((zetaN n).pow r - Qi.one)) := by
      rw [Qi.pow_succ, natCast_succ_rat]
      apply Qi.ext
      · rw [Qi.sub_re, Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re, Qi.mul_re, Qi.mul_re]
        unfold Qi.one; simp [Qi.sub_re, Qi.sub_im]; grind
      · rw [Qi.sub_im, Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im, Qi.mul_im, Qi.mul_im]
        unfold Qi.one; simp [Qi.sub_re, Qi.sub_im]; grind
    change (((zetaN n).pow (r + 1) - Qi.one) - ⟨0, ((r + 1 : Nat) : Rat) * h⟩).normSq
         ≤ ((((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)) * (h * h)) * ((((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)) * (h * h))
    rw [hsplit]
    have h1 := zetaN_sub_one_normSq hn
    have hzr := Qi.pow_unit_diff_le (zetaN_normSq n) (by unfold Qi.one Qi.normSq; grind) hh0 h1 r
    rw [Qi.one_pow] at hzr
    have hprod : ((zetaN n - Qi.one) * ((zetaN n).pow r - Qi.one)).normSq ≤ ((r : Rat) * (h * h)) * ((r : Rat) * (h * h)) := by
      rw [Qi.normSq_mul]
      have hm := rat_mul_le_mul h1 hzr (Qi.normSq_nonneg _) (rat_sq_nonneg h)
      grind
    have hr_nn : (0 : Rat) ≤ (r : Rat) := natCast_nonneg r
    have hh2_nn : 0 ≤ h * h := rat_sq_nonneg h
    have hcomb1 := Qi.normSq_add_le hh2_nn (Rat.mul_nonneg hr_nn hh2_nn) hbase hprod
    have hcomb2 := Qi.normSq_add_le (Rat.mul_nonneg (Rat.mul_nonneg hr_nn hr_nn) hh2_nn)
                                    (by have := Rat.mul_nonneg hr_nn hh2_nn; grind) ih hcomb1
    have hle_b : ((r : Rat) * (r : Rat)) * (h * h) + (h * h + (r : Rat) * (h * h))
               ≤ (((r + 1 : Nat) : Rat) * ((r + 1 : Nat) : Rat)) * (h * h) := by
      rw [natCast_succ_rat]
      have := Rat.mul_nonneg hr_nn hh2_nn
      grind
    have hsq := rat_mul_le_mul hle_b hle_b
                  (by have := Rat.mul_nonneg hr_nn hh2_nn; have := Rat.mul_nonneg (Rat.mul_nonneg hr_nn hr_nn) hh2_nn; grind)
                  (Rat.mul_nonneg (Rat.mul_nonneg (natCast_nonneg (r + 1)) (natCast_nonneg (r + 1))) hh2_nn)
    exact Rat.le_trans hcomb2 hsq



-- === Laplace Decay rhoN(n) = (4n - 1)/(4n + 1) (lam=1/2), E_tay Tracking & Exact Integral Table ===

def rhoN (n : Nat) : Rat := (4 * (n : Rat) - 1) / (4 * (n : Rat) + 1)

theorem rhoN_pos {n : Nat} (hn : 1 ≤ n) : 0 < rhoN n := by
  unfold rhoN
  have hn1 : (1 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
  exact rat_div_pos (by grind) (by grind)

theorem rhoN_nonneg {n : Nat} (hn : 1 ≤ n) : 0 ≤ rhoN n := by
  have := rhoN_pos hn; grind

theorem rhoN_le_one {n : Nat} (hn : 1 ≤ n) : rhoN n ≤ 1 := by
  unfold rhoN
  have hn1 : (1 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
  rw [rat_div_le_iff_le_mul (by grind)]; grind

theorem rhoN_sub_one {n : Nat} (hn : 1 ≤ n) :
    rhoN n - 1 = (-2 : Rat) / (4 * (n : Rat) + 1) := by
  unfold rhoN
  have hn1 : (1 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
  have hc := Rat.mul_inv_cancel (4 * (n : Rat) + 1) (by grind)
  simp only [Rat.div_def]; grind

theorem rhoN_geomSum (x : Rat) : ∀ n : Nat,
    (1 - x) * sumRangeRat (fun m => ratPow x m) (n + 1) = 1 - ratPow x (n + 1)
  | 0 => by simp [sumRangeRat, ratPow]; grind
  | n + 1 => by
    rw [sumRangeRat]
    have ih := rhoN_geomSum x n
    rw [ratPow_succ x (n + 1)]; grind

-- Degree-12 Taylor polynomial of e^(-x) scaled by 12! = 479001600
def D_etay_int : Int := 479001600
def polyE_int : List Int := [479001600, -479001600, 239500800, -79833600, 19958400, -3991680, 665280, -95040, 11880, -1320, 132, -12, 1]
def E_tay (x : Rat) : Rat := pEval polyE_int x / (D_etay_int : Rat)

def E_exp_cols : List (List Int) :=
  let shE := pShift polyE_int
  pSub2 (pAdd2 (pScale2 2 shE) ([] :: shE)) (pSub2 [pScale 2 polyE_int] [[], polyE_int])

theorem E_exp_h0_zero : pTrim (E_exp_cols.headD []) = [] := by decide

def checkExpStepBound (cols : List (List Int)) (epsNum epsDen : Int) : Bool :=
  match cols with
  | [] => true
  | _ :: rest =>
    let (v, d) := pEval2BoundInt 1 1 1 10000 rest
    decide (v * epsDen ≤ epsNum * (2 * D_etay_int) * d)

theorem cert_Eexp_bound : checkExpStepBound E_exp_cols 1 100000000 = true := by decide

theorem E_exp_one_step {n : Nat} (hn : 1000000 ≤ n) {x : Rat} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    let h := (1 : Rat) / (2 * (n : Rat));
    -((1 : Rat) / 100000000 * h) ≤ E_tay (x + h) - rhoN n * E_tay x ∧
    E_tay (x + h) - rhoN n * E_tay x ≤ (1 : Rat) / 100000000 * h := by
  intro h
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh0 : 0 ≤ h := rat_div_nonneg (by grind) (by grind)
  have hh1 : h ≤ (1 : Rat) / 10000 := by
    show (1 : Rat) / (2 * (n : Rat)) ≤ (1 : Rat) / 10000
    rw [rat_div_le_iff_le_mul (by grind)]
    have hnR : (1000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have hc := Rat.inv_mul_cancel (10000 : Rat) (by grind)
    have h1 : (1 : Rat) ≤ ((1 : Rat) / 10000) * (2 * 1000000) := by rw [Rat.div_def]; grind
    have h2 := Rat.mul_le_mul_of_nonneg_left (by grind : 2 * (1000000 : Rat) ≤ 2 * (n : Rat)) (by grind : (0 : Rat) ≤ (1 : Rat) / 10000)
    grind
  have hrho_eq : rhoN n = (2 - h) / (2 + h) := by
    unfold rhoN
    show (4 * (n : Rat) - 1) / (4 * (n : Rat) + 1) = (2 - (1 : Rat) / (2 * (n : Rat))) / (2 + (1 : Rat) / (2 * (n : Rat)))
    have h2n_ne : 2 * (n : Rat) ≠ 0 := by grind
    have h4np_ne : 4 * (n : Rat) + 1 ≠ 0 := by grind
    have h2ph_pos : 0 < 2 + (1 : Rat) / (2 * (n : Rat)) := by grind
    have h2ph_ne : 2 + (1 : Rat) / (2 * (n : Rat)) ≠ 0 := by grind
    have hc1 := Rat.mul_inv_cancel (2 * (n : Rat)) h2n_ne
    have hc2 := Rat.mul_inv_cancel (4 * (n : Rat) + 1) h4np_ne
    have hc3 := Rat.mul_inv_cancel (2 + (1 : Rat) / (2 * (n : Rat))) h2ph_ne
    have hnum : (2 - (1 : Rat) / (2 * (n : Rat))) * (2 * (n : Rat)) = 4 * (n : Rat) - 1 := by rw [Rat.div_def]; grind
    have hden : (2 + (1 : Rat) / (2 * (n : Rat))) * (2 * (n : Rat)) = 4 * (n : Rat) + 1 := by rw [Rat.div_def]; grind
    simp only [Rat.div_def] at hnum hden ⊢; grind
  have hid : (2 + h) * (D_etay_int : Rat) * (E_tay (x + h) - rhoN n * E_tay x) = pEval2 E_exp_cols x h := by
    unfold E_exp_cols E_tay
    rw [pEval2_sub, pEval2_add, pEval2_scale, pEval2_sub]
    have hs1 : pEval2 ([] :: pShift polyE_int) x h = h * pEval2 (pShift polyE_int) x h := by simp [pEval2, pEval]; grind
    have hs2 : pEval2 [pScale 2 polyE_int] x h = 2 * pEval polyE_int x := by simp [pEval2, pEval_scale]; grind
    have hs3 : pEval2 [[], polyE_int] x h = h * pEval polyE_int x := by simp [pEval2, pEval]; grind
    rw [hs1, hs2, hs3, ← pEval2_shift, hrho_eq]
    have hDne : (D_etay_int : Rat) ≠ 0 := by have := intCast_pos (a := D_etay_int) (by decide); grind
    have hcD := Rat.mul_inv_cancel (D_etay_int : Rat) hDne
    have hc2h := Rat.mul_inv_cancel (2 + h) (by grind)
    simp only [Rat.div_def]; grind
  have hbd_cols : -((1 : Rat) / 100000000 * (2 * (D_etay_int : Rat)) * h) ≤ pEval2 E_exp_cols x h ∧
                  pEval2 E_exp_cols x h ≤ (1 : Rat) / 100000000 * (2 * (D_etay_int : Rat)) * h := by
    have h0 := E_exp_h0_zero
    have hb := cert_Eexp_bound
    unfold E_exp_cols at h0 hb ⊢
    cases hce : pSub2 (pAdd2 (pScale2 2 (pShift polyE_int)) ([] :: pShift polyE_int)) (pSub2 [pScale 2 polyE_int] [[], polyE_int]) with
    | nil => simp [pEval2]; have hDnn : (0 : Rat) ≤ (D_etay_int : Rat) := intCast_nonneg (by decide); have h1nn : (0 : Rat) ≤ (1 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide); have := Rat.mul_nonneg (Rat.mul_nonneg h1nn (by grind : 0 ≤ 2 * (D_etay_int : Rat))) hh0; grind
    | cons col0 rest =>
      rw [hce] at h0 hb; simp only [List.headD] at h0; simp only [pEval2]
      have hc0 : pEval col0 x = 0 := by rw [← pEval_trim, h0]; rfl
      rw [hc0]
      unfold checkExpStepBound at hb; simp only [decide_eq_true_eq] at hb
      have hbd := pEval2BoundInt_sound (tNum := 1) (tDen := 1) (hNum := 1) (hDen := 10000)
                    (by decide) (by decide) (by decide) (by decide) hx0
                    (by have h1 : ((1 : Int) : Rat) = 1 := rfl
                        have h11 : ((1 : Int) : Rat) / ((1 : Int) : Rat) = 1 := by rw [h1]; grind
                        rw [h11]; exact hx1) hh0 hh1 rest
      let v := (pEval2BoundInt 1 1 1 10000 rest).1
      let d := (pEval2BoundInt 1 1 1 10000 rest).2
      have hcmp1 : (v : Rat) / (d : Rat) ≤ ((1 * (2 * D_etay_int) : Int) : Rat) / (100000000 : Rat) :=
        rat_frac_le hbd.1 (by decide) hb
      have hcmp : (v : Rat) / (d : Rat) ≤ (1 : Rat) / 100000000 * (2 * (D_etay_int : Rat)) := by
        simp only [Rat.intCast_mul] at hcmp1
        have h1 : ((1 : Int) : Rat) = 1 := rfl; have h2 : ((2 : Int) : Rat) = 2 := rfl
        rw [h1, h2] at hcmp1; simp only [Rat.div_def] at hcmp1 ⊢; grind
      have hhi := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbd.2.2 hcmp) hh0
      have hlo := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (by grind : -((1 : Rat) / 100000000 * (2 * (D_etay_int : Rat))) ≤ -((v : Rat) / (d : Rat))) hbd.2.1) hh0
      grind
  have hDpos : (0 : Rat) < (D_etay_int : Rat) := intCast_pos (by decide)
  have hsc_pos : 0 < (2 + h) * (D_etay_int : Rat) := Rat.mul_pos (by grind) hDpos
  have h2le : 2 * (D_etay_int : Rat) ≤ (2 + h) * (D_etay_int : Rat) := rat_mul_le_mul_of_nonneg_right (by grind) (by grind)
  have h1e8_nn : (0 : Rat) ≤ (1 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
  have hstep_le : (1 : Rat) / 100000000 * (2 * (D_etay_int : Rat)) * h ≤ ((2 + h) * (D_etay_int : Rat)) * ((1 : Rat) / 100000000 * h) := by
    have := Rat.mul_le_mul_of_nonneg_left (rat_mul_le_mul_of_nonneg_right h2le hh0) h1e8_nn; grind
  constructor
  · apply rat_le_of_mul_le_mul_left hsc_pos
    rw [hid]; grind
  · apply rat_le_of_mul_le_mul_left hsc_pos
    rw [hid]; grind

theorem rho_track {n : Nat} (hn : 1000000 ≤ n) :
    ∀ m : Nat, m ≤ 2 * n →
      let h := (1 : Rat) / (2 * (n : Rat));
      -((1 : Rat) / 100000000 * ((m : Rat) * h)) ≤ ratPow (rhoN n) m - E_tay ((m : Rat) * h) ∧
      ratPow (rhoN n) m - E_tay ((m : Rat) * h) ≤ (1 : Rat) / 100000000 * ((m : Rat) * h)
  | 0, _ => by
    have h0c : ((0 : Nat) : Rat) = 0 := rfl
    have he0 : E_tay 0 = 1 := by unfold E_tay polyE_int D_etay_int; simp [pEval]; grind
    simp only [ratPow, h0c]
    have h0m : (0 : Rat) * ((1 : Rat) / (2 * (n : Rat))) = 0 := by grind
    rw [h0m, he0]; grind
  | m + 1, hm => by
    let h := (1 : Rat) / (2 * (n : Rat))
    have ih := rho_track hn m (by omega)
    have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
    have hh0 : 0 ≤ h := rat_div_nonneg (by grind) (by grind)
    have hx0 : 0 ≤ (m : Rat) * h := Rat.mul_nonneg (natCast_nonneg m) hh0
    have hx1 : (m : Rat) * h ≤ 1 := by
      have hm2 : (m : Rat) ≤ 2 * (n : Rat) := by
        have := natCast_le_natCast (a := m) (b := 2 * n) (by omega)
        rw [natCast_mul_rat] at this; have h2c : ((2 : Nat) : Rat) = 2 := rfl; rw [h2c] at this; exact this
      have h1 := rat_mul_le_mul_of_nonneg_right hm2 hh0
      have hc2n := Rat.mul_inv_cancel (2 * (n : Rat)) (by grind)
      have h2 : 2 * (n : Rat) * ((1 : Rat) / (2 * (n : Rat))) ≤ 1 := by rw [Rat.div_def]; grind
      exact Rat.le_trans h1 h2
    have hst := E_exp_one_step hn hx0 hx1
    have hrho_nn : 0 ≤ rhoN n := rhoN_nonneg (by omega)
    have hrho_le : rhoN n ≤ 1 := rhoN_le_one (by omega)
    have h1e8_nn : (0 : Rat) ≤ (1 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
    have herr_nn : 0 ≤ (1 : Rat) / 100000000 * ((m : Rat) * h) := Rat.mul_nonneg h1e8_nn hx0
    have hmul_hi := Rat.mul_le_mul_of_nonneg_left ih.2 hrho_nn
    have hmul_lo := Rat.mul_le_mul_of_nonneg_left ih.1 hrho_nn
    have hle1 : rhoN n * ((1 : Rat) / 100000000 * ((m : Rat) * h)) ≤ (1 : Rat) / 100000000 * ((m : Rat) * h) := by
      have := rat_mul_le_mul_of_nonneg_right hrho_le herr_nn; grind
    have hcast : ((m + 1 : Nat) : Rat) * h = (m : Rat) * h + h := by rw [natCast_succ_rat]; grind
    change -((1 : Rat) / 100000000 * (((m + 1 : Nat) : Rat) * h)) ≤ ratPow (rhoN n) (m + 1) - E_tay (((m + 1 : Nat) : Rat) * h) ∧
           ratPow (rhoN n) (m + 1) - E_tay (((m + 1 : Nat) : Rat) * h) ≤ (1 : Rat) / 100000000 * (((m + 1 : Nat) : Rat) * h)
    rw [ratPow_succ, hcast]
    grind

-- === Exact Compact Integer Interval Arithmetic (<= 17 digits everywhere!) ===

theorem int_ediv_le_rat (a b : Int) (hb : (0 : Int) < b) :
    ((a.ediv b : Int) : Rat) ≤ (a : Rat) / (b : Rat) := by
  have hmod : b * a.ediv b + a.emod b = a := Int.mul_ediv_add_emod a b
  have hrem_nn : (0 : Int) ≤ a.emod b := Int.emod_nonneg a (by omega)
  have hle : b * a.ediv b ≤ a := by omega
  have hR := Rat.intCast_le_intCast.mpr hle
  rw [Rat.intCast_mul] at hR
  rw [rat_le_div_iff_mul_le (intCast_pos hb)]; grind

theorem rat_le_int_cdiv (a b : Int) (hb : (0 : Int) < b) :
    (a : Rat) / (b : Rat) ≤ (((a + b - 1).ediv b : Int) : Rat) := by
  have hmod : b * (a + b - 1).ediv b + (a + b - 1).emod b = a + b - 1 := Int.mul_ediv_add_emod (a + b - 1) b
  have hrem_lt : (a + b - 1).emod b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have hle : a ≤ b * ((a + b - 1).ediv b) := by omega
  have hR := Rat.intCast_le_intCast.mpr hle
  rw [Rat.intCast_mul] at hR
  rw [rat_div_le_iff_le_mul (intCast_pos hb)]; grind

def pEvalBox (xNum xDen : Int) : List Int → Int × Int
  | [] => (0, 0)
  | a :: rest =>
    let (lo, hi) := pEvalBox xNum xDen rest
    (a + (xNum * lo).ediv xDen, a + (xNum * hi + xDen - 1).ediv xDen)

theorem pEvalBox_sound (xNum xDen : Int) (hx : (0 : Int) ≤ xNum) (hd : (0 : Int) < xDen) :
    ∀ p : List Int,
      ((pEvalBox xNum xDen p).1 : Rat) ≤ pEval p ((xNum : Rat) / (xDen : Rat)) ∧
      pEval p ((xNum : Rat) / (xDen : Rat)) ≤ ((pEvalBox xNum xDen p).2 : Rat)
  | [] => by simp [pEvalBox, pEval]; grind
  | a :: rest => by
    have ih := pEvalBox_sound xNum xDen hx hd rest
    unfold pEvalBox; simp only [pEval_cons, Rat.intCast_add]
    have hxR : (0 : Rat) ≤ (xNum : Rat) / (xDen : Rat) := rat_frac_nonneg hx hd
    have h1 := int_ediv_le_rat (xNum * (pEvalBox xNum xDen rest).1) xDen hd
    have h2 := rat_le_int_cdiv (xNum * (pEvalBox xNum xDen rest).2) xDen hd
    have hm1 := Rat.mul_le_mul_of_nonneg_left ih.1 hxR
    have hm2 := Rat.mul_le_mul_of_nonneg_left ih.2 hxR
    rw [Rat.intCast_mul] at h1 h2
    simp only [Rat.div_def] at h1 h2 hm1 hm2
    grind

def e_base_rat : Rat := (e_base_num : Rat) / (e_base_den : Rat)

theorem E_tay_half_near_ebase :
    -((1 : Rat) / 100000000) ≤ E_tay ((1 : Rat) / 2) - e_base_rat ∧
    E_tay ((1 : Rat) / 2) - e_base_rat ≤ (1 : Rat) / 100000000 := by
  have hb := pEvalBox_sound 1 2 (by decide) (by decide) polyE_int
  let lo := (pEvalBox 1 2 polyE_int).1
  let hi := (pEvalBox 1 2 polyE_int).2
  have h1 : (e_base_num * 100 - 1000) * D_etay_int ≤ lo * (e_base_den * 100) := by decide
  have h2 : hi * (e_base_den * 100) ≤ (e_base_num * 100 + 1000) * D_etay_int := by decide
  have hDpos : (0 : Rat) < (D_etay_int : Rat) := intCast_pos (by decide)
  have hloR := rat_div_le_div_of_pos hb.1 hDpos
  have hhiR := rat_div_le_div_of_pos hb.2 hDpos
  have h12 : ((1 : Int) : Rat) / ((2 : Int) : Rat) = (1 : Rat) / 2 := rfl
  rw [h12] at hloR hhiR
  have hf1 := rat_frac_le (a := e_base_num * 100 - 1000) (b := e_base_den * 100) (c := lo) (d := D_etay_int) (by decide) (by decide) h1
  have hf2 := rat_frac_le (a := hi) (b := D_etay_int) (c := e_base_num * 100 + 1000) (d := e_base_den * 100) (by decide) (by decide) h2
  have heq1 : ((e_base_num * 100 - 1000 : Int) : Rat) / ((e_base_den * 100 : Int) : Rat) = e_base_rat - (1 : Rat) / 100000000 := by
    unfold e_base_rat e_base_num e_base_den; grind
  have heq2 : ((e_base_num * 100 + 1000 : Int) : Rat) / ((e_base_den * 100 : Int) : Rat) = e_base_rat + (1 : Rat) / 100000000 := by
    unfold e_base_rat e_base_num e_base_den; grind
  rw [heq1] at hf1; rw [heq2] at hf2
  unfold E_tay; grind

theorem rhoN_pow_n_near_ebase {n : Nat} (hn : 100000000 ≤ n) :
    -((3 : Rat) / 100000000) ≤ ratPow (rhoN n) n - e_base_rat ∧
    ratPow (rhoN n) n - e_base_rat ≤ (3 : Rat) / 100000000 := by
  have htr := rho_track (by omega : 1000000 ≤ n) n (by omega)
  have hnh : (n : Rat) * ((1 : Rat) / (2 * (n : Rat))) = (1 : Rat) / 2 := by
    have hn_ne : (n : Rat) ≠ 0 := by have := natCast_pos (n := n) (by omega); grind
    have h2_ne : (2 : Rat) ≠ 0 := by grind
    have h2n_ne : 2 * (n : Rat) ≠ 0 := by grind
    have hc1 := Rat.mul_inv_cancel (2 * (n : Rat)) h2n_ne
    have hc2 := Rat.mul_inv_cancel (2 : Rat) h2_ne
    have hc3 := Rat.mul_inv_cancel (n : Rat) hn_ne
    have hinv : (2 * (n : Rat))⁻¹ = (2 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
    simp only [Rat.div_def]; rw [hinv]; grind
  dsimp only at htr
  rw [hnh] at htr
  have heb := E_tay_half_near_ebase
  have h1 : (1 : Rat) / 100000000 * ((1 : Rat) / 2) ≤ (1 : Rat) / 100000000 := by rw [show (1 : Rat) / 100000000 * ((1 : Rat) / 2) = 1 / 200000000 by grind]; grind
  have hsum : (1 : Rat) / 100000000 + (1 : Rat) / 100000000 ≤ (3 : Rat) / 100000000 := by grind
  grind

theorem rhoN_pow_n1_near_ebase {n : Nat} (hn : 100000000 ≤ n) :
    -((5 : Rat) / 100000000) ≤ ratPow (rhoN n) (n + 1) - e_base_rat ∧
    ratPow (rhoN n) (n + 1) - e_base_rat ≤ (5 : Rat) / 100000000 := by
  have h1 := rhoN_pow_n_near_ebase hn
  rw [ratPow_succ]
  have hdiff : rhoN n * ratPow (rhoN n) n - ratPow (rhoN n) n = (rhoN n - 1) * ratPow (rhoN n) n := by grind
  have hsub := rhoN_sub_one (n := n) (by omega)
  have hnn := ratPow_nonneg (rhoN_nonneg (n := n) (by omega)) n
  have hle1 := ratPow_le_one (rhoN_nonneg (n := n) (by omega)) (rhoN_le_one (n := n) (by omega)) n
  have hstep_le : (2 : Rat) / (4 * (n : Rat) + 1) ≤ (1 : Rat) / 100000000 := by
    rw [rat_div_le_iff_le_mul (by have := natCast_pos (n := n) (by omega); grind)]
    have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have h1c : (2 : Rat) ≤ ((1 : Rat) / 100000000) * (4 * 100000000 + 1) := by grind
    have h2c := Rat.mul_le_mul_of_nonneg_left (by grind : 4 * (100000000 : Rat) + 1 ≤ 4 * (n : Rat) + 1) (by grind : (0 : Rat) ≤ (1 : Rat) / 100000000)
    grind
  have hneg_lo : -((1 : Rat) / 100000000) ≤ rhoN n - 1 := by rw [hsub]; rw [Rat.div_def] at hstep_le ⊢; grind
  have hneg_hi : rhoN n - 1 ≤ 0 := by have := rhoN_le_one (n := n) (by omega); grind
  have hprod_lo : -((1 : Rat) / 100000000) ≤ (rhoN n - 1) * ratPow (rhoN n) n := by
    have ha := rat_mul_le_mul_of_nonneg_right hneg_lo hnn
    have hb := rat_mul_le_mul_of_nonneg_right hle1 (rat_frac_nonneg (a := 1) (b := 100000000) (by decide) (by decide))
    grind
  have hprod_hi : (rhoN n - 1) * ratPow (rhoN n) n ≤ 0 := by
    have := rat_mul_le_mul_of_nonneg_right hneg_hi hnn; grind
  have hsum : (3 : Rat) / 100000000 + (1 : Rat) / 100000000 ≤ (5 : Rat) / 100000000 := by grind
  grind

theorem S0_laplace_bound {n : Nat} (hn : 100000000 ≤ n) :
    sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1)
      ≤ ((I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 1000000) * (n : Rat) := by
  have hg := rhoN_geomSum (rhoN n) n
  have hsub := rhoN_sub_one (n := n) (by omega)
  have h1mr : 1 - rhoN n = (2 : Rat) / (4 * (n : Rat) + 1) := by rw [← Rat.neg_sub, hsub]; simp only [Rat.div_def]; grind
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have h1mr_pos : 0 < 1 - rhoN n := by rw [h1mr]; exact rat_div_pos (by grind) (by grind)
  have hS_eq : sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1) = (4 * (n : Rat) + 1) / 2 * (1 - ratPow (rhoN n) (n + 1)) := by
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hc4 := Rat.mul_inv_cancel (4 * (n : Rat) + 1) (by grind)
    rw [h1mr] at hg
    have hmul := congrArg (fun t => ((4 * (n : Rat) + 1) / 2) * t) hg
    simp only [Rat.div_def] at hmul ⊢; grind
  rw [hS_eq]
  have hn1 := rhoN_pow_n1_near_ebase hn
  have h1me : 1 - ratPow (rhoN n) (n + 1) ≤ (1 - e_base_rat) + (5 : Rat) / 100000000 := by grind
  have hmul := Rat.mul_le_mul_of_nonneg_left h1me (rat_div_nonneg (by grind : 0 ≤ 4 * (n : Rat) + 1) (by grind : (0 : Rat) < 2))
  have hI0_le : 2 * (1 - e_base_rat) ≤ (I0_ub_int : Rat) / (D_I_int : Rat) := by
    have hint : (2 * (e_base_den - e_base_num)) * D_I_int ≤ I0_ub_int * e_base_den := by decide
    have hf := rat_frac_le (a := 2 * (e_base_den - e_base_num)) (b := e_base_den) (c := I0_ub_int) (d := D_I_int) (by decide) (by decide) hint
    have heq : 2 * (1 - e_base_rat) = ((2 * (e_base_den - e_base_num) : Int) : Rat) / (e_base_den : Rat) := by
      unfold e_base_rat
      have hd_ne : (e_base_den : Rat) ≠ 0 := by have := intCast_pos (a := e_base_den) (by decide); grind
      have cd := Rat.mul_inv_cancel (e_base_den : Rat) hd_ne
      simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.div_def]
      have h2 : ((2 : Int) : Rat) = 2 := rfl; rw [h2]; grind
    rw [heq]; exact hf
  have h1_le_n : (1 : Rat) ≤ (n : Rat) / 100000000 := by
    rw [rat_le_div_iff_mul_le (by grind)]
    have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    grind
  have he_nn : 0 ≤ 1 - e_base_rat := by unfold e_base_rat e_base_num e_base_den; grind
  have he_le1 : 1 - e_base_rat ≤ 1 := by unfold e_base_rat e_base_num e_base_den; grind
  have hconst : 2 * ((5 : Rat) / 100000000) + ((1 : Rat) / 2 * (1 + (5 : Rat) / 100000000)) / 100000000 ≤ (1 : Rat) / 1000000 := by rw [show (2 : Rat) * ((5 : Rat) / 100000000) = 10 / 100000000 by grind, show ((1 : Rat) / 2 * (1 + (5 : Rat) / 100000000)) / 100000000 = 100000005 / 20000000000000000 by grind]; grind
  have htail : (4 * (n : Rat) + 1) / 2 * ((1 - e_base_rat) + (5 : Rat) / 100000000)
             = (n : Rat) * (2 * (1 - e_base_rat) + 2 * ((5 : Rat) / 100000000))
               + (1 : Rat) / 2 * ((1 - e_base_rat) + (5 : Rat) / 100000000) := by
    simp only [Rat.div_def]; grind
  rw [htail] at hmul
  have hrem_le : (1 : Rat) / 2 * ((1 - e_base_rat) + (5 : Rat) / 100000000)
               ≤ ((1 : Rat) / 2 * (1 + (5 : Rat) / 100000000)) / 100000000 * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left (by grind : (1 - e_base_rat) + (5 : Rat) / 100000000 ≤ 1 + (5 : Rat) / 100000000) (by grind : (0 : Rat) ≤ (1 : Rat) / 2)
    have h2 := Rat.mul_le_mul_of_nonneg_left h1_le_n (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 2) (by grind : (0 : Rat) ≤ 1 + (5 : Rat) / 100000000))
    have h3 : (1 : Rat) / 2 * (1 + (5 : Rat) / 100000000) * ((n : Rat) / 100000000)
            = ((1 : Rat) / 2 * (1 + (5 : Rat) / 100000000)) / 100000000 * (n : Rat) := by simp only [Rat.div_def]; grind
    grind
  have hmain := Rat.mul_le_mul_of_nonneg_left (by grind : 2 * (1 - e_base_rat) + 2 * ((5 : Rat) / 100000000) + ((1 : Rat) / 2 * (1 + (5 : Rat) / 100000000)) / 100000000 ≤ (I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 1000000) (by grind : 0 ≤ (n : Rat))
  grind

-- === Exact Laplace Integral Table I_lam6(r) & Geometric Sum Approximation ===

def I_lam6 (r : Nat) : Qi :=
  let ar := e_base_rat * (hexPow r).re - 1
  let ai := e_base_rat * (hexPow r).im
  let lam := (1 : Rat) / 2
  let w := (r : Rat) * alpha6_rat
  let den := lam * lam + w * w
  ⟨(-ar * lam + ai * w) / den, (-ar * w - ai * lam) / den⟩

theorem mul_I_lam6 (r : Nat) :
    (⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * I_lam6 r = Qi.smul e_base_rat (hexPow r) - Qi.one := by
  have hden_pos : 0 < ((1 : Rat) / 2) * ((1 : Rat) / 2) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat) := by
    have h1 : (0 : Rat) < ((1 : Rat) / 2) * ((1 : Rat) / 2) := Rat.mul_pos (by grind) (by grind)
    have h2 := rat_sq_nonneg ((r : Rat) * alpha6_rat); grind
  have heq : Qi.smul e_base_rat (hexPow r) - Qi.one = ⟨e_base_rat * (hexPow r).re - 1, e_base_rat * (hexPow r).im⟩ := by
    unfold Qi.smul Qi.one; apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im] <;> grind
  rw [heq]
  exact mul_I_lam_alg (by grind)

theorem I_lam6_normSq_le {r : Nat} (hr : 1 ≤ r) :
    (I_lam6 r).normSq ≤ (2 / ((r : Rat) * alpha6_rat)) * (2 / ((r : Rat) * alpha6_rat)) := by
  have hmul := mul_I_lam6 r
  have hns : ((⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * I_lam6 r).normSq
           = (Qi.smul e_base_rat (hexPow r) - Qi.one).normSq := congrArg Qi.normSq hmul
  rw [Qi.normSq_mul] at hns
  have hfac_ge : ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat)
               ≤ (⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi).normSq := by
    unfold Qi.normSq; simp only []; have := rat_sq_nonneg (-((1 : Rat) / 2)); grind
  have hdiff : (Qi.smul e_base_rat (hexPow r) - Qi.one).normSq ≤ 4 := by
    have heb_nn : 0 ≤ e_base_rat := by unfold e_base_rat e_base_num e_base_den; grind
    have heb_le1 : e_base_rat ≤ 1 := by unfold e_base_rat e_base_num e_base_den; grind
    have h1 : (Qi.smul e_base_rat (hexPow r)).normSq ≤ 1 * 1 := by
      rw [Qi.normSq_smul_rat, hexPow_normSq r]
      have := rat_mul_le_mul heb_le1 heb_le1 heb_nn (by grind); grind
    have h2 : Qi.one.normSq ≤ 1 * 1 := by unfold Qi.one Qi.normSq; grind
    have hc := Qi.normSq_sub_le (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) ≤ 1) h1 h2
    have h4 : ((1 : Rat) + 1) * (1 + 1) = 4 := by grind
    rw [h4] at hc; exact hc
  have hd_pos : 0 < (r : Rat) * alpha6_rat := Rat.mul_pos (natCast_pos (by omega)) alpha6_pos
  exact I_lam_normSq_alg hd_pos (by rw [hns]; exact hdiff) hfac_ge

def hexPowInt (r : Nat) : Int × Int :=
  match r % 6 with
  | 0 => (d6_int, 0)
  | 1 => (c6_int, s6_int)
  | 2 => (-c6_int, s6_int)
  | 3 => (-d6_int, 0)
  | 4 => (-c6_int, -s6_int)
  | _ => (c6_int, -s6_int)

theorem hexPow_eq_int (r : Nat) :
    hexPow r = ⟨((hexPowInt r).1 : Rat) / (d6_int : Rat), ((hexPowInt r).2 : Rat) / (d6_int : Rat)⟩ := by
  unfold hexPow hexPowInt
  have hd6_ne : (d6_int : Rat) ≠ 0 := by have := intCast_pos (a := d6_int) (by decide); grind
  have hc := Rat.mul_inv_cancel (d6_int : Rat) hd6_ne
  have hmod : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h
  · simp only [h]; apply Qi.ext <;> simp only [Rat.div_def] <;> grind
  · simp only [h]
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind
  · simp only [h]; apply Qi.ext <;> simp only [Rat.intCast_neg, Rat.div_def] <;> grind

def checkITable : Nat → List Int → List Int → List Int → Bool
  | _, [], [], [] => true
  | r, rn :: rns, in_ :: ins, ub :: ubs =>
    let (hr, hi) := hexPowInt r
    let dx := (-500000 * rn - 1047197 * Int.ofNat r * in_) * d6_int - 10000 * (e_base_num * hr - e_base_den * d6_int)
    let dy := (-500000 * in_ + 1047197 * Int.ofNat r * rn) * d6_int - 10000 * (e_base_num * hi)
    let rhs := (500000 * 500000 + (1047197 * Int.ofNat r) * (1047197 * Int.ofNat r)) * (d6_int * d6_int)
    decide (dx * dx + dy * dy ≤ rhs) &&
    decide ((0 : Int) ≤ ub) &&
    decide (rn * rn + in_ * in_ ≤ ub * ub) &&
    checkITable (r + 1) rns ins ubs
  | _, _, _, _ => false

theorem cert_ITable : checkITable 1 I_re_list I_im_list I_abs_ub_list = true := by decide

theorem I_table_elem_sound {r : Nat} {rn in_ ub : Int}
    (h1 : let (hr, hi) := hexPowInt r
          let dx := (-500000 * rn - 1047197 * Int.ofNat r * in_) * d6_int - 10000 * (e_base_num * hr - e_base_den * d6_int)
          let dy := (-500000 * in_ + 1047197 * Int.ofNat r * rn) * d6_int - 10000 * (e_base_num * hi)
          dx * dx + dy * dy ≤ (500000 * 500000 + (1047197 * Int.ofNat r) * (1047197 * Int.ofNat r)) * (d6_int * d6_int))
    (h2 : (0 : Int) ≤ ub) (h3 : rn * rn + in_ * in_ ≤ ub * ub) :
    let Ia : Qi := ⟨(rn : Rat) / (D_I_int : Rat), (in_ : Rat) / (D_I_int : Rat)⟩
    (I_lam6 r - Ia).normSq ≤ ((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat)) ∧
    Ia.normSq ≤ ((ub : Rat) / (D_I_int : Rat)) * ((ub : Rat) / (D_I_int : Rat)) ∧
    0 ≤ (ub : Rat) / (D_I_int : Rat) := by
  intro Ia
  have hDI_pos : (0 : Rat) < (D_I_int : Rat) := intCast_pos (by decide)
  have hDI_ne : (D_I_int : Rat) ≠ 0 := by grind
  have h1e13_ne : (10000000000000 : Rat) ≠ 0 := by grind
  have hd6_pos : (0 : Rat) < (d6_int : Rat) := intCast_pos (by decide)
  have hd6_ne : (d6_int : Rat) ≠ 0 := by grind
  have hS_pos : (0 : Rat) < (10000000000000 : Rat) * (d6_int : Rat) := Rat.mul_pos (by grind) hd6_pos
  have hS_ne : (10000000000000 : Rat) * (d6_int : Rat) ≠ 0 := by grind
  have hden_pos : (0 : Rat) < ((1 : Rat) / 2) * ((1 : Rat) / 2) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat) := by
    have : (0 : Rat) < ((1 : Rat) / 2) * ((1 : Rat) / 2) := Rat.mul_pos (by grind) (by grind)
    have := rat_sq_nonneg ((r : Rat) * alpha6_rat); grind
  have hmul : (⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)
            = (⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * Ia - (Qi.smul e_base_rat (hexPow r) - Qi.one) := by
    rw [Qi.mul_sub, mul_I_lam6 r]
  have hdx_eq : ((⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).re * ((10000000000000 : Rat) * (d6_int : Rat))
              = (((-500000 * rn - 1047197 * Int.ofNat r * in_) * d6_int - 10000 * (e_base_num * (hexPowInt r).1 - e_base_den * d6_int) : Int) : Rat) := by
    rw [hmul, hexPow_eq_int r]
    unfold Ia Qi.smul Qi.one alpha6_rat e_base_rat D_I_int e_base_den
    rw [Qi.sub_re, Qi.mul_re, Qi.sub_re]; simp only []
    have hinv2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hinv6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
    have hinv7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    have hinv9 := Rat.mul_inv_cancel (1000000000 : Rat) (by grind)
    have hinvd := Rat.mul_inv_cancel (d6_int : Rat) hd6_ne
    simp only [Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.div_def]
    have h500 : ((500000 : Int) : Rat) = 500000 := rfl
    have h104 : ((1047197 : Int) : Rat) = 1047197 := rfl
    have h10k : ((10000 : Int) : Rat) = 10000 := rfl
    have h1e9 : ((1000000000 : Int) : Rat) = 1000000000 := rfl
    have hrC : ((Int.ofNat r : Int) : Rat) = (r : Rat) := rfl
    rw [h500, h104, h10k, h1e9, hrC]; grind
  have hdy_eq : ((⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).im * ((10000000000000 : Rat) * (d6_int : Rat))
              = (((-500000 * in_ + 1047197 * Int.ofNat r * rn) * d6_int - 10000 * (e_base_num * (hexPowInt r).2) : Int) : Rat) := by
    rw [hmul, hexPow_eq_int r]
    unfold Ia Qi.smul Qi.one alpha6_rat e_base_rat D_I_int e_base_den
    rw [Qi.sub_im, Qi.mul_im, Qi.sub_im]; simp only []
    have hinv2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hinv6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
    have hinv7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
    have hinv9 := Rat.mul_inv_cancel (1000000000 : Rat) (by grind)
    have hinvd := Rat.mul_inv_cancel (d6_int : Rat) hd6_ne
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, Rat.div_def]
    have h500 : ((500000 : Int) : Rat) = 500000 := rfl
    have h104 : ((1047197 : Int) : Rat) = 1047197 := rfl
    have h10k : ((10000 : Int) : Rat) = 10000 := rfl
    have hrC : ((Int.ofNat r : Int) : Rat) = (r : Rat) := rfl
    rw [h500, h104, h10k, hrC]; grind
  have h1R := Rat.intCast_le_intCast.mpr h1
  simp only [Rat.intCast_add, Rat.intCast_mul] at h1R
  have hprod_le : (((10000000000000 : Rat) * (d6_int : Rat)) * ((10000000000000 : Rat) * (d6_int : Rat))) *
                  (((⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).normSq)
                ≤ (((10000000000000 : Rat) * (d6_int : Rat)) * ((10000000000000 : Rat) * (d6_int : Rat))) *
                  ((((1 : Rat) / 2) * ((1 : Rat) / 2) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat)) *
                   (((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat)))) := by
    have hL : (((10000000000000 : Rat) * (d6_int : Rat)) * ((10000000000000 : Rat) * (d6_int : Rat))) *
              (((⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi) * (Ia - I_lam6 r)).normSq)
            = (((-500000 * rn - 1047197 * Int.ofNat r * in_) * d6_int - 10000 * (e_base_num * (hexPowInt r).1 - e_base_den * d6_int) : Int) : Rat) *
              (((-500000 * rn - 1047197 * Int.ofNat r * in_) * d6_int - 10000 * (e_base_num * (hexPowInt r).1 - e_base_den * d6_int) : Int) : Rat) +
              (((-500000 * in_ + 1047197 * Int.ofNat r * rn) * d6_int - 10000 * (e_base_num * (hexPowInt r).2) : Int) : Rat) *
              (((-500000 * in_ + 1047197 * Int.ofNat r * rn) * d6_int - 10000 * (e_base_num * (hexPowInt r).2) : Int) : Rat) := by
      rw [← hdx_eq, ← hdy_eq]; unfold Qi.normSq; grind
    have hRR : (((10000000000000 : Rat) * (d6_int : Rat)) * ((10000000000000 : Rat) * (d6_int : Rat))) *
               ((((1 : Rat) / 2) * ((1 : Rat) / 2) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat)) *
                (((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat))))
             = (((500000 : Int) : Rat) * ((500000 : Int) : Rat) + (((1047197 : Int) : Rat) * ((Int.ofNat r : Int) : Rat)) * (((1047197 : Int) : Rat) * ((Int.ofNat r : Int) : Rat))) *
               ((d6_int : Rat) * (d6_int : Rat)) := by
      unfold alpha6_rat D_I_int
      have h500 : ((500000 : Int) : Rat) = 500000 := rfl
      have h104 : ((1047197 : Int) : Rat) = 1047197 := rfl
      have hDI : ((10000000 : Int) : Rat) = 10000000 := rfl
      have hrC : ((Int.ofNat r : Int) : Rat) = (r : Rat) := rfl
      rw [h500, h104, hDI, hrC]
      exact I_table_hRR_alg
    rw [hL, hRR]; exact h1R
  have hstep1 := rat_le_of_mul_le_mul_left (Rat.mul_pos hS_pos hS_pos) hprod_le
  rw [Qi.normSq_mul] at hstep1
  have hfac_eq : (⟨-((1 : Rat) / 2), (r : Rat) * alpha6_rat⟩ : Qi).normSq
               = ((1 : Rat) / 2) * ((1 : Rat) / 2) + ((r : Rat) * alpha6_rat) * ((r : Rat) * alpha6_rat) := by
    unfold Qi.normSq; simp only []; grind
  rw [hfac_eq] at hstep1
  have hstep2 := rat_le_of_mul_le_mul_left hden_pos hstep1
  have hsym : (I_lam6 r - Ia).normSq = (Ia - I_lam6 r).normSq := Qi.normSq_sub_comm (I_lam6 r) Ia
  refine ⟨by rw [hsym]; exact hstep2, ?_, rat_div_nonneg (intCast_nonneg h2) hDI_pos⟩
  unfold Ia Qi.normSq; simp only []
  have h3R := Rat.intCast_le_intCast.mpr h3
  simp only [Rat.intCast_add, Rat.intCast_mul] at h3R
  have hinv_sq : 0 ≤ (D_I_int : Rat)⁻¹ * (D_I_int : Rat)⁻¹ := rat_sq_nonneg _
  rw [Rat.div_def, Rat.div_def, Rat.div_def]
  have := rat_mul_le_mul_of_nonneg_right h3R hinv_sq; grind

theorem geomSum_step67_close {n r : Nat} {wr : Qi} (hn : 100000000 ≤ n) (hr1 : 1 ≤ r)
    (hrh_sm : (r : Rat) * (alpha6_rat / (n : Rat)) ≤ (1 : Rat) / 1000000)
    (hwr_lin : ((wr - Qi.one) - ⟨-((1 : Rat) / 2) / (n : Rat), (r : Rat) * (alpha6_rat / (n : Rat))⟩).normSq
             ≤ (2 * (((r : Rat) * (alpha6_rat / (n : Rat))) * ((r : Rat) * (alpha6_rat / (n : Rat)))))
               * (2 * (((r : Rat) * (alpha6_rat / (n : Rat))) * ((r : Rat) * (alpha6_rat / (n : Rat))))))
    (hrhs_le : ((wr - Qi.one) * (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r))).normSq
             ≤ ((r : Rat) * ((13 : Rat) / 10000000)) * ((r : Rat) * ((13 : Rat) / 10000000))) :
    (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)).normSq
      ≤ (((15 : Rat) / 10000000) * (n : Rat)) * (((15 : Rat) / 10000000) * (n : Rat)) := by
  let h := alpha6_rat / (n : Rat)
  let lam := (1 : Rat) / 2
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh_pos : 0 < h := rat_div_pos alpha6_pos hn_pos
  have hr_pos : (0 : Rat) < (r : Rat) := natCast_pos (by omega)
  have hrh_pos : 0 < (r : Rat) * h := Rat.mul_pos hr_pos hh_pos
  have h99_pos : (0 : Rat) < (99 : Rat) / 100 := by grind
  have h99_nn : (0 : Rat) ≤ (99 : Rat) / 100 := by grind
  have h13_nn : (0 : Rat) ≤ (13 : Rat) / 10000000 := by grind
  have h15_nn : (0 : Rat) ≤ (15 : Rat) / 10000000 := by grind
  have hden_lb : (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) ≤ (wr - Qi.one).normSq := by
    by_cases hge : (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) ≤ (wr - Qi.one).normSq
    · exact hge
    · exfalso
      have hlt : (wr - Qi.one).normSq < (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) := Rat.not_le.mp hge
      have hrev : (⟨-lam / (n : Rat), (r : Rat) * h⟩ : Qi) = (wr - Qi.one) - ((wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩) := by
        apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im] <;> grind
      have hns_ge : ((r : Rat) * h) * ((r : Rat) * h) ≤ (⟨-lam / (n : Rat), (r : Rat) * h⟩ : Qi).normSq := by
        unfold Qi.normSq; simp only []; have := rat_sq_nonneg (-lam / (n : Rat)); grind
      have hcomb := Qi.normSq_sub_le (Rat.mul_nonneg h99_nn (by grind : 0 ≤ (r : Rat) * h))
                                     (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 2) (rat_sq_nonneg ((r : Rat) * h)))
                                     (Rat.le_of_lt hlt) hwr_lin
      rw [← hrev] at hcomb
      have h2rh2_sm : 2 * (((r : Rat) * h) * ((r : Rat) * h)) ≤ ((1 : Rat) / 1000) * ((r : Rat) * h) := by
        have h1 : 2 * ((r : Rat) * h) ≤ (1 : Rat) / 1000 := by
          have h2e6 : 2 * ((1 : Rat) / 1000000) ≤ (1 : Rat) / 1000 := by grind
          grind
        have := rat_mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ (r : Rat) * h); grind
      have h99_1 : (99 : Rat) / 100 + (1 : Rat) / 1000 < 1 := by grind
      have hsum_lt : ((99 : Rat) / 100) * ((r : Rat) * h) + 2 * (((r : Rat) * h) * ((r : Rat) * h)) < (r : Rat) * h := by
        have hdiff := Rat.mul_pos (by grind : 0 < 1 - ((99 : Rat) / 100 + (1 : Rat) / 1000)) hrh_pos; grind
      have hsum_nn : 0 ≤ ((99 : Rat) / 100) * ((r : Rat) * h) + 2 * (((r : Rat) * h) * ((r : Rat) * h)) := by
        have := Rat.mul_nonneg h99_nn (by grind : 0 ≤ (r : Rat) * h)
        have := rat_sq_nonneg ((r : Rat) * h); grind
      have hsq_lt : (((99 : Rat) / 100) * ((r : Rat) * h) + 2 * (((r : Rat) * h) * ((r : Rat) * h))) *
                    (((99 : Rat) / 100) * ((r : Rat) * h) + 2 * (((r : Rat) * h) * ((r : Rat) * h)))
                  < ((r : Rat) * h) * ((r : Rat) * h) := by
        have hm := Rat.mul_pos (by grind : 0 < (r : Rat) * h - (((99 : Rat) / 100) * ((r : Rat) * h) + 2 * (((r : Rat) * h) * ((r : Rat) * h))))
                               (by grind : 0 < (r : Rat) * h + (((99 : Rat) / 100) * ((r : Rat) * h) + 2 * (((r : Rat) * h) * ((r : Rat) * h))))
        grind
      grind
  have hden_pos : 0 < (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) :=
    Rat.mul_pos (Rat.mul_pos h99_pos hrh_pos) (Rat.mul_pos h99_pos hrh_pos)
  have hmul_le : (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) *
                 (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)).normSq
               ≤ ((r : Rat) * ((13 : Rat) / 10000000)) * ((r : Rat) * ((13 : Rat) / 10000000)) := by
    have h1 := rat_mul_le_mul_of_nonneg_right hden_lb (Qi.normSq_nonneg (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)))
    rw [← Qi.normSq_mul] at h1
    exact Rat.le_trans h1 hrhs_le
  have hnh : h * (n : Rat) = alpha6_rat := by
    show (alpha6_rat / (n : Rat)) * (n : Rat) = alpha6_rat
    rw [Rat.div_def]; have := Rat.inv_mul_cancel (n : Rat) (by grind); grind
  have hfac_eq : ((99 : Rat) / 100) * ((r : Rat) * h) * (((15 : Rat) / 10000000) * (n : Rat))
               = (r : Rat) * (((99 : Rat) / 100) * alpha6_rat * ((15 : Rat) / 10000000)) := by
    have : h * (n : Rat) = alpha6_rat := hnh; grind
  have hconst_le : (13 : Rat) / 10000000 ≤ ((99 : Rat) / 100) * alpha6_rat * ((15 : Rat) / 10000000) := by
    have hint : (13 : Int) * (100 * 1000000) ≤ 99 * 1047197 * 15 := by decide
    have hf := rat_frac_le (a := 13) (b := 10000000) (c := 99 * 1047197 * 15) (d := 100 * 1000000 * 10000000)
                 (by decide) (by decide) (by omega)
    have h13 : ((13 : Int) : Rat) / ((10000000 : Int) : Rat) = (13 : Rat) / 10000000 := rfl
    have hR : ((99 * 1047197 * 15 : Int) : Rat) / ((100 * 1000000 * 10000000 : Int) : Rat)
            = ((99 : Rat) / 100) * alpha6_rat * ((15 : Rat) / 10000000) := by
      unfold alpha6_rat
      simp only [Rat.intCast_mul]
      have h99 : ((99 : Int) : Rat) = 99 := rfl; have h104 : ((1047197 : Int) : Rat) = 1047197 := rfl
      have h15 : ((15 : Int) : Rat) = 15 := rfl; have h100 : ((100 : Int) : Rat) = 100 := rfl
      have h1M : ((1000000 : Int) : Rat) = 1000000 := rfl; have h10M : ((10000000 : Int) : Rat) = 10000000 := rfl
      rw [h99, h104, h15, h100, h1M, h10M,
          rat_mul_div_mul (by grind) (by grind), rat_mul_div_mul (by grind) (by grind)]
    rw [h13, hR] at hf; exact hf
  have hstep_sq : ((r : Rat) * ((13 : Rat) / 10000000)) * ((r : Rat) * ((13 : Rat) / 10000000))
                ≤ (((99 : Rat) / 100) * ((r : Rat) * h)) * (((99 : Rat) / 100) * ((r : Rat) * h)) *
                  ((((15 : Rat) / 10000000) * (n : Rat)) * (((15 : Rat) / 10000000) * (n : Rat))) := by
    have hr_nn : (0 : Rat) ≤ (r : Rat) := natCast_nonneg r
    have hle1 := Rat.mul_le_mul_of_nonneg_left hconst_le hr_nn
    have hsq := rat_mul_le_mul hle1 hle1 (Rat.mul_nonneg hr_nn h13_nn)
                  (Rat.mul_nonneg hr_nn (Rat.mul_nonneg (Rat.mul_nonneg h99_nn alpha6_nonneg) h15_nn))
    rw [← hfac_eq] at hsq; grind
  exact rat_le_of_mul_le_mul_left hden_pos (Rat.le_trans hmul_le hstep_sq)

-- Master Laplace Geometric Sum Approximation Theorem for ALL 1 <= r <= 36 and n >= 10^8!
theorem geomSum_laplace_approx {n r : Nat} (hn : 100000000 ≤ n) (hr1 : 1 ≤ r) (hrR : r ≤ R_max_nat) :
    let wr := Qi.smul (rhoN n) ((zetaN n).pow r)
    (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r)).normSq
      ≤ (((15 : Rat) / 10000000) * (n : Rat)) * (((15 : Rat) / 10000000) * (n : Rat)) := by
  intro wr
  have hn1M : 1000000 ≤ n := by omega
  let h := alpha6_rat / (n : Rat)
  let lam := (1 : Rat) / 2
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh_pos : 0 < h := rat_div_pos alpha6_pos hn_pos
  have hr_pos : (0 : Rat) < (r : Rat) := natCast_pos (by omega)
  have hrh_pos : 0 < (r : Rat) * h := Rat.mul_pos hr_pos hh_pos
  have h1e6_nn : (0 : Rat) ≤ (1 : Rat) / 1000000 := rat_frac_nonneg (by decide) (by decide)
  have hrh_le : (r : Rat) * h ≤ (1 : Rat) / 1000000 := by
    have hrR_le : (r : Rat) ≤ (36 : Rat) := natCast_le_natCast hrR
    have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have h1 : (r : Rat) * h = ((r : Rat) * alpha6_rat) / (n : Rat) := by
      show (r : Rat) * (alpha6_rat / (n : Rat)) = _; rw [Rat.div_def, Rat.div_def]; grind
    rw [h1, rat_div_le_iff_le_mul hn_pos]
    have h2 : (r : Rat) * alpha6_rat ≤ (72 : Rat) := by
      have := rat_mul_le_mul hrR_le alpha6_le_two alpha6_nonneg (by grind); grind
    have h3 : (72 : Rat) ≤ ((1 : Rat) / 1000000) * (100000000 : Rat) := by grind
    have h4 := Rat.mul_le_mul_of_nonneg_left hnR h1e6_nn; grind
  have h80_nn : (0 : Rat) ≤ (80 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
  have h5_nn : (0 : Rat) ≤ (5 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
  have h85_nn : (0 : Rat) ≤ (85 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
  have h6_nn : (0 : Rat) ≤ (6 : Rat) / 100000000 := rat_frac_nonneg (by decide) (by decide)
  have h10_nn : (0 : Rat) ≤ (10 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
  have h11_nn : (0 : Rat) ≤ (11 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
  have h13_nn : (0 : Rat) ≤ (13 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
  have h2e7_nn : (0 : Rat) ≤ (2 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
  have h99_pos : (0 : Rat) < (99 : Rat) / 100 := rat_frac_pos (by decide) (by decide)
  have h15e7_nn : (0 : Rat) ≤ (15 : Rat) / 10000000 := rat_frac_nonneg (by decide) (by decide)
  -- Step 1: ||(ζ^r)^(n+1) - hexPow r|| <= r * 10 / 10^7
  have hzn1 : ((zetaN n).pow (n + 1) - w6).normSq ≤ ((85 : Rat) / 100000000) * ((85 : Rat) / 100000000) := by
    have hzn := zetaN_pow_n_near_w6 hn1M
    have h1step := zetaN_sub_one_normSq hn1M
    have hsplit : (zetaN n).pow (n + 1) - w6 = ((zetaN n).pow n - w6) + (zetaN n - Qi.one) * (zetaN n).pow n := by
      rw [Qi.pow_succ, Qi.sub_mul, Qi.one_mul]
      apply Qi.ext
      · rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind
      · rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind
    rw [hsplit]
    have h2 : ((zetaN n - Qi.one) * (zetaN n).pow n).normSq ≤ ((5 : Rat) / 100000000) * ((5 : Rat) / 100000000) := by
      rw [Qi.normSq_mul, Qi.normSq_pow_one (zetaN_normSq n) n]
      have hh_sm : h ≤ (5 : Rat) / 100000000 := by
        show alpha6_rat / (n : Rat) ≤ (5 : Rat) / 100000000
        rw [rat_div_le_iff_le_mul hn_pos]
        have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
        have h3 : (2 : Rat) ≤ ((5 : Rat) / 100000000) * (100000000 : Rat) := by grind
        have h4 := Rat.mul_le_mul_of_nonneg_left hnR h5_nn
        have := alpha6_le_two; grind
      have hsq := rat_mul_le_mul hh_sm hh_sm (by grind) h5_nn; grind
    have hc := Qi.normSq_add_le h80_nn h5_nn hzn h2
    have heq : (80 : Rat) / 100000000 + (5 : Rat) / 100000000 = (85 : Rat) / 100000000 := by grind
    rw [heq] at hc; exact hc
  have hzr_n1 : (((zetaN n).pow r).pow (n + 1) - hexPow r).normSq
              ≤ ((r : Rat) * ((10 : Rat) / 10000000)) * ((r : Rat) * ((10 : Rat) / 10000000)) := by
    have hpow_comm : ((zetaN n).pow r).pow (n + 1) = ((zetaN n).pow (n + 1)).pow r := by
      rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
    rw [hpow_comm]
    have hsplit : ((zetaN n).pow (n + 1)).pow r - hexPow r
                = (((zetaN n).pow (n + 1)).pow r - w6.pow r) + (w6.pow r - hexPow r) := by
      apply Qi.ext
      · rw [Qi.sub_re, Qi.add_re, Qi.sub_re, Qi.sub_re]; grind
      · rw [Qi.sub_im, Qi.add_im, Qi.sub_im, Qi.sub_im]; grind
    rw [hsplit]
    have h1 := Qi.pow_unit_diff_le (Qi.normSq_pow_one (zetaN_normSq n) (n + 1)) w6_normSq h85_nn hzn1 r
    have h2 := w6_pow_near_hexPow r
    have hc := Qi.normSq_add_le (Rat.mul_nonneg (natCast_nonneg r) h85_nn) (Rat.mul_nonneg (natCast_nonneg r) h6_nn) h1 h2
    have hle : (r : Rat) * ((85 : Rat) / 100000000) + (r : Rat) * ((6 : Rat) / 100000000) ≤ (r : Rat) * ((10 : Rat) / 10000000) := by
      have hconst : (85 : Rat) / 100000000 + (6 : Rat) / 100000000 ≤ (10 : Rat) / 10000000 := by grind
      have hm := Rat.mul_le_mul_of_nonneg_left hconst (natCast_nonneg r); grind
    exact Rat.le_trans hc (rat_mul_le_mul hle hle (by have := Rat.mul_nonneg (natCast_nonneg r) h85_nn; have := Rat.mul_nonneg (natCast_nonneg r) h6_nn; grind) (Rat.mul_nonneg (natCast_nonneg r) h10_nn))
  -- Step 2: ||wr^(n+1) - e_base * hexPow r|| <= r * 11 / 10^7
  have hwr_n1 : (wr.pow (n + 1) - Qi.smul e_base_rat (hexPow r)).normSq
              ≤ ((r : Rat) * ((11 : Rat) / 10000000)) * ((r : Rat) * ((11 : Rat) / 10000000)) := by
    have hpow : wr.pow (n + 1) = Qi.smul (ratPow (rhoN n) (n + 1)) (((zetaN n).pow r).pow (n + 1)) :=
      Qi.pow_smul (rhoN n) ((zetaN n).pow r) (n + 1)
    rw [hpow]
    have hsplit : Qi.smul (ratPow (rhoN n) (n + 1)) (((zetaN n).pow r).pow (n + 1)) - Qi.smul e_base_rat (hexPow r)
                = Qi.smul (ratPow (rhoN n) (n + 1) - e_base_rat) (((zetaN n).pow r).pow (n + 1))
                + Qi.smul e_base_rat (((zetaN n).pow r).pow (n + 1) - hexPow r) := by
      apply Qi.ext
      · unfold Qi.smul; rw [Qi.sub_re, Qi.add_re, Qi.sub_re]; simp only []; grind
      · unfold Qi.smul; rw [Qi.sub_im, Qi.add_im, Qi.sub_im]; simp only []; grind
    rw [hsplit]
    have hrho_e := rhoN_pow_n1_near_ebase hn
    have h1 : (Qi.smul (ratPow (rhoN n) (n + 1) - e_base_rat) (((zetaN n).pow r).pow (n + 1))).normSq
            ≤ ((5 : Rat) / 100000000) * ((5 : Rat) / 100000000) := by
      rw [Qi.normSq_smul_rat, Qi.normSq_pow_one (Qi.normSq_pow_one (zetaN_normSq n) r) (n + 1)]
      have := rat_sq_le_of_abs_le hrho_e.1 hrho_e.2; grind
    have h2 : (Qi.smul e_base_rat (((zetaN n).pow r).pow (n + 1) - hexPow r)).normSq
            ≤ ((r : Rat) * ((10 : Rat) / 10000000)) * ((r : Rat) * ((10 : Rat) / 10000000)) := by
      rw [Qi.normSq_smul_rat]
      have heb_le1 : e_base_rat * e_base_rat ≤ 1 := by
        have h0 : 0 ≤ e_base_rat := by unfold e_base_rat e_base_num e_base_den; grind
        have h1 : e_base_rat ≤ 1 := by unfold e_base_rat e_base_num e_base_den; grind
        exact Rat.le_trans (rat_mul_le_mul h1 h1 h0 (by grind)) (by grind)
      have := rat_mul_le_mul heb_le1 hzr_n1 (Qi.normSq_nonneg _) (by grind); grind
    have hc := Qi.normSq_add_le h5_nn (Rat.mul_nonneg (natCast_nonneg r) h10_nn) h1 h2
    have hle : (5 : Rat) / 100000000 + (r : Rat) * ((10 : Rat) / 10000000) ≤ (r : Rat) * ((11 : Rat) / 10000000) := by
      have hr1R : (1 : Rat) ≤ (r : Rat) := natCast_le_natCast hr1
      have h5_le : (5 : Rat) / 100000000 ≤ (r : Rat) * ((1 : Rat) / 10000000) := by
        have h1c : (5 : Rat) / 100000000 ≤ (1 : Rat) / 10000000 := by grind
        have h2c := rat_mul_le_mul_of_nonneg_right hr1R (rat_frac_nonneg (a := 1) (b := 10000000) (by decide) (by decide))
        grind
      have h101 : (10 : Rat) / 10000000 + (1 : Rat) / 10000000 = (11 : Rat) / 10000000 := by grind
      grind
    exact Rat.le_trans hc (rat_mul_le_mul hle hle (by have := Rat.mul_nonneg (natCast_nonneg r) h10_nn; grind) (Rat.mul_nonneg (natCast_nonneg r) h11_nn))
  -- Step 3: Linear error ||(wr - 1) - (-lam/n, r*h)|| <= 2 * (r*h)^2
  have hwr_lin : ((wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩).normSq
               ≤ (2 * (((r : Rat) * h) * ((r : Rat) * h))) * (2 * (((r : Rat) * h) * ((r : Rat) * h))) := by
    have hsplit : (wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩
                = (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * h⟩)
                + (⟨(rhoN n - 1) - (-lam / (n : Rat)), 0⟩ + Qi.smul (rhoN n - 1) ((zetaN n).pow r - Qi.one)) := by
      unfold wr Qi.smul Qi.one
      apply Qi.ext
      · simp only [Qi.sub_re, Qi.add_re]; grind
      · simp only [Qi.sub_im, Qi.add_im]; grind
    rw [hsplit]
    have h1 := zetaN_pow_linear_err hn1M r
    have h1' : (((zetaN n).pow r - Qi.one) - ⟨0, (r : Rat) * h⟩).normSq ≤ (((r : Rat) * h) * ((r : Rat) * h)) * (((r : Rat) * h) * ((r : Rat) * h)) := by
      have heq : ((r : Rat) * (r : Rat)) * (h * h) = ((r : Rat) * h) * ((r : Rat) * h) := by grind
      rw [heq] at h1; exact h1
    have hrho_err : ((rhoN n - 1) - (-lam / (n : Rat))) * ((rhoN n - 1) - (-lam / (n : Rat)))
                  ≤ ((1 : Rat) / (5 * ((n : Rat) * (n : Rat)))) * ((1 : Rat) / (5 * ((n : Rat) * (n : Rat)))) := by
      have hsub := rhoN_sub_one (n := n) (by omega)
      have heq : (rhoN n - 1) - (-lam / (n : Rat)) = (1 : Rat) / (2 * (n : Rat) * (4 * (n : Rat) + 1)) := by
        rw [hsub]; unfold lam
        have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
        have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
        have hc4np := Rat.mul_inv_cancel (4 * (n : Rat) + 1) (by grind)
        have hcbig := Rat.mul_inv_cancel (2 * (n : Rat) * (4 * (n : Rat) + 1)) (by grind)
        simp only [Rat.div_def]; grind
      rw [heq]
      have h2n4np_pos : 0 < 2 * (n : Rat) * (4 * (n : Rat) + 1) := Rat.mul_pos (by grind) (by grind)
      have hpos1 : 0 ≤ (1 : Rat) / (2 * (n : Rat) * (4 * (n : Rat) + 1)) := rat_div_nonneg (by grind) h2n4np_pos
      have h5n2_pos : 0 < 5 * ((n : Rat) * (n : Rat)) := Rat.mul_pos (by grind) (Rat.mul_pos hn_pos hn_pos)
      have hle1 : (1 : Rat) / (2 * (n : Rat) * (4 * (n : Rat) + 1)) ≤ (1 : Rat) / (5 * ((n : Rat) * (n : Rat))) := by
        rw [rat_div_le_iff_le_mul h2n4np_pos, Rat.div_def]
        have hc5n2 := Rat.mul_inv_cancel (5 * ((n : Rat) * (n : Rat))) (by grind)
        have h1 : 1 * (5 * ((n : Rat) * (n : Rat))) ≤ 2 * (n : Rat) * (4 * (n : Rat) + 1) := by
          have := rat_sq_nonneg (n : Rat); grind
        have := rat_mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr h5n2_pos))
        grind
      exact rat_mul_le_mul hle1 hle1 hpos1 (rat_div_nonneg (by grind) h5n2_pos)
    have h2 : (⟨(rhoN n - 1) - (-lam / (n : Rat)), 0⟩ : Qi).normSq
            ≤ ((1 : Rat) / (5 * ((n : Rat) * (n : Rat)))) * ((1 : Rat) / (5 * ((n : Rat) * (n : Rat)))) := by
      unfold Qi.normSq; simp only []; grind
    have h3 : (Qi.smul (rhoN n - 1) ((zetaN n).pow r - Qi.one)).normSq
            ≤ ((1 : Rat) / 2 * (((r : Rat) * h) * ((r : Rat) * h))) * ((1 : Rat) / 2 * (((r : Rat) * h) * ((r : Rat) * h))) := by
      rw [Qi.normSq_smul_rat]
      have hzr := Qi.pow_unit_diff_le (zetaN_normSq n) (by unfold Qi.one Qi.normSq; grind) (by grind) (zetaN_sub_one_normSq hn1M) r
      rw [Qi.one_pow] at hzr
      have hsub := rhoN_sub_one (n := n) (by omega)
      have hrm_abs : (rhoN n - 1) * (rhoN n - 1) ≤ ((1 : Rat) / 2 * ((r : Rat) * h)) * ((1 : Rat) / 2 * ((r : Rat) * h)) := by
        have hle_b : (2 : Rat) / (4 * (n : Rat) + 1) ≤ (1 : Rat) / 2 * ((r : Rat) * h) := by
          have hr1R : (1 : Rat) ≤ (r : Rat) := natCast_le_natCast hr1
          have ha_ge : (1 : Rat) ≤ alpha6_rat := by unfold alpha6_rat; grind
          have h1 : (2 : Rat) / (4 * (n : Rat) + 1) ≤ (2 : Rat) / (4 * (n : Rat)) := by
            rw [rat_div_le_iff_le_mul (by grind), Rat.div_def]
            have hc4n := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
            have := rat_mul_le_mul_of_nonneg_right (by grind : 4 * (n : Rat) ≤ 4 * (n : Rat) + 1) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : 0 < 4 * (n : Rat))))
            grind
          have h2 : (2 : Rat) / (4 * (n : Rat)) ≤ (1 : Rat) / 2 * (1 / (n : Rat)) := by
            have h24 : (2 : Rat) * (4 : Rat)⁻¹ = (1 : Rat) * (2 : Rat)⁻¹ := by
              have c2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
              have c4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
              grind
            have hc4 := Rat.mul_inv_cancel (4 : Rat) (by grind)
            have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
            have hc4n := Rat.mul_inv_cancel (4 * (n : Rat)) (by grind)
            have hinv : (4 * (n : Rat))⁻¹ = (4 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
            have heq : (2 : Rat) / (4 * (n : Rat)) = (1 : Rat) / 2 * (1 / (n : Rat)) := by
              simp only [Rat.div_def]; rw [hinv, ← Rat.mul_assoc, h24]; grind
            rw [heq]; exact rat_le_refl _
          have h3 : (1 : Rat) / (n : Rat) ≤ (r : Rat) * h := by
            show (1 : Rat) / (n : Rat) ≤ (r : Rat) * (alpha6_rat / (n : Rat))
            have hmul := rat_mul_le_mul hr1R ha_ge (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) ≤ (r : Rat))
            have := rat_mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
            simp only [Rat.div_def] at this ⊢; grind
          have h4 := Rat.mul_le_mul_of_nonneg_left h3 (by grind : (0 : Rat) ≤ (1 : Rat) / 2)
          grind
        have hlo : -((1 : Rat) / 2 * ((r : Rat) * h)) ≤ rhoN n - 1 := by rw [hsub]; rw [Rat.div_def] at hle_b ⊢; grind
        have hhi : rhoN n - 1 ≤ (1 : Rat) / 2 * ((r : Rat) * h) := by have := rhoN_le_one (n := n) (by omega); have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 2) (by grind : 0 ≤ (r : Rat) * h); grind
        exact rat_sq_le_of_abs_le hlo hhi
      have hm := rat_mul_le_mul hrm_abs hzr (Qi.normSq_nonneg _) (rat_sq_nonneg _)
      grind
    have h15n2_le : (1 : Rat) / (5 * ((n : Rat) * (n : Rat))) ≤ (1 : Rat) / 2 * (((r : Rat) * h) * ((r : Rat) * h)) := by
      have hr1R : (1 : Rat) ≤ (r : Rat) := natCast_le_natCast hr1
      have ha_ge : (1 : Rat) ≤ alpha6_rat := by unfold alpha6_rat; grind
      have h1 : (1 : Rat) / (n : Rat) ≤ (r : Rat) * h := by
        show (1 : Rat) / (n : Rat) ≤ (r : Rat) * (alpha6_rat / (n : Rat))
        have hmul := rat_mul_le_mul hr1R ha_ge (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) ≤ (r : Rat))
        have := rat_mul_le_mul_of_nonneg_right hmul (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
        simp only [Rat.div_def] at this ⊢; grind
      have hsq := rat_mul_le_mul h1 h1 (rat_div_nonneg (by grind) hn_pos) (by grind)
      have h15_12 : (1 : Rat) / 5 ≤ (1 : Rat) / 2 := by grind
      have hmul := rat_mul_le_mul h15_12 hsq (rat_sq_nonneg _) (by grind)
      have hc5 := Rat.mul_inv_cancel (5 : Rat) (by grind)
      have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
      have hcn2 := Rat.mul_inv_cancel ((n : Rat) * (n : Rat)) (by grind)
      have hc5n2 := Rat.mul_inv_cancel (5 * ((n : Rat) * (n : Rat))) (by grind)
      have hinv : (5 * ((n : Rat) * (n : Rat)))⁻¹ = (5 : Rat)⁻¹ * ((n : Rat)⁻¹ * (n : Rat)⁻¹) := by grind
      simp only [Rat.div_def] at hmul ⊢; rw [hinv]; grind
    have h2' : (⟨(rhoN n - 1) - (-lam / (n : Rat)), 0⟩ : Qi).normSq
             ≤ ((1 : Rat) / 2 * (((r : Rat) * h) * ((r : Rat) * h))) * ((1 : Rat) / 2 * (((r : Rat) * h) * ((r : Rat) * h))) :=
      Rat.le_trans h2 (rat_mul_le_mul h15n2_le h15n2_le (rat_div_nonneg (by grind) (Rat.mul_pos (by grind) (Rat.mul_pos hn_pos hn_pos))) (Rat.mul_nonneg (by grind) (rat_sq_nonneg _)))
    have hrh2_nn : 0 ≤ ((r : Rat) * h) * ((r : Rat) * h) := rat_sq_nonneg _
    have hc23 := Qi.normSq_add_le (Rat.mul_nonneg (by grind) hrh2_nn) (Rat.mul_nonneg (by grind) hrh2_nn) h2' h3
    have hc123 := Qi.normSq_add_le hrh2_nn (by have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 2) hrh2_nn; grind) h1' hc23
    have hsum2 : ((r : Rat) * h) * ((r : Rat) * h) + ((1 : Rat) / 2 * (((r : Rat) * h) * ((r : Rat) * h)) + (1 : Rat) / 2 * (((r : Rat) * h) * ((r : Rat) * h)))
               = 2 * (((r : Rat) * h) * ((r : Rat) * h)) := by grind
    rw [hsum2] at hc123; exact hc123
  -- Step 4: Exact identity (wr - 1)*(geomSum wr n - n * I_lam6 r)
  have hlin_aux : (⟨-lam / (n : Rat), (r : Rat) * h⟩ : Qi) * Qi.smul (n : Rat) (I_lam6 r) = Qi.smul e_base_rat (hexPow r) - Qi.one := by
    have hn_ne : (n : Rat) ≠ 0 := by grind
    have heq : (⟨-lam / (n : Rat), (r : Rat) * h⟩ : Qi) * Qi.smul (n : Rat) (I_lam6 r)
             = (⟨-lam, (r : Rat) * alpha6_rat⟩ : Qi) * I_lam6 r :=
      smul_div_n_mul_alg hn_ne
    rw [heq]; exact mul_I_lam6 r
  have hident : (wr - Qi.one) * (Qi.geomSum wr n - Qi.smul (n : Rat) (I_lam6 r))
              = (wr.pow (n + 1) - Qi.smul e_base_rat (hexPow r))
              - ((wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩) * Qi.smul (n : Rat) (I_lam6 r) :=
    Qi.hident_alg (wr - Qi.one) (Qi.geomSum wr n) (Qi.smul (n : Rat) (I_lam6 r))
      (wr.pow (n + 1)) (Qi.smul e_base_rat (hexPow r)) ⟨-lam / (n : Rat), (r : Rat) * h⟩
      (Qi.geomSum_mul wr n) hlin_aux
  -- Step 5: Bound RHS <= (r * 13 / 10^7)^2
  have hterm2 : (((wr - Qi.one) - ⟨-lam / (n : Rat), (r : Rat) * h⟩) * Qi.smul (n : Rat) (I_lam6 r)).normSq
              ≤ ((r : Rat) * ((2 : Rat) / 10000000)) * ((r : Rat) * ((2 : Rat) / 10000000)) := by
    rw [Qi.normSq_mul, Qi.normSq_smul]
    have hIn := I_lam6_normSq_le hr1
    have hprod_le := rat_mul_le_mul hwr_lin (Rat.mul_le_mul_of_nonneg_left hIn (rat_sq_nonneg (n : Rat)))
                       (Rat.mul_nonneg (rat_sq_nonneg (n : Rat)) (Qi.normSq_nonneg _)) (rat_sq_nonneg _)
    have hsq_eq : (2 * (((r : Rat) * h) * ((r : Rat) * h))) * (2 * (((r : Rat) * h) * ((r : Rat) * h))) *
                  (((n : Rat) * (n : Rat)) * ((2 / ((r : Rat) * alpha6_rat)) * (2 / ((r : Rat) * alpha6_rat))))
                = (4 * (r : Rat) * h) * (4 * (r : Rat) * h) :=
      geomSum_sq_cancel_alg (by grind) (by have := alpha6_pos; grind) (by grind)
    rw [hsq_eq] at hprod_le
    have h4h_le : 4 * (r : Rat) * h ≤ (r : Rat) * ((2 : Rat) / 10000000) := by
      have hh_sm : 4 * h ≤ (2 : Rat) / 10000000 := by
        show 4 * (alpha6_rat / (n : Rat)) ≤ (2 : Rat) / 10000000
        have h1 : 4 * (alpha6_rat / (n : Rat)) = (4 * alpha6_rat) / (n : Rat) := by rw [Rat.div_def, Rat.div_def]; grind
        rw [h1, rat_div_le_iff_le_mul hn_pos]
        have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
        have h3 : (8 : Rat) ≤ ((2 : Rat) / 10000000) * (100000000 : Rat) := by grind
        have h4 := Rat.mul_le_mul_of_nonneg_left hnR h2e7_nn
        have := alpha6_le_two; grind
      have := Rat.mul_le_mul_of_nonneg_left hh_sm (by grind : 0 ≤ (r : Rat)); grind
    have h4rh_nn : 0 ≤ 4 * (r : Rat) * h := by have := Rat.mul_nonneg (by grind : 0 ≤ (r : Rat)) (by grind : 0 ≤ h); grind
    exact Rat.le_trans hprod_le (rat_mul_le_mul h4h_le h4h_le h4rh_nn (Rat.mul_nonneg (by grind) h2e7_nn))
  have hrhs_le := Qi.normSq_sub_le (Rat.mul_nonneg (by grind) h11_nn) (Rat.mul_nonneg (by grind) h2e7_nn) hwr_n1 hterm2
  have hrhs_eq : (r : Rat) * ((11 : Rat) / 10000000) + (r : Rat) * ((2 : Rat) / 10000000) = (r : Rat) * ((13 : Rat) / 10000000) := by
    have : (11 : Rat) / 10000000 + (2 : Rat) / 10000000 = (13 : Rat) / 10000000 := by grind
    grind
  rw [hrhs_eq] at hrhs_le
  rw [← hident] at hrhs_le
  exact geomSum_step67_close hn hr1 hrh_le hwr_lin hrhs_le

-- === Compact Zero-SymPy Discrete-Derivative + Interval-Box Envelope Proof: rho^m * funcE(z^m) <= 1 ===

def funcE_deriv_list : Nat → List Int → List Int → List Int × List Int
  | _, [], _ => ([], [])
  | _, _, [] => ([], [])
  | k, a :: as, b :: bs =>
    let (us, vs) := funcE_deriv_list (k + 1) as bs
    ((500000 * a - Int.ofNat k * 1047197 * b) :: us, (500000 * b + Int.ofNat k * 1047197 * a) :: vs)

def funcE_deriv (z : Qi) : Rat :=
  let a1 := (aE_list.getD 0 0 : Rat) / (D_E_int : Rat)
  let a2 := (aE_list.getD 1 0 : Rat) / (D_E_int : Rat)
  let a3 := (aE_list.getD 2 0 : Rat) / (D_E_int : Rat)
  let a4 := (aE_list.getD 3 0 : Rat) / (D_E_int : Rat)
  let b1 := (bE_list.getD 0 0 : Rat) / (D_E_int : Rat)
  let b2 := (bE_list.getD 1 0 : Rat) / (D_E_int : Rat)
  let b3 := (bE_list.getD 2 0 : Rat) / (D_E_int : Rat)
  let b4 := (bE_list.getD 3 0 : Rat) / (D_E_int : Rat)
  1 * (b1 * (z.pow 1).re - a1 * (z.pow 1).im) +
  2 * (b2 * (z.pow 2).re - a2 * (z.pow 2).im) +
  3 * (b3 * (z.pow 3).re - a3 * (z.pow 3).im) +
  4 * (b4 * (z.pow 4).re - a4 * (z.pow 4).im)

theorem cert_env_deriv :
    let (uH, vH) := funcE_deriv_list 1 aE_list bE_list
    checkTrigArcGen D_H_int 4 7 (-8) D_pq_env_int (B_up_int * 10000 + 500000 * e0_E_int) P_env_list Q_env_list uH vH = true := by decide

theorem funcE_explicit (z : Qi) :
    funcE z =
      (e0_E_int : Rat) / (D_E_int : Rat) +
      ((aE_list.getD 0 0 : Rat) / (D_E_int : Rat)) * (z.pow 1).re + ((bE_list.getD 0 0 : Rat) / (D_E_int : Rat)) * (z.pow 1).im +
      ((aE_list.getD 1 0 : Rat) / (D_E_int : Rat)) * (z.pow 2).re + ((bE_list.getD 1 0 : Rat) / (D_E_int : Rat)) * (z.pow 2).im +
      ((aE_list.getD 2 0 : Rat) / (D_E_int : Rat)) * (z.pow 3).re + ((bE_list.getD 2 0 : Rat) / (D_E_int : Rat)) * (z.pow 3).im +
      ((aE_list.getD 3 0 : Rat) / (D_E_int : Rat)) * (z.pow 4).re + ((bE_list.getD 3 0 : Rat) / (D_E_int : Rat)) * (z.pow 4).im := by
  unfold funcE aE_list bE_list D_E_int
  simp only [funcTrigInt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, Rat.div_def]
  grind

theorem funcE_deriv_bound {z : Qi} (hz : z.normSq = 1) (hd : 0 ≤ 8 * z.re + 14 * z.im - 8) :
    alpha6_rat * funcE_deriv z - ((1 : Rat) / 2) * funcE z ≤ (B_up_int : Rat) / (D_wm_int : Rat) := by
  have hd' : 0 ≤ 2 * ((4 : Int) : Rat) * z.re + 2 * ((7 : Int) : Rat) * z.im + ((-8 : Int) : Rat) := by
    have h4 : ((4 : Int) : Rat) = 4 := rfl
    have h7 : ((7 : Int) : Rat) = 7 := rfl
    have hm8 : ((-8 : Int) : Rat) = -8 := rfl
    rw [h4, h7, hm8]; grind
  have hnn := trigArcGen_nonneg cert_env_deriv hz hd'
  rw [funcE_explicit z]
  simp only [funcE_deriv, aE_list, bE_list, funcTrigInt, D_H_int, D_E_int, D_wm_int, alpha6_rat,
             List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hnn ⊢
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hnn
  have h1c : ((Int.ofNat 1 : Int) : Rat) = 1 := rfl
  have h2c : ((Int.ofNat (1 + 1) : Int) : Rat) = 2 := rfl
  have h3c : ((Int.ofNat (1 + 1 + 1) : Int) : Rat) = 3 := rfl
  have h4c : ((Int.ofNat (1 + 1 + 1 + 1) : Int) : Rat) = 4 := rfl
  have h10k : ((10000 : Int) : Rat) = 10000 := rfl
  have h500k : ((500000 : Int) : Rat) = 500000 := rfl
  have h104 : ((1047197 : Int) : Rat) = 1047197 := rfl
  have h1M : ((1000000 : Int) : Rat) = 1000000 := rfl
  have h10B : ((10000000000 : Int) : Rat) = 10000000000 := rfl
  rw [h1c, h2c, h3c, h4c, h10k, h500k, h104, h10B] at hnn
  rw [h10k, h1M]
  exact funcE_deriv_alg hnn

theorem funcE_abs_le_6 {z : Qi} (hz : z.normSq = 1) : -6 ≤ funcE z ∧ funcE z ≤ 6 := by
  rw [funcE_explicit z]
  have hb1 := unit_pow_abs_le hz 1
  have hb2 := unit_pow_abs_le hz 2
  have hb3 := unit_pow_abs_le hz 3
  have hb4 := unit_pow_abs_le hz 4
  have ha0 := int_mul_unit_le (aE_list.getD 0 0) hb1.1.1 hb1.1.2
  have hb0 := int_mul_unit_le (bE_list.getD 0 0) hb1.2.1 hb1.2.2
  have ha1 := int_mul_unit_le (aE_list.getD 1 0) hb2.1.1 hb2.1.2
  have hb1' := int_mul_unit_le (bE_list.getD 1 0) hb2.2.1 hb2.2.2
  have ha2 := int_mul_unit_le (aE_list.getD 2 0) hb3.1.1 hb3.1.2
  have hb2' := int_mul_unit_le (bE_list.getD 2 0) hb3.2.1 hb3.2.2
  have ha3 := int_mul_unit_le (aE_list.getD 3 0) hb4.1.1 hb4.1.2
  have hb3' := int_mul_unit_le (bE_list.getD 3 0) hb4.2.1 hb4.2.2
  have ha0n := int_mul_unit_le (-(aE_list.getD 0 0)) hb1.1.1 hb1.1.2
  have hb0n := int_mul_unit_le (-(bE_list.getD 0 0)) hb1.2.1 hb1.2.2
  have ha1n := int_mul_unit_le (-(aE_list.getD 1 0)) hb2.1.1 hb2.1.2
  have hb1n := int_mul_unit_le (-(bE_list.getD 1 0)) hb2.2.1 hb2.2.2
  have ha2n := int_mul_unit_le (-(aE_list.getD 2 0)) hb3.1.1 hb3.1.2
  have hb2n := int_mul_unit_le (-(bE_list.getD 2 0)) hb3.2.1 hb3.2.2
  have ha3n := int_mul_unit_le (-(aE_list.getD 3 0)) hb4.1.1 hb4.1.2
  have hb3n := int_mul_unit_le (-(bE_list.getD 3 0)) hb4.2.1 hb4.2.2
  have hsum_le : ((Int.ofNat e0_E_int.natAbs + Int.ofNat (aE_list.getD 0 0).natAbs + Int.ofNat (bE_list.getD 0 0).natAbs
                 + Int.ofNat (aE_list.getD 1 0).natAbs + Int.ofNat (bE_list.getD 1 0).natAbs
                 + Int.ofNat (aE_list.getD 2 0).natAbs + Int.ofNat (bE_list.getD 2 0).natAbs
                 + Int.ofNat (aE_list.getD 3 0).natAbs + Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat) / (D_E_int : Rat) ≤ 6 := by
    unfold e0_E_int aE_list bE_list D_E_int; simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; grind
  have he0_bd : -((Int.ofNat e0_E_int.natAbs : Int) : Rat) ≤ (e0_E_int : Rat) ∧ (e0_E_int : Rat) ≤ ((Int.ofNat e0_E_int.natAbs : Int) : Rat) := by
    unfold e0_E_int; grind
  simp only [Int.natAbs_neg, Rat.intCast_neg] at ha0n hb0n ha1n hb1n ha2n hb2n ha3n hb3n
  have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hinv_nn : (0 : Rat) ≤ (D_E_int : Rat)⁻¹ := by have := Rat.inv_pos.mpr hDpos; grind
  simp only [Rat.intCast_add, Rat.div_def] at hsum_le ⊢
  have h1 := rat_mul_le_mul_of_nonneg_right (by grind : (e0_E_int : Rat) + (aE_list.getD 0 0 : Rat) * (z.pow 1).re + (bE_list.getD 0 0 : Rat) * (z.pow 1).im + (aE_list.getD 1 0 : Rat) * (z.pow 2).re + (bE_list.getD 1 0 : Rat) * (z.pow 2).im + (aE_list.getD 2 0 : Rat) * (z.pow 3).re + (bE_list.getD 2 0 : Rat) * (z.pow 3).im + (aE_list.getD 3 0 : Rat) * (z.pow 4).re + (bE_list.getD 3 0 : Rat) * (z.pow 4).im ≤ ((Int.ofNat e0_E_int.natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 3 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat)) hinv_nn
  have h2 := rat_mul_le_mul_of_nonneg_right (by grind : -(((Int.ofNat e0_E_int.natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (aE_list.getD 3 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat)) ≤ (e0_E_int : Rat) + (aE_list.getD 0 0 : Rat) * (z.pow 1).re + (bE_list.getD 0 0 : Rat) * (z.pow 1).im + (aE_list.getD 1 0 : Rat) * (z.pow 2).re + (bE_list.getD 1 0 : Rat) * (z.pow 2).im + (aE_list.getD 2 0 : Rat) * (z.pow 3).re + (bE_list.getD 2 0 : Rat) * (z.pow 3).im + (aE_list.getD 3 0 : Rat) * (z.pow 4).re + (bE_list.getD 3 0 : Rat) * (z.pow 4).im) hinv_nn
  grind

theorem funcE_deriv_abs_le_4 {z : Qi} (hz : z.normSq = 1) : -4 ≤ funcE_deriv z ∧ funcE_deriv z ≤ 4 := by
  unfold funcE_deriv
  have hb1 := unit_pow_abs_le hz 1
  have hb2 := unit_pow_abs_le hz 2
  have hb3 := unit_pow_abs_le hz 3
  have hb4 := unit_pow_abs_le hz 4
  have ha0 := int_mul_unit_le (aE_list.getD 0 0) hb1.2.1 hb1.2.2
  have hb0 := int_mul_unit_le (bE_list.getD 0 0) hb1.1.1 hb1.1.2
  have ha1 := int_mul_unit_le (aE_list.getD 1 0) hb2.2.1 hb2.2.2
  have hb1' := int_mul_unit_le (bE_list.getD 1 0) hb2.1.1 hb2.1.2
  have ha2 := int_mul_unit_le (aE_list.getD 2 0) hb3.2.1 hb3.2.2
  have hb2' := int_mul_unit_le (bE_list.getD 2 0) hb3.1.1 hb3.1.2
  have ha3 := int_mul_unit_le (aE_list.getD 3 0) hb4.2.1 hb4.2.2
  have hb3' := int_mul_unit_le (bE_list.getD 3 0) hb4.1.1 hb4.1.2
  have ha0n := int_mul_unit_le (-(aE_list.getD 0 0)) hb1.2.1 hb1.2.2
  have hb0n := int_mul_unit_le (-(bE_list.getD 0 0)) hb1.1.1 hb1.1.2
  have ha1n := int_mul_unit_le (-(aE_list.getD 1 0)) hb2.2.1 hb2.2.2
  have hb1n := int_mul_unit_le (-(bE_list.getD 1 0)) hb2.1.1 hb2.1.2
  have ha2n := int_mul_unit_le (-(aE_list.getD 2 0)) hb3.2.1 hb3.2.2
  have hb2n := int_mul_unit_le (-(bE_list.getD 2 0)) hb3.1.1 hb3.1.2
  have ha3n := int_mul_unit_le (-(aE_list.getD 3 0)) hb4.2.1 hb4.2.2
  have hb3n := int_mul_unit_le (-(bE_list.getD 3 0)) hb4.1.1 hb4.1.2
  have hsum_le : ((1 * (Int.ofNat (aE_list.getD 0 0).natAbs + Int.ofNat (bE_list.getD 0 0).natAbs)
                 + 2 * (Int.ofNat (aE_list.getD 1 0).natAbs + Int.ofNat (bE_list.getD 1 0).natAbs)
                 + 3 * (Int.ofNat (aE_list.getD 2 0).natAbs + Int.ofNat (bE_list.getD 2 0).natAbs)
                 + 4 * (Int.ofNat (aE_list.getD 3 0).natAbs + Int.ofNat (bE_list.getD 3 0).natAbs) : Int) : Rat) / (D_E_int : Rat) ≤ 4 := by
    unfold aE_list bE_list D_E_int; simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; grind
  simp only [Int.natAbs_neg, Rat.intCast_neg] at ha0n hb0n ha1n hb1n ha2n hb2n ha3n hb3n
  have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hinv_nn : (0 : Rat) ≤ (D_E_int : Rat)⁻¹ := by have := Rat.inv_pos.mpr hDpos; grind
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def] at hsum_le ⊢
  have h1c : ((1 : Int) : Rat) = 1 := rfl; have h2c : ((2 : Int) : Rat) = 2 := rfl; have h3c : ((3 : Int) : Rat) = 3 := rfl; have h4c : ((4 : Int) : Rat) = 4 := rfl
  rw [h1c, h2c, h3c, h4c] at hsum_le
  have h1 := rat_mul_le_mul_of_nonneg_right (by grind : 1 * ((bE_list.getD 0 0 : Rat) * (z.pow 1).re - (aE_list.getD 0 0 : Rat) * (z.pow 1).im) + 2 * ((bE_list.getD 1 0 : Rat) * (z.pow 2).re - (aE_list.getD 1 0 : Rat) * (z.pow 2).im) + 3 * ((bE_list.getD 2 0 : Rat) * (z.pow 3).re - (aE_list.getD 2 0 : Rat) * (z.pow 3).im) + 4 * ((bE_list.getD 3 0 : Rat) * (z.pow 4).re - (aE_list.getD 3 0 : Rat) * (z.pow 4).im) ≤ 1 * (((Int.ofNat (aE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 0 0).natAbs : Int) : Rat)) + 2 * (((Int.ofNat (aE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 1 0).natAbs : Int) : Rat)) + 3 * (((Int.ofNat (aE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 2 0).natAbs : Int) : Rat)) + 4 * (((Int.ofNat (aE_list.getD 3 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat))) hinv_nn
  have h2 := rat_mul_le_mul_of_nonneg_right (by grind : -(1 * (((Int.ofNat (aE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 0 0).natAbs : Int) : Rat)) + 2 * (((Int.ofNat (aE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 1 0).natAbs : Int) : Rat)) + 3 * (((Int.ofNat (aE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 2 0).natAbs : Int) : Rat)) + 4 * (((Int.ofNat (aE_list.getD 3 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat))) ≤ 1 * ((bE_list.getD 0 0 : Rat) * (z.pow 1).re - (aE_list.getD 0 0 : Rat) * (z.pow 1).im) + 2 * ((bE_list.getD 1 0 : Rat) * (z.pow 2).re - (aE_list.getD 1 0 : Rat) * (z.pow 2).im) + 3 * ((bE_list.getD 2 0 : Rat) * (z.pow 3).re - (aE_list.getD 2 0 : Rat) * (z.pow 3).im) + 4 * ((bE_list.getD 3 0 : Rat) * (z.pow 4).re - (aE_list.getD 3 0 : Rat) * (z.pow 4).im)) hinv_nn
  grind

theorem env_one_step {n : Nat} (hn : 100000000 ≤ n) {m : Nat} (hm : m < 2 * n) :
    ratPow (rhoN n) (m + 1) * funcE ((zetaN n).pow (m + 1)) - ratPow (rhoN n) m * funcE ((zetaN n).pow m)
      ≤ ((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat) := by
  let z := (zetaN n).pow m
  let h := alpha6_rat / (n : Rat)
  have hz : z.normSq = 1 := Qi.normSq_pow_one (zetaN_normSq n) m
  have hn1M : 1000000 ≤ n := by omega
  have hd_arc : 0 ≤ 8 * z.re + 14 * z.im - 8 := zetaN_pow_arc6_weight hn1M (by omega)
  have hderiv := funcE_deriv_bound hz hd_arc
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hh0 : 0 ≤ h := rat_div_nonneg alpha6_nonneg hn_pos
  have hk_step : ∀ k : Nat, k ≤ 4 →
      let d := ((zetaN n * z).pow k - z.pow k) - Qi.smul ((k : Rat) * h) (Qi.I * z.pow k)
      d.normSq ≤ (((k : Rat) * (k : Rat)) * (h * h)) * (((k : Rat) * (k : Rat)) * (h * h)) := by
    intro k _ d
    have hpow : (zetaN n * z).pow k = (zetaN n).pow k * z.pow k := by
      have hcomm : ∀ a b : Qi, ∀ j : Nat, (a * b).pow j = a.pow j * b.pow j := by
        intro a b j; induction j with
        | zero => simp [Qi.pow, Qi.one_mul]
        | succ j ih => rw [Qi.pow_succ, Qi.pow_succ, Qi.pow_succ, ih]; apply Qi.ext <;> simp only [Qi.mul_re, Qi.mul_im] <;> grind
      exact hcomm (zetaN n) z k
    have hfac : d = (((zetaN n).pow k - Qi.one) - ⟨0, (k : Rat) * h⟩) * z.pow k := by
      unfold d; rw [hpow]; exact Qi.pow_step_fac_alg ((zetaN n).pow k) (z.pow k) ((k : Rat) * h)
    rw [hfac, Qi.normSq_mul, Qi.normSq_pow_one hz k]
    have hlin := zetaN_pow_linear_err hn1M k
    grind
  have hre_im_bd : ∀ k : Nat, k ≤ 4 →
      let dr := ((zetaN n * z).pow k).re - (z.pow k).re + (k : Rat) * h * (z.pow k).im
      let di := ((zetaN n * z).pow k).im - (z.pow k).im - (k : Rat) * h * (z.pow k).re
      (-(((k : Rat) * (k : Rat)) * (h * h)) ≤ dr ∧ dr ≤ ((k : Rat) * (k : Rat)) * (h * h)) ∧
      (-(((k : Rat) * (k : Rat)) * (h * h)) ≤ di ∧ di ≤ ((k : Rat) * (k : Rat)) * (h * h)) := by
    intro k hk
    have h1 := hk_step k hk
    have hnn : 0 ≤ ((k : Rat) * (k : Rat)) * (h * h) := Rat.mul_nonneg (rat_sq_nonneg _) (rat_sq_nonneg _)
    unfold Qi.normSq Qi.smul Qi.I at h1
    simp only [Qi.sub_re, Qi.sub_im, Qi.mul_re, Qi.mul_im] at h1
    have hsq_re : (((zetaN n * z).pow k).re - (z.pow k).re + (k : Rat) * h * (z.pow k).im) *
                  (((zetaN n * z).pow k).re - (z.pow k).re + (k : Rat) * h * (z.pow k).im)
                ≤ (((k : Rat) * (k : Rat)) * (h * h)) * (((k : Rat) * (k : Rat)) * (h * h)) := by
      have := rat_sq_nonneg (((zetaN n * z).pow k).im - (z.pow k).im - (k : Rat) * h * (z.pow k).re); grind
    have hsq_im : (((zetaN n * z).pow k).im - (z.pow k).im - (k : Rat) * h * (z.pow k).re) *
                  (((zetaN n * z).pow k).im - (z.pow k).im - (k : Rat) * h * (z.pow k).re)
                ≤ (((k : Rat) * (k : Rat)) * (h * h)) * (((k : Rat) * (k : Rat)) * (h * h)) := by
      have := rat_sq_nonneg (((zetaN n * z).pow k).re - (z.pow k).re + (k : Rat) * h * (z.pow k).im); grind
    exact ⟨rat_abs_le_of_sq_le hnn hsq_re, rat_abs_le_of_sq_le hnn hsq_im⟩
  have hE_diff : funcE (zetaN n * z) - funcE z - h * funcE_deriv z ≤ 6 * (h * h) := by
    have hb1 := hre_im_bd 1 (by omega)
    have hb2 := hre_im_bd 2 (by omega)
    have hb3 := hre_im_bd 3 (by omega)
    have hb4 := hre_im_bd 4 (by omega)
    rw [funcE_explicit (zetaN n * z), funcE_explicit z]
    unfold funcE_deriv
    have hcoeff_bd : ((1 * (Int.ofNat (aE_list.getD 0 0).natAbs + Int.ofNat (bE_list.getD 0 0).natAbs)
                    + 4 * (Int.ofNat (aE_list.getD 1 0).natAbs + Int.ofNat (bE_list.getD 1 0).natAbs)
                    + 9 * (Int.ofNat (aE_list.getD 2 0).natAbs + Int.ofNat (bE_list.getD 2 0).natAbs)
                    + 16 * (Int.ofNat (aE_list.getD 3 0).natAbs + Int.ofNat (bE_list.getD 3 0).natAbs) : Int) : Rat) / (D_E_int : Rat) ≤ 6 := by
      unfold aE_list bE_list D_E_int; simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; grind
    have hmul_ab : ∀ (c : Int) (x B : Rat), 0 ≤ B → -B ≤ x → x ≤ B → (c : Rat) * x ≤ ((Int.ofNat c.natAbs : Int) : Rat) * B := by
      intro c x B hB hx1 hx2
      have habs : -(Int.ofNat c.natAbs : Int) ≤ c ∧ c ≤ (Int.ofNat c.natAbs : Int) := by
        cases c with | ofNat k => simp [Int.natAbs] | negSucc k => simp [Int.natAbs]; omega
      have hR1 : -((Int.ofNat c.natAbs : Int) : Rat) ≤ (c : Rat) := by have := Rat.intCast_le_intCast.mpr habs.1; rw [Rat.intCast_neg] at this; exact this
      have hR2 : (c : Rat) ≤ ((Int.ofNat c.natAbs : Int) : Rat) := Rat.intCast_le_intCast.mpr habs.2
      have hnn : (0 : Rat) ≤ ((Int.ofNat c.natAbs : Int) : Rat) := intCast_nonneg (Int.natCast_nonneg _)
      exact rat_le_of_sq_le (Rat.mul_nonneg hnn hB) (by
        have := rat_mul_le_mul (rat_sq_le_of_abs_le hR1 hR2) (rat_sq_le_of_abs_le hx1 hx2) (rat_sq_nonneg x) (Rat.mul_nonneg hnn hnn); grind)
    have hh2_nn : 0 ≤ h * h := rat_sq_nonneg h
    have h1r := hmul_ab (aE_list.getD 0 0) _ _ (by grind) hb1.1.1 hb1.1.2
    have h1i := hmul_ab (bE_list.getD 0 0) _ _ (by grind) hb1.2.1 hb1.2.2
    have h2r := hmul_ab (aE_list.getD 1 0) _ _ (by grind) hb2.1.1 hb2.1.2
    have h2i := hmul_ab (bE_list.getD 1 0) _ _ (by grind) hb2.2.1 hb2.2.2
    have h3r := hmul_ab (aE_list.getD 2 0) _ _ (by grind) hb3.1.1 hb3.1.2
    have h3i := hmul_ab (bE_list.getD 2 0) _ _ (by grind) hb3.2.1 hb3.2.2
    have h4r := hmul_ab (aE_list.getD 3 0) _ _ (by grind) hb4.1.1 hb4.1.2
    have h4i := hmul_ab (bE_list.getD 3 0) _ _ (by grind) hb4.2.1 hb4.2.2
    have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
    have hinv_nn : (0 : Rat) ≤ (D_E_int : Rat)⁻¹ := by have := Rat.inv_pos.mpr hDpos; grind
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def] at hcoeff_bd ⊢
    have h1c : ((1 : Int) : Rat) = 1 := rfl; have h4c : ((4 : Int) : Rat) = 4 := rfl; have h9c : ((9 : Int) : Rat) = 9 := rfl; have h16c : ((16 : Int) : Rat) = 16 := rfl
    rw [h1c, h4c, h9c, h16c] at hcoeff_bd
    have h1nat : ((1 : Nat) : Rat) = 1 := rfl; have h2nat : ((2 : Nat) : Rat) = 2 := rfl; have h3nat : ((3 : Nat) : Rat) = 3 := rfl; have h4nat : ((4 : Nat) : Rat) = 4 := rfl
    rw [h1nat] at h1r h1i; rw [h2nat] at h2r h2i; rw [h3nat] at h3r h3i; rw [h4nat] at h4r h4i
    have htot := rat_mul_le_mul_of_nonneg_right (by grind :
      (aE_list.getD 0 0 : Rat) * (((zetaN n * z).pow 1).re - (z.pow 1).re + 1 * h * (z.pow 1).im) +
      (bE_list.getD 0 0 : Rat) * (((zetaN n * z).pow 1).im - (z.pow 1).im - 1 * h * (z.pow 1).re) +
      (aE_list.getD 1 0 : Rat) * (((zetaN n * z).pow 2).re - (z.pow 2).re + 2 * h * (z.pow 2).im) +
      (bE_list.getD 1 0 : Rat) * (((zetaN n * z).pow 2).im - (z.pow 2).im - 2 * h * (z.pow 2).re) +
      (aE_list.getD 2 0 : Rat) * (((zetaN n * z).pow 3).re - (z.pow 3).re + 3 * h * (z.pow 3).im) +
      (bE_list.getD 2 0 : Rat) * (((zetaN n * z).pow 3).im - (z.pow 3).im - 3 * h * (z.pow 3).re) +
      (aE_list.getD 3 0 : Rat) * (((zetaN n * z).pow 4).re - (z.pow 4).re + 4 * h * (z.pow 4).im) +
      (bE_list.getD 3 0 : Rat) * (((zetaN n * z).pow 4).im - (z.pow 4).im - 4 * h * (z.pow 4).re) ≤
      (1 * (((Int.ofNat (aE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 0 0).natAbs : Int) : Rat)) +
       4 * (((Int.ofNat (aE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 1 0).natAbs : Int) : Rat)) +
       9 * (((Int.ofNat (aE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 2 0).natAbs : Int) : Rat)) +
       16 * (((Int.ofNat (aE_list.getD 3 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat))) * (h * h)) hinv_nn
    have hmul6 := rat_mul_le_mul_of_nonneg_right hcoeff_bd hh2_nn
    grind
  have hE_bd := funcE_abs_le_6 hz
  have hdE_bd := funcE_deriv_abs_le_4 hz
  have hrho_nn : 0 ≤ rhoN n := rhoN_nonneg (by omega)
  have hrho_le1 : rhoN n ≤ 1 := rhoN_le_one (by omega)
  have hrho_diff : (rhoN n - 1) + ((1 : Rat) / 2) / (n : Rat) = (1 : Rat) / (2 * (n : Rat) * (4 * (n : Rat) + 1)) := by
    rw [rhoN_sub_one (n := n) (by omega)]
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
    have hc4np := Rat.mul_inv_cancel (4 * (n : Rat) + 1) (by grind)
    have hcbig := Rat.mul_inv_cancel (2 * (n : Rat) * (4 * (n : Rat) + 1)) (by grind)
    simp only [Rat.div_def]; grind
  have h2n4np_pos : 0 < 2 * (n : Rat) * (4 * (n : Rat) + 1) := Rat.mul_pos (by grind) (by grind)
  have hrm_err_le : (1 : Rat) / (2 * (n : Rat) * (4 * (n : Rat) + 1)) ≤ (1 : Rat) / (100000000 * (n : Rat)) := by
    rw [rat_div_le_iff_le_mul h2n4np_pos, Rat.div_def]
    have hc := Rat.mul_inv_cancel (100000000 * (n : Rat)) (by grind)
    have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
    have h1 : 1 * (100000000 * (n : Rat)) ≤ 2 * (n : Rat) * (4 * (n : Rat) + 1) := by
      have := rat_mul_le_mul_of_nonneg_right hnR (by grind : 0 ≤ (n : Rat)); grind
    have := rat_mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : 0 < 100000000 * (n : Rat))))
    grind
  have hstep_inner : rhoN n * funcE (zetaN n * z) - funcE z ≤ ((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat) := by
    have hdecomp : rhoN n * funcE (zetaN n * z) - funcE z
                 = rhoN n * (funcE (zetaN n * z) - funcE z - h * funcE_deriv z)
                 + (rhoN n - 1) * (h * funcE_deriv z)
                 + ((rhoN n - 1) + ((1 : Rat) / 2) / (n : Rat)) * funcE z
                 + (alpha6_rat * funcE_deriv z - ((1 : Rat) / 2) * funcE z) / (n : Rat) := by
      show _ = _ + _ + _ + (alpha6_rat * funcE_deriv z - ((1 : Rat) / 2) * funcE z) / (n : Rat)
      unfold h; simp only [Rat.div_def]; grind
    rw [hdecomp]
    have ht1 : rhoN n * (funcE (zetaN n * z) - funcE z - h * funcE_deriv z) ≤ 6 * (h * h) := by
      have h1 := Rat.mul_le_mul_of_nonneg_left hE_diff hrho_nn
      have h2 := rat_mul_le_mul_of_nonneg_right hrho_le1 (by have := rat_sq_nonneg h; grind : 0 ≤ 6 * (h * h))
      grind
    have hh2_le : 6 * (h * h) ≤ ((1 : Rat) / 100000) / (n : Rat) := by
      unfold h
      have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
      have ha2 : alpha6_rat * alpha6_rat ≤ 3 := alpha6_sq_le_3
      have h1 : 6 * (alpha6_rat * alpha6_rat) ≤ ((1 : Rat) / 100000) * (n : Rat) := by
        have h18 : (18 : Rat) ≤ ((1 : Rat) / 100000) * (100000000 : Rat) := by grind
        have := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (1 : Rat) / 100000)
        grind
      have hinv2 : 0 ≤ (n : Rat)⁻¹ * (n : Rat)⁻¹ := rat_sq_nonneg _
      have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
      have hmul := rat_mul_le_mul_of_nonneg_right h1 hinv2
      have hL : 6 * (alpha6_rat / (n : Rat) * (alpha6_rat / (n : Rat))) = 6 * (alpha6_rat * alpha6_rat) * ((n : Rat)⁻¹ * (n : Rat)⁻¹) := by
        simp only [Rat.div_def]; grind
      have hR : ((1 : Rat) / 100000) * (n : Rat) * ((n : Rat)⁻¹ * (n : Rat)⁻¹) = ((1 : Rat) / 100000) / (n : Rat) := by
        simp only [Rat.div_def]; grind
      rw [hL, ← hR]; exact hmul
    have ht2 : (rhoN n - 1) * (h * funcE_deriv z) ≤ ((1 : Rat) / 100000) / (n : Rat) := by
      have hsub_le : (2 : Rat) / (4 * (n : Rat) + 1) ≤ (1 : Rat) / 100000000 := by
        rw [rat_div_le_iff_le_mul (by grind)]
        have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
        have h1 : (2 : Rat) ≤ ((1 : Rat) / 100000000) * (4 * 100000000 + 1) := by grind
        have := Rat.mul_le_mul_of_nonneg_left (by grind : 4 * (100000000 : Rat) + 1 ≤ 4 * (n : Rat) + 1) (by grind : (0 : Rat) ≤ (1 : Rat) / 100000000)
        grind
      have hneg_nn : 0 ≤ 1 - rhoN n := by grind
      have hneg_le : 1 - rhoN n ≤ (1 : Rat) / 100000000 := by
        have hsub := rhoN_sub_one (n := n) (by omega)
        rw [Rat.div_def] at hsub hsub_le; grind
      have hhd_ge : -(4 * h) ≤ h * funcE_deriv z := by
        have := Rat.mul_le_mul_of_nonneg_left hdE_bd.1 hh0; grind
      have h1 : (rhoN n - 1) * (h * funcE_deriv z) ≤ (1 - rhoN n) * (4 * h) := by
        have := Rat.mul_le_mul_of_nonneg_left (by grind : -(h * funcE_deriv z) ≤ 4 * h) hneg_nn; grind
      have h2 : (1 - rhoN n) * (4 * h) ≤ ((1 : Rat) / 100000000) * (8 / (n : Rat)) := by
        have h4h : 4 * h ≤ 8 / (n : Rat) := by
          unfold h; have := alpha6_le_two; rw [Rat.div_def, Rat.div_def]
          have := rat_mul_le_mul_of_nonneg_right (by grind : 4 * alpha6_rat ≤ 8) (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos)); grind
        exact rat_mul_le_mul hneg_le h4h (by grind) (by grind)
      have h3 : ((1 : Rat) / 100000000) * (8 / (n : Rat)) ≤ ((1 : Rat) / 100000) / (n : Rat) := by
        have hconst : ((1 : Rat) / 100000000) * 8 ≤ (1 : Rat) / 100000 := by grind
        have := rat_mul_le_mul_of_nonneg_right hconst (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
        simp only [Rat.div_def] at this ⊢; grind
      grind
    have ht3 : ((rhoN n - 1) + ((1 : Rat) / 2) / (n : Rat)) * funcE z ≤ ((1 : Rat) / 100000) / (n : Rat) := by
      rw [hrho_diff]
      have hpos := rat_div_nonneg (by grind : (0 : Rat) ≤ 1) h2n4np_pos
      have h1 := Rat.mul_le_mul_of_nonneg_left hE_bd.2 hpos
      have h2 := rat_mul_le_mul_of_nonneg_right hrm_err_le (by grind : (0 : Rat) ≤ 6)
      have h3 : (1 : Rat) / (100000000 * (n : Rat)) * 6 ≤ ((1 : Rat) / 100000) / (n : Rat) := by
        have hconst : ((1 : Rat) / 100000000) * 6 ≤ (1 : Rat) / 100000 := by grind
        have hc := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
        have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
        have hcb := Rat.mul_inv_cancel (100000000 * (n : Rat)) (by grind)
        have hinv : (100000000 * (n : Rat))⁻¹ = (100000000 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
        have := rat_mul_le_mul_of_nonneg_right hconst (Rat.le_of_lt (Rat.inv_pos.mpr hn_pos))
        simp only [Rat.div_def] at this ⊢; rw [hinv]; grind
      grind
    have ht4 : (alpha6_rat * funcE_deriv z - ((1 : Rat) / 2) * funcE z) / (n : Rat) ≤ ((B_up_int : Rat) / (D_wm_int : Rat)) / (n : Rat) :=
      rat_div_le_div_of_pos hderiv hn_pos
    have hsum_eps : (1 : Rat) / 100000 + (1 : Rat) / 100000 + (1 : Rat) / 100000 ≤ (1 : Rat) / 10000 := by grind
    have hsum_n := rat_div_le_div_of_pos hsum_eps hn_pos
    simp only [Rat.div_def] at hsum_n ht1 hh2_le ht2 ht3 ht4 ⊢; grind
  have hRHS_nn : 0 ≤ ((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat) := by
    have hB_nn : (0 : Rat) ≤ (B_up_int : Rat) / (D_wm_int : Rat) := rat_frac_nonneg (by decide) (by decide)
    have h1_nn : (0 : Rat) ≤ (1 : Rat) / 10000 := by grind
    exact rat_div_nonneg (by grind) hn_pos
  have hrm_nn := ratPow_nonneg hrho_nn m
  have hrm_le1 := ratPow_le_one hrho_nn hrho_le1 m
  have h1 : ratPow (rhoN n) m * (rhoN n * funcE (zetaN n * z) - funcE z) ≤ ratPow (rhoN n) m * (((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat)) :=
    Rat.mul_le_mul_of_nonneg_left hstep_inner hrm_nn
  have h2 : ratPow (rhoN n) m * (((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat)) ≤ ((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat) := by
    have := rat_mul_le_mul_of_nonneg_right hrm_le1 hRHS_nn; grind
  have hpow_z : (zetaN n).pow (m + 1) = zetaN n * z := Qi.pow_succ (zetaN n) m
  rw [ratPow_succ, hpow_z]; grind

theorem env_d_steps {n : Nat} (hn : 100000000 ≤ n) (m0 : Nat) :
    ∀ d : Nat, m0 + d ≤ 2 * n →
      ratPow (rhoN n) (m0 + d) * funcE ((zetaN n).pow (m0 + d))
      ≤ ratPow (rhoN n) m0 * funcE ((zetaN n).pow m0)
        + (d : Rat) * (((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat))
  | 0, _ => by have h0c : ((0 : Nat) : Rat) = 0 := rfl; rw [Nat.add_zero, h0c]; grind
  | d + 1, hd => by
    have ih := env_d_steps hn m0 d (by omega)
    have hst := env_one_step hn (m := m0 + d) (by omega)
    have heq : m0 + (d + 1) = (m0 + d) + 1 := by omega
    rw [heq, natCast_succ_rat]; grind

-- Interval box arithmetic over D_box = 10^6 for the 2*K_grid anchor points!
def D_box_int : Int := 1000000

def boxAdd (a b : Int × Int) : Int × Int := (a.1 + b.1, a.2 + b.2)
def boxSub (a b : Int × Int) : Int × Int := (a.1 - b.2, a.2 - b.1)

def boxMul (a b : Int × Int) : Int × Int :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  let lo := min p1 (min p2 (min p3 p4))
  let hi := max p1 (max p2 (max p3 p4))
  (lo.ediv D_box_int, (hi + D_box_int - 1).ediv D_box_int)

def boxScaleE (c : Int) (a : Int × Int) : Int × Int :=
  let p1 := c * a.1
  let p2 := c * a.2
  let lo := min p1 p2
  let hi := max p1 p2
  (lo.ediv D_E_int, (hi + D_E_int - 1).ediv D_E_int)

def boxQiMul (x y : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (boxSub (boxMul x.1 y.1) (boxMul x.2 y.2), boxAdd (boxMul x.1 y.2) (boxMul x.2 y.1))

def inBox (b : Int × Int) (x : Rat) : Prop :=
  (b.1 : Rat) / (D_box_int : Rat) ≤ x ∧ x ≤ (b.2 : Rat) / (D_box_int : Rat)

def inQiBox (b : (Int × Int) × (Int × Int)) (z : Qi) : Prop :=
  inBox b.1 z.re ∧ inBox b.2 z.im

theorem boxAdd_sound {a b : Int × Int} {x y : Rat} (hx : inBox a x) (hy : inBox b y) :
    inBox (boxAdd a b) (x + y) := by
  unfold inBox boxAdd at *; simp only [Rat.intCast_add, Rat.div_def] at *; grind

theorem boxSub_sound {a b : Int × Int} {x y : Rat} (hx : inBox a x) (hy : inBox b y) :
    inBox (boxSub a b) (x - y) := by
  unfold inBox boxSub at *; simp only [Rat.intCast_sub, Rat.div_def] at *; grind

theorem rat_mul_box_corners {a1 a2 b1 b2 x y : Rat}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (a1 * b1) (min (a1 * b2) (min (a2 * b1) (a2 * b2))) ≤ x * y ∧
    x * y ≤ max (a1 * b1) (max (a1 * b2) (max (a2 * b1) (a2 * b2))) := by
  let m := min (a1 * b1) (min (a1 * b2) (min (a2 * b1) (a2 * b2)))
  let M := max (a1 * b1) (max (a1 * b2) (max (a2 * b1) (a2 * b2)))
  have hm1 : m ≤ a1 * b1 := rat_min_le_left _ _
  have hm2 : m ≤ a1 * b2 := Rat.le_trans (rat_min_le_right _ _) (rat_min_le_left _ _)
  have hm3 : m ≤ a2 * b1 := Rat.le_trans (rat_min_le_right _ _) (Rat.le_trans (rat_min_le_right _ _) (rat_min_le_left _ _))
  have hm4 : m ≤ a2 * b2 := Rat.le_trans (rat_min_le_right _ _) (Rat.le_trans (rat_min_le_right _ _) (rat_min_le_right _ _))
  have hM1 : a1 * b1 ≤ M := rat_le_max_left _ _
  have hM2 : a1 * b2 ≤ M := Rat.le_trans (rat_le_max_left _ _) (rat_le_max_right _ _)
  have hM3 : a2 * b1 ≤ M := Rat.le_trans (rat_le_max_left _ _) (Rat.le_trans (rat_le_max_right _ _) (rat_le_max_right _ _))
  have hM4 : a2 * b2 ≤ M := Rat.le_trans (rat_le_max_right _ _) (Rat.le_trans (rat_le_max_right _ _) (rat_le_max_right _ _))
  have h1 : 0 ≤ (x - a1) * (y - b1) := Rat.mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ (x - a1) * (b2 - y) := Rat.mul_nonneg (by grind) (by grind)
  have h3 : 0 ≤ (a2 - x) * (y - b1) := Rat.mul_nonneg (by grind) (by grind)
  have h4 : 0 ≤ (a2 - x) * (b2 - y) := Rat.mul_nonneg (by grind) (by grind)
  by_cases ha : a1 = a2
  · have hxeq : x = a1 := by grind
    rw [hxeq]
    by_cases hsign : 0 ≤ a1
    · have hl := Rat.mul_le_mul_of_nonneg_left hy1 hsign
      have hr := Rat.mul_le_mul_of_nonneg_left hy2 hsign
      exact ⟨Rat.le_trans hm1 hl, Rat.le_trans hr hM2⟩
    · have hneg : 0 ≤ -a1 := by grind
      have hl := Rat.mul_le_mul_of_nonneg_left hy1 hneg
      have hr := Rat.mul_le_mul_of_nonneg_left hy2 hneg
      exact ⟨Rat.le_trans hm2 (by grind), Rat.le_trans (by grind) hM1⟩
  · have hda : 0 < a2 - a1 := by grind
    by_cases hb : b1 = b2
    · have hyeq : y = b1 := by grind
      rw [hyeq]
      by_cases hsign : 0 ≤ b1
      · have hl := rat_mul_le_mul_of_nonneg_right hx1 hsign
        have hr := rat_mul_le_mul_of_nonneg_right hx2 hsign
        exact ⟨Rat.le_trans hm1 hl, Rat.le_trans hr hM3⟩
      · have hneg : 0 ≤ -b1 := by grind
        have hl := rat_mul_le_mul_of_nonneg_right hx1 hneg
        have hr := rat_mul_le_mul_of_nonneg_right hx2 hneg
        exact ⟨Rat.le_trans hm3 (by grind), Rat.le_trans (by grind) hM1⟩
    · have hdb : 0 < b2 - b1 := by grind
      have hda_db : 0 < (a2 - a1) * (b2 - b1) := Rat.mul_pos hda hdb
      have hsum_w : (a2 - x) * (b2 - y) + (a2 - x) * (y - b1) + (x - a1) * (b2 - y) + (x - a1) * (y - b1) = (a2 - a1) * (b2 - b1) := by grind
      have hconv : (a2 - x) * (b2 - y) * (a1 * b1) + (a2 - x) * (y - b1) * (a1 * b2) + (x - a1) * (b2 - y) * (a2 * b1) + (x - a1) * (y - b1) * (a2 * b2)
                 = (a2 - a1) * (b2 - b1) * (x * y) := by grind
      constructor
      · apply rat_le_of_mul_le_mul_left hda_db
        rw [← hconv]
        have hw1 := Rat.mul_le_mul_of_nonneg_left hm1 h4
        have hw2 := Rat.mul_le_mul_of_nonneg_left hm2 h3
        have hw3 := Rat.mul_le_mul_of_nonneg_left hm3 h2
        have hw4 := Rat.mul_le_mul_of_nonneg_left hm4 h1
        grind
      · apply rat_le_of_mul_le_mul_left hda_db
        rw [← hconv]
        have hw1 := Rat.mul_le_mul_of_nonneg_left hM1 h4
        have hw2 := Rat.mul_le_mul_of_nonneg_left hM2 h3
        have hw3 := Rat.mul_le_mul_of_nonneg_left hM3 h2
        have hw4 := Rat.mul_le_mul_of_nonneg_left hM4 h1
        grind

theorem boxMul_sound {a b : Int × Int} {x y : Rat} (hx : inBox a x) (hy : inBox b y) :
    inBox (boxMul a b) (x * y) := by
  have hc := rat_mul_box_corners hx.1 hx.2 hy.1 hy.2
  unfold inBox boxMul
  let p1 := a.1 * b.1; let p2 := a.1 * b.2; let p3 := a.2 * b.1; let p4 := a.2 * b.2
  let lo := min p1 (min p2 (min p3 p4))
  let hi := max p1 (max p2 (max p3 p4))
  have hDpos : (0 : Rat) < (D_box_int : Rat) := intCast_pos (by decide)
  have hDinv_nn : (0 : Rat) ≤ (D_box_int : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hDpos)
  have hDinv2_nn : (0 : Rat) ≤ (D_box_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ := rat_sq_nonneg _
  have hinv2 : ((D_box_int : Rat) * (D_box_int : Rat))⁻¹ = (D_box_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ := by
    have hcD := Rat.mul_inv_cancel (D_box_int : Rat) (by grind)
    have hcD2 := Rat.mul_inv_cancel ((D_box_int : Rat) * (D_box_int : Rat)) (by grind)
    grind
  have hlo_le : (lo : Rat) / ((D_box_int : Rat) * (D_box_int : Rat)) ≤ x * y := by
    have hle1 : (lo : Rat) ≤ (p1 : Rat) := Rat.intCast_le_intCast.mpr (by unfold lo; omega)
    have hle2 : (lo : Rat) ≤ (p2 : Rat) := Rat.intCast_le_intCast.mpr (by unfold lo; omega)
    have hle3 : (lo : Rat) ≤ (p3 : Rat) := Rat.intCast_le_intCast.mpr (by unfold lo; omega)
    have hle4 : (lo : Rat) ≤ (p4 : Rat) := Rat.intCast_le_intCast.mpr (by unfold lo; omega)
    have h1 := rat_mul_le_mul_of_nonneg_right hle1 hDinv2_nn
    have h2 := rat_mul_le_mul_of_nonneg_right hle2 hDinv2_nn
    have h3 := rat_mul_le_mul_of_nonneg_right hle3 hDinv2_nn
    have h4 := rat_mul_le_mul_of_nonneg_right hle4 hDinv2_nn
    dsimp only [p1, p2, p3, p4] at h1 h2 h3 h4
    simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 h3 h4 hc ⊢
    rw [hinv2]
    exact Rat.le_trans (rat_le_min4 _ _ _ _ _ (by grind) (by grind) (by grind) (by grind)) hc.1
  have hhi_ge : x * y ≤ (hi : Rat) / ((D_box_int : Rat) * (D_box_int : Rat)) := by
    have hge1 : (p1 : Rat) ≤ (hi : Rat) := Rat.intCast_le_intCast.mpr (by unfold hi; omega)
    have hge2 : (p2 : Rat) ≤ (hi : Rat) := Rat.intCast_le_intCast.mpr (by unfold hi; omega)
    have hge3 : (p3 : Rat) ≤ (hi : Rat) := Rat.intCast_le_intCast.mpr (by unfold hi; omega)
    have hge4 : (p4 : Rat) ≤ (hi : Rat) := Rat.intCast_le_intCast.mpr (by unfold hi; omega)
    have h1 := rat_mul_le_mul_of_nonneg_right hge1 hDinv2_nn
    have h2 := rat_mul_le_mul_of_nonneg_right hge2 hDinv2_nn
    have h3 := rat_mul_le_mul_of_nonneg_right hge3 hDinv2_nn
    have h4 := rat_mul_le_mul_of_nonneg_right hge4 hDinv2_nn
    dsimp only [p1, p2, p3, p4] at h1 h2 h3 h4
    simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 h3 h4 hc ⊢
    rw [hinv2]
    exact Rat.le_trans hc.2 (rat_max4_le _ _ _ _ _ (by grind) (by grind) (by grind) (by grind))
  have hed1 := int_ediv_le_rat lo D_box_int (by decide)
  have hed2 := rat_le_int_cdiv hi D_box_int (by decide)
  have hd1 := rat_div_le_div_of_pos hed1 hDpos
  have hd2 := rat_div_le_div_of_pos hed2 hDpos
  have heq_div : ∀ q : Rat, q / (D_box_int : Rat) / (D_box_int : Rat) = q / ((D_box_int : Rat) * (D_box_int : Rat)) := by
    intro q
    simp only [Rat.div_def]; rw [hinv2]; grind
  rw [heq_div] at hd1 hd2
  exact ⟨Rat.le_trans hd1 hlo_le, Rat.le_trans hhi_ge hd2⟩

theorem boxScaleE_sound (c : Int) {a : Int × Int} {x : Rat} (hx : inBox a x) :
    inBox (boxScaleE c a) (((c : Rat) / (D_E_int : Rat)) * x) := by
  have hc := rat_mul_box_corners (a1 := (c : Rat) / (D_E_int : Rat)) (a2 := (c : Rat) / (D_E_int : Rat))
               (x := (c : Rat) / (D_E_int : Rat)) (rat_le_refl _) (rat_le_refl _) hx.1 hx.2
  unfold inBox boxScaleE
  let p1 := c * a.1; let p2 := c * a.2
  let lo := min p1 p2; let hi := max p1 p2
  have hDBpos : (0 : Rat) < (D_box_int : Rat) := intCast_pos (by decide)
  have hDEpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hinv_nn : (0 : Rat) ≤ (D_E_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ :=
    Rat.mul_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr hDEpos)) (Rat.le_of_lt (Rat.inv_pos.mpr hDBpos))
  have hinv_eq : ((D_E_int : Rat) * (D_box_int : Rat))⁻¹ = (D_E_int : Rat)⁻¹ * (D_box_int : Rat)⁻¹ := by
    have h1 := Rat.mul_inv_cancel (D_E_int : Rat) (by grind)
    have h2 := Rat.mul_inv_cancel (D_box_int : Rat) (by grind)
    have h3 := Rat.mul_inv_cancel ((D_E_int : Rat) * (D_box_int : Rat)) (by grind)
    grind
  have hlo_le : (lo : Rat) / ((D_E_int : Rat) * (D_box_int : Rat)) ≤ ((c : Rat) / (D_E_int : Rat)) * x := by
    have h1 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p1)) hinv_nn
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold lo; omega : lo ≤ p2)) hinv_nn
    dsimp only [p1, p2] at h1 h2; simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 hc ⊢; rw [hinv_eq]
    exact Rat.le_trans (rat_le_min4 _ _ _ _ _ (by grind) (by grind) (by grind) (by grind)) hc.1
  have hhi_ge : ((c : Rat) / (D_E_int : Rat)) * x ≤ (hi : Rat) / ((D_E_int : Rat) * (D_box_int : Rat)) := by
    have h1 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p1 ≤ hi)) hinv_nn
    have h2 := rat_mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by unfold hi; omega : p2 ≤ hi)) hinv_nn
    dsimp only [p1, p2] at h1 h2; simp only [Rat.intCast_mul, Rat.div_def] at h1 h2 hc ⊢; rw [hinv_eq]
    exact Rat.le_trans hc.2 (rat_max4_le _ _ _ _ _ (by grind) (by grind) (by grind) (by grind))
  have hed1 := rat_div_le_div_of_pos (int_ediv_le_rat lo D_E_int (by decide)) hDBpos
  have hed2 := rat_div_le_div_of_pos (rat_le_int_cdiv hi D_E_int (by decide)) hDBpos
  have heq_d : ∀ q : Rat, q / (D_E_int : Rat) / (D_box_int : Rat) = q / ((D_E_int : Rat) * (D_box_int : Rat)) := by
    intro q; simp only [Rat.div_def]; rw [hinv_eq]; grind
  rw [heq_d] at hed1 hed2
  exact ⟨Rat.le_trans hed1 hlo_le, Rat.le_trans hhi_ge hed2⟩

theorem boxQiMul_sound {bx by_ : (Int × Int) × (Int × Int)} {z w : Qi}
    (hz : inQiBox bx z) (hw : inQiBox by_ w) : inQiBox (boxQiMul bx by_) (z * w) := by
  exact ⟨boxSub_sound (boxMul_sound hz.1 hw.1) (boxMul_sound hz.2 hw.2),
         boxAdd_sound (boxMul_sound hz.1 hw.2) (boxMul_sound hz.2 hw.1)⟩

def boxFuncE (z1 : (Int × Int) × (Int × Int)) : Int × Int :=
  let z2 := boxQiMul z1 z1
  let z3 := boxQiMul z1 z2
  let z4 := boxQiMul z1 z3
  let e0b := (e0_E_int * 100, e0_E_int * 100)
  let t1 := boxAdd (boxScaleE (aE_list.getD 0 0) z1.1) (boxScaleE (bE_list.getD 0 0) z1.2)
  let t2 := boxAdd (boxScaleE (aE_list.getD 1 0) z2.1) (boxScaleE (bE_list.getD 1 0) z2.2)
  let t3 := boxAdd (boxScaleE (aE_list.getD 2 0) z3.1) (boxScaleE (bE_list.getD 2 0) z3.2)
  let t4 := boxAdd (boxScaleE (aE_list.getD 3 0) z4.1) (boxScaleE (bE_list.getD 3 0) z4.2)
  boxAdd (boxAdd e0b (boxAdd t1 t2)) (boxAdd t3 t4)

theorem boxFuncE_sound {zb : (Int × Int) × (Int × Int)} {z : Qi} (hz : inQiBox zb z) :
    inBox (boxFuncE zb) (funcE z) := by
  rw [funcE_explicit z]
  have hz1 : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
  have hz2 : z.pow 2 = z * z := by rw [Qi.pow_succ, hz1]
  have hz3 : z.pow 3 = z * (z * z) := by rw [Qi.pow_succ, hz2]
  have hz4 : z.pow 4 = z * (z * (z * z)) := by rw [Qi.pow_succ, hz3]
  rw [hz1, hz2, hz3, hz4]
  have hb2 := boxQiMul_sound hz hz
  have hb3 := boxQiMul_sound hz hb2
  have hb4 := boxQiMul_sound hz hb3
  have he0 : inBox (e0_E_int * 100, e0_E_int * 100) ((e0_E_int : Rat) / (D_E_int : Rat)) := by
    have heq0 : ((e0_E_int * 100 : Int) : Rat) / (D_box_int : Rat) = (e0_E_int : Rat) / (D_E_int : Rat) := by
      unfold D_E_int D_box_int
      have h100 : ((100 : Int) : Rat) = 100 := rfl
      have h10k : ((10000 : Int) : Rat) = 10000 := rfl
      have h1M : ((1000000 : Int) : Rat) = 1000000 := rfl
      have hc4 := Rat.mul_inv_cancel (10000 : Rat) (by grind)
      have hc6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
      simp only [Rat.intCast_mul, Rat.div_def]; rw [h100, h10k, h1M]; grind
    unfold inBox; rw [heq0]; exact ⟨rat_le_refl _, rat_le_refl _⟩
  have ht1 := boxAdd_sound (boxScaleE_sound (aE_list.getD 0 0) hz.1) (boxScaleE_sound (bE_list.getD 0 0) hz.2)
  have ht2 := boxAdd_sound (boxScaleE_sound (aE_list.getD 1 0) hb2.1) (boxScaleE_sound (bE_list.getD 1 0) hb2.2)
  have ht3 := boxAdd_sound (boxScaleE_sound (aE_list.getD 2 0) hb3.1) (boxScaleE_sound (bE_list.getD 2 0) hb3.2)
  have ht4 := boxAdd_sound (boxScaleE_sound (aE_list.getD 3 0) hb4.1) (boxScaleE_sound (bE_list.getD 3 0) hb4.2)
  have hall := boxAdd_sound (boxAdd_sound he0 (boxAdd_sound ht1 ht2)) (boxAdd_sound ht3 ht4)
  have heq : ((e0_E_int : Rat) / (D_E_int : Rat) + (((aE_list.getD 0 0 : Rat) / (D_E_int : Rat) * z.re + (bE_list.getD 0 0 : Rat) / (D_E_int : Rat) * z.im) +
              ((aE_list.getD 1 0 : Rat) / (D_E_int : Rat) * (z * z).re + (bE_list.getD 1 0 : Rat) / (D_E_int : Rat) * (z * z).im))) +
             (((aE_list.getD 2 0 : Rat) / (D_E_int : Rat) * (z * (z * z)).re + (bE_list.getD 2 0 : Rat) / (D_E_int : Rat) * (z * (z * z)).im) +
              ((aE_list.getD 3 0 : Rat) / (D_E_int : Rat) * (z * (z * (z * z))).re + (bE_list.getD 3 0 : Rat) / (D_E_int : Rat) * (z * (z * (z * z))).im))
           = (e0_E_int : Rat) / (D_E_int : Rat) +
             (aE_list.getD 0 0 : Rat) / (D_E_int : Rat) * z.re + (bE_list.getD 0 0 : Rat) / (D_E_int : Rat) * z.im +
             (aE_list.getD 1 0 : Rat) / (D_E_int : Rat) * (z * z).re + (bE_list.getD 1 0 : Rat) / (D_E_int : Rat) * (z * z).im +
             (aE_list.getD 2 0 : Rat) / (D_E_int : Rat) * (z * (z * z)).re + (bE_list.getD 2 0 : Rat) / (D_E_int : Rat) * (z * (z * z)).im +
             (aE_list.getD 3 0 : Rat) / (D_E_int : Rat) * (z * (z * (z * z))).re + (bE_list.getD 3 0 : Rat) / (D_E_int : Rat) * (z * (z * (z * z))).im := by grind
  rw [← heq]; exact hall

def scalePolyBox (D_scale : Int) (b : Int × Int) : Int × Int :=
  ((b.1 * D_box_int).ediv D_scale, (b.2 * D_box_int + D_scale - 1).ediv D_scale)

theorem scalePolyBox_sound {D_scale : Int} (hD : (0 : Int) < D_scale) {b : Int × Int} {v : Rat}
    (hv1 : (b.1 : Rat) ≤ v) (hv2 : v ≤ (b.2 : Rat)) :
    inBox (scalePolyBox D_scale b) (v / (D_scale : Rat)) := by
  unfold inBox scalePolyBox
  have hDs := intCast_pos hD
  have hDb := intCast_pos (a := D_box_int) (by decide)
  have h1 := int_ediv_le_rat (b.1 * D_box_int) D_scale hD
  have h2 := rat_le_int_cdiv (b.2 * D_box_int) D_scale hD
  have h1d := rat_div_le_div_of_pos h1 hDb
  have h2d := rat_div_le_div_of_pos h2 hDb
  have hcB := Rat.mul_inv_cancel (D_box_int : Rat) (by grind)
  have hL : ((b.1 * D_box_int : Int) : Rat) / (D_scale : Rat) / (D_box_int : Rat) = (b.1 : Rat) / (D_scale : Rat) := by
    rw [Rat.intCast_mul]; simp only [Rat.div_def]; grind
  have hR : ((b.2 * D_box_int : Int) : Rat) / (D_scale : Rat) / (D_box_int : Rat) = (b.2 : Rat) / (D_scale : Rat) := by
    rw [Rat.intCast_mul]; simp only [Rat.div_def]; grind
  rw [hL] at h1d; rw [hR] at h2d
  exact ⟨Rat.le_trans h1d (rat_div_le_div_of_pos hv1 hDs), Rat.le_trans (rat_div_le_div_of_pos hv2 hDs) h2d⟩

def w6Box : (Int × Int) × (Int × Int) :=
  (scalePolyBox d6_int (c6_int, c6_int), scalePolyBox d6_int (s6_int, s6_int))

def ebaseBox : Int × Int :=
  scalePolyBox e_base_den (e_base_num, e_base_num)

def envGridThresh : Int :=
  D_box_int - ((B_up_int + 100) + Int.ofNat K_grid_nat - 1).ediv (Int.ofNat K_grid_nat) - 40

structure EnvAnchorWit where
  cB : Int × Int
  sB : Int × Int
  eB : Int × Int
  wzB : (Int × Int) × (Int × Int)
  fe1 : Int × Int
  fe2 : Int × Int
  ebE : Int × Int

def envAnchorWits : List EnvAnchorWit := [
  ⟨(1000000, 1000000), (0, 0), (1000000, 1000000), ((500000, 500001), (866025, 866026)), (999700, 999700), (1648301, 1648317), (606530, 606531)⟩,
  ⟨(997858, 997859), (65403, 65404), (969233, 969234), ((442287, 442291), (896870, 896875)), (1031423, 1031437), (1700619, 1700646), (587868, 587871)⟩,
  ⟨(991444, 991445), (130526, 130527), (939413, 939414), ((382682, 382686), (923878, 923882)), (1064183, 1064197), (1754608, 1754635), (569782, 569784)⟩,
  ⟨(980785, 980786), (195090, 195091), (910510, 910511), ((321438, 321442), (946929, 946933)), (1097979, 1097994), (1810316, 1810344), (552251, 552254)⟩,
  ⟨(965925, 965926), (258818, 258819), (882496, 882497), ((258818, 258822), (965924, 965928)), (1132843, 1132859), (1867802, 1867829), (535260, 535262)⟩,
  ⟨(946930, 946931), (321439, 321440), (855345, 855346), ((195089, 195093), (980784, 980788)), (1168808, 1168821), (1927116, 1927141), (518792, 518794)⟩,
  ⟨(923879, 923880), (382683, 382684), (829029, 829030), ((130524, 130528), (991443, 991448)), (1205908, 1205926), (1988313, 1988339), (502830, 502833)⟩,
  ⟨(896872, 896873), (442288, 442289), (803522, 803523), ((65402, 65406), (997857, 997861)), (1244189, 1244205), (2051449, 2051475), (487360, 487362)⟩,
  ⟨(866025, 866026), (499999, 500000), (778800, 778801), ((-1, 3), (999998, 1000003)), (1283685, 1283701), (2116585, 2116613), (472365, 472367)⟩,
  ⟨(831469, 831470), (555569, 555570), (754839, 754840), ((-65405, -65400), (997856, 997861)), (1324439, 1324456), (2183784, 2183812), (457832, 457834)⟩,
  ⟨(793353, 793354), (608761, 608762), (731615, 731616), ((-130528, -130524), (991443, 991448)), (1366489, 1366505), (2253113, 2253139), (443746, 443748)⟩,
  ⟨(751840, 751841), (659345, 659346), (709106, 709107), ((-195091, -195087), (980784, 980788)), (1409873, 1409887), (2324640, 2324666), (430094, 430096)⟩,
  ⟨(707107, 707108), (707106, 707107), (687289, 687290), ((-258821, -258816), (965925, 965929)), (1454629, 1454646), (2398448, 2398476), (416861, 416863)⟩,
  ⟨(659346, 659347), (751839, 751840), (666143, 666144), ((-321440, -321436), (946929, 946933)), (1500804, 1500820), (2474605, 2474633), (404035, 404037)⟩,
  ⟨(608761, 608762), (793353, 793354), (645648, 645649), ((-382686, -382681), (923878, 923882)), (1548443, 1548458), (2553189, 2553218), (391604, 391607)⟩,
  ⟨(555570, 555571), (831469, 831470), (625784, 625785), ((-442290, -442285), (896871, 896875)), (1597594, 1597607), (2634253, 2634281), (379556, 379559)⟩
]

def checkEnvAnchorWit (j : Nat) (w : EnvAnchorWit) : Bool :=
  decide (w.cB = scalePolyBox D_tay_int (pEvalBox (Int.ofNat j * 1047197) (Int.ofNat K_grid_nat * 1000000) polyC_int)) &&
  decide (w.sB = scalePolyBox D_tay_int (pEvalBox (Int.ofNat j * 1047197) (Int.ofNat K_grid_nat * 1000000) polyS_int)) &&
  decide (w.eB = scalePolyBox D_etay_int (pEvalBox (Int.ofNat j * 1) (Int.ofNat K_grid_nat * 2) polyE_int)) &&
  decide (w.wzB = boxQiMul w6Box (w.cB, w.sB)) &&
  decide (w.fe1 = boxFuncE (w.cB, w.sB)) &&
  decide (w.fe2 = boxFuncE w.wzB) &&
  decide (w.ebE = boxMul ebaseBox w.eB) &&
  decide ((boxMul w.eB w.fe1).2 ≤ envGridThresh) &&
  decide ((boxMul w.ebE w.fe2).2 ≤ envGridThresh)

def checkEnvGridGo : Nat → List EnvAnchorWit → Bool
  | _, [] => true
  | j, w :: rest => checkEnvAnchorWit j w && checkEnvGridGo (j + 1) rest

theorem cert_env_grid : envAnchorWits.length = K_grid_nat ∧ checkEnvGridGo 0 envAnchorWits = true := by decide

theorem checkEnvGridGo_exists :
    ∀ (ws : List EnvAnchorWit) (j0 j : Nat),
      checkEnvGridGo j0 ws = true → j0 ≤ j → j < j0 + ws.length →
      ∃ w : EnvAnchorWit, checkEnvAnchorWit j w = true
  | [], _, _, _, _, hj2 => by simp at hj2; omega
  | w :: rest, j0, j, hchk, hj1, hj2 => by
    unfold checkEnvGridGo at hchk
    simp only [Bool.and_eq_true] at hchk
    by_cases hjeq : j = j0
    · subst hjeq; exact ⟨w, hchk.1⟩
    · simp only [List.length_cons] at hj2
      exact checkEnvGridGo_exists rest (j0 + 1) j hchk.2 (by omega) (by omega)

-- Tiny Lipschitz bounds for C_tay, S_tay, E_tay via pEval2BoundInt (fast compact denominators!)
def checkLipBound (tNum tDen : Int) (p : List Int) (D_sc : Int) : Bool :=
  match pShift p with
  | [] => true
  | _ :: rest =>
    let (v, d) := pEval2BoundInt tNum tDen 1 10 rest
    decide (v ≤ 2 * D_sc * d)

theorem cert_lip_C : checkLipBound 11 10 polyC_int D_tay_int = true := by decide
theorem cert_lip_S : checkLipBound 11 10 polyS_int D_tay_int = true := by decide
theorem cert_lip_E : checkLipBound 1 2 polyE_int D_etay_int = true := by decide

theorem pEval_lip_2 {tNum tDen : Int} (ht0 : (0 : Int) ≤ tNum) (htd : (0 : Int) < tDen)
    {p : List Int} {D_sc : Int} (hD : (0 : Int) < D_sc) (hchk : checkLipBound tNum tDen p D_sc = true)
    {a d : Rat} (ha0 : 0 ≤ a) (ha1 : a ≤ (tNum : Rat) / (tDen : Rat)) (hd0 : 0 ≤ d) (hd1 : d ≤ (1 : Rat) / 10) :
    -(2 * d) ≤ pEval p (a + d) / (D_sc : Rat) - pEval p a / (D_sc : Rat) ∧
    pEval p (a + d) / (D_sc : Rat) - pEval p a / (D_sc : Rat) ≤ 2 * d := by
  have hsh := pEval2_shift p a d
  unfold checkLipBound at hchk
  cases hcase : pShift p with
  | nil =>
    rw [hcase] at hsh; simp [pEval2] at hsh
    have h0 : pEval p a = 0 := by
      have := pEval2_shift p a 0; rw [hcase] at this; simp [pEval2] at this; grind
    rw [hsh, h0]; simp only [Rat.div_def]; grind
  | cons col0 rest =>
    rw [hcase] at hchk hsh; simp only [decide_eq_true_eq] at hchk
    have hc0 : pEval col0 a = pEval p a := by
      have := pEval2_shift p a 0; rw [hcase] at this; simp [pEval2] at this; grind
    simp only [pEval2, hc0] at hsh
    have hdiff : pEval p (a + d) - pEval p a = d * pEval2 rest a d := by grind
    have hbd := pEval2BoundInt_sound (tNum := tNum) (tDen := tDen) (hNum := 1) (hDen := 10)
                  ht0 htd (by decide) (by decide) ha0 ha1 hd0 hd1 rest
    have hcmp := rat_frac_le (c := 2 * D_sc) (d := 1) hbd.1 (by decide) (by rw [Int.mul_one]; exact hchk)
    have hcmp' : ((pEval2BoundInt tNum tDen 1 10 rest).1 : Rat) / ((pEval2BoundInt tNum tDen 1 10 rest).2 : Rat) ≤ 2 * (D_sc : Rat) := by
      have h1 : ((2 * D_sc : Int) : Rat) / ((1 : Int) : Rat) = 2 * (D_sc : Rat) := by
        rw [Rat.intCast_mul]; have h2c : ((2 : Int) : Rat) = 2 := rfl; have h1c : ((1 : Int) : Rat) = 1 := rfl; rw [h2c, h1c, Rat.div_def]; grind
      rw [← h1]; exact hcmp
    have hhi := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hbd.2.2 hcmp') hd0
    have hlo := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (by grind : -(2 * (D_sc : Rat)) ≤ -(((pEval2BoundInt tNum tDen 1 10 rest).1 : Rat) / ((pEval2BoundInt tNum tDen 1 10 rest).2 : Rat))) hbd.2.1) hd0
    have hDs_pos := intCast_pos hD
    have hcD := Rat.mul_inv_cancel (D_sc : Rat) (by grind)
    have hinv_nn : (0 : Rat) ≤ (D_sc : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hDs_pos)
    have hdiv_eq : pEval p (a + d) / (D_sc : Rat) - pEval p a / (D_sc : Rat) = (d * pEval2 rest a d) * (D_sc : Rat)⁻¹ := by
      rw [← hdiff]; simp only [Rat.div_def]; grind
    rw [hdiv_eq]
    have hm1 := rat_mul_le_mul_of_nonneg_right hlo hinv_nn
    have hm2 := rat_mul_le_mul_of_nonneg_right hhi hinv_nn
    have h2D : d * (2 * (D_sc : Rat)) * (D_sc : Rat)⁻¹ = 2 * d := by grind
    have h2Dn : (d * -(2 * (D_sc : Rat))) * (D_sc : Rat)⁻¹ = -(2 * d) := by grind
    rw [h2D] at hm2; rw [h2Dn] at hm1
    exact ⟨hm1, hm2⟩

theorem funcE_lip {z w : Qi} {eps : Rat} (hz : z.normSq = 1) (heps0 : 0 ≤ eps) (heps1 : eps ≤ (1 : Rat) / 1000)
    (hd : (z - w).normSq ≤ eps * eps) :
    -(10 * eps) ≤ funcE z - funcE w ∧ funcE z - funcE w ≤ 10 * eps := by
  have hw_ns : w.normSq ≤ ((11 : Rat) / 10) * ((11 : Rat) / 10) := by
    have hsplit : w = z - (z - w) := by apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im] <;> grind
    rw [hsplit]
    have hc := Qi.normSq_sub_le (by grind : (0 : Rat) ≤ 1) heps0 (by rw [hz]; grind) hd
    have hle : 1 + eps ≤ (11 : Rat) / 10 := by
      have h1000 : (1 : Rat) + (1 : Rat) / 1000 ≤ (11 : Rat) / 10 := by grind
      grind
    exact Rat.le_trans hc (rat_mul_le_mul hle hle (by grind) (by grind))
  have h11sq_nn : (0 : Rat) ≤ ((11 : Rat) / 10) * ((11 : Rat) / 10) := rat_sq_nonneg _
  have hzz : (z * z).normSq ≤ 1 * 1 := by rw [Qi.normSq_mul, hz]; grind
  have hzw : (z * w).normSq ≤ ((11 : Rat) / 10) * ((11 : Rat) / 10) := by rw [Qi.normSq_mul, hz]; grind
  have hww : (w * w).normSq ≤ (((11 : Rat) / 10) * ((11 : Rat) / 10)) * (((11 : Rat) / 10) * ((11 : Rat) / 10)) := by
    rw [Qi.normSq_mul]; exact rat_mul_le_mul hw_ns hw_ns (Qi.normSq_nonneg _) h11sq_nn
  have hd1 : (z.pow 1 - w.pow 1).normSq ≤ (1 * eps) * (1 * eps) := by
    have h1z : z.pow 1 = z := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
    have h1w : w.pow 1 = w := by rw [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
    rw [h1z, h1w]; grind
  have hd2 : (z.pow 2 - w.pow 2).normSq ≤ (3 * eps) * (3 * eps) := by
    have h2 : z.pow 2 - w.pow 2 = (z - w) * (z + w) := by
      simp only [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
      apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im, Qi.mul_re, Qi.mul_im] <;> grind
    rw [h2, Qi.normSq_mul]
    have hzp := Qi.normSq_add_le (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) ≤ (11 : Rat) / 10) (by rw [hz]; grind) hw_ns
    have h3 : (1 : Rat) + (11 : Rat) / 10 ≤ 3 := by grind
    have hzp3 := Rat.le_trans hzp (rat_mul_le_mul h3 h3 (by grind) (by grind))
    have hm := rat_mul_le_mul hd hzp3 (Qi.normSq_nonneg _) (rat_sq_nonneg eps); grind
  have hd3 : (z.pow 3 - w.pow 3).normSq ≤ (4 * eps) * (4 * eps) := by
    have h3 : z.pow 3 - w.pow 3 = (z - w) * (z * z + z * w + w * w) := by
      simp only [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
      apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im, Qi.mul_re, Qi.mul_im] <;> grind
    rw [h3, Qi.normSq_mul]
    have h12 := Qi.normSq_add_le (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) ≤ (11 : Rat) / 10) hzz hzw
    have h123 := Qi.normSq_add_le (by grind : (0 : Rat) ≤ 1 + (11 : Rat) / 10) h11sq_nn h12 hww
    have h4 : (1 : Rat) + (11 : Rat) / 10 + ((11 : Rat) / 10) * ((11 : Rat) / 10) ≤ 4 := by
      have hsq : ((11 : Rat) / 10) * ((11 : Rat) / 10) = (121 : Rat) / 100 := by grind
      rw [hsq]; grind
    have h123_4 := Rat.le_trans h123 (rat_mul_le_mul h4 h4 (by grind : (0 : Rat) ≤ 1 + (11 : Rat) / 10 + ((11 : Rat) / 10) * ((11 : Rat) / 10)) (by grind))
    have hm := rat_mul_le_mul hd h123_4 (Qi.normSq_nonneg _) (rat_sq_nonneg eps); grind
  have hd4 : (z.pow 4 - w.pow 4).normSq ≤ (6 * eps) * (6 * eps) := by
    have h4id : z.pow 4 - w.pow 4 = (z - w) * (z * (z * z) + z * (z * w) + z * (w * w) + w * (w * w)) := by
      simp only [Qi.pow_succ, Qi.pow_zero, Qi.mul_one]
      apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im, Qi.mul_re, Qi.mul_im] <;> grind
    rw [h4id, Qi.normSq_mul]
    have hz3 : (z * (z * z)).normSq ≤ 1 * 1 := by rw [Qi.normSq_mul, hz]; grind
    have hz2w : (z * (z * w)).normSq ≤ ((11 : Rat) / 10) * ((11 : Rat) / 10) := by rw [Qi.normSq_mul, hz]; grind
    have hzw2 : (z * (w * w)).normSq ≤ (((11 : Rat) / 10) * ((11 : Rat) / 10)) * (((11 : Rat) / 10) * ((11 : Rat) / 10)) := by rw [Qi.normSq_mul, hz]; grind
    have hw3 : (w * (w * w)).normSq ≤ (((11 : Rat) / 10) * (((11 : Rat) / 10) * ((11 : Rat) / 10))) * (((11 : Rat) / 10) * (((11 : Rat) / 10) * ((11 : Rat) / 10))) := by
      rw [Qi.normSq_mul]
      have hm := rat_mul_le_mul hw_ns hww (Qi.normSq_nonneg _) (rat_sq_nonneg _)
      grind
    have h11cu_nn : (0 : Rat) ≤ ((11 : Rat) / 10) * (((11 : Rat) / 10) * ((11 : Rat) / 10)) := Rat.mul_nonneg (by grind) h11sq_nn
    have h12 := Qi.normSq_add_le (by grind : (0 : Rat) ≤ 1) (by grind : (0 : Rat) ≤ (11 : Rat) / 10) hz3 hz2w
    have h123 := Qi.normSq_add_le (by grind : (0 : Rat) ≤ 1 + (11 : Rat) / 10) h11sq_nn h12 hzw2
    have h1234 := Qi.normSq_add_le (by grind : (0 : Rat) ≤ 1 + (11 : Rat) / 10 + ((11 : Rat) / 10) * ((11 : Rat) / 10)) h11cu_nn h123 hw3
    have h6 : (1 : Rat) + (11 : Rat) / 10 + ((11 : Rat) / 10) * ((11 : Rat) / 10) + ((11 : Rat) / 10) * (((11 : Rat) / 10) * ((11 : Rat) / 10)) ≤ 6 := by
      have hsq : ((11 : Rat) / 10) * ((11 : Rat) / 10) = (121 : Rat) / 100 := by grind
      have hcu : ((11 : Rat) / 10) * ((121 : Rat) / 100) = (1331 : Rat) / 1000 := by grind
      rw [hsq, hcu]; grind
    have h1234_6 := Rat.le_trans h1234 (rat_mul_le_mul h6 h6 (by grind) (by grind))
    have hm := rat_mul_le_mul hd h1234_6 (Qi.normSq_nonneg _) (rat_sq_nonneg eps); grind
  have hcomp : ∀ (u : Qi) (B : Rat), 0 ≤ B → u.normSq ≤ B * B → (-B ≤ u.re ∧ u.re ≤ B) ∧ (-B ≤ u.im ∧ u.im ≤ B) := by
    intro u B hB hu; unfold Qi.normSq at hu
    have hr := rat_sq_nonneg u.re; have hi := rat_sq_nonneg u.im
    exact ⟨rat_abs_le_of_sq_le hB (by grind), rat_abs_le_of_sq_le hB (by grind)⟩
  have hb1 := hcomp _ (1 * eps) (by grind) hd1
  have hb2 := hcomp _ (3 * eps) (by grind) hd2
  have hb3 := hcomp _ (4 * eps) (by grind) hd3
  have hb4 := hcomp _ (6 * eps) (by grind) hd4
  have hmul_ab : ∀ (c : Int) (x B : Rat), 0 ≤ B → -B ≤ x → x ≤ B →
      -(((Int.ofNat c.natAbs : Int) : Rat) * B) ≤ (c : Rat) * x ∧ (c : Rat) * x ≤ ((Int.ofNat c.natAbs : Int) : Rat) * B := by
    intro c x B hB hx1 hx2
    have habs : -(Int.ofNat c.natAbs : Int) ≤ c ∧ c ≤ (Int.ofNat c.natAbs : Int) := by
      cases c with | ofNat k => simp [Int.natAbs] | negSucc k => simp [Int.natAbs]; omega
    have hR1 : -((Int.ofNat c.natAbs : Int) : Rat) ≤ (c : Rat) := by have := Rat.intCast_le_intCast.mpr habs.1; rw [Rat.intCast_neg] at this; exact this
    have hR2 : (c : Rat) ≤ ((Int.ofNat c.natAbs : Int) : Rat) := Rat.intCast_le_intCast.mpr habs.2
    have hnn : (0 : Rat) ≤ ((Int.ofNat c.natAbs : Int) : Rat) := intCast_nonneg (Int.natCast_nonneg _)
    exact rat_abs_le_of_sq_le (Rat.mul_nonneg hnn hB) (by
      have := rat_mul_le_mul (rat_sq_le_of_abs_le hR1 hR2) (rat_sq_le_of_abs_le hx1 hx2) (rat_sq_nonneg x) (Rat.mul_nonneg hnn hnn); grind)
  have h1r := hmul_ab (aE_list.getD 0 0) _ _ (by grind) hb1.1.1 hb1.1.2
  have h1i := hmul_ab (bE_list.getD 0 0) _ _ (by grind) hb1.2.1 hb1.2.2
  have h2r := hmul_ab (aE_list.getD 1 0) _ _ (by grind) hb2.1.1 hb2.1.2
  have h2i := hmul_ab (bE_list.getD 1 0) _ _ (by grind) hb2.2.1 hb2.2.2
  have h3r := hmul_ab (aE_list.getD 2 0) _ _ (by grind) hb3.1.1 hb3.1.2
  have h3i := hmul_ab (bE_list.getD 2 0) _ _ (by grind) hb3.2.1 hb3.2.2
  have h4r := hmul_ab (aE_list.getD 3 0) _ _ (by grind) hb4.1.1 hb4.1.2
  have h4i := hmul_ab (bE_list.getD 3 0) _ _ (by grind) hb4.2.1 hb4.2.2
  have hL_le : ((1 * (Int.ofNat (aE_list.getD 0 0).natAbs + Int.ofNat (bE_list.getD 0 0).natAbs)
               + 3 * (Int.ofNat (aE_list.getD 1 0).natAbs + Int.ofNat (bE_list.getD 1 0).natAbs)
               + 4 * (Int.ofNat (aE_list.getD 2 0).natAbs + Int.ofNat (bE_list.getD 2 0).natAbs)
               + 6 * (Int.ofNat (aE_list.getD 3 0).natAbs + Int.ofNat (bE_list.getD 3 0).natAbs) : Int) : Rat) / (D_E_int : Rat) ≤ 10 := by
    unfold aE_list bE_list D_E_int; simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; grind
  rw [funcE_explicit z, funcE_explicit w]
  have hDpos : (0 : Rat) < (D_E_int : Rat) := intCast_pos (by decide)
  have hinv_nn : (0 : Rat) ≤ (D_E_int : Rat)⁻¹ := by have := Rat.inv_pos.mpr hDpos; grind
  simp only [Qi.sub_re, Qi.sub_im] at h1r h1i h2r h2i h3r h3i h4r h4i
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def] at hL_le ⊢
  have h1c : ((1 : Int) : Rat) = 1 := rfl; have h3c : ((3 : Int) : Rat) = 3 := rfl; have h4c : ((4 : Int) : Rat) = 4 := rfl; have h6c : ((6 : Int) : Rat) = 6 := rfl
  rw [h1c, h3c, h4c, h6c] at hL_le
  have hmulL := rat_mul_le_mul_of_nonneg_right hL_le heps0
  have hhi := rat_mul_le_mul_of_nonneg_right (by grind :
    (aE_list.getD 0 0 : Rat) * ((z.pow 1).re - (w.pow 1).re) + (bE_list.getD 0 0 : Rat) * ((z.pow 1).im - (w.pow 1).im) +
    (aE_list.getD 1 0 : Rat) * ((z.pow 2).re - (w.pow 2).re) + (bE_list.getD 1 0 : Rat) * ((z.pow 2).im - (w.pow 2).im) +
    (aE_list.getD 2 0 : Rat) * ((z.pow 3).re - (w.pow 3).re) + (bE_list.getD 2 0 : Rat) * ((z.pow 3).im - (w.pow 3).im) +
    (aE_list.getD 3 0 : Rat) * ((z.pow 4).re - (w.pow 4).re) + (bE_list.getD 3 0 : Rat) * ((z.pow 4).im - (w.pow 4).im) ≤
    (1 * (((Int.ofNat (aE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 0 0).natAbs : Int) : Rat)) +
     3 * (((Int.ofNat (aE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 1 0).natAbs : Int) : Rat)) +
     4 * (((Int.ofNat (aE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 2 0).natAbs : Int) : Rat)) +
     6 * (((Int.ofNat (aE_list.getD 3 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat))) * eps) hinv_nn
  have hlo := rat_mul_le_mul_of_nonneg_right (by grind :
    -((1 * (((Int.ofNat (aE_list.getD 0 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 0 0).natAbs : Int) : Rat)) +
       3 * (((Int.ofNat (aE_list.getD 1 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 1 0).natAbs : Int) : Rat)) +
       4 * (((Int.ofNat (aE_list.getD 2 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 2 0).natAbs : Int) : Rat)) +
       6 * (((Int.ofNat (aE_list.getD 3 0).natAbs : Int) : Rat) + ((Int.ofNat (bE_list.getD 3 0).natAbs : Int) : Rat))) * eps) ≤
    (aE_list.getD 0 0 : Rat) * ((z.pow 1).re - (w.pow 1).re) + (bE_list.getD 0 0 : Rat) * ((z.pow 1).im - (w.pow 1).im) +
    (aE_list.getD 1 0 : Rat) * ((z.pow 2).re - (w.pow 2).re) + (bE_list.getD 1 0 : Rat) * ((z.pow 2).im - (w.pow 2).im) +
    (aE_list.getD 2 0 : Rat) * ((z.pow 3).re - (w.pow 3).re) + (bE_list.getD 2 0 : Rat) * ((z.pow 3).im - (w.pow 3).im) +
    (aE_list.getD 3 0 : Rat) * ((z.pow 4).re - (w.pow 4).re) + (bE_list.getD 3 0 : Rat) * ((z.pow 4).im - (w.pow 4).im)) hinv_nn
  grind

theorem anchor_half1_close {n kj : Nat} {xj yj : Rat} (hn : 100000000 ≤ n)
    (hg1_le : E_tay yj * funcE (tayQi xj) ≤ (envGridThresh : Rat) / (D_box_int : Rat))
    (hz1_near : ((zetaN n).pow kj - tayQi xj).normSq ≤ ((3 : Rat) / 10000000) * ((3 : Rat) / 10000000))
    (hrho1_near : -((5 : Rat) / 100000000) ≤ ratPow (rhoN n) kj - E_tay yj ∧ ratPow (rhoN n) kj - E_tay yj ≤ (5 : Rat) / 100000000) :
    ratPow (rhoN n) kj * funcE ((zetaN n).pow kj) ≤ (envGridThresh + 30 : Rat) / (D_box_int : Rat) := by
  have hEl := funcE_lip (Qi.normSq_pow_one (zetaN_normSq n) kj) (by grind) (by grind) hz1_near
  have hE6 := funcE_abs_le_6 (Qi.normSq_pow_one (zetaN_normSq n) kj)
  have hrho_nn := ratPow_nonneg (rhoN_nonneg (n := n) (by omega)) kj
  have hrho_le1 := ratPow_le_one (rhoN_nonneg (n := n) (by omega)) (rhoN_le_one (n := n) (by omega)) kj
  have hEtay_abs : -((11 : Rat) / 10) ≤ E_tay yj ∧ E_tay yj ≤ (11 : Rat) / 10 := by
    have h5 : (5 : Rat) / 100000000 ≤ (1 : Rat) / 10 := by grind
    grind
  have hterm1 : (ratPow (rhoN n) kj - E_tay yj) * funcE ((zetaN n).pow kj) ≤ 6 * ((5 : Rat) / 100000000) := by
    have hsq := rat_mul_le_mul (rat_sq_le_of_abs_le hrho1_near.1 hrho1_near.2) (rat_sq_le_of_abs_le hE6.1 hE6.2) (rat_sq_nonneg _) (rat_sq_nonneg _)
    exact rat_le_of_sq_le (Rat.mul_nonneg (by grind) (by grind)) (by grind)
  have hterm2 : E_tay yj * (funcE ((zetaN n).pow kj) - funcE (tayQi xj)) ≤ ((11 : Rat) / 10) * (10 * ((3 : Rat) / 10000000)) := by
    have hsq := rat_mul_le_mul (rat_sq_le_of_abs_le hEtay_abs.1 hEtay_abs.2) (rat_sq_le_of_abs_le hEl.1 hEl.2) (rat_sq_nonneg _) (rat_sq_nonneg _)
    exact rat_le_of_sq_le (Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by grind) (by grind))) (by grind)
  have hsum_eps : 6 * ((5 : Rat) / 100000000) + ((11 : Rat) / 10) * (10 * ((3 : Rat) / 10000000)) ≤ (30 : Rat) / (D_box_int : Rat) := by
    unfold D_box_int; rw [show ((11 : Rat) / 10) * (10 * ((3 : Rat) / 10000000)) = 33 / 10000000 by grind]; grind
  have hsplit : ratPow (rhoN n) kj * funcE ((zetaN n).pow kj)
              = E_tay yj * funcE (tayQi xj)
              + (ratPow (rhoN n) kj - E_tay yj) * funcE ((zetaN n).pow kj)
              + E_tay yj * (funcE ((zetaN n).pow kj) - funcE (tayQi xj)) := by grind
  have hadd_div : (envGridThresh : Rat) / (D_box_int : Rat) + (30 : Rat) / (D_box_int : Rat) = (envGridThresh + 30 : Rat) / (D_box_int : Rat) := by
    simp only [Rat.div_def]; grind
  rw [hsplit]; grind

theorem anchor_half2_close {n kj : Nat} {xj yj : Rat} (hn : 100000000 ≤ n)
    (hg2_le : (e_base_rat * E_tay yj) * funcE (w6 * tayQi xj) ≤ (envGridThresh : Rat) / (D_box_int : Rat))
    (hz1_near : ((zetaN n).pow kj - tayQi xj).normSq ≤ ((3 : Rat) / 10000000) * ((3 : Rat) / 10000000))
    (hrho1_near : -((5 : Rat) / 100000000) ≤ ratPow (rhoN n) kj - E_tay yj ∧ ratPow (rhoN n) kj - E_tay yj ≤ (5 : Rat) / 100000000) :
    ratPow (rhoN n) (n + kj) * funcE ((zetaN n).pow (n + kj)) ≤ (envGridThresh + 30 : Rat) / (D_box_int : Rat) := by
  have hn1M : 1000000 ≤ n := by omega
  have hz2_near : ((zetaN n).pow (n + kj) - w6 * tayQi xj).normSq ≤ ((11 : Rat) / 10000000) * ((11 : Rat) / 10000000) := by
    rw [Qi.pow_add]
    have hsp : (zetaN n).pow n * (zetaN n).pow kj - w6 * tayQi xj
             = ((zetaN n).pow n - w6) * (zetaN n).pow kj + w6 * ((zetaN n).pow kj - tayQi xj) := by
      rw [Qi.sub_mul, Qi.mul_sub]; apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im] <;> grind
    rw [hsp]
    have h1 : (((zetaN n).pow n - w6) * (zetaN n).pow kj).normSq ≤ ((8 : Rat) / 10000000) * ((8 : Rat) / 10000000) := by
      rw [Qi.normSq_mul, Qi.normSq_pow_one (zetaN_normSq n) kj]
      have hzn := zetaN_pow_n_near_w6 hn1M
      have heq8 : (80 : Rat) / 100000000 = (8 : Rat) / 10000000 := by grind
      rw [heq8] at hzn; grind
    have h2 : (w6 * ((zetaN n).pow kj - tayQi xj)).normSq ≤ ((3 : Rat) / 10000000) * ((3 : Rat) / 10000000) := by
      rw [Qi.normSq_mul, w6_normSq]; grind
    have hc := Qi.normSq_add_le (by grind : (0 : Rat) ≤ (8 : Rat) / 10000000) (by grind : (0 : Rat) ≤ (3 : Rat) / 10000000) h1 h2
    have h11 : (8 : Rat) / 10000000 + (3 : Rat) / 10000000 = (11 : Rat) / 10000000 := by grind
    rw [h11] at hc; exact hc
  have hrho2_near : -((1 : Rat) / 10000000) ≤ ratPow (rhoN n) (n + kj) - e_base_rat * E_tay yj ∧
                    ratPow (rhoN n) (n + kj) - e_base_rat * E_tay yj ≤ (1 : Rat) / 10000000 := by
    rw [ratPow_add]
    have hrn := rhoN_pow_n_near_ebase hn
    have hrk_nn := ratPow_nonneg (rhoN_nonneg (n := n) (by omega)) kj
    have hrk_le1 := ratPow_le_one (rhoN_nonneg (n := n) (by omega)) (rhoN_le_one (n := n) (by omega)) kj
    have heb_nn : 0 ≤ e_base_rat := by unfold e_base_rat e_base_num e_base_den; grind
    have heb_le1 : e_base_rat ≤ 1 := by unfold e_base_rat e_base_num e_base_den; grind
    have hsp : ratPow (rhoN n) n * ratPow (rhoN n) kj - e_base_rat * E_tay yj
             = (ratPow (rhoN n) n - e_base_rat) * ratPow (rhoN n) kj + e_base_rat * (ratPow (rhoN n) kj - E_tay yj) := by grind
    have ht1 : -((3 : Rat) / 100000000) ≤ (ratPow (rhoN n) n - e_base_rat) * ratPow (rhoN n) kj ∧
               (ratPow (rhoN n) n - e_base_rat) * ratPow (rhoN n) kj ≤ (3 : Rat) / 100000000 := by
      have hsq := rat_mul_le_mul (rat_sq_le_of_abs_le hrn.1 hrn.2) (rat_sq_le_of_abs_le (by grind : -1 ≤ ratPow (rhoN n) kj) hrk_le1) (rat_sq_nonneg _) (rat_sq_nonneg _)
      exact rat_abs_le_of_sq_le (by grind : (0 : Rat) ≤ (3 : Rat) / 100000000) (by grind)
    have ht2 : -((5 : Rat) / 100000000) ≤ e_base_rat * (ratPow (rhoN n) kj - E_tay yj) ∧
               e_base_rat * (ratPow (rhoN n) kj - E_tay yj) ≤ (5 : Rat) / 100000000 := by
      have hsq := rat_mul_le_mul (rat_sq_le_of_abs_le (by grind : -1 ≤ e_base_rat) heb_le1) (rat_sq_le_of_abs_le hrho1_near.1 hrho1_near.2) (rat_sq_nonneg _) (rat_sq_nonneg _)
      exact rat_abs_le_of_sq_le (by grind : (0 : Rat) ≤ (5 : Rat) / 100000000) (by grind)
    have hsum : (3 : Rat) / 100000000 + (5 : Rat) / 100000000 ≤ (1 : Rat) / 10000000 := by grind
    rw [hsp]; grind
  have hEl := funcE_lip (Qi.normSq_pow_one (zetaN_normSq n) (n + kj)) (by grind : (0 : Rat) ≤ (11 : Rat) / 10000000) (by grind : (11 : Rat) / 10000000 ≤ (1 : Rat) / 1000) hz2_near
  have hE6 := funcE_abs_le_6 (Qi.normSq_pow_one (zetaN_normSq n) (n + kj))
  have hrho_nn := ratPow_nonneg (rhoN_nonneg (n := n) (by omega)) (n + kj)
  have hrho_le1 := ratPow_le_one (rhoN_nonneg (n := n) (by omega)) (rhoN_le_one (n := n) (by omega)) (n + kj)
  have hEtay2_abs : -((11 : Rat) / 10) ≤ e_base_rat * E_tay yj ∧ e_base_rat * E_tay yj ≤ (11 : Rat) / 10 := by
    have h1 : (1 : Rat) / 10000000 ≤ (1 : Rat) / 10 := by grind
    grind
  have hterm1 : (ratPow (rhoN n) (n + kj) - e_base_rat * E_tay yj) * funcE ((zetaN n).pow (n + kj)) ≤ 6 * ((1 : Rat) / 10000000) := by
    have hsq := rat_mul_le_mul (rat_sq_le_of_abs_le hrho2_near.1 hrho2_near.2) (rat_sq_le_of_abs_le hE6.1 hE6.2) (rat_sq_nonneg _) (rat_sq_nonneg _)
    exact rat_le_of_sq_le (Rat.mul_nonneg (by grind) (by grind)) (by grind)
  have hterm2 : (e_base_rat * E_tay yj) * (funcE ((zetaN n).pow (n + kj)) - funcE (w6 * tayQi xj)) ≤ ((11 : Rat) / 10) * (10 * ((11 : Rat) / 10000000)) := by
    have hsq := rat_mul_le_mul (rat_sq_le_of_abs_le hEtay2_abs.1 hEtay2_abs.2) (rat_sq_le_of_abs_le hEl.1 hEl.2) (rat_sq_nonneg _) (rat_sq_nonneg _)
    exact rat_le_of_sq_le (Rat.mul_nonneg (by grind) (Rat.mul_nonneg (by grind) (by grind))) (by grind)
  have hsum_eps : 6 * ((1 : Rat) / 10000000) + ((11 : Rat) / 10) * (10 * ((11 : Rat) / 10000000)) ≤ (30 : Rat) / (D_box_int : Rat) := by
    unfold D_box_int; rw [show ((11 : Rat) / 10) * (10 * ((11 : Rat) / 10000000)) = 121 / 10000000 by grind]; grind
  have hsplit : ratPow (rhoN n) (n + kj) * funcE ((zetaN n).pow (n + kj))
              = (e_base_rat * E_tay yj) * funcE (w6 * tayQi xj)
              + (ratPow (rhoN n) (n + kj) - e_base_rat * E_tay yj) * funcE ((zetaN n).pow (n + kj))
              + (e_base_rat * E_tay yj) * (funcE ((zetaN n).pow (n + kj)) - funcE (w6 * tayQi xj)) := by grind
  have hadd_div : (envGridThresh : Rat) / (D_box_int : Rat) + (30 : Rat) / (D_box_int : Rat) = (envGridThresh + 30 : Rat) / (D_box_int : Rat) := by
    simp only [Rat.div_def]; grind
  rw [hsplit]; grind

theorem rho_mul_funcE_anchor {n : Nat} (hn : 100000000 ≤ n) (j : Nat) (hj : j < K_grid_nat) :
    let kj := (j * n) / K_grid_nat
    ratPow (rhoN n) kj * funcE ((zetaN n).pow kj) ≤ (envGridThresh + 30 : Rat) / (D_box_int : Rat) ∧
    ratPow (rhoN n) (n + kj) * funcE ((zetaN n).pow (n + kj)) ≤ (envGridThresh + 30 : Rat) / (D_box_int : Rat) := by
  intro kj
  have hn1M : 1000000 ≤ n := by omega
  have hKpos : 0 < K_grid_nat := by unfold K_grid_nat; omega
  have hkj_le : kj ≤ n := by
    show (j * n) / K_grid_nat ≤ n
    have h1 : j * n < K_grid_nat * n := Nat.mul_lt_mul_of_pos_right hj (by omega)
    exact Nat.le_of_lt (Nat.div_lt_of_lt_mul h1)
  have ⟨w, hpt⟩ := checkEnvGridGo_exists envAnchorWits 0 j cert_env_grid.2 (Nat.zero_le j) (by rw [Nat.zero_add, cert_env_grid.1]; exact hj)
  unfold checkEnvAnchorWit at hpt
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpt
  rcases hpt with ⟨⟨⟨⟨⟨⟨⟨⟨hcB, hsB⟩, heB⟩, hwzB⟩, hfe1⟩, hfe2⟩, hebE⟩, hg1_ok⟩, hg2_ok⟩
  let xj : Rat := ((Int.ofNat j * 1047197 : Int) : Rat) / ((Int.ofNat K_grid_nat * 1000000 : Int) : Rat)
  let yj : Rat := ((Int.ofNat j * 1 : Int) : Rat) / ((Int.ofNat K_grid_nat * 2 : Int) : Rat)
  have hCbox : inBox w.cB (C_tay xj) := by
    rw [hcB]
    exact scalePolyBox_sound (D_scale := D_tay_int) (by decide)
      (pEvalBox_sound (Int.ofNat j * 1047197) (Int.ofNat K_grid_nat * 1000000) (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.mul_pos (Int.natCast_pos.mpr hKpos) (by decide)) polyC_int).1
      (pEvalBox_sound (Int.ofNat j * 1047197) (Int.ofNat K_grid_nat * 1000000) (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.mul_pos (Int.natCast_pos.mpr hKpos) (by decide)) polyC_int).2
  have hSbox : inBox w.sB (S_tay xj) := by
    rw [hsB]
    exact scalePolyBox_sound (D_scale := D_tay_int) (by decide)
      (pEvalBox_sound (Int.ofNat j * 1047197) (Int.ofNat K_grid_nat * 1000000) (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.mul_pos (Int.natCast_pos.mpr hKpos) (by decide)) polyS_int).1
      (pEvalBox_sound (Int.ofNat j * 1047197) (Int.ofNat K_grid_nat * 1000000) (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.mul_pos (Int.natCast_pos.mpr hKpos) (by decide)) polyS_int).2
  have hEbox : inBox w.eB (E_tay yj) := by
    rw [heB]
    exact scalePolyBox_sound (D_scale := D_etay_int) (by decide)
      (pEvalBox_sound (Int.ofNat j * 1) (Int.ofNat K_grid_nat * 2) (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.mul_pos (Int.natCast_pos.mpr hKpos) (by decide)) polyE_int).1
      (pEvalBox_sound (Int.ofNat j * 1) (Int.ofNat K_grid_nat * 2) (Int.mul_nonneg (Int.natCast_nonneg j) (by decide)) (Int.mul_pos (Int.natCast_pos.mpr hKpos) (by decide)) polyE_int).2
  have hw6_in : inQiBox w6Box w6 :=
    ⟨scalePolyBox_sound (by decide) (rat_le_refl _) (rat_le_refl _),
     scalePolyBox_sound (by decide) (rat_le_refl _) (rat_le_refl _)⟩
  have heb_in : inBox ebaseBox e_base_rat :=
    scalePolyBox_sound (by decide) (rat_le_refl _) (rat_le_refl _)
  have hwz_in : inQiBox w.wzB (w6 * tayQi xj) := by
    rw [hwzB]; exact boxQiMul_sound hw6_in ⟨hCbox, hSbox⟩
  have hfe1_in : inBox w.fe1 (funcE (tayQi xj)) := by
    rw [hfe1]; exact boxFuncE_sound (z := tayQi xj) ⟨hCbox, hSbox⟩
  have hfe2_in : inBox w.fe2 (funcE (w6 * tayQi xj)) := by
    rw [hfe2]; exact boxFuncE_sound (z := w6 * tayQi xj) hwz_in
  have hebE_in : inBox w.ebE (e_base_rat * E_tay yj) := by
    rw [hebE]; exact boxMul_sound heb_in hEbox
  have hg1_in := boxMul_sound hEbox hfe1_in
  have hg2_in := boxMul_sound hebE_in hfe2_in
  have hg1_le : E_tay yj * funcE (tayQi xj) ≤ (envGridThresh : Rat) / (D_box_int : Rat) :=
    Rat.le_trans hg1_in.2 (rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr hg1_ok) (intCast_pos (by decide)))
  have hg2_le : (e_base_rat * E_tay yj) * funcE (w6 * tayQi xj) ≤ (envGridThresh : Rat) / (D_box_int : Rat) :=
    Rat.le_trans hg2_in.2 (rat_div_le_div_of_pos (Rat.intCast_le_intCast.mpr hg2_ok) (intCast_pos (by decide)))
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  have hK_posR : (0 : Rat) < (K_grid_nat : Rat) := natCast_pos hKpos
  have hdiv_nat : kj * K_grid_nat ≤ j * n ∧ j * n < (kj + 1) * K_grid_nat := by
    have h1 := Nat.div_mul_le_self (j * n) K_grid_nat
    have h2 : j * n = K_grid_nat * kj + (j * n) % K_grid_nat := (Nat.div_add_mod (j * n) K_grid_nat).symm
    have h3 : (j * n) % K_grid_nat < K_grid_nat := Nat.mod_lt _ hKpos
    constructor
    · exact h1
    · have : (kj + 1) * K_grid_nat = K_grid_nat * kj + K_grid_nat := by rw [Nat.succ_mul, Nat.mul_comm]
      omega
  have hdiff_t : 0 ≤ (j : Rat) / (K_grid_nat : Rat) - (kj : Rat) / (n : Rat) ∧
                 (j : Rat) / (K_grid_nat : Rat) - (kj : Rat) / (n : Rat) ≤ (1 : Rat) / (n : Rat) := by
    have h1R := natCast_le_natCast hdiv_nat.1
    have h2R := natCast_le_natCast (Nat.le_of_lt hdiv_nat.2)
    rw [natCast_mul_rat, natCast_mul_rat] at h1R
    rw [natCast_mul_rat, natCast_mul_rat, natCast_succ_rat] at h2R
    exact rat_div_gap_aux hK_posR hn_pos h1R h2R
  have hxj_eq : xj = (j : Rat) / (K_grid_nat : Rat) * alpha6_rat := by
    unfold xj alpha6_rat
    simp only [Rat.intCast_mul]
    have h1 : ((Int.ofNat j : Int) : Rat) = (j : Rat) := rfl
    have h2 : ((Int.ofNat K_grid_nat : Int) : Rat) = (K_grid_nat : Rat) := rfl
    have h3 : ((1047197 : Int) : Rat) = 1047197 := rfl
    have h4 : ((1000000 : Int) : Rat) = 1000000 := rfl
    rw [h1, h2, h3, h4]
    exact rat_mul_div_mul (by grind) (by grind)
  have hyj_eq : yj = (j : Rat) / (K_grid_nat : Rat) * ((1 : Rat) / 2) := by
    unfold yj
    simp only [Rat.intCast_mul]
    have h1 : ((Int.ofNat j : Int) : Rat) = (j : Rat) := rfl
    have h2 : ((Int.ofNat K_grid_nat : Int) : Rat) = (K_grid_nat : Rat) := rfl
    have h3 : ((1 : Int) : Rat) = 1 := rfl
    have h4 : ((2 : Int) : Rat) = 2 := rfl
    rw [h1, h2, h3, h4]
    exact rat_mul_div_mul (by grind) (by grind)
  let xm : Rat := (kj : Rat) * (alpha6_rat / (n : Rat))
  let ym : Rat := (kj : Rat) * ((1 : Rat) / (2 * (n : Rat)))
  have hxm_le_xj : 0 ≤ xj - xm ∧ xj - xm ≤ (2 : Rat) / 100000000 := by
    have heq : xj - xm = ((j : Rat) / (K_grid_nat : Rat) - (kj : Rat) / (n : Rat)) * alpha6_rat := by
      rw [hxj_eq]; unfold xm; simp only [Rat.div_def]; grind
    rw [heq]
    have h1 := Rat.mul_nonneg hdiff_t.1 alpha6_nonneg
    have h2 := rat_mul_le_mul hdiff_t.2 alpha6_le_two alpha6_nonneg (rat_div_nonneg (by grind) hn_pos)
    have h3 : (1 : Rat) / (n : Rat) * 2 ≤ (2 : Rat) / 100000000 := by
      rw [Rat.div_def, Rat.div_def]
      have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
      have hinv := rat_le_of_mul_le_mul_left hn_pos (by
        have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
        have hc8 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
        have := rat_mul_le_mul_of_nonneg_right hnR (by grind : (0 : Rat) ≤ (100000000 : Rat)⁻¹)
        grind : (n : Rat) * (n : Rat)⁻¹ ≤ (n : Rat) * (100000000 : Rat)⁻¹)
      grind
    exact ⟨h1, Rat.le_trans h2 h3⟩
  have hym_le_yj : 0 ≤ yj - ym ∧ yj - ym ≤ (1 : Rat) / 100000000 := by
    have heq : yj - ym = ((j : Rat) / (K_grid_nat : Rat) - (kj : Rat) / (n : Rat)) * ((1 : Rat) / 2) := by
      rw [hyj_eq]; unfold ym
      have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
      have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
      have hc2n := Rat.mul_inv_cancel (2 * (n : Rat)) (by grind)
      have hinv : (2 * (n : Rat))⁻¹ = (2 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
      simp only [Rat.div_def]; rw [hinv]; grind
    rw [heq]
    have h1 := Rat.mul_nonneg hdiff_t.1 (by grind : (0 : Rat) ≤ (1 : Rat) / 2)
    have h2 := rat_mul_le_mul_of_nonneg_right hdiff_t.2 (by grind : (0 : Rat) ≤ (1 : Rat) / 2)
    have h3 : (1 : Rat) / (n : Rat) * ((1 : Rat) / 2) ≤ (1 : Rat) / 100000000 := by
      have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
      have hinv := rat_le_of_mul_le_mul_left hn_pos (by
        have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
        have hc8 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
        have := rat_mul_le_mul_of_nonneg_right hnR (by grind : (0 : Rat) ≤ (100000000 : Rat)⁻¹)
        grind : (n : Rat) * (n : Rat)⁻¹ ≤ (n : Rat) * (100000000 : Rat)⁻¹)
      have h12 : (1 : Rat) / 2 ≤ 1 := by grind
      have hm := rat_mul_le_mul hinv h12 (by grind : (0 : Rat) ≤ (1 : Rat) / 2) (Rat.le_of_lt (Rat.inv_pos.mpr (by grind : (0 : Rat) < 100000000)))
      simp only [Rat.div_def]; grind
    exact ⟨h1, Rat.le_trans h2 h3⟩
  have hxm0 : 0 ≤ xm := Rat.mul_nonneg (natCast_nonneg kj) (rat_div_nonneg alpha6_nonneg hn_pos)
  have hxm1 : xm ≤ ((11 : Int) : Rat) / ((10 : Int) : Rat) := by
    have h1 := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast hkj_le) (rat_div_nonneg alpha6_nonneg hn_pos)
    have hnh : (n : Rat) * (alpha6_rat / (n : Rat)) = alpha6_rat := by rw [Rat.div_def]; have := Rat.mul_inv_cancel (n : Rat) (by grind); grind
    have ha11 : alpha6_rat ≤ ((11 : Int) : Rat) / ((10 : Int) : Rat) := by unfold alpha6_rat; grind
    grind
  have hym0 : 0 ≤ ym := Rat.mul_nonneg (natCast_nonneg kj) (rat_div_nonneg (by grind) (by grind))
  have hym1 : ym ≤ ((1 : Int) : Rat) / ((2 : Int) : Rat) := by
    have h1 := rat_mul_le_mul_of_nonneg_right (natCast_le_natCast hkj_le) (rat_div_nonneg (by grind : (0 : Rat) ≤ 1) (by grind : 0 < 2 * (n : Rat)))
    have hnh : (n : Rat) * ((1 : Rat) / (2 * (n : Rat))) = (1 : Rat) / 2 := by
      have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
      have hcn := Rat.mul_inv_cancel (n : Rat) (by grind)
      have hc2n := Rat.mul_inv_cancel (2 * (n : Rat)) (by grind)
      have hinv : (2 * (n : Rat))⁻¹ = (2 : Rat)⁻¹ * (n : Rat)⁻¹ := by grind
      simp only [Rat.div_def]; rw [hinv]; grind
    have h12 : (1 : Rat) / 2 = ((1 : Int) : Rat) / ((2 : Int) : Rat) := rfl
    grind
  have hClip := pEval_lip_2 (by decide) (by decide) (by decide) cert_lip_C hxm0 hxm1 hxm_le_xj.1 (Rat.le_trans hxm_le_xj.2 (by grind))
  have hSlip := pEval_lip_2 (by decide) (by decide) (by decide) cert_lip_S hxm0 hxm1 hxm_le_xj.1 (Rat.le_trans hxm_le_xj.2 (by grind))
  have hElip := pEval_lip_2 (by decide) (by decide) (by decide) cert_lip_E hym0 hym1 hym_le_yj.1 (Rat.le_trans hym_le_yj.2 (by grind))
  have hxm_add : xm + (xj - xm) = xj := by grind
  have hym_add : ym + (yj - ym) = yj := by grind
  rw [hxm_add] at hClip hSlip; rw [hym_add] at hElip
  have htr_z := taylor_track hn1M kj hkj_le
  have htr_z2 : ((zetaN n).pow kj - tayQi xm).normSq ≤ ((2 : Rat) / 10000000) * ((2 : Rat) / 10000000) := by
    have hle : (1 : Rat) / 10000000 * xm ≤ (2 : Rat) / 10000000 := by
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hxm1 (by grind : ((11 : Int) : Rat) / ((10 : Int) : Rat) ≤ 2)) (by grind : (0 : Rat) ≤ (1 : Rat) / 10000000)
      have heq : (1 : Rat) / 10000000 * 2 = (2 : Rat) / 10000000 := by grind
      grind
    exact Rat.le_trans htr_z (rat_mul_le_mul hle hle (Rat.mul_nonneg (by grind) hxm0) (by grind))
  have htay_diff : (tayQi xm - tayQi xj).normSq ≤ ((1 : Rat) / 10000000) * ((1 : Rat) / 10000000) := by
    unfold Qi.normSq tayQi C_tay S_tay; rw [Qi.sub_re, Qi.sub_im]; simp only []
    have h1 := rat_sq_le_of_abs_le (by grind : -(2 * ((2 : Rat) / 100000000)) ≤ pEval polyC_int xm / (D_tay_int : Rat) - pEval polyC_int xj / (D_tay_int : Rat)) (by grind)
    have h2 := rat_sq_le_of_abs_le (by grind : -(2 * ((2 : Rat) / 100000000)) ≤ pEval polyS_int xm / (D_tay_int : Rat) - pEval polyS_int xj / (D_tay_int : Rat)) (by grind)
    have hc : (2 * ((2 : Rat) / 100000000)) * (2 * ((2 : Rat) / 100000000)) + (2 * ((2 : Rat) / 100000000)) * (2 * ((2 : Rat) / 100000000)) ≤ ((1 : Rat) / 10000000) * ((1 : Rat) / 10000000) := by rw [show (2 * ((2 : Rat) / 100000000)) * (2 * ((2 : Rat) / 100000000)) + (2 * ((2 : Rat) / 100000000)) * (2 * ((2 : Rat) / 100000000)) = 32 / 10000000000000000 by grind, show ((1 : Rat) / 10000000) * ((1 : Rat) / 10000000) = 1 / 100000000000000 by grind]; grind
    grind
  have hz1_near : ((zetaN n).pow kj - tayQi xj).normSq ≤ ((3 : Rat) / 10000000) * ((3 : Rat) / 10000000) := by
    have hsp : (zetaN n).pow kj - tayQi xj = ((zetaN n).pow kj - tayQi xm) + (tayQi xm - tayQi xj) := by
      apply Qi.ext <;> simp only [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im] <;> grind
    rw [hsp]
    have hc := Qi.normSq_add_le (by grind) (by grind) htr_z2 htay_diff
    have h3 : (2 : Rat) / 10000000 + (1 : Rat) / 10000000 = (3 : Rat) / 10000000 := by grind
    rw [h3] at hc; exact hc
  have htr_r := rho_track hn1M kj (by omega)
  have hrho1_near : -((5 : Rat) / 100000000) ≤ ratPow (rhoN n) kj - E_tay yj ∧ ratPow (rhoN n) kj - E_tay yj ≤ (5 : Rat) / 100000000 := by
    have h1 : (1 : Rat) / 100000000 * ym ≤ (2 : Rat) / 100000000 := by
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hym1 (by grind : ((1 : Int) : Rat) / ((2 : Int) : Rat) ≤ 2)) (by grind : (0 : Rat) ≤ (1 : Rat) / 100000000)
      have heq : (1 : Rat) / 100000000 * 2 = (2 : Rat) / 100000000 := by grind
      grind
    have hsum : (2 : Rat) / 100000000 + 2 * ((1 : Rat) / 100000000) ≤ (5 : Rat) / 100000000 := by grind
    unfold E_tay at *; grind
  exact ⟨anchor_half1_close hn hg1_le hz1_near hrho1_near, anchor_half2_close hn hg2_le hz1_near hrho1_near⟩

theorem rho_mul_funcE_le_one {n : Nat} (hn : 100000000 ≤ n) {m : Nat} (hm : m ≤ 2 * n) :
    ratPow (rhoN n) m * funcE ((zetaN n).pow m) ≤ 1 := by
  have hKpos : 0 < K_grid_nat := by unfold K_grid_nat; omega
  have hKposR : (0 : Rat) < (K_grid_nat : Rat) := natCast_pos hKpos
  have hn_pos : (0 : Rat) < (n : Rat) := natCast_pos (by omega)
  -- Common algebraic closure from anchor m0 <= m with m - m0 <= n/K + 1!
  have hclose : ∀ m0 : Nat, m0 ≤ m → (m - m0) * K_grid_nat ≤ n + K_grid_nat →
      ratPow (rhoN n) m0 * funcE ((zetaN n).pow m0) ≤ (envGridThresh + 30 : Rat) / (D_box_int : Rat) →
      ratPow (rhoN n) m * funcE ((zetaN n).pow m) ≤ 1 := by
    intro m0 hm0_le hgap hanch
    have hst := env_d_steps hn m0 (m - m0) (by omega)
    have hadd_m : m0 + (m - m0) = m := by omega
    rw [hadd_m] at hst
    have hB_nn : 0 ≤ (B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000 := by
      unfold B_up_int D_wm_int; grind
    have hd_rat : ((m - m0 : Nat) : Rat) / (n : Rat) ≤ (1 : Rat) / (K_grid_nat : Rat) + (1 : Rat) / 100000000 := by
      have hgapR := natCast_le_natCast hgap
      rw [natCast_mul_rat, natCast_add_rat] at hgapR
      have h1 : ((m - m0 : Nat) : Rat) / (n : Rat) ≤ (1 : Rat) / (K_grid_nat : Rat) + (1 : Rat) / (n : Rat) :=
        rat_div_add_aux hKposR hn_pos hgapR
      have hinv_n : (1 : Rat) / (n : Rat) ≤ (1 : Rat) / 100000000 := by
        rw [rat_div_le_iff_le_mul hn_pos]
        have hnR : (100000000 : Rat) ≤ (n : Rat) := natCast_le_natCast hn
        have hc := Rat.inv_mul_cancel (100000000 : Rat) (by grind)
        have := Rat.mul_le_mul_of_nonneg_left hnR (by grind : (0 : Rat) ≤ (1 : Rat) / 100000000)
        simp only [Rat.div_def] at this ⊢; grind
      grind
    have hmul_step : ((m - m0 : Nat) : Rat) * (((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat))
                   ≤ ((1 : Rat) / (K_grid_nat : Rat) + (1 : Rat) / 100000000) * ((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) := by
      have heq : ((m - m0 : Nat) : Rat) * (((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) / (n : Rat))
               = (((m - m0 : Nat) : Rat) / (n : Rat)) * ((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) := by
        simp only [Rat.div_def]; grind
      rw [heq]; exact rat_mul_le_mul_of_nonneg_right hd_rat hB_nn
    have hfin_num : (envGridThresh + 30 : Rat) / (D_box_int : Rat)
                  + ((1 : Rat) / (K_grid_nat : Rat) + (1 : Rat) / 100000000) * ((B_up_int : Rat) / (D_wm_int : Rat) + (1 : Rat) / 10000) ≤ 1 := by
      have hint : (envGridThresh + 30) * (100000000 * Int.ofNat K_grid_nat) + (100000000 + Int.ofNat K_grid_nat) * (B_up_int + 100)
                ≤ 100000000 * Int.ofNat K_grid_nat * D_box_int := by decide
      have hD_eq : (D_wm_int : Rat) = (D_box_int : Rat) := rfl
      rw [hD_eq]
      have hpos_all : (0 : Rat) < (100000000 : Rat) * (K_grid_nat : Rat) * (D_box_int : Rat) :=
        Rat.mul_pos (Rat.mul_pos (by grind) hKposR) (intCast_pos (by decide))
      have hK_ne : (K_grid_nat : Rat) ≠ 0 := by grind
      have h8_ne : (100000000 : Rat) ≠ 0 := by grind
      have h4_ne : (10000 : Rat) ≠ 0 := by grind
      have hB_ne : (D_box_int : Rat) ≠ 0 := by have := intCast_pos (a := D_box_int) (by decide); grind
      have hcK := Rat.mul_inv_cancel (K_grid_nat : Rat) hK_ne
      have hc8 := Rat.mul_inv_cancel (100000000 : Rat) h8_ne
      have hc4 := Rat.mul_inv_cancel (10000 : Rat) h4_ne
      have hcB := Rat.mul_inv_cancel (D_box_int : Rat) hB_ne
      have hB_eq : (D_box_int : Rat) = 100 * 10000 := by unfold D_box_int; grind
      have hintR := Rat.intCast_le_intCast.mpr hint
      simp only [Rat.intCast_add, Rat.intCast_mul] at hintR
      have hK_c : ((Int.ofNat K_grid_nat : Int) : Rat) = (K_grid_nat : Rat) := rfl
      have h8_c : ((100000000 : Int) : Rat) = 100000000 := rfl
      have h30_c : ((30 : Int) : Rat) = 30 := rfl
      have h100_c : ((100 : Int) : Rat) = 100 := rfl
      rw [hK_c, h8_c, h30_c, h100_c] at hintR
      apply rat_le_of_mul_le_mul_right hpos_all
      have halg : ∀ (eT K B Db : Rat), K ≠ 0 → Db ≠ 0 → Db = 100 * 10000 →
          ((eT + 30) / Db + (1 / K + 1 / 100000000) * (B / Db + 1 / 10000)) * (100000000 * K * Db)
          = (eT + 30) * (100000000 * K) + (100000000 + K) * (B + 100) := by
        intro eT K B Db hKn hDbn hDbv
        have cK := Rat.mul_inv_cancel K hKn
        have c8 := Rat.mul_inv_cancel (100000000 : Rat) (by grind)
        have c4 := Rat.mul_inv_cancel (10000 : Rat) (by grind)
        have cDb := Rat.mul_inv_cancel Db hDbn
        simp only [Rat.div_def]; grind
      rw [halg _ _ _ _ hK_ne hB_ne hB_eq]; grind
    grind
  by_cases hhalf : m < n
  · let j := (K_grid_nat * m) / n
    have hj_lt : j < K_grid_nat := by
      show (K_grid_nat * m) / n < K_grid_nat
      have h1 : K_grid_nat * m < n * K_grid_nat := by
        have := Nat.mul_lt_mul_of_pos_left hhalf hKpos; rw [Nat.mul_comm n K_grid_nat]; exact this
      exact Nat.div_lt_of_lt_mul h1
    let m0 := (j * n) / K_grid_nat
    have hjn_le : j * n ≤ K_grid_nat * m := Nat.div_mul_le_self (K_grid_nat * m) n
    have hm0_le : m0 ≤ m := by
      show (j * n) / K_grid_nat ≤ m
      have h1 : j * n < (m + 1) * K_grid_nat := by
        have : (m + 1) * K_grid_nat = K_grid_nat * m + K_grid_nat := by rw [Nat.succ_mul, Nat.mul_comm]
        omega
      have h2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (m + 1) K_grid_nat] at h1; exact h1 : j * n < K_grid_nat * (m + 1))
      omega
    have hgap : (m - m0) * K_grid_nat ≤ n + K_grid_nat := by
      have h1 : K_grid_nat * m < (j + 1) * n := by
        have hdm : n * j + (K_grid_nat * m) % n = K_grid_nat * m := Nat.div_add_mod (K_grid_nat * m) n
        have hrm := Nat.mod_lt (K_grid_nat * m) (by omega : 0 < n)
        have : (j + 1) * n = n * j + n := by rw [Nat.succ_mul, Nat.mul_comm]
        omega
      have h2 : j * n < (m0 + 1) * K_grid_nat := by
        have hdm : K_grid_nat * m0 + (j * n) % K_grid_nat = j * n := Nat.div_add_mod (j * n) K_grid_nat
        have hrm := Nat.mod_lt (j * n) hKpos
        have : (m0 + 1) * K_grid_nat = K_grid_nat * m0 + K_grid_nat := by rw [Nat.succ_mul, Nat.mul_comm]
        omega
      have h3 : (m - m0) * K_grid_nat + m0 * K_grid_nat = m * K_grid_nat := by rw [← Nat.add_mul, Nat.sub_add_cancel hm0_le]
      have h4 : (j + 1) * n = j * n + n := by rw [Nat.succ_mul]
      have h5 : (m0 + 1) * K_grid_nat = m0 * K_grid_nat + K_grid_nat := by rw [Nat.succ_mul]
      have h6 : m * K_grid_nat = K_grid_nat * m := Nat.mul_comm m K_grid_nat
      omega
    exact hclose m0 hm0_le hgap (rho_mul_funcE_anchor hn j hj_lt).1
  · let r := m - n
    have hr_le : r ≤ n := by omega
    by_cases htop : r < n
    · let j := (K_grid_nat * r) / n
      have hj_lt : j < K_grid_nat := by
        show (K_grid_nat * r) / n < K_grid_nat
        have h1 : K_grid_nat * r < n * K_grid_nat := by
          have := Nat.mul_lt_mul_of_pos_left htop hKpos; rw [Nat.mul_comm n K_grid_nat]; exact this
        exact Nat.div_lt_of_lt_mul h1
      let kj := (j * n) / K_grid_nat
      have hjn_le : j * n ≤ K_grid_nat * r := Nat.div_mul_le_self (K_grid_nat * r) n
      have hkj_le : kj ≤ r := by
        show (j * n) / K_grid_nat ≤ r
        have h1 : j * n < (r + 1) * K_grid_nat := by
          have : (r + 1) * K_grid_nat = K_grid_nat * r + K_grid_nat := by rw [Nat.succ_mul, Nat.mul_comm]
          omega
        have h2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (r + 1) K_grid_nat] at h1; exact h1 : j * n < K_grid_nat * (r + 1))
        omega
      have hgap : (m - (n + kj)) * K_grid_nat ≤ n + K_grid_nat := by
        have h1 : K_grid_nat * r < (j + 1) * n := by
          have hdm : n * j + (K_grid_nat * r) % n = K_grid_nat * r := Nat.div_add_mod (K_grid_nat * r) n
          have hrm := Nat.mod_lt (K_grid_nat * r) (by omega : 0 < n)
          have : (j + 1) * n = n * j + n := by rw [Nat.succ_mul, Nat.mul_comm]
          omega
        have h2 : j * n < (kj + 1) * K_grid_nat := by
          have hdm : K_grid_nat * kj + (j * n) % K_grid_nat = j * n := Nat.div_add_mod (j * n) K_grid_nat
          have hrm := Nat.mod_lt (j * n) hKpos
          have : (kj + 1) * K_grid_nat = K_grid_nat * kj + K_grid_nat := by rw [Nat.succ_mul, Nat.mul_comm]
          omega
        have heq_sub : m - (n + kj) = r - kj := by omega
        rw [heq_sub]
        have h3 : (r - kj) * K_grid_nat + kj * K_grid_nat = r * K_grid_nat := by rw [← Nat.add_mul, Nat.sub_add_cancel hkj_le]
        have h4 : (j + 1) * n = j * n + n := by rw [Nat.succ_mul]
        have h5 : (kj + 1) * K_grid_nat = kj * K_grid_nat + K_grid_nat := by rw [Nat.succ_mul]
        have h6 : r * K_grid_nat = K_grid_nat * r := Nat.mul_comm r K_grid_nat
        omega
      exact hclose (n + kj) (by omega) hgap (rho_mul_funcE_anchor hn j hj_lt).2
    · -- m = 2*n, use j = K_grid_nat - 1!
      let j := K_grid_nat - 1
      have hj_lt : j < K_grid_nat := by omega
      let kj := (j * n) / K_grid_nat
      have hkj_le : kj ≤ n := by
        show (j * n) / K_grid_nat ≤ n
        have h1 : j * n < K_grid_nat * n := Nat.mul_lt_mul_of_pos_right hj_lt (by omega)
        exact Nat.le_of_lt (Nat.div_lt_of_lt_mul h1)
      have hgap : (m - (n + kj)) * K_grid_nat ≤ n + K_grid_nat := by
        have hm_eq : m = 2 * n := by omega
        have heq_sub : m - (n + kj) = n - kj := by omega
        rw [heq_sub]
        have h2 : j * n < (kj + 1) * K_grid_nat := by
          have hdm : K_grid_nat * kj + (j * n) % K_grid_nat = j * n := Nat.div_add_mod (j * n) K_grid_nat
          have hrm := Nat.mod_lt (j * n) hKpos
          have : (kj + 1) * K_grid_nat = K_grid_nat * kj + K_grid_nat := by rw [Nat.succ_mul, Nat.mul_comm]
          omega
        have h3 : (n - kj) * K_grid_nat + kj * K_grid_nat = n * K_grid_nat := by rw [← Nat.add_mul, Nat.sub_add_cancel hkj_le]
        have h4 : K_grid_nat * n = j * n + n := by
          have hK : K_grid_nat = j + 1 := by omega
          rw [hK, Nat.succ_mul]
        have h5 : (kj + 1) * K_grid_nat = kj * K_grid_nat + K_grid_nat := by rw [Nat.succ_mul]
        have h6 : n * K_grid_nat = K_grid_nat * n := Nat.mul_comm n K_grid_nat
        omega
      exact hclose (n + kj) (by omega) hgap (rho_mul_funcE_anchor hn j hj_lt).2

theorem zetaN_pow_hex1_weight {n : Nat} (hn : 1000000 ≤ n) {m : Nat} (hm : m ≤ n) :
    0 ≤ 24 * ((zetaN n).pow m).re + 14 * ((zetaN n).pow m).im - 24 := by
  have hq := zetaN_pow_hex1 hn hm
  have hns := Qi.normSq_pow_one (zetaN_normSq n) m
  unfold Qi.normSq at hns
  have h1mr : 0 ≤ 1 - ((zetaN n).pow m).re := by grind
  have hlin : 144 * (1 - ((zetaN n).pow m).re) ≤ 49 * (1 + ((zetaN n).pow m).re) := by
    have hc2 := Rat.mul_inv_cancel (2 : Rat) (by grind)
    have h2r : 1 < 2 * ((zetaN n).pow m).re := by
      have := hq.1; rw [Rat.div_def] at this; grind
    grind
  have hsq : (12 * (1 - ((zetaN n).pow m).re)) * (12 * (1 - ((zetaN n).pow m).re))
           ≤ (7 * ((zetaN n).pow m).im) * (7 * ((zetaN n).pow m).im) := by
    have hm := rat_mul_le_mul_of_nonneg_right hlin h1mr
    have him2 : ((zetaN n).pow m).im * ((zetaN n).pow m).im = (1 + ((zetaN n).pow m).re) * (1 - ((zetaN n).pow m).re) := by grind
    grind
  have hle := rat_le_of_sq_le (by have := hq.2.2.1; grind) hsq
  grind


/-! ## Section 6: Generic Laplace-Tilted Leaf Verification & Dual-Cone Master Assembly (P=6, R=36, lam=1/2, Hybrid Plain + Selective 3x3 PSD3W) -/

def checkCertLeaf : Nat → List (Option ConeData) → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | _, [], [], [], [], [], [], [], [], [] => true
  | r, c1 :: cs, wp1 :: wps, wm1 :: wms, u1 :: us, v1 :: vs, a1 :: as, b1 :: bs, ue1 :: ues, ve1 :: ves =>
    let baseOk :=
      decide ((0 : Int) ≤ wp1) &&
      decide ((0 : Int) ≤ wm1) &&
      decide (u1 * u1 + v1 * v1 ≤ (2 * wm1) * (2 * wm1)) &&
      decide (ue1 = u1 - a1) &&
      decide (ve1 = v1 - b1)
    let coneOk := match c1 with
      | none => decide (a1 = 0) && decide (b1 = 0)
      | some cd =>
        decide ((0 : Int) < cd.d1) &&
        decide ((0 : Int) < cd.d2) &&
        decide (cd.x1 * cd.x1 + cd.y1 * cd.y1 = cd.d1 * cd.d1) &&
        decide (cd.x2 * cd.x2 + cd.y2 * cd.y2 = cd.d2 * cd.d2) &&
        decide ((0 : Int) < cd.x1 * cd.y2 - cd.y1 * cd.x2) &&
        decide (2 * wp1 * cd.d1 ≤ a1 * cd.x1 + b1 * cd.y1) &&
        decide (2 * wp1 * cd.d2 ≤ a1 * cd.x2 + b1 * cd.y2)
    baseOk && coneOk && checkCertLeaf (r + 1) cs wps wms us vs as bs ues ves
  | _, _, _, _, _, _, _, _, _, _ => false

def conesHold (F : Nat → Qi) : Nat → List (Option ConeData) → Prop
  | _, [] => True
  | r, none :: cs => conesHold F (r + 1) cs
  | r, some cd :: cs => inCone cd.x1 cd.y1 cd.x2 cd.y2 (F r * F r) ∧ conesHold F (r + 1) cs

def sumWpFreeInt : List (Option ConeData) → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | none :: cs, wp1 :: wps => wp1 + sumWpFreeInt cs wps
  | some _ :: cs, _ :: wps => sumWpFreeInt cs wps

def sumWpIabsInt : List (Option ConeData) → List Int → List Int → Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | none :: cs, wp1 :: wps, ub :: ubs => wp1 * ub + sumWpIabsInt cs wps ubs
  | some _ :: cs, _ :: wps, _ :: ubs => sumWpIabsInt cs wps ubs

def sumBI_lapInt : List Int → List Int → List Int → List Int → Int
  | [], _, _, _ => 0
  | _, [], _, _ => 0
  | _, _, [], _ => 0
  | _, _, _, [] => 0
  | u :: us, v :: vs, ir :: irs, ii :: iis => u * ir + v * ii + sumBI_lapInt us vs irs iis

def sumUvAbsInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | u :: us, v :: vs => Int.ofNat u.natAbs + Int.ofNat v.natAbs + sumUvAbsInt us vs

def checkCertLeafPsd : Nat → List (Option ConeData) → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | _, [], [], [], [], [], [], [], [], [], [], [], [] => true
  | r, c1 :: cs, wp1 :: wps, wm1 :: wms, u1 :: us, v1 :: vs, s1 :: srs, p1 :: ps, q1 :: qs, a1 :: as, b1 :: bs, ue1 :: ues, ve1 :: ves =>
    let baseOk :=
      decide ((0 : Int) ≤ wp1) &&
      decide ((0 : Int) ≤ wm1) &&
      decide ((0 : Int) ≤ s1) &&
      decide (ue1 = u1 - a1) &&
      decide (ve1 = v1 - b1)
    let psdOk :=
      (decide (s1 = 0) && decide (p1 = 0) && decide (q1 = 0) && decide (u1 * u1 + v1 * v1 ≤ (2 * wm1) * (2 * wm1))) ||
      (decide ((0 : Int) < 2 * s1) &&
       decide ((0 : Int) < (2 * s1) * (4 * wm1 - 2 * u1) - p1 * p1) &&
       decide ((0 : Int) ≤ det3Int s1 p1 q1 wm1 u1 v1))
    let coneOk := match c1 with
      | none => decide (a1 = 0) && decide (b1 = 0)
      | some cd =>
        decide ((0 : Int) < cd.d1) &&
        decide ((0 : Int) < cd.d2) &&
        decide (cd.x1 * cd.x1 + cd.y1 * cd.y1 = cd.d1 * cd.d1) &&
        decide (cd.x2 * cd.x2 + cd.y2 * cd.y2 = cd.d2 * cd.d2) &&
        decide ((0 : Int) < cd.x1 * cd.y2 - cd.y1 * cd.x2) &&
        decide (2 * wp1 * cd.d1 ≤ a1 * cd.x1 + b1 * cd.y1) &&
        decide (2 * wp1 * cd.d2 ≤ a1 * cd.x2 + b1 * cd.y2)
    baseOk && psdOk && coneOk && checkCertLeafPsd (r + 1) cs wps wms us vs srs ps qs as bs ues ves
  | _, _, _, _, _, _, _, _, _, _, _, _, _ => false

def w0effInt (cert : LeafCert) : Int :=
  match cert.psd with
  | none => cert.w0_num
  | some pd => cert.w0_num + pd.Wmax_num + sumListInt pd.sr_num

def checkRatioInt (NUM DEN : Int) (cert : LeafCert) : Bool :=
  let sw := sumWpFreeInt cert.cones cert.wp_num
  let su := sumUvAbsInt cert.u_eff_num cert.v_eff_num
  let swI := sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list
  let bi := sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list
  let w0eff := w0effInt cert
  let mFin := 100 * cert.M_base_num + cert.delta_M_num
  let lhs13 := 10000000 * mFin
  let rhs13 :=
    2 * (10000000 * mFin - w0eff * I0_ub_int - 2 * swI + bi)
    - 20 * w0eff
    - 80 * sw
    - 40 * su
    - (10 * mFin + 20 * sw + 10 * su)
  decide ((0 : Int) ≤ sw) &&
  decide ((0 : Int) ≤ su) &&
  decide (DEN * lhs13 ≤ NUM * rhs13)

def checkLeaf (NUM DEN : Int) (cert : LeafCert) : Bool :=
  let sw := sumWpFreeInt cert.cones cert.wp_num
  let w0eff := w0effInt cert
  let psdAndCertOk := match cert.psd with
    | none =>
      checkCertLeaf 1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num
    | some pd =>
      decide (pd.sr_num.length = R_max_nat) &&
      decide (pd.pr_num.length = R_max_nat) &&
      decide (pd.qr_num.length = R_max_nat) &&
      checkCertLeafPsd 1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num pd.sr_num pd.pr_num pd.qr_num cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num &&
      checkTrigArcGen D_coeff_int 12 7 (-24) pd.D_pqW pd.Wmax_num pd.PW pd.QW (negList pd.pr_num) (negList pd.qr_num)
  decide ((0 : Int) < w0eff) &&
  decide ((0 : Int) < cert.M_base_num) &&
  decide ((0 : Int) ≤ cert.delta_M_num) &&
  decide (cert.wp_num.length = R_max_nat) &&
  decide (cert.wm_num.length = R_max_nat) &&
  decide (cert.u_eff_num.length = R_max_nat) &&
  decide (cert.v_eff_num.length = R_max_nat) &&
  psdAndCertOk &&
  checkTrigArcReal cert.D_pqK cert.w0_num cert.PKr cert.QKr cert.wp_num cert.wm_num &&
  checkTrigArcGLaplace cert w0eff sw &&
  checkRatioInt NUM DEN cert

theorem L0_sq_eq (A : List Nat) (rho : Rat) :
    sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b)))
    = sumListRat A (fun a => ratPow rho a) * sumListRat A (fun b => ratPow rho b) := by
  have h1 : ∀ a, sumListRat A (fun b => ratPow rho (a + b))
               = ratPow rho a * sumListRat A (fun b => ratPow rho b) := by
    intro a
    rw [show (fun b => ratPow rho (a + b)) = (fun b => ratPow rho a * ratPow rho b) from funext (fun b => ratPow_add rho a b)]
    exact sumListRat_mul_left _ A _
  rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b)))
         = (fun a => ratPow rho a * sumListRat A (fun b => ratPow rho b)) from funext h1]
  have hmr : ∀ (L : List Nat) (c : Rat), sumListRat L (fun a => ratPow rho a * c) = sumListRat L (fun a => ratPow rho a) * c := by
    intro L c; induction L with
    | nil => simp [sumListRat]
    | cons a rest ih => simp only [sumListRat]; rw [ih]; grind
  exact hmr A (sumListRat A (fun b => ratPow rho b))

theorem expSum_weighted_normSq (A : List Nat) (rho : Rat) {z : Qi} (hz : z.normSq = 1) (r : Nat) :
    (sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)).normSq
    = sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re)) := by
  have h1 : (sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)).normSq
          = Qi.dot (sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)) (sumListQi A (fun b => (Qi.smul rho (z.pow r)).pow b)) := rfl
  rw [h1, sumListQi_dot_left]
  have h2 : ∀ a, Qi.dot ((Qi.smul rho (z.pow r)).pow a) (sumListQi A (fun b => (Qi.smul rho (z.pow r)).pow b))
               = sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re) := by
    intro a
    rw [sumListQi_dot_right]
    have h3 : ∀ b, Qi.dot ((Qi.smul rho (z.pow r)).pow a) ((Qi.smul rho (z.pow r)).pow b)
                 = ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re := by
      intro b
      rw [Qi.pow_smul, Qi.pow_smul, Qi.dot_smul, ← ratPow_add]
      rw [Qi.pow_diff_re (Qi.normSq_pow_one hz r) a b, ← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
    rw [show (fun b => Qi.dot ((Qi.smul rho (z.pow r)).pow a) ((Qi.smul rho (z.pow r)).pow b))
           = (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re) from funext h3]
  rw [show (fun a => Qi.dot ((Qi.smul rho (z.pow r)).pow a) (sumListQi A (fun b => (Qi.smul rho (z.pow r)).pow b)))
         = (fun a => sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r).re)) from funext h2]

theorem L0_sq_laplace_bound {n : Nat} (hn : 100000000 ≤ n) (A : List Nat) (hA_le : ∀ a ∈ A, a ≤ n)
    (nu twoA : Nat → Nat)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0)) :
    sumListRat A (fun a => sumListRat A (fun b => ratPow (rhoN n) (a + b)))
    ≤ 2 * ((I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 1000000) * (n : Rat)
      + sumRangeRat (fun m => (nu m : Rat) * ratPow (rhoN n) m) (2 * n + 1) := by
  let w0 : Qi := Qi.smul (rhoN n) Qi.one
  have hw0_pow : ∀ m : Nat, w0.pow m = ⟨ratPow (rhoN n) m, 0⟩ := by
    intro m; unfold w0; rw [Qi.pow_smul, Qi.one_pow]; unfold Qi.smul Qi.one; simp
  have hL0_eq : sumListRat A (fun a => sumListRat A (fun b => ratPow (rhoN n) (a + b)))
              = (sumListQi A (fun a => w0.pow a) * sumListQi A (fun b => w0.pow b)).re := by
    have hre : ∀ L : List Nat, (sumListQi L (fun a => w0.pow a)).re = sumListRat L (fun a => ratPow (rhoN n) a) := by
      intro L; induction L with
      | nil => rfl
      | cons a rest ih => simp only [sumListQi, sumListRat, Qi.add_re]; rw [hw0_pow a, ih]
    have him : ∀ L : List Nat, (sumListQi L (fun a => w0.pow a)).im = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons a rest ih => simp only [sumListQi, Qi.add_im]; rw [hw0_pow a, ih]; grind
    rw [Qi.mul_re, hre A, him A]
    have hprod : sumListRat A (fun a => sumListRat A (fun b => ratPow (rhoN n) (a + b)))
               = sumListRat A (fun a => ratPow (rhoN n) a) * sumListRat A (fun b => ratPow (rhoN n) b) := by
      have h1 : ∀ a, sumListRat A (fun b => ratPow (rhoN n) (a + b))
                   = ratPow (rhoN n) a * sumListRat A (fun b => ratPow (rhoN n) b) := by
        intro a
        rw [show (fun b => ratPow (rhoN n) (a + b)) = (fun b => ratPow (rhoN n) a * ratPow (rhoN n) b) from funext (fun b => ratPow_add (rhoN n) a b)]
        exact sumListRat_mul_left _ A _
      rw [show (fun a => sumListRat A (fun b => ratPow (rhoN n) (a + b)))
             = (fun a => ratPow (rhoN n) a * sumListRat A (fun b => ratPow (rhoN n) b)) from funext h1]
      have hmr : ∀ (L : List Nat) (c : Rat), sumListRat L (fun a => ratPow (rhoN n) a * c) = sumListRat L (fun a => ratPow (rhoN n) a) * c := by
        intro L c; induction L with
        | nil => simp [sumListRat]
        | cons a rest ih => simp only [sumListRat]; rw [ih]; grind
      exact hmr A (sumListRat A (fun b => ratPow (rhoN n) b))
    grind
  rw [hL0_eq, ← sumListQi_flatMap_add A w0]
  have hbound_fm : ∀ x ∈ A.flatMap (fun a => A.map (fun b => a + b)), x < 2 * n + 1 := by
    intro x hx
    rcases List.mem_flatMap.mp hx with ⟨a, ha, hmb⟩
    rcases List.mem_map.mp hmb with ⟨b, hb, hab⟩
    have ha' := hA_le a ha; have hb' := hA_le b hb; omega
  rw [← histogram_sumRangeQi (2 * n + 1) (A.flatMap (fun a => A.map (fun b => a + b))) hbound_fm (fun m => w0.pow m)]
  have hre_range : ∀ (f : Nat → Qi) (N : Nat), (sumRangeQi f N).re = sumRangeRat (fun m => (f m).re) N := by
    intro f N; induction N with
    | zero => rfl
    | succ N ih => simp only [sumRangeQi, sumRangeRat, Qi.add_re, ih]
  rw [hre_range]
  have hterm : ∀ m < 2 * n + 1,
      (Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (w0.pow m)).re
      ≤ (if m ≤ n then 2 * ratPow (rhoN n) m else 0) + (nu m : Rat) * ratPow (rhoN n) m := by
    intro m hm
    rw [hw0_pow, hrep_id m (by omega)]
    unfold Qi.smul; simp only []
    have hr_nn := ratPow_nonneg (rhoN_nonneg (n := n) (by omega)) m
    by_cases hmn : m ≤ n
    · simp only [hmn, ↓reduceIte]
      have h2a_nn : 0 ≤ (twoA m : Rat) * ratPow (rhoN n) m := Rat.mul_nonneg (natCast_nonneg _) hr_nn
      grind
    · simp only [hmn, ↓reduceIte]; grind
  have hsum_le := sumRangeRat_le (2 * n + 1) hterm
  rw [sumRangeRat_add] at hsum_le
  have hsplit_rat : sumRangeRat (fun m => if m ≤ n then 2 * ratPow (rhoN n) m else 0) (2 * n + 1)
                  = 2 * sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1) := by
    have hge : ∀ k : Nat, sumRangeRat (fun m => if m ≤ n then 2 * ratPow (rhoN n) m else 0) (n + 1 + k)
                        = 2 * sumRangeRat (fun m => ratPow (rhoN n) m) (n + 1) := by
      intro k; induction k with
      | zero =>
        have hlo : ∀ j : Nat, j ≤ n + 1 → sumRangeRat (fun m => if m ≤ n then 2 * ratPow (rhoN n) m else 0) j
                                         = 2 * sumRangeRat (fun m => ratPow (rhoN n) m) j := by
          intro j hj; induction j with
          | zero => simp [sumRangeRat]
          | succ j' ihj =>
            simp only [sumRangeRat, ihj (by omega)]
            have hle : j' ≤ n := by omega
            simp only [hle, ↓reduceIte]; grind
        simpa using hlo (n + 1) (Nat.le_refl _)
      | succ k' ihk =>
        have hs : n + 1 + (k' + 1) = (n + 1 + k') + 1 := by omega
        rw [hs, sumRangeRat, ihk]
        have hgt : ¬(n + 1 + k' ≤ n) := by omega
        simp only [hgt, ↓reduceIte]; grind
    have heq : 2 * n + 1 = n + 1 + n := by omega
    rw [heq]; exact hge n
  rw [hsplit_rat] at hsum_le
  have hS0 := S0_laplace_bound hn
  grind

theorem chain_step_none_alg {lhs diff rest wp wm dotA dotSn dotNu dotDn gTot gRest
    wpC swR sumNuRho k eps4 n wpI swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ wpC * (sumNuRho + k + eps4 * n) + 4 * n * wpI)
    (hwm : -wm ≤ dotA)
    (hdot : dotA = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps4 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ swR * (sumNuRho + k + eps4 * n) + 4 * n * swIR - 2 * n * biR + (eps4 * n + k) * uvR - gRest) :
    lhs ≤ (wpC + swR) * (sumNuRho + k + eps4 * n) + 4 * n * (wpI + swIR) - 2 * n * (bi1 + biR) + (eps4 * n + k) * (uv1 + uvR) - gTot := by
  grind

theorem chain_step_some_alg {lhs diff rest wp wm dotA dotC dotE dotSn dotNu dotDn gTot gRest
    swR sumNuRho k eps4 n swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ dotA)
    (hwm : -wm ≤ -dotC)
    (hsub : dotA - dotC = dotE)
    (hdot : dotE = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps4 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ swR * (sumNuRho + k + eps4 * n) + 4 * n * swIR - 2 * n * biR + (eps4 * n + k) * uvR - gRest) :
    lhs ≤ swR * (sumNuRho + k + eps4 * n) + 4 * n * swIR - 2 * n * (bi1 + biR) + (eps4 * n + k) * (uv1 + uvR) - gTot := by
  grind

theorem chain_wp_none_bound {n : Nat} {Fr Sn Ia nuHat Dn : Qi} {sumNuRho k : Rat} {wp1 ub1 : Int}
    (hwp_nn : (0 : Int) ≤ wp1) (hk_nn : 0 ≤ k) (hsumNuRho_nn : 0 ≤ sumNuRho)
    (hFsq : Fr * Fr = Qi.smul 2 Sn + nuHat - Dn)
    (hSn_Ia : (Sn - Qi.smul (n : Rat) Ia).normSq ≤ (((2 : Rat) / 1000000) * (n : Rat)) * (((2 : Rat) / 1000000) * (n : Rat)))
    (hIa_ns : Ia.normSq ≤ ((ub1 : Rat) / (D_I_int : Rat)) * ((ub1 : Rat) / (D_I_int : Rat)))
    (hub_nn : 0 ≤ (ub1 : Rat) / (D_I_int : Rat))
    (hnu_ns : nuHat.normSq ≤ sumNuRho * sumNuRho)
    (hD_ns : Dn.normSq ≤ k * k) :
    ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * Fr.normSq
    ≤ ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (sumNuRho + k + ((4 : Rat) / 1000000) * (n : Rat))
    + 4 * (n : Rat) * (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
  have hSn_ns : Sn.normSq ≤ ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((2 : Rat) / 1000000) * (n : Rat)) *
                            ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((2 : Rat) / 1000000) * (n : Rat)) := by
    have hsp : Sn = Qi.smul (n : Rat) Ia + (Sn - Qi.smul (n : Rat) Ia) := by
      apply Qi.ext <;> simp only [Qi.add_re, Qi.add_im, Qi.sub_re, Qi.sub_im] <;> grind
    rw [hsp]
    have h1 : (Qi.smul (n : Rat) Ia).normSq ≤ ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat))) * ((n : Rat) * ((ub1 : Rat) / (D_I_int : Rat))) := by
      rw [Qi.normSq_smul_rat]
      have := Rat.mul_le_mul_of_nonneg_left hIa_ns (rat_sq_nonneg (n : Rat)); grind
    exact Qi.normSq_add_le (Rat.mul_nonneg (natCast_nonneg n) hub_nn) (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (2 : Rat) / 1000000) (natCast_nonneg n)) h1 hSn_Ia
  have h2Sn_ns : (Qi.smul 2 Sn).normSq ≤ (2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((4 : Rat) / 1000000) * (n : Rat)) *
                                         (2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((4 : Rat) / 1000000) * (n : Rat)) := by
    rw [Qi.normSq_smul]
    have h22 : 2 * ((2 : Rat) / 1000000) = (4 : Rat) / 1000000 := by grind
    have := Rat.mul_le_mul_of_nonneg_left hSn_ns (by grind : (0 : Rat) ≤ 2 * 2); grind
  have h2sn_nn : 0 ≤ 2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((4 : Rat) / 1000000) * (n : Rat) := by
    have := Rat.mul_nonneg (natCast_nonneg n) hub_nn
    have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (4 : Rat) / 1000000) (natCast_nonneg n); grind
  have h12 := Qi.normSq_add_le h2sn_nn hsumNuRho_nn h2Sn_ns hnu_ns
  have h123 := Qi.normSq_sub_le (by grind) hk_nn h12 hD_ns
  rw [← hFsq, Qi.normSq_mul] at h123
  have hF_le := rat_le_of_sq_le (by grind : 0 ≤ 2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)) + ((4 : Rat) / 1000000) * (n : Rat) + sumNuRho + k) h123
  have hcoeff_nn : 0 ≤ ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) :=
    rat_div_nonneg (intCast_nonneg (by omega)) (intCast_pos (by decide))
  have hmul := Rat.mul_le_mul_of_nonneg_left hF_le hcoeff_nn
  have hterm_eq : ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (2 * (n : Rat) * ((ub1 : Rat) / (D_I_int : Rat)))
                = 4 * (n : Rat) * (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
    have h1 := Rat.mul_inv_cancel (D_coeff_int : Rat) (by have := intCast_pos (a := D_coeff_int) (by decide); grind)
    have h2 := Rat.mul_inv_cancel (D_I_int : Rat) (by have := intCast_pos (a := D_I_int) (by decide); grind)
    have h3 := Rat.mul_inv_cancel ((D_coeff_int : Rat) * (D_I_int : Rat)) (by have := intCast_pos (a := D_coeff_int) (by decide); have := intCast_pos (a := D_I_int) (by decide); grind)
    have hinv : ((D_coeff_int : Rat) * (D_I_int : Rat))⁻¹ = (D_coeff_int : Rat)⁻¹ * (D_I_int : Rat)⁻¹ := by grind
    simp only [Rat.intCast_mul, Rat.div_def]; have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c, hinv]; grind
  grind

theorem fourier_freq_chain_laplace {n : Nat} (hn : 100000000 ≤ n) (A : List Nat)
    (hA_le : ∀ a ∈ A, a ≤ n)
    (nu twoA : Nat → Nat)
    (hsumTwoA : sumRangeNat twoA (2 * n + 1) ≤ A.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0)) :
    let z := zetaN n
    let rho := rhoN n
    let F := fun r => sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)
    let k := (A.length : Rat)
    let sumNuRho := sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
    ∀ (r0 : Nat) (cs : List (Option ConeData)) (wps wms us vs as bs ues ves irs iis ubs : List Int),
      checkCertLeaf r0 cs wps wms us vs as bs ues ves = true →
      checkITable r0 irs iis ubs = true →
      irs.length = wps.length →
      conesHold F r0 cs →
      (∀ idx, idx < wps.length → 1 ≤ r0 + idx ∧ r0 + idx ≤ R_max_nat) →
      (sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) wps wms)))
      ≤ (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) * (sumNuRho + k + ((4 : Rat) / 1000000) * (n : Rat))
      + 4 * (n : Rat) * ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      - 2 * (n : Rat) * ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      + (((4 : Rat) / 1000000) * (n : Rat) + k) * ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat))
      - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) ues ves) (2 * n + 1) := by
  intro z rho F k sumNuRho r0 cs
  induction cs generalizing r0 with
  | nil =>
    intro wps wms us vs as bs ues ves irs iis ubs hchk hIt _ _ _
    cases wps with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases wms with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases us with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases vs with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases as with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases bs with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases ues with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    cases ves with | cons _ _ => simp [checkCertLeaf] at hchk | nil =>
    have hL : sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) [] [])) = 0 := by
      have h0 : ∀ (L : List Nat) (a : Nat), sumListRat L (fun b => ratPow rho (a + b) * 0) = 0 := by
        intro L a; induction L with | nil => rfl | cons x xs ih => simp only [sumListRat]; rw [ih]; grind
      simp only [kernelKGo]
      rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b) * 0)) = (fun _ => 0) from funext (h0 A)]
      simp [sumListRat_const]
    have hR : sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) [] []) (2 * n + 1) = 0 := by
      have hz : ∀ N, sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * 0) N = 0 := by
        intro N; induction N with | zero => rfl | succ N ih => simp [sumRangeRat]; grind
      simpa [funcGGo] using hz (2 * n + 1)
    rw [hL, hR]
    simp [sumWpFreeInt, sumWpIabsInt, sumBI_lapInt, sumUvAbsInt, Rat.div_def]; grind
  | cons c1 cs ih =>
    intro wps wms us vs as bs ues ves irs iis ubs hchk hIt hlenIr hcones hbd
    cases wps with | nil => simp [checkCertLeaf] at hchk | cons wp1 wps =>
    cases wms with | nil => simp [checkCertLeaf] at hchk | cons wm1 wms =>
    cases us with | nil => simp [checkCertLeaf] at hchk | cons u1 us =>
    cases vs with | nil => simp [checkCertLeaf] at hchk | cons v1 vs =>
    cases as with | nil => simp [checkCertLeaf] at hchk | cons a1 as =>
    cases bs with | nil => simp [checkCertLeaf] at hchk | cons b1 bs =>
    cases ues with | nil => simp [checkCertLeaf] at hchk | cons ue1 ues =>
    cases ves with | nil => simp [checkCertLeaf] at hchk | cons ve1 ves =>
    cases irs with | nil => simp at hlenIr | cons ir1 irs =>
    cases iis with | nil => simp [checkITable] at hIt | cons ii1 iis =>
    cases ubs with | nil => simp [checkITable] at hIt | cons ub1 ubs =>
    have hlenIr_rest : irs.length = wps.length := by simp at hlenIr; exact hlenIr
    unfold checkCertLeaf at hchk
    simp only [Bool.and_eq_true] at hchk
    have hbase := hchk.1.1
    have hconeChk := hchk.1.2
    have hrestChk := hchk.2
    simp only [decide_eq_true_eq] at hbase
    have hwp_nn : (0 : Int) ≤ wp1 := hbase.1.1.1.1
    have hwm_nn : (0 : Int) ≤ wm1 := hbase.1.1.1.2
    have hcirc : u1 * u1 + v1 * v1 ≤ (2 * wm1) * (2 * wm1) := hbase.1.1.2
    have hue_eq : ue1 = u1 - a1 := hbase.1.2
    have hve_eq : ve1 = v1 - b1 := hbase.2
    unfold checkITable at hIt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIt
    have hI_sound := I_table_elem_sound hIt.1.1.1 hIt.1.1.2 hIt.1.2
    have hIt_rest := hIt.2
    have hr0_bd := hbd 0 (by simp)
    have hbd_rest : ∀ idx, idx < wps.length → 1 ≤ r0 + 1 + idx ∧ r0 + 1 + idx ≤ R_max_nat :=
      fun idx hidx => by have := hbd (idx + 1) (by simp; omega); omega
    -- Split LHS sum into r0-th weighted normSq + rest
    have hLHS_split :
        sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms)))
        = ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
        + sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms)) := by
      have hstep : ∀ a, sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms))
                      = ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                      + sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms) := by
        intro a
        have hfun : (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms))
                  = (fun b => ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                              + ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms) := by
          funext b; simp only [kernelKGo]; grind
        rw [hfun, sumListRat_add, sumListRat_mul_left]
      rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms)))
             = (fun a => ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                       + sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms)) from funext hstep]
      rw [sumListRat_add, sumListRat_mul_left, ← expSum_weighted_normSq A rho (zetaN_normSq n) r0]
    -- Exact decomposition F r0 * F r0 = 2*Sn + nuHat - Dn for wr = smul rho (z^r0)!
    let wr : Qi := Qi.smul rho (z.pow r0)
    have hzr1 : (z.pow r0).normSq = 1 := Qi.normSq_pow_one (zetaN_normSq n) r0
    let Sn := Qi.geomSum wr n
    let nuHat := sumRangeQi (fun m => Qi.smul (nu m : Rat) (wr.pow m)) (2 * n + 1)
    let Dn := sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero) (2 * n + 1)
    have hFsq : F r0 * F r0 = Qi.smul 2 Sn + nuHat - Dn := by
      have h1 := sumListQi_flatMap_add A wr
      have hbound_fm : ∀ x ∈ A.flatMap (fun a => A.map (fun b => a + b)), x < 2 * n + 1 := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨a, ha, hmb⟩
        rcases List.mem_map.mp hmb with ⟨b, hb, hab⟩
        have ha' := hA_le a ha; have hb' := hA_le b hb; omega
      have h2 := histogram_sumRangeQi (2 * n + 1) (A.flatMap (fun a => A.map (fun b => a + b))) hbound_fm (fun m => wr.pow m)
      have hF_eq : F r0 * F r0 = sumRangeQi (fun m => Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)) (2 * n + 1) := by
        rw [h2, h1]
      rw [hF_eq]
      have hterm_eq : ∀ m, m < 2 * n + 1 →
          Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)
          = ((if m ≤ n then Qi.smul 2 (wr.pow m) else Qi.zero) + Qi.smul (nu m : Rat) (wr.pow m))
            - (if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero) := by
        intro m hm; rw [hrep_id m (by omega)]
        by_cases hmn : m ≤ n
        · simp only [hmn, ↓reduceIte, Qi.sub_smul, Qi.add_smul]
        · simp only [hmn, ↓reduceIte, Qi.sub_smul, Qi.add_smul, Qi.zero_smul, Qi.zero_add]
      have hsum_eq : ∀ N : Nat, N ≤ 2 * n + 1 →
          sumRangeQi (fun m => Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)) N
          = sumRangeQi (fun m => ((if m ≤ n then Qi.smul 2 (wr.pow m) else Qi.zero) + Qi.smul (nu m : Rat) (wr.pow m))
                                 - (if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero)) N := by
        intro N hN; induction N with
        | zero => rfl
        | succ N' ihN => simp only [sumRangeQi, ihN (by omega), hterm_eq N' (by omega)]
      rw [hsum_eq (2 * n + 1) (Nat.le_refl _), sumRangeQi_sub, sumRangeQi_add]
      rw [sumRangeQi_split (fun m => Qi.smul 2 (wr.pow m)) n, sumRangeQi_smul_const, sumRangeQi_eq_geomSum]
    have hrho_nn : 0 ≤ rho := rhoN_nonneg (by omega)
    have hrho_le1 : rho ≤ 1 := rhoN_le_one (by omega)
    have hnu_ns : nuHat.normSq ≤ sumNuRho * sumNuRho := by
      have h := sumRangeQi_normSq_le (f := fun m => Qi.smul (nu m : Rat) (wr.pow m)) (g := fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) (by
        intro m _
        have hrm := ratPow_nonneg hrho_nn m
        refine ⟨Rat.mul_nonneg (natCast_nonneg _) hrm, ?_⟩
        dsimp only []; unfold wr; rw [Qi.pow_smul, Qi.normSq_smul, Qi.normSq_smul_rat, Qi.normSq_pow_one hzr1 m]; grind)
      exact h.1
    have hsumNuRho_nn : 0 ≤ sumNuRho := by
      have h := sumRangeQi_normSq_le (f := fun m => Qi.smul (nu m : Rat) (wr.pow m)) (g := fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) (by
        intro m _
        have hrm := ratPow_nonneg hrho_nn m
        refine ⟨Rat.mul_nonneg (natCast_nonneg _) hrm, ?_⟩
        dsimp only []; unfold wr; rw [Qi.pow_smul, Qi.normSq_smul, Qi.normSq_smul_rat, Qi.normSq_pow_one hzr1 m]; grind)
      exact h.2
    have hD_ns : Dn.normSq ≤ k * k := by
      have h := sumRangeQi_normSq_le (f := fun m => if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero)
                                     (g := fun m => (twoA m : Rat)) (2 * n + 1) (by
        intro m _; refine ⟨natCast_nonneg _, ?_⟩
        by_cases hmn : m ≤ n
        · simp only [hmn, ↓reduceIte]
          unfold wr; rw [Qi.pow_smul, Qi.normSq_smul, Qi.normSq_smul_rat, Qi.normSq_pow_one hzr1 m]
          have h1 := ratPow_le_one hrho_nn hrho_le1 m
          have hsq := rat_mul_le_mul h1 h1 (ratPow_nonneg hrho_nn m) (by grind)
          have := rat_mul_le_mul_of_nonneg_right hsq (rat_sq_nonneg (twoA m : Rat)); grind
        · simp only [hmn, ↓reduceIte]; unfold Qi.normSq Qi.zero; have := rat_sq_nonneg (twoA m : Rat); grind)
      rw [← sumRangeNat_cast] at h
      have hle : ((sumRangeNat twoA (2 * n + 1) : Nat) : Rat) ≤ k := natCast_le_natCast hsumTwoA
      exact Rat.le_trans h.1 (rat_mul_le_mul hle hle (natCast_nonneg _) (natCast_nonneg _))
    -- Combined geometric sum approximation to Ia = (ir1/D_I, ii1/D_I): ||Sn - n*Ia|| <= (2/10^6)*n
    let Ia : Qi := ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩
    have hSn_Ia : (Sn - Qi.smul (n : Rat) Ia).normSq ≤ (((2 : Rat) / 1000000) * (n : Rat)) * (((2 : Rat) / 1000000) * (n : Rat)) := by
      have h1 := geomSum_laplace_approx hn (r := r0) (by omega) (by omega)
      rw [Qi.sub_smul_split Sn (I_lam6 r0) Ia (n : Rat)]
      have h2 : (Qi.smul (n : Rat) (I_lam6 r0 - Ia)).normSq ≤ (((1 : Rat) / 10000000) * (n : Rat)) * (((1 : Rat) / 10000000) * (n : Rat)) := by
        rw [Qi.normSq_smul_rat]
        have hI1 := hI_sound.1
        have hDI : (D_I_int : Rat) = 10000000 := rfl; rw [hDI] at hI1
        have hm := Rat.mul_le_mul_of_nonneg_left hI1 (rat_sq_nonneg (n : Rat))
        have hsq : ((n : Rat) * (n : Rat)) * (((1 : Rat) / 10000000) * ((1 : Rat) / 10000000))
                 = (((1 : Rat) / 10000000) * (n : Rat)) * (((1 : Rat) / 10000000) * (n : Rat)) := by grind
        rw [hsq] at hm; exact hm
      have hc := Qi.normSq_add_le (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (15 : Rat) / 10000000) (natCast_nonneg n)) (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 10000000) (natCast_nonneg n)) h1 h2
      have hle : ((15 : Rat) / 10000000) * (n : Rat) + ((1 : Rat) / 10000000) * (n : Rat) ≤ ((2 : Rat) / 1000000) * (n : Rat) := by
        have hconst : (15 : Rat) / 10000000 + (1 : Rat) / 10000000 ≤ (2 : Rat) / 1000000 := by grind
        have := rat_mul_le_mul_of_nonneg_right hconst (natCast_nonneg n); grind
      exact Rat.le_trans hc (rat_mul_le_mul hle hle (by have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (15 : Rat) / 10000000) (natCast_nonneg n); have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 10000000) (natCast_nonneg n); grind) (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (2 : Rat) / 1000000) (natCast_nonneg n)))
    -- Bound -2*wm1/D * |F r0|^2 <= -dot((u1/D, v1/D), F r0^2)
    let cQi : Qi := ⟨(u1 : Rat) / (D_coeff_int : Rat), (v1 : Rat) / (D_coeff_int : Rat)⟩
    have hwm_bound : -(((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq) ≤ -Qi.dot cQi (F r0 * F r0) := by
      have hDpos : (0 : Rat) < (D_coeff_int : Rat) := intCast_pos (by decide)
      have hc_ns : cQi.normSq ≤ (((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat)) * (((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat)) := by
        unfold Qi.normSq cQi; simp only []
        have hcircR := Rat.intCast_le_intCast.mpr hcirc
        simp only [Rat.intCast_add, Rat.intCast_mul] at hcircR
        have hinv_sq : 0 ≤ ((D_coeff_int : Rat)⁻¹) * ((D_coeff_int : Rat)⁻¹) := rat_sq_nonneg _
        rw [Rat.div_def, Rat.div_def, Rat.div_def]
        have hmul := rat_mul_le_mul_of_nonneg_right hcircR hinv_sq; grind
      have hwm_r_nn : 0 ≤ ((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) :=
        rat_div_nonneg (intCast_nonneg (by omega)) hDpos
      have hdot := Qi.dot_le_of_normSq hwm_r_nn (Qi.normSq_nonneg (F r0)) hc_ns (by rw [Qi.normSq_mul]; exact rat_le_refl _)
      grind
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    have hdot_expand : -Qi.dot cEff (F r0 * F r0) = -2 * Qi.dot cEff Sn - Qi.dot cEff nuHat + Qi.dot cEff Dn := by
      rw [hFsq]; unfold Qi.dot Qi.smul
      rw [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im]; simp only []; grind
    have hc_l1 : cEff.normSq ≤ (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) *
                               (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) := by
      unfold Qi.normSq cEff; simp only []
      have hi : ue1 * ue1 + ve1 * ve1 ≤ (Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs) * (Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs) := by
        have h1 := int_sq_eq_natAbs_sq ue1; have h2 := int_sq_eq_natAbs_sq ve1
        have h3 : (0 : Int) ≤ Int.ofNat ue1.natAbs * Int.ofNat ve1.natAbs :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        rw [h1, h2]; grind
      have hiR := Rat.intCast_le_intCast.mpr hi
      simp only [Rat.intCast_add, Rat.intCast_mul] at hiR
      have hinv_sq : 0 ≤ ((D_coeff_int : Rat)⁻¹) * ((D_coeff_int : Rat)⁻¹) := rat_sq_nonneg _
      rw [Rat.div_def, Rat.div_def, Rat.div_def]
      have hmul := rat_mul_le_mul_of_nonneg_right hiR hinv_sq; grind
    have huv_nn : 0 ≤ ((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat) :=
      rat_div_nonneg (intCast_nonneg (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))) (intCast_pos (by decide))
    have hSn_dot : -2 * Qi.dot cEff Sn
                 ≤ -2 * (n : Rat) * (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   + ((4 : Rat) / 1000000) * (n : Rat) * (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) := by
      have habs := Qi.abs_dot_le_of_normSq huv_nn (Rat.mul_nonneg (by grind) (natCast_nonneg n)) hc_l1 hSn_Ia
      have hdecomp : Qi.dot cEff (Sn - Qi.smul (n : Rat) Ia) = Qi.dot cEff Sn - (n : Rat) * Qi.dot cEff Ia := by
        unfold Qi.dot Qi.smul; rw [Qi.sub_re, Qi.sub_im]; simp only []; grind
      have hdotIa : Qi.dot cEff Ia = ((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)) := by
        unfold Qi.dot cEff Ia
        have h1 := Rat.mul_inv_cancel (D_coeff_int : Rat) (by have := intCast_pos (a := D_coeff_int) (by decide); grind)
        have h2 := Rat.mul_inv_cancel (D_I_int : Rat) (by have := intCast_pos (a := D_I_int) (by decide); grind)
        have h3 := Rat.mul_inv_cancel ((D_coeff_int : Rat) * (D_I_int : Rat)) (by have := intCast_pos (a := D_coeff_int) (by decide); have := intCast_pos (a := D_I_int) (by decide); grind)
        have hinv : ((D_coeff_int : Rat) * (D_I_int : Rat))⁻¹ = (D_coeff_int : Rat)⁻¹ * (D_I_int : Rat)⁻¹ := by grind
        simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def]; rw [hinv]; grind
      have h22 : 2 * ((2 : Rat) / 1000000) = (4 : Rat) / 1000000 := by grind
      have hlo := habs.1; rw [hdecomp, hdotIa] at hlo
      grind
    have hDn_dot : Qi.dot cEff Dn ≤ k * (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) := by
      have := Qi.dot_le_of_normSq huv_nn (natCast_nonneg _) hc_l1 hD_ns; grind
    have hnu_dot : Qi.dot cEff nuHat
                 = sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                                         ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im)) (2 * n + 1) := by
      unfold nuHat; rw [sumRangeQi_dot]
      have hterm : ∀ m, Qi.dot cEff (Qi.smul (nu m : Rat) (wr.pow m))
                      = (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                       ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im) := by
        intro m; unfold wr; rw [Qi.pow_smul]
        have hpow_comm : (z.pow r0).pow m = (z.pow m).pow r0 := by rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
        rw [hpow_comm]; unfold Qi.dot Qi.smul cEff; simp only []; grind
      rw [show (fun m => Qi.dot cEff (Qi.smul (nu m : Rat) (wr.pow m)))
             = (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                        ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im)) from funext hterm]
    have hG_split : sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) (ue1 :: ues) (ve1 :: ves)) (2 * n + 1)
                  = Qi.dot cEff nuHat
                  + sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo (r0 + 1) (z.pow m) ues ves) (2 * n + 1) := by
      rw [hnu_dot, ← sumRangeRat_add]
      have hfun : (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) (ue1 :: ues) (ve1 :: ves))
                = (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                           ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im) +
                            (nu m : Rat) * ratPow rho m * funcGGo (r0 + 1) (z.pow m) ues ves) := by
        funext m; simp only [funcGGo]; grind
      rw [hfun]
    have hdiff_split : ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     - ((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq := by
      have heq : (2 * (wp1 - wm1) : Int) = 2 * wp1 - 2 * wm1 := by omega
      rw [heq, Rat.intCast_sub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have h2uv : (((Int.ofNat ue1.natAbs : Int) : Rat) + ((Int.ofNat ve1.natAbs : Int) : Rat) + (sumUvAbsInt ues ves : Rat)) / (D_coeff_int : Rat)
              = (((Int.ofNat ue1.natAbs : Int) : Rat) + ((Int.ofNat ve1.natAbs : Int) : Rat)) / (D_coeff_int : Rat) +
                (sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have hbi_sp : (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) + (sumBI_lapInt ues ves irs iis : Rat)) / ((D_coeff_int : Rat) * (D_I_int : Rat))
                = ((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))
                + (sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)) := by
      rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
    cases c1 with
    | none =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      have ha0 : a1 = 0 := hconeChk.1
      have hb0 : b1 = 0 := hconeChk.2
      have hcEff_eq : cEff = cQi := by
        apply Qi.ext <;> (unfold cEff cQi; simp only [hue_eq, hve_eq, ha0, hb0]; simp)
      have hih := ih (r0 + 1) wps wms us vs as bs ues ves irs iis ubs hrestChk hIt_rest hlenIr_rest hcones hbd_rest
      have hwp_bound := chain_wp_none_bound (n := n) hwp_nn (natCast_nonneg A.length) hsumNuRho_nn hFsq hSn_Ia hI_sound.2.1 hI_sound.2.2 hnu_ns hD_ns
      rw [← hcEff_eq] at hwm_bound
      have h2wp : (2 * (sumWpFreeInt (none :: cs) (wp1 :: wps) : Rat) / (D_coeff_int : Rat))
                = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) + (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) := by
        simp only [sumWpFreeInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]
        have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind
      have hswI_sp : ((sumWpIabsInt (none :: cs) (wp1 :: wps) (ub1 :: ubs) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   = (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   + ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
        simp only [sumWpIabsInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]; grind
      have hbi_eq : ((sumBI_lapInt (ue1 :: ues) (ve1 :: ves) (ir1 :: irs) (ii1 :: iis) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                  = (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                  + ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
        simp only [sumBI_lapInt, Rat.intCast_add, Rat.div_def]; grind
      have huv_eq : ((sumUvAbsInt (ue1 :: ues) (ve1 :: ves) : Rat) / (D_coeff_int : Rat))
                  = (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat))
                  + ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat)) := by
        simp only [sumUvAbsInt, Rat.intCast_add, Rat.div_def]; grind
      rw [h2wp, hswI_sp, hbi_eq, huv_eq]
      exact chain_step_none_alg hLHS_split hdiff_split hwp_bound hwm_bound hdot_expand hSn_dot hDn_dot hG_split hih
    | some cd =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      unfold conesHold at hcones
      have hih := ih (r0 + 1) wps wms us vs as bs ues ves irs iis ubs hrestChk hIt_rest hlenIr_rest hcones.2 hbd_rest
      let aQi : Qi := ⟨(a1 : Rat) / (D_coeff_int : Rat), (b1 : Rat) / (D_coeff_int : Rat)⟩
      have hwp_cone : ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq ≤ Qi.dot aQi (F r0 * F r0) :=
        cone_wp_bound hconeChk.1.1.1.1.1.1 hconeChk.1.1.1.1.1.2 hconeChk.1.1.1.1.2 hconeChk.1.1.1.2
          hconeChk.1.1.2 hwp_nn hconeChk.1.2 hconeChk.2 hcones.1
      have hdot_sub : Qi.dot aQi (F r0 * F r0) - Qi.dot cQi (F r0 * F r0) = -Qi.dot cEff (F r0 * F r0) := by
        unfold Qi.dot aQi cQi cEff; simp only []
        rw [hue_eq, hve_eq, Rat.intCast_sub, Rat.intCast_sub]
        simp only [Rat.div_def]; grind
      have hbi_eq : ((sumBI_lapInt (ue1 :: ues) (ve1 :: ves) (ir1 :: irs) (ii1 :: iis) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                  = (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                  + ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
        simp only [sumBI_lapInt, Rat.intCast_add, Rat.div_def]; grind
      have huv_eq : ((sumUvAbsInt (ue1 :: ues) (ve1 :: ves) : Rat) / (D_coeff_int : Rat))
                  = (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat))
                  + ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat)) := by
        simp only [sumUvAbsInt, Rat.intCast_add, Rat.div_def]; grind
      have hsw_eq : sumWpFreeInt (some cd :: cs) (wp1 :: wps) = sumWpFreeInt cs wps := rfl
      have hswI_eq : sumWpIabsInt (some cd :: cs) (wp1 :: wps) (ub1 :: ubs) = sumWpIabsInt cs wps ubs := rfl
      rw [hsw_eq, hswI_eq, hbi_eq, huv_eq]
      exact chain_step_some_alg hLHS_split hdiff_split hwp_cone hwm_bound hdot_sub hdot_expand hSn_dot hDn_dot hG_split hih

theorem sumListQi_weighted_re_im (A : List Nat) (rho : Rat) (z : Qi) (r0 : Nat) (p q : Rat) :
    p * (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).re +
    q * (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).im
    = sumListRat A (fun a => ratPow rho a * (p * ((z.pow a).pow r0).re + q * ((z.pow a).pow r0).im)) := by
  have hre : (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).re
           = sumListRat A (fun a => ratPow rho a * ((z.pow a).pow r0).re) := by
    rw [sumListQi_re]
    have hf : (fun a => ((Qi.smul rho (z.pow r0)).pow a).re) = (fun a => ratPow rho a * ((z.pow a).pow r0).re) := by
      funext a; rw [Qi.pow_smul]; unfold Qi.smul; simp only []
      have hpc : (z.pow r0).pow a = (z.pow a).pow r0 := by rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
      rw [hpc]
    rw [hf]
  have him : (sumListQi A (fun a => (Qi.smul rho (z.pow r0)).pow a)).im
           = sumListRat A (fun a => ratPow rho a * ((z.pow a).pow r0).im) := by
    rw [sumListQi_im]
    have hf : (fun a => ((Qi.smul rho (z.pow r0)).pow a).im) = (fun a => ratPow rho a * ((z.pow a).pow r0).im) := by
      funext a; rw [Qi.pow_smul]; unfold Qi.smul; simp only []
      have hpc : (z.pow r0).pow a = (z.pow a).pow r0 := by rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
      rw [hpc]
    rw [hf]
  rw [hre, him, ← sumListRat_mul_left, ← sumListRat_mul_left, ← sumListRat_add]
  have hf2 : (fun a => p * (ratPow rho a * ((z.pow a).pow r0).re) + q * (ratPow rho a * ((z.pow a).pow r0).im))
           = (fun a => ratPow rho a * (p * ((z.pow a).pow r0).re + q * ((z.pow a).pow r0).im)) := by
    funext a; grind
  rw [hf2]

theorem chain_psd_step_none_alg {lhs diff rest wp wm s1 w1 L0 dotC dotSn dotNu dotDn gTot gRest sRest wRest
    wpC swR sumNuRho k eps4 n wpI swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ wpC * (sumNuRho + k + eps4 * n) + 4 * n * wpI)
    (hwm : -wm ≤ s1 * (L0 * L0) + L0 * w1 - dotC)
    (hdot : -dotC = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps4 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ sRest * (L0 * L0) + L0 * wRest + swR * (sumNuRho + k + eps4 * n) + 4 * n * swIR - 2 * n * biR + (eps4 * n + k) * uvR - gRest) :
    lhs ≤ (s1 + sRest) * (L0 * L0) + L0 * (w1 + wRest) + (wpC + swR) * (sumNuRho + k + eps4 * n) + 4 * n * (wpI + swIR) - 2 * n * (bi1 + biR) + (eps4 * n + k) * (uv1 + uvR) - gTot := by
  grind

theorem chain_psd_step_some_alg {lhs diff rest wp wm s1 w1 L0 dotA dotC dotE dotSn dotNu dotDn gTot gRest sRest wRest
    swR sumNuRho k eps4 n swIR bi1 biR uv1 uvR : Rat}
    (hLHS : lhs = diff + rest)
    (hdiff : diff = wp - wm)
    (hwp : wp ≤ dotA)
    (hwm : -wm ≤ s1 * (L0 * L0) + L0 * w1 - dotC)
    (hsub : dotA - dotC = dotE)
    (hdot : dotE = dotSn - dotNu + dotDn)
    (hSn : dotSn ≤ -2 * n * bi1 + eps4 * n * uv1)
    (hDn : dotDn ≤ k * uv1)
    (hG : gTot = dotNu + gRest)
    (hih : rest ≤ sRest * (L0 * L0) + L0 * wRest + swR * (sumNuRho + k + eps4 * n) + 4 * n * swIR - 2 * n * biR + (eps4 * n + k) * uvR - gRest) :
    lhs ≤ (s1 + sRest) * (L0 * L0) + L0 * (w1 + wRest) + swR * (sumNuRho + k + eps4 * n) + 4 * n * swIR - 2 * n * (bi1 + biR) + (eps4 * n + k) * (uv1 + uvR) - gTot := by
  grind

private theorem psd_chain_nil_aux {n : Nat} (A : List Nat) (nu : Nat → Nat) (rho : Rat) (z : Qi) (r0 : Nat) :
    sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) [] [])) = 0
    ∧ sumListRat A (fun a => ratPow rho a * funcGGo r0 (z.pow a) [] []) = 0
    ∧ sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) [] []) (2 * n + 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 : ∀ (L : List Nat) (a : Nat), sumListRat L (fun b => ratPow rho (a + b) * 0) = 0 := by
      intro L a; induction L with | nil => rfl | cons x xs ih => simp only [sumListRat]; rw [ih]; grind
    simp only [kernelKGo]
    rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b) * 0)) = (fun _ => 0) from funext (h0 A)]
    simp [sumListRat_const]
  · have h0 : ∀ L : List Nat, sumListRat L (fun a => ratPow rho a * 0) = 0 := by
      intro L; induction L with | nil => rfl | cons x xs ih => simp only [sumListRat]; rw [ih]; grind
    simpa [funcGGo] using h0 A
  · have hz : ∀ N, sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * 0) N = 0 := by
      intro N; induction N with | zero => rfl | succ N ih => simp [sumRangeRat]; grind
    simpa [funcGGo] using hz (2 * n + 1)

private theorem psd_chain_LHS_split {n : Nat} (A : List Nat) (r0 : Nat) (wp1 wm1 : Int) (wps wms : List Int) :
    let z := zetaN n
    let rho := rhoN n
    let F := fun r => sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)
    sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms)))
    = ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
    + sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms)) := by
  intro z rho F
  have hstep : ∀ a, sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms))
                  = ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                  + sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms) := by
    intro a
    have hfun : (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms))
              = (fun b => ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                          + ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms) := by
      funext b; simp only [kernelKGo]; grind
    rw [hfun, sumListRat_add, sumListRat_mul_left]
  rw [show (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) (wp1 :: wps) (wm1 :: wms)))
         = (fun a => ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * sumListRat A (fun b => ratPow rho (a + b) * ((z.pow (if a ≥ b then a - b else b - a)).pow r0).re)
                   + sumListRat A (fun b => ratPow rho (a + b) * kernelKGo (r0 + 1) (z.pow (if a ≥ b then a - b else b - a)) wps wms)) from funext hstep]
  rw [sumListRat_add, sumListRat_mul_left, ← expSum_weighted_normSq A rho (zetaN_normSq n) r0]

private theorem psd_chain_Fsq_bounds {n : Nat} (hn : 100000000 ≤ n) (A : List Nat)
    (hA_le : ∀ a ∈ A, a ≤ n) (nu twoA : Nat → Nat)
    (hsumTwoA : sumRangeNat twoA (2 * n + 1) ≤ A.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0))
    (r0 : Nat) :
    let z := zetaN n
    let rho := rhoN n
    let wr := Qi.smul rho (z.pow r0)
    let F := sumListQi A (fun a => wr.pow a)
    let Sn := Qi.geomSum wr n
    let nuHat := sumRangeQi (fun m => Qi.smul (nu m : Rat) (wr.pow m)) (2 * n + 1)
    let Dn := sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero) (2 * n + 1)
    let sumNuRho := sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
    let k := (A.length : Rat)
    F * F = Qi.smul 2 Sn + nuHat - Dn
    ∧ nuHat.normSq ≤ sumNuRho * sumNuRho
    ∧ 0 ≤ sumNuRho
    ∧ Dn.normSq ≤ k * k := by
  intro z rho wr F Sn nuHat Dn sumNuRho k
  have hzr1 : (z.pow r0).normSq = 1 := Qi.normSq_pow_one (zetaN_normSq n) r0
  have hFsq : F * F = Qi.smul 2 Sn + nuHat - Dn := by
    have h1 := sumListQi_flatMap_add A wr
    have hbound_fm : ∀ x ∈ A.flatMap (fun a => A.map (fun b => a + b)), x < 2 * n + 1 := by
      intro x hx
      rcases List.mem_flatMap.mp hx with ⟨a, ha, hmb⟩
      rcases List.mem_map.mp hmb with ⟨b, hb, hab⟩
      have ha' := hA_le a ha; have hb' := hA_le b hb; omega
    have h2 := histogram_sumRangeQi (2 * n + 1) (A.flatMap (fun a => A.map (fun b => a + b))) hbound_fm (fun m => wr.pow m)
    have hF_eq : F * F = sumRangeQi (fun m => Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)) (2 * n + 1) := by
      rw [h2, h1]
    rw [hF_eq]
    have hterm_eq : ∀ m, m < 2 * n + 1 →
        Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)
        = ((if m ≤ n then Qi.smul 2 (wr.pow m) else Qi.zero) + Qi.smul (nu m : Rat) (wr.pow m))
          - (if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero) := by
      intro m hm; rw [hrep_id m (by omega)]
      by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceIte, Qi.sub_smul, Qi.add_smul]
      · simp only [hmn, ↓reduceIte, Qi.sub_smul, Qi.add_smul, Qi.zero_smul, Qi.zero_add]
    have hsum_eq : ∀ N : Nat, N ≤ 2 * n + 1 →
        sumRangeQi (fun m => Qi.smul (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat) (wr.pow m)) N
        = sumRangeQi (fun m => ((if m ≤ n then Qi.smul 2 (wr.pow m) else Qi.zero) + Qi.smul (nu m : Rat) (wr.pow m))
                               - (if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero)) N := by
      intro N hN; induction N with
      | zero => rfl
      | succ N' ihN => simp only [sumRangeQi, ihN (by omega), hterm_eq N' (by omega)]
    rw [hsum_eq (2 * n + 1) (Nat.le_refl _), sumRangeQi_sub, sumRangeQi_add]
    rw [sumRangeQi_split (fun m => Qi.smul 2 (wr.pow m)) n, sumRangeQi_smul_const, sumRangeQi_eq_geomSum]
  have hrho_nn : 0 ≤ rho := rhoN_nonneg (by omega)
  have hrho_le1 : rho ≤ 1 := rhoN_le_one (by omega)
  have hnu := sumRangeQi_normSq_le (f := fun m => Qi.smul (nu m : Rat) (wr.pow m)) (g := fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) (by
    intro m _
    have hrm := ratPow_nonneg hrho_nn m
    refine ⟨Rat.mul_nonneg (natCast_nonneg _) hrm, ?_⟩
    dsimp only []; unfold wr; rw [Qi.pow_smul, Qi.normSq_smul, Qi.normSq_smul_rat, Qi.normSq_pow_one hzr1 m]; grind)
  have hD_ns : Dn.normSq ≤ k * k := by
    have h := sumRangeQi_normSq_le (f := fun m => if m ≤ n then Qi.smul (twoA m : Rat) (wr.pow m) else Qi.zero)
                                   (g := fun m => (twoA m : Rat)) (2 * n + 1) (by
      intro m _; refine ⟨natCast_nonneg _, ?_⟩
      by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceIte]
        unfold wr; rw [Qi.pow_smul, Qi.normSq_smul, Qi.normSq_smul_rat, Qi.normSq_pow_one hzr1 m]
        have h1 := ratPow_le_one hrho_nn hrho_le1 m
        have hsq := rat_mul_le_mul h1 h1 (ratPow_nonneg hrho_nn m) (by grind)
        have := rat_mul_le_mul_of_nonneg_right hsq (rat_sq_nonneg (twoA m : Rat)); grind
      · simp only [hmn, ↓reduceIte]; unfold Qi.normSq Qi.zero; have := rat_sq_nonneg (twoA m : Rat); grind)
    rw [← sumRangeNat_cast] at h
    have hle : ((sumRangeNat twoA (2 * n + 1) : Nat) : Rat) ≤ k := natCast_le_natCast hsumTwoA
    exact Rat.le_trans h.1 (rat_mul_le_mul hle hle (natCast_nonneg _) (natCast_nonneg _))
  exact ⟨hFsq, hnu.1, hnu.2, hD_ns⟩

private theorem psd_chain_Sn_Ia {n r0 : Nat} (hn : 100000000 ≤ n) (hr1 : 1 ≤ r0) (hr2 : r0 ≤ R_max_nat)
    {ir1 ii1 : Int}
    (hI1 : (I_lam6 r0 - ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩).normSq
           ≤ ((1 : Rat) / (D_I_int : Rat)) * ((1 : Rat) / (D_I_int : Rat))) :
    (Qi.geomSum (Qi.smul (rhoN n) ((zetaN n).pow r0)) n
      - Qi.smul (n : Rat) ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩).normSq
    ≤ (((2 : Rat) / 1000000) * (n : Rat)) * (((2 : Rat) / 1000000) * (n : Rat)) := by
  let wr := Qi.smul (rhoN n) ((zetaN n).pow r0)
  let Sn := Qi.geomSum wr n
  let Ia : Qi := ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩
  have h1 := geomSum_laplace_approx hn (r := r0) hr1 hr2
  rw [Qi.sub_smul_split Sn (I_lam6 r0) Ia (n : Rat)]
  have h2 : (Qi.smul (n : Rat) (I_lam6 r0 - Ia)).normSq ≤ (((1 : Rat) / 10000000) * (n : Rat)) * (((1 : Rat) / 10000000) * (n : Rat)) := by
    rw [Qi.normSq_smul_rat]
    have hDI : (D_I_int : Rat) = 10000000 := rfl; rw [hDI] at hI1
    have hm := Rat.mul_le_mul_of_nonneg_left hI1 (rat_sq_nonneg (n : Rat))
    have hsq : ((n : Rat) * (n : Rat)) * (((1 : Rat) / 10000000) * ((1 : Rat) / 10000000))
             = (((1 : Rat) / 10000000) * (n : Rat)) * (((1 : Rat) / 10000000) * (n : Rat)) := by grind
    rw [hsq] at hm; exact hm
  have hc := Qi.normSq_add_le (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (15 : Rat) / 10000000) (natCast_nonneg n)) (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 10000000) (natCast_nonneg n)) h1 h2
  have hle : ((15 : Rat) / 10000000) * (n : Rat) + ((1 : Rat) / 10000000) * (n : Rat) ≤ ((2 : Rat) / 1000000) * (n : Rat) := by
    have hconst : (15 : Rat) / 10000000 + (1 : Rat) / 10000000 ≤ (2 : Rat) / 1000000 := by grind
    have := rat_mul_le_mul_of_nonneg_right hconst (natCast_nonneg n); grind
  exact Rat.le_trans hc (rat_mul_le_mul hle hle (by have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (15 : Rat) / 10000000) (natCast_nonneg n); have := Rat.mul_nonneg (by grind : (0 : Rat) ≤ (1 : Rat) / 10000000) (natCast_nonneg n); grind) (Rat.mul_nonneg (by grind : (0 : Rat) ≤ (2 : Rat) / 1000000) (natCast_nonneg n)))

private theorem psd_chain_cEff_dots {n : Nat} {k : Rat} (hk : 0 ≤ k)
    (ue1 ve1 ir1 ii1 : Int) (Sn Dn : Qi)
    (hSn_Ia : (Sn - Qi.smul (n : Rat) ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩).normSq
              ≤ (((2 : Rat) / 1000000) * (n : Rat)) * (((2 : Rat) / 1000000) * (n : Rat)))
    (hD_ns : Dn.normSq ≤ k * k) :
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    (-2 * Qi.dot cEff Sn
       ≤ -2 * (n : Rat) * (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
         + ((4 : Rat) / 1000000) * (n : Rat) * (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)))
    ∧ (Qi.dot cEff Dn ≤ k * (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat))) := by
  intro cEff
  let Ia : Qi := ⟨(ir1 : Rat) / (D_I_int : Rat), (ii1 : Rat) / (D_I_int : Rat)⟩
  have hc_l1 : cEff.normSq ≤ (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) *
                             (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat)) := by
    unfold Qi.normSq cEff; simp only []
    have hi : ue1 * ue1 + ve1 * ve1 ≤ (Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs) * (Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs) := by
      have h1 := int_sq_eq_natAbs_sq ue1; have h2 := int_sq_eq_natAbs_sq ve1
      have h3 : (0 : Int) ≤ Int.ofNat ue1.natAbs * Int.ofNat ve1.natAbs :=
        Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      rw [h1, h2]; grind
    have hiR := Rat.intCast_le_intCast.mpr hi
    simp only [Rat.intCast_add, Rat.intCast_mul] at hiR
    have hinv_sq : 0 ≤ ((D_coeff_int : Rat)⁻¹) * ((D_coeff_int : Rat)⁻¹) := rat_sq_nonneg _
    rw [Rat.div_def, Rat.div_def, Rat.div_def]
    have hmul := rat_mul_le_mul_of_nonneg_right hiR hinv_sq; grind
  have huv_nn : 0 ≤ ((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat) :=
    rat_div_nonneg (intCast_nonneg (Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))) (intCast_pos (by decide))
  refine ⟨?_, ?_⟩
  · have habs := Qi.abs_dot_le_of_normSq huv_nn (Rat.mul_nonneg (by grind) (natCast_nonneg n)) hc_l1 hSn_Ia
    have hdecomp : Qi.dot cEff (Sn - Qi.smul (n : Rat) Ia) = Qi.dot cEff Sn - (n : Rat) * Qi.dot cEff Ia := by
      unfold Qi.dot Qi.smul; rw [Qi.sub_re, Qi.sub_im]; simp only []; grind
    have hdotIa : Qi.dot cEff Ia = ((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)) := by
      unfold Qi.dot cEff Ia
      have h1 := Rat.mul_inv_cancel (D_coeff_int : Rat) (by have := intCast_pos (a := D_coeff_int) (by decide); grind)
      have h2 := Rat.mul_inv_cancel (D_I_int : Rat) (by have := intCast_pos (a := D_I_int) (by decide); grind)
      have h3 := Rat.mul_inv_cancel ((D_coeff_int : Rat) * (D_I_int : Rat)) (by have := intCast_pos (a := D_coeff_int) (by decide); have := intCast_pos (a := D_I_int) (by decide); grind)
      have hinv : ((D_coeff_int : Rat) * (D_I_int : Rat))⁻¹ = (D_coeff_int : Rat)⁻¹ * (D_I_int : Rat)⁻¹ := by grind
      simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def]; rw [hinv]; grind
    have h22 : 2 * ((2 : Rat) / 1000000) = (4 : Rat) / 1000000 := by grind
    have hlo := habs.1; rw [hdecomp, hdotIa] at hlo
    grind
  · have := Qi.dot_le_of_normSq huv_nn hk hc_l1 hD_ns; grind

private theorem psd_chain_WG_splits {n : Nat} (A : List Nat) (nu : Nat → Nat) (rho : Rat) (z : Qi) (r0 : Nat)
    (p1 q1 ue1 ve1 : Int) (ps qs ues ves : List Int) :
    let wr := Qi.smul rho (z.pow r0)
    let F := sumListQi A (fun a => wr.pow a)
    let nuHat := sumRangeQi (fun m => Qi.smul (nu m : Rat) (wr.pow m)) (2 * n + 1)
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    (sumListRat A (fun a => ratPow rho a * funcGGo r0 (z.pow a) (p1 :: ps) (q1 :: qs))
      = (((p1 : Rat) / (D_coeff_int : Rat)) * F.re + ((q1 : Rat) / (D_coeff_int : Rat)) * F.im)
        + sumListRat A (fun a => ratPow rho a * funcGGo (r0 + 1) (z.pow a) ps qs))
    ∧ (sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) (ue1 :: ues) (ve1 :: ves)) (2 * n + 1)
      = Qi.dot cEff nuHat
        + sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo (r0 + 1) (z.pow m) ues ves) (2 * n + 1)) := by
  intro wr F nuHat cEff
  refine ⟨?_, ?_⟩
  · have hW_term : (((p1 : Rat) / (D_coeff_int : Rat)) * F.re + ((q1 : Rat) / (D_coeff_int : Rat)) * F.im)
                 = sumListRat A (fun a => ratPow rho a * (((p1 : Rat) / (D_coeff_int : Rat)) * ((z.pow a).pow r0).re
                                                        + ((q1 : Rat) / (D_coeff_int : Rat)) * ((z.pow a).pow r0).im)) :=
      sumListQi_weighted_re_im A rho z r0 ((p1 : Rat) / (D_coeff_int : Rat)) ((q1 : Rat) / (D_coeff_int : Rat))
    rw [hW_term, ← sumListRat_add]
    have hf : (fun a => ratPow rho a * funcGGo r0 (z.pow a) (p1 :: ps) (q1 :: qs))
            = (fun a => ratPow rho a * (((p1 : Rat) / (D_coeff_int : Rat)) * ((z.pow a).pow r0).re
                                      + ((q1 : Rat) / (D_coeff_int : Rat)) * ((z.pow a).pow r0).im)
                      + ratPow rho a * funcGGo (r0 + 1) (z.pow a) ps qs) := by
      funext a; simp only [funcGGo]; grind
    rw [hf]
  · have hnu_dot : Qi.dot cEff nuHat
                 = sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                                         ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im)) (2 * n + 1) := by
      unfold nuHat; rw [sumRangeQi_dot]
      have hterm : ∀ m, Qi.dot cEff (Qi.smul (nu m : Rat) (wr.pow m))
                      = (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                       ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im) := by
        intro m; unfold wr; rw [Qi.pow_smul]
        have hpow_comm : (z.pow r0).pow m = (z.pow m).pow r0 := by rw [← Qi.pow_mul, ← Qi.pow_mul, Nat.mul_comm]
        rw [hpow_comm]; unfold Qi.dot Qi.smul cEff; simp only []; grind
      rw [show (fun m => Qi.dot cEff (Qi.smul (nu m : Rat) (wr.pow m)))
             = (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                        ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im)) from funext hterm]
    rw [hnu_dot, ← sumRangeRat_add]
    have hfun : (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) (ue1 :: ues) (ve1 :: ves))
              = (fun m => (nu m : Rat) * ratPow rho m * (((ue1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).re +
                                                         ((ve1 : Rat) / (D_coeff_int : Rat)) * ((z.pow m).pow r0).im) +
                          (nu m : Rat) * ratPow rho m * funcGGo (r0 + 1) (z.pow m) ues ves) := by
      funext m; simp only [funcGGo]; grind
    rw [hfun]

theorem fourier_freq_chain_laplace_psd {n : Nat} (hn : 100000000 ≤ n) (A : List Nat)
    (hA_le : ∀ a ∈ A, a ≤ n)
    (nu twoA : Nat → Nat)
    (hsumTwoA : sumRangeNat twoA (2 * n + 1) ≤ A.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A.flatMap (fun a => A.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0)) :
    let z := zetaN n
    let rho := rhoN n
    let F := fun r => sumListQi A (fun a => (Qi.smul rho (z.pow r)).pow a)
    let L0 := sumListRat A (fun a => ratPow rho a)
    let k := (A.length : Rat)
    let sumNuRho := sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
    ∀ (r0 : Nat) (cs : List (Option ConeData)) (wps wms us vs srs ps qs as bs ues ves irs iis ubs : List Int),
      checkCertLeafPsd r0 cs wps wms us vs srs ps qs as bs ues ves = true →
      checkITable r0 irs iis ubs = true →
      irs.length = wps.length →
      conesHold F r0 cs →
      (∀ idx, idx < wps.length → 1 ≤ r0 + idx ∧ r0 + idx ≤ R_max_nat) →
      (sumListRat A (fun a => sumListRat A (fun b => ratPow rho (a + b) * kernelKGo r0 (z.pow (if a ≥ b then a - b else b - a)) wps wms)))
      ≤ ((sumListInt srs : Rat) / (D_coeff_int : Rat)) * (L0 * L0)
      + L0 * sumListRat A (fun a => ratPow rho a * funcGGo r0 (z.pow a) ps qs)
      + (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) * (sumNuRho + k + ((4 : Rat) / 1000000) * (n : Rat))
      + 4 * (n : Rat) * ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      - 2 * (n : Rat) * ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
      + (((4 : Rat) / 1000000) * (n : Rat) + k) * ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat))
      - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcGGo r0 (z.pow m) ues ves) (2 * n + 1) := by
  intro z rho F L0 k sumNuRho r0 cs
  induction cs generalizing r0 with
  | nil =>
    intro wps wms us vs srs ps qs as bs ues ves irs iis ubs hchk hIt _ _ _
    cases wps with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases wms with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases us with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases vs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases srs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases ps with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases qs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases as with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases bs with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases ues with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    cases ves with | cons _ _ => simp only [checkCertLeafPsd] at hchk; cases hchk | nil =>
    rcases psd_chain_nil_aux (n := n) A nu rho z r0 with ⟨hL, hW0, hR⟩
    rw [hL, hW0, hR]
    simp [sumListInt, sumWpFreeInt, sumWpIabsInt, sumBI_lapInt, sumUvAbsInt, Rat.div_def]; grind
  | cons c1 cs ih =>
    intro wps wms us vs srs ps qs as bs ues ves irs iis ubs hchk hIt hlenIr hcones hbd
    cases wps with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons wp1 wps =>
    cases wms with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons wm1 wms =>
    cases us with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons u1 us =>
    cases vs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons v1 vs =>
    cases srs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons s1 srs =>
    cases ps with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons p1 ps =>
    cases qs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons q1 qs =>
    cases as with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons a1 as =>
    cases bs with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons b1 bs =>
    cases ues with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons ue1 ues =>
    cases ves with | nil => simp only [checkCertLeafPsd] at hchk; cases hchk | cons ve1 ves =>
    cases irs with | nil => simp at hlenIr | cons ir1 irs =>
    cases iis with | nil => simp only [checkITable] at hIt; cases hIt | cons ii1 iis =>
    cases ubs with | nil => simp only [checkITable] at hIt; cases hIt | cons ub1 ubs =>
    have hlenIr_rest : irs.length = wps.length := by simp at hlenIr; exact hlenIr
    unfold checkCertLeafPsd at hchk
    simp only [Bool.and_eq_true] at hchk
    have hbase := hchk.1.1.1
    have hpsdChk := hchk.1.1.2
    have hconeChk := hchk.1.2
    have hrestChk := hchk.2
    simp only [decide_eq_true_eq] at hbase
    have hwp_nn : (0 : Int) ≤ wp1 := hbase.1.1.1.1
    have hwm_nn : (0 : Int) ≤ wm1 := hbase.1.1.1.2
    have hue_eq : ue1 = u1 - a1 := hbase.1.2
    have hve_eq : ve1 = v1 - b1 := hbase.2
    have hpsdProp : (s1 = 0 ∧ p1 = 0 ∧ q1 = 0 ∧ u1 * u1 + v1 * v1 ≤ (2 * wm1) * (2 * wm1)) ∨
                    ((0 : Int) < 2 * s1 ∧ (0 : Int) < (2 * s1) * (4 * wm1 - 2 * u1) - p1 * p1 ∧ (0 : Int) ≤ det3Int s1 p1 q1 wm1 u1 v1) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpsdChk
      rcases hpsdChk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨h1, h2⟩, h3⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3⟩
    unfold checkITable at hIt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hIt
    have hI_sound := I_table_elem_sound hIt.1.1.1 hIt.1.1.2 hIt.1.2
    have hIt_rest := hIt.2
    have hr0_bd := hbd 0 (by simp)
    have hbd_rest : ∀ idx, idx < wps.length → 1 ≤ r0 + 1 + idx ∧ r0 + 1 + idx ≤ R_max_nat :=
      fun idx hidx => by have := hbd (idx + 1) (by simp; omega); omega
    have hLHS_split := psd_chain_LHS_split (n := n) A r0 wp1 wm1 wps wms
    rcases psd_chain_Fsq_bounds hn A hA_le nu twoA hsumTwoA hrep_id r0 with ⟨hFsq, hnu_ns, hsumNuRho_nn, hD_ns⟩
    have hSn_Ia := psd_chain_Sn_Ia hn (by omega) (by omega) hI_sound.1
    let cQi : Qi := ⟨(u1 : Rat) / (D_coeff_int : Rat), (v1 : Rat) / (D_coeff_int : Rat)⟩
    have hwm_bound : -(((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq)
                   ≤ ((s1 : Rat) / (D_coeff_int : Rat)) * (L0 * L0)
                     + L0 * (((p1 : Rat) / (D_coeff_int : Rat)) * (F r0).re + ((q1 : Rat) / (D_coeff_int : Rat)) * (F r0).im)
                     - Qi.dot cQi (F r0 * F r0) :=
      psd3_wm_bound hwm_nn hpsdProp L0 (F r0)
    rcases psd_chain_WG_splits (n := n) A nu rho z r0 p1 q1 ue1 ve1 ps qs ues ves with ⟨hW_split, hG_split⟩
    let cEff : Qi := ⟨(ue1 : Rat) / (D_coeff_int : Rat), (ve1 : Rat) / (D_coeff_int : Rat)⟩
    have hdot_expand : -Qi.dot cEff (F r0 * F r0)
        = -2 * Qi.dot cEff (Qi.geomSum (Qi.smul rho (z.pow r0)) n)
          - Qi.dot cEff (sumRangeQi (fun m => Qi.smul (nu m : Rat) ((Qi.smul rho (z.pow r0)).pow m)) (2 * n + 1))
          + Qi.dot cEff (sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) ((Qi.smul rho (z.pow r0)).pow m) else Qi.zero) (2 * n + 1)) := by
      rw [hFsq]; unfold Qi.dot Qi.smul
      rw [Qi.sub_re, Qi.sub_im, Qi.add_re, Qi.add_im]; simp only []; grind
    rcases psd_chain_cEff_dots (n := n) (natCast_nonneg A.length) ue1 ve1 ir1 ii1
      (Qi.geomSum (Qi.smul rho (z.pow r0)) n)
      (sumRangeQi (fun m => if m ≤ n then Qi.smul (twoA m : Rat) ((Qi.smul rho (z.pow r0)).pow m) else Qi.zero) (2 * n + 1))
      hSn_Ia hD_ns with ⟨hSn_dot, hDn_dot⟩
    have hdiff_split : ((2 * (wp1 - wm1) : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq
                     - ((2 * wm1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq := by
      have heq : (2 * (wp1 - wm1) : Int) = 2 * wp1 - 2 * wm1 := by omega
      rw [heq, Rat.intCast_sub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
    have hsr_eq : ((sumListInt (s1 :: srs) : Rat) / (D_coeff_int : Rat))
                = ((s1 : Rat) / (D_coeff_int : Rat)) + ((sumListInt srs : Rat) / (D_coeff_int : Rat)) := by
      simp only [sumListInt, Rat.intCast_add, Rat.div_def]; grind
    have hbi_eq : ((sumBI_lapInt (ue1 :: ues) (ve1 :: ves) (ir1 :: irs) (ii1 :: iis) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                = (((ue1 * ir1 + ve1 * ii1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                + ((sumBI_lapInt ues ves irs iis : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
      simp only [sumBI_lapInt, Rat.intCast_add, Rat.div_def]; grind
    have huv_eq : ((sumUvAbsInt (ue1 :: ues) (ve1 :: ves) : Rat) / (D_coeff_int : Rat))
                = (((Int.ofNat ue1.natAbs + Int.ofNat ve1.natAbs : Int) : Rat) / (D_coeff_int : Rat))
                + ((sumUvAbsInt ues ves : Rat) / (D_coeff_int : Rat)) := by
      simp only [sumUvAbsInt, Rat.intCast_add, Rat.div_def]; grind
    cases c1 with
    | none =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      have ha0 : a1 = 0 := hconeChk.1
      have hb0 : b1 = 0 := hconeChk.2
      have hcEff_eq : cEff = cQi := by
        apply Qi.ext <;> (unfold cEff cQi; simp only [hue_eq, hve_eq, ha0, hb0]; simp)
      have hih := ih (r0 + 1) wps wms us vs srs ps qs as bs ues ves irs iis ubs hrestChk hIt_rest hlenIr_rest hcones hbd_rest
      have hwp_bound := chain_wp_none_bound (n := n) hwp_nn (natCast_nonneg A.length) hsumNuRho_nn hFsq hSn_Ia hI_sound.2.1 hI_sound.2.2 hnu_ns hD_ns
      rw [← hcEff_eq] at hwm_bound
      have h2wp : (2 * (sumWpFreeInt (none :: cs) (wp1 :: wps) : Rat) / (D_coeff_int : Rat))
                = ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) + (2 * (sumWpFreeInt cs wps : Rat) / (D_coeff_int : Rat)) := by
        simp only [sumWpFreeInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]
        have h2c : ((2 : Int) : Rat) = 2 := rfl; rw [h2c]; grind
      have hswI_sp : ((sumWpIabsInt (none :: cs) (wp1 :: wps) (ub1 :: ubs) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   = (((wp1 * ub1 : Int) : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                   + ((sumWpIabsInt cs wps ubs : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))) := by
        simp only [sumWpIabsInt, Rat.intCast_add, Rat.intCast_mul, Rat.div_def]; grind
      rw [hsr_eq, hW_split, h2wp, hswI_sp, hbi_eq, huv_eq]
      exact chain_psd_step_none_alg hLHS_split hdiff_split hwp_bound hwm_bound hdot_expand hSn_dot hDn_dot hG_split hih
    | some cd =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hconeChk
      unfold conesHold at hcones
      have hih := ih (r0 + 1) wps wms us vs srs ps qs as bs ues ves irs iis ubs hrestChk hIt_rest hlenIr_rest hcones.2 hbd_rest
      let aQi : Qi := ⟨(a1 : Rat) / (D_coeff_int : Rat), (b1 : Rat) / (D_coeff_int : Rat)⟩
      have hwp_cone : ((2 * wp1 : Int) : Rat) / (D_coeff_int : Rat) * (F r0).normSq ≤ Qi.dot aQi (F r0 * F r0) :=
        cone_wp_bound hconeChk.1.1.1.1.1.1 hconeChk.1.1.1.1.1.2 hconeChk.1.1.1.1.2 hconeChk.1.1.1.2
          hconeChk.1.1.2 hwp_nn hconeChk.1.2 hconeChk.2 hcones.1
      have hdot_sub : Qi.dot aQi (F r0 * F r0) - Qi.dot cQi (F r0 * F r0) = -Qi.dot cEff (F r0 * F r0) := by
        unfold Qi.dot aQi cQi cEff; simp only []
        rw [hue_eq, hve_eq, Rat.intCast_sub, Rat.intCast_sub]
        simp only [Rat.div_def]; grind
      have hsw_eq : sumWpFreeInt (some cd :: cs) (wp1 :: wps) = sumWpFreeInt cs wps := rfl
      have hswI_eq : sumWpIabsInt (some cd :: cs) (wp1 :: wps) (ub1 :: ubs) = sumWpIabsInt cs wps ubs := rfl
      rw [hsr_eq, hW_split, hsw_eq, hswI_eq, hbi_eq, huv_eq]
      exact chain_psd_step_some_alg hLHS_split hdiff_split hwp_cone hwm_bound hdot_sub hdot_expand hSn_dot hDn_dot hG_split hih
theorem plain_comb_alg {w0 L0sq Krest rhs0 rhsRest : Rat}
    (hK : 0 ≤ w0 * L0sq + Krest)
    (hch : Krest ≤ rhsRest)
    (hL : w0 * L0sq ≤ w0 * rhs0) :
    0 ≤ w0 * rhs0 + rhsRest := by
  grind

theorem psd_comb_alg {w0 Wmax ss L0sq Krest Wterm rhs0 rhsRest : Rat}
    (hK : 0 ≤ w0 * L0sq + Krest)
    (hch : Krest ≤ ss * L0sq + Wterm + rhsRest)
    (hW : Wterm ≤ Wmax * L0sq)
    (hL : (w0 + Wmax + ss) * L0sq ≤ (w0 + Wmax + ss) * rhs0) :
    0 ≤ (w0 + Wmax + ss) * rhs0 + rhsRest := by
  grind

theorem assemble_laplace_ineq {w0eff Mfin I0 sw swI su BI n k sumNu sumNuRho Grest : Rat}
    (hcomb : 0 ≤ w0eff * (2 * (I0 + (1 : Rat) / 1000000) * n + sumNuRho)
                 + (2 * sw) * (sumNuRho + k + ((4 : Rat) / 1000000) * n) + 4 * n * swI - 2 * n * BI
                 + (((4 : Rat) / 1000000) * n + k) * su - Grest)
    (hG_env : (w0eff + 2 * sw) * sumNuRho - Grest ≤ Mfin * sumNu)
    (hmul_nu : Mfin * sumNu ≤ Mfin * (k * k + k - 2 * n)) :
    (2 * (Mfin - w0eff * I0 - 2 * swI + BI) - ((2 : Rat) / 1000000) * w0eff - ((8 : Rat) / 1000000) * sw - ((4 : Rat) / 1000000) * su) * n
    ≤ Mfin * (k * k) + (Mfin + 2 * sw + su) * k := by
  have h8 : 2 * ((4 : Rat) / 1000000) = (8 : Rat) / 1000000 := by grind
  have h2 : 2 * ((1 : Rat) / 1000000) = (2 : Rat) / 1000000 := by grind
  grind

theorem final_ratio_laplace_alg {numR denR mFin w0eff I0 sw swI su bi : Rat}
    (hR : denR * (10000000 * mFin)
        ≤ numR * (2 * (10000000 * mFin - w0eff * I0 - 2 * swI + bi)
                  - 20 * w0eff - 80 * sw - 40 * su - (10 * mFin + 20 * sw + 10 * su))) :
    denR * (mFin / 1000000)
    ≤ numR * ((2 * (mFin / 1000000 - (w0eff / 1000000) * (I0 / 10000000) - 2 * (swI / (1000000 * 10000000)) + bi / (1000000 * 10000000))
              - ((2 : Rat) / 1000000) * (w0eff / 1000000)
              - ((8 : Rat) / 1000000) * (sw / 1000000)
              - ((4 : Rat) / 1000000) * (su / 1000000))
             - (mFin / 1000000 + 2 * (sw / 1000000) + su / 1000000) / 1000000) := by
  have hpos : (0 : Rat) < 10000000000000 := by grind
  have hc6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
  have hc7 := Rat.mul_inv_cancel (10000000 : Rat) (by grind)
  have hc13 := Rat.mul_inv_cancel ((1000000 : Rat) * (10000000 : Rat)) (by grind)
  have hinv13 : ((1000000 : Rat) * (10000000 : Rat))⁻¹ = (1000000 : Rat)⁻¹ * (10000000 : Rat)⁻¹ := by grind
  have hL : denR * (mFin / 1000000) * 10000000000000 = denR * (10000000 * mFin) := by simp only [Rat.div_def]; grind
  have hRR : numR * ((2 * (mFin / 1000000 - (w0eff / 1000000) * (I0 / 10000000) - 2 * (swI / (1000000 * 10000000)) + bi / (1000000 * 10000000))
              - ((2 : Rat) / 1000000) * (w0eff / 1000000)
              - ((8 : Rat) / 1000000) * (sw / 1000000)
              - ((4 : Rat) / 1000000) * (su / 1000000))
             - (mFin / 1000000 + 2 * (sw / 1000000) + su / 1000000) / 1000000) * 10000000000000
           = numR * (2 * (10000000 * mFin - w0eff * I0 - 2 * swI + bi)
                  - 20 * w0eff - 80 * sw - 40 * su - (10 * mFin + 20 * sw + 10 * su)) := by
    simp only [Rat.div_def]; rw [hinv13]; grind
  exact rat_le_of_mul_le_mul_right hpos (by rw [hL, hRR]; exact hR)

theorem clean_aux {B A C n k : Rat}
    (h1 : B * n ≤ A * (k * k) + C * k) (h2 : C * k ≤ (C / 1000000) * n) :
    (B - C / 1000000) * n ≤ A * (k * k) := by
  have heq : (B - C / 1000000) * n = B * n - (C / 1000000) * n := by grind
  rw [heq]; grind

theorem comb_aux {numR denR A B n k : Rat}
    (h1 : denR * A * n ≤ numR * B * n) (h2 : numR * (B * n) ≤ numR * (A * (k * k))) :
    A * (denR * n) ≤ A * (numR * (k * k)) := by
  have hL : A * (denR * n) = denR * A * n := by grind
  have hM : numR * B * n = numR * (B * n) := by grind
  have hR : A * (numR * (k * k)) = numR * (A * (k * k)) := by grind
  rw [hL, hR]; rw [hM] at h1; exact Rat.le_trans h1 h2

-- Generic Hybrid (Plain + Selective PSD3W) Laplace-Tilted Leaf Soundness Theorem!
theorem leaf_proves_bound {NUM DEN : Nat} (hNUM_pos : 0 < NUM)
    {n : Nat} (hn1M : 1000000 ≤ n) (hn100M : 100000000 ≤ n)
    (A' : List Nat) (hA'_le : ∀ a ∈ A', a ≤ n) (hk_small : 1000000 * A'.length ≤ n)
    (nu twoA : Nat → Nat)
    (hsum_twoA : sumRangeNat twoA (2 * n + 1) ≤ A'.length)
    (hrep_id : ∀ m ≤ 2 * n,
      (((A'.flatMap (fun a => A'.map (fun b => a + b))).count m : Nat) : Rat)
      = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0))
    (hsumNu_rat : ((sumRangeNat nu (2 * n + 1) : Nat) : Rat)
                  ≤ (A'.length : Rat) * (A'.length : Rat) + (A'.length : Rat) - 2 * (n : Rat))
    (cert : LeafCert) (hchk : checkLeaf (Int.ofNat NUM) (Int.ofNat DEN) cert = true)
    (hcones : conesHold (fun r => sumListQi A' (fun a => (Qi.smul (rhoN n) ((zetaN n).pow r)).pow a)) 1 cert.cones) :
    DEN * n ≤ NUM * (A'.length * A'.length) := by
  unfold checkLeaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw0effpos, hMbpos⟩, hdMnn⟩, hlenWp⟩, hlenWm⟩, hlenUe⟩, hlenVe⟩, hpsdCertOk⟩, hchkK⟩, hchkG⟩, hratChk⟩
  let kNat := A'.length
  let rho := rhoN n
  let w0eff_int := w0effInt cert
  let sw_int := sumWpFreeInt cert.cones cert.wp_num
  have hrho_nn : 0 ≤ rho := rhoN_nonneg (by omega)
  have hrho_le1 : rho ≤ 1 := rhoN_le_one (by omega)
  have hK_nn : 0 ≤ sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a)))) := by
    apply sumListRat_nonneg; intro a ha
    apply sumListRat_nonneg; intro b hb
    have ha' := hA'_le a ha; have hb' := hA'_le b hb
    have hdiff_le : (if a ≥ b then a - b else b - a) ≤ n := by split <;> omega
    have hq1 := zetaN_pow_hex1 hn1M hdiff_le
    exact Rat.mul_nonneg (ratPow_nonneg hrho_nn (a + b)) (kernelK_nonneg cert hchkK (Qi.normSq_pow_one (zetaN_normSq n) _) (by grind))
  have hK_expand : sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a))))
                 = w0Cert cert * sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b)))
                 + sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num)) := by
    have h1 : ∀ a, sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a)))
                 = w0Cert cert * sumListRat A' (fun b => ratPow rho (a + b))
                 + sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num) := by
      intro a; unfold kernelK
      have hfun : (fun b => ratPow rho (a + b) * (w0Cert cert + kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num))
                = (fun b => w0Cert cert * ratPow rho (a + b) + ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num) := by
        funext b; grind
      rw [hfun, sumListRat_add, sumListRat_mul_left]
    rw [show (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelK cert ((zetaN n).pow (if a ≥ b then a - b else b - a))))
           = (fun a => w0Cert cert * sumListRat A' (fun b => ratPow rho (a + b))
                     + sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num)) from funext h1]
    rw [sumListRat_add, sumListRat_mul_left]
  have hw0eff_posR : 0 < (w0eff_int : Rat) / (D_wm_int : Rat) := rat_div_pos (intCast_pos hw0effpos) (intCast_pos (a := D_wm_int) (by decide))
  have hL0 := L0_sq_laplace_bound hn100M A' hA'_le nu twoA hrep_id
  have hlenIr : I_re_list.length = cert.wp_num.length := by
    have hIlen : I_re_list.length = R_max_nat := by decide
    omega
  -- Branch cleanly on cert.psd : Option Psd3WData to obtain the unified master bound hcomb_K!
  have hcomb_K :
      0 ≤ ((w0eff_int : Rat) / (D_wm_int : Rat)) * (2 * ((I0_ub_int : Rat) / (D_I_int : Rat) + (1 : Rat) / 1000000) * (n : Rat)
                                                    + sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1))
        + (2 * (sw_int : Rat) / (D_coeff_int : Rat)) * (sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) + (kNat : Rat) + ((4 : Rat) / 1000000) * (n : Rat))
        + 4 * (n : Rat) * ((sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
        - 2 * (n : Rat) * ((sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
        + (((4 : Rat) / 1000000) * (n : Rat) + (kNat : Rat)) * ((sumUvAbsInt cert.u_eff_num cert.v_eff_num : Rat) / (D_coeff_int : Rat))
        - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1) := by
    cases hpsd : cert.psd with
    | none =>
      rw [hpsd] at hpsdCertOk
      have hw0eff_eq : (w0eff_int : Rat) / (D_wm_int : Rat) = w0Cert cert := by
        unfold w0eff_int w0effInt w0Cert; rw [hpsd]
      have hchain := fourier_freq_chain_laplace hn100M A' hA'_le nu twoA hsum_twoA hrep_id
                       1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num
                       I_re_list I_im_list I_abs_ub_list hpsdCertOk cert_ITable hlenIr hcones (fun idx hidx => by omega)
      rw [hK_expand] at hK_nn
      have hm := Rat.mul_le_mul_of_nonneg_left hL0 (by grind : 0 ≤ (w0eff_int : Rat) / (D_wm_int : Rat))
      rw [hw0eff_eq] at hm ⊢
      have hfin := plain_comb_alg hK_nn hchain hm
      have hassoc : ∀ u c d e f g : Rat, u + (c + d - e + f - g) = u + c + d - e + f - g := fun _ _ _ _ _ _ => by grind
      rw [hassoc] at hfin; exact hfin
    | some pd =>
      rw [hpsd] at hpsdCertOk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpsdCertOk
      rcases hpsdCertOk with ⟨⟨⟨⟨hlenS, hlenP⟩, hlenQ⟩, hcertPsd⟩, hchkW⟩
      have hchain := fourier_freq_chain_laplace_psd hn100M A' hA'_le nu twoA hsum_twoA hrep_id
                       1 cert.cones cert.wp_num cert.wm_num cert.ur_num cert.vr_num pd.sr_num pd.pr_num pd.qr_num cert.ar_num cert.br_num cert.u_eff_num cert.v_eff_num
                       I_re_list I_im_list I_abs_ub_list hcertPsd cert_ITable hlenIr hcones (fun idx hidx => by omega)
      let L0 := sumListRat A' (fun a => ratPow rho a)
      have hL0_nn : 0 ≤ L0 := sumListRat_nonneg (fun a _ => ratPow_nonneg hrho_nn a)
      have hW_ub : L0 * sumListRat A' (fun a => ratPow rho a * funcGGo 1 ((zetaN n).pow a) pd.pr_num pd.qr_num)
                 ≤ WmaxCert pd * (L0 * L0) := by
        have hsum_le : sumListRat A' (fun a => ratPow rho a * funcGGo 1 ((zetaN n).pow a) pd.pr_num pd.qr_num)
                     ≤ sumListRat A' (fun a => ratPow rho a * WmaxCert pd) := by
          apply sumListRat_le; intro a ha
          exact Rat.mul_le_mul_of_nonneg_left
            (funcW_upper pd (by omega) hchkW (Qi.normSq_pow_one (zetaN_normSq n) a) (zetaN_pow_hex1_weight hn1M (hA'_le a ha)))
            (ratPow_nonneg hrho_nn a)
        have hmul_r : sumListRat A' (fun a => ratPow rho a * WmaxCert pd) = WmaxCert pd * L0 := by
          rw [show (fun a => ratPow rho a * WmaxCert pd) = (fun a => WmaxCert pd * ratPow rho a) from funext (fun a => by grind)]
          exact sumListRat_mul_left _ A' _
        rw [hmul_r] at hsum_le
        have hm := Rat.mul_le_mul_of_nonneg_left hsum_le hL0_nn
        grind
      have hw0eff_eq : (w0eff_int : Rat) / (D_wm_int : Rat)
                     = w0Cert cert + WmaxCert pd + ((sumListInt pd.sr_num : Rat) / (D_coeff_int : Rat)) := by
        unfold w0eff_int w0effInt w0Cert WmaxCert; rw [hpsd]
        have hDeq : (D_coeff_int : Rat) = (D_wm_int : Rat) := rfl
        rw [hDeq]; simp only [Rat.intCast_add, Rat.div_def]; grind
      have hL0sq : sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b))) = L0 * L0 := L0_sq_eq A' rho
      rw [hK_expand, hL0sq] at hK_nn
      rw [hL0sq] at hL0
      have hm := Rat.mul_le_mul_of_nonneg_left hL0 (by grind : 0 ≤ (w0eff_int : Rat) / (D_wm_int : Rat))
      rw [hw0eff_eq] at hm ⊢
      have hch' : sumListRat A' (fun a => sumListRat A' (fun b => ratPow rho (a + b) * kernelKGo 1 ((zetaN n).pow (if a ≥ b then a - b else b - a)) cert.wp_num cert.wm_num))
                ≤ ((sumListInt pd.sr_num : Rat) / (D_coeff_int : Rat)) * (L0 * L0)
                  + L0 * sumListRat A' (fun a => ratPow rho a * funcGGo 1 ((zetaN n).pow a) pd.pr_num pd.qr_num)
                  + ((2 * (sw_int : Rat) / (D_coeff_int : Rat)) * (sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1) + (kNat : Rat) + ((4 : Rat) / 1000000) * (n : Rat))
                    + 4 * (n : Rat) * ((sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                    - 2 * (n : Rat) * ((sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat)))
                    + (((4 : Rat) / 1000000) * (n : Rat) + (kNat : Rat)) * ((sumUvAbsInt cert.u_eff_num cert.v_eff_num : Rat) / (D_coeff_int : Rat))
                    - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1)) := by
        have hassoc : ∀ a b c d e f g : Rat, a + b + c + d - e + f - g = a + b + (c + d - e + f - g) := fun _ _ _ _ _ _ _ => by grind
        rw [← hassoc]; exact hchain
      have hfin := psd_comb_alg hK_nn hch' hW_ub hm
      have hassoc2 : ∀ u c d e f g : Rat, u + (c + d - e + f - g) = u + c + d - e + f - g := fun _ _ _ _ _ _ => by grind
      rw [hassoc2] at hfin; exact hfin
  -- Step 3: Laplace envelope sum bound (w0eff + 2*sw)*sumNuRho - G_rho_sum <= M_fin * sumNu
  have hMfin_eq : MFinCert cert = MBaseCert cert + deltaMCert cert := by
    unfold MFinCert MBaseCert deltaMCert D_Mbase_int D_wm_int
    have hc4 := Rat.mul_inv_cancel (10000 : Rat) (by grind)
    have hc6 := Rat.mul_inv_cancel (1000000 : Rat) (by grind)
    simp only [Rat.intCast_add, Rat.intCast_mul, Rat.div_def]
    have h100 : ((100 : Int) : Rat) = 100 := rfl; rw [h100]; grind
  have hG_env : ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) * sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
              - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1)
              ≤ MFinCert cert * ((sumRangeNat nu (2 * n + 1) : Nat) : Rat) := by
    have hpt : ∀ m < 2 * n + 1,
        (nu m : Rat) * ratPow rho m * (((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert ((zetaN n).pow m))
        ≤ (nu m : Rat) * MFinCert cert := by
      intro m hm
      have hGlo := funcG_laplace_lower cert w0eff_int sw_int (by omega) (by unfold R_max_nat at hlenUe; omega) hchkG
                     (Qi.normSq_pow_one (zetaN_normSq n) m) (zetaN_pow_arc6_weight hn1M (by omega))
      have hE1 := rho_mul_funcE_le_one hn100M (m := m) (by omega)
      have hrm_nn := ratPow_nonneg hrho_nn m
      have hrm_le1 := ratPow_le_one hrho_nn hrho_le1 m
      have hMb_nn : 0 ≤ MBaseCert cert := rat_div_nonneg (intCast_nonneg (by omega)) (intCast_pos (a := D_Mbase_int) (by decide))
      have hdM_nn : 0 ≤ deltaMCert cert := rat_div_nonneg (intCast_nonneg hdMnn) (intCast_pos (a := D_wm_int) (by decide))
      have h1 := Rat.mul_le_mul_of_nonneg_left hGlo hrm_nn
      have h2 : ratPow rho m * (MBaseCert cert * funcE ((zetaN n).pow m) + deltaMCert cert) ≤ MBaseCert cert + deltaMCert cert := by
        have ha := Rat.mul_le_mul_of_nonneg_left hE1 hMb_nn
        have hb := rat_mul_le_mul_of_nonneg_right hrm_le1 hdM_nn
        grind
      have h3 : ratPow rho m * (((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert ((zetaN n).pow m)) ≤ MFinCert cert := by
        rw [hMfin_eq]; exact Rat.le_trans h1 h2
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 (natCast_nonneg (nu m))
      grind
    have hsum_le := sumRangeRat_le (2 * n + 1) hpt
    have hlhs : sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * (((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert ((zetaN n).pow m))) (2 * n + 1)
              = ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) * sumRangeRat (fun m => (nu m : Rat) * ratPow rho m) (2 * n + 1)
              - sumRangeRat (fun m => (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) (2 * n + 1) := by
      have hsub : ∀ (f g : Nat → Rat) (N : Nat), sumRangeRat (fun m => f m - g m) N = sumRangeRat f N - sumRangeRat g N := by
        intro f g N; induction N with | zero => simp [sumRangeRat]; grind | succ N ih => simp only [sumRangeRat, ih]; grind
      rw [show (fun m => (nu m : Rat) * ratPow rho m * (((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) - funcG cert ((zetaN n).pow m)))
             = (fun m => ((w0eff_int : Rat) / (D_wm_int : Rat) + 2 * ((sw_int : Rat) / (D_coeff_int : Rat))) * ((nu m : Rat) * ratPow rho m)
                       - (nu m : Rat) * ratPow rho m * funcG cert ((zetaN n).pow m)) from funext (fun m => by grind)]
      rw [hsub, sumRangeRat_mul_left]
    have hrhs : sumRangeRat (fun m => (nu m : Rat) * MFinCert cert) (2 * n + 1)
              = MFinCert cert * ((sumRangeNat nu (2 * n + 1) : Nat) : Rat) := by
      rw [sumRangeNat_cast, ← sumRangeRat_mul_left]
      rw [show (fun m => (nu m : Rat) * MFinCert cert) = (fun m => MFinCert cert * (nu m : Rat)) from funext (fun m => by grind)]
    rw [hlhs, hrhs] at hsum_le; exact hsum_le
  -- Step 4: Assemble master inequality & apply integer ratio check
  unfold checkRatioInt at hratChk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hratChk
  rcases hratChk with ⟨⟨hsw_nn_i, hsu_nn_i⟩, hrat_int⟩
  let sw : Rat := (sw_int : Rat) / (D_coeff_int : Rat)
  let su : Rat := (sumUvAbsInt cert.u_eff_num cert.v_eff_num : Rat) / (D_coeff_int : Rat)
  let swI : Rat := (sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))
  let BI : Rat := (sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list : Rat) / ((D_coeff_int : Rat) * (D_I_int : Rat))
  let I0 : Rat := (I0_ub_int : Rat) / (D_I_int : Rat)
  let w0effR : Rat := (w0eff_int : Rat) / (D_wm_int : Rat)
  have hsw_nn : 0 ≤ sw := rat_div_nonneg (intCast_nonneg hsw_nn_i) (intCast_pos (by decide))
  have hsu_nn : 0 ≤ su := rat_div_nonneg (intCast_nonneg hsu_nn_i) (intCast_pos (by decide))
  have hMfin_pos : 0 < MFinCert cert := rat_div_pos (intCast_pos (by omega)) (intCast_pos (a := D_wm_int) (by decide))
  have hmul_nu := Rat.mul_le_mul_of_nonneg_left hsumNu_rat (by grind : 0 ≤ MFinCert cert)
  let A_num : Rat := MFinCert cert
  let B_eff : Rat := 2 * (MFinCert cert - w0effR * I0 - 2 * swI + BI) - ((2 : Rat) / 1000000) * w0effR - ((8 : Rat) / 1000000) * sw - ((4 : Rat) / 1000000) * su
  let C_k : Rat := MFinCert cert + 2 * sw + su
  have hmain_ineq : B_eff * (n : Rat) ≤ A_num * ((kNat : Rat) * (kNat : Rat)) + C_k * (kNat : Rat) := by
    have h2sw_eq : 2 * (sw_int : Rat) / (D_coeff_int : Rat) = 2 * sw := by unfold sw; rw [Rat.div_def, Rat.div_def]; grind
    rw [h2sw_eq] at hcomb_K
    exact assemble_laplace_ineq hcomb_K hG_env hmul_nu
  have hC_nn : 0 ≤ C_k := by grind
  have hk_le_n : (kNat : Rat) ≤ (n : Rat) / 1000000 := by
    rw [rat_le_div_iff_mul_le (by grind)]
    have h := natCast_le_natCast hk_small
    rw [natCast_mul_rat] at h
    have h1M : ((1000000 : Nat) : Rat) = (1000000 : Rat) := rfl; rw [h1M] at h; grind
  have hCk_le : C_k * (kNat : Rat) ≤ (C_k / 1000000) * (n : Rat) := by
    have h1 := Rat.mul_le_mul_of_nonneg_left hk_le_n hC_nn
    have h2 : C_k * ((n : Rat) / 1000000) = (C_k / 1000000) * (n : Rat) := by rw [Rat.div_def, Rat.div_def]; grind
    grind
  have hclean : (B_eff - C_k / 1000000) * (n : Rat) ≤ A_num * ((kNat : Rat) * (kNat : Rat)) := clean_aux hmain_ineq hCk_le
  have hratio : (DEN : Rat) * A_num ≤ (NUM : Rat) * (B_eff - C_k / 1000000) := by
    unfold A_num B_eff C_k MFinCert w0effR sw swI su BI I0 D_wm_int D_coeff_int D_I_int
    have hR := Rat.intCast_le_intCast.mpr hrat_int
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul] at hR
    have h10M : ((10000000 : Int) : Rat) = 10000000 := rfl
    have h2c : ((2 : Int) : Rat) = 2 := rfl
    have h10c : ((10 : Int) : Rat) = 10 := rfl
    have h20c : ((20 : Int) : Rat) = 20 := rfl
    have h40c : ((40 : Int) : Rat) = 40 := rfl
    have h80c : ((80 : Int) : Rat) = 80 := rfl
    have h100c : ((100 : Int) : Rat) = 100 := rfl
    have h1M : ((1000000 : Int) : Rat) = 1000000 := rfl
    have hNUMc : ((Int.ofNat NUM : Int) : Rat) = (NUM : Rat) := rfl
    have hDENc : ((Int.ofNat DEN : Int) : Rat) = (DEN : Rat) := rfl
    rw [h10M, h2c, h10c, h20c, h40c, h80c, hNUMc, hDENc] at hR
    rw [h1M, h10M]
    have hR' : (DEN : Rat) * (10000000 * (((100 * cert.M_base_num + cert.delta_M_num : Int) : Rat)))
             ≤ (NUM : Rat) * (2 * (10000000 * (((100 * cert.M_base_num + cert.delta_M_num : Int) : Rat))
                                   - (w0eff_int : Rat) * (I0_ub_int : Rat)
                                   - 2 * (sumWpIabsInt cert.cones cert.wp_num I_abs_ub_list : Rat)
                                   + (sumBI_lapInt cert.u_eff_num cert.v_eff_num I_re_list I_im_list : Rat))
                              - 20 * (w0eff_int : Rat) - 80 * (sw_int : Rat) - 40 * (sumUvAbsInt cert.u_eff_num cert.v_eff_num : Rat)
                              - (10 * (((100 * cert.M_base_num + cert.delta_M_num : Int) : Rat)) + 20 * (sw_int : Rat) + 10 * (sumUvAbsInt cert.u_eff_num cert.v_eff_num : Rat))) := by
      simp only [Rat.intCast_add, Rat.intCast_mul]; rw [h100c]; exact hR
    exact final_ratio_laplace_alg hR'
  have hstep1 := rat_mul_le_mul_of_nonneg_right hratio (natCast_nonneg n)
  have hstep2 := Rat.mul_le_mul_of_nonneg_left hclean (natCast_nonneg NUM)
  have hcomb : A_num * ((DEN : Rat) * (n : Rat)) ≤ A_num * ((NUM : Rat) * ((kNat : Rat) * (kNat : Rat))) := comb_aux hstep1 hstep2
  have hdiv := rat_le_of_mul_le_mul_left hMfin_pos hcomb
  have hrat_fin : ((DEN * n : Nat) : Rat) ≤ ((NUM * (kNat * kNat) : Nat) : Rat) := by
    rw [natCast_mul_rat, natCast_mul_rat, natCast_mul_rat]; grind
  exact natCast_le_of_rat_le hrat_fin

def NUM_target : Int := 43234
def DEN_target : Int := 100000

def leaf_0 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨1, 0, 1, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 562634
  M_base_num := 8478
  delta_M_num := 1409
  wp_num := [0, 0, 0, 0, 0, 508227, 0, 0, 0, 0, 56522, 13288, 0, 0, 0, 0, 0, 47527, 0, 0, 0, 0, 0, 15537, 0, 0, 0, 0, 0, 3745, 0, 0, 0, 0, 0, 219]
  wm_num := [0, 336689, 79266, 0, 0, 0, 417517, 0, 0, 0, 0, 0, 0, 0, 50834, 0, 0, 0, 0, 14472, 17621, 0, 0, 0, 0, 0, 8519, 0, 0, 0, 0, 0, 1215, 0, 0, 0]
  ur_num := [0, 401130, 38520, 0, 0, 0, 560774, 0, 0, 0, 0, 0, 0, 0, 75331, 0, 0, 0, 0, 26165, 27911, 0, 0, 0, 0, 0, 15401, 0, 0, 0, 0, 0, 2196, 0, 0, 0]
  vr_num := [0, 540861, 153780, 0, 0, 0, 618719, 0, 0, 0, 0, 0, 0, 0, 68276, 0, 0, 0, 0, 12375, 21475, 0, 0, 0, 0, 0, 7284, 0, 0, 0, 0, 0, 1039, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 1158449, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 257488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 401130, 38520, 0, 0, -1158449, 560774, 0, 0, 0, 0, 0, 0, 0, 75331, 0, 0, 0, 0, 26165, 27911, 0, 0, 0, 0, 0, 15401, 0, 0, 0, 0, 0, 2196, 0, 0, 0]
  v_eff_num := [0, 540861, 153780, 0, 0, -257488, 618719, 0, 0, 0, 0, 0, 0, 0, 68276, 0, 0, 0, 0, 12375, 21475, 0, 0, 0, 0, 0, 7284, 0, 0, 0, 0, 0, 1039, 0, 0, 0]
  PKr := [69, 125, 202, -120, -369, -825, -42, 481, 1858, 450, -190, -3126, -1072, -833, 4041, 3430, 1355, -6668, -2084, -3072, 5242, 2184, 7963, -1142, -10665, -10286, -1384, 16186, 41566, -57970, 6456, -10627, 22206, 5014, 20764, -59385, 31700]
  QKr := [-18, -17, -30, 77, 53, 144, -183, -67, -382, 339, 1, 758, -525, 217, -1182, 196, 161, 1763, -925, 255, -1829, 1699, -2592, 1719, 2466, 430, -1332, -6097, -3609, 23212, -19779, 12351, -22252, 23280, -8441]
  PG := [(-119, -15), (-4, -10), (52, -3), (1, -7), (-6, -70), (-2, -47), (-825, -49), (65, -38), (412, -6), (-29, -44), (-95, -515), (-23, -258), (-1565, -113), (-803, -147), (999, 65), (377, -115), (-259, -1242), (11, -962), (-4509, -1247), (1162, 509), (3638, 854), (-81, -168), (-707, -3084), (-145, -912), (-278, 3988), (3313, 2152), (-34464, -20494), (55959, -10540), (17235, 8786), (-23690, 8205), (5254, -18306), (-29266, -12532), (62560, 5007), (-56115, 40764)]
  QG := [(24, 22), (48, 15), (6, -10), (-10, 21), (25, 25), (8, 19), (187, 192), (358, 97), (0, -81), (-74, 197), (207, 194), (44, 127), (414, 645), (1089, 530), (387, 0), (-142, 525), (441, 783), (282, 554), (1006, 1983), (2377, 1366), (-25, -563), (-1047, 1575), (1372, 2093), (378, 874), (425, 1810), (1430, -352), (3026, 9283), (-1090, 5937), (-18761, -3226), (-7312, 10398), (7358, 1688), (-6479, 10982), (-5913, 17856)]
  psd := none
}

theorem leaf_0_ok : checkLeaf NUM_target DEN_target leaf_0 = true := by decide

def leaf_1 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨21, 20, 29, 5, 12, 13⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 734253
  M_base_num := 8637
  delta_M_num := 17
  wp_num := [0, 0, 0, 0, 0, 533538, 0, 0, 0, 0, 0, 109124, 0, 0, 0, 0, 0, 60333, 0, 0, 0, 0, 0, 31162, 0, 0, 0, 0, 0, 9453, 0, 0, 0, 0, 0, 910]
  wm_num := [0, 501426, 5990, 0, 0, 0, 434205, 0, 0, 0, 7392, 0, 0, 47807, 46119, 0, 0, 0, 0, 0, 46315, 0, 0, 0, 0, 0, 18557, 0, 0, 0, 0, 0, 3795, 0, 0, 0]
  ur_num := [0, 515569, 1758, 0, 0, 0, 292559, 0, 0, 0, -725, 0, 0, 70844, 47419, 0, 0, 0, 0, 0, 47621, 0, 0, 0, 0, 0, 22108, 0, 0, 0, 0, 0, 4483, 0, 0, 0]
  vr_num := [0, 860174, 11849, 0, 0, 0, 817646, 0, 0, 0, 14765, 0, 0, 64209, 79115, 0, 0, 0, 0, 0, 79450, 0, 0, 0, 0, 0, 29809, 0, 0, 0, 0, 0, 6123, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 798737, 0, 0, 0, 0, 0, 128314, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 823194, 0, 0, 0, 0, 0, 218248, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 515569, 1758, 0, 0, -798737, 292559, 0, 0, 0, -725, -128314, 0, 70844, 47419, 0, 0, 0, 0, 0, 47621, 0, 0, 0, 0, 0, 22108, 0, 0, 0, 0, 0, 4483, 0, 0, 0]
  v_eff_num := [0, 860174, 11849, 0, 0, -823194, 817646, 0, 0, 0, 14765, -218248, 0, 64209, 79115, 0, 0, 0, 0, 0, 79450, 0, 0, 0, 0, 0, 29809, 0, 0, 0, 0, 0, 6123, 0, 0, 0]
  PKr := [26989, 51836, 90512, 13063, -57663, -215339, -92116, -8177, 344999, 159886, 125903, -492092, -211495, -305770, 626663, 224869, 536827, -705852, -213925, -857112, 543703, 668399, 877885, -727183, -70499, -1400502, -679032, 1227429, 4695437, -4909309, 770342, -2460404, 1393865, 2819054, 1450500, -6525728, 3371741]
  QKr := [-3281, -571, -6725, 10729, -5006, 24192, -26051, 22305, -54848, 54060, -54882, 101622, -96908, 104815, -162349, 151419, -167389, 226761, -202682, 231452, -267683, 154849, -109506, 124821, -99946, 220001, -201778, -16772, -339722, 1206949, -1862067, 2344564, -2402559, 1509221, -409882]
  PG := [(6828, -35241), (14292, 4973), (6519, 29488), (-4151, 16367), (6844, -3153), (-8688, -9955), (3398, -162400), (63169, 46562), (24582, 133224), (-18756, 35839), (43104, -50662), (-42660, -29822), (-14, -347158), (164559, 178106), (14312, 309449), (-71602, -9962), (117088, -162474), (-105547, -9863), (-165062, -246074), (184785, -184168), (182668, 231932), (-237821, 1208603), (-233285, -310198), (-176562, -811262), (-196573, -335782), (-374445, 365926), (2125855, -3128240), (1882131, 5650788), (-2349212, 1671604), (-2396732, -2169810), (755049, -822297), (-225069, -6429241), (6095558, 5559758), (-5080674, -263430)]
  QG := [(-9005, 12779), (-6709, 22584), (554, 2749), (-16084, -6319), (-21622, 6867), (-14380, 6583), (-51620, 67721), (-29201, 98930), (-5123, -12466), (-95251, -26584), (-102623, 52954), (-57686, 30515), (-158005, 158292), (-101858, 206660), (-46824, -79711), (-265687, -58829), (-247412, 151741), (-120822, 40740), (-213772, 142029), (-184837, 316697), (-136283, 77993), (-25151, -347272), (-167678, -453115), (-331697, 69132), (250344, 323365), (553377, -168141), (-1131691, 623273), (-516255, -61147), (237579, -2439732), (-1313564, -678746), (662847, 356386), (-380959, 458927), (-2065178, 802538)]
  psd := none
}

theorem leaf_1_ok : checkLeaf NUM_target DEN_target leaf_1 = true := by decide

def leaf_2 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 20, 99, 101⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -15, 112, 113⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 725830
  M_base_num := 8624
  delta_M_num := 23
  wp_num := [0, 0, 0, 0, 0, 524054, 0, 0, 0, 0, 0, 378425, 0, 0, 0, 0, 0, 106306, 0, 0, 0, 0, 0, 31290, 0, 0, 0, 0, 0, 12862, 0, 0, 0, 0, 2686, 0]
  wm_num := [0, 500216, 0, 0, 0, 0, 423897, 0, 0, 0, 115323, 0, 217896, 28899, 12162, 0, 0, 0, 71392, 0, 5323, 15040, 0, 0, 0, 0, 21061, 0, 0, 0, 0, 0, 7266, 0, 0, 0]
  ur_num := [0, 514325, 0, 0, 0, 0, 285613, 0, 0, 0, -33843, 0, 146814, 24711, 8194, 0, 0, 0, 7006, 0, 7149, 10133, 0, 0, 0, 0, 23893, 0, 0, 0, 0, 0, 3531, 0, 0, 0]
  vr_num := [0, 858099, 0, 0, 0, 0, 798234, 0, 0, 0, 228149, 0, 410317, 52247, 22902, 0, 0, 0, 142611, 0, 7887, 28321, 0, 0, 0, 0, 34633, 0, 0, 0, 0, 0, 14096, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 308267, 0, 0, 0, 0, 0, 324365, 0, 0, 0, 0, 0, 407482, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 1007006, 0, 0, 0, 0, 0, 756852, 0, 0, 0, 0, 0, 269084, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 514325, 0, 0, 0, -308267, 285613, 0, 0, 0, -33843, -324365, 146814, 24711, 8194, 0, 0, -407482, 7006, 0, 7149, 10133, 0, 0, 0, 0, 23893, 0, 0, 0, 0, 0, 3531, 0, 0, 0]
  v_eff_num := [0, 858099, 0, 0, 0, -1007006, 798234, 0, 0, 0, 228149, -756852, 410317, 52247, 22902, 0, 0, -269084, 142611, 0, 7887, 28321, 0, 0, 0, 0, 34633, 0, 0, 0, 0, 0, 14096, 0, 0, 0]
  PKr := [81954, 148073, 26130, -60880, -251361, -115762, -44660, 357962, 161294, 179633, -473711, -100348, -321182, 107973, 417797, 1167805, -1299710, 28735, -838454, 107569, 636870, 2783488, -3970514, 2390532, -2544396, 443249, -314553, 6432365, -6953442, 2677931, -4393603, 3908576, 1108632, 1362596, -6014140, 3277435]
  QKr := [-13771, -1658, 12177, -8646, 44640, -47181, 42428, -84515, 72993, -68760, 122557, -121053, 135549, -125673, 6178, -80970, 348754, -511980, 655510, -611515, 268708, -309326, 920085, -1643939, 2279707, -2274929, 1609479, -1520041, 2122222, -2508743, 2846653, -2948470, 1939225, -550702]
  PG := [(74600, 2847), (-630, 63637), (-71920, 57246), (-60314, 3350), (6152, -10646), (12935, -11628), (145487, -71724), (-15726, 192974), (-140948, 177378), (-104087, 8249), (42184, -49730), (141272, -33640), (-123629, 175290), (-262854, 299017), (530985, 90405), (-1975289, 2034692), (-2154462, -1250890), (-336072, -3027638), (1407645, -1419967), (589453, 224122), (1649283, 366342), (-3470321, 1451728), (-187462, -3698391), (3160306, -1858859), (2538724, 1947307), (-2082860, 1217057), (1931883, -627129), (-3197298, 3129813), (-1371057, -3740941), (2323176, -1642589), (1590876, 1166352), (4779669, -2968422), (-98188, 10982263), (-5205692, -3207804)]
  QG := [(-33433, -3955), (-44731, 3477), (3233, -1254), (14566, -34005), (-23600, -26511), (-28323, 1145), (-96836, 30149), (-80823, 44681), (35208, -38727), (-27284, -110564), (-116156, -9561), (-123338, 46348), (-97137, 32803), (52952, -62301), (-282440, -282429), (308789, -743025), (953978, -977619), (210222, -171817), (261692, 779376), (690336, -3442), (-685396, -534007), (784697, 25564), (1767639, -210502), (-931904, -28195), (-908914, 980271), (958591, -272806), (-1226555, -683155), (358549, 42776), (2124449, -597115), (-990793, -570769), (-378847, 919762), (-1406533, 602367), (-2455211, -1255344)]
  psd := none
}

theorem leaf_2_ok : checkLeaf NUM_target DEN_target leaf_2 = true := by decide

def leaf_3 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 20, 99, 101⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨-15, 112, 113, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 1516176
  M_base_num := 8646
  delta_M_num := 23
  wp_num := [0, 0, 0, 0, 0, 532532, 0, 0, 0, 0, 0, 282679, 0, 0, 0, 0, 0, 99884, 0, 0, 0, 0, 0, 43828, 0, 0, 0, 0, 0, 17375, 0, 0, 0, 0, 3617, 0]
  wm_num := [533373, 363983, 0, 0, 0, 0, 426078, 0, 0, 52698, 0, 0, 209688, 0, 0, 0, 51937, 0, 0, 0, 61351, 0, 0, 0, 0, 0, 29038, 0, 0, 0, 0, 0, 9772, 0, 0, 0]
  ur_num := [914977, 374249, 0, 0, 0, 0, 207057, 0, 0, -5171, 0, 0, 61535, 0, 0, 0, -15241, 0, 0, 0, 73093, 0, 0, 0, 0, 0, 23616, 0, 0, 0, 0, 0, 9126, 0, 0, 0]
  vr_num := [548416, 624397, 0, 0, 0, 0, 826617, 0, 0, 105268, 0, 0, 414836, 0, 0, 0, 102748, 0, 0, 0, 98554, 0, 0, 0, 0, 0, 53002, 0, 0, 0, 0, 0, 17256, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 463308, 0, 0, 0, 0, 0, 489169, 0, 0, 0, 0, 0, -90804, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 992983, 0, 0, 0, 0, 0, 565358, 0, 0, 0, 0, 0, 189391, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [914977, 374249, 0, 0, 0, -463308, 207057, 0, 0, -5171, 0, -489169, 61535, 0, 0, 0, -15241, 90804, 0, 0, 73093, 0, 0, 0, 0, 0, 23616, 0, 0, 0, 0, 0, 9126, 0, 0, 0]
  v_eff_num := [548416, 624397, 0, 0, 0, -992983, 826617, 0, 0, 105268, 0, -565358, 414836, 0, 0, 0, 102748, -189391, 0, 0, 98554, 0, 0, 0, 0, 0, 53002, 0, 0, 0, 0, 0, 17256, 0, 0, 0]
  PKr := [83295, 165340, 57588, -53913, -293024, -169442, -44842, 372965, 276321, 134752, -445090, -360971, -254674, 489448, 414897, 346149, -554691, -24952, -759316, -282762, 837190, 1986246, -1722791, -169191, -818773, -702470, 1093530, 3518260, -2809616, -430728, -1908821, 6950, 4054225, 2375694, -8619546, 4342378]
  QKr := []
  PG := [(72487, -6255), (-21160, -26254), (-6044, -19956), (14485, 21640), (53752, 47687), (53956, -37326), (169198, -33173), (-80305, -22059), (18748, -5205), (88794, 94601), (136163, 82798), (91863, -93979), (315206, -108908), (-215269, 18575), (47324, 15678), (-291049, -404624), (529429, 633081), (-15248, -275972), (-179844, -254398), (14407, -258935), (1246579, 753406), (-2235630, 817706), (1280721, -419870), (511431, 1085669), (34998, 775056), (-1359257, -1067139), (1486214, 1612164), (-3290142, -60600), (1220490, 137860), (-418390, 1191347), (-1304174, -478995), (3992056, -2354004), (-2898792, 2442533), (1025831, -3845411)]
  QG := [(-25821, -29982), (-45349, 1066), (9032, 27507), (16957, -26512), (-29850, -42906), (-39899, -6482), (-92739, -64477), (-95374, 10757), (28862, 27629), (-4105, -105739), (-124019, -102977), (-102495, 6611), (-236671, -116166), (-213171, 53367), (56926, 19878), (-183898, 141516), (-80839, -2826), (-249502, -323049), (-463014, 244381), (99838, 382894), (-270187, -1015117), (113944, 300083), (1108591, -23100), (-398238, -990508), (-594972, 64720), (676688, 661583), (-155492, -1506795), (89154, 542414), (1384499, 340455), (24914, -1561561), (-832923, 219168), (-355326, -284049), (-1369732, -1675872)]
  psd := none
}

theorem leaf_3_ok : checkLeaf NUM_target DEN_target leaf_3 = true := by decide

def leaf_4 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2066383
  M_base_num := 8634
  delta_M_num := 23
  wp_num := [0, 0, 0, 0, 0, 487479, 0, 0, 0, 0, 0, 317144, 0, 0, 0, 0, 0, 51710, 0, 0, 0, 0, 0, 34639, 0, 0, 0, 0, 0, 24391, 0, 0, 0, 0, 4489, 0]
  wm_num := [1050982, 0, 125765, 0, 0, 0, 316385, 40789, 71289, 0, 0, 0, 255633, 0, 0, 0, 2254, 0, 0, 0, 47208, 0, 378, 0, 0, 0, 9349, 20711, 0, 0, 0, 0, 12149, 0, 0, 0]
  ur_num := [1802914, 0, 12342, 0, 0, 0, 213173, 19822, 6996, 0, 0, 0, 75018, 0, 0, 0, -1095, 0, 0, 0, 31807, 0, -111, 0, 0, 0, 13854, 2032, 0, 0, 0, 0, 5904, 0, 0, 0]
  vr_num := [1080625, 0, 251226, 0, 0, 0, 595779, 79132, 142406, 0, 0, 0, 505731, 0, 0, 0, 4371, 0, 0, 0, 88895, 0, 747, 0, 0, 0, 12556, 41372, 0, 0, 0, 0, 23568, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 97496, 0, 0, 0, 0, 0, 782981, 0, 0, 0, 0, 0, 3566, 0, 0, 0, 0, 0, 2389, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 974959, 0, 0, 0, 0, 0, 634289, 0, 0, 0, 0, 0, 146215, 0, 0, 0, 0, 0, 97946, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1802914, 0, 12342, 0, 0, -97496, 213173, 19822, 6996, 0, 0, -782981, 75018, 0, 0, 0, -1095, -3566, 0, 0, 31807, 0, -111, -2389, 0, 0, 13854, 2032, 0, 0, 0, 0, 5904, 0, 0, 0]
  v_eff_num := [1080625, 0, 251226, 0, 0, -974959, 595779, 79132, 142406, 0, 0, -634289, 505731, 0, 0, 0, 4371, -146215, 0, 0, 88895, 0, 747, -97946, 0, 0, 12556, 41372, 0, 0, 0, 0, 23568, 0, 0, 0]
  PKr := [86604, 183583, 63248, -91951, -333369, -151522, 118466, 222535, 260925, 107629, -338921, -363094, -235914, 359444, 400843, 354762, -216503, -422461, -638304, -287137, 796860, 2160312, -1605056, -699167, -820021, -18400, 1125367, 2556862, -2117888, -975593, -1124021, 225762, 1915209, 5478235, -10987796, 5183387]
  QKr := []
  PG := [(82424, 5818), (36427, 79168), (26091, 34175), (-28437, 47967), (-6027, 58569), (115890, 54907), (105280, 137821), (35790, 108027), (-87068, 72605), (-360658, 53498), (-77905, -295156), (-38551, -107977), (396304, -146314), (83138, 49712), (186789, 96533), (-540189, -70002), (200472, -293549), (29118, -4865), (301667, -153752), (-121192, -196734), (1685716, 283374), (-2289720, 3428863), (-2166437, -773433), (-2255222, 566692), (-187584, -889062), (-1640725, -1212180), (2820817, -172694), (-4275401, 1032825), (389605, -3882633), (-311920, -783924), (2349166, -942508), (1542776, -1632476), (6613651, 2289325), (-832638, 3748257)]
  QG := [(56283, -30307), (7447, -46518), (-13396, 14356), (35999, 35402), (44494, -3809), (123002, -55032), (25363, -130580), (-71921, 45458), (84916, 129493), (-102404, 56849), (-26424, 82550), (-14171, -81886), (22482, -168127), (-77903, -85576), (-33423, 64012), (-163158, 166937), (130238, 26360), (68523, -244792), (-289920, -209704), (-272697, 260456), (1418192, -329739), (-640827, 1240271), (657581, 1623544), (489823, -38605), (-846594, -31240), (-455416, 622477), (970369, -292687), (-2065737, 509036), (-471597, 864126), (332724, -533825), (-397267, -1311830), (-320905, -943360), (2095403, -2105423)]
  psd := none
}

theorem leaf_4_ok : checkLeaf NUM_target DEN_target leaf_4 = true := by decide

def leaf_5 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, some ⟨-20, 21, 29, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2437217
  M_base_num := 8629
  delta_M_num := 66
  wp_num := [0, 0, 0, 0, 0, 453437, 0, 0, 0, 0, 0, 299529, 0, 0, 0, 0, 0, 38271, 0, 0, 0, 0, 0, 180208, 0, 0, 0, 0, 52560, 0, 0, 0, 0, 0, 3232, 0]
  wm_num := [1281650, 0, 66100, 0, 0, 0, 301929, 32711, 70138, 0, 0, 0, 239918, 0, 0, 0, 0, 0, 0, 0, 0, 0, 151499, 0, 0, 0, 87083, 0, 0, 0, 0, 14687, 0, 0, 0, 0]
  ur_num := [2198614, 0, 6487, 0, 0, 0, 203433, 15896, 6883, 0, 0, 0, 23544, 0, 0, 0, 0, 0, 0, 0, 0, 0, -129548, 0, 0, 0, 86239, 0, 0, 0, 0, 21764, 0, 0, 0, 0]
  vr_num := [1317799, 0, 132039, 0, 0, 0, 568558, 63461, 140107, 0, 0, 0, 479257, 0, 0, 0, 0, 0, 0, 0, 0, 0, 273906, 0, 0, 0, 151150, 0, 0, 0, 0, 19726, 0, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 90687, 0, 0, 0, 0, 0, 673501, 0, 0, 0, 0, 0, 2639, 0, 0, 0, 0, 0, -509555, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 906876, 0, 0, 0, 0, 0, 599058, 0, 0, 0, 0, 0, 108216, 0, 0, 0, 0, 0, 12428, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2198614, 0, 6487, 0, 0, -90687, 203433, 15896, 6883, 0, 0, -673501, 23544, 0, 0, 0, 0, -2639, 0, 0, 0, 0, -129548, 509555, 0, 0, 86239, 0, 0, 0, 0, 21764, 0, 0, 0, 0]
  v_eff_num := [1317799, 0, 132039, 0, 0, -906876, 568558, 63461, 140107, 0, 0, -599058, 479257, 0, 0, 0, 0, -108216, 0, 0, 0, 0, 273906, -12428, 0, 0, 151150, 0, 0, 0, 0, 19726, 0, 0, 0, 0]
  PKr := [59218, 130181, 216025, 29119, -237940, -618197, -72992, 753725, 424422, -18682, -1126053, 498982, -212642, -55821, 361189, 473479, 15708, -538163, -665142, -346833, 732505, 2060971, -1249581, -808515, -847287, -5447, 970798, 2404974, -1710527, -858928, -1286271, -306812, 2069259, 6465891, -11998119, 5457818]
  QKr := []
  PG := [(-111189, 164606), (39843, -49741), (106097, 133103), (-190304, -21569), (-61799, -76339), (-952415, 987851), (219047, -366037), (497872, 847075), (-746612, 2938607), (-2371155, -2391576), (3093115, 2209133), (-4056069, 2262503), (-956231, -2739734), (1738180, 2493486), (-5590174, -1519774), (2810468, -3538963), (-2728201, 3251714), (-2631104, -4416232), (3908781, -907590), (-6939731, 1653732), (4568913, -11372538), (1599791, 7985734), (-9580258, -7699347), (9523139, -5381336), (-658844, 9356044), (-5659718, -12056020), (18188387, 3255118), (-12461342, 6068953), (5387242, -15839750), (11149865, 12270039), (-14881640, 3520171), (9486780, -7305177), (-438133, 9406956)]
  QG := [(-7885, -35635), (-4199, 83357), (11310, 28307), (23356, -7908), (-44191, 63528), (-33059, -186022), (-155501, 549671), (-30341, 215271), (-413242, -388719), (839242, 1244394), (-806267, 541003), (-59399, 352765), (-21318, 1662704), (-1326311, 474295), (298939, 715915), (-1358392, 1341748), (-1120789, -446356), (-490711, 942733), (-1643746, 694097), (-14002, -1454531), (-1769920, 3013954), (-2096085, -2565055), (34961, -1121717), (-2961406, 1073268), (-1037987, -3265000), (1299096, -45881), (-4669150, 64535), (2824493, -3874791), (103590, 662652), (-3649303, -1868262), (3986444, -2550427), (-1309411, 1130979)]
  psd := none
}

theorem leaf_5_ok : checkLeaf NUM_target DEN_target leaf_5 = true := by decide

def leaf_6 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 1353830
  M_base_num := 8464
  delta_M_num := 1477
  wp_num := [0, 0, 0, 0, 0, 456174, 0, 0, 0, 0, 0, 302885, 0, 0, 0, 0, 0, 192266, 0, 0, 0, 0, 0, 225346, 0, 0, 0, 0, 33890, 0, 0, 0, 0, 0, 0, 1519]
  wm_num := [632666, 0, 175566, 17336, 0, 0, 296590, 0, 22400, 103646, 0, 0, 182616, 0, 0, 0, 149409, 0, 0, 0, 0, 125741, 57749, 0, 0, 115258, 0, 0, 0, 0, 0, 9695, 0, 0, 0, 0]
  ur_num := [1085311, 0, 17229, -5087, 0, 0, 144131, 0, 2198, -30416, 0, 0, 118314, 0, 0, 0, -43845, 0, 0, 0, 0, -62860, -108745, 0, 0, 197720, 0, 0, 0, 0, 0, 6532, 0, 0, 0, 0]
  vr_num := [650511, 0, 350709, 34296, 0, 0, 575403, 0, 44746, 205047, 0, 0, 345317, 0, 0, 0, 295582, 0, 0, 0, 0, 243414, 38910, 0, 0, 118509, 0, 0, 0, 0, 0, 18255, 0, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 91235, 0, 0, 0, 0, 0, 259616, 0, 0, 0, 0, 0, 13260, 0, 0, 0, 0, 0, -15541, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 912348, 0, 0, 0, 0, 0, 605771, 0, 0, 0, 0, 0, 543650, 0, 0, 0, 0, 0, -637186, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1085311, 0, 17229, -5087, 0, -91235, 144131, 0, 2198, -30416, 0, -259616, 118314, 0, 0, 0, -43845, -13260, 0, 0, 0, -62860, -108745, 15541, 0, 197720, 0, 0, 0, 0, 0, 6532, 0, 0, 0, 0]
  v_eff_num := [650511, 0, 350709, 34296, 0, -912348, 575403, 0, 44746, 205047, 0, -605771, 345317, 0, 0, 0, 295582, -543650, 0, 0, 0, 243414, 38910, 637186, 0, 118509, 0, 0, 0, 0, 0, 18255, 0, 0, 0, 0]
  PKr := [342, 625, 895, 1151, -904, -2789, -4817, 869, 6021, 12349, -6061, -22560, 7897, 12200, -3098, 346, 4732, -11795, 3559, -4233, -698, 8076, 21152, -25437, -14143, 10389, 5058, 4113, 21744, -30141, -10209, 3616, 14492, 3230, 33107, -81409, 44380]
  QKr := [-34, -55, -51, -59, 150, 302, 298, -390, -798, -814, 1405, 2766, -2294, -3023, 2182, 1635, -1310, 717, -1316, -377, 3383, -1224, -6416, 5136, 6600, -6484, -4432, 4327, -351, 2629, 1732, -6870, -1609, 8935, -4388]
  PG := [(799, -441), (-186, 573), (-607, 356), (-362, 22), (45, -340), (93, -407), (3933, -10046), (2212, 7015), (26510, 2197), (-12040, 23510), (-16330, 1202), (-22233, -6461), (-4963, -11798), (3645, -7569), (-24480, 969), (13219, -14567), (7488, -8098), (-1548, 1541), (-3135, 2934), (9383, -3140), (-25310, 18962), (-8928, -25791), (21785, -18358), (9794, -2863), (-3842, 3973), (15560, 9073), (-51268, 12250), (4554, -32844), (16828, -14888), (22795, -14948), (15143, -15418), (45278, 50094), (-57385, -7950)]
  QG := [(-403, 158), (-252, 158), (20, -22), (-44, -106), (-140, 81), (-127, 122), (-2650, 4703), (-1019, 3388), (-14168, 358), (-11795, -657), (-6369, -1330), (-4330, -1564), (-3893, 3833), (-4139, -298), (2530, 3080), (-718, 550), (-7900, 3488), (-3420, 5602), (-267, -575), (-11702, 880), (4201, -4246), (2971, -3774), (-9284, 2791), (-6547, 6548), (-2184, 802), (-16434, -1948), (10192, -1829), (5179, -5469), (-7768, 1646), (-5113, 8056), (-7295, 4602), (-27468, -186)]
  psd := none
}

theorem leaf_6_ok : checkLeaf NUM_target DEN_target leaf_6 = true := by decide

def leaf_7 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 1671600
  M_base_num := 8430
  delta_M_num := 3320
  wp_num := [0, 0, 0, 0, 0, 500785, 0, 0, 0, 0, 0, 345671, 0, 0, 0, 0, 0, 166142, 0, 0, 0, 0, 0, 214429, 0, 0, 0, 0, 20030, 0, 0, 0, 0, 0, 6644, 0]
  wm_num := [703176, 219030, 51892, 0, 0, 0, 378321, 0, 4848, 91996, 0, 0, 240392, 0, 0, 27796, 65497, 0, 0, 0, 131062, 0, 0, 0, 163065, 0, 0, 0, 0, 0, 0, 0, 10644, 0, 0, 1427]
  ur_num := [1206268, 225207, 5092, 0, 0, 0, 183849, 0, 1423, -9028, 0, 0, 205561, 0, 0, 2728, -31829, 0, 0, 0, 52136, 0, 0, 0, 110089, 0, 0, 0, 0, 0, 0, 0, 18019, 0, 0, -1916]
  vr_num := [723009, 375735, 103659, 0, 0, 0, 733965, 0, 9590, 183770, 0, 0, 434623, 0, 0, 55525, 127067, 0, 0, 0, 256567, 0, 0, 0, 306974, 0, 0, 0, 0, 0, 0, 0, 11304, 0, 0, -2114]
  ar_num := [0, 0, 0, 0, 0, 100157, 0, 0, 0, 0, 0, 296290, 0, 0, 0, 0, 0, 11458, 0, 0, 0, 0, 0, 677038, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 1001571, 0, 0, 0, 0, 0, 691344, 0, 0, 0, 0, 0, 469782, 0, 0, 0, 0, 0, -89045, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1206268, 225207, 5092, 0, 0, -100157, 183849, 0, 1423, -9028, 0, -296290, 205561, 0, 0, 2728, -31829, -11458, 0, 0, 52136, 0, 0, -677038, 110089, 0, 0, 0, 0, 0, 0, 0, 18019, 0, 0, -1916]
  v_eff_num := [723009, 375735, 103659, 0, 0, -1001571, 733965, 0, 9590, 183770, 0, -691344, 434623, 0, 0, 55525, 127067, -469782, 0, 0, 256567, 0, 0, 89045, 306974, 0, 0, 0, 0, 0, 0, 0, 11304, 0, 0, -2114]
  PKr := [-278, 780, 1596, 600, -183, -1722, -3493, -1292, 1464, 6170, 10660, -17800, -2316, -1964, 9946, 2932, 1291, -6262, -1052, -4896, -2144, 9154, 18495, -20515, -3910, -2104, -3740, 11085, 27234, -28175, -7197, -10253, 6113, 29040, 28486, -94915, 51368]
  QKr := []
  PG := [(-7, -40), (109, -35), (33, 88), (166, 304), (-788, 566), (-420, -630), (-337, -112), (342, -864), (164, 531), (-108, -275), (-35, 131), (-1195, 4084), (-21302, -5536), (8614, -36762), (19648, 910), (21201, -6266), (-4063, 32218), (-9949, -21807), (8261, -1603), (25327, -4348), (4231, 23238), (2394, 19005), (-26883, 12367), (-18980, -12382), (-1665, -35242), (54007, -11520), (1860, 56697), (-17757, -4064), (-36781, 9145), (19761, -45630), (-721, 4113), (60373, 2019), (-26906, 51396), (656, 15840), (-71366, 12805), (-5087, -59140), (16476, -1654)]
  QG := [(32, -56), (-36, -59), (-6, 1), (-70, 481), (412, 314), (19, -44), (-440, -34), (-163, 373), (257, 102), (375, 35), (-255, -272), (-6187, 4557), (-5291, -6036), (-15371, -766), (-5038, -2541), (-647, -2469), (-781, -2161), (-2914, 6214), (-3560, -5772), (470, -9886), (1697, -843), (7442, 13869), (-254, -1665), (-19350, 3752), (8514, -7402), (-5200, -11057), (-3945, 498), (2731, 14646), (31, 740), (-24509, 3627), (11623, -10448), (8264, -11431), (-2132, 6486), (-3347, 22673), (-6322, -25), (-18521, 18895)]
  psd := none
}

theorem leaf_7_ok : checkLeaf NUM_target DEN_target leaf_7 = true := by decide

def leaf_8 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2580000
  M_base_num := 8640
  delta_M_num := 21
  wp_num := [0, 0, 0, 0, 0, 424922, 0, 0, 0, 0, 0, 244824, 0, 0, 0, 0, 0, 253699, 0, 0, 0, 0, 0, 68611, 0, 0, 0, 0, 0, 24173, 0, 0, 0, 0, 4750, 0]
  wm_num := [1313359, 97137, 0, 0, 0, 0, 306269, 0, 7480, 90175, 0, 0, 130921, 0, 0, 0, 201537, 0, 0, 0, 108456, 0, 0, 0, 0, 0, 42434, 0, 0, 0, 0, 0, 13084, 0, 0, 0]
  ur_num := [2253011, 99876, 0, 0, 0, 0, 206357, 0, 734, -26463, 0, 0, 12848, 0, 0, 0, -83362, 0, 0, 0, 111514, 0, 0, 0, 0, 0, 24494, 0, 0, 0, 0, 0, 13453, 0, 0, 0]
  vr_num := [1350403, 166633, 0, 0, 0, 0, 576730, 0, 14941, 178397, 0, 0, 261526, 0, 0, 0, 393893, 0, 0, 0, 186050, 0, 0, 0, 0, 0, 81151, 0, 0, 0, 0, 0, 22445, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 169969, 0, 0, 0, 0, 0, 209850, 0, 0, 0, 0, 0, -507399, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 849845, 0, 0, 0, 0, 0, 489649, 0, 0, 0, 0, 0, 217457, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2253011, 99876, 0, 0, 0, -169969, 206357, 0, 734, -26463, 0, -209850, 12848, 0, 0, 0, -83362, 507399, 0, 0, 111514, 0, 0, 0, 0, 0, 24494, 0, 0, 0, 0, 0, 13453, 0, 0, 0]
  v_eff_num := [1350403, 166633, 0, 0, 0, -849845, 576730, 0, 14941, 178397, 0, -489649, 261526, 0, 0, 0, 393893, -217457, 0, 0, 186050, 0, 0, 0, 0, 0, 81151, 0, 0, 0, 0, 0, 22445, 0, 0, 0]
  PKr := [83638, 183123, 76222, -79652, -340694, -228320, -6105, 475348, 381312, 98572, -642187, -537936, -202015, 863138, 660805, 159187, -1426988, 458414, -500432, -84690, 755241, 1346057, -1056044, -796711, -373686, -388127, 845288, 2590781, -1466117, -1018478, -1546121, -490381, 2715179, 6405775, -12434516, 5679234]
  QKr := []
  PG := [(-16450, -7595), (2388, -3142), (-25645, -10405), (-2877, -5533), (-28854, -24227), (-12592, -7595), (-65567, -73905), (-5546, -20064), (-79669, -99013), (-16523, -39867), (-63911, -142480), (-37416, -63663), (-150782, -228074), (-11480, -105609), (-174139, -258960), (-229430, 180905), (-323490, -662912), (-293527, 331561), (-363547, -746815), (-608645, 265586), (-319011, -919836), (-534511, 76487), (-193670, -888554), (-516423, -381701), (132645, -943164), (-288385, -521284), (121238, -1144836), (539784, -220594), (35859, -1081228), (986959, 118794), (371211, -1014504), (479550, 667355), (85862, -1399165), (864570, 300925)]
  QG := [(-53074, -20482), (-44720, 46943), (15534, 26201), (-992, -32500), (-58781, -25114), (-63221, 37070), (-142956, -62699), (-156559, 102069), (6990, 46317), (-52335, -109863), (-199704, -70516), (-198810, 77536), (-453832, -74095), (-352851, 350600), (68798, 67942), (-814998, 705027), (-169178, 197111), (-853087, 156244), (-703509, 575544), (-346347, 565382), (-456830, -297929), (-394251, 410891), (263322, -35377), (-746879, -800854), (-1062906, 442428), (122459, 681714), (-590553, -1272303), (-529168, 1078148), (1093678, -475092), (-586171, -1273493), (-882466, 558255), (-417097, 475205), (-2648314, -1117268)]
  psd := none
}

theorem leaf_8_ok : checkLeaf NUM_target DEN_target leaf_8 = true := by decide

def leaf_9 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨-1, 0, 1, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 623735
  M_base_num := 8428
  delta_M_num := 3141
  wp_num := [0, 0, 0, 0, 0, 446023, 0, 0, 0, 0, 0, 86350, 0, 0, 0, 0, 0, 411356, 0, 0, 0, 0, 0, 37885, 0, 0, 0, 0, 0, 8672, 0, 0, 0, 0, 0, 1152]
  wm_num := [0, 384467, 21471, 64492, 7640, 0, 177204, 152226, 0, 0, 0, 0, 0, 0, 0, 0, 324810, 0, 0, 146388, 0, 0, 0, 0, 0, 0, 21337, 0, 0, 0, 0, 0, 0, 3041, 0, 0]
  ur_num := [0, 395311, 2107, -31340, -3712, 0, 86114, 73976, 0, 0, 0, 0, 0, 0, 0, 0, -436258, 0, 0, 290232, 0, 0, 0, 0, 0, 0, -10369, 0, 0, 0, 0, 0, 0, 1477, 0, 0]
  vr_num := [0, 659536, 42890, 125118, 14821, 0, 343786, 295327, 0, 0, 0, 0, 0, 0, 0, 0, 481336, 0, 0, 36609, 0, 0, 0, 0, 0, 0, 41394, 0, 0, 0, 0, 0, 0, 5898, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 535720, 0, 0, 0, 0, 0, 777660, 0, 0, 0, 0, 0, -822712, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 892047, 0, 0, 0, 0, 0, 172700, 0, 0, 0, 0, 0, -722032, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 395311, 2107, -31340, -3712, -535720, 86114, 73976, 0, 0, 0, -777660, 0, 0, 0, 0, -436258, 822712, 0, 290232, 0, 0, 0, 0, 0, 0, -10369, 0, 0, 0, 0, 0, 0, 1477, 0, 0]
  v_eff_num := [0, 659536, 42890, 125118, 14821, -892047, 343786, 295327, 0, 0, 0, -172700, 0, 0, 0, 0, 481336, 722032, 0, 36609, 0, 0, 0, 0, 0, 0, 41394, 0, 0, 0, 0, 0, 0, 5898, 0, 0]
  PKr := [334, 527, 4, -249, -978, -1733, 39, 1300, 4097, 540, -694, -6987, -1519, -1990, 8730, 17279, -12325, -33347, 41483, -25032, 11261, -571, 18216, -23940, 7467, -25116, 21585, 11140, 18174, -37624, 1771, -14171, 25414, 15021, 6473, -57569, 34540]
  QKr := [-99, -93, 100, 109, 221, 223, -290, -363, -994, 893, 238, 1929, -1468, 431, -2850, -2626, 6559, 7706, -18103, 10577, -6616, 15233, -22419, 13461, 825, 5664, -12786, -3340, 1616, 23320, -17882, -60, -12650, 23575, -10232]
  PG := [(262, 32), (-98, 116), (-249, 27), (-70, -88), (53, -13), (81, -31), (16, -122), (1426, 1114), (-1030, 467), (-1569, -661), (-66, -790), (348, 27), (556, 23), (459, -659), (5301, -11216), (3115, 6674), (39535, -10276), (5281, 54126), (-49887, 24595), (-36504, -31072), (4601, -21456), (13812, -4229), (-18035, 17671), (-3039, -10126), (3350, -23860), (9067, -9787), (22055, 5632), (5940, 21010), (-58722, 15168), (-7470, -44828), (30117, -37547), (33095, -3175), (75477, -3472), (-27880, 117786), (-49473, -53208)]
  QG := [(-108, -31), (-128, 3), (26, 35), (36, -39), (-59, -13), (-31, 23), (-68, 23), (-604, -456), (-712, -401), (5, 217), (245, -84), (-317, -232), (-311, 49), (-510, -8), (-3697, 4737), (-1663, 6060), (-17156, 5419), (-24223, -346), (-2104, -5941), (-3, -3426), (-4908, 8773), (-625, 3907), (-273, -6121), (-493, -2341), (-2434, 712), (-5046, 6333), (-7645, 2983), (-14811, -6405), (5422, -3539), (14523, -4151), (-8040, 1115), (-5538, 15974), (-22514, 4764), (-24242, -19118)]
  psd := none
}

theorem leaf_9_ok : checkLeaf NUM_target DEN_target leaf_9 = true := by decide

def leaf_10 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 563293
  M_base_num := 8211
  delta_M_num := 2160
  wp_num := [0, 0, 0, 0, 0, 463046, 0, 0, 0, 0, 0, 170121, 0, 0, 0, 0, 0, 516824, 0, 0, 0, 0, 37987, 0, 0, 0, 0, 0, 0, 3910, 0, 0, 0, 0, 0, 2146]
  wm_num := [22485, 308943, 0, 128911, 0, 0, 183994, 140292, 4931, 0, 60663, 0, 0, 0, 0, 235970, 30849, 0, 340710, 0, 0, 0, 0, 0, 0, 14522, 0, 0, 0, 0, 0, 0, 0, 0, 3095, 0]
  ur_num := [38571, 317656, 0, -62645, 0, 0, 89413, 94526, 1447, 0, -5953, 0, 0, 0, 0, -242625, -59849, 0, 615996, 0, 0, 0, 0, 0, 0, -14931, 0, 0, 0, 0, 0, 0, 0, 0, -908, 0]
  vr_num := [23119, 529978, 0, 250095, 0, 0, 356959, 264182, 9755, 0, 121178, 0, 0, 0, 0, 404795, 14991, 0, -291344, 0, 0, 0, 0, 0, 0, 24912, 0, 0, 0, 0, 0, 0, 0, 0, 6123, 0]
  ar_num := [0, 0, 0, 0, 0, 313377, 0, 0, 0, 0, 0, 661976, 0, 0, 0, 0, 0, -35643, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 926092, 0, 0, 0, 0, 0, 340243, 0, 0, 0, 0, 0, -1461366, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [38571, 317656, 0, -62645, 0, -313377, 89413, 94526, 1447, 0, -5953, -661976, 0, 0, 0, -242625, -59849, 35643, 615996, 0, 0, 0, 0, 0, 0, -14931, 0, 0, 0, 0, 0, 0, 0, 0, -908, 0]
  v_eff_num := [23119, 529978, 0, 250095, 0, -926092, 356959, 264182, 9755, 0, 121178, -340243, 0, 0, 0, 404795, 14991, 1461366, -291344, 0, 0, 0, 0, 0, 0, 24912, 0, 0, 0, 0, 0, 0, 0, 0, 6123, 0]
  PKr := [601, 114, 238, -317, -544, -1279, -241, 206, 1841, 2933, 253, -2451, -7450, -910, 1925, 13770, 23124, -60945, 24941, -559, 12569, -9545, 20079, -29219, 13102, -18478, 15634, 3480, 24297, -36013, 4269, -18016, 24782, 11914, 14277, -62466, 35696]
  QKr := [207, -101, 42, -186, -18, -307, 152, 151, 580, 441, -640, -810, -1853, 1789, 804, 3791, 4000, -26187, 23130, -3917, 8509, -19892, 11929, 310, 2966, -18225, 16313, 4619, 1113, -24281, 13563, 1090, 18693, -29861, 12306]
  PG := [(289, 172), (49, -72), (-128, -135), (-46, 24), (16, 137), (102, 39), (114, -127), (-161, -100), (-199, 61), (1006, 1412), (480, -181), (-273, -901), (-245, -73), (-356, 631), (230, 453), (806, -293), (-2342, -37680), (63415, 28109), (3268, 5174), (-13554, -2247), (8502, -7809), (1219, 5509), (723, 2750), (-12344, 24197), (-3424, 15544), (-559, -10910), (3551, -6331), (4332, 3320), (9486, 10033), (-30703, 9317), (-9593, 5570), (10906, 9453), (-10673, -5267), (27960, -12878), (-50824, 45058), (76, -84285)]
  QG := [(-53, -55), (-63, -40), (-18, 17), (-5, -3), (-22, -26), (-28, -24), (-74, -12), (-42, 29), (32, 8), (-138, -366), (-242, -305), (-145, 25), (-82, -12), (-60, -133), (-55, -184), (-316, -207), (-2103, 8216), (-14091, -2419), (-13380, -6839), (-5572, -1042), (-6019, -1873), (-8686, -545), (-4415, 2321), (-4624, -4513), (-5416, -5063), (-2597, -3433), (-6480, -1540), (-6214, 84), (-7623, -4454), (-4142, -1944), (-515, -2444), (-6817, -8402), (-6275, -1531), (-13419, -4219), (-5136, -18422)]
  psd := none
}

theorem leaf_10_ok : checkLeaf NUM_target DEN_target leaf_10 = true := by decide

def leaf_11 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 646202
  M_base_num := 8392
  delta_M_num := 1163
  wp_num := [0, 0, 0, 0, 0, 482609, 0, 0, 0, 0, 0, 228899, 0, 0, 0, 0, 0, 251318, 0, 0, 0, 0, 27042, 2207, 0, 0, 0, 0, 0, 12500, 0, 0, 0, 0, 2855, 0]
  wm_num := [0, 403970, 58406, 0, 0, 0, 354356, 0, 0, 93868, 0, 0, 0, 132059, 61243, 0, 0, 0, 201732, 0, 0, 0, 0, 0, 0, 0, 16977, 0, 0, 0, 0, 0, 7584, 0, 0, 0]
  ur_num := [0, 415364, 17140, 0, 0, 0, 269782, 0, 0, -20052, 0, 0, 0, 135783, 41264, 0, 0, 0, 219754, 0, 0, 0, 0, 0, 0, 0, 27271, 0, 0, 0, 0, 0, 7797, 0, 0, 0]
  vr_num := [0, 692993, 115546, 0, 0, 0, 654432, 0, 0, 186442, 0, 0, 0, 226541, 115325, 0, 0, 0, 337823, 0, 0, 0, 0, 0, 0, 0, 20226, 0, 0, 0, 0, 0, 13009, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 193044, 0, 0, 0, 0, 0, 196200, 0, 0, 0, 0, 0, 828185, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 965218, 0, 0, 0, 0, 0, 457799, 0, 0, 0, 0, 0, -140771, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 415364, 17140, 0, 0, -193044, 269782, 0, 0, -20052, 0, -196200, 0, 135783, 41264, 0, 0, -828185, 219754, 0, 0, 0, 0, 0, 0, 0, 27271, 0, 0, 0, 0, 0, 7797, 0, 0, 0]
  v_eff_num := [0, 692993, 115546, 0, 0, -965218, 654432, 0, 0, 186442, 0, -457799, 0, 226541, 115325, 0, 0, 140771, 337823, 0, 0, 0, 0, 0, 0, 0, 20226, 0, 0, 0, 0, 0, 13009, 0, 0, 0]
  PKr := [817, 1252, -198, -887, -2418, -506, -101, 3303, 1274, 2023, -2962, -4976, -3167, 2013, 8483, 18142, -33172, 8108, -8364, 12442, 4131, 11714, -27872, 16735, -23337, 14783, 599, 40093, -51491, 4803, -9207, 17965, 20717, 90, -53888, 34924]
  QKr := [-89, 23, 69, -51, 284, -402, 447, -756, 767, -836, 1051, -502, 192, -61, -1006, -112, 4812, -9378, 12873, -15004, 13518, -10452, 8210, -6054, 5156, -4777, 3325, -5529, 12163, -16751, 18805, -18842, 12649, -3796]
  PG := [(-409, 654), (117, 130), (282, -295), (-67, -5), (-466, 185), (-152, 330), (255, 1798), (422, -426), (-121, -1104), (-298, 384), (-634, 1128), (259, 703), (1162, -715), (-811, -1450), (-11599, 17894), (-22165, -29976), (-1064, -4329), (8132, 19604), (-15638, 5505), (-11386, -6069), (5404, -11101), (6752, -14457), (8282, 4250), (-11663, 7719), (-6067, 4519), (18167, -8754), (-20124, 9238), (22832, -30623), (10758, -4749), (-7222, 19245), (-9023, -13566), (-7689, 42757), (3392, -57389), (39749, 50892)]
  QG := [(200, -47), (207, -227), (-124, -74), (42, 163), (238, -59), (81, -141), (397, -412), (89, -723), (-344, 151), (515, 259), (475, -627), (-105, -421), (-55, -290), (-286, -33), (5516, -1005), (4380, 4569), (3987, 12607), (7186, -511), (-1006, -2827), (6118, 7202), (9148, -1682), (-5496, 2428), (1207, 8392), (9186, -4302), (2724, -2219), (1714, 1717), (9256, -332), (1932, -1056), (-8716, 8339), (10207, 4440), (3099, -8623), (8477, 1762), (17063, 2190)]
  psd := none
}

theorem leaf_11_ok : checkLeaf NUM_target DEN_target leaf_11 = true := by decide

def leaf_12 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨21, 20, 29, 5, 12, 13⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2050419
  M_base_num := 8580
  delta_M_num := 17
  wp_num := [0, 0, 0, 0, 0, 2216621, 0, 0, 0, 0, 0, 246982, 0, 0, 0, 0, 0, 66111, 0, 0, 0, 0, 0, 29232, 0, 0, 0, 0, 0, 7460, 0, 0, 0, 0, 0, 531]
  wm_num := [1072346, 0, 20997, 93733, 0, 1675436, 411422, 0, 0, 0, 41976, 114830, 0, 20914, 75161, 0, 0, 0, 0, 0, 46573, 0, 0, 0, 0, 0, 16115, 0, 0, 0, 0, 0, 2628, 0, 0, 0]
  ur_num := [2049657, 0, -19808, -180742, 0, 1827314, -164055, 0, 0, 0, -653, -46000, 0, 30655, 77712, 0, 0, 0, 0, 0, 39825, 0, 0, 0, 0, 0, 19467, 0, 0, 0, 0, 0, 2882, 0, 0, 0]
  vr_num := [631350, 0, 37028, 49755, 0, 2808783, 806323, 0, 0, 0, 83949, 225004, 0, 28456, 128675, 0, 0, 0, 0, 0, 84203, 0, 0, 0, 0, 0, 25669, 0, 0, 0, 0, 0, 4389, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 2566614, 0, 0, 0, 0, 0, -197586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 3733257, 0, 0, 0, 0, 0, 493965, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2049657, 0, -19808, -180742, 0, -739300, -164055, 0, 0, 0, -653, 151586, 0, 30655, 77712, 0, 0, 0, 0, 0, 39825, 0, 0, 0, 0, 0, 19467, 0, 0, 0, 0, 0, 2882, 0, 0, 0]
  v_eff_num := [631350, 0, 37028, 49755, 0, -924474, 806323, 0, 0, 0, 83949, -268961, 0, 28456, 128675, 0, 0, 0, 0, 0, 84203, 0, 0, 0, 0, 0, 25669, 0, 0, 0, 0, 0, 4389, 0, 0, 0]
  PKr := [12655, 31528, 57716, 25225, -40021, -151591, -122051, -10317, 242233, 245742, 109845, -320846, -378318, -250579, 373730, 496856, 419050, -379601, -579088, -616112, 265466, 735311, 765816, -338894, -237750, -1045472, -1000447, 730232, 3933969, -2147335, -1180952, -851049, -729849, 1338072, 6907727, -10454035, 4196049]
  QKr := []
  PG := [(-16962, 9419), (223, 6220), (-2824, 666), (-2249, -7693), (-13678, -9286), (-14694, 11836), (-85614, 58026), (13021, 41021), (-22461, -7279), (-36573, -43862), (-86146, -38290), (-72379, 76189), (-234111, 70314), (36345, 109538), (-96331, -68726), (-119835, -109836), (-192670, -117003), (-210492, 149146), (-213757, 121262), (-27670, 283624), (-160968, -161386), (644115, 461350), (-335803, -313260), (-262539, 458107), (12300, 111136), (134883, 656491), (-2121769, -971837), (1595645, -2109278), (-300814, -1722701), (1095620, -1323464), (1081092, -488667), (-673412, 1546067), (2201378, 311515), (-1494692, 2974609)]
  QG := [(-8517, -8670), (-11652, 4496), (3680, 6812), (2925, -6622), (-9900, -7043), (-13822, 1122), (-64103, -39493), (-66638, 37095), (22100, 31529), (-1676, -51643), (-82826, -32272), (-84927, 25790), (-169978, -116765), (-208422, 71950), (12087, 77903), (-49416, -155885), (-273608, -92096), (-245022, 63197), (-384806, -159020), (-467164, 123573), (-95736, 110197), (-419080, 369360), (-119278, 144419), (-470179, -226083), (-727422, 302495), (-230983, 755078), (97795, -1594459), (164290, 776717), (1378010, -42575), (-20791, -1162071), (-803316, 81344), (-41823, -106521), (-1546610, -1398776)]
  psd := some {
    D_pqW := 10000000
    Wmax_num := -264079
    sr_num := [51971, 0, 4377, 39162, 0, 8548, 27039, 0, 0, 0, 1, 574, 0, 21, 257, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    pr_num := [140555, 0, -32891, -240162, 0, 228228, -326708, 0, 0, 0, -309, -25138, 0, 952, -8628, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    qr_num := [-933773, 0, 19706, 32453, 0, -420755, 266929, 0, 0, 0, 307, 20518, 0, -2425, 15289, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    PW := [(3297, -132150), (-216177, 27889), (41292, 174415), (110956, -263100), (-485430, -21799), (114205, 548798), (232763, -278364), (-448628, 112445), (1577453, -2255205), (-4388908, 1355467), (3985465, 3609854), (2075230, -5494319), (-5176831, -1316563), (2083338, 5613410), (4036193, -2259794), (-3576813, 585159)]
    QW := [(7880, 58796), (85254, 38872), (78934, -23273), (46826, 88233), (226254, 72837), (190444, -118650), (110390, -36935), (271034, -87145), (-214636, 1047501), (1214757, 76806), (-67711, -921153), (-999616, 1082117), (985557, 1512205), (174089, -233821), (-1626440, 6479)]
  }
}

theorem leaf_12_ok : checkLeaf NUM_target DEN_target leaf_12 = true := by decide

def leaf_13 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 1038485
  M_base_num := 8629
  delta_M_num := 15
  wp_num := [0, 0, 0, 0, 0, 500339, 0, 0, 0, 0, 0, 304579, 0, 0, 0, 0, 0, 189382, 0, 0, 0, 0, 0, 31095, 0, 0, 0, 0, 0, 15142, 0, 0, 0, 0, 3401, 0]
  wm_num := [262709, 350623, 43254, 0, 0, 0, 389819, 0, 0, 0, 143018, 0, 0, 166216, 24170, 0, 0, 0, 142737, 0, 0, 7244, 830, 0, 0, 0, 23508, 0, 0, 0, 0, 0, 8949, 0, 0, 0]
  ur_num := [450665, 360512, 4245, 0, 0, 0, 189436, 0, 0, 0, -82434, 0, 0, 111993, 7093, 0, 0, 0, -41888, 0, 0, 6194, -403, 0, 0, 0, 24170, 0, 0, 0, 0, 0, 2626, 0, 0, 0]
  vr_num := [270118, 601478, 86402, 0, 0, 0, 756272, 0, 0, 0, 273542, 0, 0, 312998, 47816, 0, 0, 0, 282384, 0, 0, 13095, 1609, 0, 0, 0, 40326, 0, 0, 0, 0, 0, 17704, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 200136, 0, 0, 0, 0, 0, -243664, 0, 0, 0, 0, 0, 679866, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 1000679, 0, 0, 0, 0, 0, 609160, 0, 0, 0, 0, 0, 378764, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [450665, 360512, 4245, 0, 0, -200136, 189436, 0, 0, 0, -82434, 243664, 0, 111993, 7093, 0, 0, -679866, -41888, 0, 0, 6194, -403, 0, 0, 0, 24170, 0, 0, 0, 0, 0, 2626, 0, 0, 0]
  v_eff_num := [270118, 601478, 86402, 0, 0, -1000679, 756272, 0, 0, 0, 273542, -609160, 0, 312998, 47816, 0, 0, -378764, 282384, 0, 0, 13095, 1609, 0, 0, 0, 40326, 0, 0, 0, 0, 0, 17704, 0, 0, 0]
  PKr := [94774, 162393, 16180, -78198, -290436, -98307, -30299, 373542, 192709, 126411, -409981, -238884, -302055, 5739, 787744, 1413928, -2069682, 36272, -759119, 603275, 1616351, -215917, -1244984, 837569, -1676718, -257511, 1312179, 4001442, -4683257, -99635, -814479, 899241, 2949992, 554551, -6160538, 3588519]
  QKr := [-5415, 416, 3745, -2654, 17600, -23238, 25736, -44178, 42347, -38859, 50647, -38166, 34940, -24716, -35698, 7843, 139907, -260392, 369649, -435864, 318336, -121721, -29286, 126298, -101029, 69288, -97990, -122476, 584834, -918869, 1106766, -1113968, 719042, -205028]
  PG := [(64777, -61526), (-22563, -36368), (-16401, -9479), (7313, 8696), (60344, 2345), (38756, -61430), (36417, -236549), (-116888, 9665), (-18826, 8162), (72952, 4664), (148108, -117686), (-5039, -260250), (-181744, 46961), (58189, 229987), (1392259, -649097), (393810, 3077368), (1535213, -212798), (610979, -6915), (736909, 382649), (288887, -225425), (-284266, 1609081), (-1998966, 97503), (98251, -1108099), (1092228, 499152), (-546823, -1199881), (-1903071, -232143), (2747281, -1144498), (-3277128, 2866380), (1025540, -232235), (-105364, 86935), (-139845, 956407), (271140, -5144540), (-1232369, 3578066), (-2223146, -5708640)]
  QG := [(-22130, -14448), (-31251, 10229), (18452, 11454), (3825, -28807), (-22851, -12303), (-8397, 2018), (-75292, -13), (-37858, 62203), (69788, -26748), (-50898, -77080), (-72934, 12897), (-25635, 11476), (-5682, 49048), (95011, -33598), (-296427, -451072), (461630, -334193), (723258, -1019974), (-628927, -86674), (596112, 501229), (307422, -704334), (-556448, 195677), (994640, 617649), (337864, -376573), (-915212, 268465), (85876, 511919), (255757, 205169), (-596026, -374363), (212539, 790209), (1453738, -114946), (-1290941, -586757), (93168, 1364698), (-402540, -130489), (-1794931, 250454)]
  psd := none
}

theorem leaf_13_ok : checkLeaf NUM_target DEN_target leaf_13 = true := by decide

def leaf_14 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 20, 99, 101⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2176815
  M_base_num := 8640
  delta_M_num := 22
  wp_num := [0, 0, 0, 0, 0, 515403, 0, 0, 0, 0, 0, 234607, 0, 0, 0, 0, 0, 89591, 0, 0, 0, 0, 0, 53680, 0, 0, 0, 0, 0, 34373, 0, 0, 0, 0, 5845, 0]
  wm_num := [993298, 230635, 0, 0, 0, 0, 411554, 0, 0, 0, 91792, 0, 58861, 0, 102881, 0, 0, 0, 0, 0, 55304, 18610, 0, 0, 0, 0, 9342, 33232, 0, 0, 0, 0, 16212, 0, 0, 0]
  ur_num := [1703959, 237140, 0, 0, 0, 0, 199999, 0, 0, 0, -44607, 0, 17273, 0, 49996, 0, 0, 0, 0, 0, 47291, 5461, 0, 0, 0, 0, 13843, 9752, 0, 0, 0, 0, 16669, 0, 0, 0]
  vr_num := [1021314, 395644, 0, 0, 0, 0, 798440, 0, 0, 0, 178082, 0, 116446, 0, 199594, 0, 0, 0, 0, 0, 99988, 36817, 0, 0, 0, 0, 12547, 65744, 0, 0, 0, 0, 27811, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 487010, 0, 0, 0, 0, 0, -187686, 0, 0, 0, 0, 0, -71673, 0, 0, 0, 0, 0, 3702, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 953245, 0, 0, 0, 0, 0, 469215, 0, 0, 0, 0, 0, 179183, 0, 0, 0, 0, 0, 151786, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1703959, 237140, 0, 0, 0, -487010, 199999, 0, 0, 0, -44607, 187686, 17273, 0, 49996, 0, 0, 71673, 0, 0, 47291, 5461, 0, -3702, 0, 0, 13843, 9752, 0, 0, 0, 0, 16669, 0, 0, 0]
  v_eff_num := [1021314, 395644, 0, 0, 0, -953245, 798440, 0, 0, 0, 178082, -469215, 116446, 0, 199594, 0, 0, -179183, 0, 0, 99988, 36817, 0, -151786, 0, 0, 12547, 65744, 0, 0, 0, 0, 27811, 0, 0, 0]
  PKr := [105797, 216619, 61304, -120641, -426714, -152544, 194768, 277513, 326792, 63615, -535553, -431740, -112374, 532268, 501035, 320759, -584151, -587187, -508106, 571446, 680405, 844915, -1058579, -4351, -1018492, -515573, 1122297, 3144751, -2419446, -872396, -1449408, -186242, 3362057, 4636173, -11311926, 5524741]
  QKr := []
  PG := [(-83324, -2175), (22510, -76351), (-34992, 342), (-18463, -71791), (-9510, -81947), (-153015, -76731), (75133, -245624), (-4228, -82160), (13229, -220239), (421632, -53715), (-180069, 217159), (237581, -241387), (-114781, 190177), (108113, -29966), (38612, -136817), (217682, 659682), (-571250, -212996), (211728, 392491), (-779565, 16939), (-164985, -255380), (-418787, -174678), (195034, 626602), (-1664632, -803777), (669915, 34002), (-1144642, -503658), (-57401, 47661), (-1807771, -1808357), (2785215, -1027745), (-1068931, 572699), (1134412, -1186259), (1005159, -464397), (-1339353, 2199093), (-1481629, -5209529), (2906570, 129796)]
  QG := [(-78913, 2772), (-40038, 56320), (15688, 15520), (-40452, -50877), (-83008, -24321), (-220572, -38741), (-173422, 101387), (37986, 21077), (-73744, -205524), (92436, -2993), (89485, -127083), (-111677, -113989), (-161844, 140714), (85199, 230280), (220453, -102902), (130365, 127433), (-20841, 39386), (-50949, 100431), (-422740, 415210), (91021, 356649), (-220234, -139563), (126177, 953510), (150542, -309221), (-758917, -111893), (-557386, 1017038), (508404, 426849), (-1812402, -881885), (557035, 748178), (611820, -1205926), (-1115079, -1249353), (-237287, 657044), (-561804, 351347), (-2740789, -291150)]
  psd := none
}

theorem leaf_14_ok : checkLeaf NUM_target DEN_target leaf_14 = true := by decide

def leaf_15 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 3145826
  M_base_num := 8646
  delta_M_num := 22
  wp_num := [0, 0, 0, 0, 0, 453008, 0, 0, 0, 0, 0, 339956, 0, 0, 0, 0, 0, 149509, 0, 0, 0, 0, 0, 76241, 0, 0, 0, 0, 0, 37905, 0, 0, 0, 0, 6545, 0]
  wm_num := [1695937, 0, 0, 0, 0, 0, 343023, 0, 0, 43671, 107568, 0, 151691, 0, 0, 111036, 0, 0, 0, 52122, 5943, 41357, 15450, 0, 0, 0, 17425, 32522, 0, 0, 0, 0, 18128, 0, 0, 0]
  ur_num := [2909306, 0, 0, 0, 0, 0, 170817, 0, 0, -12815, -52273, 0, 73716, 0, 0, -10897, 0, 0, 0, 35118, 4004, 12137, -4534, 0, 0, 0, 25821, 3192, 0, 0, 0, 0, 18639, 0, 0, 0]
  vr_num := [1743771, 0, 0, 0, 0, 0, 664235, 0, 0, 86395, 208687, 0, 294289, 0, 0, 221804, 0, 0, 0, 98149, 11191, 81818, 30565, 0, 0, 0, 23403, 64965, 0, 0, 0, 0, 31097, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 90602, 0, 0, 0, 0, 0, -271965, 0, 0, 0, 0, 0, -119608, 0, 0, 0, 0, 0, 5258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 906017, 0, 0, 0, 0, 0, 679912, 0, 0, 0, 0, 0, 299020, 0, 0, 0, 0, 0, 215579, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2909306, 0, 0, 0, 0, -90602, 170817, 0, 0, -12815, -52273, 271965, 73716, 0, 0, -10897, 0, 119608, 0, 35118, 4004, 12137, -4534, -5258, 0, 0, 25821, 3192, 0, 0, 0, 0, 18639, 0, 0, 0]
  v_eff_num := [1743771, 0, 0, 0, 0, -906017, 664235, 0, 0, 86395, 208687, -679912, 294289, 0, 0, 221804, 0, -299020, 0, 98149, 11191, 81818, 30565, -215579, 0, 0, 23403, 64965, 0, 0, 0, 0, 31097, 0, 0, 0]
  PKr := [103109, 225088, 85487, -117143, -437183, -211807, 173579, 361189, 356041, 57485, -631813, -390688, -58028, 298646, 839549, 319489, -885981, -606406, 1692, 47019, 725237, 1266103, -1364052, -218096, -696828, -346300, 850022, 2571530, -1417113, -1082261, -1546029, -500898, 2534157, 7405454, -13856886, 6347634]
  QKr := []
  PG := [(26961, 56690), (41998, 59315), (37978, 32384), (-16122, 28634), (-38779, 80131), (-547, 203194), (64881, 202801), (33760, 111936), (-103177, 77159), (-161615, -198023), (-149418, -149755), (-113209, -941), (87377, 29819), (239035, -50629), (-856, -146315), (145495, -366443), (259620, -261717), (237581, 123937), (386441, 338390), (616805, 157453), (259524, 333661), (438220, -253708), (452829, 232492), (244829, 351400), (320139, 711319), (676243, 457101), (254075, 992549), (-185243, 11587), (-338289, 137688), (-536526, 129773), (-292017, 269909), (865130, 177878), (2649385, 2761880), (-1465665, 2598794)]
  QG := [(70179, 4891), (48897, -70930), (-33478, -24391), (15523, 72769), (111113, 31035), (167117, 1254), (148291, -95348), (-30466, -48904), (-7571, 194566), (-111851, -45440), (-209457, 182637), (201417, 194745), (139658, -341996), (-282749, -203781), (-171397, 267682), (40148, -335571), (-420486, -258249), (248319, 329765), (696786, -574041), (-358479, -814699), (-43152, 658629), (579552, -871259), (-569197, -359229), (464866, 627418), (1167002, -643325), (-335824, -1074304), (363131, 1141604), (698401, -714181), (-1024333, 177845), (513458, 1379740), (1017792, -719591), (-492468, -1245255), (3343656, 0)]
  psd := none
}

theorem leaf_15_ok : checkLeaf NUM_target DEN_target leaf_15 = true := by decide

def leaf_16 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 3211867
  M_base_num := 8629
  delta_M_num := 22
  wp_num := [0, 0, 0, 0, 0, 429824, 0, 0, 0, 0, 0, 198071, 0, 0, 0, 0, 0, 110358, 0, 0, 0, 0, 0, 232023, 0, 0, 0, 0, 0, 41475, 0, 0, 0, 0, 7097, 0]
  wm_num := [1729346, 0, 0, 0, 0, 0, 305627, 0, 0, 101490, 0, 0, 44442, 14843, 18748, 96010, 0, 0, 0, 2529, 0, 0, 214411, 0, 0, 0, 65685, 11226, 0, 0, 0, 0, 20255, 0, 0, 0]
  ur_num := [2966619, 0, 0, 0, 0, 0, 205925, 0, 0, -29783, 0, 0, 13042, 7213, 5502, -28175, 0, 0, 0, 742, 0, 0, -130705, 0, 0, 0, 97338, 1102, 0, 0, 0, 0, 17320, 0, 0, 0]
  vr_num := [1778123, 0, 0, 0, 0, 0, 575521, 0, 0, 200783, 0, 0, 87920, 28795, 37090, 189941, 0, 0, 0, 5002, 0, 0, 407929, 0, 0, 0, 88222, 22423, 0, 0, 0, 0, 36620, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 171930, 0, 0, 0, 0, 0, -158457, 0, 0, 0, 0, 0, -88287, 0, 0, 0, 0, 0, -467378, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 859648, 0, 0, 0, 0, 0, 396142, 0, 0, 0, 0, 0, 220717, 0, 0, 0, 0, 0, 195704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2966619, 0, 0, 0, 0, -171930, 205925, 0, 0, -29783, 0, 158457, 13042, 7213, 5502, -28175, 0, 88287, 0, 742, 0, 0, -130705, 467378, 0, 0, 97338, 1102, 0, 0, 0, 0, 17320, 0, 0, 0]
  v_eff_num := [1778123, 0, 0, 0, 0, -859648, 575521, 0, 0, 200783, 0, -396142, 87920, 28795, 37090, 189941, 0, -220717, 0, 5002, 0, 0, 407929, -195704, 0, 0, 88222, 22423, 0, 0, 0, 0, 36620, 0, 0, 0]
  PKr := [110100, 239956, 81652, -143201, -494651, -258355, 146561, 714928, 430267, -192649, -1426885, 530535, -43645, 309733, 575876, 264167, -752541, -739295, 65017, 264206, 762112, 781853, -860558, -724855, -409000, -257046, 909247, 2390137, -1460726, -1043595, -1543371, -466990, 2586321, 7440628, -14048603, 6445974]
  QKr := []
  PG := [(3177, 19466), (13981, 25220), (24526, 19622), (15041, 14736), (3287, 32256), (11192, 62272), (60192, 116435), (96090, 104921), (91561, 75102), (285693, 69165), (248049, 192677), (290766, 205803), (350773, 301114), (445951, 328664), (405717, 323790), (375026, 376058), (329421, 430083), (253806, 551764), (211844, 619526), (218662, 618172), (121574, 564456), (87978, 467197), (21328, 463821), (-101620, 518414), (-93491, 592746), (-3336, 508695), (-122515, 606065), (-224068, 339903), (-339137, 303200), (-596482, 254023), (-638019, 322791), (-368833, 235374), (17677, 863340), (-756898, 502668)]
  QG := [(66577, 32442), (80294, -49155), (-8109, -44379), (-2056, 50898), (86382, 53323), (120967, 1120), (297693, -37719), (159959, -248790), (-71742, -25991), (618593, -577323), (147307, -292399), (637715, 21509), (818584, -416668), (350631, -468166), (218293, 56233), (601548, -103822), (183348, -322082), (416442, 361999), (933504, -184433), (215404, -514613), (85668, 309699), (597020, -326085), (-132422, -325462), (407643, 703762), (1274357, -233411), (-28250, -839304), (393747, 1189707), (738134, -571426), (-1086904, 181516), (162866, 1694357), (1125103, -191021), (-305242, -939018), (3181633, 1231702)]
  psd := none
}

theorem leaf_16_ok : checkLeaf NUM_target DEN_target leaf_16 = true := by decide

def leaf_17 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-1, 0, 1, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 1000000
  D_pqG := 1000000
  w0_num := 2684003
  M_base_num := 8581
  delta_M_num := 166
  wp_num := [0, 0, 0, 0, 0, 430985, 0, 0, 0, 0, 0, 179922, 0, 0, 0, 0, 0, 138260, 0, 0, 0, 0, 0, 257959, 0, 0, 0, 0, 0, 45394, 0, 0, 0, 0, 0, 2405]
  wm_num := [1377164, 86677, 0, 0, 0, 0, 314063, 0, 0, 87377, 0, 0, 0, 94417, 0, 0, 98894, 0, 0, 0, 0, 0, 230400, 0, 0, 18620, 67995, 0, 0, 0, 0, 21125, 0, 0, 0, 0]
  ur_num := [2362464, 89121, 0, 0, 0, 0, 199999, 0, 0, -8575, 0, 0, 0, 9266, 0, 0, -84565, 0, 0, 0, 0, 0, -352325, 0, 0, 37194, 58143, 0, 0, 0, 0, 35414, 0, 0, 0, 0]
  vr_num := [1416007, 148689, 0, 0, 0, 0, 594930, 0, 0, 174543, 0, 0, 0, 188605, 0, 0, 178798, 0, 0, 0, 0, 0, 296178, 0, 0, 1827, 122933, 0, 0, 0, 0, 22956, 0, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 172394, 0, 0, 0, 0, 0, -143938, 0, 0, 0, 0, 0, -110608, 0, 0, 0, 0, 0, -515919, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 861970, 0, 0, 0, 0, 0, 359845, 0, 0, 0, 0, 0, 276520, 0, 0, 0, 0, 0, -206368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2362464, 89121, 0, 0, 0, -172394, 199999, 0, 0, -8575, 0, 143938, 0, 9266, 0, 0, -84565, 110608, 0, 0, 0, 0, -352325, 515919, 0, 37194, 58143, 0, 0, 0, 0, 35414, 0, 0, 0, 0]
  v_eff_num := [1416007, 148689, 0, 0, 0, -861970, 594930, 0, 0, 174543, 0, -359845, 0, 188605, 0, 0, 178798, -276520, 0, 0, 0, 0, 296178, 206368, 0, 1827, 122933, 0, 0, 0, 0, 22956, 0, 0, 0, 0]
  PKr := [3946, 8305, 13518, 18295, -13409, -51593, -26018, 9464, 76524, 49928, -22864, -160135, 76211, -7385, 28522, 51308, 21586, -78853, -25828, -38725, 16115, 110806, 55679, -84453, -71789, -34781, -21456, 89853, 243944, -175675, -98532, -140388, -22401, 280865, 611539, -1282525, 609427]
  QKr := []
  PG := [(380, 1413), (176, 572), (213, 3229), (-193, 1846), (-1628, 4463), (-2260, 7285), (-3436, 6637), (-6267, 12253), (1260, 26421), (-25696, 19463), (-6798, 51268), (-50893, 24781), (-42126, 61738), (-66295, 8595), (-71178, 41941), (-63831, -16500), (-79297, 11315), (-41055, -31130), (-73164, -5231), (-19807, -23353), (-57504, -14446), (-17382, -5365), (-51121, -18509), (-30103, 6187), (-50878, -24078), (-56952, 14601), (-42129, -59916), (-78707, -4488), (-15490, -96474), (-72667, -56484), (41291, -81033), (-42337, -39257), (37001, -38941)]
  QG := [(-72, 8444), (8212, 3945), (2262, -2495), (-3693, 2638), (-60, 8179), (-8435, 29018), (23639, 30115), (17921, -4537), (2967, 110129), (13208, 36293), (-27672, 71959), (1326, 78657), (4517, 53092), (-9100, 40742), (14447, 40837), (-14677, 10786), (-40695, 69096), (36682, 77222), (2603, 24559), (-32412, 42946), (43118, 61330), (757, -28184), (-87945, 67261), (29667, 113703), (48802, -8081), (-127253, 66049), (91009, 44842), (-52353, -115167), (-148752, 46130), (40295, 85717), (25566, 26696), (-145520, 273635)]
  psd := none
}

theorem leaf_17_ok : checkLeaf NUM_target DEN_target leaf_17 = true := by decide

def leaf_18 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 527079
  M_base_num := 8516
  delta_M_num := 1263
  wp_num := [0, 0, 0, 0, 0, 406630, 0, 0, 0, 0, 0, 204299, 0, 0, 0, 0, 0, 167553, 0, 0, 0, 0, 0, 273790, 0, 0, 0, 0, 33187, 0, 0, 0, 0, 0, 0, 1542]
  wm_num := [0, 276046, 121496, 0, 0, 0, 255594, 9378, 0, 114453, 0, 0, 1643, 103443, 0, 0, 116490, 0, 0, 0, 0, 81020, 139826, 0, 0, 121770, 0, 0, 0, 0, 0, 7883, 1185, 0, 0, 0]
  ur_num := [0, 283832, 35654, 0, 0, 0, 172214, 4557, 0, -33587, 0, 0, 161, 10151, 0, 0, -78488, 0, 0, 0, 0, -39372, -263304, 0, 0, 198887, 0, 0, 0, 0, 0, 9392, 1013, 0, 0, 0]
  vr_num := [0, 473545, 240361, 0, 0, 0, 481305, 18193, 0, 226428, 0, 0, 3282, 206636, 0, 0, 219360, 0, 0, 0, 0, 157182, 94212, 0, 0, 140176, 0, 0, 0, 0, 0, 12663, 2142, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 162652, 0, 0, 0, 0, 0, -163440, 0, 0, 0, 0, 0, 188399, 0, 0, 0, 0, 0, -18882, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 813261, 0, 0, 0, 0, 0, 408599, 0, 0, 0, 0, 0, 642195, 0, 0, 0, 0, 0, -774166, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 283832, 35654, 0, 0, -162652, 172214, 4557, 0, -33587, 0, 163440, 161, 10151, 0, 0, -78488, -188399, 0, 0, 0, -39372, -263304, 18882, 0, 198887, 0, 0, 0, 0, 0, 9392, 1013, 0, 0, 0]
  v_eff_num := [0, 473545, 240361, 0, 0, -813261, 481305, 18193, 0, 226428, 0, -408599, 3282, 206636, 0, 0, 219360, -642195, 0, 0, 0, 157182, 94212, 774166, 0, 140176, 0, 0, 0, 0, 0, 12663, 2142, 0, 0, 0]
  PKr := [445, 625, 1006, 822, -1381, -2825, -5098, 3072, 5791, 15099, -15405, -22532, 22841, -883, 1588, -2243, 11542, -25596, 20112, -24493, 22354, 4213, 3964, -21324, -248, 5755, -3963, 15430, 16927, -38006, 2197, -6689, 24647, 8586, 2690, -51581, 34648]
  QKr := [-129, -61, -152, -6, 515, 370, 824, -2143, -277, -2917, 8180, 886, -12257, 8206, -532, 3400, -13419, 16587, -6032, -583, -6525, 9742, -6252, 5699, -1940, -4478, 7308, -7305, -3366, 16182, -8764, 1717, -16970, 24343, -10064]
  PG := [(111, -50), (668, -509), (-36, -246), (-344, 80), (-8, 25), (300, -89), (239, -229), (7148, -10348), (-1313, -3468), (35199, 2579), (11928, 4690), (187, -5184), (2533, -12005), (5422, -1441), (11107, 9170), (-28703, 5234), (-1093, 10736), (10267, -7848), (-1429, -7254), (7014, 4732), (-396, 6132), (-18861, -220), (4418, -3494), (14657, 5482), (945, -2039), (-10251, -9985), (20985, 1836), (-31433, 11620), (-8168, 7179), (10774, -1299), (-1283, 1189), (24031, -28753), (-21692, 53153), (-15732, -85361)]
  QG := [(-21, -1), (-163, 23), (-160, 45), (-16, 2), (-25, -47), (-77, 13), (-74, 35), (-2023, 1038), (-2102, 1457), (-6306, -2883), (-7734, -5743), (-2919, -3404), (-1505, -2811), (-3507, -368), (-2751, -1154), (431, -1984), (1258, -1207), (-894, -1675), (-3484, 1231), (-1690, -562), (-1702, -4495), (971, 1296), (1879, 1176), (-4456, -3175), (-3197, 1310), (334, 1493), (-7324, -1810), (-83, 1357), (3969, -996), (-5643, -2354), (-3443, 2509), (-9108, -726), (-9099, -11909)]
  psd := none
}

theorem leaf_18_ok : checkLeaf NUM_target DEN_target leaf_18 = true := by decide

def leaf_19 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 1364384
  M_base_num := 8452
  delta_M_num := 2601
  wp_num := [0, 0, 0, 0, 0, 459498, 0, 0, 0, 0, 0, 208565, 0, 0, 0, 0, 0, 248215, 0, 0, 0, 0, 0, 202567, 0, 0, 0, 0, 0, 14383, 0, 0, 0, 0, 14936, 0]
  wm_num := [433364, 381146, 0, 0, 0, 0, 331709, 0, 0, 99283, 0, 0, 0, 113313, 3039, 0, 156622, 0, 0, 0, 148361, 0, 0, 0, 142625, 0, 0, 0, 0, 0, 0, 0, 0, 19109, 0, 1333]
  ur_num := [743416, 391896, 0, 0, 0, 0, 161197, 0, 0, -48247, 0, 0, 0, -11120, -1477, 0, -186599, 0, 0, 0, 99962, 0, 0, 0, 134111, 0, 0, 0, 0, 0, 0, 0, 0, 5608, 0, -2662]
  vr_num := [445587, 653839, 0, 0, 0, 0, 643535, 0, 0, 192614, 0, 0, 0, 226353, 5895, 0, 251599, 0, 0, 0, 279376, 0, 0, 0, 251368, 0, 0, 0, 0, 0, 0, 0, 0, 37804, 0, -131]
  ar_num := [0, 0, 0, 0, 0, 183799, 0, 0, 0, 0, 0, -166852, 0, 0, 0, 0, 0, -183511, 0, 0, 0, 0, 0, 680904, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 918997, 0, 0, 0, 0, 0, 417130, 0, 0, 0, 0, 0, 510776, 0, 0, 0, 0, 0, -127504, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [743416, 391896, 0, 0, 0, -183799, 161197, 0, 0, -48247, 0, 166852, 0, -11120, -1477, 0, -186599, 183511, 0, 0, 99962, 0, 0, -680904, 134111, 0, 0, 0, 0, 0, 0, 0, 0, 5608, 0, -2662]
  v_eff_num := [445587, 653839, 0, 0, 0, -918997, 643535, 0, 0, 192614, 0, -417130, 0, 226353, 5895, 0, 251599, -510776, 0, 0, 279376, 0, 0, 127504, 251368, 0, 0, 0, 0, 0, 0, 0, 0, 37804, 0, -131]
  PKr := [-287, 2772, 172, 710, -1355, -2964, -1142, -1386, 3595, 5125, 8478, -21782, 2567, -3317, 15466, 1586, -2260, -11064, 4053, -6615, 3043, 16609, -2359, -10171, -4870, -784, -2557, 11310, 28800, -40107, 5807, -18903, 10792, 42339, -2986, -72122, 46402]
  QKr := [3, -33, 55, -74, 93, -65, 36, 14, -96, 110, -188, 448, -650, 764, -890, 835, -601, 365, -102, -114, 279, -557, 755, -711, 582, -338, 56, 124, -568, 1306, -1859, 2254, -2336, 1560, -463]
  PG := [(91, -40), (-30, 82), (-871, -1146), (1206, 208), (422, 652), (370, 315), (-56, -318), (-496, 535), (136, 773), (631, 390), (-681, 314), (-9239, -6941), (29200, -16996), (2169, 26650), (-7559, 8679), (-14474, -2624), (12833, 4480), (-2710, 1969), (-3046, 27508), (-23502, -9874), (-10597, -14259), (10542, -663), (-5580, -1462), (3729, 2165), (6591, 5566), (-20376, 6186), (2480, -15550), (-1344, 2801), (1683, 12992), (-17411, -19501), (30850, 19507), (-30476, 3013), (-2163, -9418), (-7460, 3337), (-49154, -21824), (59170, -45970), (1240, 42095)]
  QG := [(-59, 6), (-47, 40), (275, 827), (681, 518), (-1, -404), (-482, 352), (87, 726), (416, 384), (519, -66), (-269, -496), (-475, 205), (4163, 5851), (-7654, 7398), (-9786, 9612), (4636, 3895), (-1149, 3165), (-2265, 7515), (-2914, 2488), (-2280, -2611), (-749, -2369), (2059, 10986), (8258, 2549), (-4184, 33), (305, 11001), (1731, -5927), (-5633, -19), (4907, 11626), (4124, 294), (-1273, -2179), (1402, 11905), (423, -4666), (-10596, -8056), (-1264, 17393), (8755, -6284), (8574, 7967), (8651, 23759)]
  psd := none
}

theorem leaf_19_ok : checkLeaf NUM_target DEN_target leaf_19 = true := by decide

def leaf_20 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 20, 99, 101⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 3210119
  M_base_num := 8515
  delta_M_num := 1856
  wp_num := [0, 0, 0, 0, 0, 463753, 0, 0, 0, 0, 0, 164795, 0, 0, 0, 0, 0, 349299, 0, 0, 0, 0, 0, 92677, 0, 0, 0, 0, 0, 35935, 0, 0, 0, 0, 8082, 0]
  wm_num := [1730046, 0, 0, 0, 0, 0, 353872, 0, 0, 62551, 0, 0, 56798, 0, 0, 0, 291295, 0, 0, 0, 143840, 0, 0, 0, 0, 0, 59658, 0, 0, 0, 0, 0, 21047, 0, 0, 0]
  ur_num := [2967819, 0, 0, 0, 0, 0, 194607, 0, 0, -18356, 0, 0, -5574, 0, 0, 0, -296864, 0, 0, 0, 29623, 0, 0, 0, 0, 0, 115739, 0, 0, 0, 0, 0, 21640, 0, 0, 0]
  vr_num := [1778842, 0, 0, 0, 0, 0, 679667, 0, 0, 123746, 0, 0, 113458, 0, 0, 0, 501120, 0, 0, 0, 285806, 0, 0, 0, 0, 0, 28991, 0, 0, 0, 0, 0, 36104, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 400579, 0, 0, 0, 0, 0, -65918, 0, 0, 0, 0, 0, -952311, 0, 0, 0, 0, 0, 41967, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 865319, 0, 0, 0, 0, 0, 329591, 0, 0, 0, 0, 0, 57770, 0, 0, 0, 0, 0, 295935, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2967819, 0, 0, 0, 0, -400579, 194607, 0, 0, -18356, 0, 65918, -5574, 0, 0, 0, -296864, 952311, 0, 0, 29623, 0, 0, -41967, 0, 0, 115739, 0, 0, 0, 0, 0, 21640, 0, 0, 0]
  v_eff_num := [1778842, 0, 0, 0, 0, -865319, 679667, 0, 0, 123746, 0, -329591, 113458, 0, 0, 0, 501120, -57770, 0, 0, 285806, 0, 0, -295935, 0, 0, 28991, 0, 0, 0, 0, 0, 36104, 0, 0, 0]
  PKr := [1177, 2412, 712, -1378, -4412, -2424, 572, 6020, 3958, 17, -8193, -5562, -594, 11072, 6550, -910, -18167, 8259, -2782, 559, 6551, 7816, -6985, -8210, -3674, -1887, 9529, 24025, -18319, -10365, -12721, -2030, 26124, 68015, -140721, 68669]
  QKr := []
  PG := [(-160, 99), (-165, 98), (-284, 271), (-203, 163), (-464, 86), (-447, 105), (-668, 531), (-466, 600), (-361, 876), (871, 426), (281, 728), (1588, 126), (-645, 594), (1150, 1409), (-621, 1375), (1021, 6328), (-3664, 2681), (-1796, 9202), (-5520, 3906), (-7923, 10249), (-6830, 3261), (-11199, 5810), (-5481, 1127), (-11472, 316), (-4586, 680), (-9385, -1955), (-7201, 3301), (-5797, -6048), (-9726, 1527), (-2004, -10174), (-10201, -7360), (3500, -8178), (-9780, -5005), (2375, -7983)]
  QG := [(-462, 617), (363, 889), (477, -28), (-452, -135), (-592, 709), (208, 924), (854, 2289), (2538, 780), (354, -991), (3147, -1305), (870, -3412), (-375, 6), (-1276, 3369), (4317, 3526), (3412, -3620), (3217, 13512), (6926, 4741), (-1737, 6218), (1861, 11924), (6354, 7063), (82, 2726), (1157, 6817), (5939, 1656), (-4268, 2433), (1485, 13604), (10854, 4776), (-11693, 4543), (5576, 10732), (1236, -8758), (-15906, -210), (-1181, 12303), (8588, 823), (-21060, 26812)]
  psd := none
}

theorem leaf_20_ok : checkLeaf NUM_target DEN_target leaf_20 = true := by decide

def leaf_21 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 20, 99, 101⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2671065
  M_base_num := 8609
  delta_M_num := 19
  wp_num := [0, 0, 0, 0, 0, 476745, 0, 0, 0, 0, 0, 197288, 0, 0, 0, 0, 0, 159379, 0, 0, 0, 0, 0, 95563, 0, 0, 0, 0, 0, 31918, 0, 0, 0, 0, 2421, 0]
  wm_num := [1369461, 91194, 0, 0, 0, 0, 379957, 0, 0, 0, 80067, 0, 29090, 58068, 0, 0, 123283, 0, 0, 0, 0, 102201, 0, 0, 0, 0, 49429, 0, 0, 0, 0, 16035, 0, 0, 0, 0]
  ur_num := [2349251, 93765, 0, 0, 0, 0, 256007, 0, 0, 0, -38909, 0, -2855, 17041, 0, 0, -123133, 0, 0, 0, 0, -14792, 0, 0, 0, 0, 42267, 0, 0, 0, 0, 21536, 0, 0, 0, 0]
  vr_num := [1408087, 156438, 0, 0, 0, 0, 715491, 0, 0, 0, 155335, 0, 58108, 114878, 0, 0, 213424, 0, 0, 0, 0, 203687, 0, 0, 0, 0, 89365, 0, 0, 0, 0, 23761, 0, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 374205, 0, 0, 0, 0, 0, -78915, 0, 0, 0, 0, 0, -384137, 0, 0, 0, 0, 0, -270215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 897157, 0, 0, 0, 0, 0, 394577, 0, 0, 0, 0, 0, 74346, 0, 0, 0, 0, 0, 6591, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2349251, 93765, 0, 0, 0, -374205, 256007, 0, 0, 0, -38909, 78915, -2855, 17041, 0, 0, -123133, 384137, 0, 0, 0, -14792, 0, 270215, 0, 0, 42267, 0, 0, 0, 0, 21536, 0, 0, 0, 0]
  v_eff_num := [1408087, 156438, 0, 0, 0, -897157, 715491, 0, 0, 0, 155335, -394577, 58108, 114878, 0, 0, 213424, -74346, 0, 0, 0, 203687, 0, -6591, 0, 0, 89365, 0, 0, 0, 0, 23761, 0, 0, 0, 0]
  PKr := [44543, 102663, 178534, -38777, -364665, -258657, -34846, 512147, 405817, 106732, -800310, -479744, 289834, 255946, 583273, 286979, -858482, -9326, -596481, 20732, 924595, 832832, -646788, -269223, -950538, -651795, 757531, 3121046, -1485560, -928957, -1716379, -826567, 2607880, 7087460, -12527117, 5435216]
  QKr := []
  PG := [(-8443, 17360), (-10547, 2391), (-8208, 28391), (-7923, 4052), (-24158, 28831), (-53747, 57427), (-72435, 25231), (-57804, 94050), (-14569, 163616), (-159947, 160393), (-89558, 269500), (-239778, 98506), (-198322, 416056), (-233599, 127930), (-251777, 604653), (-440801, 182723), (-414065, 501372), (-485260, 231611), (-667945, 503119), (-528192, 165730), (-669101, 294805), (-547570, 128108), (-725988, -26847), (-622490, 272), (-597132, -193246), (-810539, 77829), (-260559, -863504), (-558473, 90016), (45048, -1114269), (-663163, -241924), (394669, -536593), (-1308513, 148321), (-89127, -926677)]
  QG := [(-4403, 64413), (56688, 32215), (11658, -10675), (-27661, 25879), (-4969, 62076), (-35788, 234592), (157014, 142658), (31808, -18197), (248792, 461496), (452090, 56321), (-219164, 321312), (168925, 711361), (397228, 398155), (135066, 125633), (389318, 768731), (192749, 293945), (-58516, 687630), (419981, 817899), (213527, 425110), (-101785, 613912), (576547, 418244), (-214628, -169531), (-515485, 833235), (531376, 833055), (418509, -210724), (-1177896, 1130634), (1105871, 106599), (-912378, -1110984), (-1356550, 767359), (495113, 572541), (144180, 249281), (-885982, 2984811)]
  psd := none
}

theorem leaf_21_ok : checkLeaf NUM_target DEN_target leaf_21 = true := by decide

def leaf_22 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 20, 99, 101⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 1000000
  D_pqG := 1000000
  w0_num := 2213494
  M_base_num := 8605
  delta_M_num := 155
  wp_num := [0, 0, 0, 0, 0, 460367, 0, 0, 0, 0, 0, 216801, 0, 0, 0, 0, 0, 203971, 0, 0, 0, 0, 0, 114050, 0, 0, 0, 0, 0, 10382, 0, 0, 0, 0, 0, 836]
  wm_num := [1046578, 185767, 0, 0, 0, 0, 357690, 0, 0, 0, 94319, 0, 79183, 0, 0, 0, 182220, 0, 0, 0, 0, 112436, 0, 0, 0, 50882, 0, 0, 0, 0, 0, 0, 4033, 0, 0, 0]
  ur_num := [1795359, 191006, 0, 0, 0, 0, 241004, 0, 0, 0, -63550, 0, -38480, 0, 0, 0, -217096, 0, 0, 0, 0, -115606, 0, 0, 0, 87285, 0, 0, 0, 0, 0, 0, 1183, 0, 0, 0]
  vr_num := [1076097, 318674, 0, 0, 0, 0, 673560, 0, 0, 0, 177611, 0, 153619, 0, 0, 0, 292720, 0, 0, 0, 0, 192878, 0, 0, 0, 52317, 0, 0, 0, 0, 0, 0, 7977, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 598364, 0, 0, 0, 0, 0, -86720, 0, 0, 0, 0, 0, -407944, 0, 0, 0, 0, 0, -7866, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 818455, 0, 0, 0, 0, 0, 433603, 0, 0, 0, 0, 0, 174833, 0, 0, 0, 0, 0, -322488, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1795359, 191006, 0, 0, 0, -598364, 241004, 0, 0, 0, -63550, 86720, -38480, 0, 0, 0, -217096, 407944, 0, 0, 0, -115606, 0, 7866, 0, 87285, 0, 0, 0, 0, 0, 0, 1183, 0, 0, 0]
  v_eff_num := [1076097, 318674, 0, 0, 0, -818455, 673560, 0, 0, 0, 177611, -433603, 153619, 0, 0, 0, 292720, -174833, 0, 0, 0, 192878, 0, 322488, 0, 52317, 0, 0, 0, 0, 0, 0, 7977, 0, 0, 0]
  PKr := [1724, 4006, 7164, 2283, -5801, -19461, -15068, -2943, 25330, 66463, 4935, -100140, -45745, 45391, 34342, 58767, 21316, -124143, 35279, -57948, 11271, 65792, 108676, -84840, -25635, -95002, -56171, 80910, 309862, -159134, -88771, -176413, -78936, 299238, 603462, -1126967, 484968]
  QKr := []
  PG := [(-754, 186), (766, -1081), (-1015, 228), (1765, -1909), (-528, 1055), (1937, -1715), (563, 1167), (-3140, 8527), (-3637, -15400), (-36364, 16292), (31546, -71477), (-54457, 9106), (113543, -109326), (-35378, 30374), (162192, -81152), (21415, 98431), (28815, -50071), (109765, 107296), (-116995, -41531), (197294, 51606), (-171159, -12003), (228014, -25877), (-115482, 65775), (174001, -33337), (-62660, 113277), (94528, -34428), (-103171, 138944), (134308, -183340), (-97595, 235868), (200360, -240466), (-50945, 375003), (62721, -135419), (-125253, 255810), (-44576, -127564)]
  QG := [(1086, -1329), (-472, -1048), (209, -246), (801, -272), (606, -1034), (387, -346), (210, -796), (-4429, -21251), (-13540, -4105), (49372, -52058), (-9776, -54802), (51015, -32798), (41853, -44624), (31886, -48765), (38214, -2224), (-41546, -88655), (34314, 20134), (32140, -87740), (1685, -66864), (-4832, -43578), (67728, -73218), (-56352, -4411), (85772, -10426), (9271, -43159), (-9029, -55514), (-13180, 26473), (97692, -162738), (-91013, 85992), (150798, 63824), (96104, -37534), (-40532, -12803), (70966, -11838), (90313, -284757)]
  psd := none
}

theorem leaf_22_ok : checkLeaf NUM_target DEN_target leaf_22 = true := by decide

def leaf_23 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 20, 99, 101⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 2280950
  M_base_num := 8438
  delta_M_num := 1483
  wp_num := [0, 0, 0, 0, 0, 478295, 0, 0, 0, 0, 0, 302026, 0, 0, 0, 0, 0, 303101, 0, 0, 0, 0, 0, 180525, 0, 0, 0, 0, 0, 18804, 0, 0, 0, 0, 5049, 0]
  wm_num := [1077831, 192694, 0, 0, 0, 0, 365627, 0, 0, 45703, 73642, 0, 149944, 0, 0, 0, 233661, 0, 0, 0, 150752, 0, 0, 0, 114787, 0, 10517, 0, 0, 0, 0, 0, 12704, 0, 0, 0]
  ur_num := [1848972, 198129, 0, 0, 0, 0, 177680, 0, 0, -22210, -62972, 0, -72867, 0, 0, 0, -313834, 0, 0, 0, 44240, 0, 0, 0, 167877, 0, 21008, 0, 0, 0, 0, 0, 17062, 0, 0, 0]
  vr_num := [1108231, 330558, 0, 0, 0, 0, 709339, 0, 0, 88666, 133142, 0, 290900, 0, 0, 0, 346262, 0, 0, 0, 298240, 0, 0, 0, 156398, 0, 1032, 0, 0, 0, 0, 0, 18825, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 366159, 0, 0, 0, 0, 0, -120810, 0, 0, 0, 0, 0, -606202, 0, 0, 0, 0, 0, 510450, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 901944, 0, 0, 0, 0, 0, 604054, 0, 0, 0, 0, 0, 259801, 0, 0, 0, 0, 0, -12450, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1848972, 198129, 0, 0, 0, -366159, 177680, 0, 0, -22210, -62972, 120810, -72867, 0, 0, 0, -313834, 606202, 0, 0, 44240, 0, 0, -510450, 167877, 0, 21008, 0, 0, 0, 0, 0, 17062, 0, 0, 0]
  v_eff_num := [1108231, 330558, 0, 0, 0, -901944, 709339, 0, 0, 88666, 133142, -604054, 290900, 0, 0, 0, 346262, -259801, 0, 0, 298240, 0, 0, 12450, 156398, 0, 1032, 0, 0, 0, 0, 0, 18825, 0, 0, 0]
  PKr := [864, 1713, 531, -780, -2880, -1958, -645, 2546, 4953, 6645, -13492, -4926, -1119, 11982, 5250, -261, -15723, 7757, -5738, -127, 8193, 12635, -14367, -3927, -4879, -2920, 10448, 26126, -21232, -10209, -12217, -564, 31312, 46776, -115900, 58453]
  QKr := []
  PG := [(454, -92), (-67, -75), (321, -53), (109, 271), (351, 342), (318, 126), (6, 154), (-69, 165), (4062, -719), (-5128, 7839), (5109, -612), (-2242, 8041), (2798, 3628), (-7186, 865), (-3930, 9840), (-3590, -16267), (-2181, 19278), (-5133, -14248), (244, 5011), (3180, -3126), (-4058, 5294), (-4763, 2771), (-4888, 881), (-1557, 1863), (-4101, 4166), (-9392, -7996), (6950, 980), (-12032, -447), (-2970, 8747), (-7647, -4430), (-10321, 4816), (11688, -14142), (-15512, 5743), (11001, -20565)]
  QG := [(365, 392), (480, -90), (28, -128), (28, 335), (331, 280), (355, 106), (621, -43), (252, -341), (3618, 3338), (-6040, -366), (-4016, 7326), (2591, 4875), (-1140, 4562), (210, 4521), (-3219, 2540), (9995, 1426), (-2022, 1718), (805, 11132), (10188, 4196), (384, 379), (-1939, 13476), (5821, -1944), (-7494, 2011), (-949, 10790), (7486, 2120), (-1820, -2866), (165, 15245), (2795, -5321), (-14876, -1406), (-6106, 13588), (6802, -2035), (-1753, 3065), (13587, 23263)]
  psd := none
}

theorem leaf_23_ok : checkLeaf NUM_target DEN_target leaf_23 = true := by decide

def leaf_24 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 3090238
  M_base_num := 8523
  delta_M_num := 1874
  wp_num := [0, 0, 0, 0, 0, 412699, 0, 0, 0, 0, 0, 200336, 0, 0, 0, 0, 0, 358249, 0, 0, 0, 0, 0, 93799, 0, 0, 0, 0, 0, 38262, 0, 0, 0, 0, 7422, 0]
  wm_num := [1663549, 0, 0, 0, 0, 0, 289425, 0, 15239, 83803, 0, 0, 75518, 0, 0, 0, 298379, 0, 0, 0, 146836, 0, 0, 0, 0, 0, 59022, 1916, 0, 0, 0, 3997, 17694, 0, 0, 0]
  ur_num := [2853747, 0, 0, 0, 0, 0, 195008, 0, 1495, -24593, 0, 0, 7411, 0, 0, 0, -300614, 0, 0, 0, 58117, 0, 0, 0, 0, 0, 107362, 931, 0, 0, 0, 7754, 15130, 0, 0, 0]
  vr_num := [1710470, 0, 0, 0, 0, 0, 545011, 0, 30440, 165790, 0, 0, 150854, 0, 0, 0, 515161, 0, 0, 0, 287505, 0, 0, 0, 0, 0, 48896, 3716, 0, 0, 0, 1942, 31989, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 82540, 0, 0, 0, 0, 0, -80135, 0, 0, 0, 0, 0, -937014, 0, 0, 0, 0, 0, 6469, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 825399, 0, 0, 0, 0, 0, 400673, 0, 0, 0, 0, 0, 97057, 0, 0, 0, 0, 0, 265226, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2853747, 0, 0, 0, 0, -82540, 195008, 0, 1495, -24593, 0, 80135, 7411, 0, 0, 0, -300614, 937014, 0, 0, 58117, 0, 0, -6469, 0, 0, 107362, 931, 0, 0, 0, 7754, 15130, 0, 0, 0]
  v_eff_num := [1710470, 0, 0, 0, 0, -825399, 545011, 0, 30440, 165790, 0, -400673, 150854, 0, 0, 0, 515161, -97057, 0, 0, 287505, 0, 0, -265226, 0, 0, 48896, 3716, 0, 0, 0, 1942, 31989, 0, 0, 0]
  PKr := [1103, 2265, 920, -1378, -4573, -2401, 765, 6158, 3956, -81, -8485, -5650, -458, 11592, 6640, -1222, -19175, 8720, -2610, 890, 6905, 8351, -9329, -8171, -2262, -881, 8989, 21305, -16101, -10406, -12482, -2106, 25600, 66952, -138093, 67275]
  QKr := []
  PG := [(-135, -54), (-408, 102), (-217, 519), (132, 202), (-302, -52), (-566, 241), (-940, 667), (-853, 1464), (319, 1383), (604, 734), (1165, 1223), (1347, -570), (-1337, -19), (-1110, 1566), (258, 3117), (29, 3070), (-4409, 6259), (1232, 6876), (-6028, 4235), (-3795, 12977), (-2322, 6024), (-6860, 9042), (-4092, 6616), (-7619, 4479), (-9405, 861), (-13526, 5369), (-4997, 1526), (-13253, -4751), (-5282, 5718), (-262, -11906), (-12388, -5124), (-463, -1535), (-9613, -5587), (-6771, -2796)]
  QG := [(-272, 600), (546, 785), (559, -115), (-332, -92), (-349, 734), (429, 873), (1268, 2158), (2633, 278), (118, -1002), (2520, -1639), (47, -2983), (-122, 166), (-476, 4102), (5371, 2696), (1960, -4061), (7881, 12268), (7664, 1842), (520, 7556), (6875, 10266), (8637, 3769), (486, 2001), (4621, 6117), (5455, -1970), (-5704, 4490), (4248, 13266), (9898, 1457), (-9632, 6753), (10400, 10005), (726, -9473), (-13117, 5545), (4613, 11295), (8573, -684), (-11186, 31301)]
  psd := none
}

theorem leaf_24_ok : checkLeaf NUM_target DEN_target leaf_24 = true := by decide

def leaf_25 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 3052509
  M_base_num := 8614
  delta_M_num := 20
  wp_num := [0, 0, 0, 0, 0, 412775, 0, 0, 0, 0, 0, 143680, 0, 0, 0, 0, 0, 185900, 0, 0, 0, 0, 0, 108011, 0, 0, 0, 0, 0, 35795, 0, 0, 0, 0, 2708, 0]
  wm_num := [1644488, 0, 0, 0, 0, 0, 287229, 0, 47338, 33541, 0, 0, 0, 62625, 3746, 0, 146407, 0, 0, 0, 0, 116124, 0, 0, 0, 0, 55596, 0, 0, 0, 0, 17958, 0, 0, 0, 0]
  ur_num := [2821048, 0, 0, 0, 0, 0, 193529, 0, 13892, -9843, 0, 0, 0, 18378, 368, 0, -150536, 0, 0, 0, 0, -11396, 0, 0, 0, 0, 51369, 0, 0, 0, 0, 21394, 0, 0, 0, 0]
  vr_num := [1690871, 0, 0, 0, 0, 0, 540877, 0, 93651, 66355, 0, 0, 0, 123893, 7482, 0, 251153, 0, 0, 0, 0, 231967, 0, 0, 0, 0, 98471, 0, 0, 0, 0, 28847, 0, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 82555, 0, 0, 0, 0, 0, -57472, 0, 0, 0, 0, 0, -448804, 0, 0, 0, 0, 0, -305412, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 825551, 0, 0, 0, 0, 0, 287361, 0, 0, 0, 0, 0, 86008, 0, 0, 0, 0, 0, 7449, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2821048, 0, 0, 0, 0, -82555, 193529, 0, 13892, -9843, 0, 57472, 0, 18378, 368, 0, -150536, 448804, 0, 0, 0, -11396, 0, 305412, 0, 0, 51369, 0, 0, 0, 0, 21394, 0, 0, 0, 0]
  v_eff_num := [1690871, 0, 0, 0, 0, -825551, 540877, 0, 93651, 66355, 0, -287361, 0, 123893, 7482, 0, 251153, -86008, 0, 0, 0, 231967, 0, -7449, 0, 0, 98471, 0, 0, 0, 0, 28847, 0, 0, 0, 0]
  PKr := [46714, 108720, 188381, -40627, -391524, -281909, -27976, 558120, 446293, 91580, -880473, -525729, 345694, 329466, 613645, 263029, -996636, 17275, -548867, 58016, 951587, 763937, -428444, -760343, -798894, -298207, 786368, 2542689, -1128314, -881436, -1733452, -932831, 2334549, 8022493, -13491530, 5796955]
  QKr := []
  PG := [(-3418, 12693), (21758, 25027), (33422, -1849), (8070, -4474), (7485, 25806), (17513, 71282), (95335, 103622), (125970, 22820), (106325, 103033), (299312, 101862), (194164, -21507), (149665, 234544), (443054, 279502), (456871, 74334), (368147, 259415), (563779, 305233), (418447, 293084), (466257, 563940), (644302, 531346), (478386, 476167), (429441, 637170), (411259, 521515), (24987, 590363), (35198, 978374), (303447, 764264), (-205027, 542754), (-115733, 885053), (-44650, 204692), (-883713, 242652), (-630557, 826474), (-121971, 347965), (-637189, 603578), (73124, 731140)]
  QG := [(62964, 1488), (38267, -61782), (-18398, -21019), (24080, 31570), (69223, -4200), (232047, -10895), (143286, -191772), (-42753, -61831), (406950, -296838), (30094, -553404), (238912, 127811), (764548, -231992), (329438, -611631), (-6882, -153720), (757878, -530638), (263854, -439088), (596859, -8154), (876840, -527465), (380781, -472417), (462124, -17343), (473672, -429636), (-67465, -89635), (637093, 461999), (1051749, -404416), (-61790, -583419), (786164, 874221), (422722, -911589), (-957081, 408379), (703126, 1348529), (957400, -539797), (-248095, -580798), (3486164, 490182)]
  psd := none
}

theorem leaf_25_ok : checkLeaf NUM_target DEN_target leaf_25 = true := by decide

def leaf_26 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2635627
  M_base_num := 8621
  delta_M_num := 19
  wp_num := [0, 0, 0, 0, 0, 381695, 0, 0, 0, 0, 0, 256484, 0, 0, 0, 0, 0, 227203, 0, 0, 0, 0, 0, 138411, 0, 0, 0, 0, 0, 16143, 0, 0, 0, 0, 0, 1001]
  wm_num := [1365723, 66319, 0, 0, 0, 0, 260062, 0, 0, 102887, 25531, 0, 115818, 0, 0, 0, 198375, 0, 0, 0, 0, 132449, 0, 0, 0, 64276, 0, 0, 0, 0, 0, 4978, 2288, 0, 0, 0]
  ur_num := [2342839, 68190, 0, 0, 0, 0, 175224, 0, 0, -30193, -17202, 0, -56283, 0, 0, 0, -236343, 0, 0, 0, 0, -136184, 0, 0, 0, 103254, 0, 0, 0, 0, 0, 5930, 671, 0, 0, 0]
  vr_num := [1404244, 113767, 0, 0, 0, 0, 489719, 0, 0, 203545, 48077, 0, 224693, 0, 0, 0, 318672, 0, 0, 0, 0, 227209, 0, 0, 0, 76578, 0, 0, 0, 0, 0, 7996, 4526, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 76339, 0, 0, 0, 0, 0, -32291, 0, 0, 0, 0, 0, -454407, 0, 0, 0, 0, 0, -9546, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 763391, 0, 0, 0, 0, 0, 542261, 0, 0, 0, 0, 0, 194746, 0, 0, 0, 0, 0, -391371, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2342839, 68190, 0, 0, 0, -76339, 175224, 0, 0, -30193, -17202, 32291, -56283, 0, 0, 0, -236343, 454407, 0, 0, 0, -136184, 0, 9546, 0, 103254, 0, 0, 0, 0, 0, 5930, 671, 0, 0, 0]
  v_eff_num := [1404244, 113767, 0, 0, 0, -763391, 489719, 0, 0, 203545, 48077, -542261, 224693, 0, 0, 0, 318672, -194746, 0, 0, 0, 227209, 0, 391371, 0, 76578, 0, 0, 0, 0, 0, 7996, 4526, 0, 0, 0]
  PKr := [19044, 45018, 79814, 73489, -50026, -243851, -201704, -62935, 274960, 778070, 110184, -1123169, -565262, 495961, 416441, 637661, 226175, -1324036, 288227, -503449, 47231, 713705, 1326414, -1035608, -740189, -418805, -403131, 728121, 2454835, -1000738, -930214, -1735698, -876880, 2419606, 7342173, -12424869, 5256172]
  QKr := []
  PG := [(-81, 1524), (2470, 714), (-5121, -7909), (-11851, 1306), (222, -3327), (-7975, -12474), (-5189, -9429), (22804, 17672), (-25130, -77405), (-165304, 160304), (135421, -171513), (-555044, -302323), (33976, -12497), (-219390, -877874), (-189636, -260879), (366360, -947439), (-341572, -473361), (604895, -345873), (184568, -925933), (170333, -278020), (367595, -484487), (373555, -537157), (163767, -493082), (545255, 77768), (791896, -714578), (15153, -335785), (661064, 278219), (762990, -831972), (-384990, 87044), (1444771, 548795), (371842, -972954), (501759, 1021660), (1028713, 93288), (-556035, -7765)]
  QG := [(-4737, -7464), (-24687, -8585), (-14246, 9877), (-1143, -5589), (-12822, -13472), (-16777, -4768), (-9685, 215), (-246657, -57314), (-145734, 172425), (-325580, -689139), (-831052, -95715), (-109797, -495698), (-558026, -691847), (-378401, -403512), (-249097, -459026), (-785124, 218326), (116705, -320930), (-614698, -598971), (-778185, -56353), (-322235, 19087), (-351195, -789103), (-606718, 340438), (454384, -97509), (-422360, -1126282), (-966423, 14670), (86945, 142994), (-572385, -1353959), (-604509, 815692), (1246332, -471705), (-307485, -1345379), (-286566, 296201), (-112437, -298066), (-2597977, -1904766)]
  psd := none
}

theorem leaf_26_ok : checkLeaf NUM_target DEN_target leaf_26 = true := by decide

def leaf_27 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨20, 99, 101, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 1791309
  M_base_num := 8451
  delta_M_num := 1365
  wp_num := [0, 0, 0, 0, 0, 429655, 0, 0, 0, 0, 0, 311935, 0, 0, 0, 0, 0, 318814, 0, 0, 0, 0, 0, 185480, 0, 0, 0, 0, 0, 19154, 0, 0, 0, 0, 4746, 0]
  wm_num := [752011, 268587, 0, 0, 0, 0, 305415, 0, 0, 90837, 48799, 0, 154186, 0, 0, 0, 248257, 0, 0, 0, 155695, 0, 0, 0, 119621, 0, 6085, 3380, 0, 0, 0, 0, 12256, 0, 0, 0]
  ur_num := [1290041, 276162, 0, 0, 0, 0, 205782, 0, 0, -44143, -41728, 0, -74928, 0, 0, 0, -333437, 0, 0, 0, 62708, 0, 0, 0, 177265, 0, 12155, 5428, 0, 0, 0, 0, 14601, 0, 0, 0]
  vr_num := [773221, 460749, 0, 0, 0, 0, 575122, 0, 0, 176228, 88227, 0, 299130, 0, 0, 0, 367892, 0, 0, 0, 304635, 0, 0, 0, 160664, 0, 597, 4026, 0, 0, 0, 0, 19687, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 85931, 0, 0, 0, 0, 0, -104399, 0, 0, 0, 0, 0, -637630, 0, 0, 0, 0, 0, 524462, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 859311, 0, 0, 0, 0, 0, 632361, 0, 0, 0, 0, 0, 273270, 0, 0, 0, 0, 0, -12792, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1290041, 276162, 0, 0, 0, -85931, 205782, 0, 0, -44143, -41728, 104399, -74928, 0, 0, 0, -333437, 637630, 0, 0, 62708, 0, 0, -524462, 177265, 0, 12155, 5428, 0, 0, 0, 0, 14601, 0, 0, 0]
  v_eff_num := [773221, 460749, 0, 0, 0, -859311, 575122, 0, 0, 176228, 88227, -632361, 299130, 0, 0, 0, 367892, -273270, 0, 0, 304635, 0, 0, 12792, 160664, 0, 597, 4026, 0, 0, 0, 0, 19687, 0, 0, 0]
  PKr := [898, 1695, 350, -918, -3053, -1688, -289, 2551, 5193, 6946, -15954, -3739, -783, 13916, 4279, -1152, -18173, 11129, -7145, 1151, 8618, 12729, -17920, -4016, -1163, -2953, 10959, 23294, -21954, -9610, -10911, 1631, 33839, 31310, -99807, 52865]
  QKr := []
  PG := [(-149, -645), (-903, -584), (189, -526), (93, 39), (441, -915), (43, -500), (-663, -190), (197, 234), (-2460, -5493), (3585, 927), (22074, -14272), (7242, 10215), (2750, -16204), (4014, 4044), (9125, 1899), (-10859, -30), (-8607, 22087), (-15593, -36356), (15580, 7420), (-26219, -7136), (18539, -7964), (-12230, 2410), (26462, -1263), (-2839, 19686), (-8705, -20214), (6208, 7178), (-14388, -634), (1100, -6457), (7225, 27969), (-7325, -11244), (23948, 19354), (-57714, -7008), (3308, -32484), (-15799, -29695)]
  QG := [(-477, 175), (-115, 289), (6, -75), (-270, -266), (-267, 31), (-215, 16), (39, 255), (234, -97), (-4279, 2287), (2011, -7423), (-3753, -6146), (-1596, -930), (-875, -1282), (-1183, -3007), (3948, -2614), (801, 10645), (843, -1427), (-5852, 1401), (-5834, 5198), (7168, 615), (-12623, -4242), (7713, 1203), (3793, -4586), (-6342, -5881), (2684, 9370), (2405, -908), (-7414, -2819), (8750, 10186), (6314, -11279), (-2762, 454), (1502, 10512), (94, 3728), (-24167, 9201)]
  psd := none
}

theorem leaf_27_ok : checkLeaf NUM_target DEN_target leaf_27 = true := by decide

def leaf_28 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨-5, 12, 13, -20, 21, 29⟩, none, none, none, none, none, some ⟨-20, 21, 29, -12, 5, 13⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2776892
  M_base_num := 8640
  delta_M_num := 20
  wp_num := [0, 0, 0, 0, 0, 408979, 0, 0, 0, 0, 0, 308698, 0, 0, 0, 0, 0, 253502, 0, 0, 0, 0, 0, 61365, 0, 0, 0, 0, 0, 18269, 0, 0, 0, 0, 0, 1223]
  wm_num := [1450107, 56474, 0, 0, 0, 0, 296348, 0, 0, 0, 201060, 0, 0, 95069, 345, 0, 194407, 0, 0, 0, 104571, 0, 0, 0, 0, 0, 34628, 0, 0, 0, 0, 3518, 3905, 0, 0, 0]
  ur_num := [2487595, 58066, 0, 0, 0, 0, 144013, 0, 0, 0, -135470, 0, 0, -9330, -34, 0, -231616, 0, 0, 0, 140450, 0, 0, 0, 0, 0, 29610, 0, 0, 0, 0, 4725, 1146, 0, 0, 0]
  vr_num := [1491007, 96877, 0, 0, 0, 0, 574932, 0, 0, 0, 378612, 0, 0, 189908, 688, 0, 312298, 0, 0, 0, 154963, 0, 0, 0, 0, 0, 62606, 0, 0, 0, 0, 5213, 7725, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 163591, 0, 0, 0, 0, 0, -611976, 0, 0, 0, 0, 0, -426952, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 817959, 0, 0, 0, 0, 0, 413858, 0, 0, 0, 0, 0, 293529, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2487595, 58066, 0, 0, 0, -163591, 144013, 0, 0, 0, -135470, 611976, 0, -9330, -34, 0, -231616, 426952, 0, 0, 140450, 0, 0, 0, 0, 0, 29610, 0, 0, 0, 0, 4725, 1146, 0, 0, 0]
  v_eff_num := [1491007, 96877, 0, 0, 0, -817959, 574932, 0, 0, 0, 378612, -413858, 0, 189908, 688, 0, 312298, -293529, 0, 0, 154963, 0, 0, 0, 0, 0, 62606, 0, 0, 0, 0, 5213, 7725, 0, 0, 0]
  PKr := [22717, 53670, 94832, 65928, -63015, -267556, -196061, -2911, 415462, 366027, 111944, -599019, -576299, -245709, 857048, 770798, 254860, -1489228, 198062, -521681, 87413, 1307494, 662975, -1349216, 137751, -785165, -557122, 682965, 2732891, -1026383, -1078353, -1694438, -896744, 2384894, 7574839, -12718750, 5383564]
  QKr := []
  PG := [(-9475, 644), (-16890, 4444), (-17390, 8518), (-10764, 4389), (-16068, -5252), (-23310, -6286), (-103444, 29635), (-98823, 19012), (-75833, 46098), (-65845, -32659), (-114198, -36512), (-131291, -31456), (-293221, 166267), (-249697, 80447), (-187211, 138444), (92273, 446443), (-470289, 305991), (-153140, 64522), (-716184, 342723), (-383666, 227870), (-625801, 138824), (75374, 589923), (-971236, 369436), (-105784, 219730), (-1185357, 249312), (-142518, 378588), (-1414877, 151402), (281977, -239130), (-702541, -225973), (416535, -623656), (-651527, -467330), (302891, 293010), (-2308877, 923685), (-1081151, -1415332)]
  QG := [(-9558, 13241), (6842, 31906), (20694, 9065), (-6661, -3946), (-23422, 20261), (-3508, 36482), (-33464, 151977), (105331, 118941), (31719, -23234), (-124284, 39784), (-84112, 183395), (61130, 145601), (22610, 410398), (331678, 217847), (-10024, -77545), (738305, 456223), (-17301, -236214), (-234527, 744286), (551566, 773745), (307540, 222950), (-242344, 153963), (953995, 954821), (248375, -337026), (-492955, 831062), (630632, 1154653), (758584, -53862), (-1025187, 696740), (847923, 508424), (-520517, -1130377), (-1413675, 527242), (535345, 683289), (684231, -133575), (-684309, 2985146)]
  psd := none
}

theorem leaf_28_ok : checkLeaf NUM_target DEN_target leaf_28 = true := by decide

def leaf_29 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨-5, 12, 13, -20, 21, 29⟩, none, none, none, none, none, some ⟨-12, 5, 13, -1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 3145394
  M_base_num := 8632
  delta_M_num := 20
  wp_num := [0, 0, 0, 0, 0, 417683, 0, 0, 0, 0, 0, 353604, 0, 0, 0, 0, 0, 287258, 0, 0, 0, 0, 0, 55183, 0, 0, 0, 0, 0, 12138, 0, 0, 0, 0, 0, 750]
  wm_num := [1693023, 0, 0, 0, 0, 0, 303574, 0, 0, 0, 203852, 0, 112192, 4389, 0, 0, 247297, 0, 0, 0, 102979, 0, 0, 0, 0, 0, 27980, 0, 0, 0, 0, 0, 4004, 0, 0, 0]
  ur_num := [2904307, 0, 0, 0, 0, 0, 189163, 0, 0, 0, -174315, 0, -54521, -1288, 0, 0, -317851, 0, 0, 0, 119747, 0, 0, 0, 0, 0, 13597, 0, 0, 0, 0, 0, 1175, 0, 0, 0]
  vr_num := [1740775, 0, 0, 0, 0, 0, 576323, 0, 0, 0, 368559, 0, 217659, 8681, 0, 0, 378204, 0, 0, 0, 167392, 0, 0, 0, 0, 0, 54281, 0, 0, 0, 0, 0, 7921, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 167073, 0, 0, 0, 0, 0, -392894, 0, 0, 0, 0, 0, -574518, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 835367, 0, 0, 0, 0, 0, 602438, 0, 0, 0, 0, 0, 114903, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2904307, 0, 0, 0, 0, -167073, 189163, 0, 0, 0, -174315, 392894, -54521, -1288, 0, 0, -317851, 574518, 0, 0, 119747, 0, 0, 0, 0, 0, 13597, 0, 0, 0, 0, 0, 1175, 0, 0, 0]
  v_eff_num := [1740775, 0, 0, 0, 0, -835367, 576323, 0, 0, 0, 368559, -602438, 217659, 8681, 0, 0, 378204, -114903, 0, 0, 167392, 0, 0, 0, 0, 0, 54281, 0, 0, 0, 0, 0, 7921, 0, 0, 0]
  PKr := [14271, 36148, 67247, 27087, -56165, -199946, -157519, 2503, 356572, 348961, 119743, -543616, -587355, -282952, 823872, 838140, 298955, -1635230, 326656, -433220, -10742, 828383, 1295340, -1350505, 16035, -837237, -654730, 596208, 2765173, -643101, -1031978, -1837840, -1345838, 2014542, 8954048, -13311724, 5255387]
  QKr := []
  PG := [(-4117, -46), (-6198, 2110), (-4427, 5924), (-1913, 2500), (-6783, -589), (-11852, 2082), (-38853, 9125), (-46806, 22029), (-34156, 40888), (-23934, 13433), (-61414, -757), (-88227, 21587), (-164791, 93464), (-155112, 133864), (-93382, 158286), (-95395, 345117), (-246297, 311922), (-192348, 274801), (-447370, 380919), (-332809, 550692), (-430634, 410522), (-334255, 468126), (-599482, 450489), (-453968, 236691), (-888508, 212219), (-592917, 360883), (-802191, 97412), (-453747, -103782), (-549341, -200308), (-259893, -559788), (-685952, -595215), (-228707, -174232), (-1024633, 118870), (-640251, -606691)]
  QG := [(-8295, 12815), (9353, 17420), (10384, -2272), (-10802, -3387), (-13716, 18096), (8037, 21632), (-36495, 94280), (71697, 106712), (53500, -17567), (-82937, 3870), (-72090, 145577), (76959, 137090), (32643, 370324), (360969, 246371), (94056, -113192), (661236, 751984), (287270, 20392), (-165936, 726173), (481447, 990791), (764964, 273709), (-518040, 93822), (767170, 1042576), (279367, -383335), (-647181, 701071), (495971, 1186471), (981197, -28139), (-973484, 281622), (636793, 801359), (-149700, -1113606), (-1517805, 530031), (464966, 1053102), (1013450, -212588), (-633986, 3207899)]
  psd := none
}

theorem leaf_29_ok : checkLeaf NUM_target DEN_target leaf_29 = true := by decide

def leaf_30 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-1, 0, 1, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 3012895
  M_base_num := 8626
  delta_M_num := 21
  wp_num := [0, 0, 0, 0, 0, 371448, 0, 0, 0, 0, 0, 117901, 0, 0, 0, 0, 0, 321165, 0, 0, 0, 0, 0, 59537, 0, 0, 0, 0, 0, 0, 5281, 0, 0, 0, 0, 544]
  wm_num := [1586499, 40716, 0, 0, 0, 0, 206929, 38952, 18196, 63890, 0, 0, 0, 0, 0, 0, 291875, 0, 0, 0, 106125, 0, 0, 0, 0, 23273, 3072, 0, 0, 0, 0, 0, 1616, 1170, 0, 0]
  ur_num := [2721570, 41864, 0, 0, 0, 0, 139424, 18929, 1786, -31048, 0, 0, 0, 0, 0, 0, -500698, 0, 0, 0, 86812, 0, 0, 0, 0, 39923, 2627, 0, 0, 0, 0, 0, 474, -568, 0, 0]
  vr_num := [1631246, 69845, 0, 0, 0, 0, 389664, 75569, 36348, 123950, 0, 0, 0, 0, 0, 0, 300107, 0, 0, 0, 193502, 0, 0, 0, 0, 23929, 5554, 0, 0, 0, 0, 0, 3197, 2268, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 148579, 0, 0, 0, 0, 0, -94322, 0, 0, 0, 0, 0, -642331, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 742897, 0, 0, 0, 0, 0, 235803, 0, 0, 0, 0, 0, -256932, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2721570, 41864, 0, 0, 0, -148579, 139424, 18929, 1786, -31048, 0, 94322, 0, 0, 0, 0, -500698, 642331, 0, 0, 86812, 0, 0, 0, 0, 39923, 2627, 0, 0, 0, 0, 0, 474, -568, 0, 0]
  v_eff_num := [1631246, 69845, 0, 0, 0, -742897, 389664, 75569, 36348, 123950, 0, -235803, 0, 0, 0, 0, 300107, 256932, 0, 0, 193502, 0, 0, 0, 0, 23929, 5554, 0, 0, 0, 0, 0, 3197, 2268, 0, 0]
  PKr := [10788, 27872, 29877, -8326, -82616, -94586, -74874, 22572, 206353, 393011, 91377, -587381, -570972, -228060, 924341, 859813, 229466, -1934069, 510903, -327832, 111373, 717646, 818923, -292672, -901299, -778887, -449854, 923014, 2420244, -719991, -821283, -1923844, -1457669, 2136654, 8845896, -13027140, 5042464]
  QKr := []
  PG := [(-654, -82), (-1721, 344), (-2260, 1211), (-2101, 2000), (-2361, 1073), (-4086, 847), (-4991, 1249), (-6559, 2509), (-11024, 14206), (-9097, 18633), (-1394, 27921), (-3592, 19966), (-18202, 31399), (-68494, 71471), (-74066, 100090), (-66371, 151821), (-114787, 299379), (-259735, 234510), (-217476, 409768), (-412803, 329396), (-486738, 530350), (-531952, 356376), (-666580, 405973), (-611109, 193660), (-847656, 122584), (-696220, 10783), (-830672, -98927), (-659401, -78856), (-546190, -430126), (-476273, -251505), (-271922, -721753), (-467826, -504425), (-35383, -501394), (-550597, -151754), (-137609, -465442)]
  QG := [(-3934, 2068), (-3891, 10157), (5449, 7435), (1086, -2328), (-8313, 1720), (-4966, 10364), (3586, 8197), (-413, 11136), (24459, 95264), (102393, 28913), (12596, -33600), (-42585, 56857), (34459, 104149), (-78176, 406835), (343744, 360942), (194164, -115070), (146085, 1291926), (392717, 403520), (-369618, 651058), (32158, 1107882), (370002, 585235), (-68806, 201170), (-79759, 475448), (315563, 216319), (-417397, 309481), (232071, 1156186), (799805, 192896), (-781688, 563464), (723932, 499074), (-391271, -811273), (-1330549, 477897), (290315, 995289), (773050, 36115), (-1034529, 3103340)]
  psd := none
}

theorem leaf_30_ok : checkLeaf NUM_target DEN_target leaf_30 = true := by decide

def leaf_31 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 266573
  M_base_num := 8550
  delta_M_num := 1642
  wp_num := [0, 0, 0, 0, 0, 483611, 0, 0, 0, 0, 0, 219748, 0, 0, 0, 0, 0, 307564, 0, 0, 0, 0, 0, 40884, 0, 0, 0, 0, 0, 6584, 0, 0, 0, 0, 0, 2862]
  wm_num := [0, 0, 236265, 68310, 0, 0, 316015, 0, 0, 0, 158067, 0, 0, 0, 0, 127968, 126673, 0, 0, 133350, 0, 0, 0, 0, 0, 12074, 10977, 0, 0, 0, 0, 0, 0, 0, 4205, 0]
  ur_num := [0, 0, 69334, -20046, 0, 0, 153570, 0, 0, 0, -162525, 0, 0, 0, 0, -109426, -245752, 0, 0, 228755, 0, 0, 0, 0, 0, 16216, 9386, 0, 0, 0, 0, 0, 0, 0, -2043, 0]
  vr_num := [0, 0, 467414, 135140, 0, 0, 613087, 0, 0, 0, 271157, 0, 0, 0, 0, 231362, 61558, 0, 0, 137110, 0, 0, 0, 0, 0, 17891, 19845, 0, 0, 0, 0, 0, 0, 0, 8158, 0]
  ar_num := [0, 0, 0, 0, 0, 193444, 0, 0, 0, 0, 0, 119853, 0, 0, 0, 0, 0, -21211, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 967224, 0, 0, 0, 0, 0, 721070, 0, 0, 0, 0, 0, -869665, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 69334, -20046, 0, -193444, 153570, 0, 0, 0, -162525, -119853, 0, 0, 0, -109426, -245752, 21211, 0, 228755, 0, 0, 0, 0, 0, 16216, 9386, 0, 0, 0, 0, 0, 0, 0, -2043, 0]
  v_eff_num := [0, 0, 467414, 135140, 0, -967224, 613087, 0, 0, 0, 271157, -721070, 0, 0, 0, 231362, 61558, 869665, 0, 137110, 0, 0, 0, 0, 0, 17891, 19845, 0, 0, 0, 0, 0, 0, 0, 8158, 0]
  PKr := [857, -337, 1367, -2096, 620, -2528, 653, 53, 4610, 529, 294, -8173, -1110, -3919, 15074, 8508, -8868, -13975, -4720, -4148, 61386, -69087, 44531, -36391, 29384, -38572, 50879, -62722, 104341, -108687, 81173, -134967, 185067, -129000, 79511, -71434, 33393]
  QKr := [884, -789, 654, -1203, 163, -1192, 1169, 684, 2803, -1343, -2402, -5121, 4335, -786, 9459, 6891, -24752, -10363, 36466, -18738, 20563, -35616, 26082, -13989, 18163, -37243, 42672, -26163, 54632, -105470, 80036, -46043, 82555, -90839, 34435]
  PG := [(148, 426), (77, 87), (9, -154), (-63, -101), (-38, 79), (73, 127), (236, 22), (-98, -113), (821, 504), (1510, 401), (176, -248), (-540, -271), (-144, 69), (352, 269), (684, -359), (14237, -1121), (2485, -1375), (21408, 36926), (-2556, 17485), (41, 3257), (1983, -8667), (3813, -6050), (1620, 9800), (-12110, -22081), (-16710, 16581), (-1353, 6495), (8245, -8910), (537, -12078), (18778, 33104), (-38875, -25330), (-3584, -3797), (-273, 7901), (8383, 12140), (16328, -8457), (-54639, 14371), (65074, -66647)]
  QG := [(-9, -73), (-5, -77), (1, -41), (9, -15), (11, -23), (-9, -37), (-47, -59), (-16, -39), (-128, -145), (-319, -254), (-269, -232), (-122, -161), (-93, -142), (-140, -156), (-279, -100), (-2605, -457), (-2520, -663), (-4201, -7604), (-1293, -9348), (337, -8282), (407, -4742), (-1217, -2856), (-2274, -3851), (-2008, -1088), (1454, -4092), (1342, -4334), (-383, -2513), (-1939, -608), (-3582, -7832), (1505, -1174), (594, -2170), (-182, -3771), (-1629, -7878), (-3685, -7566), (8177, -12924)]
  psd := none
}

theorem leaf_31_ok : checkLeaf NUM_target DEN_target leaf_31 = true := by decide

def leaf_32 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 697649
  M_base_num := 8441
  delta_M_num := 1086
  wp_num := [0, 0, 0, 0, 0, 498300, 0, 0, 0, 0, 0, 284691, 0, 0, 0, 0, 0, 259280, 0, 0, 0, 0, 0, 23894, 0, 0, 0, 0, 0, 15975, 0, 0, 0, 0, 0, 1461]
  wm_num := [0, 467101, 0, 27321, 0, 0, 371707, 0, 0, 0, 159057, 0, 0, 40079, 148941, 0, 0, 0, 189873, 0, 0, 0, 0, 0, 0, 0, 9105, 12790, 0, 0, 0, 0, 6027, 0, 0, 0]
  ur_num := [0, 480275, 0, -8017, 0, 0, 175845, 0, 0, 0, -189500, 0, 0, 11762, 14616, 0, 0, 0, 226938, 0, 0, 0, 0, 0, 0, 0, 7785, -6215, 0, 0, 0, 0, -1866, 0, 0, 0]
  vr_num := [0, 801290, 0, 54049, 0, 0, 722087, 0, 0, 0, 255511, 0, 0, 79290, 297523, 0, 0, 0, 304422, 0, 0, 0, 0, 0, 0, 0, 16460, 24813, 0, 0, 0, 0, 11905, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 199320, 0, 0, 0, 0, 0, -227753, 0, 0, 0, 0, 0, 803294, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 996600, 0, 0, 0, 0, 0, 569382, 0, 0, 0, 0, 0, -91545, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 480275, 0, -8017, 0, -199320, 175845, 0, 0, 0, -189500, 227753, 0, 11762, 14616, 0, 0, -803294, 226938, 0, 0, 0, 0, 0, 0, 0, 7785, -6215, 0, 0, 0, 0, -1866, 0, 0, 0]
  v_eff_num := [0, 801290, 0, 54049, 0, -996600, 722087, 0, 0, 0, 255511, -569382, 0, 79290, 297523, 0, 0, 91545, 304422, 0, 0, 0, 0, 0, 0, 0, 16460, 24813, 0, 0, 0, 0, 11905, 0, 0, 0]
  PKr := [380, 625, 991, -314, -1126, -2785, 48, 1443, 2479, 1414, 732, -4411, -2441, -3189, 2998, 8103, 15647, -31001, 4297, -6062, 20276, -5423, 11868, -27982, 28280, -39305, 22817, -3120, 50093, -66342, 20168, -24142, 28054, 13171, 12209, -65082, 38453]
  QKr := [-83, -55, -130, 267, 67, 466, -640, 46, -432, 388, -204, 788, -81, 496, -1574, -405, -2197, 9490, -8791, 6839, -13378, 16331, -11274, 8040, -10856, 16939, -15058, 7467, -17043, 33157, -25894, 14424, -21190, 22287, -8352]
  PG := [(550, -115), (27, -139), (-243, -42), (4, 67), (359, 175), (1447, -297), (444, -1145), (-884, -24), (-334, 545), (1069, 446), (1350, -639), (-581, -1016), (-1344, 732), (115, 1371), (10481, -14645), (15387, 28884), (2326, 3152), (-989, -13923), (20923, -7159), (1207, 11595), (-1577, 12712), (-18147, -4656), (1325, 6478), (11358, -4861), (-2357, -6886), (-12228, 8807), (17962, -10800), (-27018, 22112), (2950, 5333), (2920, -4615), (-1195, 10189), (18466, -47979), (-8006, 61340), (-34765, -56994)]
  QG := [(-132, -90), (-236, 4), (23, 100), (51, -105), (-157, -90), (-383, -201), (-847, 30), (-226, 520), (341, -222), (-516, -478), (-702, 166), (-358, 314), (10, 390), (331, -168), (-5367, 464), (-2394, -4399), (-1780, -12963), (-7160, -183), (-1556, 1169), (-6457, -7971), (-4875, -889), (3024, -394), (-516, -4150), (-6329, -1453), (-6521, 3392), (-137, 128), (-7302, -6419), (-2840, 5030), (10796, -5187), (-11049, -10242), (-2183, 9734), (-6985, -2349), (-18513, -4052)]
  psd := none
}

theorem leaf_32_ok : checkLeaf NUM_target DEN_target leaf_32 = true := by decide

def leaf_33 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨21, 20, 29, 5, 12, 13⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 526404
  M_base_num := 8352
  delta_M_num := 1859
  wp_num := [0, 0, 0, 0, 0, 415550, 0, 0, 0, 0, 0, 264016, 0, 0, 0, 0, 0, 75990, 0, 0, 0, 0, 0, 21092, 0, 0, 0, 0, 0, 0, 1771, 0, 0, 0, 0, 0]
  wm_num := [0, 264497, 135310, 0, 0, 0, 278822, 0, 0, 0, 188535, 0, 0, 0, 122706, 0, 0, 0, 0, 0, 43371, 0, 0, 0, 0, 0, 7607, 0, 0, 0, 0, 0, 0, 0, 380, 0]
  ur_num := [0, 271957, 14919, 0, 0, 0, 187864, 0, 0, 0, -91620, 0, 0, 0, 146191, 0, 0, 0, 0, 0, 36611, 0, 0, 0, 0, 0, -746, 0, 0, 0, 0, 0, 0, 0, 185, 0]
  vr_num := [0, 453733, 270133, 0, 0, 0, 525045, 0, 0, 0, 365769, 0, 0, 0, 197116, 0, 0, 0, 0, 0, 78612, 0, 0, 0, 0, 0, 15195, 0, 0, 0, 0, 0, 0, 0, 737, 0]
  ar_num := [0, 0, 0, 0, 0, 1680201, 0, 0, 0, 0, 0, -1004261, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 200276, 0, 0, 0, 0, 0, -227251, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 271957, 14919, 0, 0, -1680201, 187864, 0, 0, 0, -91620, 1004261, 0, 0, 146191, 0, 0, 0, 0, 0, 36611, 0, 0, 0, 0, 0, -746, 0, 0, 0, 0, 0, 0, 0, 185, 0]
  v_eff_num := [0, 453733, 270133, 0, 0, -200276, 525045, 0, 0, 0, 365769, 227251, 0, 0, 197116, 0, 0, 0, 0, 0, 78612, 0, 0, 0, 0, 0, 15195, 0, 0, 0, 0, 0, 0, 0, 737, 0]
  PKr := [-113, -170, -293, -364, 83, 388, 1003, 1479, -312, -1512, -4111, 58, 1211, 8080, -234, 410, -13490, 1189, -2980, 20150, -3891, 5203, -30873, 29868, -30292, 19249, -1223, 45511, -71233, 31830, -38912, 47881, 743, 8617, -55203, 33699]
  QKr := [40, 24, 58, 45, -114, -69, -250, -190, 466, 261, 1056, -1421, 120, -2287, 2564, -939, 4391, -4522, 2353, -7231, 7628, -4166, 10969, -19636, 21709, -15984, 7566, -19695, 37944, -23974, 8396, -23930, 30624, -11991]
  PG := [(14, -36), (-7, -2), (-15, 16), (4, 1), (16, -1), (13, 0), (0, -17), (-19, 8), (461, -586), (-107, -78), (-365, 204), (58, 49), (286, 75), (244, 84), (913, -4649), (-1210, -64), (-1804, 2362), (633, 189), (1983, -482), (1267, -291), (-944, -14438), (-4321, 1505), (-3858, 9505), (-32057, -38885), (13377, -9049), (9475, 23665), (-10409, -4804), (5381, -12736), (22396, -30074), (48512, 47831), (3376, 15110), (-16712, -7466), (2471, -2321), (838, -26989), (41830, 64150), (-83726, -12545)]
  QG := [(-6, 8), (-4, 10), (4, 3), (0, 1), (-2, 5), (-3, 2), (-8, 9), (1, 11), (-156, 113), (-136, 171), (50, 80), (-15, 19), (-65, 78), (-57, 23), (-712, 1122), (-276, 1422), (581, 270), (-69, 159), (-222, 645), (-285, 268), (-1490, 4297), (501, 4748), (2119, 167), (5410, 12775), (4968, 15252), (845, 1895), (1420, 7136), (6171, 8900), (-3668, 10779), (-9721, 4519), (-6665, -4124), (-7570, 4236), (527, 9205), (-8056, 13142), (-21413, 3146)]
  psd := none
}

theorem leaf_33_ok : checkLeaf NUM_target DEN_target leaf_33 = true := by decide

def leaf_34 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 2644843
  M_base_num := 8473
  delta_M_num := 1768
  wp_num := [0, 0, 0, 0, 0, 380558, 0, 0, 0, 0, 0, 432042, 0, 0, 0, 0, 0, 125885, 0, 0, 0, 0, 0, 60117, 0, 0, 0, 0, 0, 24841, 0, 0, 0, 0, 0, 1857]
  wm_num := [1347990, 92467, 0, 0, 0, 0, 252523, 0, 0, 0, 310277, 0, 0, 47917, 157719, 0, 0, 0, 0, 0, 75727, 15803, 0, 0, 0, 0, 17349, 21220, 0, 0, 0, 0, 8429, 0, 0, 0]
  ur_num := [2312418, 95074, 0, 0, 0, 0, 74106, 0, 0, 0, -319028, 0, 0, 49268, 76645, 0, 0, 0, 0, 0, 112738, 10647, 0, 0, 0, 0, 5091, -18145, 0, 0, 0, 0, 827, 0, 0, 0]
  vr_num := [1386010, 158622, 0, 0, 0, 0, 499579, 0, 0, 0, 532265, 0, 0, 82199, 305983, 0, 0, 0, 0, 0, 101078, 29757, 0, 0, 0, 0, 34322, 38365, 0, 0, 0, 0, 16837, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 152223, 0, 0, 0, 0, 0, -1097410, 0, 0, 0, 0, 0, 8682, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 761118, 0, 0, 0, 0, 0, 148107, 0, 0, 0, 0, 0, 355951, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2312418, 95074, 0, 0, 0, -152223, 74106, 0, 0, 0, -319028, 1097410, 0, 49268, 76645, 0, 0, -8682, 0, 0, 112738, 10647, 0, 0, 0, 0, 5091, -18145, 0, 0, 0, 0, 827, 0, 0, 0]
  v_eff_num := [1386010, 158622, 0, 0, 0, -761118, 499579, 0, 0, 0, 532265, -148107, 0, 82199, 305983, 0, 0, -355951, 0, 0, 101078, 29757, 0, 0, 0, 0, 34322, 38365, 0, 0, 0, 0, 16837, 0, 0, 0]
  PKr := [312, 661, 1081, 51, -1295, -3199, -1047, 2111, 3674, 2740, -395, -6540, -4477, 18, 7721, 6155, 2002, -9882, -7875, -3784, 11886, 11462, 1687, -22217, 9209, -6854, -2806, 9409, 22161, -15253, -11640, -12217, -3083, 27318, 61561, -126363, 59567]
  QKr := []
  PG := [(80, -13), (234, 67), (170, -278), (43, -4), (246, 37), (493, 47), (907, 324), (1255, -367), (538, -444), (608, 542), (1344, 414), (1422, 129), (1473, -862), (2113, -1081), (-597, -2154), (-829, 645), (-2552, -2865), (-2230, 3222), (1005, -2386), (-632, -723), (-1515, -5342), (-5672, -4810), (10197, -14451), (-10697, -5518), (15204, -12765), (1989, -15629), (10574, -12487), (13173, -4828), (9087, -11121), (5574, 5524), (20712, 6318), (-4270, -1996), (21290, 6868), (2763, 5938)]
  QG := [(239, -270), (-170, -372), (-186, 25), (185, 6), (153, -314), (752, -653), (294, -1680), (-883, -842), (138, 324), (1203, -675), (341, -1697), (-606, -1505), (-1140, -3522), (-3345, -740), (129, 1081), (-3684, 3015), (1067, 4400), (537, -603), (-1227, -3976), (-6136, -976), (-2011, 5967), (-12733, -14252), (-8986, 3175), (828, -7462), (-10878, -13598), (-13014, -555), (4381, -10187), (-12517, -4043), (-1337, 7150), (8074, -6903), (-8613, -8760), (-5434, -3134), (7309, -28214)]
  psd := none
}

theorem leaf_34_ok : checkLeaf NUM_target DEN_target leaf_34 = true := by decide

def leaf_35 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 1128692
  M_base_num := 8640
  delta_M_num := 26
  wp_num := [0, 0, 0, 0, 0, 371784, 0, 0, 0, 0, 0, 251743, 0, 0, 0, 0, 0, 152927, 0, 0, 0, 0, 0, 53220, 0, 0, 0, 0, 0, 4247, 0, 0, 0, 0, 0, 474]
  wm_num := [309208, 372809, 0, 0, 0, 0, 251432, 0, 0, 0, 190902, 0, 0, 0, 15637, 149600, 0, 0, 0, 0, 81750, 0, 0, 0, 0, 26003, 0, 0, 0, 0, 0, 0, 0, 1393, 0, 0]
  ur_num := [530433, 383324, 0, 0, 0, 0, 122186, 0, 0, 0, -196286, 0, 0, 0, -7599, -153819, 0, 0, 0, 0, 84055, 0, 0, 0, 0, 38533, 0, 0, 0, 0, 0, 0, 0, -408, 0, 0]
  vr_num := [317929, 639537, 0, 0, 0, 0, 487792, 0, 0, 0, 327483, 0, 0, 0, 30336, 256632, 0, 0, 0, 0, 140237, 0, 0, 0, 0, 34924, 0, 0, 0, 0, 0, 0, 0, 2754, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 148713, 0, 0, 0, 0, 0, -737262, 0, 0, 0, 0, 0, -432416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 743569, 0, 0, 0, 0, 0, -6862, 0, 0, 0, 0, 0, 10547, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [530433, 383324, 0, 0, 0, -148713, 122186, 0, 0, 0, -196286, 737262, 0, 0, -7599, -153819, 0, 432416, 0, 0, 84055, 0, 0, 0, 0, 38533, 0, 0, 0, 0, 0, 0, 0, -408, 0, 0]
  v_eff_num := [317929, 639537, 0, 0, 0, -743569, 487792, 0, 0, 0, 327483, 6862, 0, 0, 30336, 256632, 0, -10547, 0, 0, 140237, 0, 0, 0, 0, 34924, 0, 0, 0, 0, 0, 0, 0, 2754, 0, 0]
  PKr := [14894, 31062, 15334, -2145, -54666, -121236, -70604, 3583, 215800, 476300, -33931, -664365, -406910, -240359, 1098852, 472301, 478141, -1752259, -385765, 432666, 84612, 1337735, 84744, -1375563, 877176, -1809772, 219126, 609241, 3288772, -2586611, 61158, -2385352, -369589, 4724844, 1223618, -6638618, 3182425]
  QKr := [-337, -82, 142, -130, 1334, 416, -504, 430, -5168, -1689, 9044, 66, 37, 5302, -34648, 47795, -64145, 109910, -129449, 118590, -90762, 18227, 55293, -88900, 88513, -33102, -32535, 79213, -187656, 324715, -411452, 486619, -475941, 282622, -71973]
  PG := [(7756, -9957), (-5000, -653), (-6210, -4832), (8344, -3357), (8265, 2510), (-5454, -2637), (-3911, -6950), (7100, 7410), (-75606, -214723), (-65618, 67371), (-143056, 40696), (31160, -159230), (120717, -96664), (-117256, -688484), (-399640, 140996), (-270468, -24386), (-1349934, -1265282), (410042, 608129), (139826, 486486), (-1490020, -1621362), (337368, -1879171), (823641, 1280400), (-3391007, -402085), (1735382, -1434728), (-266293, 951274), (-1763264, -1027530), (157414, -919433), (1669225, -197659), (-3233126, 3707808), (271112, -3125433), (4928948, 1334360), (-2190147, 2881173), (-4396104, -5202337), (5336073, 394476), (-6473874, -748044)]
  QG := [(-3950, 1211), (-3055, 906), (1084, -253), (-2035, -528), (-3424, -404), (-410, -1173), (168, 1683), (-38, 561), (-22594, 71235), (-18350, 57678), (7776, -16800), (-29890, 26374), (-42095, 48262), (-157064, 195341), (-78359, 169251), (47690, -45953), (132793, 600034), (56034, 570264), (-524129, -219358), (-344452, 379232), (117676, 581984), (-470376, -154116), (346916, 812365), (-52273, 667149), (-1050893, -32152), (146151, 672032), (208382, 265781), (-1430325, 501584), (650318, -287145), (688057, -486140), (-1396777, 464866), (382283, -268244), (34445, 751742), (-1875590, 1016080)]
  psd := none
}

theorem leaf_35_ok : checkLeaf NUM_target DEN_target leaf_35 = true := by decide

def leaf_36 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-21, -20, 29, 0, -1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 1000000
  D_pqG := 1000000
  w0_num := 682998
  M_base_num := 8581
  delta_M_num := 107
  wp_num := [0, 0, 0, 0, 0, 375286, 0, 0, 0, 0, 0, 262999, 0, 0, 0, 0, 0, 235031, 0, 0, 0, 0, 0, 42032, 0, 0, 0, 0, 0, 4068, 0, 0, 0, 0, 0, 1593]
  wm_num := [0, 460582, 0, 0, 0, 0, 253628, 0, 0, 0, 198141, 0, 0, 0, 0, 202968, 0, 0, 0, 121580, 0, 0, 0, 0, 0, 23146, 0, 0, 0, 0, 0, 0, 0, 0, 2427, 0]
  ur_num := [0, 507450, 0, 0, 0, 0, 76864, 0, 0, 0, -236064, 0, 0, 0, 0, -272609, 0, 0, 0, 235100, 0, 0, 0, 0, 0, 27576, 0, 0, 0, 0, 0, 0, 0, 0, -712, 0]
  vr_num := [0, 767472, 0, 0, 0, 0, 501282, 0, 0, 0, 318295, 0, 0, 0, 0, 300778, 0, 0, 0, 61629, 0, 0, 0, 0, 0, 37182, 0, 0, 0, 0, 0, 0, 0, 0, 4800, 0]
  ar_num := [0, 0, 0, 0, 0, 150115, 0, 0, 0, 0, 0, -525998, 0, 0, 0, 0, 0, -201456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 750573, 0, 0, 0, 0, 0, 225428, 0, 0, 0, 0, 0, -470063, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 507450, 0, 0, 0, -150115, 76864, 0, 0, 0, -236064, 525998, 0, 0, 0, -272609, 0, 201456, 0, 235100, 0, 0, 0, 0, 0, 27576, 0, 0, 0, 0, 0, 0, 0, 0, -712, 0]
  v_eff_num := [0, 767472, 0, 0, 0, -750573, 501282, 0, 0, 0, 318295, -225428, 0, 0, 0, 300778, 0, 470063, 0, 61629, 0, 0, 0, 0, 0, 37182, 0, 0, 0, 0, 0, 0, 0, 0, 4800, 0]
  PKr := [5289, 1790, 2396, -1473, -6876, -13515, -5756, 1999, 23648, 43434, -7906, -62410, -30685, -33292, 56509, 191475, -45674, -241661, 19204, 103218, -24893, 107234, 34637, -195590, 145552, -230117, 88661, 80955, 284081, -330282, 52886, -282685, 192204, 280694, 65190, -562675, 301214]
  QKr := [410, -613, 900, -1152, 680, -1142, 969, -481, 1744, 646, -3542, 1015, -698, -2315, 9321, 52, -12955, 4988, 5295, -6702, 5070, 5711, -12861, 2726, 19138, -55654, 89806, -102790, 120731, -144231, 147904, -148942, 140163, -86389, 23335]
  PG := [(1683, -1608), (125, -484), (-851, 271), (134, -234), (1234, -535), (460, -330), (-749, 29), (-477, 682), (-147, 184), (778, -22789), (-2363, -4413), (-4466, 8102), (-1399, -2401), (4875, -12117), (1513, -4643), (-75662, -87003), (-22778, -1192), (70579, -190892), (-28546, -63762), (109763, -29213), (16812, -73962), (1323, -94417), (74245, -40052), (-201335, 3445), (144437, 37254), (29649, 29311), (-156035, -18662), (-138000, -89058), (189922, -196505), (-72108, 338161), (-79344, 98847), (116620, -43161), (43227, 39174), (-156660, -449747), (416154, 363951), (-759638, -367939)]
  QG := [(-465, 77), (-527, 136), (0, -92), (-118, -206), (-307, 64), (-189, 9), (-232, 76), (-12, 28), (27, -238), (-2810, 3796), (-2755, 4692), (-765, -766), (-2160, -538), (-1549, 2586), (-1487, 1165), (59, 25536), (4053, 27142), (-43490, 30212), (-50904, 48098), (-38935, -6943), (-67828, -17856), (-16561, 28223), (-12240, -8182), (-19101, 49649), (663, 37392), (-72857, -27525), (-29942, 47977), (41811, 15181), (-95532, 23112), (-1937, 32041), (54011, -71445), (-81264, 6469), (18898, 37019), (-52175, 39574), (-169106, 25285)]
  psd := none
}

theorem leaf_36_ok : checkLeaf NUM_target DEN_target leaf_36 = true := by decide

def leaf_37 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, -1, 1, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 670910
  M_base_num := 8497
  delta_M_num := 1525
  wp_num := [0, 0, 0, 0, 0, 356053, 0, 0, 0, 0, 0, 323481, 0, 0, 0, 0, 0, 496112, 0, 0, 0, 0, 0, 37311, 0, 0, 0, 0, 0, 4522, 0, 0, 0, 0, 0, 2196]
  wm_num := [0, 451424, 0, 0, 0, 0, 230755, 0, 0, 0, 248891, 0, 0, 0, 0, 283731, 0, 0, 314252, 0, 0, 0, 0, 0, 0, 22593, 0, 0, 0, 0, 0, 0, 0, 0, 3216, 0]
  ur_num := [0, 537825, 0, 0, 0, 0, 22645, 0, 0, 0, -368832, 0, 0, 0, 0, -501089, 0, 0, 575828, 0, 0, 0, 0, 0, 0, 15222, 0, 0, 0, 0, 0, 0, 0, 0, -6238, 0]
  vr_num := [0, 725174, 0, 0, 0, 0, 460953, 0, 0, 0, 334290, 0, 0, 0, 0, 264869, 0, 0, -250209, 0, 0, 0, 0, 0, 0, 42543, 0, 0, 0, 0, 0, 0, 0, 0, 1563, 0]
  ar_num := [0, 0, 0, 0, 0, 449188, 0, 0, 0, 0, 0, -646962, 0, 0, 0, 0, 0, 396890, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 712106, 0, 0, 0, 0, 0, 277270, 0, 0, 0, 0, 0, -992225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 537825, 0, 0, 0, -449188, 22645, 0, 0, 0, -368832, 646962, 0, 0, 0, -501089, 0, -396890, 575828, 0, 0, 0, 0, 0, 0, 15222, 0, 0, 0, 0, 0, 0, 0, 0, -6238, 0]
  v_eff_num := [0, 725174, 0, 0, 0, -712106, 460953, 0, 0, 0, 334290, -277270, 0, 0, 0, 264869, 0, 992225, -250209, 0, 0, 0, 0, 0, 0, 42543, 0, 0, 0, 0, 0, 0, 0, 0, 1563, 0]
  PKr := [613, 178, 127, -269, -670, -1405, -212, 460, 2284, 3607, -1058, -6024, -2487, -1872, 3511, 12785, 22236, -60524, 12857, 21872, 613, -5221, 18890, -44866, 35105, -26130, 18288, -7954, 39985, -51084, 17332, -20782, 14486, 22881, 11080, -62897, 35841]
  QKr := [-11, 126, -198, 134, -75, 0, -145, 295, -141, 205, 167, -970, 174, 1085, -1157, 745, 968, 2308, -18460, 30665, -18367, -2256, 4550, 7873, -16966, 19024, -20301, 17183, -4542, 220, -18880, 35862, -27132, 8657, -616]
  PG := [(-208, 234), (6, 73), (99, -61), (-9, -43), (-116, 59), (-69, 70), (56, 28), (91, -92), (67, -77), (1687, 1310), (455, -61), (-424, -639), (-120, 94), (500, 689), (355, 302), (58, -367), (15694, -26385), (9095, 43375), (1934, 14308), (-9752, 9440), (5453, -4794), (9423, 4998), (-5361, 10820), (10866, -14525), (-20523, 11100), (3552, -5897), (8993, -3849), (5113, -9257), (-1371, 15685), (-26581, -21798), (1241, 7378), (-6599, 11757), (1288, 830), (32721, 1585), (-54228, 14580), (57254, -65071)]
  QG := [(59, -22), (59, -43), (2, -10), (21, 13), (37, -21), (32, -17), (46, -37), (7, -26), (-4, 16), (-165, -416), (-314, -410), (-37, -13), (63, -192), (-200, -253), (-101, -186), (-240, -305), (-5540, 3010), (-2052, -5038), (-115, -11309), (1076, -5326), (4650, -4100), (-2287, -5725), (-991, -736), (-3888, -6693), (-2840, -5495), (4975, -4261), (-4055, -6706), (-5608, -161), (4166, -9173), (-1237, -786), (3895, 3818), (2907, -9566), (-4354, -2482), (-2037, -7884), (3974, -17069)]
  psd := none
}

theorem leaf_37_ok : checkLeaf NUM_target DEN_target leaf_37 = true := by decide

def leaf_38 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨5, 12, 13, 0, 1, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 755809
  M_base_num := 8477
  delta_M_num := 1495
  wp_num := [0, 0, 0, 0, 0, 427401, 0, 0, 0, 0, 0, 353184, 0, 0, 0, 0, 0, 216076, 0, 0, 0, 0, 0, 30005, 0, 0, 0, 0, 0, 21391, 0, 0, 0, 0, 0, 1920]
  wm_num := [0, 510569, 0, 0, 0, 0, 293468, 0, 0, 0, 247767, 0, 0, 0, 189764, 0, 0, 0, 130747, 0, 0, 23486, 0, 0, 0, 0, 0, 11659, 15124, 0, 0, 0, 0, 4940, 0, 0]
  ur_num := [0, 524969, 0, 0, 0, 0, 86121, 0, 0, 0, -367166, 0, 0, 0, 18623, 0, 0, 0, 236289, 0, 0, 31544, 0, 0, 0, 0, 0, -4234, -22412, 0, 0, 0, 0, -9302, 0, 0]
  vr_num := [0, 875858, 0, 0, 0, 0, 580583, 0, 0, 0, 332780, 0, 0, 0, 379070, 0, 0, 0, 111986, 0, 0, 34803, 0, 0, 0, 0, 0, 22905, 20313, 0, 0, 0, 0, 3328, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 281986, 0, 0, 0, 0, 0, -706369, 0, 0, 0, 0, 0, 610975, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 854802, 0, 0, 0, 0, 0, 302730, 0, 0, 0, 0, 0, -14902, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 524969, 0, 0, 0, -281986, 86121, 0, 0, 0, -367166, 706369, 0, 0, 18623, 0, 0, -610975, 236289, 0, 0, 31544, 0, 0, 0, 0, 0, -4234, -22412, 0, 0, 0, 0, -9302, 0, 0]
  v_eff_num := [0, 875858, 0, 0, 0, -854802, 580583, 0, 0, 0, 332780, -302730, 0, 0, 379070, 0, 0, 14902, 111986, 0, 0, 34803, 0, 0, 0, 0, 0, 22905, 20313, 0, 0, 0, 0, 3328, 0, 0]
  PKr := [524, 856, 33, -400, -1463, -2666, 2081, 1325, 1857, 1380, -980, -5414, -1501, 203, 4253, 6196, 10493, -27555, 2120, -3553, 23100, -3779, 4960, -29875, 34086, -40878, 22696, -20, 45249, -63688, 20512, -27920, 30312, 17023, 6322, -60929, 36672]
  QKr := [-86, -36, 77, 29, 203, 97, -570, 419, -690, 754, -470, 902, -397, -131, -615, -146, -801, 5462, -6601, 6718, -11588, 13313, -10054, 9761, -13288, 17469, -16806, 12583, -18137, 27436, -22678, 15891, -19413, 17335, -6029]
  PG := [(466, 94), (155, -149), (-57, -156), (62, 79), (261, 289), (1700, -211), (996, -1594), (-722, -808), (-295, 256), (1390, 691), (1867, -351), (39, -1150), (-1714, -2041), (-1487, 1070), (91, 1874), (-5695, -11144), (19798, 11702), (7902, -2820), (-1284, -11194), (12978, -18425), (4472, 8401), (5812, 10554), (-26700, -12053), (15693, 2936), (5288, -4088), (-17571, -2017), (-10710, -1390), (6501, -24723), (-2421, 26169), (16983, 2313), (4680, 3486), (-2864, 5803), (-10674, -56376), (36535, 49438), (-63440, -28564)]
  QG := [(-58, -105), (-148, -90), (-17, 38), (53, -79), (-63, -121), (-330, -294), (-865, -143), (-381, 356), (219, -226), (-433, -579), (-609, -178), (-423, -74), (-529, 654), (255, 720), (153, -638), (-1913, 2793), (-926, -2142), (-5917, -8105), (-4012, 2529), (-690, 223), (-7454, -2788), (-735, -1019), (1700, 790), (-1725, 2895), (-5804, -1195), (-4654, 5102), (2300, 1658), (-8556, -2366), (321, 4147), (5483, -10958), (-11920, -4965), (8331, 5649), (-2820, 3072), (-15875, 7548)]
  psd := none
}

theorem leaf_38_ok : checkLeaf NUM_target DEN_target leaf_38 = true := by decide

def leaf_39 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨-1, 0, 1, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 671612
  M_base_num := 8510
  delta_M_num := 1928
  wp_num := [0, 0, 0, 0, 0, 328962, 0, 0, 0, 0, 0, 438853, 0, 0, 0, 0, 0, 76532, 0, 0, 0, 0, 0, 3131, 2457, 0, 0, 0, 0, 0, 0, 0, 839, 0, 0, 0]
  wm_num := [0, 426016, 30657, 0, 0, 0, 183734, 0, 0, 0, 334750, 0, 0, 100540, 70840, 0, 0, 0, 0, 37656, 0, 0, 0, 0, 0, 0, 0, 0, 1859, 0, 0, 0, 0, 0, 0, 272]
  ur_num := [0, 507555, 10182, 0, 0, 0, 18031, 0, 0, 0, -537746, 0, 0, 195053, 34425, 0, 0, 0, 0, 64596, 0, 0, 0, 0, 0, 0, 0, 0, -1589, 0, 0, 0, 0, 0, 0, -183]
  vr_num := [0, 684358, 60414, 0, 0, 0, 367024, 0, 0, 0, 398820, 0, 0, 48858, 137433, 0, 0, 0, 0, 38718, 0, 0, 0, 0, 0, 0, 0, 0, 3360, 0, 0, 0, 0, 0, 0, -512]
  ar_num := [0, 0, 0, 0, 0, 1180982, 0, 0, 0, 0, 0, -877706, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 657924, 0, 0, 0, 0, 0, -889962, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 507555, 10182, 0, 0, -1180982, 18031, 0, 0, 0, -537746, 877706, 0, 195053, 34425, 0, 0, 0, 0, 64596, 0, 0, 0, 0, 0, 0, 0, 0, -1589, 0, 0, 0, 0, 0, 0, -183]
  v_eff_num := [0, 684358, 60414, 0, 0, -657924, 367024, 0, 0, 0, 398820, 889962, 0, 48858, 137433, 0, 0, 0, 0, 38718, 0, 0, 0, 0, 0, 0, 0, 0, 3360, 0, 0, 0, 0, 0, 0, -512]
  PKr := [-79, -125, -210, -38, 53, 313, 573, 286, 64, -532, -1244, -1124, -195, 1217, 3323, 5203, -4161, -10468, -1109, 207, 14743, 11642, -10061, -36422, 41007, -28929, 15049, 5893, 26093, -43865, 8591, -25974, 37339, 12974, 3630, -56844, 34596]
  QKr := [18, 11, 27, -32, 1, -60, -60, 29, 11, 119, 135, 51, -122, -240, -464, -520, 1848, 1050, -1759, 131, -2681, 1205, 2243, 6069, -17047, 18651, -13744, 9537, -16711, 23894, -11798, 3903, -17105, 21394, -8098]
  PG := [(-4, 26), (7, 0), (7, -15), (-5, 1), (-9, 8), (-4, 5), (7, 8), (157, -117), (-39, -53), (-119, 41), (28, 30), (94, -1), (52, -20), (-3, -75), (-123, 21), (-91, 125), (-1702, -3140), (-639, 585), (419, 2155), (275, -516), (264, -1589), (1908, -7439), (-10272, -7030), (-3402, 7902), (-9573, -51737), (22218, -1794), (-4067, 22163), (-14068, -13170), (7983, -14008), (27075, -11482), (27143, 49803), (7395, 10370), (-7724, -5235), (-3795, 4135), (-4989, -38796), (47687, 61104), (-84071, -3106)]
  QG := [(3, -6), (1, -7), (-3, 0), (1, 0), (1, -4), (1, -3), (1, -8), (-51, 8), (-43, 36), (18, 15), (-5, -10), (-26, 13), (-19, 8), (-46, 34), (1, 54), (36, -8), (152, 944), (523, 897), (345, -250), (-76, 134), (284, 555), (-921, 1820), (1294, 5128), (3959, 2113), (-758, 14548), (-3848, 16467), (-1096, 1468), (-869, 8363), (4660, 12216), (-4626, 7775), (-6360, 3491), (-3200, -2823), (-8950, 4161), (1544, 8643), (-6018, 14905), (-21332, 6547)]
  psd := none
}

theorem leaf_39_ok : checkLeaf NUM_target DEN_target leaf_39 = true := by decide

def leaf_40 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 371813
  M_base_num := 8118
  delta_M_num := 2087
  wp_num := [0, 0, 0, 0, 0, 316451, 0, 0, 0, 0, 0, 669131, 0, 0, 0, 0, 0, 75436, 0, 0, 0, 0, 0, 6309, 0, 0, 0, 0, 0, 0, 0, 1381, 0, 0, 0, 0]
  wm_num := [0, 72644, 256382, 0, 0, 0, 97217, 0, 0, 317961, 15235, 0, 440802, 0, 0, 0, 0, 0, 29682, 21442, 0, 0, 0, 0, 0, 0, 0, 0, 2486, 0, 0, 0, 0, 0, 0, 320]
  ur_num := [0, 86547, 75238, 0, 0, 0, 9540, 0, 0, -427059, -29556, 0, 782843, 0, 0, 0, 0, 0, 43985, 22046, 0, 0, 0, 0, 0, 0, 0, 0, -4681, 0, 0, 0, 0, 0, 0, 639]
  vr_num := [0, 116695, 507213, 0, 0, 0, 194199, 0, 0, 471187, 7403, 0, -403349, 0, 0, 0, 0, 0, 39866, 36782, 0, 0, 0, 0, 0, 0, 0, 0, 1675, 0, 0, 0, 0, 0, 0, -31]
  ar_num := [0, 0, 0, 0, 0, 878930, 0, 0, 0, 0, 0, -46147, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 632903, 0, 0, 0, 0, 0, -1892027, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 86547, 75238, 0, 0, -878930, 9540, 0, 0, -427059, -29556, 46147, 782843, 0, 0, 0, 0, 0, 43985, 22046, 0, 0, 0, 0, 0, 0, 0, 0, -4681, 0, 0, 0, 0, 0, 0, 639]
  v_eff_num := [0, 116695, 507213, 0, 0, -632903, 194199, 0, 0, 471187, 7403, 1892027, -403349, 0, 0, 0, 0, 0, 39866, 36782, 0, 0, 0, 0, 0, 0, 0, 0, 1675, 0, 0, 0, 0, 0, 0, -31]
  PKr := [-84, -132, -236, -290, 11, 230, 721, 397, 389, -370, -927, -1787, -520, 394, 2904, 4598, 999, -9747, -1857, -5704, 7376, 13224, 30274, -77744, 36833, -15003, 28901, -8443, 16523, -36222, 13113, -18012, 27276, -3358, 32518, -72950, 38105]
  QKr := [49, 63, 95, 95, -105, -185, -346, -4, 29, 324, 447, 689, -244, -616, -1620, -1873, 1014, 6963, -664, -452, -6418, -6030, -11808, 54373, -28015, -8441, -18075, 19004, 2198, 19172, -15922, -9107, -21410, 48612, -22185]
  PG := [(34, -2), (-8, -5), (-19, -11), (-2, 2), (13, 10), (16, 7), (3, -6), (-272, 84), (47, 18), (165, 49), (34, -13), (-117, -50), (-147, -7), (-26, 41), (191, 7), (184, -73), (1156, 1881), (2207, 1466), (-217, -2214), (-612, -2105), (-300, 1119), (290, 2640), (1002, 1421), (41919, -23590), (-11754, 96849), (-19462, -27733), (8989, -22599), (28627, -3218), (14614, 32224), (-21340, 42266), (-78580, -19796), (-13948, -30941), (15758, -22383), (29534, 19783), (10292, 17489), (-77217, -10144), (71038, -52829)]
  QG := [(-10, -1), (-6, 0), (-1, 3), (1, 2), (-2, 0), (-6, 0), (-8, 2), (71, -11), (49, -12), (2, -20), (-13, -18), (9, -4), (45, -16), (57, -29), (11, -39), (-31, -18), (-269, -593), (-752, -1042), (-554, -384), (-328, 245), (-198, 67), (-320, -488), (-734, -791), (-13467, 4016), (-5082, -24228), (1104, -14375), (2467, -6403), (-5254, -2547), (-8921, -5439), (-9500, -15456), (8311, -8195), (5911, -4613), (1567, -1039), (-5890, -11308), (-7770, -16574), (17677, -17622)]
  psd := none
}

theorem leaf_40_ok : checkLeaf NUM_target DEN_target leaf_40 = true := by decide

def leaf_41 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨21, 20, 29, 0, 1, 1⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 565929
  M_base_num := 8471
  delta_M_num := 2696
  wp_num := [0, 0, 0, 0, 0, 451772, 0, 0, 0, 0, 0, 325425, 0, 0, 0, 0, 42868, 0, 0, 0, 0, 0, 0, 25505, 0, 0, 0, 0, 0, 7035, 0, 0, 0, 0, 0, 817]
  wm_num := [0, 330906, 87083, 0, 0, 0, 303240, 2497, 96178, 0, 0, 0, 268982, 0, 0, 0, 0, 0, 0, 0, 27550, 0, 0, 0, 0, 7902, 8572, 0, 0, 0, 0, 0, 3161, 0, 0, 0]
  ur_num := [0, 340239, 25555, 0, 0, 0, 361280, 2974, 79282, 0, 0, 0, 366751, 0, 0, 0, 0, 0, 0, 0, 40826, 0, 0, 0, 0, 14286, 12702, 0, 0, 0, 0, 0, 4950, 0, 0, 0]
  vr_num := [0, 567654, 172279, 0, 0, 0, 487129, 4011, 175114, 0, 0, 0, 393127, 0, 0, 0, 0, 0, 0, 0, 37003, 0, 0, 0, 0, 6757, 11513, 0, 0, 0, 0, 0, 3921, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, 387234, 0, 0, 0, 0, 0, 989802, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 903546, 0, 0, 0, 0, 0, -95558, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 340239, 25555, 0, 0, -387234, 361280, 2974, 79282, 0, 0, -989802, 366751, 0, 0, 0, 0, 0, 0, 0, 40826, 0, 0, 0, 0, 14286, 12702, 0, 0, 0, 0, 0, 4950, 0, 0, 0]
  v_eff_num := [0, 567654, 172279, 0, 0, -903546, 487129, 4011, 175114, 0, 0, 95558, 393127, 0, 0, 0, 0, 0, 0, 0, 37003, 0, 0, 0, 0, 6757, 11513, 0, 0, 0, 0, 0, 3921, 0, 0, 0]
  PKr := [256, 409, 654, -171, -632, -1700, -329, 186, 2532, 1800, -39, -4196, -1063, -1605, 3889, 1524, 4793, -1745, -8300, -4962, -85, 11559, 26733, -42118, 11005, -12985, 14397, -7116, 49837, -62198, 22006, -31134, 36891, 5222, 9141, -52752, 31907]
  QKr := [-60, -19, -84, 176, -10, 287, -318, 139, -561, 243, 129, 686, -711, 636, -1290, 1055, -1622, 1741, 1014, -1372, 815, -3231, -1990, 14675, -19790, 18768, -17086, 13685, -16002, 20659, -16485, 15887, -24408, 21762, -7436]
  PG := [(159, -168), (-189, 37), (-145, -150), (271, -20), (85, 185), (-107, -233), (526, -566), (-284, -20), (-811, -255), (642, -393), (761, 499), (-265, -401), (1553, -2221), (-1739, 1345), (-1310, -738), (3519, -507), (1038, 2072), (-2101, -2237), (817, -1418), (141, 4925), (15091, -12485), (-12929, 35077), (6269, -36987), (51802, 1767), (-14354, 45821), (-39912, -30182), (59067, -16896), (-45289, 67299), (-20320, -53015), (64153, 25126), (-61677, 59436), (-13899, -110840), (46041, 58068), (-35742, -33928)]
  QG := [(-114, 47), (-70, 70), (72, 55), (-47, -27), (-97, -24), (7, 69), (-344, 220), (-401, 365), (130, 302), (-82, 21), (-466, -49), (-136, 231), (-1131, 821), (-594, 815), (935, 325), (-858, -337), (-1488, 58), (230, 922), (-335, 1083), (14, -85), (-9700, 1765), (-1006, -12329), (4549, -9069), (-16634, -889), (-4284, -5671), (9276, -1707), (-22701, 5891), (3414, -7551), (17747, 521), (-24518, -506), (938, -8642), (-1739, 10092), (-24745, -8763)]
  psd := none
}

theorem leaf_41_ok : checkLeaf NUM_target DEN_target leaf_41 = true := by decide

def leaf_42 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨1, 0, 1, 0, 1, 1⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2129824
  M_base_num := 8638
  delta_M_num := 22
  wp_num := [0, 0, 0, 0, 0, 395468, 0, 0, 0, 0, 0, 318453, 0, 0, 0, 0, 0, 82316, 0, 0, 0, 0, 0, 41351, 0, 0, 0, 0, 0, 14309, 0, 0, 0, 0, 530, 1310]
  wm_num := [1092575, 0, 105549, 0, 0, 0, 159528, 119749, 73341, 0, 0, 0, 245579, 0, 0, 0, 33005, 0, 0, 0, 52601, 4215, 0, 0, 0, 0, 25914, 0, 0, 0, 0, 0, 6499, 0, 0, 0]
  ur_num := [1874265, 0, 10358, 0, 0, 0, 77524, 58193, 7197, 0, 0, 0, 168821, 0, 0, 0, -16039, 0, 0, 0, 54084, 414, 0, 0, 0, 0, 22159, 0, 0, 0, 0, 0, -1907, 0, 0, 0]
  vr_num := [1123391, 0, 210842, 0, 0, 0, 309494, 232319, 146504, 0, 0, 0, 461057, 0, 0, 0, 64030, 0, 0, 0, 90234, 8418, 0, 0, 0, 0, 46852, 0, 0, 0, 0, 0, 12857, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -316375, 0, 0, 0, 0, 0, 636906, 0, 0, 0, 0, 0, 5677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 790938, 0, 0, 0, 0, 0, 636906, 0, 0, 0, 0, 0, 232757, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1874265, 0, 10358, 0, 0, 316375, 77524, 58193, 7197, 0, 0, -636906, 168821, 0, 0, 0, -16039, -5677, 0, 0, 54084, 414, 0, 0, 0, 0, 22159, 0, 0, 0, 0, 0, -1907, 0, 0, 0]
  v_eff_num := [1123391, 0, 210842, 0, 0, -790938, 309494, 232319, 146504, 0, 0, -636906, 461057, 0, 0, 0, 64030, -232757, 0, 0, 90234, 8418, 0, 0, 0, 0, 46852, 0, 0, 0, 0, 0, 12857, 0, 0, 0]
  PKr := [25954, 68067, 119740, 45132, -69066, -244409, -167910, -966, 334052, 281186, 94161, -409622, -378348, -192184, 403119, 441773, 333270, -412783, -266054, -639650, -321219, 793753, 2205725, -1481989, -852635, -981089, 68110, 1553752, 1772628, -1552199, -847539, -1301994, -112839, 1902149, 6074090, -11195166, 5047381]
  QKr := []
  PG := [(45746, 2837), (13426, 22806), (30365, -1126), (-11969, 27052), (7489, 14245), (14935, 18194), (152055, -88990), (65240, 45588), (76163, -58806), (-5382, 131357), (73821, 18061), (97023, 16201), (276004, -183111), (120272, 124571), (143028, -53990), (-772144, 402110), (98291, -357281), (-385966, 302078), (192729, -419178), (-466068, 42154), (1243462, -749434), (-1097101, 3032861), (-299222, -1064875), (-1104035, 2644939), (217961, -1800121), (290611, 422429), (654205, 22505), (-2553307, -690672), (1002604, -2023210), (-2037787, -42743), (2651984, -3395683), (-9034, 273202), (4632538, -3926253), (2579264, 2875501)]
  QG := [(25774, -22600), (-9171, -26569), (-9595, 8608), (21677, 15945), (22623, -15634), (-1363, -19493), (14535, -125257), (-91843, -28680), (20426, 66526), (116966, -17037), (13488, -113120), (-50517, -46518), (2549, -200599), (-109841, 2489), (128509, 71502), (-194336, 356851), (328526, 143047), (11605, -287366), (-456691, 803), (-65108, 597023), (841102, -1044356), (-373257, 1225432), (1307512, 486189), (347455, -476384), (-801728, -234568), (106468, 256965), (361987, -390398), (-1773855, 728042), (100794, 726875), (-280094, -471739), (-959988, -1124120), (-958603, -137695), (146310, -2885255)]
  psd := none
}

theorem leaf_42_ok : checkLeaf NUM_target DEN_target leaf_42 = true := by decide

def leaf_43 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨1, 0, 1, 0, 1, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 1279033
  M_base_num := 8637
  delta_M_num := 16
  wp_num := [0, 0, 0, 0, 0, 316408, 0, 0, 0, 0, 0, 209211, 0, 0, 0, 0, 0, 208697, 0, 0, 0, 0, 0, 53122, 0, 0, 0, 0, 0, 15085, 0, 0, 0, 0, 0, 1354]
  wm_num := [395063, 366911, 0, 0, 0, 0, 24495, 218821, 23627, 0, 0, 0, 126562, 0, 0, 0, 163552, 0, 0, 0, 88052, 0, 0, 0, 0, 0, 30377, 0, 0, 0, 0, 0, 5870, 0, 0, 0]
  ur_num := [677712, 377259, 0, 0, 0, 0, 7188, 106338, 6933, 0, 0, 0, 120523, 0, 0, 0, -110198, 0, 0, 0, 118264, 0, 0, 0, 0, 0, 8956, 0, 0, 0, 0, 0, 1723, 0, 0, 0]
  vr_num := [406205, 629419, 0, 0, 0, 0, 48458, 424525, 46741, 0, 0, 0, 222247, 0, 0, 0, 307982, 0, 0, 0, 130484, 0, 0, 0, 0, 0, 60089, 0, 0, 0, 0, 0, 11612, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -253127, 0, 0, 0, 0, 0, 418422, 0, 0, 0, 0, 0, -417395, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 632818, 0, 0, 0, 0, 0, 418422, 0, 0, 0, 0, 0, 178884, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [677712, 377259, 0, 0, 0, 253127, 7188, 106338, 6933, 0, 0, -418422, 120523, 0, 0, 0, -110198, 417395, 0, 0, 118264, 0, 0, 0, 0, 0, 8956, 0, 0, 0, 0, 0, 1723, 0, 0, 0]
  v_eff_num := [406205, 629419, 0, 0, 0, -632818, 48458, 424525, 46741, 0, 0, -418422, 222247, 0, 0, 0, 307982, -178884, 0, 0, 130484, 0, 0, 0, 0, 0, 60089, 0, 0, 0, 0, 0, 11612, 0, 0, 0]
  PKr := [32823, 64266, 110472, 11223, -92638, -282419, -121971, 48593, 470415, 249467, 43569, -684573, -377447, -162372, 953164, 437176, 153080, -1555327, 943721, -1005556, 148698, 739785, 1619022, -1342221, -614296, -1379649, 306640, 2492138, 539699, -1349370, -711878, -1520442, -142132, 4111200, 1930351, -8077067, 4125208]
  QKr := []
  PG := [(24573, 54305), (26376, -13039), (15568, -13481), (-836, 9812), (-15733, 30348), (28188, 31107), (148021, 256082), (94546, -88590), (43724, -59786), (-7376, 89262), (-60199, 175202), (143746, 117120), (835640, 325127), (-13663, -470173), (-79367, -221844), (1870631, -1141868), (-698167, 1361020), (751113, -509830), (830215, -754636), (363589, 735763), (778284, 628633), (-2633979, -889904), (370250, 2223082), (-642045, 836812), (-343238, 153816), (1633176, 1045240), (-1507229, -311183), (160119, -2718704), (-68516, -404751), (-566768, -197869), (696478, -825495), (4566751, 1291759), (-2873852, -1127528), (6072924, -1147711)]
  QG := [(11013, -12042), (734, -18075), (-7810, 8617), (13581, 5145), (9627, -9987), (1188, -1263), (52820, -63420), (-2916, -81184), (-28263, 62146), (80797, 19118), (39112, -62437), (-4172, 4913), (20692, -236960), (-171607, -171211), (36379, 256608), (-300659, -390680), (-284671, -256807), (611516, -185617), (-276085, -382041), (-163382, 229145), (735874, -390371), (-127881, 370928), (583723, 1008944), (578782, -715691), (-675822, 201625), (359857, 446724), (213416, -782747), (-1180373, 623869), (-36934, 935838), (238998, -1024435), (-1259179, -87855), (88126, -745769), (366388, -1651886)]
  psd := none
}

theorem leaf_43_ok : checkLeaf NUM_target DEN_target leaf_43 = true := by decide

def leaf_44 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨1, 0, 1, 0, 1, 1⟩, none, none, none, none, none, some ⟨-1, 0, 1, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 683331
  M_base_num := 8474
  delta_M_num := 1198
  wp_num := [0, 0, 0, 0, 0, 300460, 0, 0, 0, 0, 0, 126181, 0, 0, 0, 0, 0, 475313, 0, 0, 0, 0, 0, 51908, 0, 0, 0, 0, 0, 10888, 0, 0, 0, 0, 0, 726]
  wm_num := [0, 403842, 75256, 0, 0, 0, 0, 136325, 104501, 0, 0, 0, 0, 0, 0, 0, 392976, 0, 0, 121323, 42439, 0, 0, 0, 0, 0, 26973, 0, 0, 0, 0, 0, 2270, 1030, 0, 0]
  ur_num := [0, 415232, 7385, 0, 0, 0, 0, 66248, 64778, 0, 0, 0, 0, 0, 0, 0, -582352, 0, 0, 235374, 58883, 0, 0, 0, 0, 0, -7916, 0, 0, 0, 0, 0, 3894, 1059, 0, 0]
  vr_num := [0, 692772, 150330, 0, 0, 0, 0, 264478, 198493, 0, 0, 0, 0, 0, 0, 0, 527813, 0, 0, -58958, 61009, 0, 0, 0, 0, 0, 53362, 0, 0, 0, 0, 0, 2334, 1766, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -240368, 0, 0, 0, 0, 0, 252362, 0, 0, 0, 0, 0, -950626, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 600920, 0, 0, 0, 0, 0, 252362, 0, 0, 0, 0, 0, -406094, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 415232, 7385, 0, 0, 240368, 0, 66248, 64778, 0, 0, -252362, 0, 0, 0, 0, -582352, 950626, 0, 235374, 58883, 0, 0, 0, 0, 0, -7916, 0, 0, 0, 0, 0, 3894, 1059, 0, 0]
  v_eff_num := [0, 692772, 150330, 0, 0, -600920, 0, 264478, 198493, 0, 0, -252362, 0, 0, 0, 0, 527813, 406094, 0, -58958, 61009, 0, 0, 0, 0, 0, 53362, 0, 0, 0, 0, 0, 2334, 1766, 0, 0]
  PKr := [202, 330, 265, -378, -944, -1891, 294, 1549, 4823, 257, -1383, -8853, -1249, -389, 12861, 13171, -11317, -39666, 47361, -25233, 13834, -4036, 20869, -27991, 4409, -18324, 24773, 6217, 14217, -32879, 2463, -18041, 29192, 12680, 10043, -61741, 36012]
  QKr := [-57, -49, -12, 162, 172, 318, -489, -277, -1025, 1068, 239, 2133, -1894, 265, -3567, -249, 5323, 8041, -21556, 17445, -12211, 13861, -14517, 8153, -1384, 10569, -18464, 3232, 1074, 15962, -13294, 3655, -17834, 25140, -10102]
  PG := [(38, 101), (221, 156), (89, -102), (-45, -118), (-17, 52), (69, 131), (145, -11), (-893, 2510), (694, 598), (998, -876), (1, 30), (-753, 821), (105, 1126), (3934, 3640), (14485, -2832), (18, -8092), (38560, 27827), (-17978, 12981), (-1711, -6871), (25330, -5080), (5308, 10233), (-4324, 7368), (-14557, -21027), (-8543, 6984), (-1276, 2644), (8740, 1818), (13605, 12346), (-11247, 6984), (7128, -23458), (-9052, -11100), (-7698, 5379), (9754, -8407), (28271, 37454), (-49851, -31012), (80239, -4072)]
  QG := [(3, -21), (-16, -67), (-27, -42), (3, 6), (17, -17), (-8, -37), (-21, -27), (383, -378), (366, -454), (-29, -17), (124, 87), (233, -205), (122, -226), (-61, -1194), (-2637, -2120), (-2562, -314), (-4163, -9199), (1455, -11018), (6484, -1944), (803, -2957), (-3492, -2652), (2010, -1984), (-69, -811), (-52, 1040), (4947, -2516), (-825, -2780), (-1616, -1084), (2873, -5417), (-4547, -1731), (-1137, 2101), (4621, -4713), (-3905, -2831), (-541, -10660), (13260, -8482)]
  psd := none
}

theorem leaf_44_ok : checkLeaf NUM_target DEN_target leaf_44 = true := by decide

def leaf_45 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨1, 0, 1, 0, 1, 1⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 313077
  M_base_num := 8297
  delta_M_num := 1610
  wp_num := [0, 0, 0, 0, 0, 347769, 0, 0, 0, 0, 0, 219232, 0, 0, 0, 0, 0, 355100, 0, 0, 0, 0, 0, 46569, 0, 0, 0, 0, 0, 0, 6698, 0, 0, 0, 0, 1442]
  wm_num := [0, 0, 279779, 51229, 0, 0, 0, 147091, 89846, 0, 81942, 0, 0, 0, 0, 217725, 49920, 0, 63282, 123108, 0, 0, 0, 0, 0, 20845, 2175, 2039, 0, 0, 0, 0, 0, 4134, 0, 0]
  ur_num := [0, 0, 27456, -24895, 0, 0, 0, 99107, 60536, 0, 24047, 0, 0, 0, 0, -259397, -96847, 0, 101657, 231822, 0, 0, 0, 0, 0, -27996, -2236, -991, 0, 0, 0, 0, 0, 1213, 0, 0]
  vr_num := [0, 0, 558883, 99386, 0, 0, 0, 276985, 169187, 0, 162109, 0, 0, 0, 0, 349756, 24259, 0, -75394, 82947, 0, 0, 0, 0, 0, 30889, 3730, 3955, 0, 0, 0, 0, 0, 8178, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -278216, 0, 0, 0, 0, 0, 438465, 0, 0, 0, 0, 0, -24490, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 695539, 0, 0, 0, 0, 0, 438465, 0, 0, 0, 0, 0, -1004078, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 27456, -24895, 0, 278216, 0, 99107, 60536, 0, 24047, -438465, 0, 0, 0, -259397, -96847, 24490, 101657, 231822, 0, 0, 0, 0, 0, -27996, -2236, -991, 0, 0, 0, 0, 0, 1213, 0, 0]
  v_eff_num := [0, 0, 558883, 99386, 0, -695539, 0, 276985, 169187, 0, 162109, -438465, 0, 0, 0, 349756, 24259, 1004078, -75394, 82947, 0, 0, 0, 0, 0, 30889, 3730, 3955, 0, 0, 0, 0, 0, 8178, 0, 0]
  PKr := [487, 632, -226, -430, -1791, -126, -388, 1835, 2605, 3020, -3248, -7677, -695, -2353, 11687, 18109, -11068, -39255, 26217, 6, 10661, 6335, -12823, -12125, 4074, -744, 12690, 3860, 6278, -29185, 6815, -5830, 18643, 4749, 9499, -48303, 29582]
  QKr := [-282, -299, 374, 403, 799, -442, -279, -900, -1129, -763, 2986, 4559, -2378, -1624, -6186, -7452, 12565, 25410, -26149, -12045, 5161, 7140, 8115, -1801, -3980, -1768, -11796, 6983, 6994, 13536, -10421, -18037, -2618, 32026, -17132]
  PG := [(-414, 155), (-87, 71), (240, 29), (171, 5), (-159, 42), (-268, 80), (-172, 43), (10, -157), (-1681, -1222), (-477, 19), (386, 1254), (150, 716), (-725, -613), (-789, -1009), (-1340, 13264), (7082, 8690), (-45521, 7855), (-13280, -5686), (2688, -2031), (14125, 14779), (-5893, 17481), (-24651, 1086), (9725, -38848), (10030, -18251), (10987, 10523), (-3378, 28417), (-21081, 16082), (-18652, -21368), (26244, -17108), (23397, -9519), (5363, 2479), (-19010, 17959), (-7393, 25566), (3252, -71882), (43169, 84229)]
  QG := [(78, -15), (90, 2), (32, 15), (-17, 9), (5, -15), (61, -33), (103, -24), (98, 34), (331, 325), (261, 389), (61, 136), (15, -89), (205, -41), (390, 173), (1016, -2041), (594, -3218), (9693, -2536), (11105, 2423), (7337, 5626), (1147, 2837), (745, -2617), (6237, -4408), (5430, 2556), (3109, 6021), (54, 3879), (344, -1965), (4934, -5150), (8820, -682), (3749, 2163), (-159, 2013), (653, -199), (7115, -2935), (11596, -4171), (10221, 13562)]
  psd := none
}

theorem leaf_45_ok : checkLeaf NUM_target DEN_target leaf_45 = true := by decide

def leaf_46 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨1, 0, 1, 0, 1, 1⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 1005247
  M_base_num := 8284
  delta_M_num := 1321
  wp_num := [0, 0, 0, 0, 0, 384531, 0, 0, 0, 0, 0, 240430, 0, 0, 0, 0, 0, 270025, 0, 0, 0, 0, 29610, 0, 0, 0, 0, 0, 0, 10212, 0, 0, 0, 0, 0, 1254]
  wm_num := [412048, 0, 243423, 0, 0, 0, 93310, 121719, 118029, 0, 1468, 0, 0, 150846, 61803, 0, 0, 0, 215804, 0, 0, 0, 0, 0, 0, 0, 15239, 0, 0, 0, 0, 0, 4756, 0, 0, 0]
  ur_num := [706849, 0, 23888, 0, 0, 0, 45345, 75924, 34637, 0, -144, 0, 0, 44267, -6065, 0, 0, 0, 257108, 0, 0, 0, 0, 0, 0, 0, 24479, 0, 0, 0, 0, 0, 1396, 0, 0, 0]
  vr_num := [423669, 0, 486258, 0, 0, 0, 181026, 231055, 233503, 0, 2931, 0, 0, 298425, 123457, 0, 0, 0, 346670, 0, 0, 0, 0, 0, 0, 0, 18155, 0, 0, 0, 0, 0, 9408, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -456616, 0, 0, 0, 0, 0, 520214, 0, 0, 0, 0, 0, 884604, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 769062, 0, 0, 0, 0, 0, 480861, 0, 0, 0, 0, 0, -145761, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [706849, 0, 23888, 0, 0, 456616, 45345, 75924, 34637, 0, -144, -520214, 0, 44267, -6065, 0, 0, -884604, 257108, 0, 0, 0, 0, 0, 0, 0, 24479, 0, 0, 0, 0, 0, 1396, 0, 0, 0]
  v_eff_num := [423669, 0, 486258, 0, 0, -769062, 181026, 231055, 233503, 0, 2931, -480861, 0, 298425, 123457, 0, 0, 145761, 346670, 0, 0, 0, 0, 0, 0, 0, 18155, 0, 0, 0, 0, 0, 9408, 0, 0, 0]
  PKr := [345, 614, 866, -190, -1095, -2116, -582, 817, 2820, 1655, 575, -1838, -6523, -2243, 2309, 9889, 19192, -33719, -3692, 5083, 7246, 17616, -8417, -15982, 2351, -7068, 9087, 17864, 3136, -29802, 3416, -3587, 16208, 1921, 24042, -64741, 36346]
  QKr := [18, 31, 24, -44, -78, -60, 54, 98, 85, -19, -53, -73, -287, -14, 412, 493, 555, -2357, -477, 2684, 551, -1808, -789, 1047, 793, -1517, -131, 2486, 9, -4077, 649, 3810, -228, -3681, 1940]
  PG := [(-519, 2), (165, 137), (139, 231), (-54, -204), (-97, -84), (-132, 243), (-1162, 1439), (887, -434), (936, -92), (-871, -229), (-586, 177), (448, 725), (750, 485), (-490, -1377), (-21299, 10237), (8155, -45971), (-2021, 22804), (-27985, 5692), (6819, -8724), (-7341, 5616), (-11384, 6143), (10139, -37681), (14399, -3991), (-5216, 12406), (-20517, 3440), (-4033, -15674), (19112, -13617), (33086, 22256), (-10318, 3843), (6655, -9837), (-9837, 2496), (-3918, 29565), (1916, -43610), (22807, 55157)]
  QG := [(151, 73), (114, 19), (13, -91), (-8, 47), (82, 79), (65, -37), (542, -292), (302, -247), (-242, -189), (138, 192), (487, -59), (59, -294), (-206, -300), (5, -48), (7613, -52), (-1338, 12783), (-2851, 6471), (9060, 2955), (2418, 2312), (972, 7703), (6631, 149), (-1562, 2213), (-5412, 9853), (6054, 3489), (2876, -3523), (3743, 5699), (9201, 4610), (-2081, -7368), (-126, 3421), (6590, 3126), (4992, -1146), (9480, -1480), (14486, 12821)]
  psd := none
}

theorem leaf_46_ok : checkLeaf NUM_target DEN_target leaf_46 = true := by decide

def leaf_47 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨1, 0, 1, 0, 1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 224695
  M_base_num := 8442
  delta_M_num := 981
  wp_num := [0, 0, 0, 0, 0, 481360, 0, 0, 0, 0, 0, 117770, 4519, 0, 0, 0, 29411, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8252, 0, 0, 0, 0, 0, 0, 0, 0, 151]
  wm_num := [0, 0, 0, 392283, 0, 0, 0, 160794, 115235, 0, 0, 0, 0, 0, 75573, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8619, 0, 0, 0, 0, 1063, 0, 0, 0, 0, 0]
  ur_num := [0, 0, 0, -264312, 0, 0, 0, 78139, 98539, 0, 0, 0, 0, 0, -46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7370, 0, 0, 0, 0, -1823, 0, 0, 0, 0, 0]
  vr_num := [0, 0, 0, 738703, 0, 0, 0, 311950, 208342, 0, 0, 0, 0, 0, 150964, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15583, 0, 0, 0, 0, -1093, 0, 0, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -962722, 0, 0, 0, 0, 0, 235540, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 412595, 0, 0, 0, 0, 0, 235540, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 0, -264312, 0, 962722, 0, 78139, 98539, 0, 0, -235540, 0, 0, -46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7370, 0, 0, 0, 0, -1823, 0, 0, 0, 0, 0]
  v_eff_num := [0, 0, 0, 738703, 0, -412595, 0, 311950, 208342, 0, 0, -235540, 0, 0, 150964, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15583, 0, 0, 0, 0, -1093, 0, 0, 0, 0, 0]
  PKr := [45, 49, 105, 126, 158, -165, -189, -616, -804, 1381, -944, 1782, 20, 803, -911, -216, -2095, -2104, -3094, 8213, 7260, -2114, -429, -19549, 3633, -6442, 34224, 5619, -13197, -48773, 43629, -14461, 7450, 23930, -3267, -51106, 33449]
  QKr := [30, 35, 50, 48, 71, -156, -195, -327, -327, 1126, -184, 392, -441, 979, -1004, -267, -1325, -688, -1121, 5881, 6676, -5484, -7988, -9835, 10983, 3226, 18921, -5698, -17065, -40278, 47805, 27371, -20798, -32023, 22110]
  PG := [(7, -109), (-14, -45), (-25, 21), (-2, 27), (32, -7), (-558, 681), (-175, 388), (255, 3), (202, -163), (-191, -142), (50, 171), (557, 176), (221, -163), (-401, -389), (-602, 32), (-343, 380), (-6972, 3434), (-2272, 2082), (2026, 707), (6802, -16823), (-1668, -9010), (-4476, 4093), (-4610, 16737), (-6617, 14913), (-3990, -2811), (32256, 31006), (15673, 10106), (-35025, -7846), (-2301, -4219), (13972, 33742), (-15395, -55550), (51184, 80481)]
  QG := [(-5, 11), (-8, 10), (-5, 4), (-5, 3), (-13, 0), (71, -57), (102, -38), (56, -13), (47, -4), (90, 50), (44, 88), (-69, 45), (-78, 7), (-27, 58), (-25, 68), (-24, -16), (851, -123), (905, 189), (408, 201), (-783, 1674), (-1101, 1970), (-959, 1284), (-638, -411), (233, -1755), (770, -1244), (-828, -5756), (1680, -5920), (6252, -888), (3393, 735), (4171, -4797), (8235, 6237)]
  psd := none
}

theorem leaf_47_ok : checkLeaf NUM_target DEN_target leaf_47 = true := by decide

def leaf_48 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨21, 20, 29, -20, 21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 2209082
  M_base_num := 8627
  delta_M_num := 20
  wp_num := [0, 0, 0, 0, 0, 464611, 0, 0, 0, 0, 0, 285786, 0, 0, 0, 0, 0, 107291, 0, 0, 0, 0, 0, 70103, 0, 0, 0, 0, 0, 22017, 0, 0, 0, 0, 3965, 16]
  wm_num := [1173691, 0, 0, 0, 146493, 0, 193917, 0, 72896, 117111, 0, 0, 83942, 18917, 92327, 18720, 0, 0, 0, 0, 54911, 33890, 0, 0, 0, 0, 40027, 0, 0, 0, 0, 0, 11397, 0, 0, 0]
  ur_num := [2013415, 0, 0, 0, -71190, 0, 94236, 0, 7154, -34367, 0, 0, 71779, 19450, 78949, 5493, 0, 0, 0, 0, 46954, -9945, 0, 0, 0, 0, 26969, 0, 0, 0, 0, 0, 3344, 0, 0, 0]
  vr_num := [1206795, 0, 0, 0, 284205, 0, 376211, 0, 145615, 231685, 0, 0, 151764, 32451, 166924, 37034, 0, 0, 0, 0, 99277, 67046, 0, 0, 0, 0, 75373, 0, 0, 0, 0, 0, 22546, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -961113, 0, 0, 0, 0, 0, -228629, 0, 0, 0, 0, 0, 7399, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 929222, 0, 0, 0, 0, 0, 571572, 0, 0, 0, 0, 0, 303376, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [2013415, 0, 0, 0, -71190, 961113, 94236, 0, 7154, -34367, 0, 228629, 71779, 19450, 78949, 5493, 0, -7399, 0, 0, 46954, -9945, 0, 0, 0, 0, 26969, 0, 0, 0, 0, 0, 3344, 0, 0, 0]
  v_eff_num := [1206795, 0, 0, 0, 284205, -929222, 376211, 0, 145615, 231685, 0, -571572, 151764, 32451, 166924, 37034, 0, -303376, 0, 0, 99277, 67046, 0, 0, 0, 0, 75373, 0, 0, 0, 0, 0, 22546, 0, 0, 0]
  PKr := [310, 77458, 171574, 65892, -93031, -345571, -214313, 32837, 506450, 370444, 34654, -717834, -477697, 34194, 588626, 601315, 291674, -785960, -710841, -428360, 615065, 1016446, 1050342, -1610594, -837460, -124836, 243672, 922603, 1728682, -1973106, -18938, -1307744, -598643, 2046097, 6281006, -11465380, 5164758]
  QKr := []
  PG := [(36271, -26187), (-10374, -91320), (-26886, -29554), (-11134, 20079), (79722, -8252), (1289, -61966), (45558, -129107), (-127801, -260672), (-40877, -1441), (45102, 32708), (260129, -97584), (34875, -196533), (-8400, -385707), (-228007, -345314), (80869, 155596), (-118833, 235002), (345539, 896638), (-44685, 272446), (109214, -395521), (-1109469, -358606), (319450, 411069), (-486945, -420120), (-497926, 1498290), (-539775, -78123), (345885, -981604), (-2134846, -1737320), (380084, 544453), (-910447, -1692272), (-2415602, 2456885), (-1328474, -1507082), (-109345, -249839), (-2735974, -3343698), (1439419, -1511158), (-276804, -2445790)]
  QG := [(-39325, -28151), (-41717, 20671), (7704, 21043), (13669, -28211), (-26716, -26903), (-36693, 17909), (-140604, -36519), (-77773, 89400), (51957, 13667), (-1283, -123701), (-108973, -36434), (-149006, -28159), (-272759, 11614), (-4838, 137081), (120259, -162588), (345209, 165831), (344925, -138783), (-80459, -131676), (-393971, 262019), (206609, 403714), (147177, -412722), (46458, 832363), (583642, 328972), (-345682, -453341), (-1150449, 528102), (146907, 854368), (112688, -668471), (-690970, 2155908), (716708, 611811), (-543337, -343231), (-1262155, 1118198), (-136421, 762654), (-2601665, -558510)]
  psd := none
}

theorem leaf_48_ok : checkLeaf NUM_target DEN_target leaf_48 = true := by decide

def leaf_49 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 1000000
  D_pqG := 1000000
  w0_num := 657121
  M_base_num := 8583
  delta_M_num := 98
  wp_num := [0, 0, 0, 0, 0, 321291, 0, 0, 0, 0, 0, 264246, 0, 0, 0, 0, 0, 313834, 0, 0, 0, 0, 0, 69810, 0, 0, 0, 0, 0, 18888, 0, 0, 0, 0, 0, 1651]
  wm_num := [0, 429833, 0, 27333, 0, 0, 104946, 73900, 0, 131501, 20330, 0, 75609, 27093, 0, 0, 260542, 0, 0, 0, 121072, 0, 0, 0, 0, 0, 38768, 0, 0, 0, 0, 0, 7258, 0, 0, 0]
  ur_num := [0, 441956, 0, -13282, 0, 0, 50999, 35912, 0, -38590, -5966, 0, 36743, 18255, 0, 0, -225090, 0, 0, 0, 144244, 0, 0, 0, 0, 0, 12687, 0, 0, 0, 0, 0, 712, 0, 0, 0]
  vr_num := [0, 737359, 0, 53026, 0, 0, 203601, 143370, 0, 260155, 40218, 0, 146686, 51018, 0, 0, 469825, 0, 0, 0, 194491, 0, 0, 0, 0, 0, 76437, 0, 0, 0, 0, 0, 14498, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -642583, 0, 0, 0, 0, 0, -211398, 0, 0, 0, 0, 0, -627668, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 642583, 0, 0, 0, 0, 0, 528493, 0, 0, 0, 0, 0, 269001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 441956, 0, -13282, 0, 642583, 50999, 35912, 0, -38590, -5966, 211398, 36743, 18255, 0, 0, -225090, 627668, 0, 0, 144244, 0, 0, 0, 0, 0, 12687, 0, 0, 0, 0, 0, 712, 0, 0, 0]
  v_eff_num := [0, 737359, 0, 53026, 0, -642583, 203601, 143370, 0, 260155, 40218, -528493, 146686, 51018, 0, 0, 469825, -269001, 0, 0, 194491, 0, 0, 0, 0, 0, 76437, 0, 0, 0, 0, 0, 14498, 0, 0, 0]
  PKr := [4922, 8017, 13509, -3720, -14036, -38108, -3619, 12413, 70223, 10534, -5202, -113578, -13777, -5266, 176417, -1786, -4352, -309322, 327875, -247527, 141909, 57008, 154510, -359827, 133979, -112763, 103046, 41274, 247741, -338828, 37099, -222695, 242616, 233913, 7887, -553819, 335402]
  QKr := [-738, -288, -1187, 2498, -168, 4523, -5831, 2410, -10610, 11829, -7253, 20424, -21969, 15824, -35857, 40435, -28733, 62823, -119119, 148532, -139901, 105060, -112252, 153016, -120987, 42740, -14650, 46715, -120885, 153577, -90382, 73040, -148166, 145206, -50259]
  PG := [(8324, 88), (2350, -4320), (-4496, -3024), (-731, 1900), (6230, 1916), (5306, -4619), (39812, -9686), (3706, -18372), (-23076, -5259), (2766, 9518), (33021, 1663), (19145, -26586), (88396, -93835), (-32667, -43768), (-70942, 37265), (-100211, -347270), (122220, 56846), (85032, 50300), (-104327, -167670), (-51286, -118361), (70402, 43714), (-160819, -51366), (44105, -6827), (222861, 145136), (43908, 17740), (-74134, -136172), (-50424, 70755), (-225053, -185356), (-51849, -43564), (64265, 142041), (-135364, -3416), (370943, -466735), (-269555, 480494), (-44038, -713443)]
  QG := [(-1088, -1014), (-1613, -849), (240, 358), (1023, -767), (-639, -1363), (-765, -125), (-6117, -4074), (-7719, -3088), (2889, 807), (4388, -5358), (-4510, -5494), (-2703, 663), (-22076, -913), (-23020, 4742), (13145, -2914), (-23835, 42306), (-49981, 29812), (-27861, -61961), (-37168, -11684), (11676, 36190), (-1001, -52625), (-9631, 11366), (52470, 36741), (-16890, -68750), (-42532, 3292), (40205, 26260), (-3731, -43745), (5500, 77541), (44231, 73310), (-52764, -30823), (-22291, 49409), (-78596, 33757), (-91711, -88876)]
  psd := none
}

theorem leaf_49_ok : checkLeaf NUM_target DEN_target leaf_49 = true := by decide

def leaf_50 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-1, 0, 1, -21, -20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 748453
  M_base_num := 8532
  delta_M_num := 1386
  wp_num := [0, 0, 0, 0, 0, 257547, 0, 0, 0, 0, 0, 134810, 0, 0, 0, 0, 0, 425684, 0, 0, 0, 0, 0, 66436, 0, 0, 0, 0, 0, 6693, 0, 0, 0, 0, 0, 414]
  wm_num := [0, 495536, 0, 0, 0, 0, 14122, 30728, 177292, 0, 0, 0, 0, 0, 0, 0, 368900, 0, 0, 57892, 86671, 0, 0, 0, 0, 26658, 5783, 0, 0, 0, 0, 0, 1272, 711, 0, 0]
  ur_num := [0, 509512, 0, 0, 0, 0, 6863, 14932, 17399, 0, 0, 0, 0, 0, 0, 0, -632831, 0, 0, 115618, 89115, 0, 0, 0, 0, 35805, 1697, 0, 0, 0, 0, 0, 125, -607, 0, 0]
  vr_num := [0, 850070, 0, 0, 0, 0, 27397, 59613, 354156, 0, 0, 0, 0, 0, 0, 0, 379304, 0, 0, -5944, 148680, 0, 0, 0, 0, 39504, 11439, 0, 0, 0, 0, 0, 2539, 1284, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -588491, 0, 0, 0, 0, 0, -107848, 0, 0, 0, 0, 0, -851370, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 515095, 0, 0, 0, 0, 0, 269620, 0, 0, 0, 0, 0, -340548, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 509512, 0, 0, 0, 588491, 6863, 14932, 17399, 0, 0, 107848, 0, 0, 0, 0, -632831, 851370, 0, 115618, 89115, 0, 0, 0, 0, 35805, 1697, 0, 0, 0, 0, 0, 125, -607, 0, 0]
  v_eff_num := [0, 850070, 0, 0, 0, -515095, 27397, 59613, 354156, 0, 0, -269620, 0, 0, 0, 0, 379304, 340548, 0, -5944, 148680, 0, 0, 0, 0, 39504, 11439, 0, 0, 0, 0, 0, 2539, 1284, 0, 0]
  PKr := [115, 194, 126, -256, -638, -1218, 107, 990, 3032, 3457, -3125, -9388, -1090, 1594, 14852, 6477, -8825, -36400, 42765, -22434, 12797, 826, 11950, -21728, 2982, -22611, 34241, -455, 12394, -29316, 6860, -23872, 23089, 24785, 4550, -61418, 36048]
  QKr := [-13, -1, 0, 32, 21, 77, -159, 68, -318, 65, 538, 202, -729, 751, -2212, 2149, -490, 3317, -10244, 16181, -18125, 14792, -10259, 8155, -6751, 7649, -10499, 9665, -7537, 8367, -10372, 14849, -18902, 13878, -4191]
  PG := [(-68, 36), (-76, 150), (72, 56), (61, -41), (-52, 1), (-66, 86), (48, 92), (-199, 517), (424, 2990), (1422, 275), (505, -1359), (-484, 332), (-96, 1731), (491, 10213), (10052, 4557), (3920, -6955), (21573, 39563), (-18655, 961), (-4712, -4166), (20686, 10969), (4064, 11133), (-5856, -454), (7817, -11933), (-11213, 5022), (-11906, -2082), (-3035, 5134), (13205, 7096), (-4529, -375), (23935, -7914), (221, -9927), (-12388, 175), (11729, -8745), (11213, 52640), (-29148, -45837), (66322, 32960)]
  QG := [(15, 3), (43, -11), (23, -18), (-4, 11), (16, 16), (22, -4), (10, -11), (104, -62), (397, -562), (166, -594), (24, 151), (364, 74), (244, -303), (1330, -1582), (356, -3189), (-1079, -570), (2418, -8751), (5345, -6914), (8350, 4288), (3281, -1975), (-1915, -1362), (3966, 1758), (-2279, -169), (-2175, 1480), (3900, -194), (2000, -1289), (-445, -1610), (1490, -324), (-2798, -4429), (-5498, -1595), (6916, -30), (-2064, -5085), (2426, -7361), (14354, -2877)]
  psd := none
}

theorem leaf_50_ok : checkLeaf NUM_target DEN_target leaf_50 = true := by decide

def leaf_51 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-21, -20, 29, 20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 245964
  M_base_num := 8533
  delta_M_num := 840
  wp_num := [0, 0, 0, 0, 0, 309703, 0, 0, 0, 0, 0, 298177, 0, 0, 0, 0, 0, 239874, 0, 0, 0, 0, 0, 36907, 0, 0, 0, 0, 0, 2807, 0, 0, 0, 0, 0, 679]
  wm_num := [0, 0, 182364, 104111, 0, 0, 0, 150357, 0, 0, 219305, 0, 0, 0, 0, 215879, 0, 0, 0, 118674, 0, 0, 0, 0, 0, 19030, 0, 0, 0, 0, 0, 0, 0, 0, 1149, 0]
  ur_num := [0, 0, 53516, -30552, 0, 0, 0, 68952, 0, 0, -187530, 0, 0, 0, 0, -270398, 0, 0, 0, 223473, 0, 0, 0, 0, 0, 12822, 0, 0, 0, 0, 0, 0, 0, 0, -1181, 0]
  vr_num := [0, 0, 360779, 205967, 0, 0, 0, 292520, 0, 0, 396498, 0, 0, 0, 0, 335958, 0, 0, 0, 79960, 0, 0, 0, 0, 0, 35834, 0, 0, 0, 0, 0, 0, 0, 0, 1970, 0]
  ar_num := [0, 0, 0, 0, 0, -619406, 0, 0, 0, 0, 0, -216245, 0, 0, 0, 0, 0, -16543, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 619406, 0, 0, 0, 0, 0, 617591, 0, 0, 0, 0, 0, -678265, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 53516, -30552, 0, 619406, 0, 68952, 0, 0, -187530, 216245, 0, 0, 0, -270398, 0, 16543, 0, 223473, 0, 0, 0, 0, 0, 12822, 0, 0, 0, 0, 0, 0, 0, 0, -1181, 0]
  v_eff_num := [0, 0, 360779, 205967, 0, -619406, 0, 292520, 0, 0, 396498, -617591, 0, 0, 0, 335958, 0, 678265, 0, 79960, 0, 0, 0, 0, 0, 35834, 0, 0, 0, 0, 0, 0, 0, 0, 1970, 0]
  PKr := [230, -80, 77, -299, -354, -631, 277, 548, 1859, 2613, -2972, -5261, -1179, -1052, 9356, 15929, -14212, -23612, 9127, 10723, 2484, 16001, -14645, -31562, 39123, -29534, 23364, -2123, 20318, -40398, 6223, 473, 17418, -8087, 28067, -56443, 29565]
  QKr := [173, -76, -51, -202, -192, -327, 408, 657, 1145, 1282, -3221, -4733, 1383, 2928, 6667, 9290, -16006, -24224, 16679, 26524, -6404, -8440, -7521, -18788, 27638, -3608, 17025, -16141, -3124, -18594, 13767, 18580, 10319, -44537, 22242]
  PG := [(-104, 43), (-34, 31), (24, 14), (15, 3), (-22, 2), (-18, 22), (26, 33), (17, -7), (-6, -45), (-555, 1770), (19, 776), (412, -152), (208, -151), (-198, 286), (84, 430), (7172, 9694), (3899, 2585), (-18913, 24219), (-4134, 11417), (-11855, 7487), (-627, 4823), (1806, 3539), (616, 7348), (29381, -12947), (-14325, 76), (-16119, 1095), (-797, -1647), (2198, 6122), (-6483, -2479), (33939, -7130), (15203, -2660), (-14790, 6645), (-13760, 2567), (17742, 11189), (-29066, -41073), (83712, 57161)]
  QG := [(8, -1), (10, 2), (6, 5), (1, 7), (-1, 6), (-2, 3), (-4, -1), (-3, -2), (-2, 1), (70, -108), (128, -105), (127, -18), (93, 55), (64, 71), (22, 52), (-293, -749), (-47, -1027), (2255, -2119), (3461, -1233), (4377, 508), (3396, 2293), (1526, 3180), (-172, 2652), (-3455, 2210), (-2640, 308), (-855, -582), (-232, -283), (-264, -284), (-151, 239), (-3252, -84), (-4173, -2252), (-1277, -4709), (2567, -4863), (3999, -3942), (6770, 2207)]
  psd := none
}

theorem leaf_51_ok : checkLeaf NUM_target DEN_target leaf_51 = true := by decide

def leaf_52 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨20, -21, 29, 21, 20, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 556389
  M_base_num := 8426
  delta_M_num := 1370
  wp_num := [0, 0, 0, 0, 0, 311110, 0, 0, 0, 0, 0, 324874, 0, 0, 0, 0, 0, 231983, 0, 0, 0, 0, 0, 33512, 0, 0, 0, 0, 0, 15586, 0, 0, 0, 0, 0, 1376]
  wm_num := [0, 287390, 126902, 0, 0, 0, 0, 212613, 0, 0, 163845, 0, 0, 60840, 143862, 0, 0, 0, 153393, 0, 0, 18964, 0, 0, 0, 0, 7063, 16391, 0, 0, 0, 0, 3442, 1646, 0, 0]
  ur_num := [0, 295496, 22295, 0, 0, 0, 0, 62393, 0, 0, -168466, 0, 0, 17854, 42218, 0, 0, 0, 233317, 0, 0, 12777, 0, 0, 0, 0, 3432, -14016, 0, 0, 0, 0, -2943, -3256, 0, 0]
  vr_num := [0, 493005, 252530, 0, 0, 0, 0, 420623, 0, 0, 281068, 0, 0, 120363, 284608, 0, 0, 0, 198711, 0, 0, 35709, 0, 0, 0, 0, 13702, 29634, 0, 0, 0, 0, 6223, 483, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -622220, 0, 0, 0, 0, 0, -259900, 0, 0, 0, 0, 0, 655954, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 622220, 0, 0, 0, 0, 0, 649750, 0, 0, 0, 0, 0, -15999, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 295496, 22295, 0, 0, 622220, 0, 62393, 0, 0, -168466, 259900, 0, 17854, 42218, 0, 0, -655954, 233317, 0, 0, 12777, 0, 0, 0, 0, 3432, -14016, 0, 0, 0, 0, -2943, -3256, 0, 0]
  v_eff_num := [0, 493005, 252530, 0, 0, -622220, 0, 420623, 0, 0, 281068, -649750, 0, 120363, 284608, 0, 0, 15999, 198711, 0, 0, 35709, 0, 0, 0, 0, 13702, 29634, 0, 0, 0, 0, 6223, 483, 0, 0]
  PKr := [430, 629, 519, -543, -1353, -2712, 965, 2508, 2105, 1315, -1291, -5570, -1315, -367, 3530, 8453, 12609, -34956, 8880, -8530, 26007, 223, -3546, -21787, 19952, -24968, 16177, 17462, 6077, -33938, 6867, -12265, 21587, 16302, -1191, -48599, 32023]
  QKr := [-99, -62, -9, 207, 168, 342, -699, -223, 12, 101, 328, 789, -715, 450, -1262, -981, -986, 9464, -9148, 4830, -8927, 7967, 436, 637, -10927, 20233, -18681, 5491, -2030, 9246, -3269, -2933, -9864, 17339, -7369]
  PG := [(59, -177), (-302, -371), (-283, 117), (35, 314), (160, -53), (-107, -338), (-1508, -1522), (-1720, 373), (325, 1755), (1174, 207), (-404, -1391), (-1907, -426), (-2934, 1340), (1314, 1936), (3305, -566), (-16190, 4555), (12464, -25172), (-51, -9601), (-16970, 11216), (-21754, 2364), (-3543, -4974), (7092, -6314), (17790, 25827), (462, -12617), (-5502, -9252), (591, 10208), (-7700, 533), (17272, -3252), (17399, 34320), (1617, 10526), (-1219, -5140), (-4312, 5554), (-47005, 24365), (50771, -42148), (-22654, 80200)]
  QG := [(-19, 23), (-2, 79), (2, 56), (-18, -3), (-41, -8), (-34, 27), (99, 309), (175, 320), (11, 66), (-185, -8), (-174, 138), (26, 155), (448, 75), (209, -46), (-320, -10), (2491, 55), (-1589, 4610), (-4199, 3689), (-1719, -10), (1599, 559), (285, 1878), (-1900, 1316), (-2609, -4654), (-298, -2191), (383, -461), (1184, -2572), (4133, -815), (694, 1369), (-449, -4968), (3267, -4620), (3556, -448), (3514, -866), (13806, -271), (1099, 13370)]
  psd := none
}

theorem leaf_52_ok : checkLeaf NUM_target DEN_target leaf_52 = true := by decide

def leaf_53 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨1, 0, 1, 0, 1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 313448
  M_base_num := 8484
  delta_M_num := 1140
  wp_num := [0, 0, 0, 0, 0, 360133, 0, 0, 0, 0, 0, 507708, 0, 0, 0, 0, 0, 127434, 0, 0, 0, 0, 0, 55468, 0, 0, 0, 0, 0, 19614, 0, 0, 0, 0, 0, 2015]
  wm_num := [0, 0, 308034, 0, 0, 0, 145737, 39817, 0, 0, 384921, 0, 0, 60443, 158761, 0, 0, 0, 6041, 29992, 0, 58979, 0, 0, 0, 0, 0, 30540, 0, 0, 0, 0, 0, 5428, 0, 0]
  ur_num := [0, 0, 90396, 0, 0, 0, 42768, -2948, 0, 0, -570414, 0, 0, 97096, 163239, 0, 0, 0, 9704, 44445, 0, 44454, 0, 0, 0, 0, 0, -35836, 0, 0, 0, 0, 0, -7290, 0, 0]
  vr_num := [0, 0, 609399, 0, 0, 0, 288319, 79537, 0, 0, 516993, 0, 0, 72011, 272347, 0, 0, 0, 7197, 40283, 0, 109110, 0, 0, 0, 0, 0, 49427, 0, 0, 0, 0, 0, 8044, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -720266, 0, 0, 0, 0, 0, -1015418, 0, 0, 0, 0, 0, 254868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 720266, 0, 0, 0, 0, 0, 435179, 0, 0, 0, 0, 0, 254868, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 90396, 0, 0, 720266, 42768, -2948, 0, 0, -570414, 1015418, 0, 97096, 163239, 0, 0, -254868, 9704, 44445, 0, 44454, 0, 0, 0, 0, 0, -35836, 0, 0, 0, 0, 0, -7290, 0, 0]
  v_eff_num := [0, 0, 609399, 0, 0, -720266, 288319, 79537, 0, 0, 516993, -435179, 0, 72011, 272347, 0, 0, -254868, 7197, 40283, 0, 109110, 0, 0, 0, 0, 0, 49427, 0, 0, 0, 0, 0, 8044, 0, 0]
  PKr := [584, 871, -68, -578, -2018, -2800, 1849, 4293, 1835, 1102, -4337, -8115, 1344, 5667, 4196, 7151, -4491, -16092, -2228, 864, 25872, 1007, -3452, -51533, 55060, -32378, 32016, -18825, 24791, -40663, 23666, -27227, 35829, -11548, 28227, -62772, 34504]
  QKr := [-334, -373, 358, 472, 896, 966, -2017, -2509, 555, 1009, 2778, 3047, -3570, -4494, -725, 3, 5595, 6595, -4022, -3849, -15366, 9654, 9602, 22049, -44242, 20838, -12900, 14555, -12973, 25992, -15928, -3782, -21902, 43356, -19754]
  PG := [(-174, -633), (-263, -196), (-129, 297), (220, 190), (60, -288), (-390, -286), (-1738, -3135), (-1200, -546), (28, 1614), (1281, 585), (-245, -1448), (-2308, -888), (-8619, 848), (-650, 3191), (1799, 2246), (621, -1336), (18401, -4177), (4497, -4518), (-8039, 537), (-22180, 4207), (-3133, 5450), (14902, -5506), (-7612, 51205), (-7231, -10280), (-217, -11178), (-12017, 6629), (2206, 16609), (1068, -5878), (8327, 30870), (-8073, 8581), (11534, -9777), (-16855, -11639), (-30032, 21073), (49059, -34214), (-34397, 73109)]
  QG := [(-4, 83), (-17, 92), (-21, 36), (-51, 0), (-65, 10), (-16, 22), (69, 462), (-38, 489), (-149, 186), (-323, 34), (-344, 84), (-72, 64), (1024, 270), (833, 364), (408, 286), (161, 624), (-2618, 414), (-2877, -580), (-1021, -1359), (2349, -1124), (2774, -621), (853, 712), (3611, -4556), (4787, 378), (2209, 2801), (3066, 1817), (2479, 1419), (211, 2740), (-348, -3217), (4064, -2916), (2119, 943), (3056, 2133), (8329, 1823), (-1249, 10174)]
  psd := none
}

theorem leaf_53_ok : checkLeaf NUM_target DEN_target leaf_53 = true := by decide

def leaf_54 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 516856
  M_base_num := 8444
  delta_M_num := 1369
  wp_num := [0, 0, 0, 0, 0, 317282, 0, 0, 0, 0, 0, 510696, 0, 0, 0, 0, 0, 189246, 0, 0, 0, 0, 0, 78376, 0, 0, 0, 0, 0, 11267, 0, 0, 0, 0, 0, 915]
  wm_num := [0, 264628, 117483, 0, 0, 0, 161158, 0, 0, 0, 399801, 0, 0, 106253, 0, 157966, 0, 0, 0, 0, 112245, 0, 0, 0, 0, 34398, 7655, 0, 0, 0, 0, 0, 4353, 0, 0, 0]
  ur_num := [0, 272091, 34476, 0, 0, 0, 47293, 0, 0, 0, -511685, 0, 0, 10427, 0, 38306, 0, 0, 0, 0, 149912, 0, 0, 0, 0, 59007, 3720, 0, 0, 0, 0, 0, -427, 0, 0, 0]
  vr_num := [0, 453957, 232421, 0, 0, 0, 318827, 0, 0, 0, 613226, 0, 0, 212249, 0, 313306, 0, 0, 0, 0, 167031, 0, 0, 0, 0, 35368, 14850, 0, 0, 0, 0, 0, 8694, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -634564, 0, 0, 0, 0, 0, -1255436, 0, 0, 0, 0, 0, -378493, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 634564, 0, 0, 0, 0, 0, 214842, 0, 0, 0, 0, 0, 378493, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 272091, 34476, 0, 0, 634564, 47293, 0, 0, 0, -511685, 1255436, 0, 10427, 0, 38306, 0, 378493, 0, 0, 149912, 0, 0, 0, 0, 59007, 3720, 0, 0, 0, 0, 0, -427, 0, 0, 0]
  v_eff_num := [0, 453957, 232421, 0, 0, -634564, 318827, 0, 0, 0, 613226, -214842, 0, 212249, 0, 313306, 0, -378493, 0, 0, 167031, 0, 0, 0, 0, 35368, 14850, 0, 0, 0, 0, 0, 8694, 0, 0, 0]
  PKr := [259, 445, 724, -334, -1055, -2445, -248, 934, 4399, 4866, -2932, -11788, -2033, 2331, 17515, 407, -1102, -26552, 5407, 8037, 9709, 10641, -6462, -44660, 48328, -23301, 12966, -13107, 38258, -38277, 9345, -27635, 32991, 6343, 16648, -62349, 35299]
  QKr := [-57, 7, -13, 266, -93, 50, -672, 379, -132, 406, 1315, -169, -4411, 1509, 954, 6874, -6254, 475, -9422, 8954, 6388, -1505, -6295, 216, -18260, 36114, -9159, -2808, -27889, 27948, 1167, 7354, -33621, 28163, -7821]
  PG := [(415, -254), (-4, -238), (-292, -38), (-5, 120), (277, -100), (-2, -355), (154, -764), (-508, -3845), (-1956, -530), (-1216, 1926), (863, 66), (-140, -2615), (-173, -13204), (-6514, -1179), (-3317, 7350), (-24840, -4278), (-7881, 3119), (16423, -1467), (-4958, -5270), (-10903, -3590), (-5016, 12403), (-35719, -39220), (23217, -2771), (8836, 10017), (-9371, -10074), (-13722, -12823), (10629, 6308), (-36023, 10954), (-9326, -7255), (7977, 9307), (10721, 2416), (-197, -39080), (8355, 59185), (-53023, -53874)]
  QG := [(-89, -4), (-108, 28), (0, 32), (-7, -44), (-87, -25), (-51, 42), (-141, 99), (-483, 709), (-188, 844), (130, 57), (-471, -43), (-483, 574), (-1491, 2089), (-944, 2594), (706, 168), (2446, 2885), (3994, 4777), (-1378, 575), (-3826, 4024), (1569, 4801), (-206, -1878), (-56, 11142), (-866, 8772), (-8806, -3580), (-5531, 5541), (2758, 4502), (-7746, -1618), (1397, 5758), (7371, 1945), (-5407, 117), (-335, 6451), (-5803, 6255), (-13489, -2766)]
  psd := none
}

theorem leaf_54_ok : checkLeaf NUM_target DEN_target leaf_54 = true := by decide

def leaf_55 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-1, 0, 1, 0, -1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 1000000
  D_pqG := 1000000
  w0_num := 127599
  M_base_num := 8602
  delta_M_num := 142
  wp_num := [0, 0, 0, 0, 0, 508236, 0, 0, 0, 0, 0, 276990, 0, 0, 0, 0, 0, 219797, 0, 0, 0, 0, 0, 62090, 0, 0, 0, 0, 0, 2267, 0, 0, 0, 0, 0, 282]
  wm_num := [0, 0, 0, 211934, 96638, 0, 242887, 8055, 0, 0, 224048, 0, 0, 0, 0, 192297, 0, 0, 0, 115144, 0, 0, 0, 0, 41598, 0, 0, 0, 0, 0, 0, 0, 0, 821, 0, 0]
  ur_num := [0, 0, 0, -62194, -28359, 0, 71278, 2364, 0, 0, -266930, 0, 0, 0, 0, -219073, 0, 0, 0, 223386, 0, 0, 0, 0, 71358, 0, 0, 0, 0, 0, 0, 0, 0, -844, 0, 0]
  vr_num := [0, 0, 0, 419279, 191183, 0, 480516, 15935, 0, 0, 359914, 0, 0, 0, 0, 315611, 0, 0, 0, 55955, 0, 0, 0, 0, 42771, 0, 0, 0, 0, 0, 0, 0, 0, 1407, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -1016472, 0, 0, 0, 0, 0, -553980, 0, 0, 0, 0, 0, -439594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 1016472, 0, 0, 0, 0, 0, 237420, 0, 0, 0, 0, 0, -439594, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 0, -62194, -28359, 1016472, 71278, 2364, 0, 0, -266930, 553980, 0, 0, 0, -219073, 0, 439594, 0, 223386, 0, 0, 0, 0, 71358, 0, 0, 0, 0, 0, 0, 0, 0, -844, 0, 0]
  v_eff_num := [0, 0, 0, 419279, 191183, -1016472, 480516, 15935, 0, 0, 359914, -237420, 0, 0, 0, 315611, 0, 439594, 0, 55955, 0, 0, 0, 0, 42771, 0, 0, 0, 0, 0, 0, 0, 0, 1407, 0, 0]
  PKr := [1151, 1836, 546, -36, -4291, -7711, -3201, -804, 13302, 25837, 42656, -117132, 41681, -116205, 119518, 156763, -42609, -232708, 53522, -12356, 67878, 203126, -106425, -281691, 340561, -360095, 258039, -109672, 516163, -863185, 697679, -620494, 474036, -222799, 421230, -575057, 245005]
  QKr := [-998, -1563, 181, 1272, 3978, 5608, -7, -3781, -13367, -19069, -27123, 117260, -16740, 35569, -130198, -142371, 116521, 289301, -38571, -226985, -115762, 21468, 150159, 265203, -264739, 30146, -247303, 253750, -291356, 667073, -415985, -45660, -250159, 504871, -212501]
  PG := [(704, -442), (220, -316), (-136, -113), (-75, -43), (167, -50), (100, -209), (-376, -231), (-225, 258), (128, 365), (-22218, -35550), (-16034, -11171), (-5819, 6998), (-2169, 4066), (-2339, -8329), (-98712, -81553), (-63274, 2395), (-94579, -265110), (-80351, -104434), (110540, -84896), (525, -52098), (-42172, -30379), (-27575, -46693), (-333644, 46841), (178929, -33263), (140464, -83595), (19345, -11203), (-18641, 39013), (156773, -149618), (-514744, 222324), (-177178, 15300), (186095, -116082), (88849, 48162), (-174191, -154087), (385477, 353541), (-847743, -381887)]
  QG := [(-81, -12), (-102, -3), (-31, -12), (-44, -55), (-31, -55), (27, -46), (24, 33), (56, 33), (48, -50), (-578, 4107), (-114, 5214), (-631, 1556), (-2759, 2236), (-2753, 1551), (-625, 9913), (5510, 12652), (-10331, 30463), (-18555, 43073), (-31345, 12456), (-53758, 6067), (-28343, -1639), (-21223, -38769), (21050, -4462), (34919, -9296), (-25147, -11646), (7378, 30204), (11483, -11381), (-59807, -217), (58807, 17296), (70333, -6933), (-37582, 52036), (20331, 39946), (-19656, 25767), (-87561, 25178)]
  psd := none
}

theorem leaf_55_ok : checkLeaf NUM_target DEN_target leaf_55 = true := by decide

def leaf_56 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, -1, 1, 1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 437062
  M_base_num := 8645
  delta_M_num := 15
  wp_num := [0, 0, 0, 0, 0, 235445, 0, 0, 0, 0, 0, 355662, 0, 0, 0, 0, 0, 129995, 0, 0, 0, 0, 0, 38543, 0, 0, 0, 0, 0, 855, 0, 0, 0, 0, 0, 0]
  wm_num := [0, 193980, 139701, 0, 0, 0, 0, 117085, 0, 0, 259534, 0, 0, 0, 167212, 0, 0, 0, 0, 76753, 0, 0, 0, 0, 24656, 0, 0, 0, 0, 0, 0, 0, 0, 0, 106, 0]
  ur_num := [0, 231107, 67889, 0, 0, 0, 0, 11490, 0, 0, -416919, 0, 0, 0, 16409, 0, 0, 0, 0, 131665, 0, 0, 0, 0, 25351, 0, 0, 0, 0, 0, 0, 0, 0, 0, -211, 0]
  vr_num := [0, 311612, 271027, 0, 0, 0, 0, 233886, 0, 0, 309208, 0, 0, 0, 334020, 0, 0, 0, 0, 78917, 0, 0, 0, 0, 42296, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0]
  ar_num := [0, 0, 0, 0, 0, -470890, 0, 0, 0, 0, 0, -711325, 0, 0, 0, 0, 0, 259991, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 470890, 0, 0, 0, 0, 0, 304854, 0, 0, 0, 0, 0, -259991, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 231107, 67889, 0, 0, 470890, 0, 11490, 0, 0, -416919, 711325, 0, 0, 16409, 0, 0, -259991, 0, 131665, 0, 0, 0, 0, 25351, 0, 0, 0, 0, 0, 0, 0, 0, 0, -211, 0]
  v_eff_num := [0, 311612, 271027, 0, 0, -470890, 0, 233886, 0, 0, 309208, -304854, 0, 0, 334020, 0, 0, 259991, 0, 78917, 0, 0, 0, 0, 42296, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10, 0]
  PKr := [-4301, -8235, -14980, -21389, -28308, 2743, 33956, 91719, 149632, 213667, -750927, -91914, -255407, 656816, 1310426, -190873, -1882176, -536879, -134232, 2794340, -226935, 660153, -4739010, 4176376, -2838021, 1559189, 487790, 1895918, -3244173, 977382, -2346282, 2758504, -99013, 2394215, -5190030, 2464298]
  QKr := [1882, 2652, 4504, 5501, 6774, -8325, -15432, -31739, -41012, -53946, 382606, -115614, 46270, -385130, -430183, 495627, 813782, -146915, -155788, -1681291, 944869, 159665, 2022401, -2529470, 1304719, -1640765, 868947, -157430, 1594608, -1296403, 356558, -2064716, 2816495, -1078408]
  PG := [(455, -1004), (80, -404), (-133, 202), (-29, 107), (92, -271), (18, -441), (-131, -128), (156, 308), (309, 384), (64, 210), (-254046, 41639), (-89140, 36820), (56032, 76), (24678, -7948), (-64146, 17211), (-724151, 540222), (-198362, 273448), (-566219, -1914555), (-336167, -744492), (-15578, 509572), (-1672624, -114680), (-805363, -334860), (-98814, -562892), (-73970, 3695335), (-189320, -1342864), (-93548, -1738509), (382146, 684457), (-26867, 900083), (281633, 410774), (1357266, 3198837), (-209872, 562443), (-437039, -1322982), (-152950, -226636), (-3544166, 2487938), (2324178, -5229398), (-2441601, 8927157)]
  QG := [(-97, 92), (-144, 47), (-102, -50), (-59, -89), (-40, -89), (6, -67), (70, -30), (67, -18), (46, -31), (58, -13), (30449, 6867), (27839, 21795), (3551, 26352), (-9566, 23151), (-12218, 19512), (79488, -18258), (93363, 9288), (41354, 288652), (-111708, 312707), (-199070, 134111), (-55046, 137718), (-122410, 146236), (-199103, 43792), (51498, -497429), (263040, -102515), (112454, 210178), (29176, 39749), (121406, 35217), (-26983, 97607), (-104489, -441306), (302000, -389947), (329955, 113063), (124271, 126974), (745184, -33048), (130539, 1113000)]
  psd := none
}

theorem leaf_56_ok : checkLeaf NUM_target DEN_target leaf_56 = true := by decide

def leaf_57 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨-1, 0, 1, -20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 10000000
  D_pqG := 10000000
  w0_num := 1935628
  M_base_num := 8648
  delta_M_num := 20
  wp_num := [0, 0, 0, 0, 0, 212830, 0, 0, 0, 0, 0, 409000, 0, 0, 0, 0, 0, 91546, 0, 0, 0, 0, 0, 5933, 0, 0, 0, 0, 0, 0, 0, 0, 0, 575, 0, 0]
  wm_num := [872424, 199082, 0, 0, 0, 0, 0, 88802, 0, 4653, 317091, 0, 0, 26733, 133997, 0, 0, 0, 0, 43443, 0, 0, 0, 0, 0, 0, 0, 0, 1193, 0, 0, 0, 0, 0, 0, 276]
  ur_num := [1548235, 218975, 0, 0, 0, 0, 0, -2219, 0, -5298, -574091, 0, 0, 50740, 77497, 0, 0, 0, 0, 69786, 0, 0, 0, 0, 0, 0, 0, 0, -1768, 0, 0, 0, 0, 0, 0, 81]
  vr_num := [804635, 332536, 0, 0, 0, 0, 0, 177590, 0, 7650, 269453, 0, 0, 16852, 256544, 0, 0, 0, 0, 51757, 0, 0, 0, 0, 0, 0, 0, 0, 1602, 0, 0, 0, 0, 0, 0, -545]
  ar_num := [0, 0, 0, 0, 0, -170264, 0, 0, 0, 0, 0, -818001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 425660, 0, 0, 0, 0, 0, -350572, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [1548235, 218975, 0, 0, 0, 170264, 0, -2219, 0, -5298, -574091, 818001, 0, 50740, 77497, 0, 0, 0, 0, 69786, 0, 0, 0, 0, 0, 0, 0, 0, -1768, 0, 0, 0, 0, 0, 0, 81]
  v_eff_num := [804635, 332536, 0, 0, 0, -425660, 0, 177590, 0, 7650, 269453, 350572, 0, 16852, 256544, 0, 0, 0, 0, 51757, 0, 0, 0, 0, 0, 0, 0, 0, 1602, 0, 0, 0, 0, 0, 0, -545]
  PKr := [-6535, -16135, -17109, -15157, -3685, 17806, 47884, 52855, 39822, -5947, -82333, -179298, -134872, 1035, 284213, 689991, 128600, -949781, -790608, -366062, 1346898, 1286664, 356642, -2793645, 877041, -833602, 125587, 1410990, 1103488, -593374, -939814, -1736044, -928320, 2960682, 5891398, -10428321, 4223538]
  QKr := []
  PG := [(183, 173), (-492, -1220), (-492, 317), (-639, 421), (757, -1669), (-1505, 42), (514, -1008), (-1041, -1386), (-986, 4796), (2865, 124), (3513, -845), (-6516, 3295), (5050, 4690), (-3200, 1739), (3214, 3517), (-4129, 42), (-39326, 12422), (202987, 26599), (-9117, -93010), (-8978, -122748), (171117, 226603), (-13733, -252957), (551366, 595758), (386527, -370432), (-137559, -13946), (2133850, 328632), (-201561, 237972), (210080, -376714), (3507787, 2110009), (-1506926, -1119187), (2442519, 3066919), (-224294, -1744629), (219048, 3416364), (-1322473, 290522), (1102261, 77517), (-1166508, 2197497), (344796, -365708)]
  QG := [(-1252, -392), (-641, 999), (375, 164), (-462, -707), (-1112, 282), (-260, 427), (-255, 193), (3072, 4831), (4968, -1864), (-1539, -2194), (-839, 4099), (4760, 2310), (2695, -1194), (1125, -1154), (-400, -685), (-1157, 1021), (149085, -141150), (-88109, -165141), (-51813, 37819), (128950, -11730), (41139, -170951), (593225, -151438), (127045, -736312), (-296072, -86749), (1481213, -1509473), (-228032, -400330), (958121, 62647), (1217990, -1054476), (48452, -841500), (782775, 160939), (-60750, -1022929), (-145972, 512669), (918752, 357254), (531220, -1117247), (507780, -197334), (2446692, -928332)]
  psd := some {
    D_pqW := 10000000
    Wmax_num := -878
    sr_num := [143, 145, 0, 0, 0, 0, 0, 6, 0, 1, 1, 0, 0, 137, 21, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    pr_num := [10246, -10061, 0, 0, 0, 0, 0, 1824, 0, 74, -213, 0, 0, 1220, -3978, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    qr_num := [-42000, 18654, 0, 0, 0, 0, 0, -1802, 0, -39, 47, 0, 0, -7541, 5357, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    PW := [(299786, 229950), (-395473, -185260), (364464, 80535), (-409095, 39507), (330609, -48589), (-315438, 209338), (257952, -181309), (-257090, 150826), (125667, -263177), (-148840, 187799), (-13177, -254197), (-15754, 192413), (-48757, -162941), (1193611, 726516), (-2314932, -1066519), (1371061, 354861)]
    QW := [(-79374, -66729), (34966, -15234), (-63289, -35203), (52554, -42057), (-39086, -23054), (47623, -76105), (-26524, -21354), (39863, -60803), (-1956, 12882), (31875, -41872), (29202, 24289), (29417, -35622), (42840, 2573), (-274137, -217296), (380281, 80467)]
  }
}

theorem leaf_57_ok : checkLeaf NUM_target DEN_target leaf_57 = true := by decide

def leaf_58 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨-1, 0, 1, -20, -21, 29⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 195937
  M_base_num := 7419
  delta_M_num := 2082
  wp_num := [0, 0, 0, 0, 0, 841045, 0, 0, 0, 0, 0, 1163248, 0, 0, 0, 0, 0, 0, 55467, 0, 0, 0, 0, 2896, 0, 0, 831, 0, 0, 0, 0, 0, 0, 0, 0, 161]
  wm_num := [0, 0, 0, 0, 781893, 0, 0, 0, 0, 0, 1030348, 0, 0, 318695, 0, 0, 0, 0, 0, 0, 29870, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 396, 0, 0, 0]
  ur_num := [0, 0, 0, 0, -803946, 0, 0, 0, 0, 0, -1874240, 0, 0, 555372, 0, 0, 0, 0, 0, 0, 6560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 767, 0, 0, 0]
  vr_num := [0, 0, 0, 0, 1341303, 0, 0, 0, 0, 0, 853558, 0, 0, -311476, 0, 0, 0, 0, 0, 0, 59310, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0]
  ar_num := [0, 0, 0, 0, 0, -2126012, 0, 0, 0, 0, 0, -2326497, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 298115, 0, 0, 0, 0, 0, -997070, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 0, 0, -803946, 2126012, 0, 0, 0, 0, -1874240, 2326497, 0, 555372, 0, 0, 0, 0, 0, 0, 6560, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 767, 0, 0, 0]
  v_eff_num := [0, 0, 0, 0, 1341303, -298115, 0, 0, 0, 0, 853558, 997070, 0, -311476, 0, 0, 0, 0, 0, 0, 59310, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0]
  PKr := [31, 45, 87, 36, 39, -55, -118, -233, -284, -171, -83, 169, 957, 1505, 2396, -2855, -4933, -1926, -2038, 4628, 11210, 23319, -32342, -55176, 88076, -62433, 63012, -42077, 52212, -97547, 81287, -65478, 60902, -36943, 78645, -114334, 51762]
  QKr := [-27, -43, -68, -9, 17, 78, 105, 162, 188, 55, -65, -249, -842, -1254, -1729, 3160, 6057, 1548, -2358, -7836, -9773, -15966, 33567, 64578, -78885, -4346, -42685, 68902, -3321, 47828, -71664, -1100, -32289, 92343, -44752]
  PG := [(-19, 23), (4, 13), (12, 9), (11, -1), (6, -5), (7, -1), (7, -10), (4, -12), (-8, -16), (-16, -6), (-12, 6), (-4, 8), (-2103, -714), (-826, 612), (-330, 1076), (347, 766), (554, 320), (241, 450), (893, 249), (2599, 23743), (10289, 4615), (-59081, 60261), (11407, -41259), (4160, 7174), (-673, 605), (-40, -3920), (12685, 12188), (-21771, 57254), (-3199, -16190), (2807, -3950), (576, 4398), (8845, 6277), (36498, -35852), (-24457, 86867)]
  QG := [(7, -1), (5, -5), (2, -4), (2, -3), (1, -4), (0, 0), (-2, -1), (-4, 1), (-2, 5), (2, 4), (2, 3), (6, 3), (242, 513), (485, 262), (320, 6), (275, 53), (288, -49), (1, 15), (55, -148), (3874, -4803), (163, -5840), (22506, -1131), (4695, -1638), (1786, 4931), (11165, 1432), (3536, -1777), (3204, 12194), (14907, -10353), (236, -1232), (7921, 6844), (12468, -5955), (1893, -498), (11499, 19849)]
  psd := none
}

theorem leaf_58_ok : checkLeaf NUM_target DEN_target leaf_58 = true := by decide

def leaf_59 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -1, 0, 1⟩, none, none, none, none, none, some ⟨-20, -21, 29, 0, -1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 466680
  M_base_num := 8537
  delta_M_num := 1775
  wp_num := [0, 0, 0, 0, 151017, 47527, 0, 0, 0, 0, 0, 1249797, 0, 0, 0, 0, 0, 64415, 0, 0, 0, 0, 0, 40495, 0, 0, 0, 0, 0, 8572, 0, 0, 0, 0, 0, 1843]
  wm_num := [0, 215724, 160110, 0, 0, 0, 0, 0, 0, 0, 711565, 0, 625886, 0, 0, 0, 0, 0, 0, 32360, 0, 0, 32529, 0, 0, 0, 0, 15033, 0, 0, 0, 0, 0, 0, 2967, 0]
  ur_num := [0, 257013, 77807, 0, 0, 0, 0, 0, 0, 0, -1421414, 0, 840638, 0, 0, 0, 0, 0, 0, 33273, 0, 0, -20451, 0, 0, 0, 0, -29739, 0, 0, 0, 0, 0, 0, 5925, 0]
  vr_num := [0, 346542, 310623, 0, 0, 0, 0, 0, 0, 0, -69830, 0, -927501, 0, 0, 0, 0, 0, 0, 55512, 0, 0, 61699, 0, 0, 0, 0, 4411, 0, 0, 0, 0, 0, 0, -291, 0]
  ar_num := [0, 0, 0, 0, 0, -95054, 0, 0, 0, 0, 0, -999838, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 95054, 0, 0, 0, 0, 0, -2499595, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 257013, 77807, 0, 0, 95054, 0, 0, 0, 0, -1421414, 999838, 840638, 0, 0, 0, 0, 0, 0, 33273, 0, 0, -20451, 0, 0, 0, 0, -29739, 0, 0, 0, 0, 0, 0, 5925, 0]
  v_eff_num := [0, 346542, 310623, 0, 0, -95054, 0, 0, 0, 0, -69830, 2499595, -927501, 0, 0, 0, 0, 0, 0, 55512, 0, 0, 61699, 0, 0, 0, 0, 4411, 0, 0, 0, 0, 0, 0, -291, 0]
  PKr := [426, 142, 86, -436, -774, -1352, 389, 2045, 1695, 797, -1633, -4943, 838, -834, 4150, 5171, 1602, -7744, -5563, -5937, 4893, 16701, 37579, -97177, 64096, -38708, 45540, -30166, 32239, -34925, 21313, -40376, 42622, -23382, 65493, -95733, 43291]
  QKr := [221, -11, -49, -265, -305, -453, 633, 1158, 293, -447, -1219, -2125, 1901, 519, 2000, 984, -1332, -4400, -672, -497, 4922, 6915, 14950, -60340, 45286, -14472, 26047, -24015, 14928, -28770, 18775, -10358, 46332, -58221, 22429]
  PG := [(-67, 258), (162, 54), (66, -98), (-66, -33), (-12, 84), (105, 28), (71, -90), (175, -1437), (-917, -218), (-301, 537), (376, 88), (41, -555), (-2986, -1919), (-1607, 2127), (1052, 1690), (-1785, 170), (-538, 1287), (395, 1506), (692, 1063), (875, 959), (1219, -565), (613, -528), (29449, 48450), (-86444, -6679), (19659, -8127), (-2393, -408), (-3954, 3018), (-1600, 5193), (3957, 4056), (4605, 2754), (7208, -3505), (4250, -7829), (-6969, -5234), (-21144, 5556), (47630, -43036), (4370, 84495)]
  QG := [(46, -49), (-2, -62), (-15, -19), (15, -13), (13, -38), (-7, -38), (-20, -27), (-225, 268), (46, 312), (90, 71), (-83, 68), (-39, 200), (383, 910), (807, 359), (365, -102), (743, 409), (950, 75), (639, -162), (530, -44), (484, -562), (11, -221), (287, -76), (-455, -14589), (18173, 3462), (8441, 27), (4919, 1809), (7620, 2368), (7076, -1567), (4050, -65), (6607, -1571), (2944, -2761), (2698, 1339), (7635, 632), (12106, -4062), (11125, 18215)]
  psd := none
}

theorem leaf_59_ok : checkLeaf NUM_target DEN_target leaf_59 = true := by decide

def leaf_60 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, 1, 1, -20, 21, 29⟩, none, none, none, none, none, some ⟨0, -1, 1, 1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 155668
  M_base_num := 8421
  delta_M_num := 1427
  wp_num := [0, 0, 0, 0, 0, 401591, 0, 0, 0, 0, 0, 363687, 0, 0, 0, 0, 0, 67543, 0, 0, 0, 0, 0, 10189, 0, 0, 0, 0, 0, 0, 0, 836, 0, 0, 0, 0]
  wm_num := [0, 0, 0, 254890, 72238, 0, 0, 0, 287385, 0, 0, 0, 181956, 76708, 0, 0, 0, 0, 6724, 37390, 0, 0, 0, 0, 0, 0, 3822, 0, 0, 0, 0, 0, 0, 0, 281, 0]
  ur_num := [0, 0, 0, -123866, -61771, 0, 0, 0, -245746, 0, 0, 0, 363474, 131588, 0, 0, 0, 0, -4530, -38444, 0, 0, 0, 0, 0, 0, 7197, 0, 0, 0, 0, 0, 0, 0, -507, 0]
  vr_num := [0, 0, 0, 494502, 130604, 0, 0, 0, 519585, 0, 0, 0, 13756, 78871, 0, 0, 0, 0, 12660, 64140, 0, 0, 0, 0, 0, 0, 2575, 0, 0, 0, 0, 0, 0, 0, 240, 0]
  ar_num := [0, 0, 0, 0, 0, -321273, 0, 0, 0, 0, 0, 727374, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 803183, 0, 0, 0, 0, 0, -727374, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 0, -123866, -61771, 321273, 0, 0, -245746, 0, 0, -727374, 363474, 131588, 0, 0, 0, 0, -4530, -38444, 0, 0, 0, 0, 0, 0, 7197, 0, 0, 0, 0, 0, 0, 0, -507, 0]
  v_eff_num := [0, 0, 0, 494502, 130604, -803183, 0, 0, 519585, 0, 0, 727374, 13756, 78871, 0, 0, 0, 0, 12660, 64140, 0, 0, 0, 0, 0, 0, 2575, 0, 0, 0, 0, 0, 0, 0, 240, 0]
  PKr := [-92, -123, -212, -17, 40, 327, 587, 788, -442, -845, -2296, -238, 43, 3455, 6569, -3033, -9042, 853, -6723, 5367, 21625, 8633, -52728, 26404, -15602, 28045, -6275, 24233, -59796, 32222, -15652, 21325, -2661, 21459, -55549, 30700]
  QKr := [63, 91, 111, -66, -126, -223, -283, -400, 528, 973, 1393, -645, -1234, -2471, -3273, 3545, 9640, -1269, -4672, -4923, -10061, -3741, 45742, -9037, -23884, -31428, 35934, 1729, 34278, -41541, -13645, 3623, 35734, -20976]
  PG := [(-18, -21), (-8, -5), (0, 6), (4, 3), (5, -5), (-6, -3), (-10, 9), (4, 5), (-10, 376), (48, 113), (49, -65), (-4, -64), (-92, -1), (36, 86), (182, 6), (-3570, -1056), (-2074, -66), (43, 647), (741, 253), (415, -1007), (-901, -93), (-2624, 9134), (5281, 20754), (-37981, -21750), (-14432, -9696), (545, 5107), (-23050, 2276), (4368, -5684), (1483, -394), (30822, 18353), (3824, -10832), (-26042, -10528), (1727, -2788), (-890, 18100), (3801, -66043), (46375, 91781)]
  QG := [(2, 4), (2, 4), (2, 3), (1, 2), (0, 3), (0, 2), (3, 1), (3, 1), (14, -55), (18, -59), (8, -40), (8, -32), (27, -26), (16, -26), (-25, -32), (489, 202), (658, 299), (542, 183), (433, 132), (316, 325), (336, 284), (957, -1170), (938, -4100), (6713, 1058), (6612, 3440), (5599, 1843), (9537, 2705), (6372, 5300), (3419, 3354), (238, -3065), (3248, -1242), (7109, 2627), (5300, 2121), (8569, -1834), (9369, 12680)]
  psd := none
}

theorem leaf_60_ok : checkLeaf NUM_target DEN_target leaf_60 = true := by decide

def leaf_61 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨-20, 21, 29, -1, 0, 1⟩, none, none, none, none, none, some ⟨0, -1, 1, 1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 117904
  M_base_num := 8421
  delta_M_num := 1453
  wp_num := [0, 0, 0, 0, 0, 486056, 0, 0, 0, 0, 0, 214312, 0, 0, 0, 0, 70026, 0, 0, 0, 0, 0, 0, 3160, 0, 0, 0, 0, 0, 0, 0, 0, 142, 0, 0, 0]
  wm_num := [0, 0, 0, 127629, 250108, 0, 0, 92988, 171781, 0, 0, 0, 0, 160810, 0, 0, 0, 0, 27902, 0, 0, 0, 0, 0, 0, 0, 1047, 0, 0, 0, 0, 0, 0, 0, 0, 47]
  ur_num := [0, 0, 0, -62022, -297978, 0, 0, -62653, -176626, 0, 0, 0, 0, 236586, 0, 0, 0, 0, -47863, 0, 0, 0, 0, 0, 0, 0, 1405, 0, 0, 0, 0, 0, 0, 0, 0, -5]
  vr_num := [0, 0, 0, 247607, 401777, 0, 0, 175103, 294682, 0, 0, 0, 0, 217705, 0, 0, 0, 0, 28688, 0, 0, 0, 0, 0, 0, 0, 1550, 0, 0, 0, 0, 0, 0, 0, 0, -93]
  ar_num := [0, 0, 0, 0, 0, -972113, 0, 0, 0, 0, 0, 428624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, 416620, 0, 0, 0, 0, 0, -428624, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 0, -62022, -297978, 972113, 0, -62653, -176626, 0, 0, -428624, 0, 236586, 0, 0, 0, 0, -47863, 0, 0, 0, 0, 0, 0, 0, 1405, 0, 0, 0, 0, 0, 0, 0, 0, -5]
  v_eff_num := [0, 0, 0, 247607, 401777, -416620, 0, 175103, 294682, 0, 0, 428624, 0, 217705, 0, 0, 0, 0, 28688, 0, 0, 0, 0, 0, 0, 0, 1550, 0, 0, 0, 0, 0, 0, 0, 0, -93]
  PKr := [-15, -20, -39, -4, -1, 64, 94, 149, 146, -172, -319, -808, -68, -66, 1396, 2033, 3287, -5493, -8215, 1312, 2277, 22386, -11338, -7562, -8984, -8802, 22525, 13606, 8691, -65627, 59786, -50334, 47840, -23992, 40895, -65358, 32023]
  QKr := [12, 16, 25, -13, -20, -52, -58, -83, -75, 218, 332, 558, -261, -408, -1132, -1276, -1833, 5640, 8452, -4119, -9881, -19346, 20738, 21362, -1763, -14784, -28379, 11709, 12094, 49823, -56622, -1162, -18450, 54971, -26811]
  PG := [(4, -2), (1, -1), (0, 0), (0, 0), (0, 0), (0, 0), (-2, -1), (0, 1), (0, 2), (-46, 89), (-11, 36), (6, 5), (3, 3), (-7, -1), (7, 7), (36, -13), (-6, -23), (-2077, -1700), (-902, -508), (-138, 135), (-56, 45), (7, -217), (-6175, 14166), (-1172, 6700), (-24377, -11747), (-9272, -3514), (-1657, 1248), (-15048, -1302), (-8982, -4876), (-6487, -588), (31999, 44861), (-6642, 817), (-15618, -10857), (3519, -4338), (-6627, 17015), (-12954, -61769), (47908, 93202)]
  QG := [(-1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (8, -10), (11, -8), (9, -5), (8, -6), (11, -3), (9, 1), (-1, 2), (-1, -1), (203, 272), (154, 346), (92, 262), (98, 256), (15, 324), (1112, -1301), (1616, -1398), (4133, 1418), (3669, 2456), (3195, 2187), (4740, 3581), (3420, 5607), (1485, 4600), (-1233, -3982), (3527, -2851), (4607, 1723), (1724, 963), (5795, -2969), (8901, 9928)]
  psd := none
}

theorem leaf_61_ok : checkLeaf NUM_target DEN_target leaf_61 = true := by decide

def leaf_62 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨-1, 0, 1, 0, -1, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 267027
  M_base_num := 7806
  delta_M_num := 1220
  wp_num := [0, 0, 0, 0, 0, 645852, 0, 0, 0, 0, 0, 71355, 0, 0, 0, 0, 0, 17573, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 541, 0, 0, 0, 0, 625]
  wm_num := [0, 0, 0, 437627, 74597, 0, 0, 317877, 0, 0, 0, 0, 0, 0, 0, 36911, 0, 0, 0, 0, 0, 0, 0, 1325, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 916, 0]
  ur_num := [0, 0, 0, -374219, -127967, 0, 0, 631788, 0, 0, 0, 0, 0, 0, 0, -71609, 0, 0, 0, 0, 0, 0, 0, -1132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1230, 0]
  vr_num := [0, 0, 0, 791219, 76700, 0, 0, -63694, 0, 0, 0, 0, 0, 0, 0, 17937, 0, 0, 0, 0, 0, 0, 0, 2394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1357, 0]
  ar_num := [0, 0, 0, 0, 0, -1291704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, -1291704, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 0, -374219, -127967, 1291704, 0, 631788, 0, 0, 0, 0, 0, 0, 0, -71609, 0, 0, 0, 0, 0, 0, 0, -1132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1230, 0]
  v_eff_num := [0, 0, 0, 791219, 76700, 1291704, 0, -63694, 0, 0, 0, 0, 0, 0, 0, 17937, 0, 0, 0, 0, 0, 0, 0, 2394, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1357, 0]
  PKr := [186, -85, 193, -191, 0, -243, -53, -117, -22, 252, 240, 623, -103, 263, -833, -756, -1564, -1548, 3447, 3719, 1325, 2208, -6995, -10597, 497, -961, 20903, 28092, -36279, -34488, 32367, -14022, 19028, 20979, -8542, -49198, 33627]
  QKr := [126, -74, 62, -152, 49, -105, -32, 27, -32, 221, 104, 274, -224, -34, -447, -317, -752, -609, 3039, 2628, -1119, -1695, -4259, -3688, 2804, 3030, 13776, 11183, -33685, -30767, 41947, 27879, -15157, -36268, 22720]
  PG := [(30, -80), (-14, -16), (-30, 21), (-18, 6), (-1, 0), (-27, 20), (-10, 46), (33, -17), (30, -36), (4, -5), (5, -16), (22, -179), (-26, -51), (-65, 75), (-41, 59), (-5, -15), (-32, 52), (25, 104), (61, -32), (2862, -2138), (-103, -907), (-1467, 33), (-722, -321), (-66, -70), (-1399, 167), (-1410, 1459), (1470, 169), (-24478, 13229), (175, 7500), (-65347, -32454), (-5037, 8789), (22814, -13082), (4203, 18480), (-15712, 1087), (47381, 3050), (-79790, 51563)]
  QG := [(-11, 10), (-8, 11), (-2, 1), (-1, 7), (-3, 5), (-6, 1), (6, -12), (-3, -9), (-2, 4), (-8, -5), (-6, 0), (-18, 19), (-17, 30), (-2, 2), (-1, 5), (0, 7), (-9, -3), (6, -31), (-4, -26), (-592, 89), (-532, 212), (-105, -22), (-220, 225), (-226, 100), (-220, -103), (461, -285), (109, -369), (4961, 93), (4503, -1523), (9770, 11537), (11791, 6954), (-2565, 8671), (7096, 8449), (999, 7790), (-7977, 14273)]
  psd := none
}

theorem leaf_62_ok : checkLeaf NUM_target DEN_target leaf_62 = true := by decide

def leaf_63 : LeafCert := {
  cones := [none, none, none, none, none, some ⟨0, -1, 1, 1, 0, 1⟩, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none]
  D_pqK := 100000
  D_pqG := 100000
  w0_num := 320304
  M_base_num := 7297
  delta_M_num := 2249
  wp_num := [0, 0, 0, 0, 0, 670077, 0, 0, 0, 82491, 0, 0, 0, 0, 0, 0, 0, 15145, 0, 0, 0, 0, 0, 5780, 0, 0, 0, 0, 0, 0, 0, 0, 458, 0, 0, 0]
  wm_num := [0, 0, 340138, 7173, 0, 0, 553200, 0, 0, 0, 0, 0, 0, 0, 22250, 0, 0, 0, 0, 0, 0, 9883, 0, 0, 0, 0, 0, 0, 1020, 0, 0, 0, 0, 0, 0, 143]
  ur_num := [0, 0, 78694, -7375, 0, 0, 1009740, 0, 0, 0, 0, 0, 0, 0, 38168, 0, 0, 0, 0, 0, 0, 17868, 0, 0, 0, 0, 0, 0, 1843, 0, 0, 0, 0, 0, 0, 42]
  vr_num := [0, 0, 674993, 12304, 0, 0, 449951, 0, 0, 0, 0, 0, 0, 0, 22877, 0, 0, 0, 0, 0, 0, 8451, 0, 0, 0, 0, 0, 0, 872, 0, 0, 0, 0, 0, 0, -282]
  ar_num := [0, 0, 0, 0, 0, 1340154, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  br_num := [0, 0, 0, 0, 0, -1340154, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  u_eff_num := [0, 0, 78694, -7375, 0, -1340154, 1009740, 0, 0, 0, 0, 0, 0, 0, 38168, 0, 0, 0, 0, 0, 0, 17868, 0, 0, 0, 0, 0, 0, 1843, 0, 0, 0, 0, 0, 0, 42]
  v_eff_num := [0, 0, 674993, 12304, 0, 1340154, 449951, 0, 0, 0, 0, 0, 0, 0, 22877, 0, 0, 0, 0, 0, 0, 8451, 0, 0, 0, 0, 0, 0, 872, 0, 0, 0, 0, 0, 0, -282]
  PKr := [-39, -66, -117, -31, 25, 194, 330, 208, 63, -309, -715, -1127, 331, 1377, 1134, 1190, -677, -3130, -1656, -694, 3004, 2928, 4572, -1252, -6193, -14557, 2465, 14111, 47588, -73162, 26681, -36904, 50757, -15938, 37655, -73649, 36979]
  QKr := [21, 25, 36, -27, -31, -77, -104, 1, 53, 176, 229, 357, -548, -808, 103, 157, 390, 1068, 248, -587, -2079, 291, -1000, 1330, 3246, 5443, -6523, -9689, -17237, 58277, -28950, -3093, -30478, 49372, -19904]
  PG := [(-10, 12), (3, 1), (4, -2), (1, -6), (0, -4), (-4, -8), (-9, 0), (-54, -85), (-6, 30), (13, 32), (43, 18), (29, -4), (50, -10), (9, -55), (-676, -861), (-162, 232), (63, 356), (388, 188), (334, 90), (607, -142), (117, -698), (-1838, -1837), (-923, 634), (-47, 1132), (801, 783), (1344, 533), (1677, -660), (36, -2111), (-1783, 116), (-36315, -49222), (94571, -11523), (-11588, 2605), (-5683, 6160), (674, -129), (3423, -1936), (43334, 55634), (-90075, -613)]
  QG := [(3, -3), (1, -2), (0, -2), (0, -1), (0, 0), (1, 1), (4, 2), (14, 26), (14, 13), (13, 5), (3, -1), (-1, -1), (-9, 6), (-18, 23), (124, 260), (146, 157), (148, 61), (59, 5), (11, -27), (-106, 44), (-192, 255), (206, 724), (398, 486), (435, 174), (273, -43), (32, -176), (-352, 82), (-471, 660), (-30, 550), (7425, 14353), (-18561, 11038), (-9585, 10180), (-7866, 10237), (-7051, 10205), (-5289, 15013), (-22969, 3034)]
  psd := none
}

theorem leaf_63_ok : checkLeaf NUM_target DEN_target leaf_63 = true := by decide

/-! ## Section 7: Master Adaptive Dual-Cone Theorem `erdos791_record_tight` -/

theorem erdos791_record_tight :
    ∃ N0 : Nat, ∀ (n : Nat) (A : List Nat),
      n ≥ N0 →
      A.Nodup →
      (∀ m : Nat, m ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = m) →
      100000 * n ≤ 43234 * (A.length * A.length) := by
  refine ⟨3000000000000, ?_⟩
  intro n A hn hnd hcov
  by_cases hbig : 3 * n ≤ A.length * A.length
  · omega
  · let A' := A.filter (fun a => decide (a ≤ n))
    have hnd' : A'.Nodup := hnd.filter _
    have hlen_le : A'.length ≤ A.length := List.length_filter_le _ _
    have hA'_le : ∀ a ∈ A', a ≤ n := by
      intro a ha; exact decide_eq_true_eq.mp (List.mem_filter.mp ha).2
    have hcov' : ∀ m : Nat, m ≤ n → ∃ a ∈ A', ∃ b ∈ A', a + b = m := by
      intro m hm
      rcases hcov m hm with ⟨a, ha, b, hb, hab⟩
      exact ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true (by omega)⟩,
             b, List.mem_filter.mpr ⟨hb, decide_eq_true (by omega)⟩, hab⟩
    let kNat := A'.length
    have hk_sq_lt : kNat * kNat < 3 * n := by
      have h1 : kNat * kNat ≤ A.length * A.length := Nat.mul_le_mul hlen_le hlen_le; omega
    have hk_small : 1000000 * kNat ≤ n := by
      by_cases hle : 1000000 * kNat ≤ n
      · exact hle
      · exfalso
        have hgt : n < 1000000 * kNat := by omega
        have h1 : n * n < (1000000 * kNat) * (1000000 * kNat) := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
        have h2 : (1000000 * kNat) * (1000000 * kNat) = 1000000000000 * (kNat * kNat) := by
          have := Nat.mul_assoc 1000000 kNat (1000000 * kNat)
          have := Nat.mul_comm kNat 1000000; grind
        have h3 : 3000000000000 * n ≤ n * n := Nat.mul_le_mul_right n hn
        omega
    let repCount := fun m => (A'.flatMap (fun a => A'.map (fun b => a + b))).count m
    let twoA := fun m => if decide (m ≤ n) && A'.any (fun a => decide (2 * a = m)) then 1 else 0
    let nu := fun m => if m ≤ n then repCount m + twoA m - 2 else repCount m
    have hsum_rep : sumRangeNat repCount (2 * n + 1) = kNat * kNat := by
      have hfm_bd : ∀ x ∈ A'.flatMap (fun a => A'.map (fun b => a + b)), x < 2 * n + 1 := by
        intro x hx
        rcases List.mem_flatMap.mp hx with ⟨a, ha, hmb⟩
        rcases List.mem_map.mp hmb with ⟨b, hb, hab⟩
        have := hA'_le a ha; have := hA'_le b hb; omega
      have hhist := histogram_sumRangeNat (2 * n + 1) (A'.flatMap (fun a => A'.map (fun b => a + b))) hfm_bd
      have hlen_fm : (A'.flatMap (fun a => A'.map (fun b => a + b))).length = kNat * kNat := by
        have hgo : ∀ L : List Nat, (L.flatMap (fun a => A'.map (fun b => a + b))).length = L.length * A'.length := by
          intro L; induction L with
          | nil => simp
          | cons a rest ih => simp [List.flatMap_cons, List.length_append, ih, Nat.succ_mul, Nat.add_comm]
        exact hgo A'
      rw [hlen_fm] at hhist; exact hhist
    have hsum_twoA : sumRangeNat twoA (2 * n + 1) ≤ kNat := by
      have hmap_bd : ∀ x ∈ A'.map (fun a => 2 * a), x < 2 * n + 1 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨a, ha, h2a⟩; have := hA'_le a ha; omega
      have hhist := histogram_sumRangeNat (2 * n + 1) (A'.map (fun a => 2 * a)) hmap_bd
      have hle_pt : ∀ m, twoA m ≤ (A'.map (fun a => 2 * a)).count m := by
        intro m; unfold twoA
        by_cases hc : (decide (m ≤ n) && A'.any (fun a => decide (2 * a = m))) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
          rcases hc.2 with ⟨a, ha, h2a⟩
          exact count_ge_one_of_mem (List.mem_map.mpr ⟨a, ha, h2a⟩)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; omega
      have hsum_le : ∀ N, sumRangeNat twoA N ≤ sumRangeNat (fun m => (A'.map (fun a => 2 * a)).count m) N := by
        intro N; induction N with
        | zero => simp [sumRangeNat]
        | succ N' ihN => simp only [sumRangeNat]; have := hle_pt N'; omega
      have h1 := hsum_le (2 * n + 1); rw [hhist, List.length_map] at h1; exact h1
    have hge2 : ∀ m ≤ n, 2 ≤ repCount m + twoA m := by
      intro m hm; rcases hcov' m hm with ⟨a, ha, b, hb, hab⟩
      by_cases heq : a = b
      · subst heq
        have h1 : 1 ≤ repCount m := count_ge_one_of_mem (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨a, ha, hab⟩⟩)
        have h2 : twoA m = 1 := by
          unfold twoA
          have hcond : (decide (m ≤ n) && A'.any (fun x => decide (2 * x = m))) = true := by
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]; exact ⟨hm, ⟨a, ha, by omega⟩⟩
          simp [hcond]
        omega
      · have h2 : 2 ≤ repCount m := count_flatMap_add_ge_two hnd' ha hb heq hab; omega
    have hrep_id : ∀ m ≤ 2 * n,
        ((repCount m : Nat) : Rat)
        = (if m ≤ n then (2 : Rat) else 0) + (nu m : Rat) - (if m ≤ n then (twoA m : Rat) else 0) := by
      intro m _
      by_cases hmn : m ≤ n
      · simp only [hmn, ↓reduceIte, nu]
        have h2 := hge2 m hmn
        have hnat : repCount m + twoA m = 2 + (repCount m + twoA m - 2) := by omega
        have hrat : ((repCount m + twoA m : Nat) : Rat) = ((2 + (repCount m + twoA m - 2) : Nat) : Rat) := congrArg (fun x : Nat => (x : Rat)) hnat
        rw [natCast_add_rat, natCast_add_rat] at hrat
        have h2c : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2c] at hrat; grind
      · simp only [hmn, ↓reduceIte, nu]; grind
    have hsumNu_nat : sumRangeNat nu (2 * n + 1) + 2 * (n + 1) = kNat * kNat + sumRangeNat twoA (2 * n + 1) := by
      have hpt : ∀ m, nu m + (if m ≤ n then 2 else 0) = repCount m + twoA m := by
        intro m
        by_cases hmn : m ≤ n
        · simp only [nu, hmn, ↓reduceIte]; have := hge2 m hmn; omega
        · have htwo0 : twoA m = 0 := by unfold twoA; simp [decide_eq_false hmn]
          simp only [nu, hmn, ↓reduceIte, htwo0]
      have hsum_add : ∀ (f g : Nat → Nat) (N : Nat),
          sumRangeNat (fun m => f m + g m) N = sumRangeNat f N + sumRangeNat g N := by
        intro f g N; induction N with
        | zero => rfl
        | succ N' ihN => simp only [sumRangeNat, ihN]; omega
      have h1 : sumRangeNat (fun m => nu m + if m ≤ n then 2 else 0) (2 * n + 1)
              = sumRangeNat (fun m => repCount m + twoA m) (2 * n + 1) := by
        rw [show (fun m => nu m + if m ≤ n then 2 else 0) = (fun m => repCount m + twoA m) from funext hpt]
      rw [hsum_add, hsum_add, hsum_rep] at h1
      have h2sum : sumRangeNat (fun m => if m ≤ n then 2 else 0) (2 * n + 1) = 2 * (n + 1) := by
        have hlo : ∀ j, j ≤ n + 1 → sumRangeNat (fun m => if m ≤ n then 2 else 0) j = 2 * j := by
          intro j hj; induction j with
          | zero => rfl
          | succ j' ihj =>
            simp only [sumRangeNat, ihj (by omega)]
            have hle : j' ≤ n := by omega
            simp [hle]; omega
        have hhi : ∀ c, sumRangeNat (fun m => if m ≤ n then 2 else 0) (n + 1 + c) = 2 * (n + 1) := by
          intro c; induction c with
          | zero => simpa using hlo (n + 1) (Nat.le_refl _)
          | succ c' ihc =>
            have hs : n + 1 + (c' + 1) = (n + 1 + c') + 1 := by omega
            rw [hs, sumRangeNat, ihc]
            have hgt : ¬(n + 1 + c' ≤ n) := by omega
            simp [hgt]
        have heq : 2 * n + 1 = n + 1 + n := by omega
        rw [heq]; exact hhi n
      rw [h2sum] at h1; exact h1
    have hsumNu_rat : ((sumRangeNat nu (2 * n + 1) : Nat) : Rat)
                    ≤ (kNat : Rat) * (kNat : Rat) + (kNat : Rat) - 2 * (n : Rat) := by
      have hleN : sumRangeNat nu (2 * n + 1) + 2 * n ≤ kNat * kNat + kNat := by omega
      have hleR := natCast_le_natCast hleN
      rw [natCast_add_rat, natCast_add_rat, natCast_mul_rat, natCast_mul_rat] at hleR
      have h2c : ((2 : Nat) : Rat) = (2 : Rat) := rfl; rw [h2c] at hleR; grind
    have hn1M : 1000000 ≤ n := by omega
    have hn100M : 100000000 ≤ n := by omega
    let F := fun r => sumListQi A' (fun a => (Qi.smul (rhoN n) ((zetaN n).pow r)).pow a)
    have hLeaf : ∀ (cert : LeafCert),
        checkLeaf NUM_target DEN_target cert = true →
        conesHold F 1 cert.cones →
        100000 * n ≤ 43234 * (A.length * A.length) := by
      intro cert hchk hcones
      have hfin := leaf_proves_bound (NUM := 43234) (DEN := 100000) (by omega) hn1M hn100M A' hA'_le hk_small nu twoA hsum_twoA hrep_id hsumNu_rat cert hchk hcones
      have hmul_le : A'.length * A'.length ≤ A.length * A.length := Nat.mul_le_mul hlen_le hlen_le
      omega
    rcases split4_cases (F 6 * F 6) with hq_6_1_0 | hq_6_1_1 | hq_6_1_2 | hq_6_1_3
    ·
      rcases bisect_cases (21 : Int) (20 : Int) hq_6_1_0 with hbL_6_2 | hbR_6_2
      ·
        exact hLeaf leaf_0 leaf_0_ok ⟨hbL_6_2, trivial⟩
      ·
        rcases split4_rot_cases (F 12 * F 12) with hq_12_3_0 | hq_12_3_1 | hq_12_3_2 | hq_12_3_3
        ·
          rcases bisect_cases (0 : Int) (1 : Int) hq_12_3_0 with hbL_12_4 | hbR_12_4
          ·
            rcases bisect_cases (5 : Int) (12 : Int) hbR_6_2 with hbL_6_5 | hbR_6_5
            ·
              exact hLeaf leaf_1 leaf_1_ok ⟨hbL_6_5, ⟨hbL_12_4, trivial⟩⟩
            ·
              rcases split4_rot_cases (F 18 * F 18) with hq_18_6_0 | hq_18_6_1 | hq_18_6_2 | hq_18_6_3
              ·
                rcases bisect_cases (20 : Int) (99 : Int) hbR_6_5 with hbL_6_7 | hbR_6_7
                ·
                  rcases bisect_cases (-15 : Int) (112 : Int) hq_18_6_0 with hbL_18_8 | hbR_18_8
                  ·
                    exact hLeaf leaf_2 leaf_2_ok ⟨hbL_6_7, ⟨hbL_12_4, ⟨hbL_18_8, trivial⟩⟩⟩
                  ·
                    exact hLeaf leaf_3 leaf_3_ok ⟨hbL_6_7, ⟨hbL_12_4, ⟨hbR_18_8, trivial⟩⟩⟩
                ·
                  rcases split4_rot_cases (F 24 * F 24) with hq_24_9_0 | hq_24_9_1 | hq_24_9_2 | hq_24_9_3
                  ·
                    exact hLeaf leaf_4 leaf_4_ok ⟨hbR_6_7, ⟨hbL_12_4, ⟨hq_18_6_0, ⟨hq_24_9_0, trivial⟩⟩⟩⟩
                  ·
                    exact hLeaf leaf_5 leaf_5_ok ⟨hbR_6_7, ⟨hbL_12_4, ⟨hq_18_6_0, ⟨hq_24_9_1, trivial⟩⟩⟩⟩
                  ·
                    exact hLeaf leaf_6 leaf_6_ok ⟨hbR_6_7, ⟨hbL_12_4, ⟨hq_18_6_0, ⟨hq_24_9_2, trivial⟩⟩⟩⟩
                  ·
                    exact hLeaf leaf_7 leaf_7_ok ⟨hbR_6_7, ⟨hbL_12_4, ⟨hq_18_6_0, ⟨hq_24_9_3, trivial⟩⟩⟩⟩
              ·
                rcases bisect_cases (-1 : Int) (0 : Int) hq_18_6_1 with hbL_18_10 | hbR_18_10
                ·
                  exact hLeaf leaf_8 leaf_8_ok ⟨hbR_6_5, ⟨hbL_12_4, ⟨hbL_18_10, trivial⟩⟩⟩
                ·
                  exact hLeaf leaf_9 leaf_9_ok ⟨hbR_6_5, ⟨hbL_12_4, ⟨hbR_18_10, trivial⟩⟩⟩
              ·
                exact hLeaf leaf_10 leaf_10_ok ⟨hbR_6_5, ⟨hbL_12_4, ⟨hq_18_6_2, trivial⟩⟩⟩
              ·
                exact hLeaf leaf_11 leaf_11_ok ⟨hbR_6_5, ⟨hbL_12_4, ⟨hq_18_6_3, trivial⟩⟩⟩
          ·
            rcases bisect_cases (5 : Int) (12 : Int) hbR_6_2 with hbL_6_11 | hbR_6_11
            ·
              exact hLeaf leaf_12 leaf_12_ok ⟨hbL_6_11, ⟨hbR_12_4, trivial⟩⟩
            ·
              rcases split4_rot_cases (F 18 * F 18) with hq_18_12_0 | hq_18_12_1 | hq_18_12_2 | hq_18_12_3
              ·
                rcases bisect_cases (0 : Int) (1 : Int) hq_18_12_0 with hbL_18_13 | hbR_18_13
                ·
                  exact hLeaf leaf_13 leaf_13_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hbL_18_13, trivial⟩⟩⟩
                ·
                  rcases split4_rot_cases (F 24 * F 24) with hq_24_14_0 | hq_24_14_1 | hq_24_14_2 | hq_24_14_3
                  ·
                    rcases bisect_cases (20 : Int) (99 : Int) hbR_6_11 with hbL_6_15 | hbR_6_15
                    ·
                      exact hLeaf leaf_14 leaf_14_ok ⟨hbL_6_15, ⟨hbR_12_4, ⟨hbR_18_13, ⟨hq_24_14_0, trivial⟩⟩⟩⟩
                    ·
                      exact hLeaf leaf_15 leaf_15_ok ⟨hbR_6_15, ⟨hbR_12_4, ⟨hbR_18_13, ⟨hq_24_14_0, trivial⟩⟩⟩⟩
                  ·
                    rcases bisect_cases (-1 : Int) (0 : Int) hq_24_14_1 with hbL_24_16 | hbR_24_16
                    ·
                      exact hLeaf leaf_16 leaf_16_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hbR_18_13, ⟨hbL_24_16, trivial⟩⟩⟩⟩
                    ·
                      exact hLeaf leaf_17 leaf_17_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hbR_18_13, ⟨hbR_24_16, trivial⟩⟩⟩⟩
                  ·
                    exact hLeaf leaf_18 leaf_18_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hbR_18_13, ⟨hq_24_14_2, trivial⟩⟩⟩⟩
                  ·
                    exact hLeaf leaf_19 leaf_19_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hbR_18_13, ⟨hq_24_14_3, trivial⟩⟩⟩⟩
              ·
                rcases bisect_cases (-1 : Int) (0 : Int) hq_18_12_1 with hbL_18_17 | hbR_18_17
                ·
                  rcases bisect_cases (-5 : Int) (12 : Int) hbR_12_4 with hbL_12_18 | hbR_12_18
                  ·
                    rcases bisect_cases (20 : Int) (99 : Int) hbR_6_11 with hbL_6_19 | hbR_6_19
                    ·
                      rcases split4_rot_cases (F 24 * F 24) with hq_24_20_0 | hq_24_20_1 | hq_24_20_2 | hq_24_20_3
                      ·
                        exact hLeaf leaf_20 leaf_20_ok ⟨hbL_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_20_0, trivial⟩⟩⟩⟩
                      ·
                        exact hLeaf leaf_21 leaf_21_ok ⟨hbL_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_20_1, trivial⟩⟩⟩⟩
                      ·
                        exact hLeaf leaf_22 leaf_22_ok ⟨hbL_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_20_2, trivial⟩⟩⟩⟩
                      ·
                        exact hLeaf leaf_23 leaf_23_ok ⟨hbL_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_20_3, trivial⟩⟩⟩⟩
                    ·
                      rcases split4_rot_cases (F 24 * F 24) with hq_24_21_0 | hq_24_21_1 | hq_24_21_2 | hq_24_21_3
                      ·
                        exact hLeaf leaf_24 leaf_24_ok ⟨hbR_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_21_0, trivial⟩⟩⟩⟩
                      ·
                        exact hLeaf leaf_25 leaf_25_ok ⟨hbR_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_21_1, trivial⟩⟩⟩⟩
                      ·
                        exact hLeaf leaf_26 leaf_26_ok ⟨hbR_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_21_2, trivial⟩⟩⟩⟩
                      ·
                        exact hLeaf leaf_27 leaf_27_ok ⟨hbR_6_19, ⟨hbL_12_18, ⟨hbL_18_17, ⟨hq_24_21_3, trivial⟩⟩⟩⟩
                  ·
                    rcases bisect_cases (-12 : Int) (5 : Int) hbL_18_17 with hbL_18_22 | hbR_18_22
                    ·
                      exact hLeaf leaf_28 leaf_28_ok ⟨hbR_6_11, ⟨hbR_12_18, ⟨hbL_18_22, trivial⟩⟩⟩
                    ·
                      exact hLeaf leaf_29 leaf_29_ok ⟨hbR_6_11, ⟨hbR_12_18, ⟨hbR_18_22, trivial⟩⟩⟩
                ·
                  exact hLeaf leaf_30 leaf_30_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hbR_18_17, trivial⟩⟩⟩
              ·
                exact hLeaf leaf_31 leaf_31_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hq_18_12_2, trivial⟩⟩⟩
              ·
                exact hLeaf leaf_32 leaf_32_ok ⟨hbR_6_11, ⟨hbR_12_4, ⟨hq_18_12_3, trivial⟩⟩⟩
        ·
          rcases bisect_cases (-1 : Int) (0 : Int) hq_12_3_1 with hbL_12_23 | hbR_12_23
          ·
            rcases bisect_cases (5 : Int) (12 : Int) hbR_6_2 with hbL_6_24 | hbR_6_24
            ·
              exact hLeaf leaf_33 leaf_33_ok ⟨hbL_6_24, ⟨hbL_12_23, trivial⟩⟩
            ·
              rcases split4_rot_cases (F 18 * F 18) with hq_18_25_0 | hq_18_25_1 | hq_18_25_2 | hq_18_25_3
              ·
                exact hLeaf leaf_34 leaf_34_ok ⟨hbR_6_24, ⟨hbL_12_23, ⟨hq_18_25_0, trivial⟩⟩⟩
              ·
                exact hLeaf leaf_35 leaf_35_ok ⟨hbR_6_24, ⟨hbL_12_23, ⟨hq_18_25_1, trivial⟩⟩⟩
              ·
                rcases bisect_cases (0 : Int) (-1 : Int) hq_18_25_2 with hbL_18_26 | hbR_18_26
                ·
                  exact hLeaf leaf_36 leaf_36_ok ⟨hbR_6_24, ⟨hbL_12_23, ⟨hbL_18_26, trivial⟩⟩⟩
                ·
                  exact hLeaf leaf_37 leaf_37_ok ⟨hbR_6_24, ⟨hbL_12_23, ⟨hbR_18_26, trivial⟩⟩⟩
              ·
                exact hLeaf leaf_38 leaf_38_ok ⟨hbR_6_24, ⟨hbL_12_23, ⟨hq_18_25_3, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_39 leaf_39_ok ⟨hbR_6_2, ⟨hbR_12_23, trivial⟩⟩
        ·
          exact hLeaf leaf_40 leaf_40_ok ⟨hbR_6_2, ⟨hq_12_3_2, trivial⟩⟩
        ·
          exact hLeaf leaf_41 leaf_41_ok ⟨hbR_6_2, ⟨hq_12_3_3, trivial⟩⟩
    ·
      rcases split4_cases (F 12 * F 12) with hq_12_27_0 | hq_12_27_1 | hq_12_27_2 | hq_12_27_3
      ·
        rcases bisect_cases (-20 : Int) (21 : Int) hq_6_1_1 with hbL_6_28 | hbR_6_28
        ·
          rcases split4_rot_cases (F 18 * F 18) with hq_18_29_0 | hq_18_29_1 | hq_18_29_2 | hq_18_29_3
          ·
            exact hLeaf leaf_42 leaf_42_ok ⟨hbL_6_28, ⟨hq_12_27_0, ⟨hq_18_29_0, trivial⟩⟩⟩
          ·
            rcases bisect_cases (-1 : Int) (0 : Int) hq_18_29_1 with hbL_18_30 | hbR_18_30
            ·
              exact hLeaf leaf_43 leaf_43_ok ⟨hbL_6_28, ⟨hq_12_27_0, ⟨hbL_18_30, trivial⟩⟩⟩
            ·
              exact hLeaf leaf_44 leaf_44_ok ⟨hbL_6_28, ⟨hq_12_27_0, ⟨hbR_18_30, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_45 leaf_45_ok ⟨hbL_6_28, ⟨hq_12_27_0, ⟨hq_18_29_2, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_46 leaf_46_ok ⟨hbL_6_28, ⟨hq_12_27_0, ⟨hq_18_29_3, trivial⟩⟩⟩
        ·
          exact hLeaf leaf_47 leaf_47_ok ⟨hbR_6_28, ⟨hq_12_27_0, trivial⟩⟩
      ·
        rcases bisect_cases (-20 : Int) (21 : Int) hq_12_27_1 with hbL_12_31 | hbR_12_31
        ·
          rcases split4_rot_cases (F 18 * F 18) with hq_18_32_0 | hq_18_32_1 | hq_18_32_2 | hq_18_32_3
          ·
            exact hLeaf leaf_48 leaf_48_ok ⟨hq_6_1_1, ⟨hbL_12_31, ⟨hq_18_32_0, trivial⟩⟩⟩
          ·
            rcases bisect_cases (-1 : Int) (0 : Int) hq_18_32_1 with hbL_18_33 | hbR_18_33
            ·
              exact hLeaf leaf_49 leaf_49_ok ⟨hq_6_1_1, ⟨hbL_12_31, ⟨hbL_18_33, trivial⟩⟩⟩
            ·
              exact hLeaf leaf_50 leaf_50_ok ⟨hq_6_1_1, ⟨hbL_12_31, ⟨hbR_18_33, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_51 leaf_51_ok ⟨hq_6_1_1, ⟨hbL_12_31, ⟨hq_18_32_2, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_52 leaf_52_ok ⟨hq_6_1_1, ⟨hbL_12_31, ⟨hq_18_32_3, trivial⟩⟩⟩
        ·
          rcases split4_cases (F 18 * F 18) with hq_18_34_0 | hq_18_34_1 | hq_18_34_2 | hq_18_34_3
          ·
            exact hLeaf leaf_53 leaf_53_ok ⟨hq_6_1_1, ⟨hbR_12_31, ⟨hq_18_34_0, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_54 leaf_54_ok ⟨hq_6_1_1, ⟨hbR_12_31, ⟨hq_18_34_1, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_55 leaf_55_ok ⟨hq_6_1_1, ⟨hbR_12_31, ⟨hq_18_34_2, trivial⟩⟩⟩
          ·
            exact hLeaf leaf_56 leaf_56_ok ⟨hq_6_1_1, ⟨hbR_12_31, ⟨hq_18_34_3, trivial⟩⟩⟩
      ·
        rcases bisect_cases (-20 : Int) (-21 : Int) hq_12_27_2 with hbL_12_35 | hbR_12_35
        ·
          rcases bisect_cases (-20 : Int) (21 : Int) hq_6_1_1 with hbL_6_36 | hbR_6_36
          ·
            exact hLeaf leaf_57 leaf_57_ok ⟨hbL_6_36, ⟨hbL_12_35, trivial⟩⟩
          ·
            exact hLeaf leaf_58 leaf_58_ok ⟨hbR_6_36, ⟨hbL_12_35, trivial⟩⟩
        ·
          exact hLeaf leaf_59 leaf_59_ok ⟨hq_6_1_1, ⟨hbR_12_35, trivial⟩⟩
      ·
        rcases bisect_cases (-20 : Int) (21 : Int) hq_6_1_1 with hbL_6_37 | hbR_6_37
        ·
          exact hLeaf leaf_60 leaf_60_ok ⟨hbL_6_37, ⟨hq_12_27_3, trivial⟩⟩
        ·
          exact hLeaf leaf_61 leaf_61_ok ⟨hbR_6_37, ⟨hq_12_27_3, trivial⟩⟩
    ·
      exact hLeaf leaf_62 leaf_62_ok ⟨hq_6_1_2, trivial⟩
    ·
      exact hLeaf leaf_63 leaf_63_ok ⟨hq_6_1_3, trivial⟩

end Erdos791Upper

/-- Top-level theorem required by `oracle_erdos791_r6.py` (`theorem erdos791_record`). -/
theorem erdos791_record :
    ∃ N0 : Nat, ∀ (n : Nat) (A : List Nat),
      n ≥ N0 →
      A.Nodup →
      (∀ m : Nat, m ≤ n → ∃ a ∈ A, ∃ b ∈ A, a + b = m) →
      100000 * n ≤ 43234 * (A.length * A.length) :=
  Erdos791Upper.erdos791_record_tight

#print axioms erdos791_record
