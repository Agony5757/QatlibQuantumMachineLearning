module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Segal–Bargmann Space, Complex Gaussian Moments, and General Finite-Rank CV Kernels

Formalization of Sections 3, 4, 6 and Appendices A, B, C, D, G of
Laura J. Henderson, Rishi Goel, and Sally Shrapnel,
*Quantum Kernel Machine Learning With Continuous Variables*
(Quantum 8, 1531 (2024) / `arXiv:2401.05647v6`).

## Contents

1. **Weighted complex Gaussian moments & confluent hypergeometric identity (App. C, Eqs. (27)–(28), (67)–(78))**:
   Exact closed-form evaluation of `I_r(a, b) = ∫ x : ℝ, exp(-a x^2 + b x) * x^r` for all
   complex `a, b` with `0 < a.re` and all `r : ℕ`, together with the Appendix C.2 finite
   Pochhammer/confluent hypergeometric identity Eq. (78).
2. **Segal–Bargmann inner product, Fock basis, reproducing kernel, PSD & qudits (§3.1–3.2, §6, Apps. A–B, G)**:
   Actual 1-mode and `m`-mode Lebesgue Segal–Bargmann inner products (`sbInner1`, `sbInner`),
   Wirtinger integration by parts (`sbInner1_mul_z_eq_deriv`), exact Fock monomial
   orthonormality (`sbInner1_fockStellar_orthonormal`), polynomial reproducing property
   `⟨e_a | P⟩_SB = P(a)` (`sbInner1_reproducing_monomial`) and coherent-state Gaussian kernel
   `|⟨α | β⟩|^2 = exp(-‖α - β‖^2)`, rigorous Gram matrix positive semidefiniteness for both
   `⟨v_i | v_j⟩` and `|⟨v_i | v_j⟩|^2`, and qudit embedding `n_{d,j} = 1 / √(j!)` (Eqs. (46)–(50)).
3. **Confirmed Erratum `e001` (§3.1 p. 8 & §4 p. 10 normalizability condition)**:
   Refutes the printed condition `Re(a) > -1` / `Re(A_{j,j}) > -1` via explicit non-integrable
   witnesses (`a = 1`, `a = I`, and 2-mode off-diagonal `A = [[0, 1], [1, 0]]`) and proves the
   repaired characterization `‖a‖ < 1` for 1-mode Segal–Bargmann Gaussian integrability.
4. **General finite-rank CV kernels, multi-mode factorization & Confirmed Erratum `e002` (§4, App. D)**:
   Exact 1-mode finite-rank Gaussian-times-polynomial SB overlap, multi-mode product-state
   factorization, general `m`-mode quadratic form decomposition with repaired `d_{0,j,j+1}`,
   single-variable Schur-elimination recursion step (Eqs. (31)–(32), (88)–(97)), and explicit
   refutation of Appendix D Eq. (83)'s printed sign `-i(A_1* - A_2)` on a normalizable 1-mode
   squeezed coherent state pair (`e^(1/2) ≠ e^(-1/2)`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CVQKernelML24

open Complex MeasureTheory Finset
open scoped BigOperators Real ComplexOrder Matrix

/-! ### Part 1: Weighted complex Gaussian moments (Eqs. (27)–(28), Appendix C) -/

/-- Exact coefficient `γ_{r,j}` from Eqs. (28) and (76). -/
noncomputable def gammaCoeff (r j : ℕ) : ℝ :=
  if j ≤ r ∧ r % 2 = j % 2 then
    (Nat.factorial r : ℝ) / ((2 : ℝ) ^ r * (Nat.factorial ((r - j) / 2) : ℝ) * (Nat.factorial j : ℝ))
  else
    0

/-- Polynomial factor `∑_{j=0}^r γ_{r,j} u^j` appearing in Eq. (27) / Eq. (75). -/
noncomputable def gammaPoly (r : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ range (r + 1), (gammaCoeff r j : ℂ) * u ^ j

lemma gammaCoeff_zero_zero : gammaCoeff 0 0 = 1 := by
  simp [gammaCoeff]

lemma gammaCoeff_one_zero : gammaCoeff 1 0 = 0 := by
  simp [gammaCoeff]

lemma gammaCoeff_one_one : gammaCoeff 1 1 = 1 / 2 := by
  simp [gammaCoeff]

lemma gammaPoly_zero (u : ℂ) : gammaPoly 0 u = 1 := by
  simp [gammaPoly, gammaCoeff_zero_zero]

lemma gammaPoly_one (u : ℂ) : gammaPoly 1 u = u / 2 := by
  simp only [gammaPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, gammaCoeff_one_zero, gammaCoeff_one_one]
  push_cast
  ring

private lemma gammaCoeff_recurrence_zero (r : ℕ) :
    gammaCoeff (r + 2) 0 = ((r + 1 : ℝ) / 2) * gammaCoeff r 0 := by
  unfold gammaCoeff
  have hmod : (r + 2) % 2 = r % 2 := by omega
  by_cases hr : r % 2 = 0
  · have hr2 : (r + 2) % 2 = 0 := by omega
    have hdiv : (r + 2) / 2 = r / 2 + 1 := by omega
    have hmul : (2 : ℝ) * ((r / 2 + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) := by
      have : 2 * (r / 2 + 1) = r + 2 := by omega
      exact_mod_cast this
    simp only [Nat.zero_le, hr, hr2, Nat.zero_mod, and_self, ↓reduceIte, Nat.sub_zero, hdiv,
      Nat.factorial_zero, Nat.cast_one, mul_one, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hne1 : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hne2 : (Nat.factorial (r / 2) : ℝ) ≠ 0 := by positivity
    have hne3 : ((r / 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast at hmul ⊢
    nlinarith
  · simp [hr]

private lemma gammaCoeff_recurrence_succ (r j : ℕ) (hj : j + 1 ≤ r + 2) :
    gammaCoeff (r + 2) (j + 1) =
      (1 / 2 : ℝ) * gammaCoeff (r + 1) j + ((r + 1 : ℝ) / 2) * gammaCoeff r (j + 1) := by
  unfold gammaCoeff
  by_cases hpar : r % 2 = (j + 1) % 2
  · have hpar1 : (r + 2) % 2 = (j + 1) % 2 := by omega
    have hpar2 : (r + 1) % 2 = j % 2 := by omega
    have hj1 : j ≤ r + 1 := by omega
    by_cases htop : j + 1 ≤ r
    · -- Interior term: both `r + 1, j` and `r, j + 1` contribute
      have hd1 : (r + 2 - (j + 1)) / 2 = (r - (j + 1)) / 2 + 1 := by omega
      have hd2 : (r + 1 - j) / 2 = (r - (j + 1)) / 2 + 1 := by omega
      set m : ℕ := (r - (j + 1)) / 2
      have hm_eq : 2 * (m + 1) = r + 1 - j := by omega
      have hsum_nat : (j + 1) + 2 * (m + 1) = r + 2 := by omega
      have hsum_r : ((j + 1 : ℕ) : ℝ) + 2 * ((m + 1 : ℕ) : ℝ) = ((r + 2 : ℕ) : ℝ) := by
        exact_mod_cast hsum_nat
      simp only [hj, hpar1, hj1, hpar2, htop, hpar, and_self, ↓reduceIte, hd1, hd2,
        Nat.factorial_succ, Nat.cast_mul, pow_succ]
      have hne1 : (2 : ℝ) ^ r ≠ 0 := by positivity
      have hne2 : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      have hne3 : (Nat.factorial j : ℝ) ≠ 0 := by positivity
      have hne4 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne5 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      push_cast at hsum_r ⊢
      nlinarith
    · -- Top term: `j + 1 = r + 2` (since `j + 1 ≤ r + 2`, `¬ j + 1 ≤ r`, and parity matches)
      have hj_eq : j = r + 1 := by omega
      subst hj_eq
      simp only [le_refl, hpar1, and_self, ↓reduceIte, Nat.sub_self, Nat.zero_div,
        Nat.factorial_zero, Nat.cast_one, mul_one, htop, false_and, mul_zero, add_zero,
        pow_succ]
      have hne1 : (2 : ℝ) ^ r ≠ 0 := by positivity
      have hne2 : (Nat.factorial (r + 1) : ℝ) ≠ 0 := by positivity
      have hne3 : ((r + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show Nat.factorial (r + 2) = (r + 2) * Nat.factorial (r + 1) from Nat.factorial_succ _]
      push_cast
      field_simp
  · have hpar2 : (r + 1) % 2 ≠ j % 2 := by omega
    simp [hpar, hpar2]

/-- Exact three-term Hermite-type recurrence for `gammaPoly`. -/
theorem gammaPoly_add_two (r : ℕ) (u : ℂ) :
    gammaPoly (r + 2) u = (u / 2) * gammaPoly (r + 1) u + ((r + 1 : ℂ) / 2) * gammaPoly r u := by
  unfold gammaPoly
  rw [Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  rw [gammaCoeff_recurrence_zero]
  have hrest :
      ∑ k ∈ range (r + 2), (gammaCoeff (r + 2) (k + 1) : ℂ) * u ^ (k + 1) =
        (u / 2) * ∑ k ∈ range (r + 2), (gammaCoeff (r + 1) k : ℂ) * u ^ k +
        ((r + 1 : ℂ) / 2) * ∑ k ∈ range (r + 2), (gammaCoeff r (k + 1) : ℂ) * u ^ (k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k + 1 ≤ r + 2 := by
      rw [Finset.mem_range] at hk
      omega
    rw [gammaCoeff_recurrence_succ r k hk']
    push_cast
    rw [pow_succ']
    ring
  rw [hrest]
  have hzero_top :
      ∑ k ∈ range (r + 2), (gammaCoeff r (k + 1) : ℂ) * u ^ (k + 1) =
        ∑ k ∈ range r, (gammaCoeff r (k + 1) : ℂ) * u ^ (k + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : gammaCoeff r (r + 1) = 0 := by
      unfold gammaCoeff; simp
    have h2 : gammaCoeff r (r + 2) = 0 := by
      unfold gammaCoeff; simp
    simp [h1, h2]
  rw [hzero_top]
  have hsplit :
      ∑ j ∈ range (r + 1), (gammaCoeff r j : ℂ) * u ^ j =
        (∑ k ∈ range r, (gammaCoeff r (k + 1) : ℂ) * u ^ (k + 1)) + (gammaCoeff r 0 : ℂ) := by
    rw [Finset.sum_range_succ']
    simp
  rw [hsplit]
  push_cast
  ring

/-- Weighted complex Gaussian moment `I_r(a, b) = ∫_{-∞}^∞ exp(-a x^2 + b x) x^r dx`
(Eq. (27) / Eq. (67)). -/
noncomputable def gaussianMoment (r : ℕ) (a b : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ r

lemma norm_cexp_neg_mul_sq_add_mul (a b : ℂ) (x : ℝ) :
    ‖Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ))‖ =
      Real.exp (-a.re * x ^ 2 + b.re * x) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [add_re, neg_mul, neg_re, mul_re, ← Complex.ofReal_pow, ofReal_re, ofReal_im,
    mul_zero, sub_zero]

private lemma real_quad_dom {α β : ℝ} (hα : 0 < α) :
    ∀ x : ℝ, Real.exp (-α * x ^ 2 + β * x) ≤
      Real.exp (β ^ 2 / (2 * α)) * Real.exp (-(α / 2) * x ^ 2) := by
  intro x
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (α * x - β) ^ 2 / (2 * α) := div_nonneg (sq_nonneg _) (by linarith)
  have hid : -α * x ^ 2 + β * x =
      β ^ 2 / (2 * α) + -(α / 2) * x ^ 2 - (α * x - β) ^ 2 / (2 * α) := by
    field_simp
    ring
  linarith

private lemma abs_pow_le_exp_half_sq (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ r ≤ C * Real.exp (c * x ^ 2) := by
  refine ⟨((r : ℝ) / c) ^ r + 1, by positivity, fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · calc |x| ^ r ≤ 1 ^ r := pow_le_pow_left₀ (abs_nonneg x) hx r
      _ = 1 := one_pow r
      _ ≤ 1 * Real.exp (c * x ^ 2) := by
        rw [one_mul]
        exact Real.one_le_exp (by positivity)
      _ ≤ (((r : ℝ) / c) ^ r + 1) * Real.exp (c * x ^ 2) := by
        gcongr
        have : 0 ≤ ((r : ℝ) / c) ^ r := by positivity
        linarith
  · push Not at hx
    have h1 : 1 ≤ |x| := hx.le
    have hcx : c * |x| ≤ c * x ^ 2 := by
      have : |x| ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith
      exact mul_le_mul_of_nonneg_left this hc.le
    by_cases hr : r = 0
    · subst hr
      simp only [pow_zero]
      have : (1 : ℝ) ≤ Real.exp (c * x ^ 2) := Real.one_le_exp (by positivity)
      nlinarith
    · have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
      have hexp : c * |x| / r ≤ Real.exp (c * |x| / r) := by
        linarith [Real.add_one_le_exp (c * |x| / r)]
      have hpow : (c * |x| / r) ^ r ≤ (Real.exp (c * |x| / r)) ^ r :=
        pow_le_pow_left₀ (by positivity) hexp r
      rw [← Real.exp_nat_mul] at hpow
      have hmul : (r : ℝ) * (c * |x| / r) = c * |x| := by field_simp
      rw [hmul] at hpow
      have hcr : (c / r) ^ r * |x| ^ r ≤ Real.exp (c * |x|) := by
        have : (c * |x| / r) ^ r = (c / r) ^ r * |x| ^ r := by
          rw [← mul_pow]; congr 1; ring
        rwa [← this]
      have hcr_pos : 0 < (c / r) ^ r := by positivity
      have hle1 : |x| ^ r ≤ ((r : ℝ) / c) ^ r * Real.exp (c * |x|) := by
        have hinv : ((r : ℝ) / c) ^ r * (c / r) ^ r = 1 := by
          rw [← mul_pow]
          have : (r : ℝ) / c * (c / r) = 1 := by field_simp
          rw [this, one_pow]
        calc |x| ^ r = ((r : ℝ) / c) ^ r * ((c / r) ^ r * |x| ^ r) := by
              rw [← mul_assoc, hinv, one_mul]
          _ ≤ ((r : ℝ) / c) ^ r * Real.exp (c * |x|) :=
              mul_le_mul_of_nonneg_left hcr (by positivity)
      calc |x| ^ r ≤ ((r : ℝ) / c) ^ r * Real.exp (c * |x|) := hle1
        _ ≤ ((r : ℝ) / c) ^ r * Real.exp (c * x ^ 2) := by
            gcongr
        _ ≤ (((r : ℝ) / c) ^ r + 1) * Real.exp (c * x ^ 2) := by
            gcongr
            linarith

/-- Every polynomial-weighted complex Gaussian `exp(-a x^2 + b x) x^r` with `Re(a) > 0`
is Lebesgue integrable on `ℝ`. -/
theorem integrable_cexp_quadratic_mul_pow {a : ℂ} (ha : 0 < a.re) (b : ℂ) (r : ℕ) :
    Integrable (fun x : ℝ => Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ r) := by
  obtain ⟨C, hC, hpow⟩ := abs_pow_le_exp_half_sq r (c := a.re / 4) (by linarith)
  have hdom : Integrable (fun x : ℝ =>
      (Real.exp (b.re ^ 2 / (2 * a.re)) * C) * Real.exp (-(a.re / 4) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by linarith : 0 < a.re / 4)).const_mul _
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_cexp_neg_mul_sq_add_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hq := real_quad_dom ha (β := b.re) x
  have hp := hpow x
  calc Real.exp (-a.re * x ^ 2 + b.re * x) * |x| ^ r
      ≤ (Real.exp (b.re ^ 2 / (2 * a.re)) * Real.exp (-(a.re / 2) * x ^ 2)) *
          (C * Real.exp ((a.re / 4) * x ^ 2)) :=
        mul_le_mul hq hp (by positivity) (by positivity)
    _ = (Real.exp (b.re ^ 2 / (2 * a.re)) * C) * Real.exp (-(a.re / 4) * x ^ 2) := by
        have hexp : Real.exp (-(a.re / 2) * x ^ 2) * Real.exp ((a.re / 4) * x ^ 2) =
            Real.exp (-(a.re / 4) * x ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (b.re ^ 2 / (2 * a.re)) * Real.exp (-(a.re / 2) * x ^ 2) *
              (C * Real.exp (a.re / 4 * x ^ 2))
            = Real.exp (b.re ^ 2 / (2 * a.re)) * C *
                (Real.exp (-(a.re / 2) * x ^ 2) * Real.exp (a.re / 4 * x ^ 2)) := by ring
          _ = Real.exp (b.re ^ 2 / (2 * a.re)) * C * Real.exp (-(a.re / 4) * x ^ 2) := by rw [hexp]

private lemma gaussianMoment_zero {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    gaussianMoment 0 a b = ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) * Complex.exp (b ^ 2 / (4 * a)) := by
  unfold gaussianMoment
  have h := integral_cexp_quadratic (b := -a) (c := b) (d := 0) (by simpa using ha)
  simpa only [pow_zero, mul_one, add_zero, neg_neg, zero_sub, mul_neg, div_neg, neg_neg] using h

private lemma hasDerivAt_cexp_quad_pow (a b : ℂ) (k : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ => Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)) * (t : ℂ) ^ k)
      (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) *
        ((-2 * a) * (x : ℂ) ^ (k + 1) + b * (x : ℂ) ^ k +
          if k = 0 then 0 else (k : ℂ) * (x : ℂ) ^ (k - 1))) x := by
  have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have hquad : HasDerivAt (fun t : ℝ => -a * (t : ℂ) ^ 2 + b * (t : ℂ))
      (-a * (2 * (x : ℂ) ^ 1 * 1) + b * 1) x := by
    exact ((hx.pow 2).const_mul (-a)).add (hx.const_mul b)
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)))
      (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (-a * (2 * (x : ℂ) ^ 1 * 1) + b * 1)) x :=
    hquad.cexp
  have hpow : HasDerivAt (fun t : ℝ => (t : ℂ) ^ k)
      ((k : ℂ) * (x : ℂ) ^ (k - 1) * 1) x := hx.pow k
  convert hexp.mul hpow using 1
  cases k with
  | zero => simp; ring
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      pow_one, mul_one]
    rw [pow_succ]
    ring

private lemma gaussianMoment_one {a : ℂ} (ha : 0 < a.re) (b : ℂ) :
    gaussianMoment 1 a b = (b / (2 * a)) * gaussianMoment 0 a b := by
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have h0 := integrable_cexp_quadratic_mul_pow ha b 0
  have h1 := integrable_cexp_quadratic_mul_pow ha b 1
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)) * (t : ℂ) ^ 0)
      ((-2 * a) * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ 1) +
        b * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ 0)) x := by
    intro x
    convert hasDerivAt_cexp_quad_pow a b 0 x using 1
    simp only [↓reduceIte, add_zero]
    ring
  have hint : Integrable (fun x : ℝ =>
      (-2 * a) * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ 1) +
        b * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ 0)) :=
    (h1.const_mul (-2 * a)).add (h0.const_mul b)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint h0
  rw [integral_add (h1.const_mul (-2 * a)) (h0.const_mul b),
    integral_const_mul, integral_const_mul] at hzero
  change (-2 * a) * gaussianMoment 1 a b + b * gaussianMoment 0 a b = 0 at hzero
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha0
  apply eq_of_sub_eq_zero
  have : 2 * a * (gaussianMoment 1 a b - b / (2 * a) * gaussianMoment 0 a b) = 0 := by
    field_simp
    linear_combination -hzero
  exact (mul_eq_zero.mp this).resolve_left h2a

/-- Integration-by-parts three-term recurrence for weighted complex Gaussian moments. -/
theorem gaussianMoment_add_two {a : ℂ} (ha : 0 < a.re) (b : ℂ) (r : ℕ) :
    gaussianMoment (r + 2) a b =
      (b / (2 * a)) * gaussianMoment (r + 1) a b +
      ((r + 1 : ℂ) / (2 * a)) * gaussianMoment r a b := by
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hr0 := integrable_cexp_quadratic_mul_pow ha b r
  have hr1 := integrable_cexp_quadratic_mul_pow ha b (r + 1)
  have hr2 := integrable_cexp_quadratic_mul_pow ha b (r + 2)
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun t : ℝ => Complex.exp (-a * (t : ℂ) ^ 2 + b * (t : ℂ)) * (t : ℂ) ^ (r + 1))
      ((-2 * a) * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ (r + 2)) +
        b * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ (r + 1)) +
        ((r + 1 : ℂ)) * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ r)) x := by
    intro x
    convert hasDerivAt_cexp_quad_pow a b (r + 1) x using 1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one]
    ring
  have hint12 : Integrable (fun x : ℝ =>
      (-2 * a) * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ (r + 2)) +
        b * (Complex.exp (-a * (x : ℂ) ^ 2 + b * (x : ℂ)) * (x : ℂ) ^ (r + 1))) :=
    (hr2.const_mul (-2 * a)).add (hr1.const_mul b)
  have hint := hint12.add (hr0.const_mul (r + 1 : ℂ))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv hint hr1
  rw [integral_add hint12 (hr0.const_mul (r + 1 : ℂ)),
    integral_add (hr2.const_mul (-2 * a)) (hr1.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul] at hzero
  change (-2 * a) * gaussianMoment (r + 2) a b + b * gaussianMoment (r + 1) a b +
    (r + 1 : ℂ) * gaussianMoment r a b = 0 at hzero
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha0
  apply eq_of_sub_eq_zero
  have : 2 * a * (gaussianMoment (r + 2) a b -
      (b / (2 * a) * gaussianMoment (r + 1) a b +
        (r + 1 : ℂ) / (2 * a) * gaussianMoment r a b)) = 0 := by
    field_simp
    linear_combination -hzero
  exact (mul_eq_zero.mp this).resolve_left h2a

private lemma cpow_half_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz0 : z ≠ 0 := by intro h; rw [h, zero_re] at hz; exact lt_irrefl 0 hz
  have harg : |z.arg| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.exp_re, Complex.mul_re, Complex.log_re,
    Complex.log_im]
  simp only [div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div, mul_zero, sub_zero]
  have hcos : 0 < Real.cos (z.arg / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    have hab := abs_lt.mp harg
    constructor <;> linarith [Real.pi_pos]
  have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [Complex.mul_im, Complex.log_re, Complex.log_im]
    simp only [div_ofNat_re, div_ofNat_im, one_re, one_im, zero_div, mul_zero, zero_add]
    ring
  rw [him]
  exact mul_pos (Real.exp_pos _) hcos

private lemma cpow_half_div_pi {a : ℂ} (ha : 0 < a.re) :
    ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) / (a ^ (1 / 2 : ℂ)) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  have hpi0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiv0 : (Real.pi : ℂ) / a ≠ 0 := div_ne_zero hpi0 ha0
  have hdiv_re : 0 < ((Real.pi : ℂ) / a).re := by
    rw [Complex.div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos Real.pi_pos ha) (Complex.normSq_pos.mpr ha0)
  set L : ℂ := ((Real.pi : ℂ) / a) ^ (1 / 2 : ℂ)
  set c : ℂ := a ^ (1 / 2 : ℂ)
  set R : ℂ := ((Real.sqrt Real.pi : ℝ) : ℂ) / c
  have hc_re : 0 < c.re := cpow_half_re_pos ha
  have hc0 : c ≠ 0 := by intro h; rw [h, zero_re] at hc_re; exact lt_irrefl 0 hc_re
  have hL_re : 0 < L.re := cpow_half_re_pos hdiv_re
  have hR_re : 0 < R.re := by
    simp only [R, Complex.div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact div_pos (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hc_re) (Complex.normSq_pos.mpr hc0)
  have hL_sq : L ^ 2 = (Real.pi : ℂ) / a := by
    rw [sq, ← Complex.cpow_add _ _ hdiv0]; norm_num
  have hc_sq : c ^ 2 = a := by
    rw [sq, ← Complex.cpow_add _ _ ha0]; norm_num
  have hR_sq : R ^ 2 = (Real.pi : ℂ) / a := by
    simp only [R, div_pow, hc_sq, ← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  have hmul0 : (L - R) * (L + R) = 0 := by
    linear_combination hL_sq - hR_sq
  rcases mul_eq_zero.mp hmul0 with hsub | hadd
  · exact sub_eq_zero.mp hsub
  · exfalso
    have hre : (L + R).re = 0 := by rw [hadd, zero_re]
    rw [add_re] at hre
    linarith

/-- **Section 4 Eq. (27) & Appendix C.1 Eq. (75)**: Exact closed-form evaluation of the weighted
complex Gaussian moment `I_r(a, b)` for all `a, b ∈ ℂ` with `Re(a) > 0` and all `r ∈ ℕ`,
written using the principal square root `c = a ^ (1/2 : ℂ)`. -/
theorem gaussianMoment_eq_closed_form {a : ℂ} (ha : 0 < a.re) (b : ℂ) (r : ℕ) :
    gaussianMoment r a b =
      ((Real.sqrt Real.pi : ℝ) : ℂ) / (a ^ (1 / 2 : ℂ)) ^ (r + 1) *
        Complex.exp (b ^ 2 / (4 * a)) * gammaPoly r (b / a ^ (1 / 2 : ℂ)) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_re] at ha; exact lt_irrefl 0 ha
  set c : ℂ := a ^ (1 / 2 : ℂ)
  have hc_ne : c ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => ha0 h.1
  have hc_sq : c ^ 2 = a := by
    rw [sq, ← Complex.cpow_add _ _ ha0]
    norm_num
  -- Strong 2-step induction on `r`
  have hpair : ∀ n : ℕ,
      gaussianMoment n a b =
        ((Real.sqrt Real.pi : ℝ) : ℂ) / c ^ (n + 1) * Complex.exp (b ^ 2 / (4 * a)) *
          gammaPoly n (b / c) ∧
      gaussianMoment (n + 1) a b =
        ((Real.sqrt Real.pi : ℝ) : ℂ) / c ^ (n + 2) * Complex.exp (b ^ 2 / (4 * a)) *
          gammaPoly (n + 1) (b / c) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [gaussianMoment_zero ha b, cpow_half_div_pi ha, gammaPoly_zero]
        simp [c]
      · rw [gaussianMoment_one ha b, gaussianMoment_zero ha b, cpow_half_div_pi ha, gammaPoly_one]
        change b / (2 * a) * (((Real.sqrt Real.pi : ℝ) : ℂ) / c * Complex.exp (b ^ 2 / (4 * a))) =
          ((Real.sqrt Real.pi : ℝ) : ℂ) / c ^ 2 * Complex.exp (b ^ 2 / (4 * a)) * (b / c / 2)
        rw [← hc_sq]
        field_simp [hc_ne]
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [gaussianMoment_add_two ha b m, ih.1, ih.2, gammaPoly_add_two m (b / c)]
      rw [← hc_sq]
      field_simp [hc_ne]
      ring
  exact (hpair r).1

/-- Rising Pochhammer symbol `(b)_j = b (b + 1) ... (b + j - 1)` from Appendix C.2. -/
def ascPoch (b : ℂ) : ℕ → ℂ
  | 0 => 1
  | j + 1 => ascPoch b j * (b + j)

lemma ascPoch_succ_shift (b : ℂ) (j : ℕ) : b * ascPoch (b + 1) j = ascPoch b (j + 1) := by
  induction j with
  | zero => simp [ascPoch]
  | succ k ih =>
    simp only [ascPoch]
    rw [← mul_assoc, ih]
    congr 1
    push_cast
    ring

/-- **Appendix C.2 Proposition (Eq. (78))**: Any confluent hypergeometric family `F(a, b, ζ)`
satisfying Eqs. (77a)–(77b) obeys `F(b + n, b, ζ) = exp(ζ) ∑_{j=0}^n C(n,j) ζ^j / (b)_j`
for all `n ∈ ℕ` and all `b ∈ ℂ` avoiding `{0, -1, …, -(n-1)}`. -/
theorem confluent_hypergeom_shift_identity
    (F : ℂ → ℂ → ℂ → ℂ)
    (h77a : ∀ b ζ, F b b ζ = Complex.exp ζ)
    (h77b : ∀ a b ζ, b ≠ 0 → F a b ζ = F (a - 1) b ζ + (ζ / b) * F a (b + 1) ζ) :
    ∀ (n : ℕ) (b ζ : ℂ), (∀ k < n, b + k ≠ 0) →
      F (b + n) b ζ =
        Complex.exp ζ * ∑ j ∈ range (n + 1), (Nat.choose n j : ℂ) * ζ ^ j / ascPoch b j := by
  intro n
  induction n with
  | zero =>
    intro b ζ _
    simp [ascPoch, h77a]
  | succ n ih =>
    intro b ζ hb
    have hb0 : b ≠ 0 := by simpa using hb 0 (Nat.zero_lt_succ n)
    have hbn : ∀ k < n, b + k ≠ 0 := fun k hk => hb k (Nat.lt_succ_of_lt hk)
    have hbn1 : ∀ k < n, (b + 1) + k ≠ 0 := by
      intro k hk
      have := hb (k + 1) (Nat.succ_lt_succ hk)
      convert this using 1
      push_cast
      ring
    have hstep := h77b (b + (n + 1 : ℕ)) b ζ hb0
    have hsub : b + (n + 1 : ℕ) - 1 = b + n := by push_cast; ring
    have hadd : b + (n + 1 : ℕ) = (b + 1) + n := by push_cast; ring
    rw [hstep, hsub, hadd, ih b ζ hbn, ih (b + 1) ζ hbn1]
    have hmul :
        (ζ / b) * (Complex.exp ζ *
          ∑ j ∈ range (n + 1), (Nat.choose n j : ℂ) * ζ ^ j / ascPoch (b + 1) j) =
        Complex.exp ζ *
          ∑ j ∈ range (n + 1), (Nat.choose n j : ℂ) * ζ ^ (j + 1) / ascPoch b (j + 1) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ascPoch_succ_shift b j, pow_succ]
      ring
    rw [hmul, ← mul_add]
    congr 1
    rw [Finset.sum_range_succ' (fun j => (Nat.choose (n + 1) j : ℂ) * ζ ^ j / ascPoch b j) (n + 1)]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose n j : ℂ) * ζ ^ j / ascPoch b j) n]
    rw [Finset.sum_range_succ (fun j => (Nat.choose n j : ℂ) * ζ ^ (j + 1) / ascPoch b (j + 1)) n]
    rw [Finset.sum_range_succ (fun k => (Nat.choose (n + 1) (k + 1) : ℂ) * ζ ^ (k + 1) / ascPoch b (k + 1)) n]
    simp only [Nat.choose_zero_right, Nat.choose_self, pow_zero, ascPoch, Nat.cast_one,
      mul_one, div_one]
    have hmid :
        ∑ k ∈ range n, (Nat.choose (n + 1) (k + 1) : ℂ) * ζ ^ (k + 1) / (ascPoch b k * (b + k)) =
        (∑ k ∈ range n, (Nat.choose n (k + 1) : ℂ) * ζ ^ (k + 1) / (ascPoch b k * (b + k))) +
        (∑ k ∈ range n, (Nat.choose n k : ℂ) * ζ ^ (k + 1) / (ascPoch b k * (b + k))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hmid]
    ring

/-! ### Part 2: Segal–Bargmann inner product, Fock basis, reproducing kernel & qudits -/

/-- Exact 1-mode Segal–Bargmann inner product (Eq. (17)):
`⟨F₁ | F₂⟩_SB = (1 / π) ∫_{ℝ × ℝ} exp(-(x^2 + y^2)) F₁(x + i y)* F₂(x + i y) dx dy`. -/
noncomputable def sbInner1 (F₁ F₂ : ℂ → ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) *
    ∫ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (F₁ ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
        F₂ ((p.1 : ℂ) + (p.2 : ℂ) * I)

/-- Exact `m`-mode Segal–Bargmann inner product (Eq. (17) / Eq. (26)). -/
noncomputable def sbInner (m : ℕ) (F₁ F₂ : (Fin m → ℂ) → ℂ) : ℂ :=
  (1 / (Real.pi : ℂ) ^ m) *
    ∫ p : Fin m → ℝ × ℝ,
      Complex.exp (-∑ k : Fin m, ((p k).1 : ℂ) ^ 2 + -∑ k : Fin m, ((p k).2 : ℂ) ^ 2) *
        starRingEnd ℂ (F₁ (fun k => ((p k).1 : ℂ) + ((p k).2 : ℂ) * I)) *
        F₂ (fun k => ((p k).1 : ℂ) + ((p k).2 : ℂ) * I)

/-- Single-mode CV quantum kernel `k = |⟨F₁ | F₂⟩_SB|^2` (Eq. (22)). -/
noncomputable def sbKernel1 (F₁ F₂ : ℂ → ℂ) : ℝ :=
  ‖sbInner1 F₁ F₂‖ ^ 2

/-- Multi-mode CV quantum kernel `k = |⟨F₁ | F₂⟩_SB|^2` (Eq. (26)). -/
noncomputable def sbKernel (m : ℕ) (F₁ F₂ : (Fin m → ℂ) → ℂ) : ℝ :=
  ‖sbInner m F₁ F₂‖ ^ 2

/-- Normalized Fock state stellar function `|n⟩ ↔ z^n / √(n!)` (Eq. (11)). -/
noncomputable def fockStellar (n : ℕ) (z : ℂ) : ℂ :=
  z ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)

/-- Segal–Bargmann reproducing kernel / unnormalized coherent state `e_a(z) = exp(a* z)`
(Appendix B Eq. (66)). -/
noncomputable def sbReproducingKernel (a z : ℂ) : ℂ :=
  Complex.exp (starRingEnd ℂ a * z)

/-- Normalized coherent state stellar function `|α⟩ ↔ exp(-|α|^2 / 2 + α z)`. -/
noncomputable def coherentStellar (α z : ℂ) : ℂ :=
  Complex.exp (α * z - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2)

/-- Qudit stellar polynomial `F_ψ⋆(z) = ∑_{j=0}^{d-1} (α_j / √(j!)) z^j` (Section 6 Eqs. (46)–(48)). -/
noncomputable def quditStellar {d : ℕ} (α : Fin d → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin d, α j * fockStellar j.val z

/-- Helper: integrability of `exp(-|z|^2 + δ* z*) (z*)^k z^n` on `ℝ × ℝ`. -/
lemma integrable_sb_exp_monomial (δ : ℂ) (k n : ℕ) :
    Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k *
        ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n) := by
  -- Expand `(x - i y)^k * (x + i y)^n` via binomial expansion so each term factorizes as `f(x) * g(y)`
  have hfact : ∀ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k *
        ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n =
      ∑ a ∈ range (k + 1), ∑ b ∈ range (n + 1),
        ((Nat.choose k a : ℂ) * (Nat.choose n b : ℂ) * (-I) ^ a * I ^ b) *
          ((Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + starRingEnd ℂ δ * (p.1 : ℂ)) *
              (p.1 : ℂ) ^ (k - a + (n - b))) *
           (Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-starRingEnd ℂ δ * I) * (p.2 : ℂ)) *
              (p.2 : ℂ) ^ (a + b))) := by
    intro p
    have hexp :
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) =
        Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + starRingEnd ℂ δ * (p.1 : ℂ)) *
          Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-starRingEnd ℂ δ * I) * (p.2 : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have h1 : ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k =
        ∑ a ∈ range (k + 1), (Nat.choose k a : ℂ) * (-I) ^ a * (p.1 : ℂ) ^ (k - a) * (p.2 : ℂ) ^ a := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show -((p.2 : ℂ) * I) = (-I) * (p.2 : ℂ) by ring, mul_pow]
      ring
    have h2 : ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n =
        ∑ b ∈ range (n + 1), (Nat.choose n b : ℂ) * I ^ b * (p.1 : ℂ) ^ (n - b) * (p.2 : ℂ) ^ b := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_pow]; ring
    rw [hexp, h1, h2]
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pow_add, pow_add]; ring
  simp_rw [hfact]
  refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
  refine Integrable.const_mul ?_ _
  exact (integrable_cexp_quadratic_mul_pow (by simp : 0 < (1 : ℂ).re) (starRingEnd ℂ δ)
      (k - a + (n - b))).mul_prod
    (integrable_cexp_quadratic_mul_pow (by simp : 0 < (1 : ℂ).re) (-starRingEnd ℂ δ * I) (a + b))

/-- Exact closed form of the Segal–Bargmann overlap `⟨e^{δ z} z^k | z^n⟩_SB` via Wirtinger
integration by parts: equals `n! / (n - k)! * (δ*)^{n - k}` for `k ≤ n`, and `0` for `k > n`.
This single lemma simultaneously proves Fock basis orthonormality (`δ = 0`), the Bargmann
reproducing kernel property (`k = 0`), and the displaced Fock Laguerre identity! -/
theorem sbInner1_exp_mul_pow (δ : ℂ) (k n : ℕ) :
    (1 / (Real.pi : ℂ)) *
      ∫ p : ℝ × ℝ,
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
          ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k *
          ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n =
      if k ≤ n then
        ((Nat.factorial n : ℂ) / (Nat.factorial (n - k) : ℂ)) * (starRingEnd ℂ δ) ^ (n - k)
      else
        0 := by
  -- Define the unnormalized integral `J δ k n`
  let J : ℕ → ℕ → ℂ := fun k n =>
    ∫ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k *
        ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n
  change (1 / (Real.pi : ℂ)) * J k n = _
  -- Step 1: Wirtinger IBP lowering `n + 1 → n` via `∂_x + i ∂_y`
  have hstep_n : ∀ a m : ℕ,
      J a (m + 1) = starRingEnd ℂ δ * J a m + (if a = 0 then 0 else (a : ℂ) * J (a - 1) m) := by
    intro a m
    -- For fixed y, `∫_x ∂_x F(x, y) = 0`; for fixed x, `∫_y ∂_y F(x, y) = 0`
    let F : ℝ → ℝ → ℂ := fun x y =>
      Complex.exp (-((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (y : ℂ) * I)) *
        ((x : ℂ) - (y : ℂ) * I) ^ a *
        ((x : ℂ) + (y : ℂ) * I) ^ m
    let Fx : ℝ × ℝ → ℂ := fun p =>
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((-2 * (p.1 : ℂ) + starRingEnd ℂ δ) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m +
          (a : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m +
          (m : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m - 1))
    let Fy : ℝ × ℝ → ℂ := fun p =>
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m +
          (a : ℂ) * (-I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m +
          (m : ℂ) * I * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m - 1))
    have hsum_pt : ∀ p : ℝ × ℝ,
        Fx p + I * Fy p =
          (-2 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m + 1)) +
          (2 * starRingEnd ℂ δ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) +
          (2 * (a : ℂ)) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) := by
      intro p
      dsimp only [Fx, Fy]
      rw [pow_succ ((p.1 : ℂ) + (p.2 : ℂ) * I) m]
      set E := Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I))
      set u1 := ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a
      set u0 := ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1)
      set v1 := ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m
      set v0 := ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m - 1)
      calc E * ((-2 * (p.1 : ℂ) + starRingEnd ℂ δ) * u1 * v1 + (a : ℂ) * u0 * v1 + (m : ℂ) * u1 * v0) +
            I * (E * ((-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I) * u1 * v1 +
              (a : ℂ) * -I * u0 * v1 + (m : ℂ) * I * u1 * v0))
          = E * (((-2 * (p.1 : ℂ) + starRingEnd ℂ δ) + I * (-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I)) * u1 * v1 +
              ((a : ℂ) * (1 - I ^ 2)) * u0 * v1 + ((m : ℂ) * (1 + I ^ 2)) * u1 * v0) := by ring
        _ = E * ((-2 * ((p.1 : ℂ) + (p.2 : ℂ) * I) + 2 * starRingEnd ℂ δ) * u1 * v1 +
              (2 * (a : ℂ)) * u0 * v1) := by
            have h1 : I * (-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I) =
                -2 * ((p.2 : ℂ) * I) - starRingEnd ℂ δ * I ^ 2 := by ring
            rw [h1, I_sq]; ring
        _ = _ := by ring
    -- Helper: integrability of `p ↦ (x-iy)^u (x+iy)^v * exp(...)` times `x` or `y`
    have hint_Fx : Integrable Fx := by
      have hrewrite : ∀ p : ℝ × ℝ, Fx p =
          (-1 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a + 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) +
          (-1 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m + 1)) +
          starRingEnd ℂ δ * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) +
          (a : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) +
          (m : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m - 1)) := by
        intro p; dsimp only [Fx]; rw [pow_succ, pow_succ]; ring
      change Integrable (fun p => Fx p)
      simp_rw [hrewrite]
      exact (((((integrable_sb_exp_monomial δ (a + 1) m).const_mul _).add
        ((integrable_sb_exp_monomial δ a (m + 1)).const_mul _)).add
        ((integrable_sb_exp_monomial δ a m).const_mul _)).add
        ((integrable_sb_exp_monomial δ (a - 1) m).const_mul _)).add
        ((integrable_sb_exp_monomial δ a (m - 1)).const_mul _)
    have hint_Fy : Integrable Fy := by
      have hrewrite : ∀ p : ℝ × ℝ, Fy p =
          (-I) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a + 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) +
          I * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m + 1)) +
          (-starRingEnd ℂ δ * I) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) +
          ((a : ℂ) * (-I)) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) +
          ((m : ℂ) * I) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m - 1)) := by
        intro p
        dsimp only [Fy]
        rw [pow_succ ((p.1 : ℂ) - (p.2 : ℂ) * I) a, pow_succ ((p.1 : ℂ) + (p.2 : ℂ) * I) m]
        have hI : (-I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) + I * ((p.1 : ℂ) + (p.2 : ℂ) * I) =
            -2 * (p.2 : ℂ) := by
          calc (-I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) + I * ((p.1 : ℂ) + (p.2 : ℂ) * I)
              = 2 * (p.2 : ℂ) * I ^ 2 := by ring
            _ = -2 * (p.2 : ℂ) := by rw [I_sq]; ring
        linear_combination -(Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
          ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m) * hI
      change Integrable (fun p => Fy p)
      simp_rw [hrewrite]
      exact (((((integrable_sb_exp_monomial δ (a + 1) m).const_mul _).add
        ((integrable_sb_exp_monomial δ a (m + 1)).const_mul _)).add
        ((integrable_sb_exp_monomial δ a m).const_mul _)).add
        ((integrable_sb_exp_monomial δ (a - 1) m).const_mul _)).add
        ((integrable_sb_exp_monomial δ a (m - 1)).const_mul _)
    -- `∫ Fx = 0` via Fubini (`∫_y (∫_x Fx(x, y) dx) dy`) and 1D IBP
    have hIntFx : ∫ p : ℝ × ℝ, Fx p = 0 := by
      rw [Measure.volume_eq_prod, integral_prod_symm Fx hint_Fx]
      have hF_int : Integrable (fun p : ℝ × ℝ => F p.1 p.2) := integrable_sb_exp_monomial δ a m
      have hFx_slice := hint_Fx.prod_left_ae
      have hF_slice := hF_int.prod_left_ae
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hFx_slice, hF_slice] with y hFxy hFy'
      refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => F x y) (fun x => ?_) hFxy hFy'
      have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
      have he1 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2 + (y : ℂ) ^ 2)))
          (Complex.exp (-((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * (-2 * (x : ℂ))) x := by
        convert (((hx.pow 2).add_const ((y : ℂ) ^ 2)).neg).cexp using 1
        simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]; ring
      have he2 : HasDerivAt (fun t : ℝ => Complex.exp (starRingEnd ℂ δ * ((t : ℂ) - (y : ℂ) * I)))
          (Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (y : ℂ) * I)) * starRingEnd ℂ δ) x := by
        convert ((hx.sub_const ((y : ℂ) * I)).const_mul (starRingEnd ℂ δ)).cexp using 1
        simp
      have hp1 : HasDerivAt (fun t : ℝ => ((t : ℂ) - (y : ℂ) * I) ^ a)
          ((a : ℂ) * ((x : ℂ) - (y : ℂ) * I) ^ (a - 1)) x := by
        convert (hx.sub_const ((y : ℂ) * I)).pow a using 1
        simp
      have hp2 : HasDerivAt (fun t : ℝ => ((t : ℂ) + (y : ℂ) * I) ^ m)
          ((m : ℂ) * ((x : ℂ) + (y : ℂ) * I) ^ (m - 1)) x := by
        convert (hx.add_const ((y : ℂ) * I)).pow m using 1
        simp
      convert ((he1.mul he2).mul hp1).mul hp2 using 1
      dsimp only [Fx, Pi.mul_apply]; ring
    -- `∫ Fy = 0` via Fubini (`∫_x (∫_y Fy(x, y) dy) dx`) and 1D IBP
    have hIntFy : ∫ p : ℝ × ℝ, Fy p = 0 := by
      rw [Measure.volume_eq_prod, integral_prod Fy hint_Fy]
      have hF_int : Integrable (fun p : ℝ × ℝ => F p.1 p.2) := integrable_sb_exp_monomial δ a m
      have hFy_slice := hint_Fy.prod_right_ae
      have hF_slice := hF_int.prod_right_ae
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hFy_slice, hF_slice] with x hFyx hFx'
      refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => F x y) (fun y => ?_) hFyx hFx'
      have hy : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have he1 : HasDerivAt (fun t : ℝ => Complex.exp (-((x : ℂ) ^ 2 + (t : ℂ) ^ 2)))
          (Complex.exp (-((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * (-2 * (y : ℂ))) y := by
        convert (((hy.pow 2).const_add ((x : ℂ) ^ 2)).neg).cexp using 1
        simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]; ring
      have he2 : HasDerivAt (fun t : ℝ => Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (t : ℂ) * I)))
          (Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (y : ℂ) * I)) * (-starRingEnd ℂ δ * I)) y := by
        convert (((hy.mul_const I).const_sub (x : ℂ)).const_mul (starRingEnd ℂ δ)).cexp using 1
        ring
      have hp1 : HasDerivAt (fun t : ℝ => ((x : ℂ) - (t : ℂ) * I) ^ a)
          ((a : ℂ) * (-I) * ((x : ℂ) - (y : ℂ) * I) ^ (a - 1)) y := by
        convert ((hy.mul_const I).const_sub (x : ℂ)).pow a using 1
        ring
      have hp2 : HasDerivAt (fun t : ℝ => ((x : ℂ) + (t : ℂ) * I) ^ m)
          ((m : ℂ) * I * ((x : ℂ) + (y : ℂ) * I) ^ (m - 1)) y := by
        convert ((hy.mul_const I).const_add (x : ℂ)).pow m using 1
        ring
      convert ((he1.mul he2).mul hp1).mul hp2 using 1
      dsimp only [Fy, Pi.mul_apply]; ring
    have hzero : ∫ p : ℝ × ℝ, (Fx p + I * Fy p) = 0 := by
      rw [integral_add hint_Fx (hint_Fy.const_mul I), integral_const_mul, hIntFx, hIntFy]
      simp
    simp_rw [hsum_pt] at hzero
    have hi1 : Integrable (fun p : ℝ × ℝ => (-2 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m + 1))) :=
      (integrable_sb_exp_monomial δ a (m + 1)).const_mul (-2 : ℂ)
    have hi2 : Integrable (fun p : ℝ × ℝ => (2 * starRingEnd ℂ δ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m)) :=
      (integrable_sb_exp_monomial δ a m).const_mul (2 * starRingEnd ℂ δ)
    have hi3 : Integrable (fun p : ℝ × ℝ => (2 * (a : ℂ)) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m)) :=
      (integrable_sb_exp_monomial δ (a - 1) m).const_mul (2 * (a : ℂ))
    have hi12 : Integrable (fun p : ℝ × ℝ =>
        (-2 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
          ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m + 1)) +
        (2 * starRingEnd ℂ δ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
          ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m)) :=
      hi1.add hi2
    have hsplit1 : ∫ p : ℝ × ℝ,
        (((-2 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ (m + 1)) +
          (2 * starRingEnd ℂ δ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m)) +
         (2 * (a : ℂ)) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ m)) =
        (-2 : ℂ) * J a (m + 1) + (2 * starRingEnd ℂ δ) * J a m + (2 * (a : ℂ)) * J (a - 1) m := by
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsplit1] at hzero
    change (-2 : ℂ) * J a (m + 1) + (2 * starRingEnd ℂ δ) * J a m + (2 * (a : ℂ)) * J (a - 1) m = 0 at hzero
    by_cases ha0 : a = 0
    · subst ha0
      simp only [↓reduceIte, add_zero, Nat.cast_zero, mul_zero] at hzero ⊢
      linear_combination -hzero / 2
    · simp only [ha0, ↓reduceIte]
      linear_combination -hzero / 2
  -- Step 2: Base case `n = 0`: `J k 0 = if k = 0 then π else 0` via `∂_x - i ∂_y`!
  have hbase : ∀ a : ℕ, J a 0 = if a = 0 then (Real.pi : ℂ) else 0 := by
    intro a
    cases a with
    | zero =>
      simp only [↓reduceIte, J, pow_zero, mul_one]
      have hsplit : ∀ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) =
          Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + starRingEnd ℂ δ * (p.1 : ℂ)) *
            Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-starRingEnd ℂ δ * I) * (p.2 : ℂ)) := by
        intro p; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      simp_rw [hsplit]
      rw [Measure.volume_eq_prod,
        integral_prod_mul (f := fun x : ℝ => Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + starRingEnd ℂ δ * (x : ℂ)))
          (g := fun y : ℝ => Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + (-starRingEnd ℂ δ * I) * (y : ℂ)))]
      have hx := gaussianMoment_zero (a := 1) (by simp) (starRingEnd ℂ δ)
      have hy := gaussianMoment_zero (a := 1) (by simp) (-starRingEnd ℂ δ * I)
      simp only [gaussianMoment, pow_zero, mul_one] at hx hy
      rw [hx, hy]
      have hsq : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) =
          (Real.pi : ℂ) := by
        rw [div_one, ← Complex.cpow_add _ _ (ofReal_ne_zero.mpr Real.pi_ne_zero)]
        norm_num
      have hexp0 : Complex.exp ((starRingEnd ℂ δ) ^ 2 / 4) *
          Complex.exp ((-starRingEnd ℂ δ * I) ^ 2 / 4) = 1 := by
        rw [← Complex.exp_add]
        have : (starRingEnd ℂ δ) ^ 2 / 4 + (-starRingEnd ℂ δ * I) ^ 2 / 4 = 0 := by
          ring_nf; simp only [I_sq]; ring
        rw [this, Complex.exp_zero]
      calc ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp ((starRingEnd ℂ δ) ^ 2 / 4) *
            (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp ((-starRingEnd ℂ δ * I) ^ 2 / 4))
          = (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ)) *
            (Complex.exp ((starRingEnd ℂ δ) ^ 2 / 4) * Complex.exp ((-starRingEnd ℂ δ * I) ^ 2 / 4)) := by
              ring
        _ = (Real.pi : ℂ) := by rw [hsq, hexp0, mul_one]
    | succ a =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      -- Use conjugate Wirtinger operator `∂_x - i ∂_y` on `exp(-|z|^2) exp(δ* z*) (z*)^a`!
      -- Since `(∂_x - i ∂_y)(z*) = 0`, we get `-2 z* * (z*)^a = -2 (z*)^{a+1}`!
      let G : ℝ → ℝ → ℂ := fun x y =>
        Complex.exp (-((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (y : ℂ) * I)) *
          ((x : ℂ) - (y : ℂ) * I) ^ a
      let Gx : ℝ × ℝ → ℂ := fun p =>
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
          ((-2 * (p.1 : ℂ) + starRingEnd ℂ δ) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a +
            (a : ℂ) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1))
      let Gy : ℝ × ℝ → ℂ := fun p =>
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
          ((-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a +
            (a : ℂ) * (-I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1))
      have hdiff_pt : ∀ p : ℝ × ℝ,
          Gx p - I * Gy p =
            (-2 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a + 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 0) := by
        intro p
        dsimp only [Gx, Gy]
        rw [pow_succ ((p.1 : ℂ) - (p.2 : ℂ) * I) a, pow_zero, mul_one]
        set E := Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I))
        set u1 := ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a
        set u0 := ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1)
        calc E * ((-2 * (p.1 : ℂ) + starRingEnd ℂ δ) * u1 + (a : ℂ) * u0) -
              I * (E * ((-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I) * u1 + (a : ℂ) * -I * u0))
            = E * (((-2 * (p.1 : ℂ) + starRingEnd ℂ δ) - I * (-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I)) * u1 +
                ((a : ℂ) * (1 + I ^ 2)) * u0) := by ring
          _ = E * ((-2 * ((p.1 : ℂ) - (p.2 : ℂ) * I)) * u1) := by
              have h1 : I * (-2 * (p.2 : ℂ) - starRingEnd ℂ δ * I) =
                  -2 * ((p.2 : ℂ) * I) - starRingEnd ℂ δ * I ^ 2 := by ring
              rw [h1, I_sq]; ring
          _ = _ := by dsimp only [E, u1]; ring
      have hint_Gx : Integrable Gx := by
        have hrw : ∀ p : ℝ × ℝ, Gx p =
            (-1 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a + 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 0) +
            (-1 : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 1) +
            starRingEnd ℂ δ * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 0) +
            (a : ℂ) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 0) := by
          intro p; dsimp only [Gx]; rw [pow_succ ((p.1 : ℂ) - (p.2 : ℂ) * I) a, pow_one]; simp only [pow_zero, mul_one]; ring
        change Integrable (fun p => Gx p)
        simp_rw [hrw]
        exact ((((integrable_sb_exp_monomial δ (a + 1) 0).const_mul _).add
          ((integrable_sb_exp_monomial δ a 1).const_mul _)).add
          ((integrable_sb_exp_monomial δ a 0).const_mul _)).add
          ((integrable_sb_exp_monomial δ (a - 1) 0).const_mul _)
      have hint_Gy : Integrable Gy := by
        have hrw : ∀ p : ℝ × ℝ, Gy p =
            (-I) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a + 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 0) +
            I * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 1) +
            (-starRingEnd ℂ δ * I) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 0) +
            ((a : ℂ) * (-I)) * (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
              ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ (a - 1) * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 0) := by
          intro p
          dsimp only [Gy]
          rw [pow_succ ((p.1 : ℂ) - (p.2 : ℂ) * I) a, pow_one]
          simp only [pow_zero, mul_one]
          have hI : (-I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) + I * ((p.1 : ℂ) + (p.2 : ℂ) * I) =
              -2 * (p.2 : ℂ) := by
            calc (-I) * ((p.1 : ℂ) - (p.2 : ℂ) * I) + I * ((p.1 : ℂ) + (p.2 : ℂ) * I)
                = 2 * (p.2 : ℂ) * I ^ 2 := by ring
              _ = -2 * (p.2 : ℂ) := by rw [I_sq]; ring
          linear_combination -(Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ δ * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ a) * hI
        change Integrable (fun p => Gy p)
        simp_rw [hrw]
        exact ((((integrable_sb_exp_monomial δ (a + 1) 0).const_mul _).add
          ((integrable_sb_exp_monomial δ a 1).const_mul _)).add
          ((integrable_sb_exp_monomial δ a 0).const_mul _)).add
          ((integrable_sb_exp_monomial δ (a - 1) 0).const_mul _)
      have hG_int : Integrable (fun p : ℝ × ℝ => G p.1 p.2) := by
        simpa only [G, pow_zero, mul_one] using integrable_sb_exp_monomial δ a 0
      have hIntGx : ∫ p : ℝ × ℝ, Gx p = 0 := by
        rw [Measure.volume_eq_prod, integral_prod_symm Gx hint_Gx]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hint_Gx.prod_left_ae, hG_int.prod_left_ae] with y hGxy hGy'
        refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => G x y) (fun x => ?_) hGxy hGy'
        have hx : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
        have he1 : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2 + (y : ℂ) ^ 2)))
            (Complex.exp (-((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * (-2 * (x : ℂ))) x := by
          convert (((hx.pow 2).add_const ((y : ℂ) ^ 2)).neg).cexp using 1
          simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]; ring
        have he2 : HasDerivAt (fun t : ℝ => Complex.exp (starRingEnd ℂ δ * ((t : ℂ) - (y : ℂ) * I)))
            (Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (y : ℂ) * I)) * starRingEnd ℂ δ) x := by
          convert ((hx.sub_const ((y : ℂ) * I)).const_mul (starRingEnd ℂ δ)).cexp using 1; simp
        have hp1 : HasDerivAt (fun t : ℝ => ((t : ℂ) - (y : ℂ) * I) ^ a)
            ((a : ℂ) * ((x : ℂ) - (y : ℂ) * I) ^ (a - 1)) x := by
          convert (hx.sub_const ((y : ℂ) * I)).pow a using 1; simp
        convert (he1.mul he2).mul hp1 using 1; dsimp only [Gx, Pi.mul_apply]; ring
      have hIntGy : ∫ p : ℝ × ℝ, Gy p = 0 := by
        rw [Measure.volume_eq_prod, integral_prod Gy hint_Gy]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hint_Gy.prod_right_ae, hG_int.prod_right_ae] with x hGyx hGx'
        refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun y => G x y) (fun y => ?_) hGyx hGx'
        have hy : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
        have he1 : HasDerivAt (fun t : ℝ => Complex.exp (-((x : ℂ) ^ 2 + (t : ℂ) ^ 2)))
            (Complex.exp (-((x : ℂ) ^ 2 + (y : ℂ) ^ 2)) * (-2 * (y : ℂ))) y := by
          convert (((hy.pow 2).const_add ((x : ℂ) ^ 2)).neg).cexp using 1
          simp only [Pi.neg_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]; ring
        have he2 : HasDerivAt (fun t : ℝ => Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (t : ℂ) * I)))
            (Complex.exp (starRingEnd ℂ δ * ((x : ℂ) - (y : ℂ) * I)) * (-starRingEnd ℂ δ * I)) y := by
          convert (((hy.mul_const I).const_sub (x : ℂ)).const_mul (starRingEnd ℂ δ)).cexp using 1; ring
        have hp1 : HasDerivAt (fun t : ℝ => ((x : ℂ) - (t : ℂ) * I) ^ a)
            ((a : ℂ) * (-I) * ((x : ℂ) - (y : ℂ) * I) ^ (a - 1)) y := by
          convert ((hy.mul_const I).const_sub (x : ℂ)).pow a using 1; ring
        convert (he1.mul he2).mul hp1 using 1; dsimp only [Gy, Pi.mul_apply]; ring
      have hzero : ∫ p : ℝ × ℝ, (Gx p - I * Gy p) = 0 := by
        rw [integral_sub hint_Gx (hint_Gy.const_mul I), integral_const_mul, hIntGx, hIntGy]; simp
      simp_rw [hdiff_pt] at hzero
      rw [integral_const_mul] at hzero
      change (-2 : ℂ) * J (a + 1) 0 = 0 at hzero
      linear_combination -hzero / 2
  -- Step 3: Induction on `n` using `hbase` and `hstep_n`
  have hJ : ∀ n k : ℕ, J k n =
      (Real.pi : ℂ) * if k ≤ n then
        ((Nat.factorial n : ℂ) / (Nat.factorial (n - k) : ℂ)) * (starRingEnd ℂ δ) ^ (n - k)
      else 0 := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [hbase k]
      cases k with
      | zero => simp
      | succ k => simp
    | succ m ih =>
      intro k
      rw [hstep_n k m, ih k]
      cases k with
      | zero =>
        have hfac_ne : (Nat.factorial m : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hfac1_ne : (Nat.factorial (m + 1) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
        simp only [↓reduceIte, add_zero, Nat.zero_le, Nat.sub_zero,
          div_self hfac_ne, div_self hfac1_ne, one_mul, pow_succ']
        ring
      | succ j =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [ih j]
        by_cases hjm : j + 1 ≤ m
        · have hjle : j ≤ m := by omega
          have hjm1 : j + 1 ≤ m + 1 := by omega
          have hsub1 : m + 1 - (j + 1) = m - j := by omega
          have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
          simp only [hjm, hjle, hjm1, ↓reduceIte, hsub1]
          rw [hsub2, pow_succ', Nat.factorial_succ m, Nat.factorial_succ (m - (j + 1))]
          push_cast
          have hne : (Nat.factorial (m - (j + 1)) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hne2 : ((m - (j + 1) + 1 : ℕ) : ℂ) ≠ 0 := by
            exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
          have hadd_nat : (m - (j + 1) + 1) + (j + 1) = m + 1 := by omega
          have hadd_c : ((m - (j + 1) + 1 : ℕ) : ℂ) + ((j + 1 : ℕ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by
            exact_mod_cast hadd_nat
          push_cast at hadd_c ⊢
          have hm_eq : (m : ℂ) = ((m - (j + 1) : ℕ) : ℂ) + (j : ℂ) + 1 := by
            linear_combination -hadd_c
          field_simp [hne, hne2]
          rw [hm_eq]; ring
        · by_cases hjeq : j = m
          · subst hjeq
            simp only [hjm, le_refl, ↓reduceIte, mul_zero, zero_add, Nat.sub_self,
              Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, Nat.factorial_succ,
              Nat.cast_mul]
            ring
          · have hjgt : ¬ j ≤ m := by omega
            have hj1gt : ¬ j + 1 ≤ m + 1 := by omega
            simp [hjm, hjgt, hj1gt]
  rw [hJ n k]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Exact monomial Segal–Bargmann inner product `⟨z^i | z^j⟩_SB = i! δ_{i,j}` (Appendix G Eq. (154)). -/
theorem sbInner1_monomial (i j : ℕ) :
    sbInner1 (fun z => z ^ i) (fun z => z ^ j) = if i = j then (Nat.factorial i : ℂ) else 0 := by
  have h := sbInner1_exp_mul_pow 0 i j
  simp only [map_zero, zero_mul, Complex.exp_zero, mul_one] at h
  have hrew : sbInner1 (fun z => z ^ i) (fun z => z ^ j) =
      (1 / (Real.pi : ℂ)) *
        ∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ i *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ j := by
    unfold sbInner1
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hconj : starRingEnd ℂ (((p.1 : ℂ) + (p.2 : ℂ) * I) ^ i) =
        ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ i := by
      rw [map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
  rw [hrew, h]
  by_cases hij : i = j
  · subst hij
    simp
  · by_cases hle : i ≤ j
    · have hpos : 0 < j - i := by omega
      simp [hij, hle, zero_pow (Nat.ne_of_gt hpos)]
    · simp [hij, hle]

/-- **Section 3.1 Eq. (11) & Eq. (17)**: Exact orthonormality of Fock stellar functions
`fockStellar n z = z^n / √(n!)` in the 2D Lebesgue Segal–Bargmann inner product. -/
theorem sbInner1_fockStellar_orthonormal (i j : ℕ) :
    sbInner1 (fockStellar i) (fockStellar j) = if i = j then 1 else 0 := by
  have hscal : sbInner1 (fockStellar i) (fockStellar j) =
      (1 / ((Real.sqrt (Nat.factorial i) : ℝ) : ℂ)) *
      (1 / ((Real.sqrt (Nat.factorial j) : ℝ) : ℂ)) *
      sbInner1 (fun z => z ^ i) (fun z => z ^ j) := by
    unfold sbInner1 fockStellar
    have hpull :
        ∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (((p.1 : ℂ) + (p.2 : ℂ) * I) ^ i / ((Real.sqrt (Nat.factorial i) : ℝ) : ℂ)) *
            (((p.1 : ℂ) + (p.2 : ℂ) * I) ^ j / ((Real.sqrt (Nat.factorial j) : ℝ) : ℂ)) =
        ((1 / ((Real.sqrt (Nat.factorial i) : ℝ) : ℂ)) *
          (1 / ((Real.sqrt (Nat.factorial j) : ℝ) : ℂ))) *
        ∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (((p.1 : ℂ) + (p.2 : ℂ) * I) ^ i) *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ j := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [map_div₀, Complex.conj_ofReal]
      ring
    rw [hpull]
    ring
  rw [hscal, sbInner1_monomial]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hfac_pos : (0 : ℝ) < (Nat.factorial i : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
    have hsq : ((Real.sqrt (Nat.factorial i) : ℝ) : ℂ) ^ 2 = (Nat.factorial i : ℂ) := by
      rw [sq, ← ofReal_mul, Real.mul_self_sqrt hfac_pos.le, ofReal_natCast]
    have hne : ((Real.sqrt (Nat.factorial i) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hfac_pos)
    field_simp [hne]
    exact hsq.symm
  · simp [hij]

/-- **Appendix B Eqs. (59)–(66)**: Reproducing property `⟨e_a | z^n⟩_SB = a^n` of the
Segal–Bargmann reproducing kernel `e_a(z) = exp(a* z)`. -/
theorem sbInner1_reproducing_monomial (a : ℂ) (n : ℕ) :
    sbInner1 (sbReproducingKernel a) (fun z => z ^ n) = a ^ n := by
  have h := sbInner1_exp_mul_pow (starRingEnd ℂ a) 0 n
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, pow_zero, mul_one,
    div_self hfac_ne, one_mul, starRingEnd_self_apply] at h
  have hrew : sbInner1 (sbReproducingKernel a) (fun z => z ^ n) =
      (1 / (Real.pi : ℂ)) *
        ∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (a * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n := by
    unfold sbInner1 sbReproducingKernel
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only
    have hconj : starRingEnd ℂ (Complex.exp (starRingEnd ℂ a * ((p.1 : ℂ) + (p.2 : ℂ) * I))) =
        Complex.exp (a * ((p.1 : ℂ) - (p.2 : ℂ) * I)) := by
      rw [← Complex.exp_conj, map_mul, starRingEnd_self_apply, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring_nf
    rw [hconj]
  exact hrew.trans h

/-- Exact inner product of two Segal–Bargmann reproducing kernels `⟨e_a | e_b⟩_SB = exp(a b*)`
(Appendix B Eq. (62)/(66)) and normalized coherent-state Gaussian kernel `|⟨α | β⟩|^2 = exp(-‖α - β‖^2)`. -/
theorem sbInner1_reproducing_kernel_pair (a b : ℂ) :
    sbInner1 (sbReproducingKernel a) (sbReproducingKernel b) =
      Complex.exp (a * starRingEnd ℂ b) := by
  unfold sbInner1 sbReproducingKernel
  have hsplit : ∀ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (Complex.exp (starRingEnd ℂ a * ((p.1 : ℂ) + (p.2 : ℂ) * I))) *
        Complex.exp (starRingEnd ℂ b * ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (a + starRingEnd ℂ b) * (p.1 : ℂ)) *
        Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (a - starRingEnd ℂ b)) * (p.2 : ℂ)) := by
    intro p
    rw [← Complex.exp_conj, map_mul, starRingEnd_self_apply, map_add, map_mul,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  simp_rw [hsplit]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (f := fun x : ℝ => Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + (a + starRingEnd ℂ b) * (x : ℂ)))
      (g := fun y : ℝ => Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + (-I * (a - starRingEnd ℂ b)) * (y : ℂ)))]
  have hx := gaussianMoment_zero (a := 1) (by simp) (a + starRingEnd ℂ b)
  have hy := gaussianMoment_zero (a := 1) (by simp) (-I * (a - starRingEnd ℂ b))
  simp only [gaussianMoment, pow_zero, mul_one] at hx hy
  rw [hx, hy]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) =
      (Real.pi : ℂ) := by
    rw [div_one, ← Complex.cpow_add _ _ hpi]; norm_num
  have hexp : Complex.exp ((a + starRingEnd ℂ b) ^ 2 / 4) *
      Complex.exp ((-I * (a - starRingEnd ℂ b)) ^ 2 / 4) =
      Complex.exp (a * starRingEnd ℂ b) := by
    rw [← Complex.exp_add]
    congr 1
    ring_nf
    simp only [I_sq]
    ring
  calc (1 / (Real.pi : ℂ)) *
        (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp ((a + starRingEnd ℂ b) ^ 2 / 4) *
          (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) *
            Complex.exp ((-I * (a - starRingEnd ℂ b)) ^ 2 / 4)))
      = (1 / (Real.pi : ℂ)) *
        ((((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ)) *
          (Complex.exp ((a + starRingEnd ℂ b) ^ 2 / 4) *
            Complex.exp ((-I * (a - starRingEnd ℂ b)) ^ 2 / 4))) := by ring
    _ = Complex.exp (a * starRingEnd ℂ b) := by
        rw [hsq, hexp]; field_simp [hpi]

/-- Exact coherent-state overlap and Gaussian RBF kernel `|⟨α | β⟩_SB|^2 = exp(-‖α - β‖^2)`. -/
theorem coherentStellar_sbKernel1_eq_gaussian (α β : ℂ) :
    sbKernel1 (coherentStellar α) (coherentStellar β) = Real.exp (-‖α - β‖ ^ 2) := by
  have hinner : sbInner1 (coherentStellar α) (coherentStellar β) =
      Complex.exp (starRingEnd ℂ α * β - (((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) := by
    have hfactor : ∀ z : ℂ,
        coherentStellar α z =
          Complex.exp (-(((‖α‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) * sbReproducingKernel (starRingEnd ℂ α) z := by
      intro z
      unfold coherentStellar sbReproducingKernel
      rw [starRingEnd_self_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hfactorβ : ∀ z : ℂ,
        coherentStellar β z =
          Complex.exp (-(((‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) * sbReproducingKernel (starRingEnd ℂ β) z := by
      intro z
      unfold coherentStellar sbReproducingKernel
      rw [starRingEnd_self_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    unfold sbInner1
    simp_rw [hfactor, hfactorβ, map_mul, ← Complex.exp_conj, map_neg, Complex.conj_ofReal]
    have hpull :
        ∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            (Complex.exp (-(((‖α‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) *
              starRingEnd ℂ (sbReproducingKernel (starRingEnd ℂ α) ((p.1 : ℂ) + (p.2 : ℂ) * I))) *
            (Complex.exp (-(((‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) *
              sbReproducingKernel (starRingEnd ℂ β) ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        (Complex.exp (-(((‖α‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) *
          Complex.exp (-(((‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ))) *
        ∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (sbReproducingKernel (starRingEnd ℂ α) ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
            sbReproducingKernel (starRingEnd ℂ β) ((p.1 : ℂ) + (p.2 : ℂ) * I) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_); ring
    rw [hpull]
    have hpair := sbInner1_reproducing_kernel_pair (starRingEnd ℂ α) (starRingEnd ℂ β)
    unfold sbInner1 at hpair
    rw [mul_left_comm, hpair, starRingEnd_self_apply, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  unfold sbKernel1
  rw [hinner, Complex.norm_exp, ← Real.exp_nat_mul]
  congr 1
  simp only [sub_re, mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add, ofReal_re]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [sub_re, sub_im]
  ring

/-- **Section 6 Eqs. (46)–(50) & Appendix G.1 Eqs. (154)–(157)**: Qudit stellar polynomials
preserve exact Euclidean inner products in Segal–Bargmann space, with `n_{d,j} = 1 / √(j!)`. -/
theorem quditStellar_sbInner1_eq_dot {d : ℕ} (α₁ α₂ : Fin d → ℂ) :
    sbInner1 (quditStellar α₁) (quditStellar α₂) =
      ∑ j : Fin d, starRingEnd ℂ (α₁ j) * α₂ j := by
  unfold sbInner1 quditStellar
  have hexpand : ∀ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (∑ i : Fin d, α₁ i * fockStellar i.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
        (∑ j : Fin d, α₂ j * fockStellar j.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      ∑ i : Fin d, ∑ j : Fin d,
        (starRingEnd ℂ (α₁ i) * α₂ j) *
          (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (fockStellar i.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
            fockStellar j.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
    intro p
    rw [map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  simp_rw [hexpand]
  have hint_ij : ∀ i j : Fin d, Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (fockStellar i.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
        fockStellar j.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
    intro i j
    have h0 := integrable_sb_exp_monomial 0 i.val j.val
    simp only [map_zero, zero_mul, Complex.exp_zero, mul_one] at h0
    have hrew : (fun p : ℝ × ℝ =>
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          starRingEnd ℂ (fockStellar i.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
          fockStellar j.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        (fun p : ℝ × ℝ =>
          ((1 / ((Real.sqrt (Nat.factorial i.val) : ℝ) : ℂ)) *
            (1 / ((Real.sqrt (Nat.factorial j.val) : ℝ) : ℂ))) *
          (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ i.val *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ j.val)) := by
      ext p
      unfold fockStellar
      rw [map_div₀, map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hrew]
    exact h0.const_mul _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hint_ij i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ => (hint_ij _ j).const_mul _), integral_const_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  have hinner : ∀ j : Fin d,
      1 / (Real.pi : ℂ) *
        ((starRingEnd ℂ (α₁ i) * α₂ j) *
          ∫ p : ℝ × ℝ,
            Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              starRingEnd ℂ (fockStellar i.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
              fockStellar j.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
      if i = j then starRingEnd ℂ (α₁ i) * α₂ j else 0 := by
    intro j
    have horth := sbInner1_fockStellar_orthonormal i.val j.val
    unfold sbInner1 at horth
    calc 1 / (Real.pi : ℂ) *
          ((starRingEnd ℂ (α₁ i) * α₂ j) *
            ∫ p : ℝ × ℝ,
              Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                starRingEnd ℂ (fockStellar i.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                fockStellar j.val ((p.1 : ℂ) + (p.2 : ℂ) * I))
        = (starRingEnd ℂ (α₁ i) * α₂ j) *
            (1 / (Real.pi : ℂ) *
              ∫ p : ℝ × ℝ,
                Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                  starRingEnd ℂ (fockStellar i.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                  fockStellar j.val ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by ring
      _ = (starRingEnd ℂ (α₁ i) * α₂ j) * (if i.val = j.val then 1 else 0) := by rw [horth]
      _ = if i = j then starRingEnd ℂ (α₁ i) * α₂ j else 0 := by
          by_cases h : i = j
          · subst h; simp
          · have hval : i.val ≠ j.val := fun hv => h (Fin.ext hv)
            simp [h, hval]
  simp_rw [hinner]
  simp

/-- **Appendix A Remarks 1–2 & Section 3.2 Eq. (22)**: Both the Gram matrix `G_{i,j} = ⟨v_i | v_j⟩`
and the fidelity kernel Gram matrix `K_{i,j} = |⟨v_i | v_j⟩|^2` are Hermitian positive semidefinite
for any vectors in any complex inner product space (correcting Appendix A Eqs. (55)–(57)'s
conjugate-linearity slip `x_i^* v_i` in the bra). -/
theorem gram_and_fidelity_kernel_posSemidef
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (v : Fin N → H) :
    Matrix.PosSemidef (Matrix.of fun i j : Fin N => inner ℂ (v i) (v j)) ∧
    Matrix.PosSemidef (Matrix.of fun i j : Fin N => ((‖inner ℂ (v i) (v j)‖ ^ 2 : ℝ) : ℂ)) := by
  have hG : Matrix.PosSemidef (Matrix.of fun i j : Fin N => inner ℂ (v i) (v j)) := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      simp [Matrix.conjTranspose_apply, inner_conj_symm]
    · have hsum :
          star x ⬝ᵥ (Matrix.of fun i j : Fin N => inner ℂ (v i) (v j)).mulVec x =
            inner ℂ (∑ i : Fin N, x i • v i) (∑ j : Fin N, x j • v j) := by
        rw [sum_inner]
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
          RCLike.star_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_smul_left, inner_smul_right]
        ring
      rw [hsum, inner_self_eq_norm_sq_to_K]
      change (0 : ℂ) ≤ ((‖∑ i : Fin N, x i • v i‖ : ℝ) : ℂ) ^ 2
      rw [← Complex.ofReal_pow, Complex.le_def, Complex.zero_re, Complex.zero_im,
        Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_nonneg _, rfl⟩
  refine ⟨hG, ?_⟩
  -- Schur product `K = G ∘ Gᵀ` (since `G_{i,j} * G_{j,i} = |⟨v_i | v_j⟩|^2`)
  have hhad := hG.hadamard hG.transpose
  convert hhad using 1
  ext i j
  simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.transpose_apply]
  rw [← inner_conj_symm (v j) (v i), Complex.mul_conj', Complex.ofReal_pow]

/-! ### Part 3: Confirmed Erratum `e001` — Segal–Bargmann normalizability (`‖a‖ < 1` vs `Re(a) > -1`) -/

/-- Exact 1-mode Segal–Bargmann Gaussian norm-squared integrand `e^{-|z|^2} |e^{-a/2 z^2}|^2`. -/
noncomputable def sbGaussianNormSq1 (a : ℂ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
    ‖Complex.exp (-a / 2 * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)‖ ^ 2

lemma sbGaussianNormSq1_eq (a : ℂ) (p : ℝ × ℝ) :
    sbGaussianNormSq1 a p =
      Real.exp (-((1 + a.re) * p.1 ^ 2 + (1 - a.re) * p.2 ^ 2 - 2 * a.im * p.1 * p.2)) := by
  unfold sbGaussianNormSq1
  rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  simp only [div_eq_mul_inv, neg_mul, neg_re, mul_re, mul_im, sq, add_re, add_im,
    ofReal_re, ofReal_im, I_re, I_im, inv_re, inv_im, re_ofNat, im_ofNat, normSq_ofNat]
  ring

/-- **Repaired 1-mode Segal–Bargmann normalizability (repairing p. 8 `Re(a) > -1`)**:
`exp(-a/2 z^2)` is square-integrable in Segal–Bargmann space if `‖a‖ < 1` (and more generally
for any `b, c` and polynomial factor). -/
theorem sbGaussianNormSq1_integrable_of_norm_lt_one {a : ℂ} (ha : ‖a‖ < 1) :
    Integrable (sbGaussianNormSq1 a) := by
  have hpos : 0 < 1 - ‖a‖ := sub_pos.mpr ha
  have hdom : Integrable (fun p : ℝ × ℝ =>
      Real.exp (-(1 - ‖a‖) * p.1 ^ 2) * Real.exp (-(1 - ‖a‖) * p.2 ^ 2)) :=
    (integrable_exp_neg_mul_sq hpos).mul_prod (integrable_exp_neg_mul_sq hpos)
  refine hdom.mono' (by unfold sbGaussianNormSq1; fun_prop) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by unfold sbGaussianNormSq1; positivity), sbGaussianNormSq1_eq,
    ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  -- Key Cauchy–Schwarz inequality: `a.re (x^2 - y^2) - 2 a.im x y ≥ -‖a‖ (x^2 + y^2)`
  have hcs : -(‖a‖ * (p.1 ^ 2 + p.2 ^ 2)) ≤ a.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a.im * p.1 * p.2 := by
    have hsq_le : (a.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a.im * p.1 * p.2) ^ 2 ≤
        (‖a‖ * (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
      have hnorm : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [mul_pow, hnorm]
      have hdiff :
          (a.re ^ 2 + a.im ^ 2) * (p.1 ^ 2 + p.2 ^ 2) ^ 2 -
            (a.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a.im * p.1 * p.2) ^ 2 =
          (a.im * (p.1 ^ 2 - p.2 ^ 2) + 2 * a.re * p.1 * p.2) ^ 2 := by ring
      nlinarith [sq_nonneg (a.im * (p.1 ^ 2 - p.2 ^ 2) + 2 * a.re * p.1 * p.2)]
    have habs : |a.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a.im * p.1 * p.2| ≤
        ‖a‖ * (p.1 ^ 2 + p.2 ^ 2) := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ ‖a‖ * (p.1 ^ 2 + p.2 ^ 2))]
      exact sq_le_sq.mp hsq_le
    linarith [neg_abs_le (a.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a.im * p.1 * p.2)]
  linarith

/-- **Confirmed Erratum `e001` (witness 1, §3.1 p. 8)**:
`a = 1` satisfies the paper's printed normalizability condition `Re(a) > -1` (since `1 > -1`),
yet `exp(-z^2 / 2)` is NOT in Segal–Bargmann space: its weighted norm-squared integrand equals
`exp(-2 x^2)` independent of `y`, which has infinite integral on `ℝ × ℝ`! -/
theorem erratum_e001_sb_normalizability_real_one :
    (-1 : ℝ) < (1 : ℂ).re ∧ ¬ Integrable (sbGaussianNormSq1 1) := by
  refine ⟨by norm_num, fun hint => ?_⟩
  have heq : sbGaussianNormSq1 1 = fun p : ℝ × ℝ => Real.exp (-2 * p.1 ^ 2) := by
    ext p
    rw [sbGaussianNormSq1_eq]
    simp only [one_re, one_im]
    ring_nf
  rw [heq] at hint
  have hslice := hint.prod_right_ae
  obtain ⟨x, hx⟩ := hslice.exists
  have hx' : Integrable (fun _ : ℝ => Real.exp (-2 * x ^ 2)) := hx
  have hpos : (0 : ℝ) < Real.exp (-2 * x ^ 2) := Real.exp_pos _
  have hconst := integrable_const_iff.mp hx'
  rcases hconst with h0 | hfin
  · exact hpos.ne' h0
  · exact absurd hfin.measure_univ_lt_top (by simp)

/-- **Confirmed Erratum `e001` (witness 2, §3.1 p. 8)**:
`a = I` also satisfies `Re(a) = 0 > -1`, yet `exp(-I z^2 / 2)` is NOT in Segal–Bargmann space:
its weighted norm-squared integrand is `exp(-(x - y)^2)`, which is constant along `x = y` and
not integrable on `ℝ × ℝ`. -/
theorem erratum_e001_sb_normalizability_imag_I :
    (-1 : ℝ) < Complex.I.re ∧ ¬ Integrable (sbGaussianNormSq1 Complex.I) := by
  refine ⟨by norm_num, fun hint => ?_⟩
  have heq : sbGaussianNormSq1 Complex.I = fun p : ℝ × ℝ => Real.exp (-(p.1 - p.2) ^ 2) := by
    ext p
    rw [sbGaussianNormSq1_eq]
    simp only [I_re, I_im]
    congr 1; ring
  rw [heq] at hint
  have hslice := hint.prod_right_ae
  have hnorm : ∀ x : ℝ, ∫ y : ℝ, Real.exp (-(x - y) ^ 2) = Real.sqrt Real.pi := by
    intro x
    have h1 : (fun y : ℝ => Real.exp (-(x - y) ^ 2)) =
        (fun y : ℝ => Real.exp (-(1 : ℝ) * (y + (-x)) ^ 2)) := by
      ext y; congr 1; ring
    rw [h1, integral_add_right_eq_self (fun y : ℝ => Real.exp (-(1 : ℝ) * y ^ 2)) (-x),
      integral_gaussian 1, div_one]
  have hint_outer : Integrable (fun x : ℝ => ∫ y : ℝ, Real.exp (-(x - y) ^ 2)) :=
    hint.integral_prod_left
  simp_rw [hnorm] at hint_outer
  have hconst := integrable_const_iff.mp hint_outer
  rcases hconst with h0 | hfin
  · exact (Real.sqrt_pos.mpr Real.pi_pos).ne' h0
  · exact absurd hfin.measure_univ_lt_top (by simp)

/-- **Confirmed Erratum `e001` (witness 3, §4 p. 10 multi-mode off-diagonal)**:
Even when ALL diagonal entries vanish (`A_{j,j} = 0`, satisfying both printed `Re(A_{j,j}) > -1`
and `|A_{j,j}| < 1`), off-diagonal coupling `A = [[0, 1], [1, 0]]` produces a non-integrable
2-mode Gaussian `exp(-z₁ z₂)` whose weighted norm-squared integrand on `ℝ^4` is
`exp(-(x₁+x₂)^2 - (y₁-y₂)^2)` — independent of the unbounded direction `(x₁ - x₂, y₁ + y₂)`. -/
theorem erratum_e001_sb_normalizability_multimode_offdiag :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    (∀ j : Fin 2, (-1 : ℝ) < (A j j).re) ∧
    ¬ Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) *
        ‖Complex.exp (-((p.1.1 : ℂ) + (p.1.2 : ℂ) * I) * ((p.2.1 : ℂ) + (p.2.2 : ℂ) * I))‖ ^ 2) := by
  intro A
  refine ⟨fun j => by fin_cases j <;> norm_num [A], fun hint => ?_⟩
  have hrew : (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      Real.exp (-(p.1.1 ^ 2 + p.1.2 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) *
        ‖Complex.exp (-((p.1.1 : ℂ) + (p.1.2 : ℂ) * I) * ((p.2.1 : ℂ) + (p.2.2 : ℂ) * I))‖ ^ 2) =
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        Real.exp (-(p.1.1 + p.2.1) ^ 2) * Real.exp (-(p.1.2 - p.2.2) ^ 2)) := by
    ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
    rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    simp only [mul_re, neg_re, neg_im, add_re, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    ring
  rw [hrew] at hint
  have hint_outer : Integrable (fun q₁ : ℝ × ℝ =>
      ∫ q₂ : ℝ × ℝ, Real.exp (-(q₁.1 + q₂.1) ^ 2) * Real.exp (-(q₁.2 - q₂.2) ^ 2)) :=
    hint.integral_prod_left
  have hinner : ∀ q₁ : ℝ × ℝ,
      ∫ q₂ : ℝ × ℝ, Real.exp (-(q₁.1 + q₂.1) ^ 2) * Real.exp (-(q₁.2 - q₂.2) ^ 2) = Real.pi := by
    intro ⟨x₁, y₁⟩
    dsimp only
    rw [Measure.volume_eq_prod, integral_prod_mul (fun x₂ : ℝ => Real.exp (-(x₁ + x₂) ^ 2))
      (fun y₂ : ℝ => Real.exp (-(y₁ - y₂) ^ 2))]
    have h1 : ∫ x₂ : ℝ, Real.exp (-(x₁ + x₂) ^ 2) = Real.sqrt Real.pi := by
      have : (fun x₂ : ℝ => Real.exp (-(x₁ + x₂) ^ 2)) =
          (fun x₂ : ℝ => Real.exp (-(1 : ℝ) * (x₂ + x₁) ^ 2)) := by
        ext x₂; congr 1; ring
      rw [this, integral_add_right_eq_self (fun x₂ : ℝ => Real.exp (-(1 : ℝ) * x₂ ^ 2)) x₁,
        integral_gaussian 1, div_one]
    have h2 : ∫ y₂ : ℝ, Real.exp (-(y₁ - y₂) ^ 2) = Real.sqrt Real.pi := by
      have : (fun y₂ : ℝ => Real.exp (-(y₁ - y₂) ^ 2)) =
          (fun y₂ : ℝ => Real.exp (-(1 : ℝ) * (y₂ + (-y₁)) ^ 2)) := by
        ext y₂; congr 1; ring
      rw [this, integral_add_right_eq_self (fun y₂ : ℝ => Real.exp (-(1 : ℝ) * y₂ ^ 2)) (-y₁),
        integral_gaussian 1, div_one]
    rw [h1, h2, Real.mul_self_sqrt Real.pi_pos.le]
  simp_rw [hinner] at hint_outer
  have hconst := integrable_const_iff.mp hint_outer
  rcases hconst with h0 | hfin
  · exact Real.pi_ne_zero h0
  · have h := hfin.measure_univ_lt_top
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod,
      Real.volume_univ] at h
    simp at h

/-! ### Part 4: General finite-rank CV kernels, multi-mode factorization & Erratum `e002` -/

/-- Exact 1-mode Gaussian stellar function `G(z) = exp(-a/2 z^2 + b z + c)` (Eq. (15) with `n = 0`). -/
noncomputable def gaussianStellar1 (a b c z : ℂ) : ℂ :=
  Complex.exp (-a / 2 * z ^ 2 + b * z + c)

/-- Exact 1-mode finite stellar-rank `n` state `F⋆(z) = exp(-a/2 z^2 + b z + c) ∑_{j=0}^n β_j z^j`
(Section 3.1 Eq. (15)). -/
noncomputable def finiteRankStellar1 (n : ℕ) (a b c : ℂ) (β : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  gaussianStellar1 a b c z * ∑ j : Fin (n + 1), β j * z ^ j.val

/-- Exact `m`-mode product of single-mode finite-rank states (separating single- and multi-mode
encodings per Intake Obligation 2). -/
noncomputable def productModeStellar (m : ℕ) (F : Fin m → ℂ → ℂ) (z : Fin m → ℂ) : ℂ :=
  ∏ k : Fin m, F k (z k)

/-- **Multi-mode product factorization**: For any `m`-mode tensor-product CV feature map, the
`m`-mode Segal–Bargmann inner product and quantum kernel factorize exactly into the product of
single-mode overlaps and kernels. -/
theorem sbInner_productMode_eq_prod (m : ℕ) (F₁ F₂ : Fin m → ℂ → ℂ) :
    sbInner m (productModeStellar m F₁) (productModeStellar m F₂) =
      ∏ k : Fin m, sbInner1 (F₁ k) (F₂ k) := by
  unfold sbInner sbInner1 productModeStellar
  have hrew : ∀ p : Fin m → ℝ × ℝ,
      Complex.exp (-∑ k : Fin m, ((p k).1 : ℂ) ^ 2 + -∑ k : Fin m, ((p k).2 : ℂ) ^ 2) *
        starRingEnd ℂ (∏ k : Fin m, F₁ k (((p k).1 : ℂ) + ((p k).2 : ℂ) * I)) *
        (∏ k : Fin m, F₂ k (((p k).1 : ℂ) + ((p k).2 : ℂ) * I)) =
      ∏ k : Fin m,
        (Complex.exp (-(((p k).1 : ℂ) ^ 2 + ((p k).2 : ℂ) ^ 2)) *
          starRingEnd ℂ (F₁ k (((p k).1 : ℂ) + ((p k).2 : ℂ) * I)) *
          F₂ k (((p k).1 : ℂ) + ((p k).2 : ℂ) * I)) := by
    intro p
    rw [map_prod, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      Complex.exp_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    congr 2; congr 1; ring
  simp_rw [hrew]
  rw [MeasureTheory.volume_pi, integral_fintype_prod_eq_prod (f := fun (k : Fin m) (q : ℝ × ℝ) =>
      Complex.exp (-((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (F₁ k ((q.1 : ℂ) + (q.2 : ℂ) * I)) *
        F₂ k ((q.1 : ℂ) + (q.2 : ℂ) * I)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div_pow]

theorem sbKernel_productMode_eq_prod (m : ℕ) (F₁ F₂ : Fin m → ℂ → ℂ) :
    sbKernel m (productModeStellar m F₁) (productModeStellar m F₂) =
      ∏ k : Fin m, sbKernel1 (F₁ k) (F₂ k) := by
  unfold sbKernel sbKernel1
  rw [sbInner_productMode_eq_prod, norm_prod, Finset.prod_pow]

/-- Exact 1-mode Gaussian Segal–Bargmann overlap (repaired `d_{0,1,2} = +I * (a₁* - a₂)`):
when `‖a₁‖ < 1` and `‖a₂‖ < 1`, both `a₀₁ = 1 + (a₁* + a₂)/2` and the Schur complement
`a₁₂ = (1 - a₁* a₂) / a₀₁` have strictly positive real part, and the 2D SB integral equals
`exp(c₁* + c₂ + b₀₁^2/(4 a₀₁) + b₁₂^2/(4 a₁₂)) / (a₀₁^(1/2) * a₁₂^(1/2))`. -/
theorem sbInner1_gaussianStellar1_repaired
    {a₁ a₂ : ℂ} (ha₁ : ‖a₁‖ < 1) (ha₂ : ‖a₂‖ < 1) (b₁ b₂ c₁ c₂ : ℂ) :
    let a01 : ℂ := 1 + starRingEnd ℂ a₁ / 2 + a₂ / 2
    let a02 : ℂ := 1 - starRingEnd ℂ a₁ / 2 - a₂ / 2
    let b01 : ℂ := starRingEnd ℂ b₁ + b₂
    let b02 : ℂ := -I * (starRingEnd ℂ b₁ - b₂)
    let d012 : ℂ := I * (starRingEnd ℂ a₁ - a₂)
    let a12 : ℂ := a02 - d012 ^ 2 / (4 * a01)
    let b12 : ℂ := b02 + b01 * d012 / (2 * a01)
    0 < a01.re ∧ 0 < a12.re ∧
    a01 * a12 = 1 - starRingEnd ℂ a₁ * a₂ ∧
    sbInner1 (gaussianStellar1 a₁ b₁ c₁) (gaussianStellar1 a₂ b₂ c₂) =
      Complex.exp (starRingEnd ℂ c₁ + c₂ + b01 ^ 2 / (4 * a01) + b12 ^ 2 / (4 * a12)) /
        (a01 ^ (1 / 2 : ℂ) * a12 ^ (1 / 2 : ℂ)) := by
  intro a01 a02 b01 b02 d012 a12 b12
  have ha1_re : |a₁.re| < 1 := (Complex.abs_re_le_norm a₁).trans_lt ha₁
  have ha2_re : |a₂.re| < 1 := (Complex.abs_re_le_norm a₂).trans_lt ha₂
  have ha01_re : 0 < a01.re := by
    have h1 : -1 < a₁.re := (abs_lt.mp ha1_re).1
    have h2 : -1 < a₂.re := (abs_lt.mp ha2_re).1
    simp only [a01, add_re, one_re, div_ofNat_re, conj_re]
    linarith
  have ha01_ne : a01 ≠ 0 := by intro h; rw [h, zero_re] at ha01_re; exact lt_irrefl 0 ha01_re
  have hprod : a01 * a12 = 1 - starRingEnd ℂ a₁ * a₂ := by
    have h4 : 4 * a01 ≠ 0 := mul_ne_zero (by norm_num) ha01_ne
    have hstep : a01 * a12 = a01 * a02 - d012 ^ 2 / 4 := by
      simp only [a12]
      field_simp [ha01_ne]
    rw [hstep]
    simp only [a01, a02, d012]
    ring_nf
    simp only [I_sq]
    ring
  -- Prove `0 < a12.re` via `a12 = (1 - a₁* a₂) / a01` and `Re((1 - a₁* a₂) * a01*) > 0`!
  have ha12_re : 0 < a12.re := by
    have ha12_eq : a12 = (1 - starRingEnd ℂ a₁ * a₂) / a01 := by
      rw [← hprod]; field_simp [ha01_ne]
    rw [ha12_eq, Complex.div_re]
    have hns : 0 < Complex.normSq a01 := Complex.normSq_pos.mpr ha01_ne
    -- Numerator = Re((1 - a₁* a₂) * a01*)
    -- = (1 - |a₁|^2)/2 * (1 + Re(a₂)) + (1 - |a₂|^2)/2 * (1 + Re(a₁)) + (1/2) * Re(...) -- wait, let's check!
    -- Actually `Re((1 - a₁* a₂)(1 + a₁/2 + a₂*/2))`
    -- = `1 - Re(a₁* a₂) + (Re(a₁) - |a₁|^2 Re(a₂))/2 + (Re(a₂) - |a₂|^2 Re(a₁))/2`
    -- = `(1/2)(1 - |a₁|^2)(1 + Re(a₂)) + (1/2)(1 - |a₂|^2)(1 + Re(a₁)) + (1/2) |a₁ - a₂|^2`! Wait: check!
    -- Expand: `(1/2)[(1 - |a₁|^2)(1 + Re(a₂)) + (1 - |a₂|^2)(1 + Re(a₁)) + |a₁|^2 + |a₂|^2 - 2 Re(a₁* a₂)]`
    -- = `(1/2)[1 + Re(a₂) - |a₁|^2 - |a₁|^2 Re(a₂) + 1 + Re(a₁) - |a₂|^2 - |a₂|^2 Re(a₁) + |a₁|^2 + |a₂|^2 - 2 Re(a₁* a₂)]`
    -- = `1 + (Re(a₁) + Re(a₂))/2 - (|a₁|^2 Re(a₂) + |a₂|^2 Re(a₁))/2 - Re(a₁* a₂)`! EXACT IDENTITY!!
    have hnum_id :
        (1 - starRingEnd ℂ a₁ * a₂).re * a01.re + (1 - starRingEnd ℂ a₁ * a₂).im * a01.im =
          (1 / 2 : ℝ) * (1 - ‖a₁‖ ^ 2) * (1 + a₂.re) +
          (1 / 2 : ℝ) * (1 - ‖a₂‖ ^ 2) * (1 + a₁.re) +
          (1 / 2 : ℝ) * ‖a₁ - a₂‖ ^ 2 := by
      simp only [a01, sub_re, sub_im, one_re, one_im, add_re, add_im, div_ofNat_re, div_ofNat_im,
        mul_re, mul_im, conj_re, conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    have h1 : 0 < 1 - ‖a₁‖ ^ 2 := by nlinarith [norm_nonneg a₁]
    have h2 : 0 < 1 - ‖a₂‖ ^ 2 := by nlinarith [norm_nonneg a₂]
    have h3 : 0 < 1 + a₂.re := by linarith [(abs_lt.mp ha2_re).1]
    have h4 : 0 < 1 + a₁.re := by linarith [(abs_lt.mp ha1_re).1]
    have h5 : 0 ≤ ‖a₁ - a₂‖ ^ 2 := sq_nonneg _
    have hnum_pos : 0 < (1 - starRingEnd ℂ a₁ * a₂).re * a01.re +
        (1 - starRingEnd ℂ a₁ * a₂).im * a01.im := by
      rw [hnum_id]; nlinarith
    have hdiv_add :
        (1 - starRingEnd ℂ a₁ * a₂).re * a01.re / Complex.normSq a01 +
          (1 - starRingEnd ℂ a₁ * a₂).im * a01.im / Complex.normSq a01 =
        ((1 - starRingEnd ℂ a₁ * a₂).re * a01.re +
          (1 - starRingEnd ℂ a₁ * a₂).im * a01.im) / Complex.normSq a01 := by ring
    rw [hdiv_add]
    exact div_pos hnum_pos hns
  refine ⟨ha01_re, ha12_re, hprod, ?_⟩
  -- Now evaluate the 2D Lebesgue integral via Fubini (`∫_y (∫_x ... dx) dy`)!
  unfold sbInner1 gaussianStellar1
  have hQ : ∀ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (Complex.exp (-a₁ / 2 * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
          b₁ * ((p.1 : ℂ) + (p.2 : ℂ) * I) + c₁)) *
        Complex.exp (-a₂ / 2 * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2 +
          b₂ * ((p.1 : ℂ) + (p.2 : ℂ) * I) + c₂) =
      Complex.exp (starRingEnd ℂ c₁ + c₂) *
        (Complex.exp (-a02 * (p.2 : ℂ) ^ 2 + b02 * (p.2 : ℂ)) *
          Complex.exp (-a01 * (p.1 : ℂ) ^ 2 + (b01 + d012 * (p.2 : ℂ)) * (p.1 : ℂ))) := by
    intro p
    rw [← Complex.exp_conj, map_add, map_add, map_mul, map_mul, map_div₀, map_neg,
      map_pow, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [a01, a02, b01, b02, d012]
    ring_nf
    simp only [I_sq]
    ring
  simp_rw [hQ]
  rw [integral_const_mul]
  -- Show integrability of the 2D integrand using Cauchy–Schwarz (`|F₁* F₂| ≤ (|F₁|^2 + |F₂|^2)/2`)
  have hint2d : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-a02 * (p.2 : ℂ) ^ 2 + b02 * (p.2 : ℂ)) *
        Complex.exp (-a01 * (p.1 : ℂ) ^ 2 + (b01 + d012 * (p.2 : ℂ)) * (p.1 : ℂ))) := by
    -- Direct norm bound via `(1 - max ‖a₁‖ ‖a₂‖)`!
    set ρ : ℝ := max ‖a₁‖ ‖a₂‖
    have hρ : ρ < 1 := max_lt ha₁ ha₂
    have hpos : 0 < (1 - ρ) / 2 := by linarith
    have hB : ∃ M : ℝ, 0 ≤ M ∧ ∀ p : ℝ × ℝ,
        ‖Complex.exp (-a02 * (p.2 : ℂ) ^ 2 + b02 * (p.2 : ℂ)) *
          Complex.exp (-a01 * (p.1 : ℂ) ^ 2 + (b01 + d012 * (p.2 : ℂ)) * (p.1 : ℂ))‖ ≤
        M * (Real.exp (-((1 - ρ) / 2) * p.1 ^ 2) * Real.exp (-((1 - ρ) / 2) * p.2 ^ 2)) := by
      have hB1 : ∀ p : ℝ × ℝ,
          ‖Complex.exp (-a02 * (p.2 : ℂ) ^ 2 + b02 * (p.2 : ℂ)) *
            Complex.exp (-a01 * (p.1 : ℂ) ^ 2 + (b01 + d012 * (p.2 : ℂ)) * (p.1 : ℂ))‖ =
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2) -
            ((a₁.re + a₂.re) / 2 * (p.1 ^ 2 - p.2 ^ 2) - (a₁.im + a₂.im) * p.1 * p.2) +
            (b₁.re + b₂.re) * p.1 + (-(b₁.im + b₂.im)) * p.2) := by
        intro p
        rw [← Complex.exp_add, Complex.norm_exp]
        congr 1
        simp only [a01, a02, b01, b02, d012, add_re, sub_re, neg_mul, neg_re, mul_re, mul_im,
          div_ofNat_re, div_ofNat_im, ← Complex.ofReal_pow, ofReal_re, ofReal_im, I_re, I_im,
          one_re, one_im, conj_re, conj_im, add_im, sub_im]
        ring
      set L1 : ℝ := b₁.re + b₂.re
      set L2 : ℝ := -(b₁.im + b₂.im)
      refine ⟨Real.exp (L1 ^ 2 / (2 * (1 - ρ)) + L2 ^ 2 / (2 * (1 - ρ))), by positivity, fun p => ?_⟩
      rw [hB1 p, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcs1 : -(‖a₁‖ * (p.1 ^ 2 + p.2 ^ 2)) ≤
          a₁.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₁.im * p.1 * p.2 := by
        have hnorm : ‖a₁‖ ^ 2 = a₁.re ^ 2 + a₁.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hsq : (a₁.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₁.im * p.1 * p.2) ^ 2 ≤
            (‖a₁‖ * (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
          rw [mul_pow, hnorm]
          nlinarith [sq_nonneg (a₁.im * (p.1 ^ 2 - p.2 ^ 2) + 2 * a₁.re * p.1 * p.2)]
        have habs : |a₁.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₁.im * p.1 * p.2| ≤
            ‖a₁‖ * (p.1 ^ 2 + p.2 ^ 2) := by
          rw [← abs_of_nonneg (by positivity : 0 ≤ ‖a₁‖ * (p.1 ^ 2 + p.2 ^ 2))]
          exact sq_le_sq.mp hsq
        linarith [neg_abs_le (a₁.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₁.im * p.1 * p.2)]
      have hcs2 : -(‖a₂‖ * (p.1 ^ 2 + p.2 ^ 2)) ≤
          a₂.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₂.im * p.1 * p.2 := by
        have hnorm : ‖a₂‖ ^ 2 = a₂.re ^ 2 + a₂.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hsq : (a₂.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₂.im * p.1 * p.2) ^ 2 ≤
            (‖a₂‖ * (p.1 ^ 2 + p.2 ^ 2)) ^ 2 := by
          rw [mul_pow, hnorm]
          nlinarith [sq_nonneg (a₂.im * (p.1 ^ 2 - p.2 ^ 2) + 2 * a₂.re * p.1 * p.2)]
        have habs : |a₂.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₂.im * p.1 * p.2| ≤
            ‖a₂‖ * (p.1 ^ 2 + p.2 ^ 2) := by
          rw [← abs_of_nonneg (by positivity : 0 ≤ ‖a₂‖ * (p.1 ^ 2 + p.2 ^ 2))]
          exact sq_le_sq.mp hsq
        linarith [neg_abs_le (a₂.re * (p.1 ^ 2 - p.2 ^ 2) - 2 * a₂.im * p.1 * p.2)]
      have hρ1 : ‖a₁‖ ≤ ρ := le_max_left _ _
      have hρ2 : ‖a₂‖ ≤ ρ := le_max_right _ _
      have hquad_pos : 0 < 1 - ρ := by linarith
      have hl1 : L1 * p.1 ≤ L1 ^ 2 / (2 * (1 - ρ)) + (1 - ρ) / 2 * p.1 ^ 2 := by
        have hsq : 0 ≤ ((1 - ρ) * p.1 - L1) ^ 2 / (2 * (1 - ρ)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        have : L1 ^ 2 / (2 * (1 - ρ)) + (1 - ρ) / 2 * p.1 ^ 2 - L1 * p.1 =
            ((1 - ρ) * p.1 - L1) ^ 2 / (2 * (1 - ρ)) := by field_simp; ring
        linarith
      have hl2 : L2 * p.2 ≤ L2 ^ 2 / (2 * (1 - ρ)) + (1 - ρ) / 2 * p.2 ^ 2 := by
        have hsq : 0 ≤ ((1 - ρ) * p.2 - L2) ^ 2 / (2 * (1 - ρ)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        have : L2 ^ 2 / (2 * (1 - ρ)) + (1 - ρ) / 2 * p.2 ^ 2 - L2 * p.2 =
            ((1 - ρ) * p.2 - L2) ^ 2 / (2 * (1 - ρ)) := by field_simp; ring
        linarith
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    obtain ⟨M, _, hM⟩ := hB
    exact (((integrable_exp_neg_mul_sq hpos).mul_prod (integrable_exp_neg_mul_sq hpos)).const_mul M).mono'
      (by fun_prop) (Filter.Eventually.of_forall hM)
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint2d]
  -- Evaluate inner `x`-integral for each `y` using `gaussianMoment_zero`
  have hinner_x : ∀ y : ℝ,
      ∫ x : ℝ,
        Complex.exp (-a02 * (y : ℂ) ^ 2 + b02 * (y : ℂ)) *
          Complex.exp (-a01 * (x : ℂ) ^ 2 + (b01 + d012 * (y : ℂ)) * (x : ℂ)) =
      (((Real.sqrt Real.pi : ℝ) : ℂ) / a01 ^ (1 / 2 : ℂ) * Complex.exp (b01 ^ 2 / (4 * a01))) *
        Complex.exp (-a12 * (y : ℂ) ^ 2 + b12 * (y : ℂ)) := by
    intro y
    rw [integral_const_mul]
    have hx := gaussianMoment_zero ha01_re (b01 + d012 * (y : ℂ))
    simp only [gaussianMoment, pow_zero, mul_one] at hx
    rw [hx, cpow_half_div_pi ha01_re]
    calc Complex.exp (-a02 * (y : ℂ) ^ 2 + b02 * (y : ℂ)) *
          (((Real.sqrt Real.pi : ℝ) : ℂ) / a01 ^ (1 / 2 : ℂ) *
            Complex.exp ((b01 + d012 * (y : ℂ)) ^ 2 / (4 * a01)))
        = (((Real.sqrt Real.pi : ℝ) : ℂ) / a01 ^ (1 / 2 : ℂ)) *
          Complex.exp (-a02 * (y : ℂ) ^ 2 + b02 * (y : ℂ) +
            (b01 + d012 * (y : ℂ)) ^ 2 / (4 * a01)) := by
          rw [mul_left_comm, ← Complex.exp_add]
      _ = (((Real.sqrt Real.pi : ℝ) : ℂ) / a01 ^ (1 / 2 : ℂ)) *
          Complex.exp (b01 ^ 2 / (4 * a01) + (-a12 * (y : ℂ) ^ 2 + b12 * (y : ℂ))) := by
          congr 2
          simp only [a12, b12]
          field_simp [ha01_ne]
          ring
      _ = _ := by rw [Complex.exp_add, mul_assoc]
  simp_rw [hinner_x]
  rw [integral_const_mul]
  have hy := gaussianMoment_zero ha12_re b12
  simp only [gaussianMoment, pow_zero, mul_one] at hy
  rw [hy, cpow_half_div_pi ha12_re]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have ha12_ne : a12 ≠ 0 := by intro h; rw [h, zero_re] at ha12_re; exact lt_irrefl 0 ha12_re
  have hc1 : a01 ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ha01_ne h.1
  have hc2 : a12 ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => ha12_ne h.1
  calc (1 / (Real.pi : ℂ)) *
        (Complex.exp (starRingEnd ℂ c₁ + c₂) *
          (((Real.sqrt Real.pi : ℝ) : ℂ) / a01 ^ (1 / 2 : ℂ) *
              Complex.exp (b01 ^ 2 / (4 * a01)) *
            (((Real.sqrt Real.pi : ℝ) : ℂ) / a12 ^ (1 / 2 : ℂ) *
              Complex.exp (b12 ^ 2 / (4 * a12)))))
      = (((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) / (Real.pi : ℂ)) *
        (Complex.exp (starRingEnd ℂ c₁ + c₂) * Complex.exp (b01 ^ 2 / (4 * a01)) *
          Complex.exp (b12 ^ 2 / (4 * a12))) / (a01 ^ (1 / 2 : ℂ) * a12 ^ (1 / 2 : ℂ)) := by
        field_simp [hpi, hc1, hc2]
    _ = Complex.exp (starRingEnd ℂ c₁ + c₂ + b01 ^ 2 / (4 * a01) + b12 ^ 2 / (4 * a12)) /
          (a01 ^ (1 / 2 : ℂ) * a12 ^ (1 / 2 : ℂ)) := by
        rw [hsqrt, div_self hpi, one_mul, ← Complex.exp_add, ← Complex.exp_add]

/-- **General `m`-mode quadratic form `Q(z)` (Appendix D Eq. (80)–(82))**: exact complex-variable
exponent for arbitrary `m` modes and matrices `A₁, A₂ ∈ ℂ^{m × m}`, `B₁, B₂ ∈ ℂ^m`, `C₁, C₂ ∈ ℂ`. -/
noncomputable def multimodeQExact {m : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Fin m → ℂ) (C₁ C₂ : ℂ)
    (p : Fin m → ℝ × ℝ) : ℂ :=
  let z : Fin m → ℂ := fun j => ((p j).1 : ℂ) + ((p j).2 : ℂ) * I
  let zc : Fin m → ℂ := fun j => ((p j).1 : ℂ) - ((p j).2 : ℂ) * I
  starRingEnd ℂ C₁ + C₂ - ∑ j : Fin m, (((p j).1 : ℂ) ^ 2 + ((p j).2 : ℂ) ^ 2) -
    (1 / 2 : ℂ) * ∑ j : Fin m, ∑ k : Fin m, zc j * starRingEnd ℂ (A₁ j k) * zc k -
    (1 / 2 : ℂ) * ∑ j : Fin m, ∑ k : Fin m, z j * A₂ j k * z k +
    ∑ j : Fin m, (starRingEnd ℂ (B₁ j) * zc j + B₂ j * z j)

/-- Repaired real-coordinate upper-triangular form of `Q(z)` (Appendix D Eqs. (82)–(84) with
the sign of `d_{0, 2j-1, 2j}` corrected from `-I*(A₁* - A₂)` to `+I*(A₁* - A₂)`). -/
noncomputable def multimodeQRealRepaired {m : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Fin m → ℂ) (C₁ C₂ : ℂ)
    (p : Fin m → ℝ × ℝ) : ℂ :=
  starRingEnd ℂ C₁ + C₂ +
    ∑ j : Fin m,
      (-(1 + starRingEnd ℂ (A₁ j j) / 2 + A₂ j j / 2) * ((p j).1 : ℂ) ^ 2 -
       (1 - starRingEnd ℂ (A₁ j j) / 2 - A₂ j j / 2) * ((p j).2 : ℂ) ^ 2 +
       (starRingEnd ℂ (B₁ j) + B₂ j) * ((p j).1 : ℂ) +
       (-I * (starRingEnd ℂ (B₁ j) - B₂ j)) * ((p j).2 : ℂ) +
       (I * (starRingEnd ℂ (A₁ j j) - A₂ j j)) * ((p j).1 : ℂ) * ((p j).2 : ℂ)) +
    ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val < k.val),
      ((-( (starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 + (A₂ j k + A₂ k j) / 2 ) *
          ((p j).1 : ℂ) * ((p k).1 : ℂ)) +
       I * ((starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 - (A₂ j k + A₂ k j) / 2) *
          ((p j).1 : ℂ) * ((p k).2 : ℂ) +
       I * ((starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 - (A₂ j k + A₂ k j) / 2) *
          ((p j).2 : ℂ) * ((p k).1 : ℂ) +
       ((starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 + (A₂ j k + A₂ k j) / 2) *
          ((p j).2 : ℂ) * ((p k).2 : ℂ))

/-- **Appendix D Eqs. (82)–(84) (repaired)**: For ALL `m`, `A₁, A₂`, `B₁, B₂`, `C₁, C₂`,
and all real quadrature points `p : Fin m → ℝ × ℝ`, the exact Segal–Bargmann quadratic form
equals the repaired upper-triangular real quadratic form identically. -/
theorem multimodeQExact_eq_repaired {m : ℕ}
    (A₁ A₂ : Matrix (Fin m) (Fin m) ℂ) (B₁ B₂ : Fin m → ℂ) (C₁ C₂ : ℂ)
    (p : Fin m → ℝ × ℝ) :
    multimodeQExact A₁ A₂ B₁ B₂ C₁ C₂ p =
      multimodeQRealRepaired A₁ A₂ B₁ B₂ C₁ C₂ p := by
  unfold multimodeQExact multimodeQRealRepaired
  -- Split any double sum over `Fin m × Fin m` into diagonal + upper-triangular symmetrized sum
  have hsplit : ∀ f : Fin m → Fin m → ℂ,
      ∑ j : Fin m, ∑ k : Fin m, f j k =
        (∑ j : Fin m, f j j) +
        ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val < k.val),
          (f j k + f k j) := by
    intro f
    have hpart : ∀ j : Fin m,
        ∑ k : Fin m, f j k =
          f j j +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val < k.val), f j k) +
          (∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j.val), f j k) := by
      intro j
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun k : Fin m => k = j) (f := fun k => f j k)).symm
      have hdiag : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k = j), f j k = f j j := by
        simp only [Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 := (Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter (fun k : Fin m => k ≠ j))
        (p := fun k : Fin m => j.val < k.val) (f := fun k => f j k)).symm
      have hf1 : (Finset.univ.filter (fun k : Fin m => k ≠ j)).filter (fun k : Fin m => j.val < k.val) =
          Finset.univ.filter (fun k : Fin m => j.val < k.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hlt heq; subst heq; exact lt_irrefl _ hlt
      have hf2 : (Finset.univ.filter (fun k : Fin m => k ≠ j)).filter (fun k : Fin m => ¬ j.val < k.val) =
          Finset.univ.filter (fun k : Fin m => k.val < j.val) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, hle⟩
          have : k.val ≠ j.val := fun hv => hne (Fin.ext hv)
          omega
        · intro hlt
          exact ⟨fun heq => by subst heq; exact lt_irrefl _ hlt, by omega⟩
      rw [h1, hdiag, h2, hf1, hf2, add_assoc]
    simp_rw [hpart, Finset.sum_add_distrib]
    -- Swap the `k < j` sum into a `j < k` sum
    have hswap :
        ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j.val), f j k =
        ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val < k.val), f k j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, add_assoc]
  dsimp only
  rw [hsplit (fun j k => (((p j).1 : ℂ) - ((p j).2 : ℂ) * I) * starRingEnd ℂ (A₁ j k) *
        (((p k).1 : ℂ) - ((p k).2 : ℂ) * I)),
      hsplit (fun j k => (((p j).1 : ℂ) + ((p j).2 : ℂ) * I) * A₂ j k *
        (((p k).1 : ℂ) + ((p k).2 : ℂ) * I))]
  -- Group diagonal sums and off-diagonal sums separately
  have hdiag :
      -(∑ j : Fin m, (((p j).1 : ℂ) ^ 2 + ((p j).2 : ℂ) ^ 2)) -
      (1 / 2 : ℂ) * (∑ j : Fin m, (((p j).1 : ℂ) - ((p j).2 : ℂ) * I) *
        starRingEnd ℂ (A₁ j j) * (((p j).1 : ℂ) - ((p j).2 : ℂ) * I)) -
      (1 / 2 : ℂ) * (∑ j : Fin m, (((p j).1 : ℂ) + ((p j).2 : ℂ) * I) *
        A₂ j j * (((p j).1 : ℂ) + ((p j).2 : ℂ) * I)) +
      (∑ j : Fin m, (starRingEnd ℂ (B₁ j) * (((p j).1 : ℂ) - ((p j).2 : ℂ) * I) +
        B₂ j * (((p j).1 : ℂ) + ((p j).2 : ℂ) * I))) =
      ∑ j : Fin m,
        (-(1 + starRingEnd ℂ (A₁ j j) / 2 + A₂ j j / 2) * ((p j).1 : ℂ) ^ 2 -
         (1 - starRingEnd ℂ (A₁ j j) / 2 - A₂ j j / 2) * ((p j).2 : ℂ) ^ 2 +
         (starRingEnd ℂ (B₁ j) + B₂ j) * ((p j).1 : ℂ) +
         (-I * (starRingEnd ℂ (B₁ j) - B₂ j)) * ((p j).2 : ℂ) +
         (I * (starRingEnd ℂ (A₁ j j) - A₂ j j)) * ((p j).1 : ℂ) * ((p j).2 : ℂ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf; simp only [I_sq]; ring
  have hoff :
      -((1 / 2 : ℂ) * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val < k.val),
        ((((p j).1 : ℂ) - ((p j).2 : ℂ) * I) * starRingEnd ℂ (A₁ j k) *
          (((p k).1 : ℂ) - ((p k).2 : ℂ) * I) +
         (((p k).1 : ℂ) - ((p k).2 : ℂ) * I) * starRingEnd ℂ (A₁ k j) *
          (((p j).1 : ℂ) - ((p j).2 : ℂ) * I))) -
      ((1 / 2 : ℂ) * ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val < k.val),
        ((((p j).1 : ℂ) + ((p j).2 : ℂ) * I) * A₂ j k *
          (((p k).1 : ℂ) + ((p k).2 : ℂ) * I) +
         (((p k).1 : ℂ) + ((p k).2 : ℂ) * I) * A₂ k j *
          (((p j).1 : ℂ) + ((p j).2 : ℂ) * I))) =
      ∑ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k : Fin m => j.val < k.val),
        ((-( (starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 + (A₂ j k + A₂ k j) / 2 ) *
            ((p j).1 : ℂ) * ((p k).1 : ℂ)) +
         I * ((starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 - (A₂ j k + A₂ k j) / 2) *
            ((p j).1 : ℂ) * ((p k).2 : ℂ) +
         I * ((starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 - (A₂ j k + A₂ k j) / 2) *
            ((p j).2 : ℂ) * ((p k).1 : ℂ) +
         ((starRingEnd ℂ (A₁ j k) + starRingEnd ℂ (A₁ k j)) / 2 + (A₂ j k + A₂ k j) / 2) *
            ((p j).2 : ℂ) * ((p k).2 : ℂ)) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf; simp only [I_sq]; ring
  linear_combination hdiag + hoff

/-- **Appendix D Eq. (89)–(90) / Section 4 Eq. (31)**: Single-variable Schur-complement
quadratic exponent update identity when eliminating variable `x₁` from a `k`-variable
upper-triangular quadratic exponent. -/
theorem schur_elimination_quadratic_step {k : ℕ}
    (a01 b01 : ℂ) (ha01 : a01 ≠ 0)
    (a0 b0 d01 : Fin k → ℂ) (d0 : Fin k → Fin k → ℂ) (x : Fin k → ℂ) :
    (b01 + ∑ j : Fin k, d01 j * x j) ^ 2 / (4 * a01) +
      ∑ j : Fin k, (-a0 j * x j ^ 2 +
        x j * (b0 j + ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val), d0 j l * x l)) =
    b01 ^ 2 / (4 * a01) +
      ∑ j : Fin k,
        (-(a0 j - d01 j ^ 2 / (4 * a01)) * x j ^ 2 +
          x j * ((b0 j + b01 * d01 j / (2 * a01)) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
              (d0 j l + d01 j * d01 l / (2 * a01)) * x l)) := by
  have hsq : (∑ j : Fin k, d01 j * x j) ^ 2 =
      (∑ j : Fin k, d01 j ^ 2 * x j ^ 2) +
      2 * ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
        d01 j * d01 l * x j * x l := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    -- Split double sum into diagonal + strict upper + strict lower
    have hsplit : ∀ f : Fin k → Fin k → ℂ,
        ∑ j : Fin k, ∑ l : Fin k, f j l =
          (∑ j : Fin k, f j j) +
          ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
            (f j l + f l j) := by
      intro f
      have hpart : ∀ j : Fin k,
          ∑ l : Fin k, f j l =
            f j j +
            (∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val), f j l) +
            (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < j.val), f j l) := by
        intro j
        have h1 := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun l : Fin k => l = j) (f := fun l => f j l)).symm
        have hdiag : ∑ l ∈ Finset.univ.filter (fun l : Fin k => l = j), f j l = f j j := by
          simp only [Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 := (Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter (fun l : Fin k => l ≠ j))
          (p := fun l : Fin k => j.val < l.val) (f := fun l => f j l)).symm
        have hf1 : (Finset.univ.filter (fun l : Fin k => l ≠ j)).filter (fun l : Fin k => j.val < l.val) =
            Finset.univ.filter (fun l : Fin k => j.val < l.val) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
          intro hlt heq; subst heq; exact lt_irrefl _ hlt
        have hf2 : (Finset.univ.filter (fun l : Fin k => l ≠ j)).filter (fun l : Fin k => ¬ j.val < l.val) =
            Finset.univ.filter (fun l : Fin k => l.val < j.val) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hne, hle⟩
            have : l.val ≠ j.val := fun hv => hne (Fin.ext hv)
            omega
          · intro hlt; exact ⟨fun heq => by subst heq; exact lt_irrefl _ hlt, by omega⟩
        rw [h1, hdiag, h2, hf1, hf2, add_assoc]
      simp_rw [hpart, Finset.sum_add_distrib]
      have hswap :
          ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < j.val), f j l =
          ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val), f l j := by
        simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      rw [hswap, add_assoc]
    rw [hsplit (fun j l => d01 j * x j * (d01 l * x l))]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hexp :
      (b01 + ∑ j : Fin k, d01 j * x j) ^ 2 / (4 * a01) =
        b01 ^ 2 / (4 * a01) +
        ∑ j : Fin k, (d01 j ^ 2 / (4 * a01) * x j ^ 2 +
          x j * (b01 * d01 j / (2 * a01) +
            ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
              (d01 j * d01 l / (2 * a01)) * x l)) := by
    have h1 : (b01 + ∑ j : Fin k, d01 j * x j) ^ 2 =
        b01 ^ 2 + 2 * b01 * (∑ j : Fin k, d01 j * x j) + (∑ j : Fin k, d01 j * x j) ^ 2 := by ring
    rw [h1, hsq, add_div, add_div, add_div]
    simp_rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_div]
    have ha : ∑ j : Fin k, 2 * b01 * (d01 j * x j) / (4 * a01) =
        ∑ j : Fin k, x j * (b01 * d01 j / (2 * a01)) :=
      Finset.sum_congr rfl fun j _ => by field_simp [ha01]; ring
    have hb : ∑ j : Fin k, d01 j ^ 2 * x j ^ 2 / (4 * a01) =
        ∑ j : Fin k, d01 j ^ 2 / (4 * a01) * x j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by ring
    have hc : ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
          2 * (d01 j * d01 l * x j * x l) / (4 * a01) =
        ∑ j : Fin k, ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
          x j * (d01 j * d01 l / (2 * a01) * x l) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
        field_simp [ha01]; ring
    rw [ha, hb, hc]
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    ring
  rw [hexp, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner :
      x j * (∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
          (d01 j * d01 l / (2 * a01)) * x l) +
      x j * (∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val), d0 j l * x l) =
      x j * (∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val),
          (d0 j l + d01 j * d01 l / (2 * a01)) * x l) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => by ring
  linear_combination hinner

/-- **Confirmed Erratum `e002` (Appendix D Eq. (82) line 6 & Eq. (83), p. 30, feeding Eq. (29))**:
Eq. (83) defines `d_{0,1,2} := -i (A_{1,1}(x₁)* - A_{1,1}(x₂))` with the wrong sign (the true
coefficient from `-A₁*/2 (x₁ - i x₂)^2 - A₂/2 (x₁ + i x₂)^2` is `+i (A₁* - A₂)`). On the
normalizable 1-mode squeezed coherent pair `A₁ = 1/2, A₂ = 0, B₁ = 1, B₂ = I, C₁ = C₂ = 0`
(`‖A₁‖ = 1/2 < 1`, `‖A₂‖ = 0 < 1`), the true Segal–Bargmann kernel value is `e^(1/2)`, whereas
evaluating Section 4 Eq. (29) with Appendix D Eq. (83)'s printed `d_{0,1,2}` gives `e^(-1/2) ≠ e^(1/2)`. -/
theorem erratum_e002_eq83_d0_sign_error :
    let A₁ : ℂ := 1 / 2
    let A₂ : ℂ := 0
    let B₁ : ℂ := 1
    let B₂ : ℂ := I
    let a01 : ℂ := 1 + starRingEnd ℂ A₁ / 2 + A₂ / 2
    let a02 : ℂ := 1 - starRingEnd ℂ A₁ / 2 - A₂ / 2
    let b01 : ℂ := starRingEnd ℂ B₁ + B₂
    let b02 : ℂ := -I * (starRingEnd ℂ B₁ - B₂)
    -- Printed Appendix D Eq. (83): `-I * (A₁* - A₂)`
    let d012_printed : ℂ := -I * (starRingEnd ℂ A₁ - A₂)
    let a12_printed : ℂ := a02 - d012_printed ^ 2 / (4 * a01)
    let b12_printed : ℂ := b02 + b01 * d012_printed / (2 * a01)
    let eq29_printed_inner : ℂ :=
      Complex.exp (b01 ^ 2 / (4 * a01) + b12_printed ^ 2 / (4 * a12_printed)) /
        (a01 ^ (1 / 2 : ℂ) * a12_printed ^ (1 / 2 : ℂ))
    sbKernel1 (gaussianStellar1 A₁ B₁ 0) (gaussianStellar1 A₂ B₂ 0) = Real.exp (1 / 2) ∧
    ‖eq29_printed_inner‖ ^ 2 = Real.exp (-1 / 2) ∧
    ‖eq29_printed_inner‖ ^ 2 ≠ sbKernel1 (gaussianStellar1 A₁ B₁ 0) (gaussianStellar1 A₂ B₂ 0) := by
  intro A₁ A₂ B₁ B₂ a01 a02 b01 b02 d012_printed a12_printed b12_printed eq29_printed_inner
  have ha1 : ‖A₁‖ < 1 := by simp [A₁]; norm_num
  have ha2 : ‖A₂‖ < 1 := by simp [A₂]
  have hrep := sbInner1_gaussianStellar1_repaired ha1 ha2 B₁ B₂ 0 0
  obtain ⟨_, _, _, hinner⟩ := hrep
  -- Compute `a01 = 5/4`, `a12 = 4/5`, both positive reals so `a01^(1/2) * a12^(1/2) = 1`!
  have ha01_val : 1 + starRingEnd ℂ A₁ / 2 + A₂ / 2 = ((5 / 4 : ℝ) : ℂ) := by
    simp only [A₁, A₂, map_div₀, map_one, map_ofNat, zero_div, add_zero]; push_cast; norm_num
  have ha12_rep_val : 1 - starRingEnd ℂ A₁ / 2 - A₂ / 2 -
      (I * (starRingEnd ℂ A₁ - A₂)) ^ 2 / (4 * (1 + starRingEnd ℂ A₁ / 2 + A₂ / 2)) =
      ((4 / 5 : ℝ) : ℂ) := by
    rw [ha01_val]
    simp only [A₁, A₂, map_div₀, map_one, map_ofNat, sub_zero, zero_div]
    ring_nf; simp only [I_sq]; push_cast; norm_num
  have ha12_pr_val : a12_printed = ((4 / 5 : ℝ) : ℂ) := by
    simp only [a12_printed, d012_printed, a01, a02]
    rw [ha01_val]
    simp only [A₁, A₂, map_div₀, map_one, map_ofNat, sub_zero, zero_div]
    ring_nf; simp only [I_sq]; push_cast; norm_num
  have hsqrt_prod :
      ((5 / 4 : ℝ) : ℂ) ^ (1 / 2 : ℂ) * ((4 / 5 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = 1 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num), ← Complex.ofReal_cpow (by norm_num),
      ← ofReal_mul, ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hexp_rep :
      starRingEnd ℂ (0 : ℂ) + 0 + (starRingEnd ℂ B₁ + B₂) ^ 2 / (4 * (1 + starRingEnd ℂ A₁ / 2 + A₂ / 2)) +
        (-I * (starRingEnd ℂ B₁ - B₂) + (starRingEnd ℂ B₁ + B₂) * (I * (starRingEnd ℂ A₁ - A₂)) /
            (2 * (1 + starRingEnd ℂ A₁ / 2 + A₂ / 2))) ^ 2 /
          (4 * (1 - starRingEnd ℂ A₁ / 2 - A₂ / 2 -
            (I * (starRingEnd ℂ A₁ - A₂)) ^ 2 / (4 * (1 + starRingEnd ℂ A₁ / 2 + A₂ / 2)))) =
      ((1 / 4 : ℝ) : ℂ) + I := by
    rw [ha12_rep_val, ha01_val]
    simp only [B₁, B₂, A₁, A₂, map_zero, map_one, map_div₀, map_ofNat, sub_zero, add_zero]
    ring_nf; simp only [I_sq, I_pow_three]; push_cast; ring
  have hexp_pr :
      b01 ^ 2 / (4 * a01) + b12_printed ^ 2 / (4 * a12_printed) =
      ((-1 / 4 : ℝ) : ℂ) + I := by
    rw [ha12_pr_val]
    simp only [b12_printed, d012_printed, b01, b02, a01]
    rw [ha01_val]
    simp only [B₁, B₂, A₁, A₂, map_one, map_div₀, map_ofNat, sub_zero]
    ring_nf; simp only [I_sq, I_pow_three]; push_cast; ring
  have htrue : sbKernel1 (gaussianStellar1 A₁ B₁ 0) (gaussianStellar1 A₂ B₂ 0) =
      Real.exp (1 / 2) := by
    unfold sbKernel1
    rw [hinner, hexp_rep, ha12_rep_val, ha01_val, hsqrt_prod, div_one, Complex.norm_exp,
      ← Real.exp_nat_mul]
    congr 1
    simp only [add_re, ofReal_re, I_re, add_zero]
    norm_num
  have hpr : ‖eq29_printed_inner‖ ^ 2 = Real.exp (-1 / 2) := by
    have heq : eq29_printed_inner = Complex.exp (((-1 / 4 : ℝ) : ℂ) + I) := by
      dsimp only [eq29_printed_inner]
      rw [hexp_pr, ha12_pr_val]
      change Complex.exp (((-1 / 4 : ℝ) : ℂ) + I) /
        ((1 + starRingEnd ℂ A₁ / 2 + A₂ / 2) ^ (1 / 2 : ℂ) * ((4 / 5 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = _
      rw [ha01_val, hsqrt_prod, div_one]
    rw [heq, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1
    simp only [add_re, ofReal_re, I_re, add_zero]
    norm_num
  refine ⟨htrue, hpr, ?_⟩
  rw [htrue, hpr]
  intro heq
  have := Real.exp_injective heq
  norm_num at this

end QatlibQuantumMachineLearning.Papers.CVQKernelML24
