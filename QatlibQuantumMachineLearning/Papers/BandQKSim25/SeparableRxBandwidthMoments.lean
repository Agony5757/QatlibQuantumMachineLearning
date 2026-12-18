/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FinCases

/-!
# Bandwidth-Tuned Separable-`R_x` Quantum Kernels: Moments, Variance Regimes and Expressivity

Formalization and theoretical audit of Flórez-Ablan, Roth and Schnabel,
*On the similarity of bandwidth-tuned quantum kernels and classical kernels*
(`arXiv:2503.05602v3`, 28 Jul 2025):

- **Population moments (`c001`)**: For the separable `L`-layer `R_x` encoding the fidelity kernel is
  `∏ cos²(L(x̃ᵢ - x̃'ᵢ)/2)` (Eq. (10)); under independent uniform coordinates `xᵢ ∈ [-π, π]` the
  one-coordinate moments are `M₁ = 1/2 + sinc(πa)²/2` and `M₂ = 3/8 + sinc(πa)²/2 + sinc(2πa)²/8`
  with `a = Lc`, so `E[k] = M₁ⁿ` and `E[k²] = M₂ⁿ` (Eqs. (B1)–(B6)). For `a ≠ 0` these read
  `M₁ = 1/2 + (1 - cos 2πa)/(4π²a²)` and `M₂ = 3/8 + (17 - 16 cos 2πa - cos 4πa)/(64π²a²)`.
  Main-text Eq. (11) prints `cos(2πc)` in the mean term where Eq. (B3) has `cos(2πLc)` (`e001`).
- **Bandwidth regimes (`c002`)**: `Var = M₂ⁿ - M₁²ⁿ` satisfies `Var/a⁴ → 7π⁴n/180` as `a → 0`
  (Eq. (12)) and `Var → (3/8)ⁿ - (1/4)ⁿ` as `a → ∞` (Eq. (13)); Eq. (B4) prints `(3/8)² - (1/2)²ⁿ`,
  which is negative at `n = 1` and is not the limit of Eq. (B3) unless `n = 2` (`e002`).
- **Expressivity (`c003`)**: Eq. (B10) gives `ε² = M₂ⁿ - hₙ` with `hₙ = 2(2ⁿ-1)!/(2ⁿ+1)!`, so the
  limits are `1 - hₙ` and `(3/8)ⁿ - hₙ`; Eq. (15) prints `+ hₙ`, which would give `ε² = 2hₙ` for a
  2-design and `17/24` instead of `1/24` at `n = 1, c → ∞` (`e003`).
- **Largest eigenvalue (`c004`)**: The one-qubit `R_x` kernel integral operator has nonzero
  eigenvalues `3/8 + s₂/8 ± (1/8)√((1-s₂)² + 16s₁²)` and `(1 - s₂)/4` with `s₁ = sinc(πa)`,
  `s₂ = sinc(2πa)` (Eqs. (B13)–(B16)); `λ₊` is the largest eigenvalue for `a ≠ 0`, and `λ₊ⁿ` tends
  to `1` as `a → 0` and to `(1/2)ⁿ` as `a → ∞` (Eq. (14)). The multiplicativity of the `n`-fold
  product operator (Eq. (B17)) is not formalized.
- **Circuit picture**: `L` layers of `R_x(x)` equal `R_x(L x)` and the state overlap is
  `cos((θ-φ)/2)`, which yields the per-coordinate kernel `cos²(Lc(x - x')/2)` of Eq. (10).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.BandQKSim25

open scoped BigOperators Real
open Filter MeasureTheory Nat
open scoped Topology

/-! ## Section 1: The uniform measure on `[-π, π]` and elementary trigonometric averages -/

/-- Normalized Lebesgue measure on `[-π, π]` (the data distribution of Appendix B). -/
noncomputable def uni : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Icc (-Real.pi) Real.pi)

lemma uni_univ : uni Set.univ = 1 := by
  rw [uni, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc, show Real.pi - -Real.pi = 2 * Real.pi by ring,
    ← ENNReal.ofReal_mul (show 0 ≤ (2 * Real.pi)⁻¹ from by positivity),
    inv_mul_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 from
      mul_ne_zero (by norm_num) Real.pi_ne_zero), ENNReal.ofReal_one]

instance : IsProbabilityMeasure uni := ⟨uni_univ⟩

/-- The `uni`-integral is the normalized interval integral. -/
lemma uni_integral (f : ℝ → ℝ) (_hf : Continuous f) :
    ∫ x, f x ∂uni = (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, f x := by
  rw [uni, integral_smul_measure,
    ENNReal.toReal_ofReal (show 0 ≤ (2 * Real.pi)⁻¹ from le_of_lt (inv_pos.2 (show 0 < 2 * Real.pi by positivity))),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_self Real.pi_pos.le), smul_eq_mul]

/-- Every continuous function is `uni`-integrable. -/
lemma integrable_uni (f : ℝ → ℝ) (hf : Continuous f) : Integrable f uni := by
  rw [uni, integrable_smul_measure (by positivity) (by exact_mod_cast ENNReal.ofReal_ne_top)]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (f := f) (μ := volume) (a := -Real.pi) (b := Real.pi)
    (neg_le_self Real.pi_pos.le) (by simp)).mp (hf.intervalIntegrable (μ := volume) (-Real.pi) Real.pi)

/-- Products of continuous functions are integrable on the two-point product measure. -/
lemma integrable_prod_uni (F G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G) :
    Integrable (fun z : ℝ × ℝ => F z.1 * G z.2) (uni.prod uni) :=
  (integrable_uni F hF).mul_prod (integrable_uni G hG)

lemma uni_const (c : ℝ) : ∫ _, c ∂uni = c := by
  rw [integral_const, measureReal_def, uni_univ, ENNReal.toReal_one, one_smul]

lemma pair_const (c : ℝ) : ∫ _z : ℝ × ℝ, c ∂uni.prod uni = c := by
  rw [integral_const, measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod, uni_univ,
    mul_one, ENNReal.toReal_one, one_smul]

lemma uni_one : ∫ _x, (1 : ℝ) ∂uni = 1 := uni_const 1

/-- `∫ cos(a x) ∂uni = sinc(πa)`. -/
lemma uni_cos (a : ℝ) : ∫ x, Real.cos (a * x) ∂uni = Real.sinc (Real.pi * a) := by
  by_cases ha : a = 0
  · subst a; simp
  · rw [uni_integral (fun x => Real.cos (a * x)) (by fun_prop)]
    have h := @intervalIntegral.mul_integral_comp_mul_left (-Real.pi) Real.pi (fun t => Real.cos t) a
    rw [integral_cos, show a * Real.pi = Real.pi * a from mul_comm a Real.pi,
      show a * -Real.pi = -(Real.pi * a) by ring, Real.sin_neg, sub_neg_eq_add] at h
    have hint : ∫ x in (-Real.pi)..Real.pi, Real.cos (a * x) = 2 * Real.sin (Real.pi * a) / a := by
      apply mul_left_cancel₀ ha
      rw [mul_div_cancel₀ _ ha, h]
      ring
    rw [hint, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha)]
    field_simp [Real.pi_ne_zero, ha]

/-- `∫ sin(a x) ∂uni = 0`. -/
lemma uni_sin (a : ℝ) : ∫ x, Real.sin (a * x) ∂uni = 0 := by
  by_cases ha : a = 0
  · subst a; simp
  · rw [uni_integral (fun x => Real.sin (a * x)) (by fun_prop)]
    have h := @intervalIntegral.mul_integral_comp_mul_left (-Real.pi) Real.pi (fun t => Real.sin t) a
    rw [integral_sin, show a * Real.pi = Real.pi * a from mul_comm a Real.pi,
      show a * -Real.pi = -(Real.pi * a) by ring, Real.cos_neg] at h
    have hint : ∫ x in (-Real.pi)..Real.pi, Real.sin (a * x) = 0 := by
      apply mul_left_cancel₀ ha
      rw [mul_zero, h, sub_self]
    rw [hint, mul_zero]

/-- `∫ cos²(a x) ∂uni = (1 + sinc(2πa))/2`. -/
lemma uni_cos_sq (a : ℝ) :
    ∫ x, Real.cos (a * x) ^ 2 ∂uni = (1 + Real.sinc (2 * Real.pi * a)) / 2 := by
  by_cases ha : a = 0
  · subst a; simp
  · rw [uni_integral (fun x => Real.cos (a * x) ^ 2) (by fun_prop)]
    have h := @intervalIntegral.mul_integral_comp_mul_left (-Real.pi) Real.pi (fun t => Real.cos t ^ 2) a
    rw [integral_cos_sq, show a * Real.pi = Real.pi * a from mul_comm a Real.pi,
      show a * -Real.pi = -(Real.pi * a) by ring, Real.cos_neg, Real.sin_neg] at h
    have hint : ∫ x in (-Real.pi)..Real.pi, Real.cos (a * x) ^ 2 =
        Real.sin (2 * (Real.pi * a)) / (2 * a) + Real.pi := by
      apply mul_left_cancel₀ ha
      rw [mul_add, ← div_div, mul_div_cancel₀ _ ha, h, Real.sin_two_mul]
      ring
    rw [hint, Real.sinc_of_ne_zero (mul_ne_zero (by positivity) ha)]
    have hcomm : 2 * Real.pi * a = 2 * (Real.pi * a) := by ring
    rw [hcomm]
    field_simp [Real.pi_ne_zero, ha]
    ring

/-- `∫ sin²(a x) ∂uni = (1 - sinc(2πa))/2`. -/
lemma uni_sin_sq (a : ℝ) :
    ∫ x, Real.sin (a * x) ^ 2 ∂uni = (1 - Real.sinc (2 * Real.pi * a)) / 2 := by
  have hs : Integrable (fun x => Real.sin (a * x) ^ 2) uni := integrable_uni _ (by fun_prop)
  have hc : Integrable (fun x => Real.cos (a * x) ^ 2) uni := integrable_uni _ (by fun_prop)
  have hsum : ∫ x, Real.sin (a * x) ^ 2 ∂uni + ∫ x, Real.cos (a * x) ^ 2 ∂uni = 1 := by
    rw [← integral_add hs hc]
    simp only [Real.sin_sq_add_cos_sq]
    exact uni_one
  rw [uni_cos_sq a] at hsum
  linarith

/-- `∫ cos(a x) sin(a x) ∂uni = 0`. -/
lemma uni_cos_mul_sin (a : ℝ) : ∫ x, Real.cos (a * x) * Real.sin (a * x) ∂uni = 0 := by
  by_cases ha : a = 0
  · subst a; simp
  · rw [uni_integral (fun x => Real.cos (a * x) * Real.sin (a * x)) (by fun_prop)]
    have h := @intervalIntegral.mul_integral_comp_mul_left (-Real.pi) Real.pi (fun t => Real.sin t * Real.cos t) a
    rw [integral_sin_mul_cos₁, show a * Real.pi = Real.pi * a from mul_comm a Real.pi,
      show a * -Real.pi = -(Real.pi * a) by ring, Real.sin_neg, neg_sq, sub_self, zero_div] at h
    have hint : ∫ x in (-Real.pi)..Real.pi, Real.sin (a * x) * Real.cos (a * x) = 0 := by
      rcases mul_eq_zero.mp h with h | h
      · exact absurd h ha
      · exact h
    rw [show (fun x => Real.cos (a * x) * Real.sin (a * x)) =
      (fun x => Real.sin (a * x) * Real.cos (a * x)) by funext x; rw [mul_comm], hint]
    ring

/-- `∫ sin(a x) cos(a x) ∂uni = 0`. -/
lemma uni_sin_mul_cos (a : ℝ) : ∫ x, Real.sin (a * x) * Real.cos (a * x) ∂uni = 0 := by
  calc ∫ x, Real.sin (a * x) * Real.cos (a * x) ∂uni = ∫ x, Real.cos (a * x) * Real.sin (a * x) ∂uni :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
    _ = 0 := uni_cos_mul_sin a

/-! ## Section 2: The one-coordinate `R_x` kernel and its moments -/

/-- One-coordinate `R_x` kernel `cos²(a δ/2)` with `a = Lc` (Eq. (10), per coordinate). -/
noncomputable def rxKernel (a δ : ℝ) : ℝ := Real.cos (a * δ / 2) ^ 2

/-- First one-coordinate moment `M₁(a) = E[cos²(a δ/2)]`. -/
noncomputable def rxMean (a : ℝ) : ℝ := 1 / 2 + Real.sinc (Real.pi * a) ^ 2 / 2

/-- Second one-coordinate moment `M₂(a) = E[cos⁴(a δ/2)]`. -/
noncomputable def rxMean2 (a : ℝ) : ℝ :=
  3 / 8 + Real.sinc (Real.pi * a) ^ 2 / 2 + Real.sinc (2 * Real.pi * a) ^ 2 / 8

lemma cos_sq_half' (θ : ℝ) : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

lemma cos_pow_four_half (θ : ℝ) :
    Real.cos (θ / 2) ^ 4 = 3 / 8 + (Real.cos θ / 2 + Real.cos (2 * θ) / 8) := by
  have h1 := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h1
  have h2 := Real.cos_two_mul θ
  have hc1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [hc2, hc1]
  ring

/-- Two-point average of `cos(a(x - y))` under independent uniform coordinates. -/
lemma joint_cos (a : ℝ) :
    ∫ z : ℝ × ℝ, Real.cos (a * (z.1 - z.2)) ∂uni.prod uni = Real.sinc (Real.pi * a) ^ 2 := by
  have hcos : ∀ z : ℝ × ℝ, Real.cos (a * (z.1 - z.2)) =
      Real.cos (a * z.1) * Real.cos (a * z.2) + Real.sin (a * z.1) * Real.sin (a * z.2) := by
    intro z
    rw [show a * (z.1 - z.2) = a * z.1 - a * z.2 by ring, Real.cos_sub]
  simp_rw [hcos]
  have hc : Integrable (fun z : ℝ × ℝ => Real.cos (a * z.1) * Real.cos (a * z.2)) (uni.prod uni) :=
    integrable_prod_uni (fun x => Real.cos (a * x)) (fun x => Real.cos (a * x)) (by fun_prop) (by fun_prop)
  have hs : Integrable (fun z : ℝ × ℝ => Real.sin (a * z.1) * Real.sin (a * z.2)) (uni.prod uni) :=
    integrable_prod_uni (fun x => Real.sin (a * x)) (fun x => Real.sin (a * x)) (by fun_prop) (by fun_prop)
  rw [integral_add hc hs, integral_prod_mul (fun x => Real.cos (a * x)) (fun y => Real.cos (a * y)),
    integral_prod_mul (fun x => Real.sin (a * x)) (fun y => Real.sin (a * y)), uni_cos, uni_sin]
  ring

lemma joint_integrable_cos (a : ℝ) :
    Integrable (fun z : ℝ × ℝ => Real.cos (a * (z.1 - z.2))) (uni.prod uni) := by
  have hc : Integrable (fun z : ℝ × ℝ => Real.cos (a * z.1) * Real.cos (a * z.2)) (uni.prod uni) :=
    integrable_prod_uni (fun x => Real.cos (a * x)) (fun x => Real.cos (a * x)) (by fun_prop) (by fun_prop)
  have hs : Integrable (fun z : ℝ × ℝ => Real.sin (a * z.1) * Real.sin (a * z.2)) (uni.prod uni) :=
    integrable_prod_uni (fun x => Real.sin (a * x)) (fun x => Real.sin (a * x)) (by fun_prop) (by fun_prop)
  rw [show (fun z : ℝ × ℝ => Real.cos (a * (z.1 - z.2))) =
    (fun z : ℝ × ℝ =>
      Real.cos (a * z.1) * Real.cos (a * z.2) + Real.sin (a * z.1) * Real.sin (a * z.2)) from
    funext fun z => by rw [show a * (z.1 - z.2) = a * z.1 - a * z.2 by ring, Real.cos_sub]]
  exact hc.add hs

lemma joint_integrable_cos2 (a : ℝ) :
    Integrable (fun z : ℝ × ℝ => Real.cos (2 * (a * (z.1 - z.2)))) (uni.prod uni) := by
  have h := joint_integrable_cos (2 * a)
  simp_rw [show ∀ z : ℝ × ℝ, (2 : ℝ) * a * (z.1 - z.2) = 2 * (a * (z.1 - z.2)) from
    fun z => by ring] at h
  exact h

/-- Two-point average of the one-coordinate kernel (Eq. (B3), mean term). -/
lemma joint_mean (a : ℝ) :
    ∫ z : ℝ × ℝ, rxKernel a (z.1 - z.2) ∂uni.prod uni = rxMean a := by
  have hk : ∀ z : ℝ × ℝ, rxKernel a (z.1 - z.2) = 1 / 2 + Real.cos (a * (z.1 - z.2)) / 2 := by
    intro z
    rw [rxKernel, cos_sq_half']
    ring
  simp_rw [hk]
  rw [integral_add (integrable_const (1 / 2)) ((joint_integrable_cos a).div_const 2), pair_const,
    integral_div 2 (fun z : ℝ × ℝ => Real.cos (a * (z.1 - z.2))), joint_cos, rxMean]

/-- Two-point average of the squared one-coordinate kernel (Eq. (B3), second moment). -/
lemma joint_mean2 (a : ℝ) :
    ∫ z : ℝ × ℝ, rxKernel a (z.1 - z.2) ^ 2 ∂uni.prod uni = rxMean2 a := by
  have hk : ∀ z : ℝ × ℝ, rxKernel a (z.1 - z.2) ^ 2 =
      3 / 8 + (Real.cos (a * (z.1 - z.2)) / 2 + Real.cos (2 * (a * (z.1 - z.2))) / 8) := by
    intro z
    rw [rxKernel, ← pow_mul]
    exact cos_pow_four_half _
  simp_rw [hk]
  have hB : Integrable (fun z : ℝ × ℝ => Real.cos (a * (z.1 - z.2)) / 2) (uni.prod uni) :=
    (joint_integrable_cos a).div_const 2
  have hC : Integrable (fun z : ℝ × ℝ => Real.cos (2 * (a * (z.1 - z.2))) / 8) (uni.prod uni) :=
    (joint_integrable_cos2 a).div_const 8
  have hBC : Integrable (fun z : ℝ × ℝ =>
      Real.cos (a * (z.1 - z.2)) / 2 + Real.cos (2 * (a * (z.1 - z.2))) / 8) (uni.prod uni) := hB.add hC
  rw [integral_add (integrable_const (3 / 8)) hBC, pair_const, integral_add hB hC,
    integral_div 2 (fun z : ℝ × ℝ => Real.cos (a * (z.1 - z.2))),
    integral_div 8 (fun z : ℝ × ℝ => Real.cos (2 * (a * (z.1 - z.2))))]
  simp_rw [show ∀ z : ℝ × ℝ, Real.cos (2 * (a * (z.1 - z.2))) = Real.cos ((2 * a) * (z.1 - z.2)) from
    fun z => by congr 1; ring]
  rw [joint_cos, joint_cos, show Real.pi * (2 * a) = 2 * Real.pi * a by ring, rxMean2]
  ring

/-- Closed form of the first moment for `a ≠ 0` (Eq. (B3), mean term). -/
lemma rxMean_eq (a : ℝ) (ha : a ≠ 0) :
    rxMean a = 1 / 2 + (1 - Real.cos (2 * Real.pi * a)) / (4 * Real.pi ^ 2 * a ^ 2) := by
  have hcos : Real.sin (Real.pi * a) ^ 2 = (1 - Real.cos (2 * Real.pi * a)) / 2 := by
    have h := Real.cos_two_mul (Real.pi * a)
    rw [show 2 * (Real.pi * a) = 2 * Real.pi * a by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * a)]
  rw [rxMean, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha), div_pow, hcos,
    show (Real.pi * a) ^ 2 = Real.pi ^ 2 * a ^ 2 by ring]
  ring

/-- Closed form of the second moment for `a ≠ 0` (Eq. (B3)). -/
lemma rxMean2_eq (a : ℝ) (ha : a ≠ 0) :
    rxMean2 a = 3 / 8 + (17 - 16 * Real.cos (2 * Real.pi * a) - Real.cos (4 * Real.pi * a)) /
      (64 * Real.pi ^ 2 * a ^ 2) := by
  have hcos1 : Real.sin (Real.pi * a) ^ 2 = (1 - Real.cos (2 * Real.pi * a)) / 2 := by
    have h := Real.cos_two_mul (Real.pi * a)
    rw [show 2 * (Real.pi * a) = 2 * Real.pi * a by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * a)]
  have hcos2 : Real.sin (2 * Real.pi * a) ^ 2 = (1 - Real.cos (4 * Real.pi * a)) / 2 := by
    have h := Real.cos_two_mul (2 * Real.pi * a)
    rw [show 2 * (2 * Real.pi * a) = 4 * Real.pi * a by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * a)]
  rw [rxMean2, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero ha),
    Real.sinc_of_ne_zero (mul_ne_zero (by positivity) ha), div_pow, div_pow, hcos1, hcos2,
    show (Real.pi * a) ^ 2 = Real.pi ^ 2 * a ^ 2 by ring,
    show (2 * Real.pi * a) ^ 2 = 4 * (Real.pi ^ 2 * a ^ 2) by ring]
  ring

/-! ## Section 3: The `n`-qubit product kernel and its population variance -/

/-- Product `R_x` fidelity kernel over `n` coordinates (Eq. (10)). -/
noncomputable def rxProductKernel (a : ℝ) {n : ℕ} (z : Fin n → ℝ × ℝ) : ℝ :=
  ∏ i, rxKernel a ((z i).1 - (z i).2)

/-- Two-point measure on `(Fin n → ℝ × ℝ)` for independent uniform coordinates. -/
noncomputable def pairMeasure (n : ℕ) := Measure.pi (fun _ : Fin n => uni.prod uni)

/-- Population mean of the product kernel factorizes (Eqs. (B5)–(B6)). -/
lemma prod_mean (a : ℝ) (n : ℕ) :
    ∫ z, rxProductKernel a z ∂pairMeasure n = rxMean a ^ n := by
  unfold rxProductKernel
  rw [pairMeasure,
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun (_i : Fin n) (p : ℝ × ℝ) => rxKernel a (p.1 - p.2)),
    joint_mean]
  simp

/-- Population second moment of the product kernel factorizes (Eqs. (B5)–(B6)). -/
lemma prod_mean2 (a : ℝ) (n : ℕ) :
    ∫ z, rxProductKernel a z ^ 2 ∂pairMeasure n = rxMean2 a ^ n := by
  rw [show (fun z => rxProductKernel a z ^ 2) = (fun z => ∏ i, rxKernel a ((z i).1 - (z i).2) ^ 2) by
    funext z; unfold rxProductKernel; rw [Finset.prod_pow]]
  rw [pairMeasure,
    MeasureTheory.integral_fin_nat_prod_eq_prod (fun (_i : Fin n) (p : ℝ × ℝ) => rxKernel a (p.1 - p.2) ^ 2),
    joint_mean2]
  simp

/-- Population variance `Var_{x,x'}[k] = E[k²] - E[k]²` of the `n`-qubit `R_x` kernel. -/
noncomputable def rxVar (a : ℝ) (n : ℕ) : ℝ := rxMean2 a ^ n - rxMean a ^ (2 * n)

/-- The population variance equals `M₂ⁿ - M₁²ⁿ` (Eq. (B3) in closed form for `a ≠ 0`). -/
lemma prod_variance (a : ℝ) (n : ℕ) :
    (∫ z, rxProductKernel a z ^ 2 ∂pairMeasure n) -
        (∫ z, rxProductKernel a z ∂pairMeasure n) ^ 2 = rxVar a n := by
  rw [prod_mean, prod_mean2, rxVar, pow_mul, ← pow_mul, Nat.mul_comm, pow_mul]

/-- **Main theorem (`c001`)**: Eq. (10) with Eq. (B3): the population variance of the
`n`-qubit separable `R_x` kernel equals the closed-form variance (B3) for every `a ≠ 0`. -/
theorem rx_moments_and_variance_formula :
    (∀ (a : ℝ) (z : ℝ × ℝ), rxKernel a (z.1 - z.2) = 1 / 2 + Real.cos (a * (z.1 - z.2)) / 2) ∧
    (∀ (a : ℝ) (n : ℕ), (∫ z, rxProductKernel a z ^ 2 ∂pairMeasure n) -
        (∫ z, rxProductKernel a z ∂pairMeasure n) ^ 2 = rxVar a n) ∧
    (∀ a : ℝ, a ≠ 0 → rxMean a = 1 / 2 + (1 - Real.cos (2 * Real.pi * a)) / (4 * Real.pi ^ 2 * a ^ 2) ∧
      rxMean2 a = 3 / 8 + (17 - 16 * Real.cos (2 * Real.pi * a) - Real.cos (4 * Real.pi * a)) /
        (64 * Real.pi ^ 2 * a ^ 2)) := by
  refine ⟨fun a z => ?_, fun a n => prod_variance a n, fun a ha => ⟨rxMean_eq a ha, rxMean2_eq a ha⟩⟩
  rw [rxKernel, cos_sq_half']
  ring

/-- **Erratum counterexample (`e001`)**: Main-text Eq. (11) prints `cos(2πc)` in the mean term,
where Eq. (B3) has `cos(2πLc)`. At `L = 2`, `c = 1/2` (so `a = Lc = 1`) the exact mean term is
`1/2 + (1 - cos 2π)/(4π²) = 1/2`, while Eq. (11) gives `1/2 + (1 - cos π)/(4π² · 1) = 1/2 + 1/(2π²)`;
the two formulas disagree for every `L ≠ 1`. -/
theorem erratum_eq11_mean_term_uses_c_instead_of_Lc :
    (1 - Real.cos (2 * Real.pi * (2 * (1 / 2 : ℝ)))) / (4 * Real.pi ^ 2 * (2 * (1 / 2 : ℝ)) ^ 2) = 0 ∧
    (1 - Real.cos (2 * Real.pi * (1 / 2 : ℝ))) / (4 * Real.pi ^ 2 * (2 * (1 / 2 : ℝ)) ^ 2) =
      1 / (2 * Real.pi ^ 2) := by
  constructor
  · rw [show 2 * Real.pi * (2 * (1 / 2 : ℝ)) = 2 * Real.pi by ring, Real.cos_two_pi]
    ring
  · rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    ring

/-! ## Section 4: Small-bandwidth limit (Eq. (12)) -/

/-- A continuous function vanishing at `0` tends to `0` along `𝓝[≠] 0`. -/
lemma tendsto_continuous_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    Tendsto f (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto f (𝓝 0) (𝓝 (f 0)) := hf.tendsto 0
  rw [h0] at h
  exact Filter.Tendsto.mono_left h nhdsWithin_le_nhds

lemma tendsto_pow_nhdsWithin_zero {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun y : ℝ => y ^ k) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun y : ℝ => y ^ k) (𝓝 0) (𝓝 (0 ^ k)) := (continuous_pow k).tendsto 0
  rw [zero_pow hk] at h
  exact Filter.Tendsto.mono_left h nhdsWithin_le_nhds

/-- L'Hôpital step: if `f → 0` and `f'(y)/y^(m-1) → L` along `𝓝[≠] 0`, then `f(y)/y^m → L/m`. -/
lemma lhopital_pow {f f' : ℝ → ℝ} {m : ℕ} {L : ℝ} (hm : 1 ≤ m)
    (hdd : ∀ y, HasDerivAt f (f' y) y)
    (hf0 : Tendsto f (𝓝[≠] 0) (𝓝 0))
    (hnext : Tendsto (fun y => f' y / y ^ (m - 1)) (𝓝[≠] 0) (𝓝 L)) :
    Tendsto (fun y => f y / y ^ m) (𝓝[≠] 0) (𝓝 (L / m)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 from by omega)
  have hg : ∀ y, HasDerivAt (fun y : ℝ => y ^ m) (m * y ^ (m - 1)) y := fun y => hasDerivAt_pow m y
  have hgne : ∀ᶠ y in 𝓝[≠] (0 : ℝ), (m : ℝ) * y ^ (m - 1) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_ne_zero hm0 (pow_ne_zero (m - 1) (by simpa using hy))
  have hdiv : Tendsto (fun y => f' y / (m * y ^ (m - 1))) (𝓝[≠] 0) (𝓝 (L / m)) := by
    have heq : (fun y => f' y / (m * y ^ (m - 1))) = fun y => (f' y / y ^ (m - 1)) / m := by
      funext y
      rw [div_div]
      congr 1
      ring
    rw [heq]
    exact hnext.div_const m
  exact HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hdd) (Eventually.of_forall hg) hgne hf0
    (tendsto_pow_nhdsWithin_zero (by omega)) hdiv

/-- Rescaling `y ↦ c y` maps `𝓝[≠] 0` into itself when `c ≠ 0`. -/
lemma tendsto_mul_nhdsWithin_ne_zero {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun a : ℝ => c * a) (𝓝[≠] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · simpa using tendsto_const_nhds.mul
      (Filter.Tendsto.mono_left (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)))
        (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_ne_zero hc (by simpa using ha)

/-- Taylor chain `t₀ = 1 - cos y - y²/2 + y⁴/24` and its derivatives `t₁ = t₀'`, ..., `t₄ = t₃'`. -/
noncomputable def tay0 (y : ℝ) : ℝ := 1 - Real.cos y - y ^ 2 / 2 + y ^ 4 / 24
noncomputable def tay1 (y : ℝ) : ℝ := Real.sin y - y + y ^ 3 / 6
noncomputable def tay2 (y : ℝ) : ℝ := Real.cos y - 1 + y ^ 2 / 2
noncomputable def tay3 (y : ℝ) : ℝ := -Real.sin y + y
noncomputable def tay4 (y : ℝ) : ℝ := Real.cos y - 1
noncomputable def tay5 (y : ℝ) : ℝ := Real.sin y

/-- Taylor remainder `w(y) = t₀(y)/y⁶` (junk value `0` at `y = 0`), with `w(y) → 1/720`. -/
noncomputable def tayRem (y : ℝ) : ℝ := tay0 y / y ^ 6

lemma hasDerivAt_tay0 (y : ℝ) : HasDerivAt tay0 (tay1 y) y := by
  have h := (((hasDerivAt_const y (1 : ℝ)).sub (Real.hasDerivAt_cos y)).sub
      (((hasDerivAt_id y).pow 2).div_const 2)).add (((hasDerivAt_id y).pow 4).div_const 24)
  refine h.congr_deriv ?_
  unfold tay1
  simp only [id_eq, show (2 - 1 : ℕ) = 1 from rfl, show (4 - 1 : ℕ) = 3 from rfl]
  ring

lemma hasDerivAt_tay1 (y : ℝ) : HasDerivAt tay1 (tay2 y) y := by
  have h := (((Real.hasDerivAt_sin y).sub (hasDerivAt_id y))).add
    (((hasDerivAt_id y).pow 3).div_const 6)
  refine h.congr_deriv ?_
  unfold tay2
  simp only [id_eq, show (3 - 1 : ℕ) = 2 from rfl]
  ring

lemma hasDerivAt_tay2 (y : ℝ) : HasDerivAt tay2 (tay3 y) y := by
  have h := ((Real.hasDerivAt_cos y).sub (hasDerivAt_const y (1 : ℝ))).add
    (((hasDerivAt_id y).pow 2).div_const 2)
  refine h.congr_deriv ?_
  unfold tay3
  simp only [id_eq, show (2 - 1 : ℕ) = 1 from rfl]
  ring

lemma hasDerivAt_tay3 (y : ℝ) : HasDerivAt tay3 (-tay4 y) y := by
  have h := ((Real.hasDerivAt_sin y).neg).add (hasDerivAt_id y)
  refine h.congr_deriv ?_
  unfold tay4
  ring

lemma hasDerivAt_tay4 (y : ℝ) : HasDerivAt tay4 (-tay5 y) y := by
  have h := (Real.hasDerivAt_cos y).sub (hasDerivAt_const y (1 : ℝ))
  refine h.congr_deriv ?_
  unfold tay5
  ring

lemma continuous_tay0 : Continuous tay0 := by unfold tay0; fun_prop
lemma continuous_tay1 : Continuous tay1 := by unfold tay1; fun_prop
lemma continuous_tay2 : Continuous tay2 := by unfold tay2; fun_prop
lemma continuous_tay3 : Continuous tay3 := by unfold tay3; fun_prop
lemma continuous_tay4 : Continuous tay4 := by unfold tay4; fun_prop

lemma tendsto_tay0 : Tendsto tay0 (𝓝[≠] 0) (𝓝 0) := tendsto_continuous_zero continuous_tay0 (by simp [tay0])
lemma tendsto_tay1 : Tendsto tay1 (𝓝[≠] 0) (𝓝 0) := tendsto_continuous_zero continuous_tay1 (by simp [tay1])
lemma tendsto_tay2 : Tendsto tay2 (𝓝[≠] 0) (𝓝 0) := tendsto_continuous_zero continuous_tay2 (by simp [tay2])
lemma tendsto_tay3 : Tendsto tay3 (𝓝[≠] 0) (𝓝 0) := tendsto_continuous_zero continuous_tay3 (by simp [tay3])
lemma tendsto_tay4 : Tendsto tay4 (𝓝[≠] 0) (𝓝 0) := tendsto_continuous_zero continuous_tay4 (by simp [tay4])

lemma tendsto_tay5_div : Tendsto (fun y => tay5 y / y ^ 1) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun y : ℝ => Real.sin y / y) (𝓝[≠] 0) (𝓝 1) := Real.tendsto_sin_div_nhdsNE_zero
  have heq : (fun y : ℝ => tay5 y / y ^ 1) = fun y => Real.sin y / y := by
    funext y; simp [tay5]
  rw [heq]
  exact h

lemma tendsto_tay4_div : Tendsto (fun y => tay4 y / y ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  have hnext : Tendsto (fun y => -tay5 y / y ^ (2 - 1)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have heq : (fun y => -tay5 y / y ^ (2 - 1)) = fun y => -(tay5 y / y ^ 1) := by
      funext y; rw [show (2 - 1 : ℕ) = 1 from rfl]; ring
    rw [heq]
    exact tendsto_tay5_div.neg
  exact lhopital_pow (f := tay4) (f' := fun y => -tay5 y) (m := 2) (L := -1) (by omega)
    (fun y => hasDerivAt_tay4 y) tendsto_tay4 hnext

lemma tendsto_tay3_div : Tendsto (fun y => tay3 y / y ^ 3) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
  have hnext : Tendsto (fun y => -tay4 y / y ^ (3 - 1)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have h : Tendsto (fun x => -(tay4 x / x ^ 2)) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
      convert tendsto_tay4_div.neg using 1
      congr 1
      ring
    refine h.congr' (Filter.Eventually.of_forall fun y => ?_)
    rw [show (3 - 1 : ℕ) = 2 from rfl]
    ring
  have h := lhopital_pow (f := tay3) (f' := fun y => -tay4 y) (m := 3) (L := 1 / 2) (by omega)
    (fun y => hasDerivAt_tay3 y) tendsto_tay3 hnext
  convert h using 1
  all_goals norm_num

lemma tendsto_tay2_div : Tendsto (fun y => tay2 y / y ^ 4) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
  have hnext : Tendsto (fun y => tay3 y / y ^ (4 - 1)) (𝓝[≠] 0) (𝓝 (1 / 6)) := by
    have heq : (fun y => tay3 y / y ^ (4 - 1)) = fun y => tay3 y / y ^ 3 := by
      funext y; rw [show (4 - 1 : ℕ) = 3 from rfl]
    rw [heq]
    exact tendsto_tay3_div
  have h := lhopital_pow (f := tay2) (f' := tay3) (m := 4) (L := 1 / 6) (by omega)
    (fun y => hasDerivAt_tay2 y) tendsto_tay2 hnext
  convert h using 1
  all_goals norm_num

lemma tendsto_tay1_div : Tendsto (fun y => tay1 y / y ^ 5) (𝓝[≠] 0) (𝓝 (1 / 120)) := by
  have hnext : Tendsto (fun y => tay2 y / y ^ (5 - 1)) (𝓝[≠] 0) (𝓝 (1 / 24)) := by
    have heq : (fun y => tay2 y / y ^ (5 - 1)) = fun y => tay2 y / y ^ 4 := by
      funext y; rw [show (5 - 1 : ℕ) = 4 from rfl]
    rw [heq]
    exact tendsto_tay2_div
  have h := lhopital_pow (f := tay1) (f' := tay2) (m := 5) (L := 1 / 24) (by omega)
    (fun y => hasDerivAt_tay1 y) tendsto_tay1 hnext
  convert h using 1
  all_goals norm_num

lemma tendsto_tay0_div : Tendsto (fun y => tay0 y / y ^ 6) (𝓝[≠] 0) (𝓝 (1 / 720)) := by
  have hnext : Tendsto (fun y => tay1 y / y ^ (6 - 1)) (𝓝[≠] 0) (𝓝 (1 / 120)) := by
    have heq : (fun y => tay1 y / y ^ (6 - 1)) = fun y => tay1 y / y ^ 5 := by
      funext y; rw [show (6 - 1 : ℕ) = 5 from rfl]
    rw [heq]
    exact tendsto_tay1_div
  have h := lhopital_pow (f := tay0) (f' := tay1) (m := 6) (L := 1 / 120) (by omega)
    (fun y => hasDerivAt_tay0 y) tendsto_tay0 hnext
  convert h using 1
  all_goals norm_num

/-- The Taylor remainder tends to `1/720`: `1 - cos y = y²/2 - y⁴/24 + y⁶/720 + o(y⁶)`. -/
lemma tendsto_tayRem : Tendsto tayRem (𝓝[≠] 0) (𝓝 (1 / 720)) := tendsto_tay0_div

lemma tendsto_tayRem_scale (c : ℝ) (hc : c ≠ 0) :
    Tendsto (fun a => tayRem (c * a)) (𝓝[≠] 0) (𝓝 (1 / 720)) :=
  tendsto_tayRem.comp (tendsto_mul_nhdsWithin_ne_zero hc)

/-- `(1 - cos y)/y² = 1/2 - y²/24 + y⁴ w(y)` for `y ≠ 0`. -/
lemma one_sub_cos_div_sq (y : ℝ) (hy : y ≠ 0) :
    (1 - Real.cos y) / y ^ 2 = 1 / 2 - y ^ 2 / 24 + y ^ 4 * tayRem y := by
  have h : tay0 y / y ^ 6 = tayRem y := rfl
  rw [tay0] at h
  field_simp [hy] at h
  field_simp [hy]
  linear_combination h

/-- Small-bandwidth expansion of `M₁` (valid for `a ≠ 0`). -/
lemma rxMean_small (a : ℝ) (ha : a ≠ 0) :
    rxMean a = 1 - Real.pi ^ 2 * a ^ 2 / 6 + 16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a) := by
  have h := one_sub_cos_div_sq (2 * Real.pi * a) (mul_ne_zero (by positivity) ha)
  rw [show (2 * Real.pi * a) ^ 2 = 4 * Real.pi ^ 2 * a ^ 2 by ring,
    show (2 * Real.pi * a) ^ 4 = 16 * Real.pi ^ 4 * a ^ 4 by ring] at h
  rw [rxMean_eq a ha, h]
  ring

/-- Small-bandwidth expansion of `M₂` (valid for `a ≠ 0`). -/
lemma rxMean2_small (a : ℝ) (ha : a ≠ 0) :
    rxMean2 a = 1 - 2 * (Real.pi ^ 2 * a ^ 2 / 6) + 16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a) +
      64 * Real.pi ^ 4 * a ^ 4 * tayRem (4 * Real.pi * a) := by
  have h1 := one_sub_cos_div_sq (2 * Real.pi * a) (mul_ne_zero (by positivity) ha)
  have h2 := one_sub_cos_div_sq (4 * Real.pi * a) (mul_ne_zero (by positivity) ha)
  rw [show (2 * Real.pi * a) ^ 2 = 4 * Real.pi ^ 2 * a ^ 2 by ring,
    show (2 * Real.pi * a) ^ 4 = 16 * Real.pi ^ 4 * a ^ 4 by ring] at h1
  rw [show (4 * Real.pi * a) ^ 2 = 16 * Real.pi ^ 2 * a ^ 2 by ring,
    show (4 * Real.pi * a) ^ 4 = 256 * Real.pi ^ 4 * a ^ 4 by ring] at h2
  have hsplit : (17 - 16 * Real.cos (2 * Real.pi * a) - Real.cos (4 * Real.pi * a)) /
      (64 * Real.pi ^ 2 * a ^ 2) = (1 - Real.cos (2 * Real.pi * a)) / (4 * Real.pi ^ 2 * a ^ 2) +
      ((1 - Real.cos (4 * Real.pi * a)) / (16 * Real.pi ^ 2 * a ^ 2)) / 4 := by
    ring
  rw [rxMean2_eq a ha, hsplit, h1, h2]
  ring

/-- `Aⁿ - Bⁿ = (A - B) ∑_{j<n} A^(n-1-j) B^j`. -/
noncomputable def geomSum (A B : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, A ^ (n - 1 - j) * B ^ j

lemma geomSum_succ (A B : ℝ) (n : ℕ) : geomSum A B (n + 1) = A * geomSum A B n + B ^ n := by
  rw [geomSum, Finset.sum_range_succ]
  have h1 : ∀ j ∈ Finset.range n, A ^ (n + 1 - 1 - j) * B ^ j = A * (A ^ (n - 1 - j) * B ^ j) := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    rw [show n + 1 - 1 - j = n - 1 - j + 1 from by omega, pow_succ]
    ring
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
  simp [geomSum]

lemma pow_sub_pow (A B : ℝ) (n : ℕ) : A ^ n - B ^ n = (A - B) * geomSum A B n := by
  induction n with
  | zero => simp [geomSum]
  | succ n ih =>
    rw [pow_succ, pow_succ, geomSum_succ,
      show A ^ n * A - B ^ n * B = A * (A ^ n - B ^ n) + (A - B) * B ^ n by ring, ih]
    ring

/-- If `f → 1` and `g → 1` then the telescoping sum tends to `n`. -/
lemma tendsto_geomSum_one {f g : ℝ → ℝ} {F : Filter ℝ} (hf : Tendsto f F (𝓝 1))
    (hg : Tendsto g F (𝓝 1)) (n : ℕ) :
    Tendsto (fun a => geomSum (f a) (g a) n) F (𝓝 (n : ℝ)) := by
  induction n with
  | zero => simpa [geomSum] using tendsto_const_nhds
  | succ n ih =>
    have hS : ∀ a, geomSum (f a) (g a) (n + 1) = f a * geomSum (f a) (g a) n + g a ^ n :=
      fun a => geomSum_succ (f a) (g a) n
    rw [funext hS]
    have hgn : Tendsto (fun a => g a ^ n) F (𝓝 1) := by simpa using hg.pow n
    simpa using (hf.mul ih).add hgn


lemma continuous_rxMean : Continuous rxMean := by unfold rxMean; fun_prop
lemma continuous_rxMean2 : Continuous rxMean2 := by unfold rxMean2; fun_prop

lemma tendsto_rxMean_small : Tendsto (fun a => rxMean a) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto rxMean (𝓝 0) (𝓝 (rxMean 0)) := continuous_rxMean.tendsto 0
  rw [show rxMean 0 = 1 by simp only [rxMean, mul_zero, Real.sinc_zero]; norm_num] at h
  exact Filter.Tendsto.mono_left h nhdsWithin_le_nhds

lemma tendsto_rxMean2_small : Tendsto (fun a => rxMean2 a) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto rxMean2 (𝓝 0) (𝓝 (rxMean2 0)) := continuous_rxMean2.tendsto 0
  rw [show rxMean2 0 = 1 by simp only [rxMean2, mul_zero, Real.sinc_zero]; norm_num] at h
  exact Filter.Tendsto.mono_left h nhdsWithin_le_nhds

/-- The one-coordinate variance scales as `7π⁴a⁴/180`. -/
lemma tendsto_rxMean_var_small :
    Tendsto (fun a => (rxMean2 a - rxMean a ^ 2) / a ^ 4) (𝓝[≠] 0) (𝓝 (7 * Real.pi ^ 4 / 180)) := by
  have hw2 := tendsto_tayRem_scale (2 * Real.pi) (by positivity)
  have hw4 := tendsto_tayRem_scale (4 * Real.pi) (by positivity)
  have hval : ∀ᶠ a in 𝓝[≠] (0 : ℝ), (rxMean2 a - rxMean a ^ 2) / a ^ 4 =
      (64 * Real.pi ^ 4 * tayRem (4 * Real.pi * a) - 16 * Real.pi ^ 4 * tayRem (2 * Real.pi * a) -
        Real.pi ^ 4 / 36) + (2 * (Real.pi ^ 2 * a ^ 2 / 6) *
          (16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a)) -
          (16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a)) ^ 2) / a ^ 4 := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha' : a ≠ 0 := by simpa using ha
    rw [rxMean_small a ha', rxMean2_small a ha']
    field_simp [ha']
    ring
  have hterm : Tendsto (fun a => (2 * (Real.pi ^ 2 * a ^ 2 / 6) *
      (16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a)) -
      (16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a)) ^ 2) / a ^ 4) (𝓝[≠] 0) (𝓝 0) := by
    have hterm' : ∀ᶠ a in 𝓝[≠] (0 : ℝ), (2 * (Real.pi ^ 2 * a ^ 2 / 6) *
        (16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a)) -
        (16 * Real.pi ^ 4 * a ^ 4 * tayRem (2 * Real.pi * a)) ^ 2) / a ^ 4 =
        (2 * (Real.pi ^ 2 / 6) * (16 * Real.pi ^ 4) * a ^ 2) * tayRem (2 * Real.pi * a) -
          (256 * Real.pi ^ 8 * a ^ 4) * tayRem (2 * Real.pi * a) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha' : a ≠ 0 := by simpa using ha
      field_simp [ha']
      ring
    have h1 : Tendsto (fun a => (2 * (Real.pi ^ 2 / 6) * (16 * Real.pi ^ 4) * a ^ 2) *
        tayRem (2 * Real.pi * a)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_pow_nhdsWithin_zero (by omega))).mul hw2
    have h2 : Tendsto (fun a => (256 * Real.pi ^ 8 * a ^ 4) * tayRem (2 * Real.pi * a) ^ 2)
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_pow_nhdsWithin_zero (by omega))).mul (hw2.pow 2)
    simpa using (h1.sub h2).congr' (Filter.EventuallyEq.symm hterm')
  have h' := (((hw4.const_mul (64 * Real.pi ^ 4)).sub (hw2.const_mul (16 * Real.pi ^ 4))).sub
    (tendsto_const_nhds (x := Real.pi ^ 4 / 36))).add hterm
  rw [show (7 * Real.pi ^ 4 / 180 : ℝ) = 64 * Real.pi ^ 4 * (1 / 720) - 16 * Real.pi ^ 4 * (1 / 720) -
    Real.pi ^ 4 / 36 + 0 by ring]
  exact h'.congr' (Filter.EventuallyEq.symm hval)

/-- **Small-bandwidth regime (`c002`, Eq. (12))**: `Var / a⁴ → 7π⁴n/180` as `a → 0`. -/
theorem rxVar_tendsto_small_bandwidth (n : ℕ) :
    Tendsto (fun a => rxVar a n / a ^ 4) (𝓝[≠] 0) (𝓝 (7 * Real.pi ^ 4 * n / 180)) := by
  have hG : Tendsto (fun a => geomSum (rxMean2 a) (rxMean a ^ 2) n) (𝓝[≠] 0) (𝓝 (n : ℝ)) := by
    have h1 : Tendsto (fun a => rxMean a ^ 2) (𝓝[≠] 0) (𝓝 1) := by
      simpa using tendsto_rxMean_small.pow 2
    exact tendsto_geomSum_one tendsto_rxMean2_small h1 n
  have heq : ∀ᶠ a in 𝓝[≠] (0 : ℝ), rxVar a n / a ^ 4 =
      ((rxMean2 a - rxMean a ^ 2) / a ^ 4) * geomSum (rxMean2 a) (rxMean a ^ 2) n := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    rw [rxVar, pow_mul, pow_sub_pow]
    ring
  have h := (tendsto_rxMean_var_small.mul hG).congr' (Filter.EventuallyEq.symm heq)
  rw [show (7 * Real.pi ^ 4 * n / 180 : ℝ) = 7 * Real.pi ^ 4 / 180 * (n : ℝ) by ring]
  exact h

/-! ## Section 5: Large-bandwidth limit (Eq. (13)) -/

lemma tendsto_sinc_mul_atTop (c : ℝ) (hc : 0 < c) :
    Tendsto (fun a : ℝ => Real.sinc (c * a)) atTop (𝓝 0) := by
  have habs : ∀ x : ℝ, x ≠ 0 → |Real.sinc x| ≤ |x|⁻¹ := by
    intro x hx
    rw [Real.sinc_of_ne_zero hx, abs_div, ← one_div,
      div_le_div_iff₀ (abs_pos.mpr hx) (abs_pos.mpr hx)]
    have := Real.abs_sin_le_one x
    nlinarith [abs_nonneg x]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hbound : ∀ᶠ a in atTop, |Real.sinc (c * a)| ≤ (c * a)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with a ha
    have hca : 0 < c * a := mul_pos hc (lt_of_lt_of_le zero_lt_one ha)
    have h := habs (c * a) hca.ne'
    rwa [abs_of_pos hca] at h
  have h0 : ∀ᶠ a in atTop, (0 : ℝ) ≤ |Real.sinc (c * a)| := Filter.Eventually.of_forall fun a => abs_nonneg _
  have hinv : Tendsto (fun a : ℝ => (c * a)⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (Filter.Tendsto.const_mul_atTop hc tendsto_id)
    simpa [Function.comp_def] using h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ))) hinv h0 hbound

lemma tendsto_rxMean_large : Tendsto (fun a => rxMean a) atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun a : ℝ => Real.sinc (Real.pi * a) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (tendsto_sinc_mul_atTop Real.pi Real.pi_pos).pow 2
  simpa [rxMean] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (h.div_const 2)

lemma tendsto_rxMean2_large : Tendsto (fun a => rxMean2 a) atTop (𝓝 (3 / 8)) := by
  have h1 : Tendsto (fun a : ℝ => Real.sinc (Real.pi * a) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (tendsto_sinc_mul_atTop Real.pi Real.pi_pos).pow 2
  have h2 : Tendsto (fun a : ℝ => Real.sinc (2 * Real.pi * a) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (tendsto_sinc_mul_atTop (2 * Real.pi) (by positivity)).pow 2
  simpa [rxMean2] using
    ((tendsto_const_nhds (x := (3 / 8 : ℝ))).add (h1.div_const 2)).add (h2.div_const 8)

/-- **Large-bandwidth regime (`c002`, Eq. (13))**: `Var → (3/8)ⁿ - (1/4)ⁿ` as `a → ∞`. -/
theorem rxVar_tendsto_large_bandwidth (n : ℕ) :
    Tendsto (fun a => rxVar a n) atTop (𝓝 ((3 / 8) ^ n - (1 / 4) ^ n)) := by
  have h₁' : Tendsto (fun a => rxMean a ^ (2 * n)) atTop (𝓝 ((1 / 4) ^ n)) := by
    have h := tendsto_rxMean_large.pow (2 * n)
    convert h using 1
    all_goals congr 1
    all_goals norm_num [pow_mul]
  exact (tendsto_rxMean2_large.pow n).sub h₁'

/-- **Erratum counterexample (`e002`)**: Eq. (B4) prints `(3/8)² - (1/2)^{2n}` for the limit of
`Var`, which is negative at `n = 1` (`-7/64`) whereas `Var` is a variance and Eq. (B3) gives
`3/8 - 1/4 = 1/8`; the printed expression coincides with the true limit only at `n = 2`. -/
theorem erratum_eqB4_large_bandwidth_limit :
    ((3 / 8 : ℝ) ^ 2 - (1 / 2) ^ (2 * 1) = -7 / 64) ∧
    ((3 / 8 : ℝ) ^ 1 - (1 / 4) ^ 1 = 1 / 8) ∧
    ((3 / 8 : ℝ) ^ 2 - (1 / 2) ^ (2 * 2) = (3 / 8 : ℝ) ^ 2 - (1 / 4) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-! ## Section 6: Expressivity relative to the Haar measure (Eqs. (B8)–(B10), (15)) -/

/-- Haar reference constant `hₙ = 2(2ⁿ-1)!/(2ⁿ+1)!`. -/
noncomputable def haarConst (n : ℕ) : ℝ := 2 * (2 ^ n - 1)! / (2 ^ n + 1)!

/-- Expressivity proxy `ε² = M₂ⁿ - hₙ` (Eq. (B10)). -/
noncomputable def eps2 (a : ℝ) (n : ℕ) : ℝ := rxMean2 a ^ n - haarConst n

lemma haarConst_eq (n : ℕ) : haarConst n = 2 / (((2 ^ n : ℕ) + 1) * (2 ^ n : ℝ)) := by
  rw [haarConst]
  have h1 : (2 ^ n + 1)! = (2 ^ n + 1) * (2 ^ n)! := Nat.factorial_succ (2 ^ n)
  have h2 : (2 ^ n)! = 2 ^ n * (2 ^ n - 1)! := by
    have h := Nat.factorial_succ (2 ^ n - 1)
    rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.two_pow_pos n))] at h
  rw [h1, h2]
  push_cast
  field_simp [Nat.factorial_ne_zero]

/-- **Expressivity (`c003`)**: `ε² → 1 - hₙ` as `a → 0`. -/
theorem eps2_tendsto_small (n : ℕ) :
    Tendsto (fun a => eps2 a n) (𝓝[≠] 0) (𝓝 (1 - haarConst n)) := by
  simpa [eps2] using (tendsto_rxMean2_small.pow n).sub tendsto_const_nhds

/-- **Expressivity (`c003`)**: `ε² → (3/8)ⁿ - hₙ` as `a → ∞` (Eq. (B10)). -/
theorem eps2_tendsto_large (n : ℕ) :
    Tendsto (fun a => eps2 a n) atTop (𝓝 ((3 / 8) ^ n - haarConst n)) :=
  (tendsto_rxMean2_large.pow n).sub tendsto_const_nhds

/-- **Erratum counterexample (`e003`)**: Eq. (15) prints `ε² → 1 + hₙ` and `(3/8)ⁿ + hₙ`, while
Eq. (B10) defines `ε² = M₂ⁿ − hₙ`. At `n = 1`, `h₁ = 1/3`, so the correct large-bandwidth limit is
`3/8 − 1/3 = 1/24`, whereas the printed formula gives `3/8 + 1/3 = 17/24`. For a 2-design (`M₂ = 1`)
the correct deviation from the Haar value `1 − hₙ` is `0`, while the printed formula gives `2hₙ`. -/
theorem erratum_eq15_sign :
    haarConst 1 = 1 / 3 ∧ ((3 / 8 : ℝ) ^ 1 - haarConst 1 = 1 / 24) ∧
    ((3 / 8 : ℝ) ^ 1 + haarConst 1 = 17 / 24) ∧
    ∀ n : ℕ, (1 + haarConst n) - (1 - haarConst n) = 2 * haarConst n := by
  refine ⟨?_, ?_, ?_, fun n => by ring⟩
  · rw [haarConst_eq]; norm_num
  · rw [haarConst_eq]; norm_num
  · rw [haarConst_eq]; norm_num


/-! ## Section 7: The one-qubit `R_x` kernel integral operator (Eqs. (B13)–(B16)) -/

/-- Kernel integral operator `(T f)(x) = ∫ cos²(a(x-y)/2) f(y) ∂uni`. -/
noncomputable def rxOp (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, rxKernel a (x - y) * f y ∂uni

lemma rxKernel_nonneg (a δ : ℝ) : 0 ≤ rxKernel a δ := by
  rw [rxKernel]; positivity

lemma rxKernel_le_one (a δ : ℝ) : rxKernel a δ ≤ 1 := by
  rw [rxKernel]
  nlinarith [Real.sin_sq_add_cos_sq (a * δ / 2)]

lemma integrable_kernel_mul (a x : ℝ) (f : ℝ → ℝ) (hf : Integrable f uni) :
    Integrable (fun y => rxKernel a (x - y) * f y) uni := by
  have hcont : Continuous (fun y : ℝ => rxKernel a (x - y)) := by unfold rxKernel; fun_prop
  refine hf.mono (hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [] with y
  have hk0 : 0 ≤ rxKernel a (x - y) := rxKernel_nonneg _ _
  simp only [Real.norm_eq_abs, abs_mul]
  calc |rxKernel a (x - y)| * |f y| = rxKernel a (x - y) * |f y| := by rw [abs_of_nonneg hk0]
    _ = |f y| * rxKernel a (x - y) := mul_comm _ _
    _ ≤ |f y| * 1 := mul_le_mul_of_nonneg_left (rxKernel_le_one _ _) (abs_nonneg _)
    _ = |f y| := mul_one _

lemma integrable_cos_mul (a : ℝ) (f : ℝ → ℝ) (hf : Integrable f uni) :
    Integrable (fun y => Real.cos (a * y) * f y) uni := by
  refine hf.mono ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards [] with y
  have hc : |Real.cos (a * y)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  simp only [Real.norm_eq_abs, abs_mul]
  calc |Real.cos (a * y)| * |f y| = |f y| * |Real.cos (a * y)| := mul_comm _ _
    _ ≤ |f y| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
    _ = |f y| := mul_one _

lemma integrable_sin_mul (a : ℝ) (f : ℝ → ℝ) (hf : Integrable f uni) :
    Integrable (fun y => Real.sin (a * y) * f y) uni := by
  refine hf.mono ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
    hf.aestronglyMeasurable) ?_
  filter_upwards [] with y
  have hs : |Real.sin (a * y)| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  simp only [Real.norm_eq_abs, abs_mul]
  calc |Real.sin (a * y)| * |f y| = |f y| * |Real.sin (a * y)| := mul_comm _ _
    _ ≤ |f y| * 1 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
    _ = |f y| := mul_one _

lemma rxOp_linear (a c d : ℝ) (f g : ℝ → ℝ) (hf : Integrable f uni) (hg : Integrable g uni) (x : ℝ) :
    rxOp a (fun y => c * f y + d * g y) x = c * rxOp a f x + d * rxOp a g x := by
  rw [rxOp, rxOp, rxOp]
  simp_rw [show ∀ y, rxKernel a (x - y) * (c * f y + d * g y) =
    c * (rxKernel a (x - y) * f y) + d * (rxKernel a (x - y) * g y) from fun y => by ring]
  rw [integral_add ((integrable_kernel_mul a x f hf).const_mul c)
    ((integrable_kernel_mul a x g hg).const_mul d), integral_const_mul, integral_const_mul]

/-- The operator maps into `span{1, cos(ax), sin(ax)}`: `T f = A/2 + (B cos + C sin)/2`. -/
lemma rxOp_apply (a : ℝ) (f : ℝ → ℝ) (hf : Integrable f uni) (x : ℝ) :
    rxOp a f x = (∫ y, f y ∂uni) / 2 +
      (Real.cos (a * x) * ∫ y, Real.cos (a * y) * f y ∂uni +
        Real.sin (a * x) * ∫ y, Real.sin (a * y) * f y ∂uni) / 2 := by
  rw [rxOp]
  simp_rw [show ∀ y, rxKernel a (x - y) * f y = (1 / 2 : ℝ) * f y +
      (Real.cos (a * x) * (Real.cos (a * y) * f y) +
        Real.sin (a * x) * (Real.sin (a * y) * f y)) / 2 from fun y => by
    rw [rxKernel, cos_sq_half', show a * (x - y) = a * x - a * y by ring, Real.cos_sub]; ring]
  have hB : Integrable (fun y => Real.cos (a * x) * (Real.cos (a * y) * f y)) uni :=
    (integrable_cos_mul a f hf).const_mul (Real.cos (a * x))
  have hC : Integrable (fun y => Real.sin (a * x) * (Real.sin (a * y) * f y)) uni :=
    (integrable_sin_mul a f hf).const_mul (Real.sin (a * x))
  have hBC : Integrable (fun y => Real.cos (a * x) * (Real.cos (a * y) * f y) +
      Real.sin (a * x) * (Real.sin (a * y) * f y)) uni := hB.add hC
  rw [integral_add (hf.const_mul (1 / 2)) (hBC.div_const 2),
    integral_div 2 (fun y => Real.cos (a * x) * (Real.cos (a * y) * f y) +
      Real.sin (a * x) * (Real.sin (a * y) * f y)),
    integral_add hB hC, integral_const_mul, integral_const_mul, integral_const_mul]
  ring

lemma rxOp_one (a x : ℝ) :
    rxOp a (fun _ => (1 : ℝ)) x = 1 / 2 + Real.sinc (Real.pi * a) * Real.cos (a * x) / 2 := by
  rw [rxOp_apply a (fun _ => (1 : ℝ)) (integrable_uni (fun _ => (1 : ℝ)) (by fun_prop)) x]
  simp only [mul_one]
  rw [uni_one, uni_cos, uni_sin]
  ring

lemma rxOp_cos (a x : ℝ) :
    rxOp a (fun y => Real.cos (a * y)) x = Real.sinc (Real.pi * a) / 2 +
      (1 + Real.sinc (2 * Real.pi * a)) / 4 * Real.cos (a * x) := by
  rw [rxOp_apply a (fun y => Real.cos (a * y)) (integrable_uni (fun y => Real.cos (a * y)) (by fun_prop)) x]
  simp only [uni_cos, uni_sin_mul_cos]
  simp_rw [← pow_two]
  rw [uni_cos_sq]
  ring

lemma rxOp_sin (a x : ℝ) :
    rxOp a (fun y => Real.sin (a * y)) x = (1 - Real.sinc (2 * Real.pi * a)) / 4 * Real.sin (a * x) := by
  rw [rxOp_apply a (fun y => Real.sin (a * y)) (integrable_uni (fun y => Real.sin (a * y)) (by fun_prop)) x]
  simp only [uni_sin, uni_cos_mul_sin]
  simp_rw [← pow_two]
  rw [uni_sin_sq]
  ring

/-- Largest eigenvalue `λ₊ = 3/8 + s₂/8 + √((1-s₂)² + 16s₁²)/8` (Eq. (B13)). -/
noncomputable def lambdaMax (a : ℝ) : ℝ :=
  3 / 8 + Real.sinc (2 * Real.pi * a) / 8 +
    Real.sqrt ((1 - Real.sinc (2 * Real.pi * a)) ^ 2 + 16 * Real.sinc (Real.pi * a) ^ 2) / 8

/-- Second eigenvalue of the `(1, cos)` block `λ₋ = 3/8 + s₂/8 - √((1-s₂)² + 16s₁²)/8` (Eq. (B14)). -/
noncomputable def lambdaMin (a : ℝ) : ℝ :=
  3 / 8 + Real.sinc (2 * Real.pi * a) / 8 -
    Real.sqrt ((1 - Real.sinc (2 * Real.pi * a)) ^ 2 + 16 * Real.sinc (Real.pi * a) ^ 2) / 8

/-- Eigenvalue of the `sin(ax)` direction `λ₂ = (1 - s₂)/4` (Eq. (B15)). -/
noncomputable def lambda2 (a : ℝ) : ℝ := (1 - Real.sinc (2 * Real.pi * a)) / 4

/-- Candidate eigenfunction `φ_λ(x) = (λ - (1+s₂)/4) + (s₁/2) cos(ax)`. -/
noncomputable def eigenVec (a lam : ℝ) : ℝ → ℝ :=
  fun x => (lam - (1 + Real.sinc (2 * Real.pi * a)) / 4) + Real.sinc (Real.pi * a) * Real.cos (a * x) / 2

/-- `λ₂` is an eigenvalue with eigenfunction `sin(ax)` (Eq. (B16)). -/
theorem rxOp_sin_eigen (a : ℝ) :
    ∀ x, rxOp a (fun y => Real.sin (a * y)) x = lambda2 a * Real.sin (a * x) := by
  intro x
  rw [rxOp_sin, lambda2]

/-- `λ₊` satisfies the characteristic equation `λ² - τλ + δ = 0` of the `(1, cos)` block. -/
lemma char_eq_lambdaMax (a : ℝ) : lambdaMax a ^ 2 - (3 / 4 + Real.sinc (2 * Real.pi * a) / 4) * lambdaMax a +
    ((1 + Real.sinc (2 * Real.pi * a)) / 8 - Real.sinc (Real.pi * a) ^ 2 / 4) = 0 := by
  rw [lambdaMax]
  nlinarith [Real.sq_sqrt (show 0 ≤ (1 - Real.sinc (2 * Real.pi * a)) ^ 2 +
    16 * Real.sinc (Real.pi * a) ^ 2 by positivity)]

/-- `λ₋` satisfies the characteristic equation of the `(1, cos)` block. -/
lemma char_eq_lambdaMin (a : ℝ) : lambdaMin a ^ 2 - (3 / 4 + Real.sinc (2 * Real.pi * a) / 4) * lambdaMin a +
    ((1 + Real.sinc (2 * Real.pi * a)) / 8 - Real.sinc (Real.pi * a) ^ 2 / 4) = 0 := by
  rw [lambdaMin]
  nlinarith [Real.sq_sqrt (show 0 ≤ (1 - Real.sinc (2 * Real.pi * a)) ^ 2 +
    16 * Real.sinc (Real.pi * a) ^ 2 by positivity)]

/-- Every root of the characteristic equation gives an eigenfunction `φ_λ`. -/
lemma rxOp_eigenVec (a lam : ℝ)
    (hchar : lam ^ 2 - (3 / 4 + Real.sinc (2 * Real.pi * a) / 4) * lam +
      ((1 + Real.sinc (2 * Real.pi * a)) / 8 - Real.sinc (Real.pi * a) ^ 2 / 4) = 0) :
    ∀ x, rxOp a (eigenVec a lam) x = lam * eigenVec a lam x := by
  intro x
  have he : eigenVec a lam = fun y => (lam - (1 + Real.sinc (2 * Real.pi * a)) / 4) * 1 +
      (Real.sinc (Real.pi * a) / 2) * Real.cos (a * y) := by
    unfold eigenVec
    funext y
    ring
  conv_lhs => rw [he, rxOp_linear a (lam - (1 + Real.sinc (2 * Real.pi * a)) / 4) (Real.sinc (Real.pi * a) / 2)
      (fun _ => (1 : ℝ)) (fun y => Real.cos (a * y)) (integrable_uni (fun _ => (1 : ℝ)) (by fun_prop))
      (integrable_uni (fun y => Real.cos (a * y)) (by fun_prop)) x, rxOp_one, rxOp_cos]
  unfold eigenVec
  nlinarith [hchar]

/-- **Spectrum (`c004`, Eqs. (B13)–(B16))**: `λ₂` is an eigenvalue with eigenfunction `sin(ax)`, and
`λ₊`, `λ₋` are eigenvalues with eigenfunctions `φ_{λ₊}`, `φ_{λ₋}`. For `a ≠ 0` the eigenfunctions are
nonzero (`sin(π/2) = 1`; if also `s₁ ≠ 0`, `φ_{λ₊}` cannot vanish at both `0` and `π/a`). -/
theorem rxOp_spectrum (a : ℝ) :
    (∀ x, rxOp a (fun y => Real.sin (a * y)) x = lambda2 a * Real.sin (a * x)) ∧
    (∀ x, rxOp a (eigenVec a (lambdaMax a)) x = lambdaMax a * eigenVec a (lambdaMax a) x) ∧
    (∀ x, rxOp a (eigenVec a (lambdaMin a)) x = lambdaMin a * eigenVec a (lambdaMin a) x) ∧
    (a ≠ 0 → Real.sin (a * (Real.pi / (2 * a))) = 1) ∧
    (a ≠ 0 → Real.sinc (Real.pi * a) ≠ 0 → ∃ x, eigenVec a (lambdaMax a) x ≠ 0) := by
  refine ⟨rxOp_sin_eigen a, rxOp_eigenVec a _ (char_eq_lambdaMax a), rxOp_eigenVec a _ (char_eq_lambdaMin a),
    fun ha => ?_, fun ha hs => ?_⟩
  · rw [show a * (Real.pi / (2 * a)) = Real.pi / 2 from by field_simp]
    exact Real.sin_pi_div_two
  · by_contra hcon
    push Not at hcon
    have h0 : (lambdaMax a - (1 + Real.sinc (2 * Real.pi * a)) / 4) +
        Real.sinc (Real.pi * a) * Real.cos (a * 0) / 2 = 0 := hcon 0
    have h1 : (lambdaMax a - (1 + Real.sinc (2 * Real.pi * a)) / 4) +
        Real.sinc (Real.pi * a) * Real.cos (a * (Real.pi / a)) / 2 = 0 := hcon (Real.pi / a)
    rw [mul_zero, Real.cos_zero, mul_one] at h0
    rw [show a * (Real.pi / a) = Real.pi from by field_simp, Real.cos_pi] at h1
    exact hs (by linarith)

lemma lambdaMax_ge_half (a : ℝ) : 1 / 2 ≤ lambdaMax a := by
  have hs₂ := Real.abs_sinc_le_one (2 * Real.pi * a)
  have h1 : Real.sqrt ((1 - Real.sinc (2 * Real.pi * a)) ^ 2) = |1 - Real.sinc (2 * Real.pi * a)| := by
    rw [← sq_abs]
    exact Real.sqrt_sq (abs_nonneg _)
  have hr : 1 - Real.sinc (2 * Real.pi * a) ≤
      Real.sqrt ((1 - Real.sinc (2 * Real.pi * a)) ^ 2 + 16 * Real.sinc (Real.pi * a) ^ 2) := by
    calc 1 - Real.sinc (2 * Real.pi * a) = |1 - Real.sinc (2 * Real.pi * a)| :=
          (abs_of_nonneg (by linarith [(abs_le.mp hs₂).2])).symm
      _ = Real.sqrt ((1 - Real.sinc (2 * Real.pi * a)) ^ 2) := h1.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sinc (Real.pi * a))])
  rw [lambdaMax]
  linarith

lemma lambdaMin_le_lambdaMax (a : ℝ) : lambdaMin a ≤ lambdaMax a := by
  rw [lambdaMin, lambdaMax]
  linarith [Real.sqrt_nonneg ((1 - Real.sinc (2 * Real.pi * a)) ^ 2 + 16 * Real.sinc (Real.pi * a) ^ 2)]

lemma lambda2_le_lambdaMax (a : ℝ) : lambda2 a ≤ lambdaMax a := by
  have hs₂ := Real.abs_sinc_le_one (2 * Real.pi * a)
  rw [lambda2]
  linarith [lambdaMax_ge_half a, (abs_le.mp hs₂).1]

lemma lambdaMax_eq_half_of_sinc_zero (a : ℝ) (h : Real.sinc (Real.pi * a) = 0) : lambdaMax a = 1 / 2 := by
  have hs₂ := Real.abs_sinc_le_one (2 * Real.pi * a)
  rw [lambdaMax, h]
  have hz : 16 * (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hz, add_zero, ← sq_abs, Real.sqrt_sq (abs_nonneg _), abs_of_nonneg (by linarith [(abs_le.mp hs₂).2])]
  ring

/-- **Largest eigenvalue (`c004`)**: if `f ≢ 0` is integrable and `T f = λ f`, then `λ ≤ λ₊`. -/
theorem rxOp_eigenvalue_le_lambdaMax (a : ℝ) (f : ℝ → ℝ) (hf : Integrable f uni)
    (f_ne : ∃ x₀, f x₀ ≠ 0) (lam : ℝ) (he : ∀ x, rxOp a f x = lam * f x) : lam ≤ lambdaMax a := by
  obtain ⟨x₀, hx₀⟩ := f_ne
  have hform : ∀ x, lam * f x = (∫ y, f y ∂uni) / 2 +
      (Real.cos (a * x) * ∫ y, Real.cos (a * y) * f y ∂uni +
        Real.sin (a * x) * ∫ y, Real.sin (a * y) * f y ∂uni) / 2 := by
    intro x
    calc lam * f x = rxOp a f x := (he x).symm
      _ = _ := rxOp_apply a f hf x
  by_cases hlam : lam = 0
  · subst lam
    linarith [lambdaMax_ge_half a]
  have hc0 : Continuous (fun y : ℝ => Real.cos (a * y)) := by fun_prop
  have hs0 : Continuous (fun y : ℝ => Real.sin (a * y)) := by fun_prop
  set A := ∫ y, f y ∂uni with hAdef
  set B := ∫ y, Real.cos (a * y) * f y ∂uni with hBdef
  set C := ∫ y, Real.sin (a * y) * f y ∂uni with hCdef
  have hA : lam * A = A / 2 + (B * Real.sinc (Real.pi * a) + C * 0) / 2 := by
    have h1 : lam * A = ∫ y, lam * f y ∂uni := by
      rw [hAdef]
      exact (integral_const_mul lam (fun y => f y)).symm
    rw [h1, funext hform]
    have hB : Integrable (fun y => Real.cos (a * y) * B) uni :=
      (integrable_uni (fun y => Real.cos (a * y)) hc0).mul_const B
    have hC : Integrable (fun y => Real.sin (a * y) * C) uni :=
      (integrable_uni (fun y => Real.sin (a * y)) hs0).mul_const C
    have hBC : Integrable (fun y => Real.cos (a * y) * B + Real.sin (a * y) * C) uni := hB.add hC
    rw [integral_add (integrable_const (A / 2)) (hBC.div_const 2), uni_const,
      integral_div 2 (fun y => Real.cos (a * y) * B + Real.sin (a * y) * C),
      integral_add hB hC, integral_mul_const, integral_mul_const, uni_cos, uni_sin]
    ring
  have hB : lam * B = A * (Real.sinc (Real.pi * a) / 2) +
      B * ((1 + Real.sinc (2 * Real.pi * a)) / 2 / 2) + C * (0 / 2) := by
    have h1 : lam * B = ∫ y, lam * (Real.cos (a * y) * f y) ∂uni := by
      rw [hBdef]
      exact (integral_const_mul lam (fun y => Real.cos (a * y) * f y)).symm
    rw [h1]
    simp_rw [show ∀ y, lam * (Real.cos (a * y) * f y) = Real.cos (a * y) * (lam * f y) from fun y => by ring]
    simp_rw [hform]
    simp_rw [show ∀ y, Real.cos (a * y) * (A / 2 + (Real.cos (a * y) * B + Real.sin (a * y) * C) / 2) =
      A * (Real.cos (a * y) / 2) + B * (Real.cos (a * y) ^ 2 / 2) +
      C * (Real.cos (a * y) * Real.sin (a * y) / 2) from fun y => by ring]
    have hi1 : Integrable (fun y => A * (Real.cos (a * y) / 2)) uni :=
      (integrable_uni (fun y => Real.cos (a * y) / 2) (by fun_prop)).const_mul A
    have hi2 : Integrable (fun y => B * (Real.cos (a * y) ^ 2 / 2)) uni :=
      (integrable_uni (fun y => Real.cos (a * y) ^ 2 / 2) (by fun_prop)).const_mul B
    have hi3 : Integrable (fun y => C * (Real.cos (a * y) * Real.sin (a * y) / 2)) uni :=
      (integrable_uni (fun y => Real.cos (a * y) * Real.sin (a * y) / 2) (by fun_prop)).const_mul C
    have hi12 : Integrable (fun y =>
        A * (Real.cos (a * y) / 2) + B * (Real.cos (a * y) ^ 2 / 2)) uni := hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul A (fun y => Real.cos (a * y) / 2),
      integral_const_mul B (fun y => Real.cos (a * y) ^ 2 / 2),
      integral_const_mul C (fun y => Real.cos (a * y) * Real.sin (a * y) / 2),
      integral_div 2 (fun y => Real.cos (a * y)), integral_div 2 (fun y => Real.cos (a * y) ^ 2),
      integral_div 2 (fun y => Real.cos (a * y) * Real.sin (a * y)),
      uni_cos, uni_cos_sq, uni_cos_mul_sin]
  have hC : lam * C = A * (0 / 2) + B * (0 / 2) +
      C * ((1 - Real.sinc (2 * Real.pi * a)) / 2 / 2) := by
    have h1 : lam * C = ∫ y, lam * (Real.sin (a * y) * f y) ∂uni := by
      rw [hCdef]
      exact (integral_const_mul lam (fun y => Real.sin (a * y) * f y)).symm
    rw [h1]
    simp_rw [show ∀ y, lam * (Real.sin (a * y) * f y) = Real.sin (a * y) * (lam * f y) from fun y => by ring]
    simp_rw [hform]
    simp_rw [show ∀ y, Real.sin (a * y) * (A / 2 + (Real.cos (a * y) * B + Real.sin (a * y) * C) / 2) =
      A * (Real.sin (a * y) / 2) + B * (Real.sin (a * y) * Real.cos (a * y) / 2) +
      C * (Real.sin (a * y) ^ 2 / 2) from fun y => by ring]
    have hi1 : Integrable (fun y => A * (Real.sin (a * y) / 2)) uni :=
      (integrable_uni (fun y => Real.sin (a * y) / 2) (by fun_prop)).const_mul A
    have hi2 : Integrable (fun y => B * (Real.sin (a * y) * Real.cos (a * y) / 2)) uni :=
      (integrable_uni (fun y => Real.sin (a * y) * Real.cos (a * y) / 2) (by fun_prop)).const_mul B
    have hi3 : Integrable (fun y => C * (Real.sin (a * y) ^ 2 / 2)) uni :=
      (integrable_uni (fun y => Real.sin (a * y) ^ 2 / 2) (by fun_prop)).const_mul C
    have hi12 : Integrable (fun y =>
        A * (Real.sin (a * y) / 2) + B * (Real.sin (a * y) * Real.cos (a * y) / 2)) uni := hi1.add hi2
    rw [integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul A (fun y => Real.sin (a * y) / 2),
      integral_const_mul B (fun y => Real.sin (a * y) * Real.cos (a * y) / 2),
      integral_const_mul C (fun y => Real.sin (a * y) ^ 2 / 2),
      integral_div 2 (fun y => Real.sin (a * y)),
      integral_div 2 (fun y => Real.sin (a * y) * Real.cos (a * y)),
      integral_div 2 (fun y => Real.sin (a * y) ^ 2),
      uni_sin, uni_sin_mul_cos, uni_sin_sq]
  have e1 : (lam - 1 / 2) * A = Real.sinc (Real.pi * a) / 2 * B := by nlinarith [hA]
  have e2 : (lam - (1 + Real.sinc (2 * Real.pi * a)) / 4) * B = Real.sinc (Real.pi * a) / 2 * A := by
    nlinarith [hB]
  have e3 : (lam - (1 - Real.sinc (2 * Real.pi * a)) / 4) * C = 0 := by nlinarith [hC]
  have hABC : A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 := by
    rcases eq_or_ne A 0 with hA0 | hA0
    · rcases eq_or_ne B 0 with hB0 | hB0
      · rcases eq_or_ne C 0 with hC0 | hC0
        · exfalso
          have h0 := hform x₀
          rw [hA0, hB0, hC0] at h0
          simp only [zero_div, mul_zero, add_zero] at h0
          rcases mul_eq_zero.mp h0 with h | h
          · exact hlam h
          · exact hx₀ h
        · exact Or.inr (Or.inr hC0)
      · exact Or.inr (Or.inl hB0)
    · exact Or.inl hA0
  have hC_ne : A = 0 → B = 0 → C ≠ 0 := by
    intro hA0 hB0
    rcases hABC with h | h | h
    · exact absurd hA0 h
    · exact absurd hB0 h
    · exact h
  have key : A ≠ 0 → B ≠ 0 →
      (lam - 1 / 2) * (lam - (1 + Real.sinc (2 * Real.pi * a)) / 4) = Real.sinc (Real.pi * a) ^ 2 / 4 := by
    intro hA0 hB0
    have p1 := congrArg (fun t : ℝ => t * ((lam - (1 + Real.sinc (2 * Real.pi * a)) / 4) * B)) e1
    have p2 := congrArg (fun t : ℝ => t * (Real.sinc (Real.pi * a) / 2 * B)) e2
    apply mul_right_cancel₀ (mul_ne_zero hA0 hB0)
    nlinarith [p1, p2]
  have hquad : (lam - 1 / 2) * (lam - (1 + Real.sinc (2 * Real.pi * a)) / 4) = Real.sinc (Real.pi * a) ^ 2 / 4 →
      lam = lambdaMax a ∨ lam = lambdaMin a := by
    intro h
    have hr := Real.sq_sqrt (show 0 ≤ (1 - Real.sinc (2 * Real.pi * a)) ^ 2 +
      16 * Real.sinc (Real.pi * a) ^ 2 by positivity)
    have hs : (lam - (3 / 8 + Real.sinc (2 * Real.pi * a) / 8)) ^ 2 =
        (Real.sqrt ((1 - Real.sinc (2 * Real.pi * a)) ^ 2 + 16 * Real.sinc (Real.pi * a) ^ 2) / 8) ^ 2 := by
      nlinarith [h, hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h' | h'
    · left
      rw [lambdaMax]
      linarith
    · right
      rw [lambdaMin]
      linarith
  have hlam2 : lam = (1 - Real.sinc (2 * Real.pi * a)) / 4 → lam ≤ lambdaMax a := by
    intro h
    rw [h]
    exact lambda2_le_lambdaMax a
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [hA0, mul_zero] at e1
    by_cases hs₁ : Real.sinc (Real.pi * a) = 0
    · have hhalf : lambdaMax a = 1 / 2 := lambdaMax_eq_half_of_sinc_zero a hs₁
      rw [hs₁] at e2
      simp only [zero_div, zero_mul] at e2
      rcases mul_eq_zero.mp e2 with h | h
      · rw [sub_eq_zero.mp h]
        have hs₂ := Real.abs_sinc_le_one (2 * Real.pi * a)
        rw [hhalf]
        linarith [(abs_le.mp hs₂).2]
      · exact hlam2 (sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right (hC_ne hA0 h)))
    · have hB0 : B = 0 := by
        rcases mul_eq_zero.mp e1.symm with h | h
        · exact absurd (show Real.sinc (Real.pi * a) = 0 by simpa using h) hs₁
        · exact h
      exact hlam2 (sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right (hC_ne hA0 hB0)))
  · rcases eq_or_ne B 0 with hB0 | hB0
    · rw [hB0, mul_zero] at e2
      have hs₁ : Real.sinc (Real.pi * a) = 0 := by
        rcases mul_eq_zero.mp e2.symm with h | h
        · exact show Real.sinc (Real.pi * a) = 0 by simpa using h
        · exact absurd h hA0
      rw [hs₁] at e1
      simp only [zero_div, zero_mul] at e1
      have hlamh : lam = 1 / 2 := sub_eq_zero.mp ((mul_eq_zero.mp e1).resolve_right hA0)
      rw [hlamh, lambdaMax_eq_half_of_sinc_zero a hs₁]
    · rcases hquad (key hA0 hB0) with h | h
      · rw [h]
      · rw [h]
        exact lambdaMin_le_lambdaMax a

lemma continuous_lambdaMax : Continuous lambdaMax := by
  unfold lambdaMax; fun_prop

lemma lambdaMax_zero : lambdaMax 0 = 1 := by
  simp only [lambdaMax, mul_zero, Real.sinc_zero]
  have h16 : (1 - (1 : ℝ)) ^ 2 + 16 * (1 : ℝ) ^ 2 = (4 : ℝ) ^ 2 := by norm_num
  rw [h16, Real.sqrt_sq (by norm_num)]
  ring

/-- `λ₊ → 1` as `a → 0` (Eq. (14), single-qubit factor). -/
theorem lambdaMax_tendsto_small : Tendsto lambdaMax (𝓝 0) (𝓝 1) := by
  have h := continuous_lambdaMax.tendsto (0 : ℝ)
  rwa [lambdaMax_zero] at h

/-- `λ₊ → 1/2` as `a → ∞` (Eq. (14), single-qubit factor). -/
theorem lambdaMax_tendsto_large : Tendsto lambdaMax atTop (𝓝 (1 / 2)) := by
  have h1 : Tendsto (fun a : ℝ => Real.sinc (Real.pi * a) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_sinc_mul_atTop Real.pi Real.pi_pos).pow 2
  have hd : Tendsto (fun a : ℝ => (1 - Real.sinc (2 * Real.pi * a)) ^ 2 +
      16 * Real.sinc (Real.pi * a) ^ 2) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_sinc_mul_atTop (2 * Real.pi) (by positivity))).pow 2
    simpa using h.add (tendsto_const_nhds.mul h1)
  have hs : Tendsto (fun a : ℝ => Real.sqrt ((1 - Real.sinc (2 * Real.pi * a)) ^ 2 +
      16 * Real.sinc (Real.pi * a) ^ 2)) atTop (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hd
    simpa [Real.sqrt_one, Function.comp_def] using h
  have hs2 : Tendsto (fun a : ℝ => Real.sinc (2 * Real.pi * a)) atTop (𝓝 0) :=
    tendsto_sinc_mul_atTop _ (by positivity)
  have h := ((tendsto_const_nhds (x := (3 / 8 : ℝ))).add (hs2.div_const 8)).add (hs.div_const 8)
  unfold lambdaMax
  convert h using 1
  congr 1
  norm_num

/-- `η_max = λ₊ⁿ` (Eq. (14)) tends to `1` as `a → 0` and to `(1/2)ⁿ` as `a → ∞`, for the
single-qubit factor raised to the `n`-th power. -/
theorem lambdaMax_pow_tendsto (n : ℕ) :
    Tendsto (fun a => lambdaMax a ^ n) (𝓝 0) (𝓝 1) ∧
    Tendsto (fun a => lambdaMax a ^ n) atTop (𝓝 ((1 / 2) ^ n)) := by
  constructor
  · simpa using lambdaMax_tendsto_small.pow n
  · exact lambdaMax_tendsto_large.pow n

/-! ## Section 8: The `R_x` circuit picture behind Eq. (10) -/

/-- Single-qubit `R_x(θ)` rotation matrix. -/
noncomputable def rxMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then Real.cos (θ / 2) else -Real.sin (θ / 2))
    else (if j = 0 then Real.sin (θ / 2) else Real.cos (θ / 2))

/-- `R_x(θ) R_x(φ) = R_x(θ + φ)`. -/
lemma rxMat_mul (θ psi : ℝ) : rxMat θ * rxMat psi = rxMat (θ + psi) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j
  · show Real.cos (θ / 2) * Real.cos (psi / 2) + -Real.sin (θ / 2) * Real.sin (psi / 2) =
      Real.cos ((θ + psi) / 2)
    rw [show (θ + psi) / 2 = θ / 2 + psi / 2 from by ring, Real.cos_add]
    ring
  · show Real.cos (θ / 2) * -Real.sin (psi / 2) + -Real.sin (θ / 2) * Real.cos (psi / 2) =
      -Real.sin ((θ + psi) / 2)
    rw [show (θ + psi) / 2 = θ / 2 + psi / 2 from by ring, Real.sin_add]
    ring
  · show Real.sin (θ / 2) * Real.cos (psi / 2) + Real.cos (θ / 2) * Real.sin (psi / 2) =
      Real.sin ((θ + psi) / 2)
    rw [show (θ + psi) / 2 = θ / 2 + psi / 2 from by ring, Real.sin_add]
  · show Real.sin (θ / 2) * -Real.sin (psi / 2) + Real.cos (θ / 2) * Real.cos (psi / 2) =
      Real.cos ((θ + psi) / 2)
    rw [show (θ + psi) / 2 = θ / 2 + psi / 2 from by ring, Real.cos_add]
    ring

/-- `L` layers of `R_x(x)` equal one `R_x(L x)`. -/
lemma rxMat_pow (L : ℕ) (x : ℝ) : rxMat x ^ L = rxMat ((L : ℝ) * x) := by
  induction L with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rxMat]
  | succ L ih =>
    rw [pow_succ, ih, rxMat_mul]
    congr 1
    push_cast
    ring

/-- State `|ψ(θ)⟩ = R_x(θ)|0⟩ = (cos(θ/2), sin(θ/2))`. -/
noncomputable def rxState (θ : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then Real.cos (θ / 2) else Real.sin (θ / 2)

/-- `|ψ(θ)⟩` is the first column of `R_x(θ)`, i.e. `R_x(θ)|0⟩`. -/
lemma rxState_apply_zero (θ : ℝ) (i : Fin 2) : rxMat θ i 0 = rxState θ i := by
  fin_cases i <;> simp [rxMat, rxState]

/-- Fidelity kernel of two `R_x` states: `⟨ψ(θ)|ψ(φ)⟩ = cos((θ-φ)/2)`, so the per-coordinate
fidelity kernel is `cos²((θ-φ)/2)`. -/
lemma rxState_inner (θ psi : ℝ) : ∑ i, rxState θ i * rxState psi i = Real.cos ((θ - psi) / 2) := by
  rw [Fin.sum_univ_two]
  simp [rxState, ← Real.cos_sub, sub_div]

/-- **Circuit derivation of Eq. (10)**: `L` layers of bandwidth-`c` encoding give the state
`|ψ(L c x)⟩`, whose overlap has squared modulus `cos²(L c (x - x')/2) = rxKernel (L c) (x - x')`. -/
theorem rxState_fidelity_eq_rxKernel (L c x x' : ℝ) :
    (∑ i, rxState (L * (c * x)) i * rxState (L * (c * x')) i) ^ 2 = rxKernel (L * c) (x - x') := by
  rw [rxState_inner, rxKernel, show L * (c * x) - L * (c * x') = (L * c) * (x - x') by ring]

/-- The fidelity kernel `cos²(a δ/2)` is a multiple of `R_x`: `|⟨ψ(θ)|ψ(φ)⟩|²` with `θ - φ = a δ`. -/
lemma rxState_fidelity_abs (θ psi : ℝ) :
    (∑ i, rxState θ i * rxState psi i) ^ 2 = rxKernel 1 (θ - psi) := by
  rw [rxState_inner, rxKernel, one_mul]

end QatlibQuantumMachineLearning.Papers.BandQKSim25
