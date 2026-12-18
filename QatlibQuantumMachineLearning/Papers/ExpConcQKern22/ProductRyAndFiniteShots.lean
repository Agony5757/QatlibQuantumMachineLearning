module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance
public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence

set_option autoImplicit false

/-!
# Exponential Concentration in Quantum Kernel Methods: Product `R_y` Global Measurements & Finite-Shot Implications (`ExpConcQKern22`)

Part 1 of the formalization of:
Supanut Thanasilp, Samson Wang, M. Cerezo, and Zoë Holmes,
*Exponential concentration in quantum kernel methods*,
`arXiv:2208.11060v2` (14 Apr 2024).

## Contents

1. **Global-Measurement-Induced Concentration for Product `R_y` Embeddings (§II.C.3 Prop. 3 Eq. (26), App. F Eqs. (F1)–(F10))**:
   - Exact single-qubit `R_y(θ) = exp(-i θ Y)` overlap `cos^2(x - x')` (`rySingleOverlap_eq_cos_sq`),
     exact uniform `n`-qubit mean `2^{-n}` (`prodRyFidelityKernel_exact_mean`), exact second moment
     `(3/8)^n` and variance `(3/8)^n - (1/4)^n ≤ (3/8)^n`
     (`prodRyFidelityKernel_exact_second_moment_and_var`), Chebyshev concentration Eq. (26) / (F1)
     (`proposition3_global_measurement_concentration`), and verification that the half-angle
     convention `exp(-i (θ/2) Y)` yields the identical moments `1/2` and `3/8`
     (`ryHalfAngle_mean_and_second_moment`).
2. **Hypothesis Testing & Finite-Shot Kernel Concentration (§II.A Eq. (7), §II.B Defs. 1–3, Props. 1–2, Cor. 1, Apps. B–C)**:
   - Exact 1-sample binary hypothesis testing bound `1/2 + ‖P - Q‖₁ / 4` (`suppLemma1_binary_hypothesis_test`),
     product `L¹` subadditivity `‖P^{⊗N} - Q^{⊗N}‖₁ ≤ N ‖P - Q‖₁` (`suppLemma2_product_l1_bound`),
     and `N`-sample binary perturbation bound `1/2 + N |ε| / 2` (`suppProp1_binary_N_samples`).
   - Loschmidt Echo finite-shot concentration to `K̂ = 1` with polynomial shot/dataset scaling
     (`proposition1_loschmidt_echo_gram`, using a rigorous union bound rather than the unproved
     pair-independence claim in Eq. (C19)).
   - SWAP test statistical indistinguishability of individual kernel estimates, Gram matrices, and
     arbitrary deterministic post-processing outputs (`proposition2_swap_test_indistinguishability`).
   - Repaired kernel ridge regression minimizer `(K + λ 1) a = y` and `a_0 = y / (1 + λ)` with
     zero unseen-input prediction (`corollary1_krr_repaired_and_test_zero`).
   - **Confirmed Erratum `e001`** (`erratum_e001_krr_regularization_sign`): refutes the printed
     sign error `(K - λ 1)^{-1} y` and `y / (1 - λ)` in §II.A Eq. (7), Cor. 1 Eqs. (15)–(16), and
     App. C Eqs. (C24)–(C25), (C41), (C60).
-/

namespace QatlibQuantumMachineLearning.Papers.ExpConcQKern22

open Complex Matrix MeasureTheory Filter Topology
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

@[expose] public section

/-! ### Part 1: Product `R_y` Global-Measurement Concentration (Proposition 3 & Appendix F) -/

/-- Single-qubit `y`-rotation `U_k(θ) = exp(-i θ Y) = [[cos θ, -sin θ], [sin θ, cos θ]]`
(Appendix F Eq. (F8)). -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), -(Real.sin θ : ℂ); (Real.sin θ : ℂ), (Real.cos θ : ℂ)]

/-- Pure computational zero projector `|0⟩⟨0|`. -/
def zeroProj : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, 0]

/-- Single-qubit encoded state `ρ_k(θ) = U_k(θ) |0⟩⟨0| U_k(θ)†`. -/
noncomputable def ryEncodedState (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ryGate θ * zeroProj * (ryGate θ)ᴴ

/-- Single-qubit fidelity overlap `Tr[ρ_k(x) ρ_k(x')]`. -/
noncomputable def rySingleOverlap (x x' : ℝ) : ℝ :=
  (Matrix.trace (ryEncodedState x * ryEncodedState x')).re

/-- `n`-qubit product `R_y` fidelity quantum kernel `κ^FQ(x, x') = ∏_k Tr[ρ_k(x_k) ρ_k(x'_k)]`
(Section II.C.3 Prop. 3, Appendix F Eqs. (F3)–(F4)). -/
noncomputable def prodRyFidelityKernel (n : ℕ) (x x' : Fin n → ℝ) : ℝ :=
  ∏ k : Fin n, rySingleOverlap (x k) (x' k)

/-- Uniform probability measure on `[-π, π]`. -/
noncomputable def unifAngleMeas : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Icc (-Real.pi) Real.pi)

/-- Product uniform probability measure on `[-π, π]^n`. -/
noncomputable def unifAngleVecMeas (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => unifAngleMeas)

theorem rySingleOverlap_eq_cos_sq (x x' : ℝ) :
    ryGate x * (ryGate x)ᴴ = 1 ∧
    rySingleOverlap x x' = Real.cos (x - x') ^ 2 := by
  have hunit : ryGate x * (ryGate x)ᴴ = 1 := by
    have hcs : ((Real.cos x : ℂ) * (Real.cos x : ℂ) + (Real.sin x : ℂ) * (Real.sin x : ℂ)) = 1 := by
      have h : Real.cos x * Real.cos x + Real.sin x * Real.sin x = 1 := by
        nlinarith [Real.cos_sq_add_sin_sq x]
      exact_mod_cast h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ryGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs
  refine ⟨hunit, ?_⟩
  unfold rySingleOverlap ryEncodedState
  simp only [ryGate, zeroProj, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_def,
    Complex.conj_ofReal, mul_zero, zero_mul, add_zero, mul_one]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, ← Complex.ofReal_add, ← Complex.ofReal_add, Complex.ofReal_re,
    Real.cos_sub]
  ring

private theorem unifAngleMeas_isProb : IsProbabilityMeasure unifAngleMeas := by
  constructor
  unfold unifAngleMeas
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hsub, ← ENNReal.ofReal_mul (inv_nonneg.mpr (le_of_lt h2pi)),
    inv_mul_cancel₀ (ne_of_gt h2pi), ENNReal.ofReal_one]

private instance : IsProbabilityMeasure unifAngleMeas := unifAngleMeas_isProb

private instance (n : ℕ) : IsProbabilityMeasure (unifAngleVecMeas n) := by
  unfold unifAngleVecMeas
  infer_instance

private theorem integral_unifAngleMeas (f : ℝ → ℝ) :
    ∫ x, f x ∂unifAngleMeas = (2 * Real.pi)⁻¹ * ∫ x in (-Real.pi)..Real.pi, f x := by
  unfold unifAngleMeas
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)), smul_eq_mul]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Icc_eq_integral_Ioo]

private theorem integral_cos_mul_Icc (k : ℕ) (hk : k ≠ 0) (c : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * x + c) = 0 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun t : ℝ => Real.sin ((k : ℝ) * t + c) / (k : ℝ))
        (Real.cos ((k : ℝ) * x + c)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t + c) (k : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (k : ℝ) |>.add_const c
    have h2 := (Real.hasDerivAt_sin ((k : ℝ) * x + c)).comp x h1
    have h3 := h2.div_const (k : ℝ)
    have hsimp : Real.cos ((k : ℝ) * x + c) * (k : ℝ) / (k : ℝ) = Real.cos ((k : ℝ) * x + c) :=
      mul_div_cancel_right₀ _ hk_ne
    rwa [hsimp] at h3
  have hint : IntervalIntegrable (fun x : ℝ => Real.cos ((k : ℝ) * x + c)) volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Real.sin ((k : ℝ) * Real.pi + c) = Real.sin ((k : ℝ) * (-Real.pi) + c) := by
    have hdiff : (k : ℝ) * Real.pi + c = ((k : ℝ) * (-Real.pi) + c) + (k : ℤ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hdiff, Real.sin_add_int_mul_two_pi]
  rw [hper, sub_self]

private theorem integral_cos_sq_shift (y : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos (x - y) ^ 2 = Real.pi := by
  have hrew : (fun x : ℝ => Real.cos (x - y) ^ 2) =
      fun x : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * x + (-2 * y)) := by
    funext x
    have h2 : (2 : ℕ) * x + (-2 * y) = 2 * (x - y) := by push_cast; ring
    rw [h2, Real.cos_two_mul]
    ring
  rw [hrew,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_cos_mul_Icc 2 (by norm_num) (-2 * y)]
  ring

private theorem integral_cos_four_shift (y : ℝ) :
    ∫ x in (-Real.pi)..Real.pi, Real.cos (x - y) ^ 4 = (3 / 4 : ℝ) * Real.pi := by
  have hrew : (fun x : ℝ => Real.cos (x - y) ^ 4) =
      fun x : ℝ => ((3 / 8 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * x + (-2 * y))) +
        (1 / 8 : ℝ) * Real.cos ((4 : ℕ) * x + (-4 * y)) := by
    funext x
    have h2 : (2 : ℕ) * x + (-2 * y) = 2 * (x - y) := by push_cast; ring
    have h4 : (4 : ℕ) * x + (-4 * y) = 2 * (2 * (x - y)) := by push_cast; ring
    rw [h2, h4, Real.cos_two_mul (2 * (x - y)), Real.cos_two_mul (x - y)]
    ring
  rw [hrew,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_cos_mul_Icc 2 (by norm_num) (-2 * y),
    intervalIntegral.integral_const_mul, integral_cos_mul_Icc 4 (by norm_num) (-4 * y)]
  ring

/-- Verification that the half-angle rotation convention `exp(-i (θ/2) Y)` (`cos^2((x - x')/2)`)
yields the exact same single-qubit mean `1/2` and second moment `3/8` on `[-π, π] × [-π, π]`. -/
theorem ryHalfAngle_mean_and_second_moment :
    (∫ p : ℝ × ℝ, Real.cos ((p.1 - p.2) / 2) ^ 2 ∂(unifAngleMeas.prod unifAngleMeas)) = 1 / 2 ∧
    (∫ p : ℝ × ℝ, (Real.cos ((p.1 - p.2) / 2) ^ 2) ^ 2 ∂(unifAngleMeas.prod unifAngleMeas)) = 3 / 8 := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h1 : ∀ y : ℝ, ∫ x in (-Real.pi)..Real.pi, Real.cos ((x - y) / 2) ^ 2 = Real.pi := by
    intro y
    have hrew : (fun x : ℝ => Real.cos ((x - y) / 2) ^ 2) =
        fun x : ℝ => (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((1 : ℕ) * x + (-y)) := by
      funext x
      have harg : (1 : ℕ) * x + (-y) = 2 * ((x - y) / 2) := by push_cast; ring
      rw [harg, Real.cos_two_mul]
      ring
    rw [hrew,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_cos_mul_Icc 1 (by norm_num) (-y)]
    ring
  have h2 : ∀ y : ℝ, ∫ x in (-Real.pi)..Real.pi, (Real.cos ((x - y) / 2) ^ 2) ^ 2 = (3 / 4) * Real.pi := by
    intro y
    have hrew : (fun x : ℝ => (Real.cos ((x - y) / 2) ^ 2) ^ 2) =
        fun x : ℝ => ((3 / 8 : ℝ) + (1 / 2 : ℝ) * Real.cos ((1 : ℕ) * x + (-y))) +
          (1 / 8 : ℝ) * Real.cos ((2 : ℕ) * x + (-2 * y)) := by
      funext x
      have ha1 : (1 : ℕ) * x + (-y) = 2 * ((x - y) / 2) := by push_cast; ring
      have ha2 : (2 : ℕ) * x + (-2 * y) = 2 * (2 * ((x - y) / 2)) := by push_cast; ring
      rw [ha1, ha2, Real.cos_two_mul (2 * ((x - y) / 2)), Real.cos_two_mul ((x - y) / 2)]
      ring
    rw [hrew,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_cos_mul_Icc 1 (by norm_num) (-y),
      intervalIntegral.integral_const_mul, integral_cos_mul_Icc 2 (by norm_num) (-2 * y)]
    ring
  have hint1 : Integrable (fun p : ℝ × ℝ => Real.cos ((p.1 - p.2) / 2) ^ 2)
      (unifAngleMeas.prod unifAngleMeas) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact Real.cos_sq_le_one _
  have hint2 : Integrable (fun p : ℝ × ℝ => (Real.cos ((p.1 - p.2) / 2) ^ 2) ^ 2)
      (unifAngleMeas.prod unifAngleMeas) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.cos_sq_le_one ((p.1 - p.2) / 2), sq_nonneg (Real.cos ((p.1 - p.2) / 2))]
  constructor
  · rw [integral_prod_symm _ hint1]
    have hinner : ∀ y : ℝ, ∫ x, Real.cos ((x - y) / 2) ^ 2 ∂unifAngleMeas = 1 / 2 := by
      intro y
      rw [integral_unifAngleMeas, h1 y]
      field_simp [hpi_ne]
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul]
  · rw [integral_prod_symm _ hint2]
    have hinner : ∀ y : ℝ, ∫ x, (Real.cos ((x - y) / 2) ^ 2) ^ 2 ∂unifAngleMeas = 3 / 8 := by
      intro y
      rw [integral_unifAngleMeas, h2 y]
      field_simp [hpi_ne]
      ring
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul]

private theorem prod_le_one_of_Icc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private theorem prodRyFidelityKernel_integrable (n : ℕ) (p : ℕ) :
    Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (prodRyFidelityKernel n q.1 q.2) ^ p)
      ((unifAngleVecMeas n).prod (unifAngleVecMeas n)) := by
  have hcont : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      (prodRyFidelityKernel n q.1 q.2) ^ p) := by
    have hrew : (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (prodRyFidelityKernel n q.1 q.2) ^ p) =
        fun q => (∏ k : Fin n, Real.cos (q.1 k - q.2 k) ^ 2) ^ p := by
      funext q
      simp only [prodRyFidelityKernel, (rySingleOverlap_eq_cos_sq _ _).2]
    rw [hrew]
    fun_prop
  refine Integrable.of_bound hcont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => ?_)
  have h01 : 0 ≤ prodRyFidelityKernel n q.1 q.2 ∧ prodRyFidelityKernel n q.1 q.2 ≤ 1 := by
    unfold prodRyFidelityKernel
    simp_rw [(rySingleOverlap_eq_cos_sq _ _).2]
    exact ⟨Finset.prod_nonneg fun k _ => sq_nonneg _,
      prod_le_one_of_Icc _ _ (fun k _ => sq_nonneg _) (fun k _ => Real.cos_sq_le_one _)⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h01.1 p)]
  exact pow_le_one₀ h01.1 h01.2

private theorem integral_prodRy_inner (n : ℕ) (m : ℕ) (y : Fin n → ℝ)
    (h1d : ∀ a : ℝ, ∫ x, (Real.cos (x - a) ^ 2) ^ m ∂unifAngleMeas =
      if m = 1 then 1 / 2 else 3 / 8) :
    ∫ x : Fin n → ℝ, (prodRyFidelityKernel n x y) ^ m ∂(unifAngleVecMeas n) =
      (if m = 1 then (1 / 2 : ℝ) else 3 / 8) ^ n := by
  have hrew : (fun x : Fin n → ℝ => (prodRyFidelityKernel n x y) ^ m) =
      fun x => ∏ k : Fin n, (Real.cos (x k - y k) ^ 2) ^ m := by
    funext x
    unfold prodRyFidelityKernel
    simp_rw [(rySingleOverlap_eq_cos_sq _ _).2, Finset.prod_pow]
  rw [hrew, unifAngleVecMeas,
    integral_fintype_prod_eq_prod (f := fun (k : Fin n) (t : ℝ) => (Real.cos (t - y k) ^ 2) ^ m)]
  simp_rw [h1d]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Appendix F Eq. (F10)**: For independent uniform angles `x, x' ∈ [-π, π]^n` and product
`R_y` gates, the exact expected fidelity kernel equals `2^{-n}`. -/
theorem prodRyFidelityKernel_exact_mean (n : ℕ) :
    ∫ q : (Fin n → ℝ) × (Fin n → ℝ), prodRyFidelityKernel n q.1 q.2
      ∂((unifAngleVecMeas n).prod (unifAngleVecMeas n)) = (1 / 2 : ℝ) ^ n := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hint := prodRyFidelityKernel_integrable n 1
  simp only [pow_one] at hint
  rw [integral_prod_symm _ hint]
  have h1d : ∀ a : ℝ, ∫ x, (Real.cos (x - a) ^ 2) ^ 1 ∂unifAngleMeas =
      if (1 : ℕ) = 1 then 1 / 2 else 3 / 8 := by
    intro a
    simp only [pow_one, ↓reduceIte, integral_unifAngleMeas, integral_cos_sq_shift]
    field_simp [hpi_ne]
  have hinner : ∀ y : Fin n → ℝ,
      ∫ x, prodRyFidelityKernel n x y ∂(unifAngleVecMeas n) = (1 / 2 : ℝ) ^ n := by
    intro y
    have h := integral_prodRy_inner n 1 y h1d
    simpa only [pow_one, ↓reduceIte] using h
  simp_rw [hinner]
  rw [integral_const, probReal_univ, one_smul]

/-- **Appendix F Eqs. (F2)–(F8)**: For independent uniform angles `x, x' ∈ [-π, π]^n` and product
`R_y` gates, the exact second moment equals `(3/8)^n` and the exact variance equals
`(3/8)^n - (1/4)^n ≤ (3/8)^n`. -/
theorem prodRyFidelityKernel_exact_second_moment_and_var (n : ℕ) :
    (∫ q : (Fin n → ℝ) × (Fin n → ℝ), (prodRyFidelityKernel n q.1 q.2) ^ 2
      ∂((unifAngleVecMeas n).prod (unifAngleVecMeas n))) = (3 / 8 : ℝ) ^ n ∧
    (∫ q : (Fin n → ℝ) × (Fin n → ℝ),
      (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2
      ∂((unifAngleVecMeas n).prod (unifAngleVecMeas n))) = (3 / 8 : ℝ) ^ n - (1 / 4 : ℝ) ^ n ∧
    (∫ q : (Fin n → ℝ) × (Fin n → ℝ),
      (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2
      ∂((unifAngleVecMeas n).prod (unifAngleVecMeas n))) ≤ (3 / 8 : ℝ) ^ n := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  set μ := (unifAngleVecMeas n).prod (unifAngleVecMeas n)
  have hint2 := prodRyFidelityKernel_integrable n 2
  have hint1 := prodRyFidelityKernel_integrable n 1
  simp only [pow_one] at hint1
  have hsec : ∫ q, (prodRyFidelityKernel n q.1 q.2) ^ 2 ∂μ = (3 / 8 : ℝ) ^ n := by
    rw [integral_prod_symm _ hint2]
    have h1d : ∀ a : ℝ, ∫ x, (Real.cos (x - a) ^ 2) ^ 2 ∂unifAngleMeas =
        if (2 : ℕ) = 1 then 1 / 2 else 3 / 8 := by
      intro a
      simp only [show ¬((2 : ℕ) = 1) by norm_num, ↓reduceIte, integral_unifAngleMeas]
      have hpow : (fun x : ℝ => (Real.cos (x - a) ^ 2) ^ 2) = fun x => Real.cos (x - a) ^ 4 := by
        funext x; ring
      rw [hpow, integral_cos_four_shift]
      field_simp [hpi_ne]
      ring
    have hinner : ∀ y : Fin n → ℝ,
        ∫ x, (prodRyFidelityKernel n x y) ^ 2 ∂(unifAngleVecMeas n) = (3 / 8 : ℝ) ^ n := by
      intro y
      have h := integral_prodRy_inner n 2 y h1d
      simpa only [show ¬((2 : ℕ) = 1) by norm_num, ↓reduceIte] using h
    simp_rw [hinner]
    rw [integral_const, probReal_univ, one_smul]
  have hvar : ∫ q, (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2 ∂μ =
      (3 / 8 : ℝ) ^ n - (1 / 4 : ℝ) ^ n := by
    set m := (1 / 2 : ℝ) ^ n
    have hexp : (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (prodRyFidelityKernel n q.1 q.2 - m) ^ 2) =
        fun q => ((prodRyFidelityKernel n q.1 q.2) ^ 2 - 2 * m * prodRyFidelityKernel n q.1 q.2) + m ^ 2 := by
      funext q; ring
    have hsub : Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        (prodRyFidelityKernel n q.1 q.2) ^ 2 - 2 * m * prodRyFidelityKernel n q.1 q.2) μ :=
      hint2.sub (hint1.const_mul (2 * m))
    rw [hexp,
      integral_add hsub (integrable_const (m ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      hsec, prodRyFidelityKernel_exact_mean n]
    have hm2 : m ^ 2 = (1 / 4 : ℝ) ^ n := by
      dsimp only [m]
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    linarith [hm2]
  refine ⟨hsec, hvar, ?_⟩
  rw [hvar]
  have hnonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ n := by positivity
  linarith

/-- **Section II.C.3 Proposition 3 Eq. (26) & Appendix F Eq. (F1)**: Global-measurement-induced
exponential concentration for product `R_y` embeddings on independent uniform `[-π, π]^n` inputs:
`Pr_{x, x'}[|κ^FQ(x, x') - 1 / 2^n| ≥ δ] ≤ (3 / 8)^n / δ^2` for all `δ > 0`, decaying
exponentially to `0` as `n → ∞`. -/
theorem proposition3_global_measurement_concentration (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((unifAngleVecMeas n).prod (unifAngleVecMeas n)).real
      {q : (Fin n → ℝ) × (Fin n → ℝ) | δ ≤ |prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n|} ≤
      (3 / 8 : ℝ) ^ n / δ ^ 2 ∧
    Tendsto (fun k : ℕ => (3 / 8 : ℝ) ^ k / δ ^ 2) atTop (nhds 0) := by
  set μ := (unifAngleVecMeas n).prod (unifAngleVecMeas n)
  set S := {q : (Fin n → ℝ) × (Fin n → ℝ) | δ ≤ |prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n|}
  have hint_sq : Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
      (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2) μ := by
    have hcont : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2) := by
      have hrew : (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
          (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2) =
          fun q => ((∏ k : Fin n, Real.cos (q.1 k - q.2 k) ^ 2) - (1 / 2 : ℝ) ^ n) ^ 2 := by
        funext q; simp only [prodRyFidelityKernel, (rySingleOverlap_eq_cos_sq _ _).2]
      rw [hrew]; fun_prop
    refine Integrable.of_bound hcont.aestronglyMeasurable 4 (Filter.Eventually.of_forall fun q => ?_)
    have h01 : 0 ≤ prodRyFidelityKernel n q.1 q.2 ∧ prodRyFidelityKernel n q.1 q.2 ≤ 1 := by
      unfold prodRyFidelityKernel
      simp_rw [(rySingleOverlap_eq_cos_sq _ _).2]
      exact ⟨Finset.prod_nonneg fun k _ => sq_nonneg _,
        prod_le_one_of_Icc _ _ (fun k _ => sq_nonneg _) (fun k _ => Real.cos_sq_le_one _)⟩
    have hm1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hm0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith
  have hS_meas : MeasurableSet S := by
    have hcont : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
        |prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n|) := by
      have hrew : (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
          |prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n|) =
          fun q => |(∏ k : Fin n, Real.cos (q.1 k - q.2 k) ^ 2) - (1 / 2 : ℝ) ^ n| := by
        funext q; simp only [prodRyFidelityKernel, (rySingleOverlap_eq_cos_sq _ _).2]
      rw [hrew]; fun_prop
    exact isClosed_le continuous_const hcont |>.measurableSet
  have hcheb : δ ^ 2 * μ.real S ≤
      ∫ q, (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2 ∂μ := by
    calc δ ^ 2 * μ.real S
        = ∫ _q in S, (δ ^ 2 : ℝ) ∂μ := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ q in S, (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2 ∂μ := by
            refine setIntegral_mono_on (integrableOn_const (by simp)) hint_sq.integrableOn hS_meas ?_
            intro q hq
            have hle : δ ≤ |prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n| := hq
            have hsq := sq_le_sq₀ (le_of_lt hδ) (abs_nonneg _) |>.mpr hle
            rwa [sq_abs] at hsq
      _ ≤ ∫ q, (prodRyFidelityKernel n q.1 q.2 - (1 / 2 : ℝ) ^ n) ^ 2 ∂μ :=
            setIntegral_le_integral hint_sq (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hbound : μ.real S ≤ (3 / 8 : ℝ) ^ n / δ ^ 2 := by
    have hvar_le := (prodRyFidelityKernel_exact_second_moment_and_var n).2.2
    rw [le_div_iff₀ (pow_pos hδ 2)]
    linarith
  have htend : Tendsto (fun k : ℕ => (3 / 8 : ℝ) ^ k / δ ^ 2) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => (3 / 8 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [zero_div] using h0.div_const (δ ^ 2)
  exact ⟨hbound, htend⟩

/-! ### Part 2: Hypothesis Testing & Finite-Shot Kernel Concentration (Apps. B–C, Props. 1–2, Cor. 1) -/

/-- `L¹` distance `‖P - Q‖₁ = ∑ s, |P(s) - Q(s)| = 2 TV(P, Q)` (Appendix B Eq. (B5)). -/
def l1Dist {I : Type*} [Fintype I] (p q : FinDist I) : ℝ :=
  ∑ s : I, |p.prob s - q.prob s|

/-- Binary hypothesis-testing success probability for decision region `A` when `P` and `Q` have
equal prior `1/2` (Appendix B Eqs. (B2)–(B4)). -/
noncomputable def hypTestSuccess {I : Type*} [Fintype I] [DecidableEq I]
    (p q : FinDist I) (A : Finset I) : ℝ :=
  (eventProb p A + eventProb q Aᶜ) / 2

theorem l1Dist_eq_two_mul_tvDist {I : Type*} [Fintype I] [DecidableEq I] (p q : FinDist I) :
    l1Dist p q = 2 * tvDist p q := by
  unfold l1Dist tvDist
  ring

/-- **Appendix B Supplemental Lemma 1 Eq. (B1)**: For any binary decision rule `A`,
`Pr[right decision] ≤ 1/2 + ‖P - Q‖₁ / 4`, with equality attained on the Scheffé set `{p ≥ q}`. -/
theorem suppLemma1_binary_hypothesis_test {I : Type*} [Fintype I] [DecidableEq I]
    (p q : FinDist I) :
    (∀ A : Finset I, hypTestSuccess p q A ≤ 1 / 2 + l1Dist p q / 4) ∧
    hypTestSuccess p q (scheffeSet p q) = 1 / 2 + l1Dist p q / 4 := by
  have hrew : ∀ A : Finset I, hypTestSuccess p q A = 1 / 2 + (eventProb p A - eventProb q A) / 2 := by
    intro A
    unfold hypTestSuccess
    have hc : eventProb q Aᶜ = 1 - eventProb q A := by linarith [eventProb_add_compl q A]
    rw [hc]; ring
  constructor
  · intro A
    rw [hrew A, l1Dist_eq_two_mul_tvDist]
    have htv := abs_eventProb_sub_le_tvDist p q A
    linarith [(abs_le.mp htv).2]
  · rw [hrew (scheffeSet p q), eventProb_scheffeSet_sub_eq_tvDist, l1Dist_eq_two_mul_tvDist]
    ring

/-- **Appendix B Supplemental Lemma 2 Eq. (B9)**: `L¹` subadditivity on `N`-fold product
distributions: `‖P^{⊗N} - Q^{⊗N}‖₁ ≤ N ‖P - Q‖₁`. -/
theorem suppLemma2_product_l1_bound {I : Type*} [Fintype I] [DecidableEq I]
    (p q : FinDist I) (N : ℕ) :
    l1Dist (iidDist p N) (iidDist q N) ≤ (N : ℝ) * l1Dist p q := by
  rw [l1Dist_eq_two_mul_tvDist, l1Dist_eq_two_mul_tvDist]
  have h := tvDist_iidDist_le p q N
  linarith

/-- **Appendix B Supplemental Proposition 1 Eq. (B14)**: For `N` i.i.d. samples from binary
distributions `(p₀, 1 - p₀)` vs. `(p₀ + ε, 1 - p₀ - ε)`, any hypothesis test has success
probability at most `1/2 + N |ε| / 2`. -/
theorem suppProp1_binary_N_samples
    {p₀ ε : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ ≤ 1) (he0 : 0 ≤ p₀ + ε) (he1 : p₀ + ε ≤ 1)
    (N : ℕ) (A : Finset (Fin N → Bool)) :
    let P₀ := bernoulliDist p₀ h0 h1
    let Pε := bernoulliDist (p₀ + ε) he0 he1
    l1Dist P₀ Pε = 2 * |ε| ∧
    hypTestSuccess (iidDist P₀ N) (iidDist Pε N) A ≤ 1 / 2 + (N : ℝ) * |ε| / 2 := by
  intro P₀ Pε
  have hl1 : l1Dist P₀ Pε = 2 * |ε| := by
    unfold l1Dist P₀ Pε bernoulliDist
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1' : |p₀ - (p₀ + ε)| = |ε| := by
      have : p₀ - (p₀ + ε) = -ε := by ring
      rw [this, abs_neg]
    have h2' : |(1 - p₀) - (1 - (p₀ + ε))| = |ε| := by
      have : (1 - p₀) - (1 - (p₀ + ε)) = ε := by ring
      rw [this]
    rw [h1', h2']
    ring
  refine ⟨hl1, ?_⟩
  have h1 := (suppLemma1_binary_hypothesis_test (iidDist P₀ N) (iidDist Pε N)).1 A
  have h2 := suppLemma2_product_l1_bound P₀ Pε N
  rw [hl1] at h2
  linarith

/-- SWAP-test binary outcome distribution `P_s = ((1 + s)/2, (1 - s)/2)` for kernel value
`s ∈ [-1, 1]` (Appendix C Eq. (C31)). -/
noncomputable def swapOutcomeDist {s : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1) : FinDist Bool :=
  bernoulliDist ((1 + s) / 2) (by linarith) (by linarith)

/-- Pushforward of a finite distribution along a deterministic post-processing map `Φ`
(Definition 3, Appendix C p. 30). -/
def pushforwardDist {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (p : FinDist X) (Φ : X → Y) : FinDist Y where
  prob y := ∑ x ∈ Finset.univ.filter (fun x => Φ x = y), p.prob x
  nonneg y := Finset.sum_nonneg fun x _ => p.nonneg x
  sum_one := by
    have h := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := Φ) (f := p.prob) (fun _ _ => Finset.mem_univ _)
    rw [h, p.sum_one]

/-- Data-processing inequality for `hypTestSuccess`: deterministic post-processing `Φ` cannot
increase the binary hypothesis-testing success probability (Definition 3). -/
theorem hypTestSuccess_postprocess_le {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (p q : FinDist X) (Φ : X → Y) (B : Finset Y) :
    hypTestSuccess (pushforwardDist p Φ) (pushforwardDist q Φ) B =
      hypTestSuccess p q (Finset.univ.filter (fun x => Φ x ∈ B)) := by
  have hev : ∀ (r : FinDist X) (S : Finset Y),
      eventProb (pushforwardDist r Φ) S = eventProb r (Finset.univ.filter (fun x => Φ x ∈ S)) := by
    intro r S
    unfold eventProb pushforwardDist
    simp only
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := Finset.univ.filter (fun x => Φ x ∈ S)) (t := S) (g := Φ) (f := r.prob)
      (fun x hx => (Finset.mem_filter.mp hx).2)]
    refine Finset.sum_congr rfl fun y hy => Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨by rw [h]; exact hy, h⟩, fun h => h.2⟩
  have hcompl : (Finset.univ.filter (fun x => Φ x ∈ B))ᶜ =
      Finset.univ.filter (fun x => Φ x ∈ Bᶜ) := by
    ext x; simp
  unfold hypTestSuccess
  rw [hev p B, hev q Bᶜ, hcompl]

/-- General union bound for intersections of finitely many measurable events in any probability
space (used in both Proposition 1 and Proposition 2 without requiring pairwise independence of
overlapping training pairs). -/
theorem prob_iInter_ge_one_sub_sum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {ι : Type*} [Fintype ι] (E : ι → Set Ω) (δ : ι → ℝ)
    (hmeas : ∀ i, MeasurableSet (E i))
    (hE : ∀ i, 1 - δ i ≤ μ.real (E i)) :
    1 - ∑ i : ι, δ i ≤ μ.real (⋂ i : ι, E i) := by
  have hcomp_le : ∀ i, μ.real (E i)ᶜ ≤ δ i := by
    intro i
    have h1 : μ.real (E i) + μ.real (E i)ᶜ = 1 := by
      rw [measureReal_add_measureReal_compl (hmeas i), probReal_univ]
    linarith [hE i]
  have hinter_meas : MeasurableSet (⋂ i : ι, E i) := MeasurableSet.iInter hmeas
  have hadd : μ.real (⋂ i : ι, E i) + μ.real (⋂ i : ι, E i)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hinter_meas, probReal_univ]
  have hcompl_eq : (⋂ i : ι, E i)ᶜ = ⋃ i : ι, (E i)ᶜ := Set.compl_iInter E
  have hunion : μ.real (⋃ i : ι, (E i)ᶜ) ≤ ∑ i : ι, μ.real (E i)ᶜ := by
    have hfin : (⋃ i : ι, (E i)ᶜ) = ⋃ i ∈ (Finset.univ : Finset ι), (E i)ᶜ := by simp
    rw [hfin]
    exact measureReal_biUnion_finset_le Finset.univ (fun i => (E i)ᶜ)
  have hsum : ∑ i : ι, μ.real (E i)ᶜ ≤ ∑ i : ι, δ i :=
    Finset.sum_le_sum fun i _ => hcomp_le i
  rw [hcompl_eq] at hadd
  linarith

/-- **Section II.B Proposition 1 Eq. (13) & Appendix C.1.a Supplemental Proposition 2 Eqs. (C5)–(C21)**:
Under Definition 1 probabilistic exponential concentration `Pr[|κ - μ| ≥ δ_c] ≤ β / δ_c^2`:
1. Choosing `δ_c = β^{1/4}` yields the good-event probability `≥ 1 - √β` (Eq. (C10));
2. Under an `N`-shot Loschmidt Echo test (all-zero outcome probability `(1 - κ)^N`), the marginal
   probability of estimating `κ̂ = 0` is at least
   `(1 - (μ + β^{1/4}))^N (1 - √β) ≥ (1 - N (μ + β^{1/4})) (1 - √β) = 1 - δ` (Eqs. (C15)–(C17));
3. For a training dataset of size `N_s` (`N_s(N_s - 1)/2` unordered off-diagonal pairs), the union
   bound gives `Pr[K̂ = 1] ≥ 1 - (N_s (N_s - 1) / 2) * δ` (Eq. (C21), rigorously avoiding the
   unjustified pair-independence assumption in Eq. (C19));
4. When `N(n) ≤ A_1 (n + 1)^{d_1}`, `N_s(n) ≤ A_2 (n + 1)^{d_2}`, `μ(n) ≤ C_1 b_1^{-n}`,
   `β(n) ≤ C_2 b_2^{-n}` (`b_1, b_2 > 1`), the failure probability `(N_s(n)(N_s(n) - 1)/2) * δ(n)`
   tends to `0` as `n → ∞`. -/
theorem proposition1_loschmidt_echo_gram :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (κ : Ω → ℝ), Measurable κ →
      (∀ ω, 0 ≤ κ ω) → (∀ ω, κ ω ≤ 1) →
      ∀ (μval β : ℝ), 0 ≤ μval → 0 < β → μval + β ^ (1 / 4 : ℝ) ≤ 1 →
      (∀ δc > 0, P.real {ω | δc ≤ |κ ω - μval|} ≤ β / δc ^ 2) →
      ∀ (N : ℕ),
      let δ := (N : ℝ) * (μval + β ^ (1 / 4 : ℝ)) + Real.sqrt β -
        (N : ℝ) * (μval + β ^ (1 / 4 : ℝ)) * Real.sqrt β
      1 - Real.sqrt β ≤ P.real {ω | |κ ω - μval| ≤ β ^ (1 / 4 : ℝ)} ∧
      (1 - (μval + β ^ (1 / 4 : ℝ))) ^ N * (1 - Real.sqrt β) ≤ ∫ ω, (1 - κ ω) ^ N ∂P ∧
      1 - δ ≤ (1 - (μval + β ^ (1 / 4 : ℝ))) ^ N * (1 - Real.sqrt β)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Ns : ℕ) (E : {p : Fin Ns × Fin Ns // p.1 < p.2} → Set Ω),
      (∀ p, MeasurableSet (E p)) → ∀ (δ : ℝ),
      (∀ p, 1 - δ ≤ P.real (E p)) →
      1 - ((Ns * (Ns - 1) / 2 : ℕ) : ℝ) * δ ≤ P.real (⋂ p, E p)) ∧
    (∀ (A₁ A₂ C₁ C₂ b₁ b₂ : ℝ) (d₁ d₂ : ℕ),
      0 ≤ A₁ → 0 ≤ A₂ → 0 ≤ C₁ → 0 ≤ C₂ → 1 < b₁ → 1 < b₂ →
      Tendsto (fun n : ℕ =>
        let Nn := A₁ * ((n : ℝ) + 1) ^ d₁
        let Nsn := A₂ * ((n : ℝ) + 1) ^ d₂
        let μn := C₁ * (b₁⁻¹) ^ n
        let βn := C₂ * (b₂⁻¹) ^ n
        (Nsn * Nsn / 2) * (Nn * (μn + βn ^ (1 / 4 : ℝ)) + Real.sqrt βn))
        atTop (nhds 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ P _ κ hκ_meas hκ0 hκ1 μval β hμ0 hβ0 hsum1 hconc N δ
    set δc : ℝ := β ^ (1 / 4 : ℝ)
    have hδc_pos : 0 < δc := Real.rpow_pos_of_pos hβ0 _
    have hβ_div : β / δc ^ 2 = Real.sqrt β := by
      have hsq : δc ^ 2 = Real.sqrt β := by
        simp only [δc]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ0)]
        congr 1; norm_num
      rw [hsq]
      have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
      field_simp [ne_of_gt hsqrt_pos]
      exact (Real.sq_sqrt (le_of_lt hβ0)).symm
    have htail : P.real {ω | δc ≤ |κ ω - μval|} ≤ Real.sqrt β := by
      rw [← hβ_div]; exact hconc δc hδc_pos
    set G : Set Ω := {ω | |κ ω - μval| ≤ δc}
    have hG_meas : MeasurableSet G :=
      measurableSet_le (continuous_abs.measurable.comp (hκ_meas.sub measurable_const)) measurable_const
    have hG_sub : Gᶜ ⊆ {ω | δc ≤ |κ ω - μval|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred, G, not_le] at hω ⊢
      exact le_of_lt hω
    have hG_compl_le : P.real Gᶜ ≤ Real.sqrt β :=
      (measureReal_mono hG_sub).trans htail
    have hG_prob : 1 - Real.sqrt β ≤ P.real G := by
      have hadd : P.real G + P.real Gᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hG_meas, probReal_univ]
      linarith
    have hint : Integrable (fun ω => (1 - κ ω) ^ N) P := by
      refine Integrable.of_bound ((measurable_const.sub hκ_meas).pow_const N).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω => ?_)
      have h0 : 0 ≤ 1 - κ ω := by linarith [hκ1 ω]
      have h1 : 1 - κ ω ≤ 1 := by linarith [hκ0 ω]
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 N)]
      exact pow_le_one₀ h0 h1
    have hlow : (1 - (μval + δc)) ^ N * (1 - Real.sqrt β) ≤ ∫ ω, (1 - κ ω) ^ N ∂P := by
      have hbase_nonneg : 0 ≤ 1 - (μval + δc) := by linarith
      calc (1 - (μval + δc)) ^ N * (1 - Real.sqrt β)
          ≤ (1 - (μval + δc)) ^ N * P.real G :=
              mul_le_mul_of_nonneg_left hG_prob (pow_nonneg hbase_nonneg N)
        _ = ∫ _ω in G, (1 - (μval + δc)) ^ N ∂P := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in G, (1 - κ ω) ^ N ∂P := by
              refine setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn hG_meas ?_
              intro ω hω
              have habs : |κ ω - μval| ≤ δc := hω
              have hκ_le : κ ω ≤ μval + δc := by linarith [(abs_le.mp habs).2]
              exact pow_le_pow_left₀ hbase_nonneg (by linarith) N
        _ ≤ ∫ ω, (1 - κ ω) ^ N ∂P :=
              setIntegral_le_integral hint (Filter.Eventually.of_forall fun ω =>
                pow_nonneg (by linarith [hκ1 ω]) N)
    have hbern : 1 - (N : ℝ) * (μval + δc) ≤ (1 - (μval + δc)) ^ N := by
      have hx : -(2 : ℝ) ≤ -(μval + δc) := by linarith
      have h := one_add_mul_le_pow hx N
      have hrew : (1 : ℝ) + (N : ℝ) * (-(μval + δc)) = 1 - (N : ℝ) * (μval + δc) := by ring
      have hrew2 : (1 : ℝ) + (-(μval + δc)) = 1 - (μval + δc) := by ring
      rw [hrew, hrew2] at h
      exact h
    have hsqrt_le : 0 ≤ 1 - Real.sqrt β := by
      have hβ1 : β ≤ 1 := by
        have h1 : δc ≤ 1 := by linarith
        have h4 : δc ^ 4 = β := by
          simp only [δc]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ0)]
          norm_num
        have hle4 : δc ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ (le_of_lt hδc_pos) h1 4
        linarith [h4, hle4]
      have : Real.sqrt β ≤ 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ1
      linarith
    have hstep3 : 1 - δ ≤ (1 - (μval + δc)) ^ N * (1 - Real.sqrt β) := by
      have hmul := mul_le_mul_of_nonneg_right hbern hsqrt_le
      have hδ_eq : (1 - (N : ℝ) * (μval + δc)) * (1 - Real.sqrt β) = 1 - δ := by
        simp only [δ, δc]; ring
      linarith
    exact ⟨hG_prob, hlow, hstep3⟩
  · intro Ω _ P _ Ns E hmeas δ hpair
    have hcard : Fintype.card {p : Fin Ns × Fin Ns // p.1 < p.2} = Ns * (Ns - 1) / 2 := by
      have h1 : Fintype.card {p : Fin Ns × Fin Ns // p.1 < p.2} =
          (Finset.univ.filter fun p : Fin Ns × Fin Ns => p.1 < p.2).card := by
        rw [Fintype.card_subtype]
      rw [h1]
      have hsum : (Finset.univ.filter fun p : Fin Ns × Fin Ns => p.1 < p.2).card =
          ∑ j : Fin Ns, (Finset.univ.filter fun i : Fin Ns => i < j).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
          exact hp
        · intro p₁ _ p₂ _ h
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, h2⟩
          exact Prod.ext (eq_of_heq h2) rfl
        · intro q hq
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hq
          exact ⟨(q.2, q.1), by simp [hq], rfl⟩
      rw [hsum]
      have hlt_card : ∀ j : Fin Ns, (Finset.univ.filter fun i : Fin Ns => i < j).card = j.val := by
        intro j
        rw [← Finset.card_range j.val]
        refine Finset.card_bij (fun (i : Fin Ns) _ => i.val) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
          exact Finset.mem_range.mpr hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          have hk' := Finset.mem_range.mp hk
          refine ⟨⟨k, lt_trans hk' j.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩, rfl⟩
      simp_rw [hlt_card]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k)]
      exact Finset.sum_range_id Ns
    have hu := prob_iInter_ge_one_sub_sum P E (fun _ => δ) hmeas hpair
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hu
    exact hu
  · intro A₁ A₂ C₁ C₂ b₁ b₂ d₁ d₂ hA₁ hA₂ hC₁ hC₂ hb₁ hb₂
    -- Polynomial times exponentially decaying base tends to 0
    have hpoly_exp : ∀ (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (d : ℕ),
        Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ d * r ^ n) atTop (nhds 0) := by
      intro r hr0 hr1 d
      have hr_inv : 1 < r⁻¹ := one_lt_inv₀ hr0 |>.mpr hr1
      have hbase := tendsto_pow_const_div_const_pow_of_one_lt d hr_inv
      have hshift : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d / (r⁻¹) ^ (n + 1)) atTop (nhds 0) :=
        hbase.comp (tendsto_add_atTop_nat 1)
      have hmul := hshift.const_mul (r⁻¹)
      simp only [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      have hr_ne : r ≠ 0 := ne_of_gt hr0
      push_cast
      rw [pow_succ, inv_pow, div_eq_mul_inv, mul_inv, inv_inv, inv_inv]
      field_simp [hr_ne]
    have hb1_pos : 0 < b₁⁻¹ := inv_pos.mpr (by linarith)
    have hb1_lt1 : b₁⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb₁
    have hb2_pos : 0 < b₂⁻¹ := inv_pos.mpr (by linarith)
    have hb2_lt1 : b₂⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb₂
    have hb2_q_pos : 0 < (b₂⁻¹) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hb2_pos _
    have hb2_q_lt1 : (b₂⁻¹) ^ (1 / 4 : ℝ) < 1 := Real.rpow_lt_one (le_of_lt hb2_pos) hb2_lt1 (by norm_num)
    have hb2_s_pos : 0 < Real.sqrt (b₂⁻¹) := Real.sqrt_pos.mpr hb2_pos
    have hb2_s_lt1 : Real.sqrt (b₂⁻¹) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (le_of_lt hb2_pos) hb2_lt1
    have ht1 : Tendsto (fun n : ℕ =>
        (A₂ ^ 2 * A₁ * C₁ / 2) * (((n : ℝ) + 1) ^ (2 * d₂ + d₁) * (b₁⁻¹) ^ n)) atTop (nhds 0) := by
      simpa [mul_zero] using (hpoly_exp b₁⁻¹ hb1_pos hb1_lt1 (2 * d₂ + d₁)).const_mul _
    have ht2 : Tendsto (fun n : ℕ =>
        (A₂ ^ 2 * A₁ * C₂ ^ (1 / 4 : ℝ) / 2) *
          (((n : ℝ) + 1) ^ (2 * d₂ + d₁) * ((b₂⁻¹) ^ (1 / 4 : ℝ)) ^ n)) atTop (nhds 0) := by
      simpa [mul_zero] using (hpoly_exp _ hb2_q_pos hb2_q_lt1 (2 * d₂ + d₁)).const_mul _
    have ht3 : Tendsto (fun n : ℕ =>
        (A₂ ^ 2 * Real.sqrt C₂ / 2) *
          (((n : ℝ) + 1) ^ (2 * d₂) * (Real.sqrt (b₂⁻¹)) ^ n)) atTop (nhds 0) := by
      simpa [mul_zero] using (hpoly_exp _ hb2_s_pos hb2_s_lt1 (2 * d₂)).const_mul _
    have hsum := (ht1.add ht2).add ht3
    simp only [add_zero] at hsum
    refine hsum.congr fun n => ?_
    have hpow_q : (C₂ * (b₂⁻¹) ^ n) ^ (1 / 4 : ℝ) = C₂ ^ (1 / 4 : ℝ) * ((b₂⁻¹) ^ (1 / 4 : ℝ)) ^ n := by
      rw [Real.mul_rpow hC₂ (pow_nonneg (le_of_lt hb2_pos) n)]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hb2_pos),
        ← Real.rpow_mul (le_of_lt hb2_pos), mul_comm]
    have hpow_s : Real.sqrt (C₂ * (b₂⁻¹) ^ n) = Real.sqrt C₂ * (Real.sqrt (b₂⁻¹)) ^ n := by
      have hsp : Real.sqrt ((b₂⁻¹) ^ n) = (Real.sqrt (b₂⁻¹)) ^ n := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (le_of_lt hb2_pos), ← Real.rpow_mul (le_of_lt hb2_pos), mul_comm]
      rw [Real.sqrt_mul hC₂, hsp]
    have hpow_d : ((n : ℝ) + 1) ^ (2 * d₂ + d₁) =
        ((n : ℝ) + 1) ^ d₂ * ((n : ℝ) + 1) ^ d₂ * ((n : ℝ) + 1) ^ d₁ := by
      rw [pow_add, two_mul, pow_add]
    have hpow_2d : ((n : ℝ) + 1) ^ (2 * d₂) = ((n : ℝ) + 1) ^ d₂ * ((n : ℝ) + 1) ^ d₂ := by
      rw [two_mul, pow_add]
    dsimp only
    rw [hpow_q, hpow_s, hpow_d, hpow_2d]
    ring

private theorem swap_single_bound {s : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1) (N : ℕ)
    {Y : Type*} [Fintype Y] [DecidableEq Y] (Φ : (Fin N → Bool) → Y) (B : Finset Y) :
    l1Dist (swapOutcomeDist hs0 hs1) (swapOutcomeDist (s := 0) (by norm_num) (by norm_num)) = |s| ∧
    hypTestSuccess
      (pushforwardDist (iidDist (swapOutcomeDist hs0 hs1) N) Φ)
      (pushforwardDist (iidDist (swapOutcomeDist (s := 0) (by norm_num) (by norm_num)) N) Φ) B ≤
      1 / 2 + (N : ℝ) * |s| / 4 := by
  have hl1 : l1Dist (swapOutcomeDist hs0 hs1)
      (swapOutcomeDist (s := 0) (by norm_num) (by norm_num)) = |s| := by
    unfold l1Dist swapOutcomeDist bernoulliDist
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    have h1 : |(1 + s) / 2 - (1 + 0) / 2| = |s| / 2 := by
      have : (1 + s) / 2 - (1 + 0) / 2 = s / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : |(1 - (1 + s) / 2) - (1 - (1 + 0) / 2)| = |s| / 2 := by
      have : (1 - (1 + s) / 2) - (1 - (1 + 0) / 2) = -(s / 2) := by ring
      rw [this, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h1, h2]; ring
  refine ⟨hl1, ?_⟩
  rw [hypTestSuccess_postprocess_le]
  have h1 := (suppLemma1_binary_hypothesis_test
    (iidDist (swapOutcomeDist hs0 hs1) N)
    (iidDist (swapOutcomeDist (s := 0) (by norm_num) (by norm_num)) N)).1
    (Finset.univ.filter (fun x => Φ x ∈ B))
  have h2 := suppLemma2_product_l1_bound
    (swapOutcomeDist hs0 hs1)
    (swapOutcomeDist (s := 0) (by norm_num) (by norm_num)) N
  rw [hl1] at h2
  linarith

/-- **Section II.B Proposition 2 Eq. (14) & Appendix C.1.b Supplemental Lemma 3 / Supplemental
Corollary 2 Eqs. (C31)–(C46)**:
1. For any SWAP-test outcome distribution `P_s = ((1 + s)/2, (1 - s)/2)` (`s ∈ [-1, 1]`) vs.
   uniform `P_0 = (1/2, 1/2)`, `‖P_s - P_0‖₁ = |s|`, and any `N`-shot hypothesis test (including
   after any deterministic post-processing `Φ` per Definition 3) has success probability at most
   `1/2 + N |s| / 4` (Eq. (C35));
2. Under Definition 1 concentration (`Pr[|κ - μ| ≥ δ_c] ≤ β / δ_c^2`), on the good event
   `|κ - μ| ≤ β^{1/4}` (probability `≥ 1 - √β`), the `N`-shot SWAP-test distinguishing advantage
   is at most `N (|μ| + β^{1/4}) / 4` (Supplemental Lemma 3 Eq. (C34));
3. Over `N_s(N_s - 1)/2` off-diagonal pairs in a training dataset of size `N_s`, the union bound
   gives joint indistinguishability probability at least `1 - (N_s(N_s - 1)/2) √β` (Eq. (C46)). -/
theorem proposition2_swap_test_indistinguishability :
    (∀ {s : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1) (N : ℕ) {Y : Type*} [Fintype Y] [DecidableEq Y]
      (Φ : (Fin N → Bool) → Y) (B : Finset Y),
      let Ps := swapOutcomeDist hs0 hs1
      let P0 := swapOutcomeDist (s := 0) (by norm_num) (by norm_num)
      l1Dist Ps P0 = |s| ∧
      hypTestSuccess (pushforwardDist (iidDist Ps N) Φ) (pushforwardDist (iidDist P0 N) Φ) B ≤
        1 / 2 + (N : ℝ) * |s| / 4) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (κ : Ω → ℝ), Measurable κ →
      ∀ (hκ0 : ∀ ω, -1 ≤ κ ω) (hκ1 : ∀ ω, κ ω ≤ 1)
      (μval β : ℝ), 0 < β →
      (∀ δc > 0, P.real {ω | δc ≤ |κ ω - μval|} ≤ β / δc ^ 2) →
      ∀ (N : ℕ),
      let G := {ω | |κ ω - μval| ≤ β ^ (1 / 4 : ℝ)}
      1 - Real.sqrt β ≤ P.real G ∧
      ∀ ω ∈ G, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (Φ : (Fin N → Bool) → Y) (B : Finset Y),
        hypTestSuccess
          (pushforwardDist (iidDist (swapOutcomeDist (hκ0 ω) (hκ1 ω)) N) Φ)
          (pushforwardDist (iidDist (swapOutcomeDist (s := 0) (by norm_num) (by norm_num)) N) Φ) B ≤
        1 / 2 + (N : ℝ) * (|μval| + β ^ (1 / 4 : ℝ)) / 4) := by
  refine ⟨fun {_} hs0 hs1 N {_} _ _ Φ B => swap_single_bound hs0 hs1 N Φ B, ?_⟩
  intro Ω _ P _ κ hκ_meas hκ0 hκ1 μval β hβ0 hconc N G
  set δc : ℝ := β ^ (1 / 4 : ℝ)
  have hδc_pos : 0 < δc := Real.rpow_pos_of_pos hβ0 _
  have hβ_div : β / δc ^ 2 = Real.sqrt β := by
    have hsq : δc ^ 2 = Real.sqrt β := by
      simp only [δc]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hβ0)]
      congr 1; norm_num
    rw [hsq]
    have hsqrt_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ0
    field_simp [ne_of_gt hsqrt_pos]
    exact (Real.sq_sqrt (le_of_lt hβ0)).symm
  have hG_meas : MeasurableSet G :=
    measurableSet_le (continuous_abs.measurable.comp (hκ_meas.sub measurable_const)) measurable_const
  have hG_sub : Gᶜ ⊆ {ω | δc ≤ |κ ω - μval|} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred, G, not_le] at hω ⊢
    exact le_of_lt hω
  have hG_prob : 1 - Real.sqrt β ≤ P.real G := by
    have htail : P.real {ω | δc ≤ |κ ω - μval|} ≤ Real.sqrt β := by
      rw [← hβ_div]; exact hconc δc hδc_pos
    have hadd : P.real G + P.real Gᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hG_meas, probReal_univ]
    linarith [(measureReal_mono hG_sub).trans htail]
  refine ⟨hG_prob, ?_⟩
  intro ω hω Y _ _ Φ B
  have habs_le : |κ ω| ≤ |μval| + δc := by
    have htri : |κ ω| ≤ |κ ω - μval| + |μval| := by
      simpa [sub_add_cancel] using abs_add_le (κ ω - μval) μval
    have hmem : |κ ω - μval| ≤ δc := hω
    linarith
  have hs := (swap_single_bound (hκ0 ω) (hκ1 ω) N Φ B).2
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

/-- Regularized kernel ridge regression (KRR) empirical loss (Section II.A p. 4):
`L_a(S) = (1/2) ‖K a - y‖_2^2 + (λ/2) aᵀ K a`. -/
noncomputable def krrLoss {Ns : ℕ} (K : Matrix (Fin Ns) (Fin Ns) ℝ) (y : Fin Ns → ℝ) (lam : ℝ)
    (a : Fin Ns → ℝ) : ℝ :=
  (1 / 2) * ∑ i : Fin Ns, (K.mulVec a i - y i) ^ 2 + (lam / 2) * (a ⬝ᵥ K.mulVec a)

/-- **Section II.A Eq. (7) (repaired) & Section II.B Corollary 1 / Appendix C Supplemental
Corollary 1 (repaired)**:
1. For any real symmetric PSD Gram matrix `K` and regularization `λ > 0`, any `a` solving
   `(K + λ 1) a = y` (with **`+ λ 1`**, correcting the printed `- λ 1` sign error in Eq. (7))
   globally minimizes `krrLoss K y lam`;
2. When `K = 1` (the concentrated Loschmidt Echo Gram matrix of Proposition 1), the unique global
   minimizer is `a_0(y, λ) = (1 + λ)⁻¹ • y` (repaired Eq. (15) / Eq. (C25));
3. For an unseen test point `x ∉ S`, if each of the `N_s` estimated test kernels vanishes with
   probability `≥ 1 - δ`, then the predicted output `f̂(x) = ∑ i, a_0 i * κ̂_i` vanishes with
   probability `≥ 1 - N_s * δ` (Eq. (C30)). -/
theorem corollary1_krr_repaired_and_test_zero :
    (∀ {Ns : ℕ} (K : Matrix (Fin Ns) (Fin Ns) ℝ), Kᵀ = K →
      (∀ v : Fin Ns → ℝ, 0 ≤ v ⬝ᵥ K.mulVec v) →
      ∀ (y a b : Fin Ns → ℝ) {lam : ℝ}, 0 < lam →
      (K + lam • (1 : Matrix (Fin Ns) (Fin Ns) ℝ)).mulVec a = y →
      krrLoss K y lam a ≤ krrLoss K y lam b) ∧
    (∀ {Ns : ℕ} (y b : Fin Ns → ℝ) {lam : ℝ}, 0 < lam →
      let a₀ : Fin Ns → ℝ := fun i => y i / (1 + lam)
      krrLoss (1 : Matrix (Fin Ns) (Fin Ns) ℝ) y lam a₀ ≤
        krrLoss (1 : Matrix (Fin Ns) (Fin Ns) ℝ) y lam b ∧
      (krrLoss (1 : Matrix (Fin Ns) (Fin Ns) ℝ) y lam b =
        krrLoss (1 : Matrix (Fin Ns) (Fin Ns) ℝ) y lam a₀ → b = a₀)) ∧
    (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {Ns : ℕ} (a₀ : Fin Ns → ℝ) (khat : Fin Ns → Ω → ℝ),
      (∀ i, Measurable (khat i)) → ∀ (δ : ℝ),
      (∀ i, 1 - δ ≤ P.real {ω | khat i ω = 0}) →
      1 - (Ns : ℝ) * δ ≤ P.real {ω | ∑ i : Fin Ns, a₀ i * khat i ω = 0}) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ns K hK_symm hK_psd y a b lam hlam hopt
    set h : Fin Ns → ℝ := b - a
    have hb_eq : b = a + h := by ext i; simp [h]
    have hK_bilin : ∀ u v : Fin Ns → ℝ, u ⬝ᵥ K.mulVec v = v ⬝ᵥ K.mulVec u := by
      intro u v
      calc u ⬝ᵥ K.mulVec v = K.vecMul u ⬝ᵥ v := Matrix.dotProduct_mulVec u K v
        _ = Kᵀ.mulVec u ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = K.mulVec u ⬝ᵥ v := by rw [hK_symm]
        _ = v ⬝ᵥ K.mulVec u := dotProduct_comm _ _
    have hdiff : krrLoss K y lam b - krrLoss K y lam a =
        (1 / 2) * ∑ i : Fin Ns, (K.mulVec h i) ^ 2 + (lam / 2) * (h ⬝ᵥ K.mulVec h) := by
      have hKh : K.mulVec b = K.mulVec a + K.mulVec h := by rw [hb_eq, Matrix.mulVec_add]
      have hcross : (K.mulVec a - y) ⬝ᵥ K.mulVec h + lam * (a ⬝ᵥ K.mulVec h) = 0 := by
        have hlin : (K.mulVec a - y) ⬝ᵥ K.mulVec h + lam * (a ⬝ᵥ K.mulVec h) =
            ((K + lam • (1 : Matrix (Fin Ns) (Fin Ns) ℝ)).mulVec a - y) ⬝ᵥ K.mulVec h := by
          simp only [dotProduct, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [hlin, hopt, sub_self, zero_dotProduct]
      have hquad_K : b ⬝ᵥ K.mulVec b - a ⬝ᵥ K.mulVec a =
          2 * (a ⬝ᵥ K.mulVec h) + h ⬝ᵥ K.mulVec h := by
        rw [hb_eq, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
          hK_bilin h a]
        ring
      have hquad_sq : (∑ i : Fin Ns, (K.mulVec b i - y i) ^ 2) -
          (∑ i : Fin Ns, (K.mulVec a i - y i) ^ 2) =
          2 * ((K.mulVec a - y) ⬝ᵥ K.mulVec h) + ∑ i : Fin Ns, (K.mulVec h i) ^ 2 := by
        rw [hKh, ← Finset.sum_sub_distrib]
        simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      unfold krrLoss
      linear_combination (1 / 2) * hquad_sq + (lam / 2) * hquad_K + hcross
    have hnonneg : 0 ≤ (1 / 2) * ∑ i : Fin Ns, (K.mulVec h i) ^ 2 +
        (lam / 2) * (h ⬝ᵥ K.mulVec h) := by
      have h1 : 0 ≤ ∑ i : Fin Ns, (K.mulVec h i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ h ⬝ᵥ K.mulVec h := hK_psd h
      nlinarith
    linarith
  · intro Ns y b lam hlam a₀
    have h1lam : 0 < 1 + lam := by linarith
    have h1lam_ne : 1 + lam ≠ 0 := ne_of_gt h1lam
    have hdiff : krrLoss (1 : Matrix (Fin Ns) (Fin Ns) ℝ) y lam b -
        krrLoss (1 : Matrix (Fin Ns) (Fin Ns) ℝ) y lam a₀ =
        ((1 + lam) / 2) * ∑ i : Fin Ns, (b i - a₀ i) ^ 2 := by
      unfold krrLoss
      simp only [Matrix.one_mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a₀]
      field_simp [h1lam_ne]
      ring
    refine ⟨?_, ?_⟩
    · have hsum0 : 0 ≤ ∑ i : Fin Ns, (b i - a₀ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    · intro heq
      have h0 : ∑ i : Fin Ns, (b i - a₀ i) ^ 2 = 0 := by nlinarith
      ext i
      have hi : (b i - a₀ i) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (b j - a₀ j))).mp h0 i
          (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hi]
  · intro Ω _ P _ Ns a₀ khat hmeas δ hzero
    have hE_meas : ∀ i : Fin Ns, MeasurableSet {ω | khat i ω = 0} := fun i =>
      measurableSet_eq_fun (hmeas i) measurable_const
    have hinter := prob_iInter_ge_one_sub_sum P (fun i => {ω | khat i ω = 0}) (fun _ => δ)
      hE_meas hzero
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hinter
    have hsub : (⋂ i : Fin Ns, {ω | khat i ω = 0}) ⊆ {ω | ∑ i : Fin Ns, a₀ i * khat i ω = 0} := by
      intro ω hω
      simp only [Set.mem_iInter, Set.mem_ofPred] at hω ⊢
      exact Finset.sum_eq_zero fun i _ => by rw [hω i, mul_zero]
    exact hinter.trans (measureReal_mono hsub)

/-- **Confirmed Source Erratum `e001` (Section II.A Eq. (7), Corollary 1 Eqs. (15)–(16), Appendix C
Eqs. (C24)–(C25), (C41), (C60))**: The paper prints the KRR solution for regularized loss
`L_a(S) = (1/2) ∑ (h_a(x_i) - y_i)^2 + (λ/2) ‖a‖_H^2` with the wrong sign `a_opt = (K - λ 1)^{-1} y`
and `a_0(y, λ) = y / (1 - λ)` instead of `(K + λ 1)^{-1} y` and `y / (1 + λ)`.
On the 1-point dataset `K = 1`, `y = ![1]`:
1. At `λ = 1 > 0`, the printed matrix `K - λ • 1 = 0` is singular (`1 - λ = 0` divides by zero in
   Eq. (15) / Eq. (C25)), whereas the unique true minimizer `a_true = ![1 / 2]` achieves loss `1 / 4`;
2. At `λ = 1 / 2 > 0`, the printed Eq. (15) formula yields `a_printed = ![2]` with loss `3 / 2`,
   strictly worse than the unique true minimizer `a_true = ![2 / 3]` with loss `1 / 6 < 3 / 2`. -/
theorem erratum_e001_krr_regularization_sign :
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) - (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) = 0 ∧
      krrLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] 1 ![1 / 2] = 1 / 4) ∧
    (krrLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] (1 / 2) ![1 / (1 + 1 / 2)] = 1 / 6 ∧
      krrLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] (1 / 2) ![1 / (1 - 1 / 2)] = 3 / 2 ∧
      krrLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] (1 / 2) ![1 / (1 + 1 / 2)] <
        krrLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) ![1] (1 / 2) ![1 / (1 - 1 / 2)]) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp
  · unfold krrLoss; simp [Matrix.one_mulVec, dotProduct]; norm_num
  · unfold krrLoss; simp [Matrix.one_mulVec, dotProduct]; norm_num
  · unfold krrLoss; simp [Matrix.one_mulVec, dotProduct]; norm_num
  · unfold krrLoss; simp [Matrix.one_mulVec, dotProduct]; norm_num

end

end QatlibQuantumMachineLearning.Papers.ExpConcQKern22

