module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.LocalPauliSymmetry
public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.StabilizerTrainingQueries
import QatlibQuantumMachineLearning.Concepts.PauliOverlap.Parseval

/-! Mean-square prediction error in the Pauli feature basis. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open QatlibQuantumMachineLearning.Concepts.PauliOverlap (sum_sq_pauli_overlaps)
open MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- The prediction of a list of real Pauli coefficients on a quantum
state, including truncations represented by zero coefficients. -/
noncomputable def pauliPrediction (coefficient : (Fin n → Fin 4) → ℝ) (ρ : MState (Reg n)) : ℝ :=
  ∑ p, coefficient p * pauliStateFeature p ρ

variable [MeasurableSpace (MState (Reg n))]

/-- For a locally Pauli-invariant distribution, the prediction error
decomposes into a diagonal sum of squared coefficient errors, each
weighted by its feature second moment. -/
theorem pauli_prediction_mean_square (μ : Measure (MState (Reg n))) [IsProbabilityMeasure μ]
    (hInvariant : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) μ μ)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) μ)
    (coefficient predicted : (Fin n → Fin 4) → ℝ) :
    (∫ ρ, (pauliPrediction coefficient ρ - pauliPrediction predicted ρ)^2 ∂μ) =
      ∑ p, (coefficient p - predicted p)^2 * (∫ ρ, (pauliStateFeature p ρ)^2 ∂μ) := by
  let delta p := coefficient p - predicted p
  have hExpansion (ρ : MState (Reg n)) :
      (pauliPrediction coefficient ρ - pauliPrediction predicted ρ)^2 =
        ∑ p, ∑ q, (delta p * delta q) * (pauliStateFeature p ρ * pauliStateFeature q ρ) := by
    simp only [pauliPrediction, ← Finset.sum_sub_distrib, ← sub_mul, pow_two, delta]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    ring
  have hBound (p : Fin n → Fin 4) (ρ : MState (Reg n)) : |pauliStateFeature p ρ| ≤ 1 :=
    observable_expectation_abs_le_one (pauliObservable p) ρ pauli_observable_opNorm_le
  have hProd (p q : Fin n → Fin 4) :
      Integrable (fun ρ => pauliStateFeature p ρ * pauliStateFeature q ρ) μ := by
    apply Integrable.of_mem_Icc (-1 : ℝ) 1 ((hMeas p).mul (hMeas q))
    apply ae_of_all
    intro ρ
    apply abs_le.mp
    change |pauliStateFeature p ρ * pauliStateFeature q ρ| ≤ 1
    rw [abs_mul]
    simpa using mul_le_mul (hBound p ρ) (hBound q ρ) (abs_nonneg _) zero_le_one
  have hTerm (p q : Fin n → Fin 4) :
      Integrable (fun ρ => (delta p * delta q) * (pauliStateFeature p ρ * pauliStateFeature q ρ)) μ :=
    (hProd p q).const_mul _
  simp_rw [hExpansion]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hTerm p q))]
  apply Finset.sum_congr rfl
  intro p _
  rw [integral_finsetSum _ (fun q _ => hTerm p q), Finset.sum_eq_single p]
  · simp only [integral_const_mul, pow_two, delta]
  · intro q _ hpq
    rw [integral_const_mul, pauli_cross_moment_eq_zero μ hInvariant p q hpq.symm (hMeas p) (hMeas q),
      mul_zero]
  · simp

/-- The weight of a Pauli word counts its nonidentity positions. -/
def pauliWeight (p : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun i => p i ≠ 0).card

omit [MeasurableSpace (MState (Reg n))] in
/-- Pauli Parseval and the purity bound limit the squared features on a
normalized state by its register dimension. -/
theorem sum_pauli_feature_squares_le (ρ : MState (Reg n)) :
    (∑ p, (pauliStateFeature p ρ)^2) ≤ (2 : ℝ)^n := by
  have hPurity : (ρ.m * ρ.m).trace.re ≤ 1 := by
    have h := Prob.coe_le_one (p := ρ.purity)
    change (ρ.m * ρ.m).trace.re ≤ 1 at h
    exact h
  simp only [pauliStateFeature, HermitianMat.inner_eq_re_trace]
  change (∑ p, ((pauliWord p * ρ.m).trace.re)^2) ≤ _
  rw [sum_sq_pauli_overlaps ρ.m ρ.M.H]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hPurity (by positivity : 0 ≤ (2 : ℝ)^n)

/-- Given the Clifford diagonal moment bound, errors of low-degree
coefficients and omitted high-degree coefficients contribute separately
to the mean-square prediction bound. -/
theorem pauli_truncated_prediction_mean_square_le (μ : Measure (MState (Reg n)))
    [IsProbabilityMeasure μ]
    (hInvariant : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) μ μ)
    (hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) μ)
    (hMoment : ∀ p : Fin n → Fin 4,
      (∫ ρ, (pauliStateFeature p ρ)^2 ∂μ) ≤ (2 / 3 : ℝ) ^ pauliWeight p)
    (coefficient predicted : (Fin n → Fin 4) → ℝ) (k : ℕ) (ε : ℝ) (hε : 0 ≤ ε)
    (hLow : ∀ p, pauliWeight p ≤ k → |coefficient p - predicted p| ≤ ε)
    (hHigh : ∀ p, k < pauliWeight p → predicted p = 0) :
    (∫ ρ, (pauliPrediction coefficient ρ - pauliPrediction predicted ρ)^2 ∂μ) ≤
      ∑ p, if pauliWeight p ≤ k then ε^2 else (2 / 3 : ℝ)^(k+1) * (coefficient p)^2 := by
  rw [pauli_prediction_mean_square μ hInvariant hMeas]
  apply Finset.sum_le_sum
  intro p _
  let second := ∫ ρ, (pauliStateFeature p ρ)^2 ∂μ
  have hSecond : 0 ≤ second := integral_nonneg (fun _ => sq_nonneg _)
  have hBase : (0 : ℝ) ≤ 2/3 := by norm_num
  have hOne : (2/3 : ℝ) ≤ 1 := by norm_num
  by_cases hWeight : pauliWeight p ≤ k
  · rw [ite_eq_left hWeight]
    have hUnit : second ≤ 1 := (hMoment p).trans (pow_le_one₀ hBase hOne)
    have hSq : (coefficient p - predicted p)^2 ≤ ε^2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hε).2 (hLow p hWeight)
    change (coefficient p - predicted p)^2 * second ≤ ε^2
    calc
      _ ≤ ε^2 * 1 := mul_le_mul hSq hUnit hSecond (sq_nonneg _)
      _ = _ := mul_one _
  · rw [ite_eq_right hWeight, hHigh p (lt_of_not_ge hWeight), sub_zero, mul_comm]
    have hTail : second ≤ (2/3 : ℝ)^(k+1) :=
      (hMoment p).trans (pow_le_pow_of_le_one hBase hOne (by omega))
    exact mul_le_mul_of_nonneg_right hTail (sq_nonneg _)

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
