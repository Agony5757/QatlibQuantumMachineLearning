module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponSimulation
public import Mathlib.Tactic.NoncommRing

/-!
# Transport of padded coupon measurements to Fourier coordinates

Rotating a state and conjugating every effect of a finite POVM by the same unitary preserves
the outcome law. Thus the comparison with the classical signature simulator also applies to
the original, unrotated padded coupon states.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Matrix Finset
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability

private theorem conjTranspose_mul_unitary {d : ℕ} {U : Operator d}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : Uᴴ * U = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

private theorem unitary_mul_conjTranspose {d : ℕ} {U : Operator d}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) : U * Uᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

private theorem trace_rotate {d : ℕ} {U : Operator d}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (A : Operator d) :
    (U * A * Uᴴ).trace = A.trace := by
  rw [Matrix.trace_mul_cycle, conjTranspose_mul_unitary hU, Matrix.one_mul]

/-- Conjugating the effects of a finite POVM by a unitary gives another finite POVM with the
same outcome type. -/
noncomputable def conjugatedCouponPOVM {d : ℕ} {O : Type} [Fintype O]
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (E : FinitePOVM O d) : FinitePOVM O d where
  effect o := U * E.effect o * Uᴴ
  effect_sum := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, E.effect_sum, Matrix.mul_one,
      unitary_mul_conjTranspose hU]
  weight := E.weight
  weight_nonneg := E.weight_nonneg
  factor o := E.factor o * Uᴴ
  effect_eq_factor o := by
    rw [E.effect_eq_factor, Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]

/-- Conjugating both the readout and its state leaves each complex-valued Born trace unchanged. -/
theorem conjugatedCouponPOVM_trace {d : ℕ} {O : Type} [Fintype O]
    (U : Operator d) (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (E : FinitePOVM O d) (A : Operator d) (o : O) :
    ((conjugatedCouponPOVM U hU E).effect o * (U * A * Uᴴ)).trace = (E.effect o * A).trace := by
  change ((U * E.effect o * Uᴴ) * (U * A * Uᴴ)).trace = _
  have h : (U * E.effect o * Uᴴ) * (U * A * Uᴴ) = U * (E.effect o * A) * Uᴴ := by
    calc
      _ = U * E.effect o * (Uᴴ * U) * A * Uᴴ := by noncomm_ring
      _ = _ := by rw [conjTranspose_mul_unitary hU, Matrix.mul_one, Matrix.mul_assoc U]
  rw [h, trace_rotate hU]

/-- The padding Fourier matrix, indexed by the chosen finite coordinates. -/
noncomputable def paddingFourierOnFin {n p t d : ℕ} [NeZero p] (e : Fin d ≃ PadBasis n p t) :
    Operator d := Matrix.submatrix paddingFourier e e

/-- Relabeling the padding Fourier matrix preserves unitarity. -/
theorem paddingFourierOnFin_unitary {n p t d : ℕ} [NeZero p] (e : Fin d ≃ PadBasis n p t) :
    paddingFourierOnFin e ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have h := Matrix.mem_unitaryGroup_iff.mp (paddingFourier_unitary (n := n) (p := p) (t := t))
  rw [Matrix.star_eq_conjTranspose] at h
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, paddingFourierOnFin,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ e e e, h,
    Matrix.submatrix_one_equiv]

private theorem paddedFourier_rotate_on_fin {n p t d : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (S : Finset (Fin n)) :
    Matrix.submatrix (paddingFourier * paddedEnsemble S * paddingFourierᴴ) e e =
      paddingFourierOnFin e * (paddedEnsemble S).submatrix e e * (paddingFourierOnFin e)ᴴ := by
  symm
  unfold paddingFourierOnFin
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ e e e,
    Matrix.submatrix_mul_equiv _ _ e e e]

/-- The original padded sample ensemble is a density operator on the measurement coordinates. -/
theorem paddedEnsemble_density_on_fin {n p t d : ℕ} [NeZero p] (e : Fin d ≃ PadBasis n p t)
    (fallback : PadBasis n p t) (S : Finset (Fin n)) (hS : S.Nonempty) :
    IsDensityOperator ((paddedEnsemble S).submatrix e e) := by
  let U := paddingFourierOnFin e
  let A : Operator d := (paddedEnsemble S).submatrix e e
  have hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ := paddingFourierOnFin_unitary e
  have hRot : IsDensityOperator (U * A * Uᴴ) := by
    simpa only [paddedFourier_rotate_on_fin, U, A] using paddedFourier_density_on_fin e fallback S hS
  have hRecover : Uᴴ * (U * A * Uᴴ) * U = A := by
    calc
      _ = (Uᴴ * U) * A * (Uᴴ * U) := by noncomm_ring
      _ = _ := by rw [conjTranspose_mul_unitary hU, Matrix.one_mul, Matrix.mul_one]
  refine ⟨?_, (trace_rotate hU A).symm.trans hRot.2⟩
  change A.PosSemidef
  exact hRecover ▸ hRot.1.conjTranspose_mul_mul_same U

/-- The Fourier-transported measurement for an arbitrary original padded coupon readout. -/
noncomputable def paddedFourierPOVM {n p t d : ℕ} [NeZero p] {O : Type} [Fintype O]
    (e : Fin d ≃ PadBasis n p t) (E : FinitePOVM O d) : FinitePOVM O d :=
  conjugatedCouponPOVM (paddingFourierOnFin e) (paddingFourierOnFin_unitary e) E

/-- An arbitrary original readout has the same outcome probabilities on the genuine padded
ensemble as its Fourier-transported readout has on the rotated ensemble. -/
theorem paddedOriginal_readout_prob_eq_rotated {n p t d : ℕ} [NeZero p] {O : Type} [Fintype O]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (S : Finset (Fin n))
    (hS : S.Nonempty) (E : FinitePOVM O d) (o : O) :
    (povmRecordLaw E _ (paddedEnsemble_density_on_fin e fallback S hS)).prob o =
      (povmRecordLaw (paddedFourierPOVM e E) _ (paddedFourier_density_on_fin e fallback S hS)).prob o := by
  rw [povmRecordLaw_prob, povmRecordLaw_prob, paddedFourier_rotate_on_fin]
  exact congrArg Complex.re (conjugatedCouponPOVM_trace _ (paddingFourierOnFin_unitary e) E _ o).symm

/-- The comparison error in Eq. (4.8) bounds the success gap for an arbitrary measurement
on the actual, unrotated padded coupon ensemble. -/
theorem paddedApprox_unrotated_test_gap_le {n p t d : ℕ} [NeZero p] {O : Type}
    [Fintype O] [DecidableEq O] (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (S : Finset (Fin n)) (hS : S.Nonempty) (E : FinitePOVM O d) (test : O → Bool) :
    testGap
      (povmRecordLaw E _ (paddedEnsemble_density_on_fin e fallback S hS))
      (povmRecordLaw (paddedFourierPOVM e E) _ (paddedApprox_density_on_fin e fallback S hS)) test ≤
      Real.sqrt ((S.card : ℝ) ^ t / p) := by
  unfold testGap
  simp_rw [paddedOriginal_readout_prob_eq_rotated e fallback S hS E]
  exact paddedApprox_test_gap_le e fallback S hS (paddedFourierPOVM e E) test

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
