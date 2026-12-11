module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment
import Mathlib.Tactic.NormNum

/-! A one-qubit test of the printed transition-state factor in Appendix C. -/

@[expose] public section

set_option autoImplicit false

open scoped Matrix
open MeasureTheory

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

private theorem cross_tangent_trace (X : Matrix Bool Bool ℂ)
    (hX : ∀ a b, X a b = if a = b then 0 else 1) :
    (densityTangent X (Matrix.single false false 1) *
      densityTangent X (Matrix.single true true 1)).trace = -2 := by
  simp only [densityTangent, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_smul,
    neg_mul_neg, Complex.I_mul_I, smul_eq_mul]
  norm_num [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, hX]

set_option maxHeartbeats 400000 in
/-- With trivial ancilla and reference, both observables Z, generator X,
and output states |0⟩ and i|1⟩, the actual Haar cross term is −4/3.
The printed off-diagonal transition factor in Eq. (C15) instead gives +4/3. -/
theorem haar_cross_term_differs_from_printed_C15
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)]
    [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    let Z : Matrix Bool Bool ℂ := Matrix.diagonal (fun i => if i then -1 else 1)
    let X : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then 0 else 1
    let χ : Matrix Bool Bool ℂ := Matrix.single false true (-Complex.I)
    let P : Matrix Bool Bool ℂ := Matrix.single false false 1
    let Q : Matrix Bool Bool ℂ := Matrix.single true true 1
    (∫ V : Matrix.unitaryGroup Bool ℂ,
      ((V : Matrix Bool Bool ℂ) * Z * (V : Matrix Bool Bool ℂ).conjTranspose *
        densityTangent X P).trace *
      ((V : Matrix Bool Bool ℂ) * Z * (V : Matrix Bool Bool ℂ).conjTranspose *
        densityTangent X Q).trace ∂normalizedUnitaryHaar) = -(4 / 3 : ℂ) ∧
      2 * (((Z * Z).trace - Z.trace ^ 2 / 2) / 3) *
        ((χ * X ^ 2).trace * χ.trace - (χ * X).trace ^ 2) = (4 / 3 : ℂ) := by
  intro Z X χ P Q
  have hZ : Z.trace = 0 := by
    simp [Z, Matrix.trace_diagonal]
  have hZZ : (Z * Z).trace = 2 := by
    norm_num [Z, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_bool]
  have hχ : χ.trace = 0 := by simp [χ, Matrix.trace, Matrix.diag]
  have hχX : (χ * X).trace = -Complex.I := by
    simp [χ, X, Matrix.trace, Matrix.diag, Matrix.single_apply, Matrix.mul_apply]
  constructor
  · rw [haar_traceless_cross_moment (show 1 < Fintype.card Bool by decide) _ _ _ _
      (trace_tangent_zero X P), hZ, hZZ]
    rw [show (densityTangent X P * densityTangent X Q).trace = -2 from
      cross_tangent_trace X (fun a b => rfl)]
    norm_num
  · rw [hZ, hZZ, hχ, hχX, neg_sq, pow_two Complex.I, Complex.I_mul_I]
    norm_num

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
