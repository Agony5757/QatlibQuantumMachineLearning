module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The learning gradient for the two-qubit flat-unitary witness. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory
open scoped Matrix

private abbrev TwoQMatrix := Matrix (Fin 4) (Fin 4) ℂ

private def flatReadout : TwoQMatrix := Matrix.single 0 0 1

private def flatGenerator : TwoQMatrix :=
  !![0, Complex.I, 0, 0; -Complex.I, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private noncomputable def flatInput : Fin 4 → ℂ :=
  ![(1 + Complex.I) / 2, (1 + Complex.I) / 2, 0, 0]

private theorem flat_readout_hermitian : flatReadout.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flatReadout, Matrix.single]

private theorem flat_generator_hermitian : flatGenerator.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flatGenerator]

private theorem flat_input_normalized : star flatInput ⬝ᵥ flatInput = 1 := by
  norm_num [flatInput, dotProduct, Fin.sum_univ_succ, Pi.star_apply, Complex.star_def]
  ring_nf
  norm_num [Complex.I_sq, map_ofNat]

private theorem flat_tangent :
    densityTangent flatGenerator (pureDensity flatInput) =
      Matrix.diagonal (![1, -1, 0, 0] : Fin 4 → ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatGenerator, flatInput, densityTangent, pureDensity, Matrix.mul_apply,
      Matrix.vecMulVec, Matrix.vecHead, Matrix.vecTail, Fin.sum_univ_succ, Pi.star_apply,
      Complex.star_def] <;>
    ring_nf <;> norm_num [Complex.I_sq, map_ofNat]

private noncomputable def flatRotationMatrix (t : ℝ) : TwoQMatrix :=
  !![(Real.cos t : ℂ), (Real.sin t : ℂ), 0, 0;
     -(Real.sin t : ℂ), (Real.cos t : ℂ), 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

private theorem flat_rotation_unitary (t : ℝ) :
    flatRotationMatrix t ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have h : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [flatRotationMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_succ, Matrix.one_apply, Complex.star_def, -Complex.ofReal_cos,
      -Complex.ofReal_sin] <;>
    first | linear_combination h | ring

private noncomputable def flatRotation (t : ℝ) : Matrix.unitaryGroup (Fin 4) ℂ :=
  ⟨flatRotationMatrix t, flat_rotation_unitary t⟩

private theorem flat_rotation_zero : (flatRotation 0 : TwoQMatrix) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [flatRotation, flatRotationMatrix, Matrix.one_apply]

private theorem flat_rotation_deriv (i j : Fin 4) :
    HasDerivAt (fun t => (flatRotation t : TwoQMatrix) i j)
      (((-Complex.I) • flatGenerator * (flatRotation 0 : TwoQMatrix)) i j) 0 := by
  rw [flat_rotation_zero, Matrix.mul_one]
  fin_cases i <;> fin_cases j <;>
    first
    | simpa [flatRotation, flatRotationMatrix, flatGenerator] using (Real.hasDerivAt_cos 0).ofReal_comp
    | simpa [flatRotation, flatRotationMatrix, flatGenerator, Complex.I_sq] using
        (Real.hasDerivAt_sin 0).ofReal_comp
    | simpa [flatRotation, flatRotationMatrix, flatGenerator, Complex.I_sq] using
        (Real.hasDerivAt_sin 0).ofReal_comp.neg
    | simpa [flatRotation, flatRotationMatrix, flatGenerator, Complex.I_sq] using
        (Real.hasDerivAt_sin 0).neg.ofReal_comp
    | simpa [flatRotation, flatRotationMatrix, flatGenerator] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | simpa [flatRotation, flatRotationMatrix, flatGenerator] using hasDerivAt_const (0 : ℝ) (1 : ℂ)

/-- The two-qubit learning cost with the first basis-state projector
and a parameter rotation on the span of the first two basis states. -/
noncomputable def twoQubitFlatCost (t : ℝ) (v : Matrix.unitaryGroup (Fin 4) ℂ) : ℝ :=
  learningCost flatReadout (pureDensity flatInput) (flatRotation t) v

/-- The actual gradient of the two-qubit witness is the difference of
two squared moduli in the first column of the target unitary. -/
theorem two_qubit_flat_gradient (v : Matrix.unitaryGroup (Fin 4) ℂ) :
    deriv (fun t => twoQubitFlatCost t v) 0 =
      ‖(v : Matrix (Fin 4) (Fin 4) ℂ) 0 0‖ ^ 2 -
        ‖(v : Matrix (Fin 4) (Fin 4) ℂ) 1 0‖ ^ 2 := by
  let V : TwoQMatrix := v
  unfold twoQubitFlatCost
  rw [(learning_cost_hasDerivAt flatReadout flatGenerator flat_generator_hermitian flatRotation
    0 flatInput flat_rotation_deriv v).deriv, flat_rotation_zero, Matrix.one_mulVec, flat_tangent]
  have ht : (V * flatReadout * V.conjTranspose * Matrix.diagonal (![1,-1,0,0] : Fin 4 → ℂ)).trace =
      V 0 0 * star (V 0 0) - V 1 0 * star (V 1 0) := by
    simp [flatReadout, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single, Fin.sum_univ_succ, sub_eq_add_neg]
  change (V * flatReadout * V.conjTranspose * Matrix.diagonal (![1,-1,0,0] : Fin 4 → ℂ)).trace.re = _
  rw [ht]
  simp only [V, Complex.sub_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]

/-- The centered gradient variance is zero when the first two entries of
the first target column have equal moduli almost surely. -/
theorem two_qubit_flat_variance_zero [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Fin 4) ℂ))
    (hflat : ∀ᵐ v : Matrix.unitaryGroup (Fin 4) ℂ ∂μ, ‖(v : Matrix (Fin 4) (Fin 4) ℂ) 0 0‖ =
      ‖(v : Matrix (Fin 4) (Fin 4) ℂ) 1 0‖) :
    let g := fun v => deriv (fun t => twoQubitFlatCost t v) 0
    (∫ v, (g v)^2 ∂μ) - (∫ v, g v ∂μ)^2 = 0 := by
  intro g
  have hOne : g =ᵐ[μ] fun _ => (0 : ℝ) := hflat.mono fun v hv => by
    change deriv (fun t => twoQubitFlatCost t v) 0 = 0
    rw [two_qubit_flat_gradient, hv, sub_self]
  have hTwo : (fun v => (g v)^2) =ᵐ[μ] fun _ => (0 : ℝ) :=
    hOne.mono fun v hv => by simp [hv]
  rw [integral_congr_ae hTwo, integral_congr_ae hOne]
  simp

/-- The actual two-qubit witness gradient has Haar mean zero. -/
theorem two_qubit_flat_haar_mean_zero [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)] :
    (∫ v, deriv (fun t => twoQubitFlatCost t v) 0 ∂normalizedUnitaryHaar) = 0 := by
  unfold twoQubitFlatCost
  exact normalized_haar_mean_gradient_zero flatReadout flatGenerator flat_generator_hermitian
    flatRotation 0 flatInput flat_rotation_deriv

/-- Haar gives positive centered variance for the same two-qubit learning
cost whose gradient vanishes on flat targets. -/
theorem two_qubit_flat_haar_variance [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 4) ℂ)] :
    let g := fun v => deriv (fun t => twoQubitFlatCost t v) 0
    (∫ v, (g v)^2 ∂normalizedUnitaryHaar) -
      (∫ v, g v ∂normalizedUnitaryHaar)^2 = 1 / 10 := by
  intro g
  have h := normalized_haar_gradient_variance (N := Fin 4) (by decide)
    flatReadout flatGenerator flat_readout_hermitian flat_generator_hermitian
    flatRotation 0 flatInput flat_input_normalized flat_rotation_deriv
  dsimp only at h
  rw [flat_rotation_zero, Matrix.one_mulVec] at h
  change (∫ v, (deriv (fun t => twoQubitFlatCost t v) 0)^2 ∂normalizedUnitaryHaar) -
    (∫ v, deriv (fun t => twoQubitFlatCost t v) 0 ∂normalizedUnitaryHaar)^2 = _
  unfold twoQubitFlatCost
  rw [h]
  norm_num [traceCoefficient, generatorVariance, flatReadout, flatGenerator, flatInput,
    pureDensity, pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec,
    Matrix.vecHead, Matrix.vecTail, Matrix.single, Fin.sum_univ_succ, Pi.star_apply,
    Complex.star_def, map_ofNat]

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
