module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.DensityTwirl
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-! A one-qubit Haar gradient with nonzero second moment. -/

public section

set_option autoImplicit false

open scoped Matrix
open MeasureTheory

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

private def tiltZ : Matrix Bool Bool ℂ := Matrix.diagonal fun i => if i then -1 else 1
private def tiltX : Matrix Bool Bool ℂ := Matrix.of fun a b => if a = b then 0 else 1
private def tiltInput (i : Bool) : ℂ := if i then 0 else 1

private noncomputable def tiltTangent := densityTangent tiltX (pureDensity tiltInput)

private theorem tiltZ_hermitian : tiltZ.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [tiltZ]

private theorem tiltX_hermitian : tiltX.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [tiltX]

private theorem tiltZ_unitary : tiltZ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, tiltZ_hermitian.eq]
  ext a b
  cases a <;> cases b <;> simp [tiltZ]

private theorem tiltZ_trace : tiltZ.trace = 0 := by simp [tiltZ, Matrix.trace_diagonal]
private theorem tiltZ_square_trace : (tiltZ ^ 2).trace = 2 := by
  norm_num [tiltZ, pow_two, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_bool]

private theorem tiltTangent_apply (a b : Bool) :
    tiltTangent a b = if a = b then 0 else if a then -Complex.I else Complex.I := by
  cases a <;> cases b <;>
    simp [tiltTangent, densityTangent, pureDensity, tiltInput, tiltX, Matrix.mul_apply,
      Matrix.vecMulVec]

private theorem tiltTangent_square_trace : (tiltTangent ^ 2).trace = 2 := by
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tiltTangent_apply]
  norm_num [Complex.I_mul_I]

/-- The one-qubit response for target V, Pauli Z readout, Pauli X
generator and the computational zero state. -/
noncomputable def qubitTiltGradient (v : Matrix.unitaryGroup Bool ℂ) : ℝ :=
  ((v : Matrix Bool Bool ℂ) * tiltZ * (v : Matrix Bool Bool ℂ).conjTranspose * tiltTangent).trace.re

private theorem tilt_real_trace (v : Matrix.unitaryGroup Bool ℂ) :
    (qubitTiltGradient v : ℂ) =
      ((v : Matrix Bool Bool ℂ) * tiltZ * (v : Matrix Bool Bool ℂ).conjTranspose * tiltTangent).trace :=
  generator_trace_response_is_real tiltZ tiltX tiltZ_hermitian tiltX_hermitian tiltInput v

private theorem continuous_tilt_trace :
    Continuous (fun v : Matrix.unitaryGroup Bool ℂ =>
      ((v : Matrix Bool Bool ℂ) * tiltZ * (v : Matrix Bool Bool ℂ).conjTranspose * tiltTangent).trace) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hEntry (i j : Bool) : Continuous (fun v : Matrix.unitaryGroup Bool ℂ => (v : Matrix Bool Bool ℂ) i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  simp only [Matrix.conjTranspose_apply]
  refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ fun j _ => ?_)
  refine (continuous_finsetSum _ fun k _ => ?_).mul continuous_const
  exact (continuous_finsetSum _ fun l _ => (hEntry i l).mul continuous_const).mul (hEntry j k).star

/-- Continuity of the one-qubit response, used for the bounded Haar tilt. -/
theorem qubit_tilt_gradient_continuous :
    Continuous (fun v : Matrix.unitaryGroup Bool ℂ => qubitTiltGradient v) :=
  Complex.continuous_re.comp continuous_tilt_trace

/-- This Pauli response lies in the interval from −2 to 2. -/
theorem qubit_tilt_gradient_abs_le_two (v : Matrix.unitaryGroup Bool ℂ) : |qubitTiltGradient v| ≤ 2 := by
  let Z : Matrix.unitaryGroup Bool ℂ := ⟨tiltZ, tiltZ_unitary⟩
  let K := v * Z * star v
  let M : Matrix Bool Bool ℂ := K
  change |(M * tiltTangent).trace.re| ≤ 2
  have h : (M * tiltTangent).trace =
      M false true * (-Complex.I) + M true false * Complex.I := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, tiltTangent_apply, add_comm]
  rw [h]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  simp only [norm_mul, norm_neg, Complex.norm_I, mul_one]
  simpa only [one_add_one_eq_two] using
    add_le_add (unitary_entry_norm_le_one K false true) (unitary_entry_norm_le_one K true false)

/-- The chosen response has zero mean under Haar, as expected for
the exact target distribution. -/
theorem qubit_tilt_gradient_haar_mean [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)]
    [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    (∫ v, qubitTiltGradient v ∂normalizedUnitaryHaar) = 0 :=
  integral_traceless_response_eq_zero normalized_haar_matches_first_moment tiltZ tiltTangent
    (trace_tangent_zero _ _)

/-- The chosen one-qubit gradient has Haar second moment 4/3. -/
theorem qubit_tilt_gradient_haar_second [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)]
    [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    (∫ v, qubitTiltGradient v ^ 2 ∂normalizedUnitaryHaar) = 4 / 3 := by
  let z (v : Matrix.unitaryGroup Bool ℂ) :=
    ((v : Matrix Bool Bool ℂ) * tiltZ * (v : Matrix Bool Bool ℂ).conjTranspose * tiltTangent).trace ^ 2
  let : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hInt : Integrable z normalizedUnitaryHaar :=
    (continuous_tilt_trace.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMoment : (∫ v, z v ∂normalizedUnitaryHaar) = (4 / 3 : ℂ) := by
    dsimp only [z]
    rw [integral_traceless_trace_second_moment
      (normalized_haar_matches_second_moment (show 1 < Fintype.card Bool by decide))
      tiltZ tiltTangent (trace_tangent_zero _ _), tiltZ_trace, tiltZ_square_trace, tiltTangent_square_trace]
    norm_num
  calc
    _ = ∫ v, Complex.reCLM (z v) ∂normalizedUnitaryHaar := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro v
      simp only [z, ← tilt_real_trace, ← Complex.ofReal_pow]
      rfl
    _ = _ := by rw [Complex.reCLM.integral_comp_comm hInt, hMoment]; norm_num

private noncomputable def tiltRotationMatrix (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then (Real.cos t : ℂ) else -Complex.I * (Real.sin t : ℂ)

private theorem tiltRotationUnitary (t : ℝ) :
    tiltRotationMatrix t ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have ht : (Real.cos t : ℂ)^2 + (Real.sin t : ℂ)^2 = 1 := by
    exact_mod_cast (Real.cos_sq_add_sin_sq t)
  have hi : Complex.I ^ 2 = -1 := by simpa only [pow_two] using Complex.I_mul_I
  ext a b
  cases a <;> cases b <;>
    simp [tiltRotationMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    ring_nf
  all_goals
    rw [hi]
    linear_combination ht

private noncomputable def tiltRotation (t : ℝ) : Matrix.unitaryGroup Bool ℂ :=
  ⟨tiltRotationMatrix t, tiltRotationUnitary t⟩

private theorem tiltRotation_zero :
    (tiltRotation 0 : Matrix Bool Bool ℂ) = 1 := by
  ext a b
  simp [tiltRotation, tiltRotationMatrix, Matrix.one_apply]

private theorem tiltRotation_derivative (a b : Bool) :
    HasDerivAt (fun t => (tiltRotation t : Matrix Bool Bool ℂ) a b)
      (((-Complex.I) • tiltX * (tiltRotation 0 : Matrix Bool Bool ℂ)) a b) 0 := by
  rw [tiltRotation_zero, Matrix.mul_one]
  by_cases h : a = b
  · simpa [tiltRotation, tiltRotationMatrix, tiltX, h] using (Real.hasDerivAt_cos 0).ofReal_comp
  · simpa [tiltRotation, tiltRotationMatrix, tiltX, h] using
      ((Real.hasDerivAt_sin 0).ofReal_comp).const_mul (-Complex.I)

/-- The actual one-qubit cost in the Appendix F witness. -/
noncomputable def qubitTiltCost (t : ℝ) (v : Matrix.unitaryGroup Bool ℂ) : ℝ :=
  learningCost tiltZ (pureDensity tiltInput) (tiltRotation t) v

/-- The one-qubit response is the true derivative at zero of the
Pauli-X-rotation learning cost. -/
theorem qubit_tilt_cost_hasDerivAt (v : Matrix.unitaryGroup Bool ℂ) :
    HasDerivAt (fun t => qubitTiltCost t v) (qubitTiltGradient v) 0 := by
  simpa only [qubitTiltCost, qubitTiltGradient, tiltTangent, tiltRotation_zero, Matrix.one_mulVec] using
    learning_cost_hasDerivAt tiltZ tiltX tiltX_hermitian tiltRotation 0 tiltInput
      tiltRotation_derivative v

/-- For each positive ε at most one, a normalized target ensemble
satisfies both complete-positivity comparisons in (F2) and nevertheless
has mean actual gradient 2ε/3 for the one-qubit rotation cost. -/
theorem strong_approx_design_nonzero_mean [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)]
    [BorelSpace (Matrix.unitaryGroup Bool ℂ)] (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (ν : Measure (Matrix.unitaryGroup Bool ℂ))
      (T T₀ : MatrixMap (Bool × Bool) (Bool × Bool) ℂ),
      IsProbabilityMeasure ν ∧
      (∀ X, T X = twoCopyTwirlMeasure ν X) ∧
      (∀ X, T₀ X = twoCopyTwirlMeasure normalizedUnitaryHaar X) ∧
      (T - ((1 - ε : ℝ) : ℂ) • T₀).IsCompletelyPositive ∧
      (((1 + ε : ℝ) : ℂ) • T₀ - T).IsCompletelyPositive ∧
      (∫ v, deriv (fun t => qubitTiltCost t v) 0 ∂ν) = 2 * ε / 3 ∧ 0 < 2 * ε / 3 := by
  let f (v : Matrix.unitaryGroup Bool ℂ) := 1 + (ε / 2) * qubitTiltGradient v
  let ν := normalizedUnitaryHaar.withDensity fun v => ENNReal.ofReal (f v)
  have hfc : Continuous f := continuous_const.add (continuous_const.mul qubit_tilt_gradient_continuous)
  have hlo (v : Matrix.unitaryGroup Bool ℂ) : 1 - ε ≤ f v := by
    dsimp only [f]
    have hb := (abs_le.mp (qubit_tilt_gradient_abs_le_two v)).1
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ ε / 2 by positivity)]
  have hhi (v : Matrix.unitaryGroup Bool ℂ) : f v ≤ 1 + ε := by
    dsimp only [f]
    have hb := (abs_le.mp (qubit_tilt_gradient_abs_le_two v)).2
    linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ ε / 2 by positivity)]
  have hpos (v : Matrix.unitaryGroup Bool ℂ) : 0 ≤ f v := (sub_nonneg.mpr hε').trans (hlo v)
  have hOrder := bounded_density_has_strong_cp_order f hfc ε hlo hhi
  let : CompactSpace (Matrix.unitaryGroup Bool ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hInt : Integrable qubitTiltGradient normalizedUnitaryHaar :=
    qubit_tilt_gradient_continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (fun v => qubitTiltGradient v ^ 2) normalizedUnitaryHaar :=
    (qubit_tilt_gradient_continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hTilt := tilted_mean_from_zero normalizedUnitaryHaar qubitTiltGradient
    qubit_tilt_gradient_continuous.measurable hInt hInt2 qubit_tilt_gradient_haar_mean (ε / 2) hpos
  refine ⟨ν, densityTwoCopyMap f, densityTwoCopyMap (fun _ => 1), hTilt.1,
    density_two_copy_map_eq_weighted_twirl f hfc hpos, ?_, hOrder.1, hOrder.2, ?_, by positivity⟩
  · intro X
    simpa using density_two_copy_map_eq_weighted_twirl (fun _ => 1)
      continuous_const (fun _ => zero_le_one) X
  · simp_rw [(qubit_tilt_cost_hasDerivAt _).deriv]
    rw [hTilt.2, qubit_tilt_gradient_haar_second]
    ring

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
