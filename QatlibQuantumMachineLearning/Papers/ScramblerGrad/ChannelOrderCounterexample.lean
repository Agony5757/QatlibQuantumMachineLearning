module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment
public import QuantumInfo.Channels.CPTP
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The two channel orders used in Appendix C of arXiv:2009.14808v3. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators ComplexOrder Kronecker
open MeasureTheory

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {S R : Type*} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

/-- A single training expectation in Eq. (C1), with the inverse target
applied before the ansatz. The reference evolves by the identity. -/
noncomputable def targetThenAnsatzExpectation
    (H : HermitianMat (S × R) ℂ) (ρ : MState (S × R))
    (E : CPTPMap S S) (V : Matrix.unitaryGroup S ℂ) : ℝ :=
  (H.mat * (((E ∘ₘ CPTPMap.ofUnitary V⁻¹) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) ρ).m).trace.re

/-- The two probabilities of a smooth diagonal qubit state. -/
noncomputable def preparationProbability (t : ℝ) (i : Bool) : ℝ :=
  if i then (1 + Real.sin t) / 2 else (1 - Real.sin t) / 2

/-- A smoothly parametrized density matrix for a replacement ansatz. -/
noncomputable def phaseState (t : ℝ) : MState Bool where
  M := HermitianMat.diagonal ℂ (preparationProbability t)
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (Matrix.diagonal (fun i : Bool => (preparationProbability t i : ℂ))).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have h : 0 ≤ preparationProbability t i := by
      cases i <;> simp [preparationProbability] <;> linarith [Real.sin_le_one t, Real.neg_one_le_sin t]
    exact_mod_cast h
  tr := by
    rw [HermitianMat.trace_diagonal, Fintype.sum_bool]
    simp [preparationProbability]
    ring

/-- The qubit observable with diagonal entries minus and plus one. -/
noncomputable def qubitSign : HermitianMat Bool ℂ :=
  HermitianMat.diagonal ℂ (fun i : Bool => if i then 1 else -1)

private theorem phase_sign_expectation (t : ℝ) :
    (qubitSign.mat * (phaseState t).m).trace.re = Real.sin t := by
  simp only [qubitSign, phaseState, MState.m, HermitianMat.diagonal_mat]
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fintype.sum_bool]
  simp [preparationProbability]
  ring_nf
  exact Complex.sin_ofReal_re t

/-- A replacing ansatz realizes a nonzero gradient in Eq. (C1) for
every target unitary, even with a pure product training example. -/
theorem target_then_ansatz_replacement_deriv (V : Matrix.unitaryGroup Bool ℂ) :
    HasDerivAt
      (fun t : ℝ => targetThenAnsatzExpectation (qubitSign.kronecker (1 : HermitianMat Unit ℂ))
        (MState.pure (Ket.basis false ⊗ᵠ Ket.basis ()))
        (CPTPMap.replacement (phaseState t)) V)
      1 0 := by
  have hCost : (fun t : ℝ => targetThenAnsatzExpectation
      (qubitSign.kronecker (1 : HermitianMat Unit ℂ))
      (MState.pure (Ket.basis false ⊗ᵠ Ket.basis ()))
      (CPTPMap.replacement (phaseState t)) V) = Real.sin := by
    funext t
    dsimp only [targetThenAnsatzExpectation]
    rw [MState.pure_prod_pure, CPTPMap.prod_apply_prod, CPTPMap.compose_eq, CPTPMap.replacement_apply, CPTPMap.id_MState]
    rw [HermitianMat.kronecker_mat]
    change ((qubitSign.mat ⊗ₖ (1 : Matrix Unit Unit ℂ)) *
      ((phaseState t).m ⊗ₖ (MState.pure (Ket.basis ())).m)).trace.re = _
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker]
    simp [phase_sign_expectation, MState.tr']
  rw [hCost]
  simpa using Real.hasDerivAt_sin 0

/-- On actual normalized Haar targets the literal channel order of
Eq. (C1) gives mean derivative one at zero for the replacing ansatz. -/
theorem haar_target_then_ansatz_mean_deriv_eq_one
    [MeasurableSpace (Matrix.unitaryGroup Bool ℂ)]
    [BorelSpace (Matrix.unitaryGroup Bool ℂ)] :
    (∫ V, deriv (fun t => targetThenAnsatzExpectation
      (qubitSign.kronecker (1 : HermitianMat Unit ℂ))
      (MState.pure (Ket.basis false ⊗ᵠ Ket.basis ()))
      (CPTPMap.replacement (phaseState t)) V) 0 ∂(normalizedUnitaryHaar (N := Bool))) = 1 := by
  simp_rw [(target_then_ansatz_replacement_deriv _).deriv]
  simp

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
