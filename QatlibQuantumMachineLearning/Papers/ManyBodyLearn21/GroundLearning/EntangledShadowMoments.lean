/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.ManyBodyLearn21.GroundLearning.ShadowMomentBounds
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge
import Qatlib.Concepts.Information.Instruments.InstrumentCore.PovmBridge.MeasurementNetwork
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Uniform matrix variance of the tensor Pauli snapshot

[ManyBodyLearn21], Appendix A, Eqs. (A10)–(A11), uses an operator-norm
bound on the second moment of a uniformly randomized local Pauli snapshot.
On a single site the Born effect paired with the squared snapshot gives
twice the identity plus the swap of two qubit registers. Relabeling sites
tensors these local pairings. Trace duality then controls the matrix second
moment for every positive trace-one input, including entangled states.
The centered second moment satisfies the same upper bound.

[Fixed source](https://arxiv.org/pdf/2106.12627v4#page=13)
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.ManyBodyLearn21.GroundLearning

open Matrix
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.ReferenceError.RefTraceError
open scoped Matrix.Norms.L2Operator ComplexOrder Classical Kronecker

/-- The joint map pairing the local measurement effect and the squared snapshot. -/
def localPauliPairMoment : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ o : Fin 3 × Bool, ((1/3 : ℂ) • PauliProjector o.1 o.2) ⊗ₖ
    (PauliShadow o.2 o.1 ^ 2)

/-- The finite two-register coupling is twice the identity plus coordinate swap. -/
theorem local_pauli_pair_moment_eq :
    localPauliPairMoment = (2 : ℂ) • 1 +
      (permMatrix Prod.swap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  have complete : (∑ o : Fin 3 × Bool, (1/3 : ℂ) • PauliProjector o.1 o.2) =
      (1 : Operator 2) := by
    rw [← pauliRecordKraus_complete]
    exact Finset.sum_congr rfl fun o _ => (pauliRecordKraus_conj_mul o).symm
  ext ⟨y,u⟩ ⟨x,v⟩
  simp only [localPauliPairMoment, Matrix.sum_apply, Matrix.kronecker_apply,
    qubit_snapshot_sq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib]
  rw [tensorPauliLocalReconstructionKernel x y u v, ← Finset.sum_mul]
  have he := congrFun (congrFun complete y) x
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at he
  rw [he]
  fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
    norm_num [permMatrix, Matrix.one_apply]

/-- The local coupling has operator norm at most three. -/
theorem local_pauli_pair_moment_norm_le : ‖localPauliPairMoment‖ ≤ 3 := by
  rw [local_pauli_pair_moment_eq]
  calc
    _ ≤ ‖(2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)‖ +
        ‖(permMatrix Prod.swap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)‖ := norm_add_le _ _
    _ = 3 := by
      rw [l2_norm_unitary_eq_one (permMatrix_unitary Prod.swap_swap), norm_smul, norm_one]
      norm_num


/-- The tensor product of site matrices, in the function coordinates of an entire register. -/
private def tensorEntryMat {I : Type*} (n : ℕ) (M : Fin n → Matrix I I ℂ) :
    Matrix (Fin n → I) (Fin n → I) ℂ :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

/-- The operator norm of a product of site matrices is the product of the local norms. -/
private theorem tensor_entry_norm {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (n : ℕ) (M : Fin n → Matrix I I ℂ) :
    ‖tensorEntryMat n M‖ = ∏ i, ‖M i‖ := by
  induction n with
  | zero =>
    have h : tensorEntryMat 0 M = 1 := by
      ext i j
      have e : i = j := Subsingleton.elim _ _
      subst j
      simp [tensorEntryMat]
    simp [h]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
    have h : tensorEntryMat (n+1) M =
        relabelGate e (M 0 ⊗ₖ tensorEntryMat n (fun i => M i.succ)) := by
      ext x y
      change (∏ i, M i (x i) (y i)) =
        M 0 ((e.symm x).1) ((e.symm y).1) *
          ∏ i : Fin n, M i.succ ((e.symm x).2 i) ((e.symm y).2 i)
      rw [Fin.prod_univ_succ]
      rfl
    rw [h, l2_norm_relabelGate, l2_norm_kronecker, ih, Fin.prod_univ_succ]

/-- Collect the two qubit coordinates from the corresponding sites of the two registers. -/
private def pairCoordinates (n : ℕ) :
    (Fin (2^n) × Fin (2^n)) ≃ (Fin n → Fin 2 × Fin 2) where
  toFun x i := (boolEquivFin2 ((bitVecEquiv n).symm x.1 i),
    boolEquivFin2 ((bitVecEquiv n).symm x.2 i))
  invFun x := (bitVecEquiv n (fun i => boolEquivFin2.symm (x i).1),
    bitVecEquiv n (fun i => boolEquivFin2.symm (x i).2))
  left_inv x := by apply Prod.ext <;> simp
  right_inv x := by funext i; apply Prod.ext <;> simp

/-- The joint matrix whose trace pairing gives the true tensor Pauli Born second moment. -/
def tensorPauliPairMoment (n : ℕ) :
    Matrix (Fin (2^n) × Fin (2^n)) (Fin (2^n) × Fin (2^n)) ℂ :=
  ∑ o : Fin n → Fin 3 × Bool, ((tensorPauliKraus n o)ᴴ * tensorPauliKraus n o) ⊗ₖ
    (tensorPauliSnapshot n o ^ 2)

/-- Grouping corresponding sites gives one copy of the local pairing on each site. -/
private theorem tensor_pauli_pair_factor (n : ℕ) :
    tensorPauliPairMoment n =
      relabelGate (pairCoordinates n).symm
        (tensorEntryMat n (fun _ => localPauliPairMoment)) := by
  ext x y
  simp only [tensorPauliPairMoment, Matrix.sum_apply, tensorPauliKraus_effect,
    tensorPauliSnapshot, pow_two, tensorPauliProduct_mul]
  change (∑ o : Fin n → Fin 3 × Bool,
    (∏ i, ((1/3 : ℂ) • PauliProjector (o i).1 (o i).2)
      ((pairCoordinates n x i).1) ((pairCoordinates n y i).1)) *
    (∏ i, (PauliShadow (o i).2 (o i).1 * PauliShadow (o i).2 (o i).1)
      ((pairCoordinates n x i).2) ((pairCoordinates n y i).2))) =
      ∏ i : Fin n, localPauliPairMoment (pairCoordinates n x i) (pairCoordinates n y i)
  simp_rw [← Finset.prod_mul_distrib]
  simpa only [localPauliPairMoment, Matrix.sum_apply, Matrix.kroneckerMap_apply, pow_two] using
    (Fintype.prod_sum (fun (i : Fin n) (o : Fin 3 × Bool) =>
    ((1/3 : ℂ) • PauliProjector o.1 o.2)
      ((pairCoordinates n x i).1) ((pairCoordinates n y i).1) *
    (PauliShadow o.2 o.1 * PauliShadow o.2 o.1)
      ((pairCoordinates n x i).2) ((pairCoordinates n y i).2))).symm

/-- The joint pairing on the two full registers is bounded by three per site. -/
theorem tensor_pauli_pair_moment_norm_le (n : ℕ) : ‖tensorPauliPairMoment n‖ ≤ (3 : ℝ)^n := by
  rw [tensor_pauli_pair_factor, l2_norm_relabelGate, tensor_entry_norm]
  simpa using pow_le_pow_left₀ (norm_nonneg localPauliPairMoment)
    local_pauli_pair_moment_norm_le n

/-- The expectation of the squared shadow under the actual Born record law. -/
def tensorBornSecondMoment (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) : Operator (2^n) :=
  ∑ o : Fin n → Fin 3 × Bool, ((tensorPauliLaw n ρ hρ).prob o : ℂ) • (tensorPauliSnapshot n o)^2

/-- Tracing the joint pairing against any two-register product input contracts the first
register to the experimental Born probabilities. -/
private theorem tensor_pair_trace (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ)
    (A : Operator (2^n)) :
    Matrix.trace (tensorBornSecondMoment n ρ hρ * A) =
      Matrix.trace (tensorPauliPairMoment n * (ρ ⊗ₖ A)) := by
  rw [tensorBornSecondMoment, tensorPauliPairMoment, Finset.sum_mul, Finset.sum_mul,
    Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, tensorPauliLaw_complex_mass,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-- The product of Pauli shadows is Hermitian because each local factor is. -/
theorem tensor_snapshot_self_adjoint (n : ℕ) (o : Fin n → Fin 3 × Bool) :
    (tensorPauliSnapshot n o)ᴴ = tensorPauliSnapshot n o := by
  rw [tensorPauliSnapshot, tensorPauliProduct_conjTranspose]
  congr 1
  funext i
  rw [PauliShadow, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_nsmul, pauliProjector_conjTranspose]

/-- A real combination of the Hermitian squared snapshots with nonnegative weights is positive. -/
private theorem tensor_born_moment_pos (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) :
    (tensorBornSecondMoment n ρ hρ).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro o _
  have hsq : (tensorPauliSnapshot n o ^ 2).PosSemidef := by
    simpa only [pow_two, tensor_snapshot_self_adjoint] using
      Matrix.posSemidef_conjTranspose_mul_self (tensorPauliSnapshot n o)
  exact hsq.smul (by exact_mod_cast (tensorPauliLaw n ρ hρ).nonneg o)

/-- Duality of trace and Euclidean operator norm against a pure-state test on the output. -/
private theorem born_moment_quadratic (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ)
    (ψ : QState (Fin (2^n))) :
    |(Qatlib.Foundations.PureStateMath.Inner ψ (tensorBornSecondMoment n ρ hρ *ᵥ ψ)).re| ≤
      (3 : ℝ)^n * ∑ i, ‖ψ i‖^2 := by
  have hp : (ρ ⊗ₖ outerProduct ψ).PosSemidef := hρ.1.kronecker (outerProduct_posSemidef ψ)
  have hmass : Matrix.traceNorm (ρ ⊗ₖ outerProduct ψ) = ∑ i, ‖ψ i‖^2 := by
    have h := hp.traceNorm_eq_trace
    rw [Matrix.trace_kronecker, hρ.2, one_mul, trace_outerProduct] at h
    exact Complex.ofReal_injective h
  rw [← Qatlib.Concepts.InstrumentCore.PovmBridge.trace_mul_outerProduct, tensor_pair_trace]
  calc
    _ ≤ ‖Matrix.trace (tensorPauliPairMoment n * (ρ ⊗ₖ outerProduct ψ))‖ :=
      Complex.abs_re_le_norm _
    _ ≤ Matrix.traceNorm (tensorPauliPairMoment n * (ρ ⊗ₖ outerProduct ψ)) :=
      Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖tensorPauliPairMoment n‖ * Matrix.traceNorm (ρ ⊗ₖ outerProduct ψ) :=
      Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ _ := by
      rw [← hmass]
      exact mul_le_mul_of_nonneg_right (tensor_pauli_pair_moment_norm_le n) (Matrix.traceNorm_nonneg _)

/-- A uniform absolute quadratic-form bound for a Hermitian matrix controls its operator norm. -/
private theorem euclidean_opNorm_le_of_abs_quad {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.IsHermitian) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ ψ : QState I, |(Inner ψ (M *ᵥ ψ)).re| ≤ B * ∑ i, ‖ψ i‖^2) :
    ‖M‖ ≤ B := by
  change ‖Matrix.toEuclideanCLM (𝕜:=ℂ) M‖ ≤ B
  have hs : (Matrix.toEuclideanCLM (𝕜:=ℂ) M : EuclideanSpace ℂ I →ₗ[ℂ]
      EuclideanSpace ℂ I).IsSymmetric := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have he (x : EuclideanSpace ℂ I) :
      (Matrix.toEuclideanCLM (𝕜:=ℂ) M).reApplyInnerSelf x =
        (Inner (WithLp.ofLp x) (M *ᵥ WithLp.ofLp x)).re := by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, inner_re_symm]
    simp only [PiLp.inner_apply, RCLike.inner_apply', Qatlib.Foundations.PureStateMath.inner_apply]
    congr 1
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hs]
  apply ciSup_le
  intro x
  by_cases hx : x = 0
  · simpa only [hx, ContinuousLinearMap.rayleighQuotient_apply_zero, abs_zero] using hB
  · have hp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    change |(Matrix.toEuclideanCLM (𝕜:=ℂ) M).reApplyInnerSelf x / ‖x‖^2| ≤ B
    rw [abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    rw [he, EuclideanSpace.norm_sq_eq x]
    exact h (WithLp.ofLp x)

/-- The true uncentered matrix second moment is at most three per measured qubit in
Euclidean operator norm. This applies to every density, including entangled states. -/
theorem tensor_born_second_moment_norm_le (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) :
    ‖tensorBornSecondMoment n ρ hρ‖ ≤ (3 : ℝ)^n :=
  euclidean_opNorm_le_of_abs_quad _ (tensor_born_moment_pos n ρ hρ).isHermitian _ (by positivity)
    (born_moment_quadratic n ρ hρ)

/-- The true second moment around the tensor Pauli Born expectation, which equals the input. -/
def tensorBornCenteredMoment (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) :
    Operator (2^n) :=
  ∑ o : Fin n → Fin 3 × Bool,
    ((tensorPauliLaw n ρ hρ).prob o : ℂ) • (tensorPauliSnapshot n o - ρ)^2

/-- The centered second moment is the uncentered second moment minus the square of the mean. -/
theorem tensor_born_centered_moment_eq (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) :
    tensorBornCenteredMoment n ρ hρ = tensorBornSecondMoment n ρ hρ - ρ^2 := by
  let p (o : Fin n → Fin 3 × Bool) : ℂ := ((tensorPauliLaw n ρ hρ).prob o : ℂ)
  have hmean : ∑ o, p o • tensorPauliSnapshot n o = ρ :=
    tensor_pauli_snapshot_reconstructs_entangled_input n ρ hρ
  have hright : ∑ o, p o • (tensorPauliSnapshot n o * ρ) = ρ * ρ := by
    simp_rw [← Matrix.smul_mul]
    rw [← Finset.sum_mul, hmean]
  have hleft : ∑ o, p o • (ρ * tensorPauliSnapshot n o) = ρ * ρ := by
    simp_rw [← Matrix.mul_smul]
    rw [← Finset.mul_sum, hmean]
  have hconst : ∑ o, p o • (ρ * ρ) = ρ * ρ := by
    rw [← Finset.sum_smul]
    dsimp only [p]
    rw [← Complex.ofReal_sum, (tensorPauliLaw n ρ hρ).sum_one, Complex.ofReal_one, one_smul]
  change (∑ o, p o • (tensorPauliSnapshot n o - ρ)^2) =
    (∑ o, p o • (tensorPauliSnapshot n o)^2) - ρ^2
  simp only [pow_two, sub_mul, mul_sub, smul_sub, Finset.sum_sub_distrib]
  rw [hright, hleft, hconst, sub_self, sub_zero]

/-- Finite Born averages of centered Hermitian squares are positive semidefinite. -/
private theorem tensor_born_centered_moment_pos (n : ℕ) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) : (tensorBornCenteredMoment n ρ hρ).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro o _
  have hs : (tensorPauliSnapshot n o - ρ)ᴴ = tensorPauliSnapshot n o - ρ := by
    rw [Matrix.conjTranspose_sub, tensor_snapshot_self_adjoint, hρ.1.isHermitian.eq]
  have hsq : ((tensorPauliSnapshot n o - ρ)^2).PosSemidef := by
    simpa only [pow_two, hs] using
      Matrix.posSemidef_conjTranspose_mul_self (tensorPauliSnapshot n o - ρ)
  exact hsq.smul (by exact_mod_cast (tensorPauliLaw n ρ hρ).nonneg o)

/-- Centering preserves the bound of three per qubit for every physical input. -/
theorem tensor_born_centered_moment_norm_le (n : ℕ) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) : ‖tensorBornCenteredMoment n ρ hρ‖ ≤ (3 : ℝ)^n := by
  let C := tensorBornCenteredMoment n ρ hρ
  let M := tensorBornSecondMoment n ρ hρ
  have hc := tensor_born_centered_moment_pos n ρ hρ
  apply euclidean_opNorm_le_of_abs_quad C hc.isHermitian _ (by positivity)
  intro ψ
  have hC : 0 ≤ (Inner ψ (C *ᵥ ψ)).re :=
    (Complex.nonneg_iff.mp (hc.dotProduct_mulVec_nonneg ψ)).1
  have hsq : (ρ^2).PosSemidef := by
    simpa only [pow_two, hρ.1.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self ρ
  have hsub : 0 ≤ (Inner ψ (ρ^2 *ᵥ ψ)).re :=
    (Complex.nonneg_iff.mp (hsq.dotProduct_mulVec_nonneg ψ)).1
  have henergy : (Inner ψ (C *ᵥ ψ)).re =
      (Inner ψ (M *ᵥ ψ)).re - (Inner ψ (ρ^2 *ᵥ ψ)).re := by
    simp only [← Qatlib.Concepts.InstrumentCore.PovmBridge.trace_mul_outerProduct]
    rw [show C = M - ρ^2 from tensor_born_centered_moment_eq n ρ hρ,
      Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  calc
    |(Inner ψ (C *ᵥ ψ)).re| = (Inner ψ (M *ᵥ ψ)).re - (Inner ψ (ρ^2 *ᵥ ψ)).re := by
      rw [abs_of_nonneg hC, henergy]
    _ ≤ (Inner ψ (M *ᵥ ψ)).re := sub_le_self _ hsub
    _ ≤ |(Inner ψ (M *ᵥ ψ)).re| := le_abs_self _
    _ ≤ _ := born_moment_quadratic n ρ hρ ψ

end Qatlib.Papers.ManyBodyLearn21.GroundLearning
