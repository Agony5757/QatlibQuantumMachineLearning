/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.AccessModel.ActualAccess
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.LocalCapability
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality

@[expose] public section

/-!
# Finite phase averaging for controlled preparation queries

Remark 3.5 of [TangWright2025] cites
[Are controlled unitaries helpful?, Theorem 1.1](https://arxiv.org/abs/2508.00055v1).
The finite phase version requires `n < q`. The same phase is applied to the
oracle at every controlled call. This module specifies the cited conversion
as an output-density hypothesis and proves how it transports amplification
and estimation to ordinary forward queries with the same count.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpInvReqTang26.AccessModel

/-- Place the control bit in the workspace beside the original auxiliary register. -/
def controlledPreparationLayout (I A : Type) : (Bool × (I × A)) ≃ I × (Bool × A) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

section ControlledPreparation

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Genuine controlled access to the forward preparation oracle, with the
identity on the control-zero branch and on the original workspace. -/
def controlledPreparationQuery (X : Matrix I I ℂ) :
    Matrix (I × (Bool × A)) (I × (Bool × A)) ℂ :=
  relabelGate (controlledPreparationLayout I A) (ControlledGate (preparationQuery (A := A) X))

/-- Controlled forward access is unitary for each unitary preparation oracle. -/
theorem controlled_preparation_query_unitary (X : Matrix I I ℂ) (hX : Xᴴ * X = 1) :
    controlledPreparationQuery (A := A) X ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.submatrix_equiv_mem_unitary.mpr
  apply controlledGate_unitary
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose]
  exact preparationQuery_unitary X hX

/-- Interpret the specified interleavings as a word with one controlled
forward slot between consecutive gates. -/
def controlledPreparationCircuit (Alg : PreparationAlgorithm I (Bool × A)) :
    ℕ → Circuit (I × (Bool × A))
  | 0 => [.gate (Alg.step 0)]
  | n + 1 => controlledPreparationCircuit Alg n ++ [.query, .gate (Alg.step (n + 1))]

/-- A controlled preparation word contains exactly the designated number
of controlled forward slots. -/
theorem controlled_preparation_circuit_queries (Alg : PreparationAlgorithm I (Bool × A)) (n : ℕ) :
    QueryCount (controlledPreparationCircuit Alg n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [controlledPreparationCircuit, queryCount_append, ih]

/-- The explicit gates of the controlled preparation word are unitary. -/
theorem controlled_preparation_circuit_unitary (Alg : PreparationAlgorithm I (Bool × A))
    (n : ℕ) : IsUnitaryCircuit (controlledPreparationCircuit Alg n) := by
  have hStep (j : ℕ) : Alg.step j ∈ Matrix.unitaryGroup _ ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr (by
      simpa only [Matrix.star_eq_conjTranspose] using Alg.hstep j)
  induction n with
  | zero => simp [controlledPreparationCircuit, hStep]
  | succ n ih => simp [controlledPreparationCircuit, isUnitaryCircuit_append, ih, hStep]

/-- Execute the whole controlled word on one preparation unitary. -/
def controlledPreparationRun (Alg : PreparationAlgorithm I (Bool × A)) (X : Matrix I I ℂ)
    (n : ℕ) : QState (I × (Bool × A)) :=
  Run (controlledPreparationQuery X) (controlledPreparationCircuit Alg n) Alg.init

/-- Reduce the controlled preparation output to the data register. -/
def controlledPreparationOutput (Alg : PreparationAlgorithm I (Bool × A)) (X : Matrix I I ℂ)
    (n : ℕ) : Matrix I I ℂ :=
  fun i j => ∑ a, controlledPreparationRun Alg X n (i, a) *
    star (controlledPreparationRun Alg X n (j, a))

/-- The trace-distance amplification guarantee with genuine controlled
forward access and the source amplitude promise. -/
def SolvesControlledAmplification (Alg : PreparationAlgorithm I (Bool × A))
    (n : ℕ) (aStar : ℝ) : Prop :=
  ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
    aStar ≤ preparationAmplitude Alg.start Alg.goodData X →
    0 < preparationAmplitude Alg.start Alg.goodData X →
    (controlledPreparationOutput Alg X n -
      Matrix.vecMulVec (preparationGoodVector Alg.start Alg.goodData X)
        (star (preparationGoodVector Alg.start Alg.goodData X))).traceNorm / 2 ≤ 0.01

/-- The additive-error Born guarantee with genuine controlled forward access. -/
def SolvesControlledEstimation (Alg : PreparationAlgorithm I (Bool × A))
    (n : ℕ) (eps : ℝ) : Prop :=
  ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
    0.99 ≤ ∑ y : I × (Bool × A),
      if |Alg.value y - preparationAmplitude Alg.start Alg.goodData X| < eps then
        ‖controlledPreparationRun Alg X n y‖ ^ 2 else 0

/-- The finite-group conversion output from the cited decontrol theorem.
The forward word has the ordinary oracle at each of its `n` slots. The
output matrix is taken on the original registers after discarding only the
new workspace. Each term uses one phase for the entire controlled word. -/
structure ForwardDecontrolResult (Alg : PreparationAlgorithm I (Bool × A))
    (n q : ℕ) (hq : 0 < q) where
  anc : ℕ
  extra : ℕ
  workspace : ((Bool × A) × Fin extra) ≃ Fin anc
  forward : PreparationAlgorithm I (Fin anc)
  start_eq : forward.start = Alg.start
  good_eq : forward.goodData = Alg.goodData
  value_eq : ∀ (y : I × (Bool × A)) (t : Fin extra),
    forward.value (y.1, workspace (y.2, t)) = Alg.value y
  output_eq : ∀ (X : Matrix I I ℂ), Xᴴ * X = 1 → ∀ (u v : I × (Bool × A)),
    (∑ t : Fin extra, preparationRun forward X n (u.1, workspace (u.2, t)) *
      star (preparationRun forward X n (v.1, workspace (v.2, t)))) =
      ∑ k : Fin q, ((mu0 q hq).prob k : ℂ) *
        (controlledPreparationRun Alg (phase q k • X) n u *
          star (controlledPreparationRun Alg (phase q k • X) n v))

end ControlledPreparation

/-- The cited finite-phase conversion for forward queries, with phase
group order strictly larger than the number of controlled calls. -/
def FinitePhaseForwardDecontrol : Prop :=
  ∀ (I A : Type) [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (Alg : PreparationAlgorithm I (Bool × A)) (n q : ℕ) (hnq : n < q),
    Nonempty (ForwardDecontrolResult Alg n q (Nat.zero_lt_of_lt hnq))

section PhaseInvariance

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A unit-modulus scalar cancels against its conjugate. -/
private theorem phase_star_mul (φ : ℂ) (hφ : ‖φ‖ = 1) : star φ * φ = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hφ]
  norm_num

/-- A global phase leaves the unitarity equation of a preparation oracle unchanged. -/
theorem phased_preparation_unitary (φ : ℂ) (hφ : ‖φ‖ = 1)
    (X : Matrix I I ℂ) (hX : Xᴴ * X = 1) : (φ • X)ᴴ * (φ • X) = 1 := by
  rw [Matrix.conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    phase_star_mul φ hφ, one_smul, hX]

omit [DecidableEq I] in
/-- Global phase leaves the good-state amplitude and its promise unchanged. -/
theorem preparation_amplitude_phase (start : I) (good : I → Bool)
    (φ : ℂ) (hφ : ‖φ‖ = 1) (X : Matrix I I ℂ) :
    preparationAmplitude start good (φ • X) = preparationAmplitude start good X := by
  simp only [preparationAmplitude, preparationGoodMass, Matrix.smul_apply, smul_eq_mul,
    norm_mul, hφ, one_mul]

omit [DecidableEq I] in
/-- A global phase multiplies the normalized good vector by the same phase. -/
theorem preparation_good_vector_phase (start : I) (good : I → Bool)
    (φ : ℂ) (hφ : ‖φ‖ = 1) (X : Matrix I I ℂ) (i : I) :
    preparationGoodVector start good (φ • X) i =
      φ * preparationGoodVector start good X i := by
  simp only [preparationGoodVector, preparation_amplitude_phase start good φ hφ,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp [mul_div_assoc]

omit [DecidableEq I] in
/-- The ideal good-state projector in the amplification contract is invariant
under a global phase. -/
theorem preparation_good_projector_phase (start : I) (good : I → Bool)
    (φ : ℂ) (hφ : ‖φ‖ = 1) (X : Matrix I I ℂ) :
    Matrix.vecMulVec (preparationGoodVector start good (φ • X))
        (star (preparationGoodVector start good (φ • X))) =
      Matrix.vecMulVec (preparationGoodVector start good X)
        (star (preparationGoodVector start good X)) := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, preparation_good_vector_phase start good φ hφ,
    star_mul]
  calc
    _ = (star φ * φ) * (preparationGoodVector start good X i *
          star (preparationGoodVector start good X j)) := by ring
    _ = _ := by rw [phase_star_mul φ hφ, one_mul]

end PhaseInvariance

section Transport

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {Alg : PreparationAlgorithm I (Bool × A)} {n q : ℕ} {hq : 0 < q}

/-- Discarding the original workspace as well gives the finite phase
average on the data register alone. -/
theorem decontrolled_preparation_output (W : ForwardDecontrolResult Alg n q hq)
    (X : Matrix I I ℂ) (hX : Xᴴ * X = 1) :
    preparationOutput W.forward X n =
      ∑ k : Fin q, ((mu0 q hq).prob k : ℂ) •
        controlledPreparationOutput Alg (phase q k • X) n := by
  ext i j
  simp only [preparationOutput, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, controlledPreparationOutput]
  let g (a : Fin W.anc) := preparationRun W.forward X n (i, a) *
    star (preparationRun W.forward X n (j, a))
  calc
    (∑ a : Fin W.anc, g a) = ∑ a : (Bool × A) × Fin W.extra, g (W.workspace a) :=
      (W.workspace.sum_comp g).symm
    _ = ∑ a : Bool × A, ∑ t : Fin W.extra, g (W.workspace (a, t)) :=
      Fintype.sum_prod_type _
    _ = ∑ a : Bool × A, ∑ k : Fin q, ((mu0 q hq).prob k : ℂ) *
          (controlledPreparationRun Alg (phase q k • X) n (i, a) *
            star (controlledPreparationRun Alg (phase q k • X) n (j, a))) :=
      Finset.sum_congr rfl fun a _ => W.output_eq X hX (i, a) (j, a)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Recover the marginal Born probability of each original outcome by
taking the corresponding diagonal entry of the averaged density matrix. -/
theorem decontrolled_outcome_born (W : ForwardDecontrolResult Alg n q hq)
    (X : Matrix I I ℂ) (hX : Xᴴ * X = 1) (y : I × (Bool × A)) :
    (∑ t : Fin W.extra, ‖preparationRun W.forward X n (y.1, W.workspace (y.2, t))‖ ^ 2) =
      ∑ k : Fin q, (mu0 q hq).prob k * ‖controlledPreparationRun Alg (phase q k • X) n y‖ ^ 2 := by
  have hz (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  have hh := congrArg Complex.re (W.output_eq X hX y y)
  simpa only [hz, Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] using hh

/-- Finite phase averaging preserves the estimator's success probability
lower bound because the correct outcome set does not change with phase. -/
theorem decontrolled_solves_estimation (W : ForwardDecontrolResult Alg n q hq)
    (eps : ℝ) (hAlg : SolvesControlledEstimation Alg n eps) :
    SolvesEstimation W.forward n eps := by
  intro X hX
  let E (y : I × (Bool × A)) : Prop :=
    |Alg.value y - preparationAmplitude Alg.start Alg.goodData X| < eps
  let v (y : I × (Bool × A)) (t : Fin W.extra) :=
    ‖preparationRun W.forward X n (y.1, W.workspace (y.2, t))‖ ^ 2
  let s (k : Fin q) (y : I × (Bool × A)) :=
    ‖controlledPreparationRun Alg (phase q k • X) n y‖ ^ 2
  let p := mu0 q hq
  let swap := (Equiv.prodAssoc I (Bool × A) (Fin W.extra)).trans
    (Equiv.prodCongr (Equiv.refl I) W.workspace)
  have hAvg (k : Fin q) : 0.99 ≤ ∑ y, if E y then s k y else 0 := by
    have h := hAlg (phase q k • X) (phased_preparation_unitary _ (norm_phase q k) X hX)
    rw [preparation_amplitude_phase _ _ _ (norm_phase q k)] at h
    exact h
  rw [W.start_eq, W.good_eq]
  have hRead :
      (∑ x : I × Fin W.anc,
        if |W.forward.value x - preparationAmplitude Alg.start Alg.goodData X| < eps
          then ‖preparationRun W.forward X n x‖ ^ 2 else 0) =
        ∑ y : I × (Bool × A), ∑ t : Fin W.extra, if E y then v y t else 0 := by
    rw [← swap.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro t _
    change (if |W.forward.value (y.1, W.workspace (y.2, t)) -
        preparationAmplitude Alg.start Alg.goodData X| < eps then v y t else 0) = _
    rw [W.value_eq]
  rw [hRead]
  have hs (y : I × (Bool × A)) :
      (∑ t : Fin W.extra, if E y then v y t else 0) =
        ∑ k : Fin q, p.prob k * (if E y then s k y else 0) := by
    by_cases hy : E y
    · simpa only [ite_eq_left hy] using decontrolled_outcome_born W X hX y
    · simp [hy]
  simp_rw [hs]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ = ∑ k : Fin q, p.prob k * 0.99 := by rw [← Finset.sum_mul, p.sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hAvg k) (p.nonneg k)

/-- Finite phase averaging preserves the trace-distance bound for the
same amplitude promise and the same ideal good-state projector. -/
theorem decontrolled_solves_amplification (W : ForwardDecontrolResult Alg n q hq)
    (aStar : ℝ) (hAlg : SolvesControlledAmplification Alg n aStar) :
    SolvesAmplification W.forward n aStar := by
  intro X hX ha hpos
  rw [W.start_eq, W.good_eq] at ha hpos ⊢
  let p := mu0 q hq
  let G := preparationGoodVector Alg.start Alg.goodData X
  let M := Matrix.vecMulVec G (star G)
  let ρ (k : Fin q) := controlledPreparationOutput Alg (phase q k • X) n
  have hClose (k : Fin q) : (ρ k - M).traceNorm ≤ 0.02 := by
    have hφ := norm_phase q k
    have hAmplitude := preparation_amplitude_phase Alg.start Alg.goodData (phase q k) hφ X
    have h := hAlg (phase q k • X) (phased_preparation_unitary _ hφ X hX)
      (hAmplitude.symm ▸ ha) (hAmplitude.symm ▸ hpos)
    rw [preparation_good_projector_phase Alg.start Alg.goodData _ hφ] at h
    change (ρ k - M).traceNorm / 2 ≤ 0.01 at h
    linarith
  have hconst : (∑ k : Fin q, (p.prob k : ℂ) • M) = M := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_one, Complex.ofReal_one, one_smul]
  rw [decontrolled_preparation_output W X hX]
  change ((∑ k : Fin q, (p.prob k : ℂ) • ρ k) - M).traceNorm / 2 ≤ 0.01
  have heq : (∑ k : Fin q, (p.prob k : ℂ) • ρ k) - M =
      ∑ k : Fin q, (p.prob k : ℂ) • (ρ k - M) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hconst]
  rw [heq]
  have hbound := traceNorm_probability_sum_le p.prob p.nonneg p.sum_one
    (fun k => ρ k - M) 0.02 hClose
  linarith

end Transport

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
