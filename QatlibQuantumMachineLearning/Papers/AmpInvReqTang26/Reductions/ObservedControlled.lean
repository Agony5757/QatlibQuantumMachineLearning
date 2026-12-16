/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledDecontrol
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ObservedEstimation

@[expose] public section

/-!
# Finite measured circuits with controlled preparation queries

Theorem 1.4 and Theorem 1.5 of [TangWright2025] allow controlled forward
queries. Here we treat the data and control as one oracle register while
recording the intermediate measurements and padding the query budget.
A change of basis labels then restores the original data register and
puts the control back in the workspace of the fixed controlled word.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Concepts.QueryComplexity.DegreeMethod
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped Kronecker

section OracleCoordinates

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] in
/-- The genuine controlled oracle on the joint data and control register. -/
def controlledDataOracle (X : Matrix I I ℂ) : Matrix (I × Bool) (I × Bool) ℂ :=
  relabelGate (Equiv.prodComm Bool I) (ControlledGate X)

omit [Fintype A] [DecidableEq A] in
/-- A unitary preparation oracle gives a unitary controlled data oracle. -/
theorem controlled_data_oracle_unitary (X : Matrix I I ℂ) (hX : Xᴴ * X = 1) :
    controlledDataOracle X ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.submatrix_equiv_mem_unitary.mpr
  apply controlledGate_unitary
  exact Matrix.mem_unitaryGroup_iff'.mpr (by simpa only [Matrix.star_eq_conjTranspose] using hX)

omit [Fintype I] [Fintype A] in
/-- Viewing the control as part of the oracle register gives the same
query matrix as viewing it as part of the auxiliary register. -/
theorem controlled_data_query_relabel (X : Matrix I I ℂ) :
    relabelGate (Equiv.prodAssoc I Bool A) (preparationQuery (controlledDataOracle X)) =
      controlledPreparationQuery (A := A) X := by
  ext ⟨i, b, a⟩ ⟨j, c, a'⟩
  cases b <;> cases c <;>
    simp [relabelGate, Matrix.reindex_apply, controlledDataOracle, controlledPreparationQuery,
      preparationQuery, controlledPreparationLayout, ControlledGate, BlockDiag, Matrix.one_apply,
      Prod.mk.injEq, mul_ite]
  split_ifs <;> simp_all

/-- Move the control of a fixed word into the auxiliary factors and retain
the preparation input and good predicate on the original data space. -/
def associateControlledPreparation (Alg : PreparationAlgorithm (I × Bool) A)
    (start : I) (good : I → Bool) : PreparationAlgorithm I (Bool × A) where
  start := start
  goodData := good
  init := relabelState (Equiv.prodAssoc I Bool A) Alg.init
  hinit := normalized_relabelState _ Alg.hinit
  step t := relabelGate (Equiv.prodAssoc I Bool A) (Alg.step t)
  hstep t := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.mem_unitaryGroup_iff']
    apply Matrix.submatrix_equiv_mem_unitary.mpr
    exact Matrix.mem_unitaryGroup_iff'.mpr (by simpa only [Matrix.star_eq_conjTranspose] using Alg.hstep t)
  value := Alg.value ∘ (Equiv.prodAssoc I Bool A).symm

/-- The associated word uses the genuine controlled query at every slot
and executes the same state on the reassociated basis. -/
theorem associate_controlled_preparation_run (Alg : PreparationAlgorithm (I × Bool) A)
    (start : I) (good : I → Bool) (X : Matrix I I ℂ) (n : ℕ) :
    controlledPreparationRun (associateControlledPreparation Alg start good) X n =
      relabelState (Equiv.prodAssoc I Bool A) (preparationRun Alg (controlledDataOracle X) n) := by
  let e := Equiv.prodAssoc I Bool A
  let B := associateControlledPreparation Alg start good
  change controlledPreparationRun B X n = relabelState e _
  induction n with
  | zero => exact applyGate_relabelGate e (Alg.step 0) Alg.init
  | succ n ih =>
    unfold controlledPreparationRun at ih ⊢
    rw [controlledPreparationCircuit, run_append, ih]
    change ApplyGate (relabelGate e (Alg.step (n + 1)))
      (ApplyGate (controlledPreparationQuery X) (relabelState e (preparationRun Alg (controlledDataOracle X) n))) = _
    rw [← controlled_data_query_relabel, applyGate_relabelGate, applyGate_relabelGate]
    rfl

end OracleCoordinates

section ObservedReadout

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- The original observed output reduced to the data, tracing out the
control and workspace and summing over all recorded histories. -/
def observedControlledOutput (X : Matrix I I ℂ) (P : ObservedCircuit ((I × Bool) × W))
    (ψ : QState ((I × Bool) × W)) : Matrix I I ℂ :=
  fun i j => ∑ b : Bool, observedPreparationOutput (controlledDataOracle X) P ψ (i, b) (j, b)

/-- A bounded finite observed controlled circuit compiles to exactly the
budgeted number of genuine controlled calls and preserves its entire
reduced output on every input meeting the bound. -/
theorem observed_controlled_preparation_output (P : ObservedCircuit ((I × Bool) × W))
    (hP : observedWellFormed P) (ψ : QState ((I × Bool) × W)) (hψ : Normalized ψ)
    (start : I) (good : I → Bool) (n : ℕ) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm I (Bool × Fin anc)),
      Alg.start = start ∧ Alg.goodData = good ∧ QueryCount (controlledPreparationCircuit Alg n) = n ∧
      ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
        (∀ p ∈ observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ, n ≤ p.1 → p.2 = 0) →
        controlledPreparationOutput Alg X n = observedControlledOutput X P ψ := by
  let H := Fin (observedTreeNodes (truncateObservedQueries P n) + 1)
  let start' : I × Bool := (start, false)
  let spare : QState (I × Bool) := Qatlib.Foundations.PureStateMath.Ket start'
  have hs : Normalized spare := normalized_ket start'
  obtain ⟨C, hC, hCount, hOutput⟩ := observed_forward_same_output_on_promise P hP n
  let init : QState ((I × Bool) × (W × H × (I × Bool))) :=
    fun z => if z.2.2.1 = 0 then spare z.2.2.2 * ψ (z.1, z.2.1) else 0
  have hinit : Normalized init := by
    have h := normalized_relabelState (spareLayout (I × Bool) W H)
      (normalized_tensorState (normalized_tensorState hψ (normalized_ket (0 : H))) hs)
    convert h using 1
    funext ⟨j, w, h, s⟩
    by_cases h0 : h = 0
    · simp [init, relabelState, spareLayout, TensorState, Qatlib.Foundations.PureStateMath.Ket, h0, mul_comm]
    · simp [init, relabelState, spareLayout, TensorState, Qatlib.Foundations.PureStateMath.Ket, h0]
  let R := forwardPreparationOfWord C hC init hinit start' (fun x => good x.1)
  let e := Fintype.equivFin (W × H × (I × Bool))
  let A := reindexPreparationWorkspace e R
  let Alg := associateControlledPreparation A start good
  refine ⟨_, Alg, rfl, rfl, controlled_preparation_circuit_queries Alg n, ?_⟩
  intro X hX hcap
  let Y := controlledDataOracle X
  have hRun : preparationRun R Y n = Run (preparationQuery Y) C init :=
    (congrArg (preparationRun R Y) hCount.symm).trans
      (forward_preparation_of_word_run C hC init hinit start' (fun x => good x.1) Y)
  have hR : preparationOutput R Y n = observedPreparationOutput Y P ψ := by
    ext i j
    simp only [preparationOutput, hRun, Fintype.sum_prod_type, observedPreparationOutput]
    simpa only [Fintype.sum_prod_type] using
      hOutput Y (controlled_data_oracle_unitary X hX) ψ spare hs hcap i j
  have hA : preparationOutput A Y n = observedPreparationOutput Y P ψ :=
    (reindex_preparation_workspace_output e R Y n).trans hR
  ext i j
  simp only [Alg, controlledPreparationOutput, associate_controlled_preparation_run,
    Fintype.sum_prod_type, relabelState_apply, Equiv.prodAssoc_symm_apply, observedControlledOutput]
  exact Finset.sum_congr rfl fun b _ => congrFun (congrFun hA (i, b)) (j, b)

/-- The fixed controlled word keeps the complete distribution of a real
readout label, including dependence on the original measurement history. -/
theorem observed_controlled_preparation_readout (P : ObservedCircuit ((I × Bool) × W))
    (hP : observedWellFormed P) (ψ : QState ((I × Bool) × W)) (hψ : Normalized ψ)
    (start : I) (good : I → Bool) (n : ℕ) (label : Bool → List (ℕ × ℕ) → (I × Bool) × W → ℝ) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm I (Bool × Fin anc)),
      Alg.start = start ∧ Alg.goodData = good ∧ QueryCount (controlledPreparationCircuit Alg n) = n ∧
      ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
        (∀ p ∈ observedQueryVisits (preparationQuery (controlledDataOracle X)) P ψ, n ≤ p.1 → p.2 = 0) →
        ∀ f : ℝ → ℝ,
          (∑ z, f (Alg.value z) * ‖controlledPreparationRun Alg X n z‖ ^ 2) =
            observedBornScore (preparationQuery (controlledDataOracle X)) P ψ
              (fun b hist x => f (label b hist x)) := by
  obtain ⟨anc, A, _, _, hRead⟩ :=
    observed_estimation_preparation_readout P hP ψ hψ (start, false) (fun x => good x.1) n label
  let e := Equiv.prodAssoc I Bool (Fin anc)
  let Alg := associateControlledPreparation A start good
  refine ⟨anc, Alg, rfl, rfl, controlled_preparation_circuit_queries Alg n, ?_⟩
  intro X hX hcap f
  let Y := controlledDataOracle X
  have hY : Yᴴ * Y = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (controlled_data_oracle_unitary X hX)
  calc
    _ = ∑ z : (I × Bool) × Fin anc, f (A.value z) * ‖preparationRun A Y n z‖ ^ 2 := by
      rw [associate_controlled_preparation_run]
      exact e.symm.sum_comp (fun z => f (A.value z) * ‖preparationRun A Y n z‖ ^ 2)
    _ = _ := hRead Y hY hcap f

end ObservedReadout

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
