/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraCleanInverse

@[expose] public section

/-!
# Unitary reversal alongside a reference register

The clean forward inverter can act on data that is entangled with an
untouched register. The count depends only on the active data dimension.
This is the substitution used by the ordinary forward comparison in
[Tang–Wright](https://arxiv.org/abs/2507.23787v2), Section 1.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.GateVocabulary.GateVocab
  (relabelCircuit relabelCircuit_legality_resources run_relabelCircuit_readout)
open Qatlib.Concepts.QspSimulation.Achievability (WellFormedAdjointCircuit)
open Qatlib.Concepts.QuditTeleport.TeleportCore (relabelGate_conjTranspose)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState applyGate_relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- On arbitrary data-reference inputs, the actual inverse word keeps
its forward count, restores its private work and keeps the reference
untouched, including the original entanglement. -/
theorem qura_referenced_clean_inverse (n : ℕ) (R : Type) [Fintype R] [DecidableEq R] :
    let I := ZMod (n + 2)
    ∃ C : Circuit ((R × I) × QuraAux n),
      IsUnitaryCircuit C ∧ QueryCount C = quraQueryBudget (n + 2) ∧
      ∀ (X : Matrix I I ℂ), X ∈ Matrix.unitaryGroup _ ℂ → ∃ φ : ℂ, ‖φ‖ = 1 ∧
        ∀ v : QState (R × I),
          Run ((TensorGate (1 : Matrix R R ℂ) X) ⊗ₖ (1 : Matrix (QuraAux n) _ ℂ)) C
            (TensorState v (quraCleanAncilla n)) =
          φ • TensorState ((TensorGate (1 : Matrix R R ℂ) X)ᴴ *ᵥ v) (quraCleanAncilla n) := by
  let I := ZMod (n + 2)
  let A := QuraAux n
  let instData : DecidableEq I := inferInstanceAs (DecidableEq (ZMod (n + 2)))
  let instAux : DecidableEq A := inferInstanceAs (DecidableEq (QuraAux n))
  let anc := quraCleanAncilla n
  let e : R × (I × A) ≃ (R × I) × A := (Equiv.prodAssoc R I A).symm
  obtain ⟨C, hC, hq, hInv⟩ := qura_clean_forward_inverse n
  let C' := attachSpectator R C
  have hC' := relabelCircuit_legality_resources e C'
  refine ⟨relabelCircuit e C', hC'.1.mpr (attach_spectator_unitary C hC),
    hC'.2.1.trans ((attach_spectator_query_count C).trans hq), ?_⟩
  intro X hX
  obtain ⟨φ, hφ, hRun⟩ := hInv X hX
  refine ⟨φ, hφ, ?_⟩
  intro v
  let O := TensorGate (1 : Matrix R R ℂ) (TensorGate X (1 : Matrix A A ℂ))
  let w : QState (R × (I × A)) := fun p => v (p.1, p.2.1) * anc p.2.2
  have hO : relabelGate e O = (TensorGate (1 : Matrix R R ℂ) X) ⊗ₖ (1 : Matrix A A ℂ) := by
    ext ⟨⟨r, i⟩, a⟩ ⟨⟨s, j⟩, b⟩
    change (1 : Matrix R R ℂ) r s * (X i j * (1 : Matrix A A ℂ) a b) =
      ((1 : Matrix R R ℂ) r s * X i j) * (1 : Matrix A A ℂ) a b
    exact (mul_assoc _ _ _).symm
  have hAdj : (TensorGate (1 : Matrix R R ℂ) X)ᴴ =
      TensorGate (1 : Matrix R R ℂ) Xᴴ := by
    unfold TensorGate
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have h := (run_relabelCircuit_readout e O C' w ∅).1
  have ha := attach_spectator_inverse X C anc φ hRun v
  change Run O C' w = φ • (fun p => ((TensorGate (1 : Matrix R R ℂ) Xᴴ) *ᵥ v) (p.1, p.2.1) *
    anc p.2.2) at ha
  rw [hO, ha] at h
  rw [hAdj]
  exact h


/-- A basis equivalence can reassociate the active data and spectator
registers without charging for the spectator dimension. -/
theorem qura_relabel_clean_inverse (n : ℕ) {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (e : R × ZMod (n + 2) ≃ J) :
    ∃ C : Circuit (J × QuraAux n),
      IsUnitaryCircuit C ∧ QueryCount C = quraQueryBudget (n + 2) ∧
      ∀ (X : Matrix (ZMod (n + 2)) (ZMod (n + 2)) ℂ), X ∈ Matrix.unitaryGroup _ ℂ →
      ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState J,
        let Y := relabelGate e (TensorGate (1 : Matrix R R ℂ) X)
        Run (Y ⊗ₖ (1 : Matrix (QuraAux n) _ ℂ)) C (TensorState v (quraCleanAncilla n)) =
          φ • TensorState (Yᴴ *ᵥ v) (quraCleanAncilla n) := by
  let A := QuraAux n
  let anc := quraCleanAncilla n
  let f := e.prodCongr (Equiv.refl A)
  obtain ⟨C, hC, hq, hInv⟩ := qura_referenced_clean_inverse n R
  have hRelabel := relabelCircuit_legality_resources f C
  refine ⟨relabelCircuit f C, hRelabel.1.mpr hC, hRelabel.2.1.trans hq, ?_⟩
  intro X hX
  let U := TensorGate (1 : Matrix R R ℂ) X
  let Y := relabelGate e U
  obtain ⟨φ, hφ, hrun⟩ := hInv X hX
  refine ⟨φ, hφ, ?_⟩
  intro v
  let z := relabelState e.symm v
  have hz : relabelState e z = v := by funext j; simp [z, relabelState]
  have hInput (u : QState _) :
      relabelState f (TensorState u anc) = TensorState (relabelState e u) anc := rfl
  have hOracle : relabelGate f (U ⊗ₖ (1 : Matrix A A ℂ)) = Y ⊗ₖ (1 : Matrix A A ℂ) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rfl
  have hPhase (u : QState _) : relabelState f (φ • u) = φ • relabelState f u := rfl
  have hAct := applyGate_relabelGate e Uᴴ z
  rw [hz, ← relabelGate_conjTranspose] at hAct
  have ht := (run_relabelCircuit_readout f (U ⊗ₖ (1 : Matrix A A ℂ))
    C (TensorState z anc) ∅).1
  have hSource : Run (U ⊗ₖ (1 : Matrix A A ℂ)) C (TensorState z anc) =
      φ • TensorState (Uᴴ *ᵥ z) anc := hrun z
  rw [hOracle, hInput, hz, hSource, hPhase, hInput] at ht
  change Yᴴ *ᵥ v = relabelState e (Uᴴ *ᵥ z) at hAct
  rwa [← hAct] at ht


/-- Substituting the clean inverter into the ordinary backward slots of
an algorithm on the data and its reference preserves the full output
density and charges exactly the active-data inverse cost per slot. -/
theorem qura_simulate_referenced_word (n : ℕ) {R J : Type} [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] (e : R × ZMod (n + 2) ≃ J)
    (cs : List (AdjointStep J)) (hcs : WellFormedAdjointCircuit cs) :
    ∃ C : Circuit (J × QuraAux n), IsUnitaryCircuit C ∧
      QueryCount C + inverseCallCount cs =
        adjointQueryCount cs + inverseCallCount cs * quraQueryBudget (n + 2) ∧
      ∀ (X : Matrix (ZMod (n + 2)) (ZMod (n + 2)) ℂ), X ∈ Matrix.unitaryGroup _ ℂ →
      ∀ v : QState J,
        let Y := relabelGate e (TensorGate (1 : Matrix R R ℂ) X)
        let out := Run (Y ⊗ₖ (1 : Matrix (QuraAux n) _ ℂ)) C (TensorState v (quraCleanAncilla n))
        let expect := TensorState (evaluate Y cs *ᵥ v) (quraCleanAncilla n)
        vecMulVec out (star out) = vecMulVec expect (star expect) := by
  obtain ⟨V, hV, hq, hInv⟩ := qura_relabel_clean_inverse n e
  refine ⟨substituteInverseWord V cs, substitute_inverse_word_unitary V hV cs hcs, ?_, ?_⟩
  · rw [substitute_inverse_query_count V cs, hq]
  · intro X hX v
    obtain ⟨φ, hφ, hRun⟩ := hInv X hX
    exact substitute_inverse_density _ (quraCleanAncilla n) V φ hφ hRun cs v

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
