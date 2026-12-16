/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ConjugateWord

@[expose] public section

/-!
# The clean conjugate port on a data and work register

Transport the antisymmetric word to a product register with the
standard oracle on data and identity on work. The basis equivalence
may in particular identify the data with modular labels.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.GateVocabulary.GateVocab
  (relabelCircuit relabelCircuit_legality_resources run_relabelCircuit_readout
   relabelGate_trans relabelGate_mem_unitaryGroup)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState applyGate_relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit

/-- A standard data-only forward oracle implements the exact conjugate
of every special unitary in D-1 calls, with the work state restored. -/
theorem conjugate_forward_port (n : ℕ) {I : Type} [Fintype I] [DecidableEq I]
    (e : Fin (n + 2) ≃ I) :
    ∃ C : Circuit (I × (Fin n → Fin (n + 2))),
      IsUnitaryCircuit C ∧ QueryCount C = n + 1 ∧
      ∀ (U : Matrix I I ℂ), U ∈ Matrix.specialUnitaryGroup I ℂ → ∀ v : QState I,
        Run (TensorGate U 1) C (TensorState v (Ket (fun _ : Fin n => (0 : Fin (n + 2))))) =
          TensorState (U.map star *ᵥ v) (Ket (fun _ : Fin n => (0 : Fin (n + 2)))) := by
  obtain ⟨C, hC, hq, hrun⟩ := conjugate_forward_word n
  let A := Fin n → Fin (n + 2)
  let F := Fin.consEquiv (fun _ : Fin (n + 1) => Fin (n + 2))
  let E : (Fin (n + 1) → Fin (n + 2)) ≃ I × A :=
    F.symm.trans (e.prodCongr (Equiv.refl A))
  let anc : QState A := Ket (fun _ => 0)
  have hCost := relabelCircuit_legality_resources E C
  refine ⟨relabelCircuit E C, hCost.1.mpr hC, hCost.2.1.trans hq, ?_⟩
  intro U hU v
  let V := relabelGate e.symm U
  have hV : V ∈ Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ := by
    obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
    exact Matrix.mem_specialUnitaryGroup_iff.mpr
      ⟨(relabelGate_mem_unitaryGroup e.symm U).2 hu, (Matrix.det_reindex_self e.symm U).trans hd⟩
  have hOracle : relabelGate E (conjugateSiteGate 0 V) = TensorGate U (1 : Matrix A A ℂ) := by
    rw [conjugate_first_port_tensor, relabelGate_trans]
    ext ⟨i, a⟩ ⟨j, b⟩
    change V (e.symm i) (e.symm j) * (1 : Matrix A A ℂ) a b =
      U i j * (1 : Matrix A A ℂ) a b
    simp [V, relabelGate, Matrix.reindex_apply]
  have hSeed (w : QState I) :
      relabelState E (conjugateSeed n *ᵥ relabelState e.symm w) = TensorState w anc := by
    funext ⟨i, a⟩
    change (conjugateSeed n *ᵥ relabelState e.symm w) (Fin.cons (e.symm i) a) =
      w i * anc a
    rw [conjugate_seed_tensor]
    change w (e (e.symm i)) * anc (fun j => a j) = w i * anc a
    rw [Equiv.apply_symm_apply]
  have hMap : V.map star = relabelGate e.symm (U.map star) := rfl
  have hApply : V.map star *ᵥ relabelState e.symm v =
      relabelState e.symm (U.map star *ᵥ v) := by
    exact hMap ▸ applyGate_relabelGate e.symm (U.map star) v
  have hTransport := (run_relabelCircuit_readout E (conjugateSiteGate 0 V) C
    (conjugateSeed n *ᵥ relabelState e.symm v) ∅).1
  rw [hOracle, hSeed, hrun V hV, hApply, hSeed] at hTransport
  exact hTransport

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
