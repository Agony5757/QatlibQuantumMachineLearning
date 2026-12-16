/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraEncoderWord
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraQubitConjugate

@[expose] public section

/-!
# The exact one-query reversal encoder in two dimensions

In the two-dimensional instance of the
[unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1),
the conjugate subroutine needs one forward query and no private
register. The Fourier and Weyl controls act on known gates only.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.QuditTeleport.TeleportCore
  (relabelGate_conjTranspose relabelGate_mul relabelGate_one)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit

/-- Relabel the fixed antisymmetric gate through the canonical residues
without changing its physical action. -/
def reversalQubitSpin : Matrix (ZMod 2) (ZMod 2) ℂ :=
  relabelGate (ZMod.finEquiv 2) qubitAntisymmetricGate

/-- Relabeling a fixed unitary preserves its defining equation. -/
private theorem relabel_qubit_unitary {I J : Type} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (e : I ≃ J) (A : Matrix I I ℂ)
    (hA : A ∈ Matrix.unitaryGroup I ℂ) :
    relabelGate e A ∈ Matrix.unitaryGroup J ℂ := by
  have h : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, relabelGate_conjTranspose,
    relabelGate_mul, h, relabelGate_one]

/-- The relabeled ordinary conjugation word has the same operator
identity on every special unitary of dimension two. -/
private theorem reversal_qubit_spin_identity (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ) :
    reversalQubitSpin * U * reversalQubitSpinᴴ = U.map star := by
  let e : Fin 2 ≃ ZMod 2 := ZMod.finEquiv 2
  let V := relabelGate e.symm U
  obtain ⟨hUu, hUd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
  have hV : V ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_specialUnitaryGroup_iff.mpr
    exact ⟨relabel_qubit_unitary e.symm U hUu, (Matrix.det_reindex_self _ U).trans hUd⟩
  have hCore : qubitAntisymmetricGate * V * qubitAntisymmetricGateᴴ = V.map star := by
    ext i j
    have hv := qubit_conjugate_word_run V hV (Pi.single j (1 : ℂ))
    simp only [qubitConjugateWord, run_gate, run_query, run_nil, ApplyGate,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc] at hv
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hv
    exact congrFun hv i
  have hBack : relabelGate e V = U := by
    ext i j
    simp [relabelGate, V, Matrix.reindex_apply]
  have hMap : relabelGate e (V.map star) = U.map star := by
    ext i j
    simp [relabelGate, V, Matrix.reindex_apply]
  have h := congrArg (relabelGate e) hCore
  rw [← relabelGate_mul, ← relabelGate_mul, ← relabelGate_conjTranspose, hBack, hMap] at h
  exact h

/-- The conjugation subroutine continues through the known pair-label
register without querying its contents. -/
def reversalQubitLabelConjugate : Circuit ((ZMod 2 × ZMod 2) × ZMod 2) :=
  [.gate (TensorGate 1 reversalQubitSpinᴴ), .query, .gate (TensorGate 1 reversalQubitSpin)]

/-- The fixed two-dimensional encoder consists of this physical
conjugate subroutine, bracketed by Fourier and Weyl gates. -/
def reversalQubitEncoderWord : Circuit ((ZMod 2 × ZMod 2) × ZMod 2) :=
  reversalEncoderWord reversalQubitLabelConjugate

/-- The encoder is an actual unitary word with exactly one ordinary
forward query to the data oracle. -/
theorem reversal_qubit_encoder_word_cost :
    IsUnitaryCircuit reversalQubitEncoderWord ∧ QueryCount reversalQubitEncoderWord = 1 := by
  have hu : reversalQubitSpin ∈ Matrix.unitaryGroup (ZMod 2) ℂ :=
    relabel_qubit_unitary _ _ qubit_antisymmetric_gate_unitary
  have hAdj : reversalQubitSpinᴴ ∈ Matrix.unitaryGroup (ZMod 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp hu
  have hC : IsUnitaryCircuit reversalQubitLabelConjugate := by
    unfold reversalQubitLabelConjugate
    simp only [isUnitaryCircuit_gate, isUnitaryCircuit_query, isUnitaryCircuit_nil, and_true]
    exact ⟨tensorGate_unitary (by simp) hAdj, tensorGate_unitary (by simp) hu⟩
  exact reversal_encoder_word_cost _ hC

/-- For every special unitary oracle, the physical word evaluates to
the exact full encoder of Equation (S32). -/
theorem reversal_qubit_encoder_word_run (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ)
    (v : QState ((ZMod 2 × ZMod 2) × ZMod 2)) :
    Run (TensorGate 1 U) reversalQubitEncoderWord v = reversalEncoder U *ᵥ v := by
  apply reversal_encoder_word_run
  intro w
  simp only [reversalQubitLabelConjugate, run_gate, run_query, run_nil, ApplyGate,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, tensorGate_mul, Matrix.one_mul,
    reversal_qubit_spin_identity U hU]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
