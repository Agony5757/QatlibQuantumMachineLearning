/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraQubitInverseWord
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversePhaseTransport

@[expose] public section

/-!
# The two-dimensional reversal word in the clean inverse interface

Relabeling the five-query physical word places data first and the
three known auxiliary registers last. On each special unitary the
restored auxiliary state and the exact inverse output meet the
clean inverse-subroutine contract. Ordinary unitary channels use the
same word with one global phase.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.QuditTeleport.TeleportCore
  (relabelGate_conjTranspose relabelGate_mul relabelGate_one)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState applyGate_relabelGate)
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- Move the active data slot before all fixed auxiliary registers. -/
def quraQubitDataFirst : QuraQubitRegister ≃ ZMod 2 × (Bool × QuraQubitLabel) where
  toFun p := (p.2.2, (p.1, p.2.1))
  invFun p := (p.2.1, (p.2.2, p.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel known gates while keeping each forward query as a physical slot. -/
def quraRelabelWord {I J : Type} (e : I ≃ J) : Circuit I → Circuit J
  | [] => []
  | .gate U :: C => .gate (relabelGate e U) :: quraRelabelWord e C
  | .query :: C => .query :: quraRelabelWord e C

/-- Relabeling does not change the actual number of forward slots. -/
private theorem qura_relabel_word_count {I J : Type} (e : I ≃ J) (C : Circuit I) :
    QueryCount (quraRelabelWord e C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons s C ih => cases s <;> simp [quraRelabelWord, ih]

/-- Relabeled gates remain unitary. -/
private theorem qura_relabel_word_unitary {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : I ≃ J) (C : Circuit I) (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (quraRelabelWord e C) := by
  induction C with
  | nil => exact isUnitaryCircuit_nil
  | cons s C ih =>
    cases s with
    | gate U =>
      have ⟨hU, hrest⟩ := (isUnitaryCircuit_gate U C).mp hC
      refine (isUnitaryCircuit_gate _ _).mpr ⟨?_, ih hrest⟩
      have he : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, relabelGate_conjTranspose,
        relabelGate_mul, he, relabelGate_one]
    | query => exact (isUnitaryCircuit_query _).mpr (ih ((isUnitaryCircuit_query _).mp hC))

/-- Relabeling transports the full state of the physical run. -/
private theorem qura_relabel_word_run {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (O : Matrix I I ℂ) (C : Circuit I) (v : QState I) :
    Run (relabelGate e O) (quraRelabelWord e C) (relabelState e v) =
      relabelState e (Run O C v) := by
  induction C generalizing v with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | gate U =>
      simpa only [quraRelabelWord, run_gate, applyGate_relabelGate] using ih (ApplyGate U v)
    | query =>
      simpa only [quraRelabelWord, run_query, applyGate_relabelGate] using ih (ApplyGate O v)

/-- The five-query word in the data-first clean inverse register layout. -/
def quraQubitCleanWord : Circuit (ZMod 2 × (Bool × QuraQubitLabel)) :=
  quraRelabelWord quraQubitDataFirst quraQubitInverseWord

/-- The definite auxiliary flag and the two zero Fourier labels. -/
def quraQubitCleanAncilla : QState (Bool × QuraQubitLabel) :=
  TensorState (Ket false) (Ket (0, 0))

/-- The relabeled word has unitary fixed gates and exactly five ordinary queries. -/
theorem qura_qubit_clean_word_budget :
    IsUnitaryCircuit quraQubitCleanWord ∧ QueryCount quraQubitCleanWord = 5 := by
  exact ⟨qura_relabel_word_unitary _ _ qura_qubit_inverse_word_unitary,
    (qura_relabel_word_count _ _).trans qura_qubit_inverse_word_count.2⟩

/-- The source oracle tensor becomes the data oracle tensored with
the auxiliary identity under this relabeling. -/
private theorem qura_clean_oracle (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    relabelGate quraQubitDataFirst (quraQubitOracle U) =
      U ⊗ₖ (1 : Matrix (Bool × QuraQubitLabel) (Bool × QuraQubitLabel) ℂ) := by
  ext ⟨i,b,p⟩ ⟨j,c,q⟩
  change (1 : Matrix Bool Bool ℂ) b c * ((1 : Matrix QuraQubitLabel QuraQubitLabel ℂ) p q *
    U i j) = U i j * (1 : Matrix (Bool × QuraQubitLabel) (Bool × QuraQubitLabel) ℂ) (b,p) (c,q)
  by_cases hb : b = c <;> by_cases hp : p = q <;>
    simp [Matrix.one_apply, Prod.ext_iff, hb, hp]

/-- The input-label permutation yields precisely the fixed auxiliary state
expected by the clean inverse interface. -/
private theorem qura_clean_input (v : QState (ZMod 2)) :
    relabelState quraQubitDataFirst (quraQubitInput v) =
      TensorState v quraQubitCleanAncilla := by
  funext ⟨i,b,p⟩
  change Ket false b * (Ket ((0, 0) : QuraQubitLabel) p * v i) =
    v i * (Ket false b * Ket ((0, 0) : QuraQubitLabel) p)
  ring

/-- The same five-call word meets the clean inverse-subroutine contract
for every special-unitary oracle and every input vector. -/
theorem qura_qubit_clean_special (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    Run (U ⊗ₖ (1 : Matrix (Bool × QuraQubitLabel) (Bool × QuraQubitLabel) ℂ))
      quraQubitCleanWord (TensorState v quraQubitCleanAncilla) =
        TensorState (Uᴴ *ᵥ v) quraQubitCleanAncilla := by
  have h := qura_relabel_word_run quraQubitDataFirst (quraQubitOracle U)
    quraQubitInverseWord (quraQubitInput v)
  rwa [qura_qubit_inverse_word_run U hU, qura_clean_oracle, qura_clean_input, qura_clean_input] at h

/-- The very same physical word implements the inverse of an ordinary
two-dimensional unitary oracle up to a common unit-modulus phase, with
all private registers restored. -/
theorem qura_qubit_clean_inverse (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ZMod 2) ℂ) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState (ZMod 2),
      Run (U ⊗ₖ (1 : Matrix (Bool × QuraQubitLabel) (Bool × QuraQubitLabel) ℂ))
        quraQubitCleanWord (TensorState v quraQubitCleanAncilla) =
          φ • TensorState (Uᴴ *ᵥ v) quraQubitCleanAncilla := by
  exact special_unitary_inverse_transport (by simp [ZMod.card]) quraQubitCleanWord
    quraQubitCleanAncilla qura_qubit_clean_special U hU

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
