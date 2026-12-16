/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraAmplifier
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraEncoderWork

@[expose] public section

/-!
# The executable forward word for a reversal round

Each round of [QURA](https://arxiv.org/abs/2403.04704v1) uses
one shifted decoder and one encoder, with an ordinary forward
data slot throughout. The remaining gates are independent of
the unknown oracle. The encoder work is returned after each round.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.GateVocabulary.GateVocab
  (relabelCircuit relabelCircuit_legality_resources run_relabelCircuit_readout)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate relabelState)
open Qatlib.Foundations.QueryWordCore.Circuit

variable {D : ℕ} [NeZero D]

/-- The same forward U slot in every step of the actual source word. -/
def quraOracle (A : Type) [DecidableEq A] (U : Matrix (ZMod D) (ZMod D) ℂ) :
    Matrix (A × QuraRegister D) (A × QuraRegister D) ℂ :=
  TensorGate (1 : Matrix A A ℂ)
    (TensorGate (1 : Matrix Bool Bool ℂ) (TensorGate (1 : Matrix (ZMod D × ZMod D) _ ℂ) U))

/-- Applying a known gate on the main registers leaves the work state as it was. -/
private theorem qura_work_gate {A H : Type} [Fintype A] [DecidableEq A] [Fintype H]
    (G : Matrix H H ℂ) (anc : QState A) (v : QState H) :
    ApplyGate (TensorGate (1 : Matrix A A ℂ) G) (TensorState anc v) =
      TensorState anc (G *ᵥ v) := by
  simpa only [applyGate_tensorGate, applyGate_one] using
    (show TensorState anc (ApplyGate G v) = TensorState anc (G *ᵥ v) from rfl)

/-- Lifting a full-space word by a spectator preserves its tensor matrix action. -/
private theorem qura_lift_run {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    (O V : Matrix I I ℂ) (C : Circuit I)
    (hC : ∀ v : QState I, Run O C v = V *ᵥ v) (w : QState (A × I)) :
    Run (TensorGate (1 : Matrix A A ℂ) O) (attachSpectator A C) w =
      TensorGate (1 : Matrix A A ℂ) V *ᵥ w := by
  funext ⟨a, i⟩
  have h := congrFun (attach_spectator_run_slice O C w a) i
  have hm := congrFun (spectator_gate_slice V w a) i
  rw [hC] at h
  exact h.trans hm.symm

/-- Move the private work before the flag while keeping the label and
data together. -/
def quraWorkLayout (D : ℕ) (A : Type) : Bool × (QuraLabelData D × A) ≃ A × QuraRegister D where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual encoder extends to the flag, allowing arbitrary
entanglement between flag, labels and data in its main input. -/
theorem qura_encoder_work_word (n : ℕ) :
    let D := n + 2
    let A := Fin n → Fin D
    let anc : QState A := Ket (fun _ => 0)
    ∃ E : Circuit (A × QuraRegister D), IsUnitaryCircuit E ∧ QueryCount E = n + 1 ∧
      ∀ (U : Matrix (ZMod D) (ZMod D) ℂ), U ∈ Matrix.specialUnitaryGroup _ ℂ →
        ∀ v : QState (QuraRegister D),
          Run (quraOracle A U) E (TensorState anc v) =
            TensorState anc (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ v) := by
  let D := n + 2
  let A := Fin n → Fin D
  let anc : QState A := Ket (fun _ => 0)
  obtain ⟨C, hC, hq, hRun⟩ := reversal_encoder_forward_word n
  let e := quraWorkLayout D A
  let C' := attachSpectator Bool C
  have hTransport := relabelCircuit_legality_resources e C'
  refine ⟨relabelCircuit e C', hTransport.1.mpr (attach_spectator_unitary C hC),
    hTransport.2.1.trans ((attach_spectator_query_count C).trans hq), ?_⟩
  intro U hU v
  let U₀ := TensorGate (1 : Matrix (ZMod D × ZMod D) _ ℂ) U
  let X := TensorGate (1 : Matrix Bool Bool ℂ) (TensorGate U₀ (1 : Matrix A A ℂ))
  let input : QState (Bool × (QuraLabelData D × A)) := fun p => v (p.1, p.2.1) * anc p.2.2
  have hOracle : relabelGate e X = quraOracle A U := by
    ext ⟨a, b, l⟩ ⟨a', b', l'⟩
    change (1 : Matrix Bool Bool ℂ) b b' * (U₀ l l' * (1 : Matrix A A ℂ) a a') =
      (1 : Matrix A A ℂ) a a' * ((1 : Matrix Bool Bool ℂ) b b' * U₀ l l')
    ring
  have hInput : relabelState e input = TensorState anc v := by
    funext ⟨a, b, p⟩
    exact mul_comm _ _
  have h := (run_relabelCircuit_readout e X C' input ∅).1
  rw [hOracle, hInput] at h
  refine h.trans ?_
  funext ⟨a, b, p⟩
  have hs := attach_spectator_run_slice (TensorGate U₀ (1 : Matrix A A ℂ)) C input b
  change (fun q => Run X C' input (b, q)) =
    Run (TensorGate U₀ (1 : Matrix A A ℂ)) C (TensorState (fun i => v (b, i)) anc) at hs
  rw [hRun U hU] at hs
  have hout := congrFun hs (p, a)
  have ht := congrFun (spectator_gate_slice (reversalEncoder U) v b) p
  change Run X C' input (b, p, a) = ((reversalEncoder U) *ᵥ (fun i => v (b, i))) p * anc a at hout
  change (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ v) (b, p) =
    ((reversalEncoder U) *ᵥ (fun i => v (b, i))) p at ht
  change Run X C' input (b, p, a) =
    anc a * (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ v) (b, p)
  rw [hout, ht, mul_comm]

/-- The original one-query shifted decoder with the flag and work idle. -/
def quraDecodeWork (D : ℕ) [NeZero D] (A : Type) [DecidableEq A] :
    Circuit (A × QuraRegister D) :=
  attachSpectator A (attachSpectator Bool (reversalDecoderWord D))

/-- The physical shifted decoder uses one forward query. -/
theorem qura_decode_work_cost (A : Type) [Fintype A] [DecidableEq A] :
    IsUnitaryCircuit (quraDecodeWork D A) ∧ QueryCount (quraDecodeWork D A) = 1 := by
  exact ⟨attach_spectator_unitary _ (attach_spectator_unitary _ (reversal_decoder_word_cost D).1),
    (attach_spectator_query_count _).trans
      ((attach_spectator_query_count _).trans (reversal_decoder_word_cost D).2)⟩

/-- The physical shifted decoder is exact on the full joint register. -/
theorem qura_decode_work_run {A : Type} [Fintype A] [DecidableEq A]
    (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (A × QuraRegister D)) :
    Run (quraOracle A U) (quraDecodeWork D A) v =
      TensorGate (1 : Matrix A A ℂ) (TensorGate (1 : Matrix Bool Bool ℂ) (reversalDecoder U)) *ᵥ v :=
  qura_lift_run _ _ _ (qura_lift_run _ _ _ (reversal_decoder_word_run U)) v

/-- The round word has one decoder, a flag X, and the exact encoder. -/
def quraRoundWord {A : Type} [DecidableEq A] (E : Circuit (A × QuraRegister D))
    (Fα F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) (x y : ℝ) :
    Circuit (A × QuraRegister D) :=
  [.gate (TensorGate (1 : Matrix A A ℂ) (quraMixBefore Fα))] ++ quraDecodeWork D A ++
    [.gate (TensorGate (1 : Matrix A A ℂ) (TensorGate PauliX (1 : Matrix (QuraLabelData D) _ ℂ))),
      .gate (TensorGate (1 : Matrix A A ℂ) (quraMixAfter F x y))] ++ E

/-- Each round pays the encoder's forward cost and one shifted-decoder call. -/
theorem qura_round_word_cost {A : Type} [Fintype A] [DecidableEq A]
    (E : Circuit (A × QuraRegister D)) (hE : IsUnitaryCircuit E)
    (Fα F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (hα : Fα ∈ Matrix.unitaryGroup _ ℂ) (hF : F ∈ Matrix.unitaryGroup _ ℂ) (x y : ℝ) :
    IsUnitaryCircuit (quraRoundWord E Fα F x y) ∧
      QueryCount (quraRoundWord E Fα F x y) = 1 + QueryCount E := by
  have hA := qura_decode_work_cost (D := D) A
  have hb : TensorGate (1 : Matrix A A ℂ) (quraMixBefore Fα) ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (by simp) (qura_mix_before_unitary Fα hα)
  have ha : TensorGate (1 : Matrix A A ℂ) (quraMixAfter F x y) ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (by simp) (qura_mix_after_unitary F hF x y)
  have hx : TensorGate (1 : Matrix A A ℂ)
      (TensorGate PauliX (1 : Matrix (QuraLabelData D) _ ℂ)) ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (by simp) (tensorGate_unitary pauliX_unitary (by simp))
  exact ⟨by simp [quraRoundWord, hA.1, hE, hb, ha, hx],
    by simp [quraRoundWord, queryCount_append, hA.2]⟩

/-- The word implements the exact source round matrix on the main
register, preserving the clean private work. -/
theorem qura_round_word_run {A : Type} [Fintype A] [DecidableEq A]
    (E : Circuit (A × QuraRegister D)) (anc : QState A) (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hE : ∀ v : QState (QuraRegister D),
      Run (quraOracle A U) E (TensorState anc v) =
        TensorState anc (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ v))
    (Fα F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (x y : ℝ) (v : QState (QuraRegister D)) :
    Run (quraOracle A U) (quraRoundWord E Fα F x y) (TensorState anc v) =
      TensorState anc (quraAmplifier U Fα F x y *ᵥ v) := by
  have hD (w : QState (QuraRegister D)) :
      Run (quraOracle A U) (quraDecodeWork D A) (TensorState anc w) =
        TensorState anc (TensorGate (1 : Matrix Bool Bool ℂ) (reversalDecoder U) *ᵥ w) := by
    rw [qura_decode_work_run]
    exact qura_work_gate _ _ _
  have hp : TensorGate PauliX (1 : Matrix (QuraLabelData D) _ ℂ) *
      TensorGate (1 : Matrix Bool Bool ℂ) (reversalDecoder U) = TensorGate PauliX (reversalDecoder U) := by
    rw [tensorGate_mul, Matrix.mul_one, Matrix.one_mul]
  simp only [quraRoundWord, run_append, run_gate, run_nil, qura_work_gate, hE, hD]
  rw [Matrix.mulVec_mulVec _ (TensorGate PauliX (1 : Matrix (QuraLabelData D) _ ℂ))
    (TensorGate (1 : Matrix Bool Bool ℂ) (reversalDecoder U)), hp]
  simp only [quraAmplifier, Matrix.mulVec_mulVec]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
