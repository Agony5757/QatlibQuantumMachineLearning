/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraQubitEncoder
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraQubitRotation
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InverseSpectator
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The complete five-query QURA word in dimension two

In [Algorithm 1](https://arxiv.org/abs/2403.04704v1), dimension two
requires one initial encoder and two ordinary amplifier rounds.
The adjustable final round has tuning parameter one. This fixed
physical word restores every label and flag and returns the exact
inverse data vector for each special-unitary oracle.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The ordinary physical data slot, with the flag and Fourier labels idle. -/
def quraQubitOracle (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix QuraQubitRegister QuraQubitRegister ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (TensorGate (1 : Matrix QuraQubitLabel QuraQubitLabel ℂ) U)

/-- The dimension-two instance has one untuned loop step and one final
step with tuning parameter one. -/
theorem qura_qubit_source_round_parameters :
    ⌈Real.pi / (2 * Real.arcsin (1 / 2 : ℝ))⌉₊ = 3 ∧
      Real.cos (Real.arcsin (1 / 2 : ℝ)) / Real.sin (2 * Real.arcsin (1 / 2 : ℝ)) = 1 := by
  have hAngle : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])]
  rw [hAngle]
  have hratio : Real.pi / (2 * (Real.pi / 6)) = 3 := by
    apply (div_eq_iff (ne_of_gt (by positivity))).mpr
    ring
  rw [hratio, show 2 * (Real.pi / 6) = Real.pi / 3 by ring,
    Real.cos_pi_div_six, Real.sin_pi_div_three]
  constructor
  · norm_num
  · exact div_self (by positivity)

/-- The source amplifier uses one shifted decoder, one encoder, and
three fixed gates independent of the original oracle. -/
def quraQubitAmplifierWord : Circuit QuraQubitRegister :=
  [.gate quraQubitG] ++ attachSpectator Bool (reversalDecoderWord 2) ++
    [.gate (TensorGate PauliX (1 : Matrix QuraQubitPairData QuraQubitPairData ℂ)),
      .gate quraQubitGᴴ] ++ attachSpectator Bool reversalQubitEncoderWord

/-- The actual source word starts with one encoder and applies two amplifier rounds. -/
def quraQubitInverseWord : Circuit QuraQubitRegister :=
  attachSpectator Bool reversalQubitEncoderWord ++ RepeatCircuit quraQubitAmplifierWord 2

/-- Each amplifier uses exactly two forward calls and the complete
dimension-two inverse word uses exactly five. -/
theorem qura_qubit_inverse_word_count :
    QueryCount quraQubitAmplifierWord = 2 ∧ QueryCount quraQubitInverseWord = 5 := by
  have hA : QueryCount quraQubitAmplifierWord = 2 := by
    simp [quraQubitAmplifierWord, queryCount_append, attach_spectator_query_count,
      (reversal_decoder_word_cost 2).2, reversal_qubit_encoder_word_cost.2]
  exact ⟨hA, by simp [quraQubitInverseWord, queryCount_append, queryCount_repeatCircuit,
    attach_spectator_query_count, reversal_qubit_encoder_word_cost.2, hA]⟩

/-- The initial encoder and each subsequent amplifier have only unitary fixed gates. -/
theorem qura_qubit_inverse_word_unitary : IsUnitaryCircuit quraQubitInverseWord := by
  have hE : IsUnitaryCircuit (attachSpectator Bool reversalQubitEncoderWord) :=
    attach_spectator_unitary reversalQubitEncoderWord reversal_qubit_encoder_word_cost.1
  have hD : IsUnitaryCircuit (attachSpectator Bool (reversalDecoderWord 2)) :=
    attach_spectator_unitary (reversalDecoderWord 2) (reversal_decoder_word_cost 2).1
  have hPauli : TensorGate PauliX (1 : Matrix QuraQubitPairData QuraQubitPairData ℂ)
      ∈ Matrix.unitaryGroup QuraQubitRegister ℂ := tensorGate_unitary pauliX_unitary (by simp)
  have hAdj : quraQubitGᴴ ∈ Matrix.unitaryGroup QuraQubitRegister ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff.mp qura_qubit_g_unitary
  have hA : IsUnitaryCircuit quraQubitAmplifierWord := by
    simp [quraQubitAmplifierWord, hE, hD, qura_qubit_g_unitary, hPauli, hAdj]
  exact (isUnitaryCircuit_append _ _).mpr ⟨hE, hA.repeatCircuit 2⟩

/-- A physical word with known matrix action retains that action after
adding the idle Boolean flag on the left. -/
private theorem qura_flag_lift_run (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (C : Circuit QuraQubitPairData) (V : Matrix QuraQubitPairData QuraQubitPairData ℂ)
    (hC : ∀ w : QState QuraQubitPairData, Run (TensorGate 1 U) C w = V *ᵥ w)
    (v : QState QuraQubitRegister) :
    Run (quraQubitOracle U) (attachSpectator Bool C) v =
      TensorGate (1 : Matrix Bool Bool ℂ) V *ᵥ v := by
  funext ⟨b, p⟩
  have h := congrFun (attach_spectator_run_slice
    (TensorGate (1 : Matrix QuraQubitLabel QuraQubitLabel ℂ) U) C v b) p
  have hm := congrFun (spectator_gate_slice V v b) p
  rw [hC] at h
  exact h.trans hm.symm

/-- The physical amplifier word acts on every full joint vector as the
source amplifier matrix. -/
theorem qura_qubit_amplifier_word_run (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ) (v : QState QuraQubitRegister) :
    Run (quraQubitOracle U) quraQubitAmplifierWord v = quraQubitAmplifier U *ᵥ v := by
  have hE := qura_flag_lift_run U reversalQubitEncoderWord (reversalEncoder U)
    (reversal_qubit_encoder_word_run U hU)
  have hD := qura_flag_lift_run U (reversalDecoderWord 2) (reversalDecoder U)
    (reversal_decoder_word_run U)
  have hp : TensorGate PauliX (1 : Matrix QuraQubitPairData QuraQubitPairData ℂ) *
      TensorGate (1 : Matrix Bool Bool ℂ) (reversalDecoder U) =
      TensorGate PauliX (reversalDecoder U) := by
    rw [tensorGate_mul, Matrix.mul_one, Matrix.one_mul]
  simp only [quraQubitAmplifierWord, run_append, run_gate, run_nil, hE, hD, ApplyGate]
  rw [Matrix.mulVec_mulVec _ (TensorGate PauliX (1 : Matrix QuraQubitPairData QuraQubitPairData ℂ))
    (TensorGate (1 : Matrix Bool Bool ℂ) (reversalDecoder U)), hp]
  simp only [quraQubitAmplifier, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Across the complete actual five-query circuit, the input data is
inverted and all three work registers are restored. -/
theorem qura_qubit_inverse_word_run (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    Run (quraQubitOracle U) quraQubitInverseWord (quraQubitInput v) =
      quraQubitInput (Uᴴ *ᵥ v) := by
  rw [quraQubitInverseWord, run_append]
  simp only [RepeatCircuit, run_append, run_nil, qura_qubit_amplifier_word_run U hU]
  rw [qura_flag_lift_run U reversalQubitEncoderWord (reversalEncoder U)
    (reversal_qubit_encoder_word_run U hU)]
  exact qura_qubit_two_rounds U (Matrix.mem_specialUnitaryGroup_iff.mp hU).1 v

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
