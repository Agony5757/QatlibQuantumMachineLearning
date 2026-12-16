/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraQubitMixing

@[expose] public section

/-!
# The two-dimensional reversal rotation

This is the dimension-two form of Lemma S4 of the
[unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1).
Both stages rotate by the fixed angle with sine one half. The
original data is arbitrary, so the identities hold as transformations
on the full clean input space.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select select_unitary)
open Qatlib.Foundations.PureStateMath

/-- The cosine of the fixed dimension-two rotation angle. -/
def quraQubitCos : ℂ := (Real.sqrt 3 : ℂ) / 2

/-- The zero-flag zero-label initial state with arbitrary original data. -/
def quraQubitInput (v : QState (ZMod 2)) : QState QuraQubitRegister :=
  TensorState (Ket false) (TensorState (Ket (0, 0)) v)

/-- The first rotation vector, retaining zero flag and the zero label. -/
def quraQubitZeroVector (U : Matrix (ZMod 2) (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    QState QuraQubitRegister :=
  TensorState (Ket false) ((reversalDecoder U)ᴴ *ᵥ TensorState (Ket (0, 0)) v)

/-- The second rotation vector, formed from the orthogonal source label. -/
def quraQubitOtherVector (U : Matrix (ZMod 2) (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    QState QuraQubitRegister :=
  TensorState (Ket false) ((reversalDecoder U)ᴴ *ᵥ TensorState quraQubitOtherLabel v)

/-- Equation (S44) as a matrix on the original data and the three fixed registers. -/
def quraQubitAmplifier (U : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix QuraQubitRegister QuraQubitRegister ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) * quraQubitGᴴ *
    TensorGate PauliX (reversalDecoder U) * quraQubitG

/-- The two-dimensional cosine satisfies its exact square identity. -/
theorem qura_qubit_cos_square : quraQubitCos ^ 2 = 3 / 4 := by
  have hs : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [quraQubitCos, div_pow, hs]
  norm_num

/-- The shifted decoder matrix is unitary whenever the oracle is unitary. -/
theorem reversal_decoder_unitary {D : ℕ} [NeZero D] (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ZMod D) ℂ) :
    reversalDecoder U ∈ Matrix.unitaryGroup _ ℂ := by
  unfold reversalDecoder
  apply select_unitary
  intro p
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (reversal_shift_unitary _) (reversal_clock_unitary _)) hU)
    (Submonoid.mul_mem _ (reversal_shift_unitary _) (reversal_clock_unitary _))

/-- The source encoder operator is unitary on a unitary data oracle. -/
theorem reversal_encoder_unitary {D : ℕ} [NeZero D] (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ZMod D) ℂ) :
    reversalEncoder U ∈ Matrix.unitaryGroup _ ℂ := by
  have hF := tensorGate_unitary (reversal_label_inv_fourier_unitary D)
    (Submonoid.one_mem (Matrix.unitaryGroup (ZMod D) ℂ))
  have hSel : select (fun p : ZMod D × ZMod D => reversalEncoderSelect (U.map star) p.1 p.2)
      ∈ Matrix.unitaryGroup ((ZMod D × ZMod D) × ZMod D) ℂ := by
    apply select_unitary
    intro p
    exact Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Submonoid.mul_mem _ (reversal_clock_unitary _) (reversal_shift_unitary _))
        (Matrix.map_star_mem_unitaryGroup_iff.mpr hU))
      (Submonoid.mul_mem _ (reversal_clock_unitary _) (reversal_shift_unitary _))
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hF hSel) hF

/-- Tensoring a fixed vector onto the left preserves linear combinations
in the right factor. -/
private theorem qura_tensor_linear {I J : Type} (x : QState I) (u v : QState J) (s t : ℂ) :
    TensorState x (s • u + t • v) = s • TensorState x u + t • TensorState x v := by
  funext p
  simp only [TensorState, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Tensoring a fixed vector onto the right preserves linear combinations
in the left factor. -/
private theorem qura_tensor_left_linear {I J : Type} (x : QState J) (u v : QState I) (s t : ℂ) :
    TensorState (s • u + t • v) x = s • TensorState u x + t • TensorState v x := by
  funext p
  simp only [TensorState, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A select operator preserves vanishing of a specified label slice. -/
private theorem qura_select_away
    (B : QuraQubitLabel → Matrix (ZMod 2) (ZMod 2) ℂ) (w : QState QuraQubitPairData)
    (hw : ∀ i, w ((0, 0), i) = 0) (adj : Bool) (i : ZMod 2) :
    ((if adj then (select B)ᴴ else select B) *ᵥ w) ((0, 0), i) = 0 := by
  cases adj
  · simp [select, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, hw]
  · simp [select, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      apply_ite star, ite_mul, hw]

/-- On the zero flag, the inverse mixing gate fixes every away-from-zero
slice, just as the forward mixing gate does. -/
private theorem qura_g_adjoint_away (w : QState QuraQubitPairData)
    (hw : ∀ i, w ((0, 0), i) = 0) :
    quraQubitGᴴ *ᵥ TensorState (Ket false) w = TensorState (Ket false) w := by
  have hG : quraQubitGᴴ * quraQubitG = 1 := Matrix.mem_unitaryGroup_iff'.mp qura_qubit_g_unitary
  have h := congrArg (fun v => quraQubitGᴴ *ᵥ v) (qura_qubit_g_away w hw)
  rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec] at h
  exact h.symm

/-- The inverse mixing gate returns the flagged orthogonal label to
the zero flag and zero label. -/
private theorem qura_g_adjoint_other (v : QState (ZMod 2)) :
    quraQubitGᴴ *ᵥ TensorState (Ket true) (TensorState quraQubitOtherLabel v) =
      quraQubitInput v := by
  have hG : quraQubitGᴴ * quraQubitG = 1 := Matrix.mem_unitaryGroup_iff'.mp qura_qubit_g_unitary
  have h := congrArg (fun w => quraQubitGᴴ *ᵥ w) (qura_qubit_g_zero v)
  rw [Matrix.mulVec_mulVec, hG, Matrix.one_mulVec] at h
  exact h.symm

/-- The encoder sends the full clean input to the original initial superposition. -/
theorem qura_qubit_initial_mix (U : Matrix (ZMod 2) (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ quraQubitInput v =
      (1 / 2 : ℂ) • quraQubitZeroVector U v + quraQubitCos • quraQubitOtherVector U v := by
  change ApplyGate (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U)) _ = _
  rw [quraQubitInput, applyGate_tensorGate, applyGate_one]
  change TensorState (Ket false) (reversalEncoder U *ᵥ (TensorState (Ket (0, 0)) v)) = _
  rw [reversal_encoder_seed, qura_qubit_uniform_decompose, qura_tensor_left_linear,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, qura_tensor_linear]
  rfl

/-- Equation (S47) for the orthogonal rotation vector. -/
theorem qura_qubit_rotate_other (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    quraQubitAmplifier U *ᵥ quraQubitOtherVector U v =
      (1 / 2 : ℂ) • quraQubitZeroVector U v + quraQubitCos • quraQubitOtherVector U v := by
  let w := (reversalDecoder U)ᴴ *ᵥ TensorState quraQubitOtherLabel v
  have hw : ∀ i, w ((0, 0), i) = 0 := by
    intro i
    exact qura_select_away _ _ (fun j => by simp [qura_qubit_other_label_zero]) true i
  have hd : reversalDecoder U * (reversalDecoder U)ᴴ = 1 := by
    exact Matrix.mem_unitaryGroup_iff.mp (reversal_decoder_unitary U hU)
  have hD : ApplyGate (reversalDecoder U) w = TensorState quraQubitOtherLabel v := by
    change reversalDecoder U *ᵥ w = _
    rw [show w = _ from rfl, Matrix.mulVec_mulVec, hd, Matrix.one_mulVec]
  unfold quraQubitAmplifier
  simp only [← Matrix.mulVec_mulVec]
  change _ *ᵥ (_ *ᵥ (_ *ᵥ (quraQubitG *ᵥ TensorState (Ket false) w))) = _
  rw [qura_qubit_g_away w hw]
  have hstep := applyGate_tensorGate PauliX (reversalDecoder U) (Ket false) w
  rw [applyGate_pauliX_ket, hD] at hstep
  change _ *ᵥ _ = TensorState (Ket true) (TensorState quraQubitOtherLabel v) at hstep
  rw [hstep, qura_g_adjoint_other]
  exact qura_qubit_initial_mix U v


/-- Equation (S47) for the clean-target rotation vector. -/
theorem qura_qubit_rotate_zero (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    quraQubitAmplifier U *ᵥ quraQubitZeroVector U v =
      quraQubitCos • quraQubitZeroVector U v + (-1 / 2 : ℂ) • quraQubitOtherVector U v := by
  let u := Uᴴ *ᵥ v
  let b0 := (reversalDecoder U)ᴴ *ᵥ TensorState (Ket (0, 0)) v
  let b1 := (reversalDecoder U)ᴴ *ᵥ TensorState quraQubitOtherLabel v
  let z := reversalDecoder U *ᵥ TensorState quraQubitOtherLabel u
  have h0 : b0 = TensorState (Ket (0, 0)) u := reversal_decoder_seed_adjoint U v
  have hzeroD : reversalDecoder U *ᵥ TensorState (Ket (0, 0)) u =
      TensorState (Ket (0, 0)) v := by
    rw [← h0]
    change reversalDecoder U *ᵥ ((reversalDecoder U)ᴴ *ᵥ TensorState (Ket (0, 0)) v) = _
    have hD : reversalDecoder U * (reversalDecoder U)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (reversal_decoder_unitary U hU)
    rw [Matrix.mulVec_mulVec, hD, Matrix.one_mulVec]
  have hzAway : ∀ i, z ((0, 0), i) = 0 := by
    intro i
    exact qura_select_away (fun p : QuraQubitLabel => reversalDecoderSelect U p.1 p.2)
      (TensorState quraQubitOtherLabel u) (fun j => by simp [qura_qubit_other_label_zero]) false i
  have hFirst : reversalEncoder U *ᵥ TensorState (Ket (0, 0)) v =
      (1 / 2 : ℂ) • b0 + quraQubitCos • b1 := by
    rw [reversal_encoder_seed, qura_qubit_uniform_decompose, qura_tensor_left_linear,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  have hE : reversalEncoder U * (reversalEncoder U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (reversal_encoder_unitary U hU)
  have hFull : reversalEncoder U *ᵥ
      (reversalDecoder U *ᵥ TensorState (reversalUniform 2) u) = b0 := by
    rw [reversal_decoder_uniform, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec, h0]
  have hLin : (1 / 2 : ℂ) • (reversalEncoder U *ᵥ TensorState (Ket (0, 0)) v) +
      quraQubitCos • (reversalEncoder U *ᵥ z) = b0 := by
    rw [qura_qubit_uniform_decompose, qura_tensor_left_linear, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hzeroD] at hFull
    exact hFull
  have hc0 : quraQubitCos ≠ 0 := by
    intro h
    have hsq := qura_qubit_cos_square
    rw [h] at hsq
    norm_num at hsq
  have hChange : reversalEncoder U *ᵥ z =
      quraQubitCos • b0 + (-1 / 2 : ℂ) • b1 := by
    funext i
    have hi := congrFun hLin i
    have hfi := congrFun hFirst i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hfi ⊢
    apply mul_left_cancel₀ hc0
    linear_combination hi - (1 / 2 : ℂ) * hfi - b0 i * qura_qubit_cos_square
  unfold quraQubitAmplifier
  simp only [← Matrix.mulVec_mulVec]
  change _ *ᵥ (_ *ᵥ (_ *ᵥ (quraQubitG *ᵥ TensorState (Ket false) b0))) = _
  rw [h0, qura_qubit_g_zero]
  have hstep := applyGate_tensorGate PauliX (reversalDecoder U) (Ket true)
    (TensorState quraQubitOtherLabel u)
  rw [applyGate_pauliX_ket] at hstep
  change _ *ᵥ _ = TensorState (Ket false) z at hstep
  rw [hstep, qura_g_adjoint_away z hzAway]
  have hlast := applyGate_tensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) (Ket false) z
  rw [applyGate_one] at hlast
  change _ *ᵥ _ = TensorState (Ket false) (reversalEncoder U *ᵥ z) at hlast
  rw [hlast, hChange, qura_tensor_linear]
  rfl

/-- At dimension two, two of the source amplifier rounds after the encoder
return every input as the clean inverse state. The fixed round already
reaches the target angle exactly. -/
theorem qura_qubit_two_rounds (U : Matrix (ZMod 2) (ZMod 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (ZMod 2) ℂ) (v : QState (ZMod 2)) :
    quraQubitAmplifier U *ᵥ (quraQubitAmplifier U *ᵥ
      (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ quraQubitInput v)) =
      quraQubitInput (Uᴴ *ᵥ v) := by
  let w0 := quraQubitZeroVector U v
  let w1 := quraQubitOtherVector U v
  have hz := qura_qubit_rotate_zero U hU v
  have ho := qura_qubit_rotate_other U hU v
  have hFirst : quraQubitAmplifier U *ᵥ ((1 / 2 : ℂ) • w0 + quraQubitCos • w1) =
      quraQubitCos • w0 + (1 / 2 : ℂ) • w1 := by
    dsimp only [w0, w1]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hz, ho]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination quraQubitOtherVector U v i * qura_qubit_cos_square
  have hSecond : quraQubitAmplifier U *ᵥ (quraQubitCos • w0 + (1 / 2 : ℂ) • w1) = w0 := by
    dsimp only [w0, w1]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hz, ho]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination quraQubitZeroVector U v i * qura_qubit_cos_square
  rw [qura_qubit_initial_mix U v, hFirst, hSecond]
  unfold w0 quraQubitZeroVector quraQubitInput
  rw [reversal_decoder_seed_adjoint]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
