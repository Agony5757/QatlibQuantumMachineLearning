/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraFlagMixing

@[expose] public section

/-!
# The reversal rotation in arbitrary dimension

The fixed round in [QURA](https://arxiv.org/abs/2403.04704v1),
Equation (S44), and the corrected adjustable round of Equation
(S62) preserve the same two-component state. The formulas are
proved on all data vectors, so the clean target is an operator
identity on the input sector.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath

variable {D : ℕ} [NeZero D]

/-- Tensoring on the right respects the two label coefficients. -/
private theorem qura_tensor_comb_left {I J : Type} (u v : QState I) (w : QState J) (s t : ℂ) :
    TensorState (s • u + t • v) w = s • TensorState u w + t • TensorState v w := by
  funext p
  simp only [TensorState, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Tensoring on the left respects the two label coefficients. -/
private theorem qura_tensor_comb_right {I J : Type} (w : QState I) (u v : QState J) (s t : ℂ) :
    TensorState w (s • u + t • v) = s • TensorState w u + t • TensorState w v := by
  funext p
  simp only [TensorState, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A flag-tensored encoder leaves a zero flag on any pair-and-data state. -/
private theorem qura_encoder_on_flag (U : Matrix (ZMod D) (ZMod D) ℂ) (w : QState (QuraLabelData D)) :
    TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ TensorState (Ket false) w =
      TensorState (Ket false) (reversalEncoder U *ᵥ w) := by
  change ApplyGate (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U)) _ = _
  rw [applyGate_tensorGate, applyGate_one]
  rfl

/-- The shifted decoder and the flag flip act on separate registers. -/
private theorem qura_decoder_on_flag (U : Matrix (ZMod D) (ZMod D) ℂ) (b : Bool)
    (w : QState (QuraLabelData D)) :
    TensorGate PauliX (reversalDecoder U) *ᵥ TensorState (Ket b) w =
      TensorState (Ket (!b)) (reversalDecoder U *ᵥ w) := by
  change ApplyGate (TensorGate PauliX (reversalDecoder U)) _ = _
  rw [applyGate_tensorGate, applyGate_pauliX_ket]
  rfl

/-- The initial encoder prepares the source state at angle Δ. -/
theorem qura_initial_mix (hD : 2 ≤ D) (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) :
    TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ quraInput v =
      (Real.sin (quraAdvance D) : ℂ) • quraZero U v +
        (Real.cos (quraAdvance D) : ℂ) • quraOther U v := by
  change _ *ᵥ TensorState (Ket false) (TensorState (Ket (0, 0)) v) = _
  rw [qura_encoder_on_flag, reversal_encoder_seed, qura_uniform_decompose D hD,
    qura_tensor_comb_left, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    qura_tensor_comb_right, reversal_decoder_seed_adjoint]
  rfl

/-- The clean target decodes to the original data with label zero. -/
private theorem qura_decode_zero (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (v : QState (ZMod D)) :
    reversalDecoder U *ᵥ TensorState (Ket (0, 0)) (Uᴴ *ᵥ v) = TensorState (Ket (0, 0)) v := by
  have hd : reversalDecoder U * (reversalDecoder U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (reversal_decoder_unitary U hU)
  rw [← reversal_decoder_seed_adjoint, Matrix.mulVec_mulVec, hd, Matrix.one_mulVec]

/-- The off-zero component decodes to its fixed label and the original data. -/
private theorem qura_decode_other (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (v : QState (ZMod D)) :
    reversalDecoder U *ᵥ ((reversalDecoder U)ᴴ *ᵥ TensorState (quraOtherLabel D) v) =
      TensorState (quraOtherLabel D) v := by
  have hd : reversalDecoder U * (reversalDecoder U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (reversal_decoder_unitary U hU)
  rw [Matrix.mulVec_mulVec, hd, Matrix.one_mulVec]

/-- The crossed label/data component at the decoder remains off zero. -/
private theorem qura_decoded_cross_away (U : Matrix (ZMod D) (ZMod D) ℂ)
    (v : QState (ZMod D)) (i : ZMod D) :
    (reversalDecoder U *ᵥ TensorState (quraOtherLabel D) (Uᴴ *ᵥ v)) ((0, 0), i) = 0 :=
  qura_select_zero_slice (fun p : ZMod D × ZMod D => reversalDecoderSelect U p.1 p.2)
    (TensorState (quraOtherLabel D) (Uᴴ *ᵥ v)) (fun _ => by simp) false i

/-- The encoded crossed component is the second column of the
two-dimensional rotation, up to the order of the two basis vectors. -/
private theorem qura_encode_cross (hD : 2 ≤ D) (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (v : QState (ZMod D)) :
    TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *ᵥ
      TensorState (Ket false) (reversalDecoder U *ᵥ TensorState (quraOtherLabel D) (Uᴴ *ᵥ v)) =
      (Real.cos (quraAdvance D) : ℂ) • quraZero U v -
        (Real.sin (quraAdvance D) : ℂ) • quraOther U v := by
  let s : ℂ := Real.sin (quraAdvance D)
  let c : ℂ := Real.cos (quraAdvance D)
  let b0 := (reversalDecoder U)ᴴ *ᵥ TensorState (Ket (0, 0)) v
  let b1 := (reversalDecoder U)ᴴ *ᵥ TensorState (quraOtherLabel D) v
  let u := Uᴴ *ᵥ v
  let z := reversalDecoder U *ᵥ TensorState (quraOtherLabel D) u
  have hsc : s ^ 2 + c ^ 2 = 1 := by
    dsimp only [s, c]
    exact_mod_cast Real.sin_sq_add_cos_sq (quraAdvance D)
  have hc : c ≠ 0 := by
    have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
    have hpos : 0 < (D : ℝ) := by linarith
    have hq : 1 / (D : ℝ) < 1 := (div_lt_one hpos).mpr (by linarith)
    have hd : quraAdvance D < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hq
    have hd' : 0 ≤ quraAdvance D := (Real.arcsin_pos.mpr (div_pos one_pos hpos)).le
    have hcos : 0 < Real.cos (quraAdvance D) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
    exact Complex.ofReal_ne_zero.mpr hcos.ne'
  have hFirst : reversalEncoder U *ᵥ TensorState (Ket (0, 0)) v = s • b0 + c • b1 := by
    rw [reversal_encoder_seed, qura_uniform_decompose D hD, qura_tensor_comb_left,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hE : reversalEncoder U * (reversalEncoder U)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (reversal_encoder_unitary U hU)
  have hFull : reversalEncoder U *ᵥ (reversalDecoder U *ᵥ TensorState (reversalUniform D) u) = b0 := by
    rw [reversal_decoder_uniform, Matrix.mulVec_mulVec, hE, Matrix.one_mulVec]
    exact (reversal_decoder_seed_adjoint U v).symm
  have hLin : s • (reversalEncoder U *ᵥ TensorState (Ket (0, 0)) v) +
      c • (reversalEncoder U *ᵥ z) = b0 := by
    rw [qura_uniform_decompose D hD, qura_tensor_comb_left, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      qura_decode_zero U hU] at hFull
    exact hFull
  have hchange : reversalEncoder U *ᵥ z = c • b0 + (-s) • b1 := by
    funext i
    have hi := congrFun hLin i
    have hf := congrFun hFirst i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi hf ⊢
    apply mul_left_cancel₀ hc
    linear_combination hi - s * hf - b0 i * hsc
  rw [qura_encoder_on_flag, hchange, qura_tensor_comb_right]
  change _ + (-s) • quraOther U v = _
  rw [show b0 = TensorState (Ket (0, 0)) u from reversal_decoder_seed_adjoint U v]
  rw [sub_eq_add_neg, neg_smul]
  rfl

/-- The corrected adjustable round as the actual product of four operators. -/
def quraAmplifier (U : Matrix (ZMod D) (ZMod D) ℂ)
    (Fα F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) (x y : ℝ) :
    Matrix (QuraRegister D) (QuraRegister D) ℂ :=
  TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *
    (quraMixAfter F x y * (TensorGate PauliX (reversalDecoder U) * quraMixBefore Fα))

/-- One adjustable round produces the exact two coefficients with the
residual flag amplitudes combined by their norm. -/
theorem qura_amplifier_coefficients (hD : 2 ≤ D) (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (v : QState (ZMod D))
    (Fα F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (hF : F ∈ Matrix.unitaryGroup _ ℂ)
    (hFo : ApplyGate F (Ket (0, 0)) = quraOtherLabel D)
    (a b α : ℝ) (hFa : ApplyGate Fα (Ket (0, 0)) = quraMixedLabel D α) :
    let x := Real.sqrt (1 - α ^ 2) * a
    let r := Real.sqrt (x ^ 2 + b ^ 2)
    let s := Real.sin (quraAdvance D)
    let c := Real.cos (quraAdvance D)
    quraAmplifier U Fα F x b *ᵥ ((a : ℂ) • quraZero U v + (b : ℂ) • quraOther U v) =
      (↑(α * a * c + r * s) : ℂ) • quraZero U v +
        (↑(r * c - α * a * s) : ℂ) • quraOther U v := by
  dsimp only
  let x := Real.sqrt (1 - α ^ 2) * a
  let r := Real.sqrt (x ^ 2 + b ^ 2)
  let z := reversalDecoder U *ᵥ TensorState (quraOtherLabel D) (Uᴴ *ᵥ v)
  let y0 := quraInput v
  let y1 : QState (QuraRegister D) := TensorState (Ket true) (TensorState (Ket (0, 0)) v)
  let z0 := TensorState (Ket false) z
  let B := TensorGate PauliX (reversalDecoder U) * quraMixBefore Fα
  let K := quraCtrlLabel Fᴴ
  have hz : ∀ i, z ((0, 0), i) = 0 := qura_decoded_cross_away U v
  have hB0 : B *ᵥ quraZero U v =
      (Real.sqrt (1 - α ^ 2) : ℂ) • y0 + (α : ℂ) • z0 := by
    dsimp only [B]
    rw [← Matrix.mulVec_mulVec, quraZero, qura_mix_before_zero, hFa, quraMixedLabel,
      qura_tensor_comb_left, qura_tensor_comb_right, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, qura_decoder_on_flag, qura_decoder_on_flag, qura_decode_zero U hU]
    rfl
  have hB1 : B *ᵥ quraOther U v = TensorState (Ket true) (TensorState (quraOtherLabel D) v) := by
    have haway : ∀ i, ((reversalDecoder U)ᴴ *ᵥ TensorState (quraOtherLabel D) v) ((0, 0), i) = 0 :=
      qura_select_zero_slice (fun p : ZMod D × ZMod D => reversalDecoderSelect U p.1 p.2)
        (TensorState (quraOtherLabel D) v) (fun _ => by simp) true
    dsimp only [B]
    rw [← Matrix.mulVec_mulVec, quraOther, qura_mix_before_away _ _ haway,
      qura_decoder_on_flag, qura_decode_other U hU]
    rfl
  have hK0 : K *ᵥ y0 = y0 := qura_ctrl_label_false Fᴴ _
  have hKz : K *ᵥ z0 = z0 := qura_ctrl_label_false Fᴴ _
  have hK1 : K *ᵥ TensorState (Ket true) (TensorState (quraOtherLabel D) v) = y1 := by
    dsimp only [K]
    rw [qura_ctrl_label_true]
    have hh : ApplyGate Fᴴ (quraOtherLabel D) = Ket (0, 0) := by
      rw [← hFo]
      change Fᴴ *ᵥ (F *ᵥ Ket (0, 0)) = _
      have hF' : Fᴴ * F = 1 := Matrix.mem_unitaryGroup_iff'.mp hF
      rw [Matrix.mulVec_mulVec, hF', Matrix.one_mulVec]
    rw [hh]
  have hmid : K *ᵥ (B *ᵥ ((a : ℂ) • quraZero U v + (b : ℂ) • quraOther U v)) =
      (↑(α * a) : ℂ) • z0 + ((x : ℂ) • y0 + (b : ℂ) • y1) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hB0, hB1, hK0, hKz, hK1]
    funext p
    simp [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hfix : quraCorrectGate D x b *ᵥ z0 = z0 :=
    qura_correct_gate_away x b z0 (fun f i => by simp [z0, hz])
  have hcorrect : quraCorrectGate D x b *ᵥ ((x : ℂ) • y0 + (b : ℂ) • y1) =
      (r : ℂ) • y0 := qura_correct_gate_zero x b v
  change (TensorGate (1 : Matrix Bool Bool ℂ) (reversalEncoder U) *
    ((quraCorrectGate D x b * K) * B)) *ᵥ _ = _
  simp only [← Matrix.mulVec_mulVec, hmid]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, hfix, hcorrect, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, qura_encode_cross hD U hU v, qura_initial_mix hD U v]
  funext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul]
  ring

/-- The input state in the two-component rotation plane at a real angle. -/
def quraAtAngle (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) (θ : ℝ) :
    QState (QuraRegister D) :=
  (Real.sin θ : ℂ) • quraZero U v + (Real.cos θ : ℂ) • quraOther U v

/-- The corrected adjustable round gives the source angle update. -/
theorem qura_adjustable_rotation (hD : 2 ≤ D) (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (v : QState (ZMod D))
    (Fα F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (hF : F ∈ Matrix.unitaryGroup _ ℂ) (hFo : ApplyGate F (Ket (0, 0)) = quraOtherLabel D)
    (θ α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1)
    (hFa : ApplyGate Fα (Ket (0, 0)) = quraMixedLabel D α) :
    quraAmplifier U Fα F (Real.sqrt (1 - α ^ 2) * Real.sin θ) (Real.cos θ) *ᵥ
      quraAtAngle U v θ = quraAtAngle U v (Real.arcsin (α * Real.sin θ) + quraAdvance D) := by
  let p := α * Real.sin θ
  let x := Real.sqrt (1 - α ^ 2) * Real.sin θ
  have hh : 0 ≤ 1 - α ^ 2 := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hα')]
  have hr : x ^ 2 + Real.cos θ ^ 2 = 1 - p ^ 2 := by
    dsimp only [x, p]
    rw [mul_pow, Real.sq_sqrt hh, mul_pow]
    linear_combination Real.sin_sq_add_cos_sq θ
  have hneg : -α ≤ p := by
    dsimp only [p]
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (Real.neg_one_le_sin θ) hα
  have hp₁ : -1 ≤ p := (by linarith : -1 ≤ -α).trans hneg
  have hp₂ : p ≤ 1 := (mul_le_of_le_one_right hα (Real.sin_le_one θ)).trans hα'
  have ha := qura_amplifier_coefficients hD U hU v Fα F hF hFo (Real.sin θ) (Real.cos θ) α hFa
  change quraAmplifier U Fα F x (Real.cos θ) *ᵥ quraAtAngle U v θ = _
  rw [quraAtAngle, ha]
  change _ = (Real.sin (Real.arcsin p + quraAdvance D) : ℂ) • quraZero U v +
    (Real.cos (Real.arcsin p + quraAdvance D) : ℂ) • quraOther U v
  rw [Real.sin_add, Real.cos_add, Real.sin_arcsin hp₁ hp₂, Real.cos_arcsin]
  change (↑(p * Real.cos (quraAdvance D) + Real.sqrt (x ^ 2 + Real.cos θ ^ 2) *
      Real.sin (quraAdvance D)) : ℂ) • quraZero U v +
    (↑(Real.sqrt (x ^ 2 + Real.cos θ ^ 2) * Real.cos (quraAdvance D) -
      p * Real.sin (quraAdvance D)) : ℂ) • quraOther U v = _
  rw [hr]


/-- On the pre-target interval, the fixed round of Eq. (S44)
advances the angle by exactly Δ. -/
theorem qura_fixed_rotation (hD : 2 ≤ D) (U : Matrix (ZMod D) (ZMod D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (v : QState (ZMod D))
    (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (hF : F ∈ Matrix.unitaryGroup _ ℂ) (hFo : ApplyGate F (Ket (0, 0)) = quraOtherLabel D)
    (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ < Real.pi / 2) :
    quraAmplifier U F F 0 1 *ᵥ quraAtAngle U v θ =
      quraAtAngle U v (θ + quraAdvance D) := by
  have hMix : ApplyGate F (Ket (0, 0)) = quraMixedLabel D 1 := by
    simpa [quraMixedLabel] using hFo
  have h := qura_adjustable_rotation hD U hU v F F hF hFo θ 1 zero_le_one le_rfl hMix
  rw [show Real.sqrt (1 - 1 ^ 2) * Real.sin θ = 0 by norm_num, one_mul,
    Real.arcsin_sin (by linarith [Real.pi_pos]) hθ'.le] at h
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩
  have hSame : quraMixAfter F 0 (Real.cos θ) = quraMixAfter F 0 1 := by
    unfold quraMixAfter
    rw [qura_correct_positive _ hc, qura_correct_positive 1 one_pos]
  simpa only [quraAmplifier, hSame] using h

/-- The clean target angle has no residual component or flag. -/
theorem qura_angle_target (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) :
    quraAtAngle U v (Real.pi / 2) = quraInput (Uᴴ *ᵥ v) := by
  simp [quraAtAngle, quraZero]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
