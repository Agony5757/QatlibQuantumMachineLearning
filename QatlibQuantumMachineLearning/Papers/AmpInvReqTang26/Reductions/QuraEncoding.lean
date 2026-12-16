/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraFourierDual

@[expose] public section

/-!
# State identities for the normalized reversal encoder

In the [unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1),
Corollary S3, the encoder applies inverse Fourier gates before and after
its Weyl select on the conjugated oracle. The two dual identities are
proved on the complete label and data vector.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.QuditTeleport.TeleportCore
  (qftMatrix_stdAddChar conj_stdAddChar qftMatrix_mul_conjTranspose
    relabelGate_conjTranspose relabelGate_mul relabelGate_one)
open Qatlib.Concepts.SpectralFilter.PhaseReadout (QFTMatrix)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)

variable {D : ℕ} [NeZero D]

/-- The two-register Fourier gate on the label pair. -/
def reversalLabelFourier (D : ℕ) [NeZero D] :
    Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ :=
  let F := relabelGate (ZMod.finEquiv D) (QFTMatrix D)
  TensorGate F F

/-- The uniform label state has amplitude `1/D` on each of its `D²` labels. -/
def reversalUniform (D : ℕ) [NeZero D] : QState (ZMod D × ZMod D) :=
  fun _ => (D : ℂ)⁻¹

/-- The two-register Fourier gate is unitary. -/
theorem reversal_label_fourier_unitary (D : ℕ) [NeZero D] :
    reversalLabelFourier D ∈ Matrix.unitaryGroup (ZMod D × ZMod D) ℂ := by
  have hF : relabelGate (ZMod.finEquiv D) (QFTMatrix D) ∈ Matrix.unitaryGroup (ZMod D) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, relabelGate_conjTranspose,
      relabelGate_mul, qftMatrix_mul_conjTranspose D (NeZero.pos D), relabelGate_one]
  exact tensorGate_unitary hF hF

/-- The inverse of the pair Fourier gate is also unitary. -/
theorem reversal_label_inv_fourier_unitary (D : ℕ) [NeZero D] :
    (reversalLabelFourier D)ᴴ ∈ Matrix.unitaryGroup (ZMod D × ZMod D) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp (reversal_label_fourier_unitary D)

/-- The pair Fourier kernel has the source normalization `1/D`. -/
theorem reversal_label_fourier_apply (p q : ZMod D × ZMod D) :
    reversalLabelFourier D p q =
      (D : ℂ)⁻¹ * ZMod.stdAddChar (p.1 * q.1 + p.2 * q.2) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨q₁, q₂⟩ := q
  change QFTMatrix D ((ZMod.finEquiv D).symm p₁) ((ZMod.finEquiv D).symm q₁) *
      QFTMatrix D ((ZMod.finEquiv D).symm p₂) ((ZMod.finEquiv D).symm q₂) = _
  rw [qftMatrix_stdAddChar p₁ q₁, qftMatrix_stdAddChar p₂ q₂, AddChar.map_add_eq_mul]
  have hSqrt : (Real.sqrt (D : ℝ) : ℂ) ^ 2 = (D : ℂ) := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  have hScale : (Real.sqrt (D : ℝ) : ℂ)⁻¹ * (Real.sqrt (D : ℝ) : ℂ)⁻¹ =
      (D : ℂ)⁻¹ := by
    rw [← _root_.mul_inv_rev, ← pow_two, hSqrt]
  linear_combination (ZMod.stdAddChar (p₁ * q₁) * ZMod.stdAddChar (p₂ * q₂)) * hScale

/-- The inverse label Fourier gate negates both Fourier frequencies. -/
theorem reversal_label_inv_fourier_apply (p q : ZMod D × ZMod D) :
    (reversalLabelFourier D)ᴴ p q =
      (D : ℂ)⁻¹ * ZMod.stdAddChar (-p.1 * q.1 + -p.2 * q.2) := by
  rw [Matrix.conjTranspose_apply, reversal_label_fourier_apply, star_mul]
  have h := conj_stdAddChar (q.1 * p.1 + q.2 * p.2)
  change star (ZMod.stdAddChar (q.1 * p.1 + q.2 * p.2)) = _ at h
  rw [h]
  have hn : star ((D : ℂ)⁻¹) = (D : ℂ)⁻¹ := by simp
  rw [hn, show -(q.1 * p.1 + q.2 * p.2) = -p.1 * q.1 + -p.2 * q.2 by ring, mul_comm]

/-- The inverse label Fourier gate sends the all-zero label to the
exact normalized uniform label vector. -/
theorem reversal_label_inv_fourier_seed :
    ApplyGate (reversalLabelFourier D)ᴴ (Ket (0, 0)) = reversalUniform D := by
  funext p
  rw [applyGate_eq_mulVec_ket, reversal_label_inv_fourier_apply]
  simp [reversalUniform]

/-- The complete shifted decoder on pair labels and data. -/
def reversalDecoder (U : Matrix (ZMod D) (ZMod D) ℂ) :
    Matrix ((ZMod D × ZMod D) × ZMod D) ((ZMod D × ZMod D) × ZMod D) ℂ :=
  select fun p => reversalDecoderSelect U p.1 p.2

/-- The encoder of Equation (S32), with the conjugate of the data oracle
between known Weyl gates. -/
def reversalEncoder (U : Matrix (ZMod D) (ZMod D) ℂ) :
    Matrix ((ZMod D × ZMod D) × ZMod D) ((ZMod D × ZMod D) × ZMod D) ℂ :=
  let F := TensorGate (reversalLabelFourier D)ᴴ (1 : Matrix (ZMod D) (ZMod D) ℂ)
  F * select (fun p : ZMod D × ZMod D => reversalEncoderSelect (U.map star) p.1 p.2) * F

/-- Selection only acts in the indicated label slice. -/
private theorem label_select_slice {L : Type*} [Fintype L] [DecidableEq L]
    (B : L → Matrix (ZMod D) (ZMod D) ℂ) (w : QState (L × ZMod D)) (p : L) (i : ZMod D) :
    (select B *ᵥ w) (p, i) = (B p *ᵥ (fun j => w (p, j))) i := by
  simp [Matrix.mulVec, dotProduct, select, Fintype.sum_prod_type, ite_mul]

/-- A Fourier gate acts on labels without changing the data coordinate. -/
private theorem label_tensor_action {L : Type*} [Fintype L] [DecidableEq L]
    (F : Matrix L L ℂ) (w : QState (L × ZMod D)) (p : L) (i : ZMod D) :
    (TensorGate F (1 : Matrix (ZMod D) (ZMod D) ℂ) *ᵥ w) (p, i) =
      ∑ q, F p q * w (q, i) := by
  simp [Matrix.mulVec, dotProduct, TensorGate, Fintype.sum_prod_type, Matrix.one_apply,
    mul_ite, ite_mul]

/-- The Fourier action on a uniform input is the normalized Weyl sum
in each label slice. -/
private theorem reversal_fourier_uniform_select
    (B : (ZMod D × ZMod D) → Matrix (ZMod D) (ZMod D) ℂ)
    (v : QState (ZMod D)) (r t i : ZMod D) :
    (TensorGate (reversalLabelFourier D)ᴴ (1 : Matrix (ZMod D) (ZMod D) ℂ) *ᵥ
        (select B *ᵥ TensorState (reversalUniform D) v)) ((r, t), i) =
      (D : ℂ)⁻¹ * (((D : ℂ)⁻¹ • ∑ j : ZMod D, ∑ k : ZMod D,
        ZMod.stdAddChar (-r * j + -t * k) • B (j, k)) *ᵥ v) i := by
  rw [label_tensor_action]
  have hv : (fun i : ZMod D => (D : ℂ)⁻¹ * v i) = ((D : ℂ)⁻¹) • v := rfl
  simp only [label_select_slice, reversal_label_inv_fourier_apply, tensorState_apply, reversalUniform,
    hv, Matrix.mulVec_smul, Fintype.sum_prod_type, Matrix.smul_mulVec, Matrix.sum_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [NeZero D] in
/-- The label-adjoint identity for a block select holds pointwise. -/
private theorem reversal_select_adjoint
    (B : (ZMod D × ZMod D) → Matrix (ZMod D) (ZMod D) ℂ) :
    (select B)ᴴ = select (fun p => (B p)ᴴ) := by
  ext ⟨p, i⟩ ⟨q, j⟩
  by_cases hp : p = q
  · subst q
    simp [select, Matrix.conjTranspose_apply]
  · simp [select, Matrix.conjTranspose_apply, hp, Ne.symm hp]

/-- Equation (S33), on every data input. The initialized encoder is the
adjoint decoder on a uniform label vector. -/
theorem reversal_encoder_seed (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) :
    reversalEncoder U *ᵥ TensorState (Ket (0, 0)) v =
      (reversalDecoder U)ᴴ *ᵥ TensorState (reversalUniform D) v := by
  unfold reversalEncoder reversalDecoder
  rw [reversal_select_adjoint, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h := applyGate_tensorGate (reversalLabelFourier D)ᴴ
    (1 : Matrix (ZMod D) (ZMod D) ℂ) (Ket (0, 0)) v
  rw [reversal_label_inv_fourier_seed, applyGate_one] at h
  change _ *ᵥ _ = _ at h
  rw [h]
  funext ⟨⟨r,t⟩,i⟩
  rw [reversal_fourier_uniform_select, label_select_slice]
  have hd := reversal_encoder_fourier_dual U r t
  rw [Finset.sum_comm] at hd
  rw [hd]
  change (D : ℂ)⁻¹ * _ = ((reversalDecoderSelect U r t)ᴴ *ᵥ
    ((D : ℂ)⁻¹ • v)) i
  simp [Matrix.mulVec_smul]


/-- The forward Fourier gate also takes the zero label to the uniform state. -/
theorem reversal_label_fourier_seed :
    ApplyGate (reversalLabelFourier D) (Ket (0, 0)) = reversalUniform D := by
  funext p
  rw [applyGate_eq_mulVec_ket, reversal_label_fourier_apply]
  simp [reversalUniform]

/-- Equation (S34), on every data input. The shifted decoder acting on
uniform labels equals the adjoint encoder on the zero label. -/
theorem reversal_decoder_uniform (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) :
    reversalDecoder U *ᵥ TensorState (reversalUniform D) v =
      (reversalEncoder U)ᴴ *ᵥ TensorState (Ket (0, 0)) v := by
  let F := TensorGate (reversalLabelFourier D)ᴴ (1 : Matrix (ZMod D) (ZMod D) ℂ)
  let B := fun p : ZMod D × ZMod D => reversalEncoderSelect (U.map star) p.1 p.2
  have hdual : F *ᵥ (reversalDecoder U *ᵥ TensorState (reversalUniform D) v) =
      (select B)ᴴ *ᵥ TensorState (reversalUniform D) v := by
    unfold reversalDecoder
    rw [reversal_select_adjoint]
    funext ⟨⟨r, t⟩, i⟩
    dsimp only [F]
    rw [reversal_fourier_uniform_select, label_select_slice, reversal_decoder_fourier_dual]
    change (D : ℂ)⁻¹ * _ = ((B (r, t))ᴴ *ᵥ ((D : ℂ)⁻¹ • v)) i
    simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, B]
  have hF : F ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (reversal_label_inv_fourier_unitary D) (by simp)
  have hFh : Fᴴ * F = 1 := Matrix.mem_unitaryGroup_iff'.mp hF
  have hinv := congrArg (fun w => Fᴴ *ᵥ w) hdual
  rw [Matrix.mulVec_mulVec, hFh, Matrix.one_mulVec] at hinv
  change _ = (F * select B * F)ᴴ *ᵥ _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hinv]
  have hgate := applyGate_tensorGate (reversalLabelFourier D)
    (1 : Matrix (ZMod D) (ZMod D) ℂ) (Ket (0, 0)) v
  rw [reversal_label_fourier_seed, applyGate_one] at hgate
  have hFa : Fᴴ = TensorGate (reversalLabelFourier D) (1 : Matrix (ZMod D) (ZMod D) ℂ) := by
    simp [F, tensorGate_conjTranspose]
  rw [hFa]
  change TensorGate (reversalLabelFourier D) (1 : Matrix (ZMod D) (ZMod D) ℂ) *ᵥ
      TensorState (Ket (0, 0)) v = TensorState (reversalUniform D) v at hgate
  rw [hgate]

/-- Equation (S41). The adjoint of the decoder on the zero label
contains exactly the desired data inverse and retains the zero label. -/
theorem reversal_decoder_seed_adjoint (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) :
    (reversalDecoder U)ᴴ *ᵥ TensorState (Ket (0, 0)) v =
      TensorState (Ket (0, 0)) (Uᴴ *ᵥ v) := by
  have hzero : reversalDecoderSelect U 0 0 = U := by
    ext m n
    simp [reversal_decoder_select_apply]
  unfold reversalDecoder
  rw [reversal_select_adjoint]
  funext ⟨p, i⟩
  rw [label_select_slice]
  change ((reversalDecoderSelect U p.1 p.2)ᴴ *ᵥ (Ket (0, 0) p • v)) i =
    Ket (0, 0) p * (Uᴴ *ᵥ v) i
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  by_cases hp : p = (0, 0)
  · subst p
    rw [hzero]
  · have hk : Ket (0, 0) p = 0 := by simp [Qatlib.Foundations.PureStateMath.Ket, hp]
    simp [hk]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
