/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InverseSpectator
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraFinalFlag
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraLabelPlane

@[expose] public section

/-!
# Fixed and adjustable flag gates in unitary reversal

The fixed controls in [QURA](https://arxiv.org/abs/2403.04704v1),
Equations (S43), (S60), and the corrected (S61), act on the
flag and labels. These gates require no oracle. Their action is
proved on the entire zero-label or nonzero-label sector as used
by the rotation.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle controlOracle_unitary)
open Qatlib.Concepts.QuditTeleport.TeleportCore
  (relabelGate_conjTranspose relabelGate_mul relabelGate_one)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
  (relabelGate relabelState applyGate_relabelGate)

variable {D : ℕ} [NeZero D]

/-- Flip the flag at the distinguished zero label. -/
def quraZeroFlip (p : QuraRegister D) : QuraRegister D :=
  (if p.2.1 = (0, 0) then !p.1 else p.1, p.2)

omit [NeZero D] in
/-- The flag flip is a permutation with its own inverse. -/
private theorem qura_zero_flip_involutive : Function.Involutive (quraZeroFlip (D := D)) := by
  intro p
  by_cases h : p.2.1 = (0, 0) <;> simp [quraZeroFlip, h]

/-- The fixed flag-controlled label operation, leaving the data untouched. -/
def quraCtrlLabel (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) :
    Matrix (QuraRegister D) (QuraRegister D) ℂ :=
  controlOracle (TensorGate F (1 : Matrix (ZMod D) (ZMod D) ℂ))

/-- The exact gate of Eq. (S60). At full mixing this is the gate of Eq. (S43). -/
def quraMixBefore (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) :
    Matrix (QuraRegister D) (QuraRegister D) ℂ :=
  quraCtrlLabel F * permMatrix quraZeroFlip

/-- Controlled fixed label unitaries are legal without the oracle. -/
theorem qura_ctrl_label_unitary (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (hF : F ∈ Matrix.unitaryGroup _ ℂ) : quraCtrlLabel F ∈ Matrix.unitaryGroup _ ℂ :=
  controlOracle_unitary (tensorGate_unitary hF (by simp))

/-- The first fixed gate in the round is unitary. -/
theorem qura_mix_before_unitary (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (hF : F ∈ Matrix.unitaryGroup _ ℂ) : quraMixBefore F ∈ Matrix.unitaryGroup _ ℂ :=
  Submonoid.mul_mem _ (qura_ctrl_label_unitary F hF) (permMatrix_unitary qura_zero_flip_involutive)

/-- A known controlled matrix acts on the selected flag slice. -/
private theorem qura_control_on_flag {I : Type} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (b : Bool) (v : QState I) :
    controlOracle U *ᵥ TensorState (Ket b) v =
      TensorState (Ket b) ((if b then U else 1) *ᵥ v) := by
  funext ⟨c, i⟩
  simp only [controlOracle, select, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type, tensorState_apply]
  rw [Finset.sum_eq_single c]
  · by_cases hc : c = b
    · subst c
      simp
    · simp [Qatlib.Foundations.PureStateMath.Ket, hc]
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

/-- On flag zero the controlled label gate is the identity. -/
theorem qura_ctrl_label_false (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (v : QState (QuraLabelData D)) :
    quraCtrlLabel F *ᵥ TensorState (Ket false) v = TensorState (Ket false) v := by
  rw [quraCtrlLabel, qura_control_on_flag]
  simp

/-- On flag one the controlled gate applies F to the label. -/
theorem qura_ctrl_label_true (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (s : QState (ZMod D × ZMod D)) (v : QState (ZMod D)) :
    quraCtrlLabel F *ᵥ TensorState (Ket true) (TensorState s v) =
      TensorState (Ket true) (TensorState (ApplyGate F s) v) := by
  rw [quraCtrlLabel, qura_control_on_flag]
  change TensorState (Ket true) (ApplyGate (TensorGate F 1) (TensorState s v)) = _
  rw [applyGate_tensorGate, applyGate_one]

/-- The first fixed gate sends the clean flag and label to the flagged
prepared label vector, preserving arbitrary data. -/
theorem qura_mix_before_zero (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (v : QState (ZMod D)) :
    quraMixBefore F *ᵥ quraInput v =
      TensorState (Ket true) (TensorState (ApplyGate F (Ket (0, 0))) v) := by
  have hflip : ApplyGate (permMatrix quraZeroFlip) (quraInput v) =
      TensorState (Ket true) (TensorState (Ket (0, 0)) v) := by
    funext ⟨b, p, i⟩
    rw [applyGate_permMatrix qura_zero_flip_involutive]
    by_cases hp : p = (0, 0) <;> cases b <;>
      simp [quraInput, quraZeroFlip, Qatlib.Foundations.PureStateMath.Ket, hp]
  change _ *ᵥ _ = _ at hflip
  rw [quraMixBefore, ← Matrix.mulVec_mulVec, hflip, qura_ctrl_label_true]

/-- The first fixed gate leaves the off-zero label sector in flag zero unchanged. -/
theorem qura_mix_before_away (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (v : QState (QuraLabelData D)) (hv : ∀ i, v ((0, 0), i) = 0) :
    quraMixBefore F *ᵥ TensorState (Ket false) v = TensorState (Ket false) v := by
  have hflip : ApplyGate (permMatrix quraZeroFlip) (TensorState (Ket false) v) =
      TensorState (Ket false) v := by
    funext ⟨b, p, i⟩
    rw [applyGate_permMatrix qura_zero_flip_involutive]
    by_cases hp : p = (0, 0)
    · subst p
      simp [quraZeroFlip, hv]
    · simp [quraZeroFlip, hp]
  change _ *ᵥ _ = _ at hflip
  rw [quraMixBefore, ← Matrix.mulVec_mulVec, hflip, qura_ctrl_label_false]

/-- The final correction uses the data as a passive spectator. -/
def quraFlagLayout (D : ℕ) :
    ZMod D × (Fin 2 × (ZMod D × ZMod D)) ≃ QuraRegister D where
  toFun p := (finTwoEquiv p.2.1, p.2.2, p.1)
  invFun p := (p.2.2, finTwoEquiv.symm p.1, p.2.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The corrected known flag gate acts at the zero label only. -/
def quraCorrectGate (D : ℕ) (x y : ℝ) :
    Matrix (QuraRegister D) (QuraRegister D) ℂ :=
  relabelGate (quraFlagLayout D)
    (TensorGate (1 : Matrix (ZMod D) (ZMod D) ℂ) (quraFlagAtLabel (0, 0) x y))

/-- The corrected flag gate is unitary. -/
theorem qura_correct_gate_unitary (x y : ℝ) :
    quraCorrectGate D x y ∈ Matrix.unitaryGroup _ ℂ := by
  let A := TensorGate (1 : Matrix (ZMod D) (ZMod D) ℂ)
    (quraFlagAtLabel ((0, 0) : ZMod D × ZMod D) x y)
  have hA : A ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary (by simp) (qura_flag_at_label_unitary _ _ _)
  have hh : Aᴴ * A = 1 := Matrix.mem_unitaryGroup_iff'.mp hA
  change relabelGate _ A ∈ Matrix.unitaryGroup _ ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, relabelGate_conjTranspose,
    relabelGate_mul, hh, relabelGate_one]

/-- The corrected gate acts on each flag slice by its selected matrix. -/
theorem qura_correct_gate_slice (x y : ℝ) (v : QState (QuraRegister D))
    (b : Fin 2) (p : ZMod D × ZMod D) (i : ZMod D) :
    (quraCorrectGate D x y *ᵥ v) (finTwoEquiv b, p, i) =
      ((if p = (0, 0) then quraAlignedFlag x y else 1) *ᵥ
        (fun c => v (finTwoEquiv c, p, i))) b := by
  let e := quraFlagLayout D
  let w := relabelState e.symm v
  let F := quraFlagAtLabel ((0, 0) : ZMod D × ZMod D) x y
  have hv : relabelState e w = v := by
    funext p
    simp [w, relabelState]
  have ht := applyGate_relabelGate e (TensorGate (1 : Matrix (ZMod D) (ZMod D) ℂ) F) w
  rw [hv] at ht
  have hb := congrFun ht (e (i, b, p))
  have hs := congrFun (spectator_gate_slice F w i) (b, p)
  change (quraCorrectGate D x y *ᵥ v) (finTwoEquiv b, p, i) =
    ApplyGate (TensorGate (1 : Matrix (ZMod D) (ZMod D) ℂ) F) w
      (e.symm (e (i, b, p))) at hb
  rw [Equiv.symm_apply_apply, hs] at hb
  exact hb.trans (qura_flag_at_label_run _ _ _ _ _ _)

/-- At all nonzero labels, a flag correction fixes the entire joint state
if its zero-label slice was zero. -/
theorem qura_correct_gate_away (x y : ℝ) (v : QState (QuraRegister D))
    (hv : ∀ b i, v (b, (0, 0), i) = 0) : quraCorrectGate D x y *ᵥ v = v := by
  funext ⟨b, p, i⟩
  obtain ⟨q, rfl⟩ := finTwoEquiv.surjective b
  rw [qura_correct_gate_slice]
  by_cases hp : p = (0, 0)
  · subst p
    simp [hv, Matrix.mulVec, dotProduct]
  · simp [hp]

/-- At label zero, correct the two known residual flag coefficients to
the positive norm in flag zero, with no change to the data. -/
theorem qura_correct_gate_zero (x y : ℝ) (v : QState (ZMod D)) :
    quraCorrectGate D x y *ᵥ
      ((x : ℂ) • quraInput v + (y : ℂ) • TensorState (Ket true) (TensorState (Ket (0, 0)) v)) =
      (Real.sqrt (x ^ 2 + y ^ 2) : ℂ) • quraInput v := by
  funext ⟨b, p, i⟩
  obtain ⟨q, rfl⟩ := finTwoEquiv.surjective b
  rw [qura_correct_gate_slice]
  by_cases hp : p = (0, 0)
  · subst p
    have hIn : (fun c : Fin 2 =>
        (((x : ℂ) • quraInput v + (y : ℂ) • TensorState (Ket true) (TensorState (Ket (0, 0)) v)) :
          QState (QuraRegister D)) (finTwoEquiv c, (0, 0), i)) = v i • ![(x : ℂ), (y : ℂ)] := by
      funext c
      have hc : c = 0 ∨ c = 1 := by omega
      rcases hc with rfl | rfl <;>
        simp [quraInput, Qatlib.Foundations.PureStateMath.Ket, TensorState, finTwoEquiv, mul_comm]
    rw [ite_eq_left rfl, hIn, Matrix.mulVec_smul, qura_aligned_flag_run]
    have hq : q = 0 ∨ q = 1 := by omega
    rcases hq with rfl | rfl <;>
      simp [quraInput, Qatlib.Foundations.PureStateMath.Ket, TensorState, finTwoEquiv, mul_comm]
  · simp [hp, quraInput, Qatlib.Foundations.PureStateMath.Ket, TensorState]

omit [NeZero D] in
/-- A positive coefficient confined to flag one is moved to flag zero
by the same zero-label flip used in the fixed round. -/
theorem qura_correct_positive (y : ℝ) (hy : 0 < y) :
    quraCorrectGate D 0 y = permMatrix (quraZeroFlip (D := D)) := by
  have hr : Real.sqrt (0 ^ 2 + y ^ 2) = y := by simp [Real.sqrt_sq hy.le]
  have hA : quraAlignedFlag 0 y = !![(0 : ℂ), 1; 1, 0] := by
    unfold quraAlignedFlag
    dsimp only
    rw [hr, ite_eq_right hy.ne']
    simp [hy.ne']
  ext ⟨b, p, i⟩ ⟨c, q, j⟩
  by_cases hp : p = q
  · subst q
    by_cases hz : p = (0, 0) <;> cases b <;> cases c <;>
      simp [quraCorrectGate, quraFlagLayout, quraFlagAtLabel, quraZeroFlip, relabelGate,
        Matrix.reindex_apply, select, TensorGate, permMatrix, Matrix.one_apply, hA, hz, finTwoEquiv]
  · cases b <;> cases c <;>
      simp [quraCorrectGate, quraFlagLayout, quraFlagAtLabel, quraZeroFlip, relabelGate,
        Matrix.reindex_apply, select, TensorGate, permMatrix, Matrix.one_apply, hA, hp]

/-- The actual corrected last fixed gate of Eq. (S61). -/
def quraMixAfter (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) (x y : ℝ) :
    Matrix (QuraRegister D) (QuraRegister D) ℂ :=
  quraCorrectGate D x y * quraCtrlLabel Fᴴ

/-- The second mixing gate is unitary and independent of the oracle. -/
theorem qura_mix_after_unitary (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ)
    (hF : F ∈ Matrix.unitaryGroup _ ℂ) (x y : ℝ) :
    quraMixAfter F x y ∈ Matrix.unitaryGroup _ ℂ := by
  have hF' : Fᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hF
  exact Submonoid.mul_mem _ (qura_correct_gate_unitary x y) (qura_ctrl_label_unitary Fᴴ hF')

/-- With full mixing, the second fixed gate is the adjoint in Eq. (S44). -/
theorem qura_mix_after_fixed (F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ) :
    quraMixAfter F 0 1 = (quraMixBefore F)ᴴ := by
  have hPerm : (permMatrix (quraZeroFlip (D := D)))ᴴ = permMatrix quraZeroFlip := by
    ext p q
    have h := qura_zero_flip_involutive (D := D)
    simp only [Matrix.conjTranspose_apply, permMatrix, Matrix.of_apply, apply_ite star, star_one, star_zero]
    have hEq : q = quraZeroFlip p ↔ p = quraZeroFlip q :=
      ⟨fun hq => by rw [hq, h], fun hp => by rw [hp, h]⟩
    simp [hEq]
  have hCtrl : (quraCtrlLabel F)ᴴ = quraCtrlLabel Fᴴ := by
    ext ⟨b, p, i⟩ ⟨c, q, j⟩
    simp only [quraCtrlLabel, controlOracle, select, Matrix.of_apply, Matrix.conjTranspose_apply,
      TensorGate]
    by_cases hbc : b = c
    · subst c
      cases b <;> simp [Matrix.one_apply, eq_comm, apply_ite star, mul_comm]
    · simp [hbc, Ne.symm hbc]
  rw [quraMixAfter, qura_correct_positive 1 one_pos, quraMixBefore, Matrix.conjTranspose_mul, hPerm, hCtrl]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
