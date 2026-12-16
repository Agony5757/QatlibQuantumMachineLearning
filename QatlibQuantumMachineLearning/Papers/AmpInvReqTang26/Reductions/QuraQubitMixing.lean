/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraEncoding
public import Qatlib.Concepts.Query.Conversion.GramQueryCore.GramRealization.GramQueryRealization
public import Qatlib.Concepts.Execution.Machines.LocalMachine.LocalTransport.ControlledQueryCircuit

@[expose] public section

/-!
# The fixed mixing gate for two-dimensional reversal

In the [unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1),
Lemma S4, the fixed gate exchanges the label-zero component with
a flagged orthogonal label vector. This module constructs the
fixed, oracle-independent gates and verifies both required actions.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.GramQueryCore.GramRealization (gram_equal_actual_unitary_transport)
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle controlOracle_unitary)
open Qatlib.Foundations.PureStateMath

/-- Two source Fourier label registers, each of dimension two. -/
abbrev QuraQubitLabel := ZMod 2 × ZMod 2

/-- Both label registers and the original data register. -/
abbrev QuraQubitPairData := QuraQubitLabel × ZMod 2

/-- The extra amplifier flag, the label registers and the data. -/
abbrev QuraQubitRegister := Bool × QuraQubitPairData

/-- The uniform state on the three labels orthogonal to the zero label. -/
def quraQubitOtherLabel : QState QuraQubitLabel :=
  fun z => if z = (0, 0) then 0 else (Real.sqrt 3 : ℂ)⁻¹

/-- The source orthogonal label vector has zero coordinate at the zero label. -/
theorem qura_qubit_other_label_zero : quraQubitOtherLabel (0, 0) = 0 := by
  simp [quraQubitOtherLabel]

/-- The orthogonal label vector has unit norm. -/
theorem qura_qubit_other_label_normalized : Normalized quraQubitOtherLabel := by
  have hpow : ‖(Real.sqrt 3 : ℂ)⁻¹‖ ^ 2 = (1 / 3 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change (∑ z : QuraQubitLabel, ‖quraQubitOtherLabel z‖ ^ 2) = 1
  let zero : QuraQubitLabel := (0, 0)
  have hz : zero ∈ (Finset.univ : Finset QuraQubitLabel) := Finset.mem_univ _
  rw [← Finset.sum_erase_add _ _ hz]
  simp only [zero, qura_qubit_other_label_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  calc
    _ = ∑ _z ∈ (Finset.univ : Finset QuraQubitLabel).erase (0, 0), (1 / 3 : ℝ) := by
      apply Finset.sum_congr rfl
      intro z hz
      simpa only [quraQubitOtherLabel, ite_eq_right (Finset.mem_erase.mp hz).1] using hpow
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
      norm_num [QuraQubitLabel, Fintype.card_prod, ZMod.card]

/-- The two-dimensional instance of the normalized source label
decomposition, with coefficients one half and square root of three over two. -/
theorem qura_qubit_uniform_decompose :
    reversalUniform 2 = (1 / 2 : ℂ) • Ket (0, 0) +
      ((Real.sqrt 3 : ℂ) / 2) • quraQubitOtherLabel := by
  have hpos : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne'
  funext z
  by_cases hz : z = (0, 0)
  · subst z
    simp [reversalUniform, quraQubitOtherLabel]
  · simp [reversalUniform, quraQubitOtherLabel, Qatlib.Foundations.PureStateMath.Ket, hz]
    field_simp

/-- There is a fixed unitary realizing the source choice of `F`,
since the two fixed label states are normalized. -/
theorem qura_qubit_mixing_unitary_exists :
    ∃ F : Matrix QuraQubitLabel QuraQubitLabel ℂ,
      F ∈ Matrix.unitaryGroup QuraQubitLabel ℂ ∧
      ApplyGate F (Ket (0, 0)) = quraQubitOtherLabel := by
  let S : Matrix QuraQubitLabel Unit ℂ := fun p _ => Ket (0, 0) p
  let T : Matrix QuraQubitLabel Unit ℂ := fun p _ => quraQubitOtherLabel p
  have hGram : Sᴴ * S = Tᴴ * T := by
    ext a b
    change Qatlib.Foundations.PureStateMath.Inner (Ket ((0, 0) : QuraQubitLabel)) (Ket (0, 0)) =
      Qatlib.Foundations.PureStateMath.Inner quraQubitOtherLabel quraQubitOtherLabel
    rw [(normalized_iff_inner_self _).mp (normalized_ket _),
      (normalized_iff_inner_self _).mp qura_qubit_other_label_normalized]
  obtain ⟨F, hFu, hFT⟩ := gram_equal_actual_unitary_transport _ Unit S T hGram
  refine ⟨F, hFu, ?_⟩
  funext p
  exact congrArg (fun M : Matrix QuraQubitLabel Unit ℂ => M p ()) hFT

/-- One fixed choice of the allowed source gate `F`. -/
def quraQubitF : Matrix QuraQubitLabel QuraQubitLabel ℂ :=
  Classical.choose qura_qubit_mixing_unitary_exists

/-- The chosen fixed gate is unitary. -/
theorem qura_qubit_f_unitary : quraQubitF ∈ Matrix.unitaryGroup QuraQubitLabel ℂ :=
  (Classical.choose_spec qura_qubit_mixing_unitary_exists).1

/-- The chosen fixed gate sends label zero to the orthogonal source label vector. -/
theorem qura_qubit_f_seed :
    ApplyGate quraQubitF (Ket (0, 0)) = quraQubitOtherLabel :=
  (Classical.choose_spec qura_qubit_mixing_unitary_exists).2

/-- Flip the flag exactly at the zero control label, preserving all other coordinates. -/
def quraQubitZeroFlip (p : QuraQubitRegister) : QuraQubitRegister :=
  (if p.2.1 = (0, 0) then !p.1 else p.1, p.2)

/-- The zero-label flip is an involutive permutation. -/
private theorem qura_qubit_zero_flip_involutive : Function.Involutive quraQubitZeroFlip := by
  intro p
  by_cases h : p.2.1 = (0, 0) <;> simp [quraQubitZeroFlip, h]

/-- The source `G`, tensored with the data identity, first flips the flag on
label zero and then applies fixed `F` when the flag is on. -/
def quraQubitG : Matrix QuraQubitRegister QuraQubitRegister ℂ :=
  controlOracle (TensorGate quraQubitF (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) *
    permMatrix quraQubitZeroFlip

/-- The mixing gate is a unitary independent of the oracle. -/
theorem qura_qubit_g_unitary : quraQubitG ∈ Matrix.unitaryGroup QuraQubitRegister ℂ :=
  Submonoid.mul_mem _ (controlOracle_unitary (tensorGate_unitary qura_qubit_f_unitary (by simp)))
    (permMatrix_unitary qura_qubit_zero_flip_involutive)

/-- A known controlled matrix on a definite flag transforms only its chosen slice. -/
private theorem qura_control_basis {I : Type} [Fintype I] [DecidableEq I]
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

/-- Starting with the zero flag and zero label, the actual fixed gate
returns the one flag, the orthogonal source label and the original data. -/
theorem qura_qubit_g_zero (v : QState (ZMod 2)) :
    quraQubitG *ᵥ TensorState (Ket false) (TensorState (Ket (0, 0)) v) =
      TensorState (Ket true) (TensorState quraQubitOtherLabel v) := by
  have hflip : ApplyGate (permMatrix quraQubitZeroFlip)
      (TensorState (Ket false) (TensorState (Ket (0, 0)) v)) =
        TensorState (Ket true) (TensorState (Ket (0, 0)) v) := by
    funext ⟨b, p, i⟩
    rw [applyGate_permMatrix qura_qubit_zero_flip_involutive]
    by_cases hp : p = (0, 0) <;> cases b <;>
      simp [quraQubitZeroFlip, Qatlib.Foundations.PureStateMath.Ket, hp]
  change _ *ᵥ _ = _ at hflip
  rw [quraQubitG, ← Matrix.mulVec_mulVec, hflip, qura_control_basis]
  change TensorState (Ket true) (ApplyGate
    (TensorGate quraQubitF (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) (TensorState (Ket (0, 0)) v)) = _
  rw [applyGate_tensorGate, qura_qubit_f_seed, applyGate_one]

/-- A vector in the zero-flag sector whose zero-label slice vanishes is
unchanged by the actual mixing gate, even with entangled label and data. -/
theorem qura_qubit_g_away (w : QState QuraQubitPairData)
    (hw : ∀ i, w ((0, 0), i) = 0) :
    quraQubitG *ᵥ TensorState (Ket false) w = TensorState (Ket false) w := by
  have hflip : ApplyGate (permMatrix quraQubitZeroFlip) (TensorState (Ket false) w) =
      TensorState (Ket false) w := by
    funext ⟨b, p, i⟩
    rw [applyGate_permMatrix qura_qubit_zero_flip_involutive]
    by_cases hp : p = (0, 0)
    · subst p
      simp [quraQubitZeroFlip, hw]
    · simp [quraQubitZeroFlip, hp]
  change _ *ᵥ _ = _ at hflip
  rw [quraQubitG, ← Matrix.mulVec_mulVec, hflip, qura_control_basis]
  simp

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
