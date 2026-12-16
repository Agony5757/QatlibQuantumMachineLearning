/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Qatlib.Concepts.Query.Conversion.GramQueryCore.GramRealization.GramQueryRealization
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraQubitRotation

@[expose] public section

/-!
# The two label sectors in unitary reversal

The clean zero label and the uniform vector on the remaining labels
give the rotation components in [QURA](https://arxiv.org/abs/2403.04704v1),
Equations (S42), (S45)–(S50), and (S59). The two components extend
linearly to arbitrary data inputs, and all adjustable label gates
can be fixed independently of the supplied oracle.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.GramQueryCore.GramRealization (gram_equal_actual_unitary_transport)
open Qatlib.Foundations.PureStateMath

/-- The product of the two Fourier labels and the original data register. -/
abbrev QuraLabelData (D : ℕ) := (ZMod D × ZMod D) × ZMod D

/-- The reversal workspace before adding the private conjugation work. -/
abbrev QuraRegister (D : ℕ) := Bool × QuraLabelData D

/-- The original fixed angle with sine the inverse of the data dimension. -/
def quraAdvance (D : ℕ) : ℝ := Real.arcsin (1 / (D : ℝ))

/-- The uniform label vector on all labels except zero. -/
def quraOtherLabel (D : ℕ) : QState (ZMod D × ZMod D) :=
  fun p => if p = (0, 0) then 0 else (Real.sqrt (D ^ 2 - 1 : ℕ) : ℂ)⁻¹

/-- The orthogonal label vector has zero amplitude in its zero slice. -/
@[simp] theorem qura_other_label_zero (D : ℕ) : quraOtherLabel D (0, 0) = 0 := by
  simp [quraOtherLabel]

/-- The number of labels outside zero is positive for D at least two. -/
private theorem qura_other_count_pos (D : ℕ) (hD : 2 ≤ D) : 0 < D ^ 2 - 1 := by
  have h := Nat.mul_le_mul hD hD
  rw [pow_two]
  omega

/-- The nonzero-label superposition is normalized. -/
theorem qura_other_label_normalized (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    Normalized (quraOtherLabel D) := by
  let k := D ^ 2 - 1
  have hk : 0 < k := qura_other_count_pos D hD
  have hpow : ‖(Real.sqrt (k : ℝ) : ℂ)⁻¹‖ ^ 2 = (k : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity)]
  change (∑ p : ZMod D × ZMod D, ‖quraOtherLabel D p‖ ^ 2) = 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
  simp only [qura_other_label_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  calc
    _ = ∑ _p ∈ (Finset.univ : Finset (ZMod D × ZMod D)).erase (0, 0), (k : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro p hp
      simpa only [quraOtherLabel, ite_eq_right (Finset.mem_erase.mp hp).1] using hpow
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, ZMod.card, ← pow_two]
      change k • (k : ℝ)⁻¹ = 1
      rw [nsmul_eq_mul, mul_inv_cancel₀]
      exact_mod_cast hk.ne'

/-- The fixed sine and cosine give the zero and nonzero-label parts of
the full uniform label state. -/
theorem qura_uniform_decompose (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    reversalUniform D = (Real.sin (quraAdvance D) : ℂ) • Ket (0, 0) +
      (Real.cos (quraAdvance D) : ℂ) • quraOtherLabel D := by
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : 0 < (D : ℝ) := by linarith
  have hu : 1 / (D : ℝ) ≤ 1 := (div_le_one hpos).mpr (by linarith)
  have hsin : Real.sin (quraAdvance D) = 1 / (D : ℝ) :=
    Real.sin_arcsin (by
      have h := div_nonneg zero_le_one hpos.le
      linarith) hu
  have hsq : Real.cos (quraAdvance D) = Real.sqrt ((D ^ 2 - 1 : ℕ) : ℝ) / D := by
    rw [quraAdvance, Real.cos_arcsin]
    have h1 : 1 ≤ D ^ 2 := by have := qura_other_count_pos D hD; omega
    calc
      _ = Real.sqrt ((((D ^ 2 - 1 : ℕ) : ℝ)) / (D : ℝ) ^ 2) := by
        congr 1
        rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
        field_simp
      _ = _ := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le]
  have hK : (Real.sqrt (D ^ 2 - 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by
      exact_mod_cast qura_other_count_pos D hD)).ne'
  funext p
  by_cases hp : p = (0, 0)
  · subst p
    simp [reversalUniform, hsin]
  · simp [reversalUniform, hsq, quraOtherLabel, Qatlib.Foundations.PureStateMath.Ket, hp]
    field_simp

/-- The known adjustable target label, in the zero and nonzero sectors. -/
def quraMixedLabel (D : ℕ) (α : ℝ) : QState (ZMod D × ZMod D) :=
  (Real.sqrt (1 - α ^ 2) : ℂ) • Ket (0, 0) + (α : ℂ) • quraOtherLabel D

/-- The adjustable label target is normalized for the original parameter interval. -/
theorem qura_mixed_label_normalized (D : ℕ) [NeZero D] (hD : 2 ≤ D)
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    Normalized (quraMixedLabel D α) := by
  have hα2 : 0 ≤ 1 - α ^ 2 := by nlinarith [mul_nonneg hα (sub_nonneg.mpr hα')]
  have normK : ‖(Real.sqrt (1 - α ^ 2) : ℂ)‖ ^ 2 = 1 - α ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hα2]
  have hn := qura_other_label_normalized D hD
  change (∑ p : ZMod D × ZMod D, ‖quraOtherLabel D p‖ ^ 2) = 1 at hn
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))] at hn
  simp only [qura_other_label_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hn
  change (∑ p : ZMod D × ZMod D, ‖quraMixedLabel D α p‖ ^ 2) = 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0, 0))]
  have hz : quraMixedLabel D α (0, 0) = (Real.sqrt (1 - α ^ 2) : ℂ) := by
    simp [quraMixedLabel]
  rw [hz, normK]
  have hsum :
      (∑ p ∈ (Finset.univ : Finset (ZMod D × ZMod D)).erase (0, 0), ‖quraMixedLabel D α p‖ ^ 2) =
        α ^ 2 := by
    calc
      _ = α ^ 2 * ∑ p ∈ (Finset.univ : Finset (ZMod D × ZMod D)).erase (0, 0),
          ‖quraOtherLabel D p‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        have hp' := (Finset.mem_erase.mp hp).1
        simp [quraMixedLabel, Qatlib.Foundations.PureStateMath.Ket, hp', mul_pow,
          Complex.norm_real, Real.norm_of_nonneg hα]
      _ = _ := by rw [hn, mul_one]
  rw [hsum]
  ring

/-- A fixed legal unitary prepares the adjustable label target of Eq. (S59). -/
theorem qura_mixed_label_gate (D : ℕ) [NeZero D] (hD : 2 ≤ D)
    (α : ℝ) (hα : 0 ≤ α) (hα' : α ≤ 1) :
    ∃ F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ,
      F ∈ Matrix.unitaryGroup _ ℂ ∧ ApplyGate F (Ket (0, 0)) = quraMixedLabel D α := by
  let S : Matrix (ZMod D × ZMod D) Unit ℂ := fun p _ => Ket (0, 0) p
  let T : Matrix (ZMod D × ZMod D) Unit ℂ := fun p _ => quraMixedLabel D α p
  have hGram : Sᴴ * S = Tᴴ * T := by
    ext a b
    change Inner (Ket ((0, 0) : ZMod D × ZMod D)) (Ket (0, 0)) =
      Inner (quraMixedLabel D α) (quraMixedLabel D α)
    rw [(normalized_iff_inner_self _).mp (normalized_ket _),
      (normalized_iff_inner_self _).mp (qura_mixed_label_normalized D hD α hα hα')]
  obtain ⟨F, hF, ht⟩ := gram_equal_actual_unitary_transport _ Unit S T hGram
  refine ⟨F, hF, ?_⟩
  funext p
  exact congrArg (fun M : Matrix (ZMod D × ZMod D) Unit ℂ => M p ()) ht

/-- A fixed legal unitary sends the zero label to the orthogonal label as in Eq. (S42). -/
theorem qura_other_label_gate (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    ∃ F : Matrix (ZMod D × ZMod D) (ZMod D × ZMod D) ℂ,
      F ∈ Matrix.unitaryGroup _ ℂ ∧ ApplyGate F (Ket (0, 0)) = quraOtherLabel D := by
  obtain ⟨F, hF, hAct⟩ := qura_mixed_label_gate D hD 1 zero_le_one le_rfl
  exact ⟨F, hF, hAct.trans (by simp [quraMixedLabel])⟩

/-- The initial label and flag are zero. -/
def quraInput {D : ℕ} [NeZero D] (v : QState (ZMod D)) : QState (QuraRegister D) :=
  TensorState (Ket false) (TensorState (Ket (0, 0)) v)

/-- The clean target component has zero flag and zero label. -/
def quraZero {D : ℕ} [NeZero D] (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) :
    QState (QuraRegister D) := quraInput (Uᴴ *ᵥ v)

/-- The other component is obtained through the adjoint decoder on nonzero labels. -/
def quraOther {D : ℕ} [NeZero D] (U : Matrix (ZMod D) (ZMod D) ℂ) (v : QState (ZMod D)) :
    QState (QuraRegister D) :=
  TensorState (Ket false) ((reversalDecoder U)ᴴ *ᵥ TensorState (quraOtherLabel D) v)

/-- A label-controlled operator and its adjoint preserve a vanishing zero slice. -/
theorem qura_select_zero_slice {D : ℕ} [NeZero D]
    (B : (ZMod D × ZMod D) → Matrix (ZMod D) (ZMod D) ℂ) (w : QState (QuraLabelData D))
    (hw : ∀ i, w ((0, 0), i) = 0) (adj : Bool) (i : ZMod D) :
    ((if adj then (select B)ᴴ else select B) *ᵥ w) ((0, 0), i) = 0 := by
  cases adj
  · simp [select, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, hw]
  · simp [select, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      apply_ite star, ite_mul, hw]

/-- The two rotation components occupy mutually orthogonal sectors, even
when their data vectors differ. -/
theorem qura_zero_other_orthogonal {D : ℕ} [NeZero D]
    (U : Matrix (ZMod D) (ZMod D) ℂ) (v w : QState (ZMod D)) :
    Inner (quraZero U v) (quraOther U w) = 0 := by
  rw [inner_apply]
  apply Finset.sum_eq_zero
  intro p _
  obtain ⟨b, l, i⟩ := p
  by_cases hl : l = (0, 0)
  · subst l
    have hz := qura_select_zero_slice (fun p : ZMod D × ZMod D => reversalDecoderSelect U p.1 p.2)
      (TensorState (quraOtherLabel D) w) (fun j => by simp) true i
    change ((reversalDecoder U)ᴴ *ᵥ TensorState (quraOtherLabel D) w) ((0, 0), i) = 0 at hz
    simp [quraOther, TensorState, hz]
  · simp [quraZero, quraInput, TensorState, Qatlib.Foundations.PureStateMath.Ket, hl]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
