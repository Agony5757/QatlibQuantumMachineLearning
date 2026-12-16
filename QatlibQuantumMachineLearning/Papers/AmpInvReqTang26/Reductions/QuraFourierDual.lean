/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraWeyl

@[expose] public section

/-!
# Fourier duality of the reversal select blocks

The [unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1),
Lemma S2, exchanges the two Weyl-select block families under Fourier
transform on the labels. The identities use every residue for both
labels and apply to arbitrary matrices, including unitary oracles.
The displayed coefficients absorb the common input and output uniform
state factor, so only one factor of the dimension is divided out here.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.QuditTeleport.TeleportCore (conj_stdAddChar sum_stdAddChar_mul)

variable {D : ℕ} [NeZero D]

/-- Orthogonality of one Fourier sum picks exactly the requested residue. -/
private theorem reversal_character_pick (a : ZMod D) (f : ZMod D → ℂ) :
    (D : ℂ)⁻¹ * ∑ k : ZMod D, (∑ j : ZMod D, ZMod.stdAddChar ((a - k) * j)) * f k =
      f a := by
  have ha (k : ZMod D) : a - k = 0 ↔ k = a := by rw [sub_eq_zero, eq_comm]
  simp only [sum_stdAddChar_mul, ha, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' _ _ (fun k => (D : ℂ) * f k)]
  simp only [Finset.mem_univ, ite_true]
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne D
  rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The Weyl family summed on the conjugated oracle gives the full
adjoint identity of Lemma S1. -/
theorem reversal_weyl_sum_adjoint (U : Matrix (ZMod D) (ZMod D) ℂ) :
    (D : ℂ)⁻¹ • ∑ k : ZMod D, ∑ j : ZMod D,
      reversalEncoderSelect (U.map star) j k = Uᴴ := by
  rw [reversal_weyl_sum_transpose]
  rfl

/-- The Fourier transform of the encoder select on the conjugated oracle
gives the adjoint of the shifted decoder at each label, as in (S8). -/
theorem reversal_encoder_fourier_dual (U : Matrix (ZMod D) (ZMod D) ℂ) (r t : ZMod D) :
    (D : ℂ)⁻¹ • ∑ k : ZMod D, ∑ j : ZMod D,
      ZMod.stdAddChar (-r * j + -t * k) • reversalEncoderSelect (U.map star) j k =
      (reversalDecoderSelect U r t)ᴴ := by
  ext m n
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, reversal_encoder_select_apply,
    Matrix.map_apply, Matrix.conjTranspose_apply, reversal_decoder_select_apply, star_mul]
  have hsum (k : ZMod D) :
      (∑ j : ZMod D, ZMod.stdAddChar (-r * j + -t * k) *
          (ZMod.stdAddChar ((m - n - k) * j) * star (U (m - k) (n + k)))) =
        (∑ j : ZMod D, ZMod.stdAddChar (((m - n - r) - k) * j)) *
          (ZMod.stdAddChar (-t * k) * star (U (m - k) (n + k))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hsum]
  rw [reversal_character_pick]
  have hm : m - (m - n - r) = n + r := by abel
  have hn : n + (m - n - r) = m - r := by abel
  rw [hm, hn]
  rw [show star (ZMod.stdAddChar ((m - n - r) * t)) =
      ZMod.stdAddChar (-((m - n - r) * t)) from conj_stdAddChar _]
  rw [show -t * (m - n - r) = -((m - n - r) * t) by ring]
  exact mul_comm _ _

/-- The Fourier transform of the shifted decoder gives the adjoint of
the encoder select on the conjugated oracle at each label, as in (S9). -/
theorem reversal_decoder_fourier_dual (U : Matrix (ZMod D) (ZMod D) ℂ) (r t : ZMod D) :
    (D : ℂ)⁻¹ • ∑ j : ZMod D, ∑ k : ZMod D,
      ZMod.stdAddChar (-r * j + -t * k) • reversalDecoderSelect U j k =
      (reversalEncoderSelect (U.map star) r t)ᴴ := by
  ext m n
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, reversal_decoder_select_apply,
    Matrix.conjTranspose_apply, reversal_encoder_select_apply, Matrix.map_apply, star_mul, star_star]
  have hsum (j : ZMod D) :
      (∑ k : ZMod D, ZMod.stdAddChar (-r * j + -t * k) *
          (ZMod.stdAddChar ((n - m - j) * k) * U (m + j) (n - j))) =
        (∑ k : ZMod D, ZMod.stdAddChar (((n - m - t) - j) * k)) *
          (ZMod.stdAddChar (-r * j) * U (m + j) (n - j)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hsum]
  rw [reversal_character_pick]
  have hm : m + (n - m - t) = n - t := by abel
  have hn : n - (n - m - t) = m + t := by abel
  rw [hm, hn]
  rw [show star (ZMod.stdAddChar ((n - m - t) * r)) =
      ZMod.stdAddChar (-((n - m - t) * r)) from conj_stdAddChar _]
  rw [show -r * (n - m - t) = -((n - m - t) * r) by ring]
  exact mul_comm _ _

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
