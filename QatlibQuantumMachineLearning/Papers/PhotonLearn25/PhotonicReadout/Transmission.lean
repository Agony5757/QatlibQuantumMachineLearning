/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Loss and the Bell-sampling envelope

[PhotonLearn25], Supplement B.2, Eqs. (S5)–(S7), specifies the gain of the
estimator in terms of transmission after displacement and squeezing at
displacement. We solve the transmission requirement for a prescribed budget
on the effective noise. The constraint applies to the displayed sufficient
sample count.
-/

public section

namespace Qatlib.Papers.PhotonLearn25

/-- Meeting a target effective noise level requires nonnegative slack above the
squeezed noise and a minimum transmission determined by that slack. The
endpoint at zero slack is attained only at full transmission. -/
theorem noise_target_iff (transmission squeezed target : ℝ) (ht : 0 < transmission)
    (hu : transmission ≤ 1) :
    squeezed + (1-transmission)/transmission ≤ target ↔
      squeezed ≤ target ∧ 1/(1 + target - squeezed) ≤ transmission := by
  have hl : 0 ≤ (1-transmission)/transmission := div_nonneg (sub_nonneg.mpr hu) ht.le
  constructor
  · intro h
    have hs : squeezed ≤ target := by linarith
    refine ⟨hs, (div_le_iff₀ (by linarith : 0 < 1 + target - squeezed)).mpr ?_⟩
    have hm := (div_le_iff₀ ht).mp (show (1-transmission)/transmission ≤ target-squeezed by linarith)
    nlinarith
  · rintro ⟨hs, h⟩
    have hm := (div_le_iff₀ (by linarith : 0 < 1 + target - squeezed)).mp h
    have hb : (1-transmission)/transmission ≤ target-squeezed :=
      (div_le_iff₀ ht).mpr (by nlinarith)
    linarith

/-- Any fixed post-displacement loss imposes a squeezing-independent lower
envelope on the sufficient sample factor, strictly above one at each positive squared radius. -/
theorem loss_floor_sample_factor (transmission r radiusSq : ℝ) (ht : 0 < transmission)
    (hu : transmission < 1) (hb : 0 < radiusSq) :
    1 < Real.exp (2 * ((1-transmission)/transmission) * radiusSq) ∧
    Real.exp (2 * ((1-transmission)/transmission) * radiusSq) ≤
      Real.exp (2 * (Real.exp (-2*r) + (1-transmission)/transmission) * radiusSq) := by
  constructor
  · apply Real.one_lt_exp_iff.mpr
    have : 0 < 1 - transmission := sub_pos.mpr hu
    positivity
  · apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (Real.exp_pos (-2*r)).le hb.le]

end Qatlib.Papers.PhotonLearn25
