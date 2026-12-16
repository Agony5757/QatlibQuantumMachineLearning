/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# Repetition count for the measured confidence bound

An explicit ceiling count realizes the logarithmic repetition order of
HKOT Proposition 2.4 when the actual tail is `exp(-M/4)`.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- A positive count with a logarithmic upper bound achieves the requested confidence. -/
theorem hkot_confidence_repetition_count (η : ℝ) (hη : 0 < η) (hη' : η < 1) :
    ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ 4 * Real.log η⁻¹ + 1 ∧ Real.exp (-(M : ℝ) / 4) ≤ η := by
  let x := 4 * Real.log η⁻¹
  have hlog : Real.log η < 0 := Real.log_neg hη hη'
  have hx : 0 < x := by
    dsimp only [x]
    rw [Real.log_inv]
    linarith
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr hx, (Nat.ceil_lt_add_one hx.le).le, ?_⟩
  calc
    _ ≤ Real.exp (Real.log η) := by
      apply Real.exp_le_exp.mpr
      have hxForm : x = -4 * Real.log η := by
        dsimp only [x]
        rw [Real.log_inv]
        ring
      have hce : -4 * Real.log η ≤ (⌈x⌉₊ : ℝ) := hxForm.symm.le.trans (Nat.le_ceil x)
      linarith only [hce]
    _ = _ := Real.exp_log hη

end Qatlib.Papers.AmpInvReqTang26.Reductions
