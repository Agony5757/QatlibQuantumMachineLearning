/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite-size loss in the Haar moment coefficient

The Haar moments in [PurifyLearn24], Appendix C.2, replace one inverse
dimension per vector input by an inverse ascending factorial. The exact
successive ratio gives the quadratic-in-rounds finite-size loss.
-/

set_option autoImplicit false

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The actual factorial coefficient relative to independent factors of
one over the dimension. -/
noncomputable def haarNormalizer (d p : ℕ) : ℝ :=
  (d : ℝ) ^ p * ((d - 1).factorial : ℝ) / ((d - 1 + p).factorial : ℝ)

private theorem haar_norm_succ {d : ℕ} (hd : 0 < d) (p : ℕ) :
    haarNormalizer d (p + 1) = haarNormalizer d p * ((d : ℝ) / (d + (p : ℝ))) := by
  have he : d - 1 + (p + 1) = (d - 1 + p) + 1 := by omega
  have hsucc : (d - 1 + p) + 1 = d + p := by omega
  have hfac : (((d - 1 + p).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hD : (d : ℝ) + (p : ℝ) ≠ 0 := ne_of_gt (by positivity)
  rw [haarNormalizer, he, Nat.factorial_succ, hsucc, Nat.cast_mul, Nat.cast_add,
    pow_succ, haarNormalizer]
  field_simp [hfac, hD]

/-- The exact sphere normalization loses at most p(p-1)/(2d) relative
to replacing each moment denominator with d. This bound holds even
when that loss exceeds one. -/
theorem haar_normalizer_bounds {d : ℕ} (hd : 0 < d) (p : ℕ) :
    1 - (p : ℝ) * ((p : ℝ) - 1) / (2 * d) ≤ haarNormalizer d p ∧
      haarNormalizer d p ≤ 1 := by
  have hD : (0 : ℝ) < d := by exact_mod_cast hd
  induction p with
  | zero =>
    have hf : (((d - 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    simp [haarNormalizer, hf]
  | succ p ih =>
    rw [haar_norm_succ hd]
    let s := (p : ℝ) / ((d : ℝ) + p)
    have hsum : 0 < (d : ℝ) + p := by positivity
    have hs : 0 ≤ s := by positivity
    have hratio : (d : ℝ) / (d + (p : ℝ)) = 1 - s := by
      dsimp only [s]
      field_simp [hsum.ne']
      ring
    have hle : s ≤ (p : ℝ) / d := by
      apply div_le_div_of_nonneg_left (by positivity) hD
      linarith
    have hratio₀ : 0 ≤ (d : ℝ) / (d + (p : ℝ)) := by positivity
    constructor
    · calc
        _ = 1 - (p : ℝ) * ((p : ℝ) - 1) / (2 * d) - (p : ℝ) / d := by
          rw [Nat.cast_succ]
          field_simp [hD.ne']
          ring
        _ ≤ haarNormalizer d p - s :=
          sub_le_sub ih.1 hle
        _ ≤ haarNormalizer d p - haarNormalizer d p * s :=
          sub_le_sub_left (mul_le_of_le_one_left hs ih.2) _
        _ = _ := by rw [hratio]; ring
    · rw [hratio] at hratio₀ ⊢
      exact (mul_le_of_le_one_left hratio₀ ih.2).trans (sub_le_self _ hs)

end Qatlib.Papers.PurifyLearn24.MainResults
