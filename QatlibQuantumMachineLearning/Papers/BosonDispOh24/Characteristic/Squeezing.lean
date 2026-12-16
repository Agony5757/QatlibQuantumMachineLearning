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
import Mathlib.Tactic.Ring

/-!
# Squeezing required for a bounded sample envelope

Theorems 1 and 3 of [BosonDispOh24] give a sufficient sample count with an exponential
factor at the largest allowed query radius. We characterize the squeezing
threshold for that factor and bound the effect of loss before and after the channel.
These results analyze the displayed count for a post-acquisition query.
-/

public section

namespace Qatlib.Papers.BosonDispOh24

/-- At a fixed positive query cutoff, bounding the ideal noise exponent
by a constant is equivalent to an explicit logarithmic squeezing threshold. -/
theorem noise_budget_iff (size budget r : ℝ) (hs : 0 < size) (hb : 0 < budget) :
    size * Real.exp (-2 * r) ≤ budget ↔ (Real.log size - Real.log budget) / 2 ≤ r := by
  rw [← Real.log_le_log_iff (mul_pos hs (Real.exp_pos _)) hb,
    Real.log_mul hs.ne' (Real.exp_pos _).ne', Real.log_exp]
  constructor <;> intro h <;> linarith

/-- At n=m² modes, r=(log m)/2 is one quarter of log n. The worst-radius
sample factor then grows exponentially in m for a fixed positive cutoff. -/
theorem quarter_log_penalty (m κ : ℝ) (hm : 0 < m) :
    Real.exp (2 * Real.exp (-2 * (Real.log m / 2)) * (κ * m ^ 2)) =
      Real.exp (2 * κ * m) := by
  rw [show -2 * (Real.log m / 2) = -Real.log m by ring, Real.exp_neg, Real.exp_log hm]
  congr 1
  field_simp

/-- Along square mode counts, quarter-logarithmic squeezing makes the sample
factor unbounded as the integer square root of the mode count grows. -/
theorem quarter_log_penalty_unbounded (κ : ℝ) (hk : 0 < κ) :
    Filter.Tendsto (fun m : ℕ =>
      Real.exp (2 * Real.exp (-2 * (Real.log (m : ℝ) / 2)) * (κ * (m : ℝ) ^ 2)))
      Filter.atTop Filter.atTop := by
  have h := Real.tendsto_exp_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (show 0 < 2 * κ by positivity))
  apply h.congr'
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  exact (quarter_log_penalty m κ (by exact_mod_cast (show 0 < m by omega))).symm

/-- At the worst allowed squared radius κn, pre-channel and post-channel losses
of size at most B/n and A/n add at most B+2A to the scaled effective noise
when the post-channel transmission is at least one half. -/
theorem lossy_sample_factor_le (n κ r before after a b s : ℝ)
    (hn : 0 < n) (hk : 0 ≤ κ) (hb : before ≤ 1) (ha : 1 / 2 ≤ after)
    (hat : after ≤ 1) (hs : n * Real.exp (-2*r) ≤ s)
    (hlb : n * (1-before) ≤ b) (hla : n * (1-after) ≤ a) :
    Real.exp (2 * (before * Real.exp (-2*r) + (1-before) + (1-after)/after) * (κ*n)) ≤
      Real.exp (2 * κ * (s + b + 2*a)) := by
  apply Real.exp_le_exp.mpr
  have hpos : 0 < after := by linarith
  have hdiv : (1-after)/after ≤ 2*(1-after) := (div_le_iff₀ hpos).mpr (by
    nlinarith [mul_nonneg (sub_nonneg.mpr hat) (show 0 ≤ 2*after-1 by linarith)])
  have hr := mul_le_mul_of_nonneg_right hb (Real.exp_pos (-2*r)).le
  have hnoise : n * (before * Real.exp (-2*r) + (1-before) + (1-after)/after) ≤
      s + b + 2*a := by
    nlinarith [mul_le_mul_of_nonneg_left hr hn.le, mul_le_mul_of_nonneg_left hdiv hn.le]
  nlinarith [mul_le_mul_of_nonneg_left hnoise hk]

end Qatlib.Papers.BosonDispOh24
