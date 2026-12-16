/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FinDistTV
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing with two learning-tree leaf laws

The total variation distance of the terminal laws yields the one-sided
likelihood bounds in [PurifyLearn24], Appendix C. For an equally likely
pair of hypotheses, the success probability carries a baseline of one half;
it is the success advantage that vanishes when the two leaf laws coincide.
-/

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The one-sided sum of leaf mass deficits is the full total variation
distance, as used in [PurifyLearn24], Eq. (C12). -/
theorem leaf_tv_deficit (p q : FinDist X) :
    (∑ x, max 0 (q.prob x - p.prob x)) = tvDist p q := by
  have h (x : X) :
      max 0 (q.prob x - p.prob x) = (|p.prob x - q.prob x| + (q.prob x - p.prob x)) / 2 := by
    rcases le_total (p.prob x) (q.prob x) with hx | hx
    · rw [max_eq_right (sub_nonneg.mpr hx), abs_of_nonpos (sub_nonpos.mpr hx)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr hx), abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
  simp_rw [h, div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    p.sum_one, q.sum_one, sub_self, add_zero, tvDist]
  ring

/-- The one-sided likelihood estimate of [PurifyLearn24], Eq. (C5).
At a leaf of zero reference mass, its likelihood ratio is immaterial to the bound. -/
theorem leaf_tv_threshold (p q : FinDist X) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    tvDist p q ≤
      (∑ x ∈ Finset.univ.filter (fun x => p.prob x / q.prob x ≤ a), q.prob x) + (1 - a) := by
  classical
  rw [← leaf_tv_deficit]
  calc
    _ ≤ ∑ x, ((if p.prob x / q.prob x ≤ a then q.prob x else 0) + q.prob x * (1 - a)) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hn := q.nonneg x
      have hremain := mul_nonneg hn (sub_nonneg.mpr ha₁)
      by_cases h : p.prob x / q.prob x ≤ a
      · rw [ite_eq_left h]
        exact max_le (add_nonneg hn hremain) (by linarith [p.nonneg x])
      · rw [ite_eq_right h, zero_add]
        apply max_le hremain
        rcases hn.eq_or_lt with hzero | hpos
        · have : False := h (by rw [← hzero, div_zero]; exact ha₀)
          exact this.elim
        · have hb := (lt_div_iff₀ hpos).mp (lt_of_not_ge h)
          linarith
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul, q.sum_one, one_mul]

/-- The success probability for an equal-prior test which declares the first
hypothesis with conditional probability `accept x` at leaf `x`. -/
noncomputable def leafTestWin (p q : FinDist X) (accept : X → ℝ) : ℝ :=
  (1 + p.expect accept - q.expect accept) / 2

/-- Total variation bounds test success after including the equal-prior baseline. -/
theorem leaf_test_bound (p q : FinDist X) (accept : X → ℝ)
    (ha₀ : ∀ x, 0 ≤ accept x) (ha₁ : ∀ x, accept x ≤ 1) :
    leafTestWin p q accept ≤ (1 + tvDist p q) / 2 := by
  have he : p.expect accept - q.expect accept =
      ∑ x, (p.prob x - q.prob x) * accept x := by
    simp only [FinDist.expect, sub_mul, Finset.sum_sub_distrib]
  have hb : p.expect accept - q.expect accept ≤ tvDist q p := by
    rw [he, ← leaf_tv_deficit]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases le_total (p.prob x) (q.prob x) with hx | hx
    · rw [max_eq_left (sub_nonpos.mpr hx)]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (ha₀ x)
    · rw [max_eq_right (sub_nonneg.mpr hx)]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hx) (ha₁ x)
  have hsym : tvDist q p = tvDist p q := by simp only [tvDist, abs_sub_comm (q.prob _) (p.prob _)]
  rw [hsym] at hb
  unfold leafTestWin
  linarith

/-- Literal success is one half with identical leaf laws, in which case
the distance is zero. This separates success from the advantage in
[PurifyLearn24], Eq. (C1). -/
theorem leaf_test_equal (p : FinDist X) (accept : X → ℝ) :
    leafTestWin p p accept = 1 / 2 ∧ tvDist p p = 0 := by
  constructor
  · unfold leafTestWin
    ring
  · simp [tvDist]

end Qatlib.Papers.PurifyLearn24.MainResults
