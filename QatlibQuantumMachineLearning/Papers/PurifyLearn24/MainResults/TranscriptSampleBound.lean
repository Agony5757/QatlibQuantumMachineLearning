/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.LeafLikelihood
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# From transcript comparison to a two-copy round lower bound

For [PurifyLearn24], Appendix C.2.b, the finite moment correction and
memory-dependent variation contribute different terms. If two transcript
laws satisfy their respective comparisons, a test with positive advantage
requires a number of rounds proportional to the smaller of the square root
of the input dimension and the input-to-memory dimension ratio.
-/

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A pointwise multiplicative comparison to a surrogate law incurs the
omitted mass in addition to the surrogate's variation from the reference. -/
theorem leaf_tv_dom (p r q : FinDist X) {a : ℝ} (ha : a ≤ 1)
    (hdom : ∀ x, a * r.prob x ≤ p.prob x) :
    tvDist p q ≤ tvDist r q + (1 - a) := by
  rw [← leaf_tv_deficit, ← leaf_tv_deficit]
  calc
    _ ≤ ∑ x, (max 0 (q.prob x - r.prob x) + (1 - a) * r.prob x) := by
      apply Finset.sum_le_sum
      intro x _
      have hx := hdom x
      apply max_le
      · exact add_nonneg (le_max_left _ _) (mul_nonneg (sub_nonneg.mpr ha) (r.nonneg x))
      · have hm := le_max_right 0 (q.prob x - r.prob x)
        linarith [hx, hm]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, r.sum_one, mul_one]

/-- Two finite transcript laws can be compared through a common reference law. -/
theorem leaf_tv_triangle (p q r : FinDist X) : tvDist p q ≤ tvDist p r + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  rw [abs_sub_comm (q.prob x) (r.prob x)]
  exact abs_sub_le _ _ _

/-- The finite round bound allows slack `s` in each surrogate's variation
bound. The relevant remaining test advantage is `η - s`. -/
theorem memory_lb_slack (p₁ p₂ r₁ r₂ q : FinDist X) (accept : X → ℝ) (t : ℕ)
    {D K C η s : ℝ} (hD : 0 < D) (hK : 0 < K) (hC : 0 < C) (hgap : s < η)
    (ha₀ : ∀ x, 0 ≤ accept x) (ha₁ : ∀ x, accept x ≤ 1)
    (hwin : 1 / 2 + η ≤ leafTestWin p₁ p₂ accept)
    (h₁ : ∀ x, (1 - 4 * (t : ℝ) ^ 2 / D) * r₁.prob x ≤ p₁.prob x)
    (h₂ : ∀ x, (1 - 4 * (t : ℝ) ^ 2 / D) * r₂.prob x ≤ p₂.prob x)
    (hv₁ : tvDist r₁ q ≤ C * (t : ℝ) * K / D + s)
    (hv₂ : tvDist r₂ q ≤ C * (t : ℝ) * K / D + s) :
    min (Real.sqrt ((η - s) * D / 8)) ((η - s) * D / (2 * C * K)) ≤ (t : ℝ) := by
  have hp : 0 < η - s := sub_pos.mpr hgap
  have ha : 1 - 4 * (t : ℝ) ^ 2 / D ≤ 1 := by
    linarith [show 0 ≤ 4 * (t : ℝ) ^ 2 / D by positivity]
  have hTV := (leaf_tv_triangle p₁ p₂ q).trans (add_le_add
    ((leaf_tv_dom p₁ r₁ q ha h₁).trans (add_le_add hv₁ le_rfl))
    ((leaf_tv_dom p₂ r₂ q ha h₂).trans (add_le_add hv₂ le_rfl)))
  have hl : 2 * η ≤ tvDist p₁ p₂ := by linarith [leaf_test_bound p₁ p₂ accept ha₀ ha₁]
  apply le_of_not_gt
  intro ht
  have hs := ht.trans_le (min_le_left _ _)
  have hr := ht.trans_le (min_le_right _ _)
  have hs' : (t : ℝ) ^ 2 < (η - s) * D / 8 := by
    have hn : 0 ≤ (η - s) * D / 8 := by positivity
    have hsqrt := Real.sq_sqrt hn
    nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < Real.sqrt ((η - s) * D / 8) + (t : ℝ) by positivity)]
  have hsq : 8 * (t : ℝ) ^ 2 / D < η - s := (div_lt_iff₀ hD).mpr (by linarith)
  have hlin : 2 * (C * (t : ℝ) * K / D) < η - s := by
    have hmul := (lt_div_iff₀ (show 0 < 2 * C * K by positivity)).mp hr
    rw [show 2 * (C * (t : ℝ) * K / D) = ((t : ℝ) * (2 * C * K)) / D by ring]
    exact (div_lt_iff₀ hD).mpr hmul
  have hsum : tvDist p₁ p₂ ≤ 2 * (C * (t : ℝ) * K / D) + 8 * (t : ℝ) ^ 2 / D + 2 * s :=
    hTV.trans_eq (by ring)
  linarith only [hl, hsum, add_lt_add hlin hsq]

/-- An explicit lower bound on two-copy rounds from the two comparison
inequalities in Appendix C.2.b, with no additive slack. `D` is the input
dimension and `K` is the quantum memory dimension. -/
theorem memory_round_lb (p₁ p₂ r₁ r₂ q : FinDist X) (accept : X → ℝ) (t : ℕ)
    {D K C η : ℝ} (hD : 0 < D) (hK : 0 < K) (hC : 0 < C) (hη : 0 < η)
    (ha₀ : ∀ x, 0 ≤ accept x) (ha₁ : ∀ x, accept x ≤ 1)
    (hwin : 1 / 2 + η ≤ leafTestWin p₁ p₂ accept)
    (h₁ : ∀ x, (1 - 4 * (t : ℝ) ^ 2 / D) * r₁.prob x ≤ p₁.prob x)
    (h₂ : ∀ x, (1 - 4 * (t : ℝ) ^ 2 / D) * r₂.prob x ≤ p₂.prob x)
    (hv₁ : tvDist r₁ q ≤ C * (t : ℝ) * K / D)
    (hv₂ : tvDist r₂ q ≤ C * (t : ℝ) * K / D) :
    min (Real.sqrt (η * D / 8)) (η * D / (2 * C * K)) ≤ (t : ℝ) := by
  simpa only [sub_zero] using memory_lb_slack p₁ p₂ r₁ r₂ q accept t hD hK hC hη ha₀ ha₁ hwin h₁ h₂
    (by simpa only [add_zero] using hv₁) (by simpa only [add_zero] using hv₂)

end Qatlib.Papers.PurifyLearn24.MainResults
