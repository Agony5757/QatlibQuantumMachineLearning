/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.EstimationParameterRange
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveEstimation

@[expose] public section

/-!
# Large-dimension matching for forward amplitude estimation

[TangWright2025], Section 1.1, compares the inverse-free estimation lower
bound to the naive flag-sampling query count when dimension is large.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Qatlib.Papers.AmpInvReqTang26.AccessModel

/-- On the large-dimension interval of the nontrivial error domain, the
estimation lower bound has the same scale as the proved fixed number
of naive sampling queries. The success of that actual sampler is
shown by `Qatlib.Papers.AmpInvReqTang26.Reductions.naive_forward_amplitude_estimation`. -/
theorem naive_estimation_large_dimension_matching :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (eps : ℝ) (hd : 0 < d), 0 < eps → eps ≤ 1 / 2 →
        1 / eps ^ 2 ≤ ((2 * d : ℕ) : ℝ) →
        ((naiveEstimationBudget eps : ℝ) ≤ 101 / eps ^ 2) ∧
        (∀ (anc n : ℕ) (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)),
          Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
          Alg.goodData = (fun i => decide (i.val < d)) →
          SolvesEstimation Alg n eps → c * (1 / eps ^ 2) ≤ (n : ℝ)) := by
  obtain ⟨c, hc, hLower⟩ := forward_estimation_lower_bound_at_most_half
  refine ⟨c, hc, ?_⟩
  intro d eps hd he hHalf hLarge
  obtain ⟨_, _, hBudget⟩ := naive_estimation_budget_bounds eps he
  refine ⟨hBudget (by linarith), ?_⟩
  intro anc n Alg hs hg hsolves
  have h := hLower d anc eps n Alg hd he hHalf hs hg hsolves
  rwa [min_eq_right hLarge] at h

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
