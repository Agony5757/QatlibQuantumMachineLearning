module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
import Mathlib.Tactic.Ring

/-!
# Total variation as a one-sided deficit

For finite probability laws, the score differences sum to zero. Half the
absolute difference sum is therefore the sum of the positive differences.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Concepts.Probability

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open scoped BigOperators

/-- Half the absolute difference of normalized masses equals the sum of
their positive deficits. -/
public theorem half_abs_mass_sub_eq_positive_deficit {X : Type*} [Fintype X] (p q : FinDist X) :
    (∑ x, |p.prob x - q.prob x|) / 2 = ∑ x, max 0 (p.prob x - q.prob x) := by
  have habs (d : ℝ) : |d| = 2 * max 0 d - d := by
    by_cases hd : 0 ≤ d
    · rw [abs_of_nonneg hd, max_eq_right hd]
      ring
    · have hneg : d ≤ 0 := le_of_not_ge hd
      rw [abs_of_nonpos hneg, max_eq_left hneg]
      ring
  simp only [habs, Finset.sum_sub_distrib, ← Finset.mul_sum, p.sum_one, q.sum_one]
  ring

end QatlibQuantumMachineLearning.Concepts.Probability
