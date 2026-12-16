/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTForwardPower

@[expose] public section

/-!
# Counting queries through fresh repeats of a powered stage

Equation (59) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
charges each effective base query the current power of the residual.
The total below charges the actual compiled words for every repetition
and every stage on a fixed record. Base-measurement readout and reset
can separate the recorded words without changing their query counts.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators
open Qatlib.Foundations.QueryWordCore.Circuit

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The source's linear repetition schedule and a worst-case base budget give
a linear-in-inverse-precision total over the actual forward query words. -/
theorem hkot_repeated_word_budget (T m Q : ℕ) (V : ℕ → Matrix I I ℂ)
    (words : ℕ → ℕ → Circuit I)
    (hQ : ∀ j ≤ T, ∀ r < 140000 * (T - j + 1 + m), QueryCount (words j r) ≤ Q) :
    (∑ j ∈ Finset.range (T + 1), ∑ r ∈ Finset.range (140000 * (T - j + 1 + m)),
        QueryCount (hkotCompile (V j)ᴴ (2 ^ j) (words j r))) ≤
      (Q * 140000) * ((m + 2) * 2 ^ (T + 1)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (T + 1), ∑ _r ∈ Finset.range (140000 * (T - j + 1 + m)),
        2 ^ j * Q := by
      apply Finset.sum_le_sum
      intro j hj
      apply Finset.sum_le_sum
      intro r hr
      rw [hkot_compile_count]
      exact Nat.mul_le_mul_left _ (hQ j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        r (Finset.mem_range.mp hr))
    _ = (Q * 140000) * (∑ j ∈ Finset.range (T + 1), 2 ^ j * (T - j + 1 + m)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      change (140000 * (T - j + 1 + m)) * (2 ^ j * Q) =
        (Q * 140000) * (2 ^ j * (T - j + 1 + m))
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (hkot_weighted_queries T m)

end Qatlib.Papers.AmpInvReqTang26.Reductions
