module

import QatlibQuantumMachineLearning.Papers.ProperQPAC24.ClassicalCouponLearner
import Mathlib.Tactic.NormNum

open QatlibQuantumMachineLearning.Papers.ProperQPAC24
open Finset

private def fixedGuess : Finset (Fin 20) :=
  univ.filter fun i => i.val < 15

private noncomputable def guessingRule (_ : Fin 0 → Fin 20) (G : Finset (Fin 20)) : ℝ :=
  if G = fixedGuess then 1 else 0

example : classicalCouponSuccess 15 1 guessingRule ≤ 1 / 2 := by
  have hguess : fixedGuess ∈ couponSetChoices 20 15 := by
    rw [mem_couponSetChoices]
    decide
  have hNonneg : ∀ w G, G ∈ couponSetChoices 20 15 → 0 ≤ guessingRule w G := by
    intro w G _
    unfold guessingRule
    split <;> norm_num
  have hMass : ∀ w, ∑ G ∈ couponSetChoices 20 15, guessingRule w G = 1 := by
    intro w
    simp only [guessingRule, sum_ite_eq', ite_eq_left hguess]
  have hTail : (univ.filter (fun w : Fin 0 → Fin 15 =>
      15 - 10 * 1 ≤ (couponWordSupport w).card)).card = 0 := by decide
  have h := classicalCouponSuccess_le rfl (by decide : 0 < 15)
    (by decide : 1 ≤ 1) (by decide : 10 * 1 ≤ 15) guessingRule hNonneg hMass
  rw [hTail] at h
  simpa only [Nat.cast_zero, zero_div, add_zero] using h

#check @classicalCouponSuccess_lt_of_samples_lt
