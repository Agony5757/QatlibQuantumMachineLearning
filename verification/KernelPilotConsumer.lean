module

import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotFraction

open QatlibQuantumMachineLearning.Papers.KernelAccuracy

example :
    axisHitProbability (Finset.univ : Finset (Fin 4))
      (fun axis => (1 : ℝ) ≤ coordinateAccuracy oneGoodAxis id axis) 1 = 1 / 4 :=
  pilot_fraction_can_overestimate.2.2.2

example {J : Type*} {pilot final : Finset J} (retained : pilot ⊆ final) (hFinal : final.Nonempty)
    (j : J) (hj : j ∈ pilot) (score : J → ℝ) :
    score j ≤ sampledAxisScore final hFinal score :=
  pilot_target_le_final_score retained hFinal score (score j) ⟨j, hj, le_rfl⟩
