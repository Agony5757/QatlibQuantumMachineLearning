module

import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotConfidence
meta import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotConfidence
import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotFraction

open QatlibQuantumMachineLearning.Papers.KernelAccuracy

private theorem onlyTwo : (Finset.range 3).filter (2 ≤ ·) = {2} := by
  ext x
  simp
  omega

example : pilotUpperTail 4 2 2 2 = (1 / 6 : ℚ) := by
  norm_num [pilotUpperTail, onlyTwo, Nat.choose]

/-- info: 3 / 4 -/
#guard_msgs in
#eval pilotLowerFraction 4 2 2 (1 / 5)

example :
    let axes : Finset (Fin 4) := Finset.univ
    let score := coordinateAccuracy oneGoodAxis id
    let threshold := fun sample : Finset (Fin 4) => if 0 ∈ sample then (1 : ℝ) else 1 / 2
    let pool := axes.powersetCard 2
    ((((pool.filter fun sample =>
      let good := axes.filter (threshold sample ≤ score ·)
      (good.card : ℚ) / 4 < pilotLowerFraction 4 2 (sample ∩ good).card (1 / 25)).card : ℕ) : ℚ) /
        pool.card) ≤ 1 / 5 := by
  convert pilot_lower_fraction_adaptive_threshold_error_le
    (Finset.univ : Finset (Fin 4)) (coordinateAccuracy oneGoodAxis id)
    (fun sample => if (0 : Fin 4) ∈ sample then (1 : ℝ) else 1 / 2) 2 (by decide)
    (error := 1 / 5) (by norm_num) using 1
  norm_num

open scoped Classical in
example :
    let runs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun pair => pair.1 ≠ pair.2)
    Real.exp (-3) <
      (((runs.filter fun pair =>
        ¬ ∃ axis ∈ (Finset.univ : Finset (Fin 4)).erase pair.2,
          1 ≤ coordinateAccuracy oneGoodAxis id axis).card : ℝ) / runs.card) := by
  have witness := singleton_pilot_fixed_optimum_miss
  dsimp only at witness ⊢
  rw [witness.2.2.1]
  exact witness.2.2.2
