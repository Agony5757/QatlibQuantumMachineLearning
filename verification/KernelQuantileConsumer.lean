module

import QatlibQuantumMachineLearning.Papers.KernelAccuracy.QuantileCoverage
import Mathlib.Tactic.NormNum

open QatlibQuantumMachineLearning.Papers.KernelAccuracy

set_option autoImplicit false

/-- Inspecting two distinct axes out of four hits the one good axis
with probability 1/2. -/
example : axisHitProbability (Finset.univ : Finset (Fin 4)) (fun j => j = 0) 2 = 1/2 := by
  rw [axis_hit_probability_eq _ _ _ (by decide)]
  have hBad : ((Finset.univ : Finset (Fin 4)).filter (fun j => j ≠ 0)).card = 3 := by decide
  have hTotal : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  rw [hBad, hTotal]
  norm_num [Nat.choose]
