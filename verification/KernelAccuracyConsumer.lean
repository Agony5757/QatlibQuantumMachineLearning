module

import QatlibQuantumMachineLearning.Papers.KernelAccuracy.MinimumAccuracy

open QatlibQuantumMachineLearning.Papers.KernelAccuracy

example (features : Fin 3 → Fin 2 → ℝ) (labels : Fin 3 → Bool) :
    minAxisAccuracy features labels ≤ optimumLinearAccuracy features labels :=
  min_axis_accuracy_le_optimum features labels

example :
    axisRule (fun _ : Fin 3 => fun _ : Fin 2 => (1 : ℝ)) 0 1 true 0 = false := by
  norm_num [axisRule]
