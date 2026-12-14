module

import QatlibQuantumMachineLearning.Papers.SubsampleQKA24.SubsamplingQKA

/-! Ordinary consumer for `SubsampleQKA24` (`arXiv:2401.02879v2`). -/

namespace SubsampleQKA24Consumer

open QatlibQuantumMachineLearning.Papers.SubsampleQKA24

example {k : ℕ} (K : Fin k → Fin k → ℝ) (y : Fin k → ℝ) (hy : ∀ i, y i ^ 2 = 1) :
    |subsetKTA K y| ≤ 1 :=
  subset_kta_bound_and_ratio_distinction.1 K y hy

example : subLoopQueries .full 2 1 1 < fullTrainQueries .full 10 1 ∧
    fullTrainQueries .full 10 1 < subEndToEndQueries .full 10 2 1 1 :=
  query_conventions_and_speedup_audit.2.2.2

example (m k s T T' : ℕ) (hT : 1 ≤ T) (hs : 0 < s) (hqk : 0 < matrixQueries .symOffDiag k) :
    subEndToEndQueries .symOffDiag m k s T' < fullTrainQueries .symOffDiag m T ↔
      (T' : ℝ) < ((matrixQueries .symOffDiag m : ℝ) / ((s : ℝ) * (matrixQueries .symOffDiag k : ℝ))) *
        ((T - 1 : ℕ) : ℝ) :=
  query_conventions_and_speedup_audit.2.2.1 .symOffDiag m k s T T' hT hs hqk

example {Ω : Type} [Fintype Ω] (p e : Ω → ℝ) (σk : ℝ) (s : ℕ)
    (hp : ∀ ω, 0 ≤ p ω) (hsum : (∑ ω : Ω, p ω) = 1) (hσ : 0 ≤ σk) (hs : 0 < s)
    (hvar : (∑ ω : Ω, p ω * (e ω) ^ 2) ≤ σk ^ 2 / (s : ℝ)) :
    (∑ ω : Ω, p ω * |e ω|) ≤ σk / Real.sqrt (s : ℝ) :=
  subsample_averaging_variance_and_l1_bound.1 p e σk s hp hsum hσ hs hvar

end SubsampleQKA24Consumer
