module

import QatlibQuantumMachineLearning.Papers.RobustQLearn14.Upstream

open Qatlib.Papers.RobustQLearn14.MainResults

-- Ordinary consumer check: logarithmic noisy-parity query separation and GF(2) cancellation via the QML wrapper.
example (n : ℕ) (η δ δ' : ℝ) (hn : 1 ≤ n) (hδ : 0 < δ) :
    3 / (δ' ^ 2 * η) * Real.log (4 * (n : ℝ) / δ) =
      3 / (δ' ^ 2 * η) * (Real.log (n : ℝ) + Real.log (4 / δ)) :=
  separation_query_threshold_logarithmic n η δ δ' hn hδ

example {n : ℕ} (y a : Fin n → ZMod 2) :
    (fun i => y i + a i) = 0 ↔ y = a :=
  add_self_eq_zero_iff y a
