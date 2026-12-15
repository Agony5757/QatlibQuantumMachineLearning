module

import QatlibQuantumMachineLearning.Papers.QAEKernel24.SimplifiedQAEClassifier

/-! Ordinary consumer for `QAEKernel24` (`arXiv:2403.17453v1`). -/

namespace QAEKernel24Consumer

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.QAEKernel24

example : cnot01 * zzOp * cnot01ᴴ = izOp :=
  clifford_reduction_and_sqkc_threshold.1.2

example (a a_hat Nq : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hΔ : 0 < |a - 1 / 2|) (hgt : 2 * Real.pi / |a - 1 / 2| < Nq) (hge : 2 * Real.pi ≤ Nq)
    (herr : |a_hat - a| ≤ qaeErrorBound a Nq) :
    predictFromProbOne a_hat = predictFromProbOne a :=
  (qae_error_bound_and_margin_classification.2 a a_hat Nq h0 h1 hΔ hgt hge herr).2

example (t : ℕ) (ht : 1 ≤ t) :
    qaeGroverOracleCalls t = 2 ^ (t + 1) - 2 ∧ qaeTotalOracleCalls t = 2 ^ (t + 1) - 1 :=
  ⟨(table1_oracle_counts_and_quadratic_scaling.2.1 t ht).1,
   (table1_oracle_counts_and_quadratic_scaling.2.1 t ht).2.1⟩

example (a Δ δ Nc : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (hΔ : 0 < Δ) (hδ : 0 < δ)
    (hNc : 1 / (4 * δ * Δ ^ 2) ≤ Nc) :
    (a * (1 - a) / Nc) / Δ ^ 2 ≤ δ :=
  table1_oracle_counts_and_quadratic_scaling.2.2 a Δ δ Nc h0 h1 hΔ hδ hNc

end QAEKernel24Consumer
