module

import QatlibQuantumMachineLearning.Papers.DeepReup25.DeepReupload

/-! Ordinary consumer for `DeepReup25` (`arXiv:2505.20337v1`). -/

namespace DeepReup25Consumer

open QatlibQuantumMachineLearning.Papers.DeepReup25

example (N : ℕ) (ε σ2 L : ℝ) (hε : 0 < ε) (hσ : 0 < σ2)
    (hL : ((N : ℝ) + 2) * Real.log 2 + 2 * Real.log (1 / ε) ≤ L * σ2) :
    1 + ((2 : ℝ) ^ N - 1) * Real.exp (-(L * σ2)) ≤ (4 + ε ^ 2) / 4 :=
  purity_divergence_bridge_and_threshold.2.2.2.1 N ε σ2 L hε hσ hL

example (μ₁ μ₂ μ₃ A₁ A₂ A₃ c : ℝ) (v : Fin 3 → ℝ)
    (h1 : A₁ ^ 2 ≤ 1) (h2 : A₂ ^ 2 ≤ c) (h3 : A₃ ^ 2 ≤ c) (hc : c ≤ 1) :
    vecNormSq ((expBlockR μ₁ μ₂ μ₃ A₁ A₂ A₃).mulVec v) ≤ c * vecNormSq v :=
  pauli_transfer_contraction_and_thm31.2.1 μ₁ μ₂ μ₃ A₁ A₂ A₃ c v h1 h2 h3 hc

example (ε s2 : ℝ) (L : ℕ) (hε : 0 < ε) (hle : ε ≤ 1 / 4) (hs2 : 0 < s2)
    (hL : (3 : ℝ) * Real.log 2 + 2 * Real.log (1 / ε) ≤ (L : ℝ) * s2) :
    ε < |repeatedTwoExpectedZ s2 L - 0| :=
  repeated_upload_approx_and_thm32_counterexample.2.2.2 ε s2 L hε hle hs2 hL

example {M : ℕ} (w f h : Fin M → ℝ) (ε : ℝ) (hw : ∀ m, 0 ≤ w m)
    (hEh : |∑ m : Fin M, w m * h m| ≤ ε) :
    |∑ m : Fin M, w m * f m| - ε ≤ ∑ m : Fin M, w m * |f m - h m| :=
  (prediction_error_bounds_prop33.2 w f h ε hw hEh).1

end DeepReup25Consumer
