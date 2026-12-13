module

import QatlibQuantumMachineLearning.Papers.ChaoticMapQRC26.FiniteSamplingAndDegree

/-! Ordinary consumer for `ChaoticMapQRC26` (`arXiv:2509.12071v2`). -/

set_option autoImplicit false

namespace ChaoticMapQRC26Consumer

open QatlibQuantumMachineLearning.Papers.ChaoticMapQRC26
open scoped Matrix

example (M : ℕ) (hM : 0 < M) (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) :
    shotExpect p (shotMean (M := M)) = 2 * p - 1 ∧
    shotExpect p (fun s => (shotMean (M := M) s - (2 * p - 1)) ^ 2) =
      (1 - (2 * p - 1) ^ 2) / (M : ℝ) := by
  have h := eq6_single_qubit_shot_mse_chebyshev_and_nondeterminism M hM p t hp0 hp1 ht
  exact ⟨h.1, h.2.1⟩

example {r d : ℕ} (M : ℕ) (hM : 0 < M) (μ : Fin d → ℝ) (hμ : ∀ i, |μ i| ≤ 1)
    (w : Fin d → ℝ) (W : Matrix (Fin r) (Fin d) ℝ) (CW ε : ℝ)
    (hCW : 0 ≤ CW) (hW : ∀ v : Fin d → ℝ, vecNorm2 (W *ᵥ v) ≤ CW * vecNorm2 v) (hε : 0 < ε)
    (hshot : (d : ℝ) * CW ^ 2 / ε ^ 2 ≤ (M : ℝ)) :
    vecNorm2 (W *ᵥ (fun i => stdErr M (μ i))) ≤ ε :=
  (eq7_to_eq10_readout_propagation_and_shot_bound M hM μ hμ w W CW ε hCW hW hε).2.2.2.2 hshot

example (M : ℕ) (hM : 0 < M) :
    stdErr M (-1) = 0 ∧ (1 : ℝ) < 10 * Real.sqrt ((1 : ℝ) / 10) := by
  have h := errata_e001_e002_page9_missing_squares M hM
  exact ⟨h.1.1, h.2.2.1⟩

example (r : ℝ) (hr : r ≠ 0) (k : ℕ) :
    (polyIterate (logisticPoly r) k).natDegree = 2 ^ k :=
  (sec6A_iterated_polynomial_degree_and_logistic_expansion (logisticPoly r) 2 k
    (sec6A_iterated_polynomial_degree_and_logistic_expansion (logisticPoly r) 2 0
      (by
        have := (sec6A_iterated_polynomial_degree_and_logistic_expansion Polynomial.X 1 0
          Polynomial.natDegree_X (by decide) r hr).2.1
        exact this) (by decide) r hr).2.1 (by decide) r hr).2.2.1

end ChaoticMapQRC26Consumer
