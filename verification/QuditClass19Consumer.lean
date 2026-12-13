module

import QatlibQuantumMachineLearning.Papers.QuditClass19.SingleQuditClassifier

/-! Ordinary consumer for `QuditClass19` (`arXiv:1908.08385v1`). -/

set_option autoImplicit false

namespace QuditClass19Consumer

open QatlibQuantumMachineLearning.Papers.QuditClass19
open scoped BigOperators Matrix

example (N : ℕ) (hN : 0 < N) :
    (genHadamard N)ᴴ * genHadamard N = 1 :=
  eq1_eq2_phase_qudit_and_generalized_hadamard.1 N hN

example {N d : ℕ} (hN : 0 < N) (w x : Fin d → ℝ) :
    ∑ k : Fin N, ‖encodedQudit (N := N) w x k‖ ^ 2 = 1 :=
  (eq1_eq2_phase_qudit_and_generalized_hadamard.2.2 hN w x).1

example {N : ℕ} (hN : 0 < N) (m : Fin N → ℕ) (hm : ∀ k, 0 < m k)
    (ψ : (k : Fin N) → Fin (m k) → Fin N → ℂ)
    (hψ : ∀ k i, ∑ a : Fin N, star (ψ k i a) * ψ k i a = 1)
    (U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    let M : ℝ := ∑ k : Fin N, (m k : ℝ)
    let p : Fin N → ℝ := fun k => (1 / (m k : ℝ)) * ∑ i : Fin (m k), ‖(U.mulVec (ψ k i)) k‖ ^ 2
    let E : ℝ := (1 / M) * ∑ k : Fin N, (m k : ℝ) * (1 - p k)
    E = (1 / M) * ∑ k : Fin N, ∑ i : Fin (m k), (1 - ‖(U.mulVec (ψ k i)) k‖ ^ 2) ∧
    0 ≤ E ∧ E ≤ 1 :=
  (eq5_eq6_class_mixture_born_risk_and_distinctions.1 hN m hm ψ hψ U hU).2

example (d N : ℕ) (hN : 1 ≤ N) (hNd : N ≤ d) :
    qClassifierParams d N < fcnnPaperParams d N :=
  sec4_parameter_count_comparison_and_boundary.2.1 d N hN hNd

end QuditClass19Consumer
