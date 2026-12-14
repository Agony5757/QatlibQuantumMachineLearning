module

import QatlibQuantumMachineLearning.Papers.NoisyQKernel24.NoisyKernelPower

/-! Ordinary consumer for `NoisyQKernel24` (`arXiv:2401.17526v1`). -/

namespace NoisyQKernel24Consumer

open QatlibQuantumMachineLearning.Papers.NoisyQKernel24

example : eq20Wrapper 1 2 < 0 :=
  depolarized_kernel_resolvent_and_domain_audit.2.2.2

example (lam z₁ z₂ : ℝ) (hlam : 0 < lam) (hz1 : 0 ≤ z₁) (hle : z₁ ≤ z₂) (hz2 : z₂ < 1) :
    eq20Wrapper lam z₁ ≤ eq20Wrapper lam z₂ :=
  (depolarized_kernel_resolvent_and_domain_audit.2.2.1 lam z₁ z₂ hlam hz1 hle hz2).2.2.2

example {n : ℕ} (i : Fin n) :
    (symElemE i i * symElemE i i) i i = 4 ∧
    ((1 / 2 : ℝ) • (symElemE i i + symElemE i i)) i i = 2 :=
  (lemmaE1_diagonal_audit_and_shot_budgets.2.1 i).2

example (n : ℕ) (D lam : ℝ) (hD : 0 < D) (hlam : 0 < lam) :
    worstRegMat n D lam * worstRegInv n D lam = 1 :=
  sherman_morrison_worst_hypothesis_and_balanced_labels.1 n D lam hD hlam

example {n : ℕ} (D lam : ℝ) (y : Fin n → ℝ) (hD : 0 < D) (hlam : 0 < lam)
    (h0 : (∑ j : Fin n, y j) = 0) :
    worstHypothesis D lam y = 0 :=
  sherman_morrison_worst_hypothesis_and_balanced_labels.2.2.2 D lam y hD hlam h0

end NoisyQKernel24Consumer
