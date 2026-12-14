module

import QatlibQuantumMachineLearning.Papers.TailorKernel20.TailoredSwapKernel

/-! Ordinary consumer for `TailorKernel20` (`arXiv:1909.02611v2`). -/

set_option autoImplicit false

namespace TailorKernel20Consumer

open QatlibQuantumMachineLearning.Papers.TailorKernel20

example {d M : ℕ} (n : ℕ) (w : Fin M → ℝ) (x : Fin M → Fin d → ℂ) (xt : Fin d → ℂ)
    (hw : ∀ m, 0 ≤ w m) (hsum : (∑ m : Fin M, w m) = 1) :
    (1 / 2 : ℝ) ≤ swapPostProb n w x xt false :=
  (swap_post_selection_pauli_robustness_and_helstrom.1 n w x xt hw hsum).2.1

example (θ : ℝ) (w : Fin 2 → ℝ) :
    hadamardExpect w ![false, true] ![exX1, exX2] (exTestPhased θ) = 0 ∧
    hadamardExpect ![1, 0] ![false, true] ![exX1, exX2] (exTest 0) = 1 / Real.sqrt 2 :=
  ⟨(eq11_eq13_phase_audit_and_separation.2.2.2 θ w).1,
   eq11_eq13_phase_audit_and_separation.2.1⟩

example :
    forkingQubits 1 16 3 4 = 79 ∧ forkingToffolis 1 16 3 4 = 163 ∧ forkingCNOTs 1 16 3 4 = 134 :=
  quantum_forking_resource_counts.1

end TailorKernel20Consumer
