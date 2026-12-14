module

import QatlibQuantumMachineLearning.Papers.CircCentric18.CircuitCentricClassifier

/-! Ordinary consumer for `CircCentric18` (`arXiv:1804.00633v1`). -/

set_option autoImplicit false

namespace CircCentric18Consumer

open QatlibQuantumMachineLearning.Papers.CircCentric18
open scoped Matrix

example (α β γ φ : ℝ) :
    (Complex.exp (Complex.I * (φ : ℂ)) • gateG α β γ)ᴴ *
      (Complex.exp (Complex.I * (φ : ℂ)) • gateG α β γ) = 1 ∧
    (∀ i j : Fin 2, HasDerivAt (fun a : ℝ => gateG a β γ i j)
      (gateG (α + Real.pi / 2) β γ i j) α) :=
  let h := gateG_unitary_and_clcu_derivatives α β γ φ
  ⟨h.1, h.2.1⟩

example (n K : ℕ) (r : Fin K → ℕ) :
    codeBlockGateCount n r ≤ 2 * K * n ∧
    codeBlockGateCount 8 ![1, 3] = 32 :=
  ⟨observation2_resources_and_entangling_example.2.2.1 n K r,
   observation2_resources_and_entangling_example.2.2.2.1.1⟩

example {ι : Type} [Fintype ι] (A B : ι → ℂ)
    (hA : (∑ k : ι, ‖A k‖ ^ 2) = 1) (hB : (∑ k : ι, ‖B k‖ ^ 2) = 1) :
    (∑ k : ι, (starRingEnd ℂ (A k) * B k).re) =
      2 * (∑ k : ι, ‖((1 / 2 : ℂ) * (A k + B k))‖ ^ 2) - 1 :=
  (readout_hadamard_test_and_unitary_noise.{0, 0, 0}.2.1 A B hA hB).2

end CircCentric18Consumer
