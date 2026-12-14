module

import QatlibQuantumMachineLearning.Papers.CoherentRKHS17.CoherentStateRKHS

/-! Ordinary consumer for `CoherentRKHS17` (`arXiv:1612.03713v2`). -/

set_option autoImplicit false

namespace CoherentRKHS17Consumer

open QatlibQuantumMachineLearning.Papers.CoherentRKHS17
open scoped Matrix

example {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ) (C b : ℝ)
    (W : Fin P → ℝ) (ξ α μ : Fin N → ℝ)
    (hW : ∀ p : Fin P, W p = ∑ i : Fin N, α i * y i * X i p)
    (hsum0 : (∑ i : Fin N, α i * y i) = 0) (hC : ∀ i : Fin N, α i = C - μ i) :
    primalLagrangian X y C W b ξ α μ = dualLagrangian X y α :=
  svm_dual_and_kernel_density_operator.1 X y C b W ξ α μ hW hsum0 hC

example {P : ℕ} (α₁ α₂ : Fin P → ℂ) :
    (∏ p : Fin P, Real.exp (-(‖α₁ p - α₂ p‖ ^ 2))) =
      Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2)) :=
  (coherent_radial_kernel_and_povm.1 α₁ α₂).1

example {X : Type} [Fintype X] {M : ℕ} (μ : X → ℝ) (ψ : Fin M → X → ℂ)
    (horth : ∀ m n : Fin M,
      (∑ x : X, starRingEnd ℂ (ψ m x) * ψ n x * (μ x : ℂ)) = if m = n then 1 else 0)
    (hNpos : ∀ x : X, 0 < ∑ n : Fin M, ‖ψ n x‖ ^ 2)
    (a : Fin M → ℂ) (x : X) :
    (∑ x' : X, rkhsKernel ψ x' x * (∑ n : Fin M, a n * ψ n x') * (μ x' : ℂ)) =
      ∑ n : Fin M, a n * ψ n x :=
  (mercer_closure_and_generalized_coherent_rkhs.2 μ ψ horth hNpos).2.2.2 a x

end CoherentRKHS17Consumer
