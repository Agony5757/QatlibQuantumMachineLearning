module

import QatlibQuantumMachineLearning.Papers.ExtDQNN25.IsometryAndChannelUniversality

/-! Ordinary consumer for `ExtDQNN25` (`arXiv:2502.09526v1`). -/

set_option autoImplicit false

namespace ExtDQNN25Consumer

open QatlibQuantumMachineLearning.Papers.ExtDQNN25
open scoped BigOperators Matrix

example {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β]
    (V₁ : Matrix β α ℂ) (V₂ : Matrix γ β ℂ) (h₁ : V₁ᴴ * V₁ = 1) (h₂ : V₂ᴴ * V₂ = 1) :
    (V₂ * V₁)ᴴ * (V₂ * V₁) = 1 :=
  eq1_eq5_unitary_to_isometry_and_product.{0, 0, _, _, _, 0, 0, 0}.2.1 V₁ V₂ h₁ h₂

example (d₁ d₂ : ℕ) (h : d₁ ≤ d₂) :
    d₁ + ∑ m : Fin d₁, 2 * (d₂ - m.1 - 1) = 2 * d₁ * d₂ - d₁ ^ 2 :=
  eq6_eq42_composite_isometry_count_reachability_and_erratum.2.2.2.1 d₁ d₂ h

example {d₁ d₂ : ℕ} (K : Fin d₂ × Fin d₁ → Matrix (Fin d₂) (Fin d₁) ℂ)
    (hK : ∑ e, (K e)ᴴ * K e = 1) (ρ : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (extPerceptronIso K)ᴴ * extPerceptronIso K = 1 ∧
      trRight (extPerceptronIso K * ρ * (extPerceptronIso K)ᴴ) = ∑ e, K e * ρ * (K e)ᴴ :=
  let h := eq15_eq49_extended_universality_vs_bottleneck.1 K hK
  ⟨h.1, h.2 ρ⟩

end ExtDQNN25Consumer
