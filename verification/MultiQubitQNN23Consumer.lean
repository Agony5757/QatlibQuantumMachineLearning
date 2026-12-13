module

import QatlibQuantumMachineLearning.Papers.MultiQubitQNN23.MultiQubitPotentials

/-! Ordinary consumer for `MultiQubitQNN23` (`arXiv:2105.02756v2`). -/

set_option autoImplicit false

namespace MultiQubitQNN23Consumer

open QatlibQuantumMachineLearning.Papers.MultiQubitQNN23
open scoped Matrix

example (x Ω : ℝ) (hΩ : 0 < Ω) :
    (perceptronHam x Ω *ᵥ eigenState (x / Ω) =
      ((1 / 2 : ℝ) * Real.sqrt (x ^ 2 + Ω ^ 2)) • eigenState (x / Ω)) ∧
    ((1 / 2 : ℝ) * (1 + ((perceptronGate x)ᵀ * pauliZ * perceptronGate x) 0 0) = activation x) := by
  have h := eq1_to_eq11_perceptron_eigenstate_and_heisenberg x Ω hΩ
  exact ⟨h.2.2.2.1, h.2.2.2.2.2.2⟩

example (w₁ w₂ b τ : ℝ) :
    ¬ (∀ b₁ b₂ : Bool, (w₁ * bitToReal b₁ + w₂ * bitToReal b₂ + b > τ) ↔ (b₁ != b₂)) :=
  eq12_to_eq22_xor_and_cnot_representability.1 w₁ w₂ b τ

example (a₁ a₂ a₃ : Bool) :
    (2 * bitToReal a₂ + bitToReal a₃ - 2 * bitToReal a₂ * bitToReal a₃ + bitToReal a₁ > 1) ↔
      isPrime3 a₁ a₂ a₃ = true :=
  (eq18_three_bit_prime_search.2.2 a₁ a₂ a₃).2

example (b₁ b₂ b₃ : Bool) :
    (bitToReal b₁ + bitToReal b₂ + 2 * bitToReal b₃ - (1 / 2 : ℝ) -
      4 * (bitToReal b₁ * bitToReal b₂ * bitToReal b₃) > 1 / 2) ↔
      (b₃ != (b₁ && b₂)) :=
  (eq23_toffoli_representability_and_spin_convention.2.1 b₁ b₂ b₃).2.2

example (w₁ w₂ w₃ b wm τ : ℝ) :
    ¬ (∀ b₁ b₂ b₃ : Bool,
        (w₁ * bitToReal b₁ + w₂ * bitToReal b₂ + w₃ * bitToReal b₃ + b +
          wm * (bitToReal b₂ * bitToReal b₃) > τ) ↔
          (if b₁ then b₂ else b₃) = true) :=
  erratum_e001_eq24_eq25_fredkin_obstruction_and_correction.1 w₁ w₂ w₃ b wm τ

end MultiQubitQNN23Consumer
