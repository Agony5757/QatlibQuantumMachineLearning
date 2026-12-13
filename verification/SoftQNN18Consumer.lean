module

import QatlibQuantumMachineLearning.Papers.SoftQNN18.ControlledKrausOrder

/-! Ordinary consumer for `SoftQNN18` (`arXiv:1810.05025v1`). -/

set_option autoImplicit false

namespace SoftQNN18Consumer

open QatlibQuantumMachineLearning.Papers.SoftQNN18
open scoped BigOperators Matrix

example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∑ μ : Fin 4, (depolKraus p μ)ᴴ * depolKraus p μ = 1) ∧
      (∑ μ : Fin 2, (ampDampKraus p μ)ᴴ * ampDampKraus p μ = 1) :=
  let h := eq1_p3_kraus_completeness_and_unitality_erratum p hp0 hp1
  ⟨h.1, h.2.2.1⟩

example {α : Type*} [Fintype α]
    (W : Matrix α α ℂ → Matrix α α ℂ) (hW : ∀ (c : ℂ) (X : Matrix α α ℂ), W (c • X) = c • W X)
    (ρ₁ : Matrix (Fin 2) (Fin 2) ℂ) (ρ₂ : Matrix α α ℂ) :
    trLeft (ctrlKraus W (kron ρ₁ ρ₂)) = ρ₁ 0 0 • ρ₂ + ρ₁ 1 1 • W ρ₂ :=
  (eq3_eq5_two_neuron_controlled_kraus W hW ρ₁ ρ₂).2.1

example (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    plusState * ampDampChan p plusState ≠ ampDampChan p plusState * plusState :=
  (eq6_classical_quantum_commutativity_and_discord_witness 1 1 one_ne_zero one_ne_zero).2.1 p hp0 hp1

example {α : Type*} [Fintype α]
    (W₁₃ W₂₃ : Matrix α α ℂ → Matrix α α ℂ)
    (h13 : ∀ (c : ℂ) (X : Matrix α α ℂ), W₁₃ (c • X) = c • W₁₃ X)
    (h23 : ∀ (c : ℂ) (X : Matrix α α ℂ), W₂₃ (c • X) = c • W₂₃ X)
    (h13z : W₁₃ 0 = 0) (h23z : W₂₃ 0 = 0)
    (ρ₁ ρ₂ : Matrix (Fin 2) (Fin 2) ℂ) (ρ₃ : Matrix α α ℂ) :
    ctrlKraus13 W₁₃ (ctrlKraus23 W₂₃ (kron (kron ρ₁ ρ₂) ρ₃)) =
      (ρ₁ 0 0 * ρ₂ 0 0) • kron (kron (projBit 0) (projBit 0)) ρ₃ +
      (ρ₁ 0 0 * ρ₂ 1 1) • kron (kron (projBit 0) (projBit 1)) (W₂₃ ρ₃) +
      (ρ₁ 1 1 * ρ₂ 0 0) • kron (kron (projBit 1) (projBit 0)) (W₁₃ ρ₃) +
      (ρ₁ 1 1 * ρ₂ 1 1) • kron (kron (projBit 1) (projBit 1)) (W₁₃ (W₂₃ ρ₃)) :=
  (eq7_three_neuron_order_and_noncommuting_witness W₁₃ W₂₃ h13 h23 h13z h23z ρ₁ ρ₂ ρ₃).1

end SoftQNN18Consumer
