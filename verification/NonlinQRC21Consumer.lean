import QatlibQuantumMachineLearning.Papers.NonlinQRC21.InputEncodingLinearity

set_option autoImplicit false

open scoped BigOperators Matrix
open QatlibQuantumMachineLearning.Papers.NonlinQRC21

example
    {α ι κ : Type*}
    [Fintype α]
    [Fintype ι]
    [DecidableEq ι]
    (τ : ι → Matrix α α ℂ)
    (c : ι → ℂ)
    (hc : ∀ m, c m ≠ 0)
    (horth : ∀ k m, Matrix.trace ((τ k)ᴴ * τ m) = if k = m then c k else 0)
    (a : ι → ℝ → ℂ)
    (M : κ → ι → ℂ)
  := eq5_eq6_basis_linearity_criterion τ c hc horth a M

example
    {α ι : Type*}
    [Fintype α]
    [Fintype ι]
    (B2 : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix α α ℂ)
    (C : ι → Matrix α α ℂ)
    (a b : ι → ℂ)
  := eq23_eq24_eq27_coherent_vs_mixed_and_mixture B2 B C a b

example :=
  erratum_e001_eq23_pauli_x_factor_two

example {α : Type*} [Fintype α] (H L B : Matrix α α ℂ) (a u : ℂ) :=
  eq31_traceless_unital_and_erratum_e002_nonunital_qubit H L B a u

example (γ c y₀ t₀ t : ℝ) (hγ : γ ≠ 0) :=
  eq17_eq18_damped_ode_and_erratum_e003 γ c y₀ t₀ t hγ
