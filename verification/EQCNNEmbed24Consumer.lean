import QatlibQuantumMachineLearning.Papers.EQCNNEmbed24.EquivariantEmbeddingAndPooling

set_option autoImplicit false

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.EQCNNEmbed24

example {α : Type*} [Fintype α] [DecidableEq α] (R U M ρ : Matrix α α ℂ)
    (hR : Rᴴ * R = 1) (hR' : R * Rᴴ = 1) (hRU : R * U = U * R) (hRM : R * M = M * R) :=
  eq1_eq2_eq3_invariant_readout R U M ρ hR hR' hRU hRM

example {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (R_A : Matrix α α ℂ) (R_B : Matrix β β ℂ) (hRB : R_Bᴴ * R_B = 1)
    (ρ : Matrix (α × β) (α × β) ℂ) :=
  partialTraceB_factorized_symmetry R_A R_B hRB ρ

example (m : ℕ) := ae1_simultaneous_intertwining m

example (m : ℕ) (hm : 1 ≤ m) := ae2_intertwining_and_incompatibility m hm

example := erratum_e001_eq3_not_necessary_witness

example := erratum_e002_eq8_eigenvector_ratio_not_permutation
