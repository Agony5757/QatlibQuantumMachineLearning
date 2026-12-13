module

import QatlibQuantumMachineLearning.Papers.PermEQCNN24.StochasticPermEQCNN

/-! Ordinary consumer for `PermEQCNN24` (`arXiv:2404.18198v1`). -/

set_option autoImplicit false

namespace PermEQCNN24Consumer

open QatlibQuantumMachineLearning.Papers.PermEQCNN24
open scoped BigOperators Matrix

example {α : Type*} [Fintype α] [DecidableEq α] (R U M ρ : Matrix α α ℂ)
    (hR : Rᴴ * R = 1) (hRU : R * U = U * R) (hRM : R * M = M * R) :
    Matrix.trace (M * (U * (R * ρ * Rᴴ) * Uᴴ)) = Matrix.trace (M * (U * ρ * Uᴴ)) :=
  eq2_equivariance_and_spatial_embeddings.1 R U M ρ hR hRU hRM

example {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (V : Fin m → Matrix β β ℂ) (S : Fin m → Matrix (β × Fin 2) (β × Fin 2) ℂ)
    (M : Fin m → Matrix β β ℂ)
    (hswap : ∀ a : Fin m, (S a)ᴴ * kron (1 : Matrix β β ℂ) pauliZ * S a = kron (M a) 1)
    (ρ₁ : Matrix β β ℂ) :
    trLeft (ctrlUnitary V * kron (unifSelector m) ρ₁ * (ctrlUnitary V)ᴴ) =
      (1 / (m : ℂ)) • ∑ a : Fin m, V a * ρ₁ * (V a)ᴴ :=
  (appendixA_controlled_mixture_and_readout V S M hswap ρ₁).1

example {β : Type*} [Fintype β] [DecidableEq β]
    (P : Equiv.Perm (Fin 4) → Matrix β β ℂ) (hP_unit : ∀ π, (P π)ᴴ * P π = 1)
    (C₁ : Matrix β β ℂ) (hC₁ : ∀ π, P π * C₁ = C₁ * P π)
    (C₂ : Fin 4 → Fin 4 → Matrix β β ℂ) (hC₂_cov : ∀ π i j, P π * C₂ i j = C₂ (π i) (π j) * P π)
    (M : Fin 4 → Matrix β β ℂ) (hM_cov : ∀ π k, P π * M k = M (π k) * P π)
    (ρ : Matrix β β ℂ) (π : Equiv.Perm (Fin 4)) :
    branches4.card = 12 :=
  (s4_stochastic_qcnn_permutation_invariance P hP_unit C₁ hC₁ C₂ hC₂_cov M hM_cov ρ π).1

example (r : ℕ) (hr : 1 ≤ r) :
    halvingBranches 2 = 12 ∧ 2 ^ (2 ^ r - 1) ≤ halvingBranches r :=
  ⟨eq13_pooling_branch_counts_and_scaling.1.2.1,
   eq13_pooling_branch_counts_and_scaling.2.1 r hr⟩

end PermEQCNN24Consumer
