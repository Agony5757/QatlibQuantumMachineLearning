module

import QatlibQuantumMachineLearning.Papers.UnifiedQRC24.ReservoirUniversality

/-! Ordinary consumer for `UnifiedQRC24` (`arXiv:2401.15067v3`). -/

set_option autoImplicit false

namespace UnifiedQRC24Consumer

open QatlibQuantumMachineLearning.Papers.UnifiedQRC24
open scoped BigOperators Matrix

example {U V : Type*} (B : (ℤ → U) → (ℤ → V)) (hTI : IsTimeInvariantFilter B) :
    functionalToFilter (filterToFunctional B) = B :=
  lemma2_6_bcti_filter_functional_bijection.2.2.2.1 B hTI

example {X : Type*} [TopologicalSpace X] [CompactSpace X] (H : Set C(X, ℝ))
    (hconst : ∀ c : ℝ, ContinuousMap.const X c ∈ H)
    (hlin : ∀ f ∈ H, ∀ g ∈ H, ∀ c : ℝ, f + c • g ∈ H)
    (hmul : ∀ f ∈ H, ∀ g ∈ H, f * g ∈ H)
    (hsep : ∀ x y : X, x ≠ y → ∃ f ∈ H, f x ≠ f y)
    (F : C(X, ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ h ∈ H, ∀ x : X, |h x - F x| < ε :=
  lemma2_14_thm2_15_lemma2_19_compact_history_universality.{0, 0, _}.2.2.1
    H hconst hlin hmul hsep F ε hε

example {S U : Type*} [PseudoMetricSpace S] (F : S → U → S) (r : ℝ) (hr : 0 ≤ r)
    (hcontr : ∀ x y u, dist (F x u) (F y u) ≤ r * dist x y)
    (T : ℕ) (x₀ y₀ : S) (u : Fin T → U) :
    dist (runReservoir T F x₀ u) (runReservoir T F y₀ u) ≤ r ^ T * dist x₀ y₀ :=
  lemma3_3_contraction_vs_nonexpansive_cptp.{_, _, 0, 0}.1 F r hr hcontr T x₀ y₀ u

example {α β : Type*} [Fintype α] [Fintype β]
    (O₁ ρ₁ : Matrix α α ℂ) (O₂ ρ₂ : Matrix β β ℂ) :
    Matrix.trace (kronMat O₁ O₂ * kronMat ρ₁ ρ₂) =
      Matrix.trace (O₁ * ρ₁) * Matrix.trace (O₂ * ρ₂) :=
  sec4_spatial_multiplexing_algebra_and_readout.{0, 0, 0, 0, 0, 0, 0, 0, 0, _, _}.2.2.2
    O₁ ρ₁ O₂ ρ₂

end UnifiedQRC24Consumer
