module

import QatlibQuantumMachineLearning.Papers.ThermalQClass20.LindbladThermalClassifier

/-! Ordinary consumer for `ThermalQClass20` (`arXiv:1905.00293v2`). -/

set_option autoImplicit false

namespace ThermalQClass20Consumer

open QatlibQuantumMachineLearning.Papers.ThermalQClass20
open scoped BigOperators Matrix

example (ω : ℝ) (Γ nbar : Fin 2 → ℝ) (hΓ : ∀ i, 0 < Γ i) (hn : ∀ i, 0 < nbar i)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace (thermalGen ω Γ nbar ρ) = 0 ∧
      thermalGen ω Γ nbar (steadyStateRho Γ nbar) = 0 :=
  let h := eq10_eq11_eq23_lindblad_steady_state_and_population_ratio (by decide) ω Γ nbar hΓ hn ρ
  ⟨h.1, h.2.2.1⟩

example (ω : ℝ) (hω : 0 < ω) (Γ T : Fin 2 → ℝ) (hΓ : ∀ i, 0 < Γ i) (hT : ∀ i, 0 < T i)
    (Tmin Tmax τ : ℝ) (hTmin : 0 < Tmin) (hτ : 0 < τ)
    (hlo : ∀ i, Tmin ≤ T i) (hhi : ∀ i, T i ≤ Tmax) :
    (Tmin ≤ steadyVirtualTemp ω Γ T ∧ steadyVirtualTemp ω Γ T ≤ Tmax) ∧
      (τ ≤ steadyVirtualTemp ω Γ T ↔
        0 ≤ ∑ i : Fin 2, Γ i * (boseOcc ω (T i) - boseOcc ω τ)) :=
  let h := eq7_eq9_virtual_temperature_convexity_and_linear_classifier (by decide) ω hω Γ T hΓ hT
    Tmin Tmax τ hTmin hτ hlo hhi
  ⟨h.2.1, h.2.2⟩

example (ω Γ : ℝ) (hω : 0 < ω) (hΓ : 0 < Γ) (T : Fin 2 → ℝ) (hωT : ∀ i, ω < T i) :
    |steadyVirtualTemp ω (fun _ => Γ) T - (∑ i : Fin 2, T i) / (2 : ℝ)| ≤ ω ∧
      ((![1 / Real.log 2, 1 / Real.log 4] : Fin 2 → ℝ) 0 +
        (![1 / Real.log 2, 1 / Real.log 4] : Fin 2 → ℝ) 1) / 2 <
        steadyVirtualTemp 1 (fun _ => 1) ![1 / Real.log 2, 1 / Real.log 4] :=
  let h := eq12_eq24_to_eq29_high_temp_limit_and_finite_temp_gap (by decide) ω Γ hω hΓ T hωT
  ⟨h.1.2.2, h.2⟩

end ThermalQClass20Consumer
