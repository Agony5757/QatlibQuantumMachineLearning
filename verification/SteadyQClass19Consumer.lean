module

import QatlibQuantumMachineLearning.Papers.SteadyQClass19.CollisionSteadyState

/-! Ordinary consumer for `SteadyQClass19` (`arXiv:1810.02261v2`). -/

set_option autoImplicit false

namespace SteadyQClass19Consumer

open QatlibQuantumMachineLearning.Papers.SteadyQClass19
open scoped BigOperators Matrix

example (γ φ z θ : ℝ) :
    (exchangeUnitary γ φ)ᴴ * exchangeUnitary γ φ = 1 ∧
      (Matrix.trace (pauliZ * collisionChan γ φ (diagState z) (resState θ))).re =
        (Real.cos γ) ^ 2 * z + (Real.sin γ) ^ 2 * Real.cos θ :=
  let h := eq1_eq4_exchange_collision_and_homogenization γ φ z θ
  ⟨h.1, h.2.2.1.2⟩

example {N : ℕ} (q γ z_R : Fin N → ℝ)
    (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin N, q i = 1)
    (hS_pos : 0 < ∑ i : Fin N, q i * (Real.sin (γ i)) ^ 2) (z : ℝ) :
    mixMagStep q γ z_R z = z ↔ z = steadyMag q γ z_R :=
  (eq5_eq6_multi_reservoir_steady_state q γ z_R hq_nn hq_sum hS_pos).2.1 z

example (θ_1 θ_2 : ℝ) (h10 : 0 ≤ θ_1) (h11 : θ_1 ≤ Real.pi) (h20 : 0 ≤ θ_2) (h21 : θ_2 ≤ Real.pi) :
    0 ≤ (Real.cos θ_1 + Real.cos θ_2) / 2 ↔ θ_1 + θ_2 ≤ Real.pi :=
  (stationary_readout_decisions_and_3input_nonconvexity.2.1 θ_1 θ_2 h10 h11 h20 h21).2

end SteadyQClass19Consumer
