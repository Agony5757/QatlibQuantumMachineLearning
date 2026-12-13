module

import QatlibQuantumMachineLearning.Papers.QuantumWiener26.QuantumWienerArchitecture

/-! Ordinary consumer for `QuantumWiener26` (`arXiv:2601.04812v1`). -/

set_option autoImplicit false

namespace QuantumWiener26Consumer

open QatlibQuantumMachineLearning.Papers.QuantumWiener26
open scoped BigOperators Matrix

example {n : ℕ} (MR MI NR NI : Matrix (Fin n) (Fin n) ℝ)
    (hMR : MRᵀ = MR) (hMI : MIᵀ = -MI) :
    let Q : Matrix (Bool × Fin n) (Bool × Fin n) ℝ := (1 / 2 : ℝ) • 1
    let Cq := quadProj n * passiveC NR NI
    let Dq := quadProj n
    Q * Cqᵀ + passiveL NR NI * Q * Dqᵀ = 0 :=
  (thm1_passive_qss_care_and_zero_kalman_gain MR MI NR NI hMR hMI).2.2.2.1

example (α ω s₁ s₂ t : ℝ) :
    (oscC α 0 * dampedRot α 0 ω t * oscL α 0 s₁ s₂) 0 0 =
      α ^ 2 * Real.exp (-(α ^ 2 / 2) * t) * (-s₁ * Real.cos (ω * t) + s₂ * Real.sin (ω * t)) :=
  (lemma2_cor1_passive_oscillator_impulse_response α 0 ω s₁ s₂ 0 0 t).2.2.2.2

example (r₁ : ℝ) (hr₁ : 0 < r₁) :
    -(r₁ / Real.sqrt 2) ≠ r₁ / Real.sqrt 2 :=
  ((thm2_phase_moments_and_errata_e001_e002 1 0 0 r₁ 0 0 0 1 1).2.1 hr₁).2.2

example {n : ℕ} (A EA EZ : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (C R : Matrix (Fin 1) (Fin n) ℝ) :
    (extC B C R * block2 EA 0 0 EZ * extL B C R) (false, 1) (false, 0) = (C * EA * B) 0 0 :=
  (lemma3_thm3_controllable_qss_extension A EA EZ B C R).2.2.2.2.1

end QuantumWiener26Consumer
