module

import QatlibQuantumMachineLearning.Papers.DiscreteQGAN20.ParamShiftAndEstimator

/-! Ordinary consumer for `DiscreteQGAN20` (`arXiv:1807.01235v6`). -/

set_option autoImplicit false

namespace DiscreteQGAN20Consumer

open QatlibQuantumMachineLearning.Papers.DiscreteQGAN20
open scoped Matrix BigOperators

example (N L V : ℕ) (pd pg : Fin 2 → ℝ) (hpd : ∑ x, pd x = 1) (hpg : ∑ x, pg x = 1) :
    mpsCircuitParams 4 2 1 = 80 ∧ basPatternCount 2 = 6 ∧
    -(∑ x, pg x * Real.log (1 / 2 : ℝ)) = Real.log 2 := by
  have h := sec2_sec3_circuit_counts_bas_and_equilibrium N L V 2 (by decide) pd pg hpd hpg
  exact ⟨h.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

example (U_L U_R ρ₀ σ : Matrix (Fin 4) (Fin 4) ℂ) (x : Fin 4) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => circuitProb U_L U_R ρ₀ (projPhaseGate proj11) t x)
      ((1 / 2 : ℝ) * (circuitProb U_L U_R ρ₀ (projPhaseGate proj11) (θ + Real.pi / 2) x -
        circuitProb U_L U_R ρ₀ (projPhaseGate proj11) (θ - Real.pi / 2) x)) θ := by
  have hp : proj11ᴴ = proj11 ∧ proj11 * proj11 = proj11 := by
    have h0 := eq16_to_eq19_cp_projector_parameter_shift (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 1 1
      Matrix.conjTranspose_one (Matrix.one_mul 1) 0 0 0
    exact h0.2.1
  exact (eq16_to_eq19_cp_projector_parameter_shift proj11 U_L U_R ρ₀ σ hp.1 hp.2 x θ φ).2.2.2.2.2

example (U_L U_R ρ₀ : Matrix (Fin 2) (Fin 2) ℂ) (x : Fin 2) (θ φ : ℝ) :
    HasDerivAt (fun t : ℝ => circuitProb U_L U_R ρ₀ (involRotGate pauliX) t x)
      ((1 / 2 : ℝ) * (circuitProb U_L U_R ρ₀ (involRotGate pauliX) (θ + Real.pi / 2) x -
        circuitProb U_L U_R ρ₀ (involRotGate pauliX) (θ - Real.pi / 2) x)) θ := by
  have hx := (eq20_rotation_parameter_shift (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 1
    Matrix.conjTranspose_one (Matrix.one_mul 1) 0 0 0).1
  exact (eq20_rotation_parameter_shift pauliX U_L U_R ρ₀ hx.1 hx.2 x θ φ).2.2.2.2.2

example {Ω : Type*} [Fintype Ω] (P : ℝ → Ω → ℝ) (D : Ω → ℝ) (θ : ℝ)
    (hshift : ∀ x : Ω, HasDerivAt (fun t => P t x)
      ((1 / 2 : ℝ) * (P (θ + Real.pi / 2) x - P (θ - Real.pi / 2) x)) θ)
    (B : ℕ) (hB : 0 < B) (pPlus pMinus : Ω → ℝ)
    (hpP : ∑ x, pPlus x = 1) (hpM : ∑ x, pMinus x = 1) (f : Ω → ℝ) :
    HasDerivAt (generatorObj P D)
      ((1 / 2 : ℝ) * (∑ x : Ω, P (θ - Real.pi / 2) x * Real.log (D x)) -
       (1 / 2 : ℝ) * (∑ x : Ω, P (θ + Real.pi / 2) x * Real.log (D x))) θ ∧
    jointBatchExpect pPlus pMinus (miniBatchGradEst (B := B) f) =
      (1 / 2 : ℝ) * ((∑ x, pMinus x * f x) - (∑ x, pPlus x * f x)) := by
  have h := eq21_eq22_generator_gradient_and_minibatch_estimator P D θ hshift B hB pPlus pMinus hpP hpM f
  exact ⟨h.1, h.2.1⟩

end DiscreteQGAN20Consumer
