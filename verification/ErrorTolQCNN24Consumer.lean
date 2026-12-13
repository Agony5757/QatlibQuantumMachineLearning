import QatlibQuantumMachineLearning.Papers.ErrorTolQCNN24.SPTQCNNErrorTolerance

set_option autoImplicit false

open scoped BigOperators Matrix
open QatlibQuantumMachineLearning.Papers.ErrorTolQCNN24

example {N : ℕ} (G : (Fin N → Bool) → (Fin N → Bool)) (hG : Function.Injective G)
    (φ : (Fin N → Bool) → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (j : Fin N) (Out : Finset (Fin N)) :=
  eq6_eqB1_boolean_postprocessing_equivalence G hG φ hφ ρ j Out

example (p₁ pX pY pZ : ℝ) (hsum : p₁ + pX + pY + pZ = 1) (r : ℕ) :=
  eq8_eq9_pauli_channel_sop_attenuation p₁ pX pY pZ hsum r

example (p : ℝ) := eq10_eqC2_eqC3_majority_and_x_error_recursion p

example (p : ℝ) := eqD1_eqD2_alternating_z_error_threshold p

example (k : ℕ) := eqG3_eqG12_eqG13_eqH2_multiscale_sop_and_basis_lower_bound k
