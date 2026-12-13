import QatlibQuantumMachineLearning.Papers.BosonicQNN24.GaussianPropagatorsAndGBS

set_option autoImplicit false

open scoped Matrix
open QatlibQuantumMachineLearning.Papers.BosonicQNN24

example (lam : ℂ) (t : ℝ) := phi1_identities_and_deriv lam t

example {n : ℕ} (U Uinv sqrtK : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ)
    (hU : U * Uinv = 1) (hUinv : Uinv * U = 1) (α₀ αin : Fin n → ℂ) (t : ℝ) :=
  displacement_propagator_solves_langevin U Uinv sqrtK lam hU hUinv α₀ αin t

example := erratum_e001_eq15_sqrtK_ordering_witness

example {n : ℕ} (U Uinv K σ₀ : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℂ) (σScale : ℂ)
    (hU : U * Uinv = 1) (hUinv : Uinv * U = 1) (t : ℝ) :=
  covariance_propagator_solves_lyapunov U Uinv K σ₀ lam σScale hU hUinv t

example (α : ℂ) := eq3_eq4_gbs_coherent_state_fock_probs α

example (M : ℕ) := bosonic_qnn_parameter_count M
