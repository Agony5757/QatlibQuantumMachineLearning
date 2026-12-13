import QatlibQuantumMachineLearning.Papers.FarhiNevenQNN18.NearTermQNNClassification

set_option autoImplicit false

open scoped BigOperators Matrix
open QatlibQuantumMachineLearning.Papers.FarhiNevenQNN18

example (θ : ℝ) := rotX_unitary_conj_Y_and_expect θ

example (l : (Fin 3 → Bool) → Bool) (z : Fin 3 → Bool) :=
  eq11_universal_boolean_label_representation l z

example (b : (Fin 3 → Bool) → ZMod 2) (x : Fin 3 → Bool) :=
  eq12_reed_muller_representation b x

example (S : Finset (Fin 4)) (b : Fin 4 → Bool) :=
  eq16_subset_parity_exact_expectation S b

example (θ : Fin 4 → ℝ) :=
  (eq34_and_eq35_subset_parity_empirical_risk θ).2.2 (by decide)

example (S : Finset (Fin 3)) (hodd : Odd S.card) (z : Fin 3 → Bool)
    (β : ℝ) (hβ0 : 0 < β) (hβhi : β * (S.card : ℝ) < Real.pi) :=
  eq20_eq21_subset_majority_margin_and_sign S hodd z β hβ0 hβhi

example (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1)
    (ψ : Fin 2 → ℂ) (hψ : ∑ j : Fin 2, ‖ψ j‖ ^ 2 = 1) :=
  eq29_hadamard_test_imaginary_part U hU ψ hψ

example (l θ : ℝ) := erratum_e001_eq23_missing_label_factor l θ

example (Spos Sneg : Finset (Fin 4)) (hpos : Spos.Nonempty) (hneg : Sneg.Nonempty)
    (φ pred : Fin 4 → ℝ) (hpred : ∀ z, -1 ≤ pred z ∧ pred z ≤ 1) :=
  eq40_superposition_batch_empirical_risk Spos Sneg hpos hneg φ pred hpred

example (p lam : Fin 3 → ℝ) (β : ℝ) :=
  eq44_hamiltonian_sign_spectral_readout p lam β
