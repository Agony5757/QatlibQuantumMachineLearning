module

import QatlibQuantumMachineLearning.Papers.CovertQLearn25.CovertSQAndTemplates
import QatlibQuantumMachineLearning.Papers.CovertQLearn25.CovertPhaseStatesAndVerification

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.CovertQLearn25
open scoped Matrix

#check @abs_dotR_le_sqrt_mul_sqrt
#check @proposition1_covert_sq_completeness
#check @strategy_covert_perfect_privacy
#check @gf2_parity_disagree_card
#check @observation3_parity_tournament_separation
#check @observation3_query_and_privacy_bounds
#check @theorem4_bell_sampling_diagonal_privacy_and_offdiag
#check @theorem4_influence_threshold
#check @erratum_e001_theorem4_printed_quadratic_identically_zero
#check @section43_partition_covert_guessing_bound
#check @proposition4_footnote19_positivity_bound
#check @observation4_bidirectional_impossibility
#check @theorem8_certification_threshold
#check @boolSign_xor
#check @boolSign_mul_self
#check @star_boolSign
#check @boolSign_boolDot
#check @walsh_sum_orthogonality
#check @observation5_completeness_commutation
#check @observation5_unidirectional_privacy_eq24
#check @observation5_nonuniform_superposition_privacy
#check @observation6_mixed_unitary_privacy
#check @observation7_and_theorem10_fidelity_drop
#check @corollaries34_distinguishing_robustness

example {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    ∑ i : Fin n, y i * (∑ j : Fin n, (A + Aᵀ) i j * y j) = 0 :=
  erratum_e001_theorem4_printed_quadratic_identically_zero A y

example {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (∑ r : Fin n → Bool, ketBra (maskedPhaseState f r)) =
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  observation5_unidirectional_privacy_eq24 f

example {n : ℕ} {J : Type*} [Fintype J]
    (f : (Fin n → Bool) → Bool)
    (p : J → ℝ) (hp : ∑ j : J, p j = 1)
    (U : J → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : ∀ j : J, U j * (U j)ᴴ = 1) :
    let ψ0 : (Fin n → Bool) → (Fin n → Bool) → ℂ := maskedPhaseState (fun _ => false)
    let ρPre : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (∑ r : Fin n → Bool, ketBra (ψ0 r))
    let Eρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      ∑ j : J, (p j : ℂ) • (U j * ρPre * (U j)ᴴ)
    ρPre = ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∧
    phaseOracle f * Eρ * (phaseOracle f)ᴴ =
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  observation6_mixed_unitary_privacy f p hp U hU

example {C I : Type*} [Fintype C] [Fintype I] [DecidableEq C] [DecidableEq I]
    (block : C → I) (guess : I → C) (M : ℕ)
    (hblock_size : ∀ i : I, (∃ c : C, block c = i) →
      M ≤ (Finset.univ.filter (fun c : C => block c = i)).card) :
    M * (Finset.univ.filter (fun c : C => guess (block c) = c)).card ≤ Fintype.card C :=
  section43_partition_covert_guessing_bound block guess M hblock_size

example {n : ℕ} (t₁ t₂ : Fin n → ZMod 2) (hne : t₁ ≠ t₂) :
    2 * (Finset.univ.filter (fun x : Fin n → ZMod 2 => gf2Dot t₁ x ≠ gf2Dot t₂ x)).card =
      2 ^ n :=
  gf2_parity_disagree_card t₁ t₂ hne
