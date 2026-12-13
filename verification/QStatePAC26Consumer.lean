module

import QatlibQuantumMachineLearning.Papers.QStatePAC26.ChernoffAndLowerBounds
import QatlibQuantumMachineLearning.Papers.QStatePAC26.UnambiguousUpperBounds

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.QStatePAC26
open scoped Matrix

#check @oppositePair_of_shatters_two
#check @conceptDist_triangle
#check @abs_conceptDist_sub_le_two_tvDist
#check @helstrom_error_inversion
#check @proposition1_opposite_pair_lower_bound
#check @proposition2_two_state_upper_bound
#check @proposition3_four_state_indistinguishable
#check @theorem1_hypothesis_separation
#check @theorem1_chernoff_sample_lower_bound
#check @proposition4_c0_c2_chernoff_lower
#check @proposition4_c2_c3_holder_bound
#check @proposition4_two_state_lambda_bounds
#check @proposition5_chernoff_le_trace_norm
#check @proposition6_density_opposite_admissible
#check @proposition7_chernoff_quadratic_bound
#check @proposition7_pauli_expectations
#check @proposition7_decision_consistency
#check @erratum_e001_eq72_label_typo_witness
#check @stateCols_conjTranspose_mul_self
#check @lemma1_unambiguous_povm_optimality
#check @lemma1_unambiguous_povm_achievable
#check @theorem2_chernoff_sample_upper_bound
#check @theorem2_exists_alpha
#check @lemma2_and_eq27_spectral_overlap_chain
#check @eq27_log_fidelity_inequalities
#check @proposition8_gershgorin_gram_lower_bound
#check @proposition8_copy_threshold
#check @proposition9_unlearnable_for_any_finite_k

example :
    let σ1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (1 / 4 : ℂ) • (matKron (pureProj ket0) (pureProj ket1) +
        matKron (pureProj ket1) (pureProj ket1) +
        matKron (pureProj ketPlus) (pureProj ket0) +
        matKron (pureProj ketMinus) (pureProj ket0))
    let σ2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      (1 / 4 : ℂ) • (matKron (pureProj ket0) (pureProj ket0) +
        matKron (pureProj ket1) (pureProj ket0) +
        matKron (pureProj ketPlus) (pureProj ket1) +
        matKron (pureProj ketMinus) (pureProj ket1))
    let τ2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      matKron ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
        ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
    σ1 = τ2 ∧ σ2 = τ2 ∧ σ1 = σ2 ∧
    ‖∑ i : Fin 2, star (ket0 i) * ketPlus i‖ ^ 2 = (1 / 2 : ℝ) :=
  proposition3_four_state_indistinguishable

example {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    let w2 : ℝ := α ^ 2 + (1 - α) ^ 2
    let aff : ℝ :=
      (1 / 2 : ℝ) * (1 + Real.sqrt (1 - w2)) +
      (1 / 2 : ℝ) * (1 - Real.sqrt (1 - w2)) * ((1 - α) ^ 2 / w2)
    aff = 1 - α ^ 2 / (2 * (1 + Real.sqrt (2 * α * (1 - α)))) ∧
    1 - α ^ 2 / 2 ≤ aff ∧
    -Real.log aff ≤ α ^ 2 :=
  proposition7_chernoff_quadratic_bound hα0 hα1

example {d N : Type*} [Fintype d] [Fintype N] [DecidableEq N] [DecidableEq d]
    (ψ : N → d → ℂ) (Ginv : Matrix N N ℂ) (lamMin : ℝ)
    (hGinv : gramMatrix ψ * Ginv = 1) (hGinvH : Ginvᴴ = Ginv)
    (hLam_min : ∀ u : N → ℂ, lamMin * vecNormSq u ≤ (quadForm (gramMatrix ψ) u).re) :
    let ϕ : N → d → ℂ := fun i a => ∑ k : N, ψ k a * Ginv k i
    (∀ i j : N, ∑ a : d, star (ϕ i a) * ψ j a = if i = j then 1 else 0) ∧
    (∀ w : d → ℂ, 0 ≤ (quadForm ((1 : Matrix d d ℂ) -
      (lamMin : ℂ) • ∑ i : N, rankOneOp (ϕ i)) w).re) :=
  lemma1_unambiguous_povm_achievable ψ Ginv lamMin hGinv hGinvH hLam_min

example {cardX : ℕ} {m : ℝ} {k : ℕ}
    (hX : 1 ≤ cardX) (hm0 : 0 < m) (hm1 : m < 1)
    (hk : Real.log (2 * (cardX : ℝ)) / (-Real.log m) ≤ (k : ℝ)) :
    (1 / 2 : ℝ) < 1 - ((cardX : ℝ) - 1) * m ^ k :=
  proposition8_copy_threshold hX hm0 hm1 hk

example {k : ℕ} {δ T : ℝ} (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ m : ℕ,
      let F : ℝ := (Real.cos (1 / ((m : ℝ) + 2))) ^ 2
      0 < F ∧ F < 1 ∧
      T < Real.log (1 / (4 * δ * (1 - δ))) / (-(k : ℝ) * Real.log F) :=
  proposition9_unlearnable_for_any_finite_k hk hδ0 hδhalf
