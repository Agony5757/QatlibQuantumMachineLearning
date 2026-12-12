module

import QatlibQuantumMachineLearning.Papers.QStatQuery20.FourierMassAndLearning
import QatlibQuantumMachineLearning.Papers.QStatQuery20.DimensionAndCommunication
import QatlibQuantumMachineLearning.Papers.QStatQuery20.SimulationAndPrivacy

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.QStatQuery20

#check @plancherel_identity
#check @parseval_boolean
#check @uniformExampleState_normalized
#check @hadamard_uniformExampleState_true
#check @lemma4_1_exact_half_expectation
#check @erratum_e001_lemma4_1_half_factor
#check @lemma4_1_repaired_exact_tolerance
#check @lemma4_1_repaired_half_tolerance
#check @parity_influence
#check @lemma4_2_parity_exact_recovery
#check @erratum_e002_eq5_projector_mismatch
#check @lemma4_3_phase1_missed_influence_le
#check @lemma4_3_k_junta_learning_guarantee
#check @theorem4_4_goldreich_levin_qsq
#check @theorem4_4_gl_query_count_le
#check @lemma4_5_dnf_heavy_fourier_qsq
#check @adversarial_qsq_surviving_set
#check @erratum_e003_lemma5_3_two_concept_midpoint
#check @lemma5_3_two_concept_error_lower_bound
#check @lemma5_3_bessel_correlation_bound
#check @lemma5_3_weak_learning_error_lower_bound
#check @parity_weakSQWitness
#check @lemma5_4_one_way_comm_from_qsq
#check @lemma5_5_discrepancy_lower_bound
#check @lemma5_5_parity_small_error_separation
#check @hoeffding_iid_two_sided
#check @theorem3_4_clean_pac_sample_bound
#check @noisyExampleState_inner
#check @expected_noisy_overlap
#check @theorem3_4_noisy_bias_and_samples
#check @lemma6_2_laplace_dp_ratio
#check @theorem6_5_private_pac_sample_bound
#check @theorem6_9_hybrid_privacy_decay
#check @theorem6_9_prdim_hitting_and_size

example (c : BitStr 3 → Bool) :
    lemma41Expectation c Finset.univ = 1 / 2 ∧
    ∑ S : BitStr 3, fourierCoeff (fun x => bitSign (c x)) S ^ 2 = 1 :=
  erratum_e001_lemma4_1_half_factor c

example :
    (∑ S : BitStr 2, trueInfluenceProjector (0 : Fin 2) S S = (2 : ℝ) ^ (2 - 1)) ∧
    (∑ S : BitStr 2, printedEq5Matrix (0 : Fin 2) S S = 1) ∧
    (∃ S T : BitStr 2, trueInfluenceProjector (0 : Fin 2) S T ≠ printedEq5Matrix (0 : Fin 2) S T) :=
  erratum_e002_eq5_projector_mismatch (by decide) (0 : Fin 2)

example :
    let D : FiniteDist (Fin 4) :=
      ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩
    let c1 : Fin 4 → ℝ := fun _ => 1
    let c2 : Fin 4 → ℝ := fun x => if x.1 < 2 then 1 else -1
    let h : Fin 4 → ℝ := fun x => if x.1 < 3 then 1 else -1
    signDisagree D c1 c2 = 1 / 2 ∧
    signDisagree D h c1 = 1 / 4 ∧
    signDisagree D h c2 = 1 / 4 :=
  erratum_e003_lemma5_3_two_concept_midpoint

example (s : BitStr 4) (α : Fin 4 → ℝ)
    (hQ : ∀ i : Fin 4, |α i - influence (fun x => bitSign (parityConcept s x)) i| ≤ 1 / 3) :
    (fun i : Fin 4 => decide ((1 / 2 : ℝ) ≤ α i)) = s :=
  lemma4_2_parity_exact_recovery s α hQ

example : Nonempty (WeakSQWitness (uniformBitStrDist 4) (2 ^ 4)) :=
  parity_weakSQWitness 4

example :
    Real.log (((2 : ℝ) ^ (-(12 : ℝ) / 3) / 2) * Real.sqrt ((2 : ℝ) ^ 12)) / Real.log 2 =
      (12 : ℝ) / 6 - 1 :=
  lemma5_5_parity_small_error_separation 12

example {Q T : ℕ} (hQ : 0 < Q) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hT_ge : 2 / τ ^ 2 * Real.log (2 * (Q : ℝ) / δ) ≤ (T : ℝ)) :
    (Q : ℝ) * (2 * Real.exp (-(T : ℝ) * τ ^ 2 / 2)) ≤ δ :=
  theorem3_4_clean_pac_sample_bound hQ hτ hδ hT_ge
