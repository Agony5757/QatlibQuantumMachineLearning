module

import QatlibQuantumMachineLearning.Papers.CaroBoolLin19.CircuitAndAmplification
import QatlibQuantumMachineLearning.Papers.CaroBoolLin19.LowerBoundsAndPGM
import QatlibQuantumMachineLearning.Papers.CaroBoolLin19.ProductFourierLearning

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.CaroBoolLin19

#check @lemma41_biased_fourier_coeff
#check @lemma41_part_i
#check @lemma41_part_ii
#check @biased_fourier_parseval_sq_sum
#check @theorem42_part_ii_exact_prob
#check @theorem42_part_iv_no_false_positives
#check @theorem42_part_v_false_negative_bound
#check @theorem42_part_v_c_bounded
#check @theorem65_example_inner_product
#check @walshHadamard_mul_self
#check @lemma66_hadamard_diagonalizes_xor_matrix
#check @corollary67_xor_matrix_sqrt_diag
#check @biasedQFT1_orthogonal
#check @quantumExampleState_normalized
#check @alg2_postCircuitAmp_eq
#check @theorem42_part_i_postselection_prob
#check @alg2_born_cond_prob_eq_bvCondProb
#check @alg2_marginal_coord_detect_prob
#check @theorem51_alg3_copy_count_bound
#check @bernoulli_mgf_hoeffding_le
#check @binomial_hoeffding_upper
#check @theorem53_alg4_small_bias_bounds
#check @appendixA1_rcn_prob_scaling
#check @lemmaA1_additive_noise_fourier_factorization
#check @lemmaA4_event_prob_perturbation
#check @lemmaA6_contraction_list_telescoping
#check @theorem61_classical_sample_lower_bound
#check @binaryEntropy2_le_one
#check @parityBit_balanced_for_nonzero_input
#check @single_bit_flip_overlap
#check @lemma63_quantum_bias_lower_bound
#check @multiCopyGram_eq_xorMatrix
#check @theorem65_gram_fourier_spectrum
#check @theorem65_gram_fourier_nonneg
#check @erratum_e001_theorem65_L0_j0_witness
#check @theorem65_repaired_fourier_upper
#check @theorem65_repaired_pgm_sqrt_bound
#check @theorem65_quantum_log_n_lower_bound

example :
    unbiasedFourier (multiCopyGramProfile 1 1 (1 / 2)) (fun _ => false) = 7 / 16 ∧
    (1 / (2 : ℝ) ^ 1) * ((1 + (1 / 2 : ℝ)) / 2) ^ 1 = 6 / 16 ∧
    (1 / (2 : ℝ) ^ 1) * ((1 + (1 / 2 : ℝ)) / 2) ^ 1 <
      unbiasedFourier (multiCopyGramProfile 1 1 (1 / 2)) (fun _ => false) :=
  erratum_e001_theorem65_L0_j0_witness

example {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1) (a : Fin n → Bool) :
    (∑ j : Fin n → Bool, (alg2PostCircuitAmp μ a j false) ^ 2 = 1 / 2) ∧
    (∑ j : Fin n → Bool, (alg2PostCircuitAmp μ a j true) ^ 2 = 1 / 2) :=
  theorem42_part_i_postselection_prob μ hμ a

example {n m : ℕ} (hn : 6 ≤ n) {μ δ : ℝ}
    (hμ_ge : 1 - 1 / Real.log (n : ℝ) ≤ μ) (hμ_lt : μ < 1) (hδ : δ ≤ 1 / 3)
    (hlearn : 1 - δ ≤ ∑ j : Fin n → Bool, Real.sqrt (unbiasedFourier (multiCopyGramProfile n m μ) j)) :
    (9 / 100 : ℝ) * (Real.log (n : ℝ) - 1) ≤ (m : ℝ) :=
  theorem65_quantum_log_n_lower_bound hn hμ_ge hμ_lt hδ hlearn
