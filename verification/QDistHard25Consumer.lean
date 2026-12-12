module

import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
import QatlibQuantumMachineLearning.Papers.QDistHard25.AgnosticSDLearning
import QatlibQuantumMachineLearning.Papers.QDistHard25.ComplexityModels
import QatlibQuantumMachineLearning.Papers.QDistHard25.CryptoReductions
import QatlibQuantumMachineLearning.Papers.QDistHard25.KLAgnosticQMLE
import QatlibQuantumMachineLearning.Papers.QDistHard25.ProperOWPuzz
import QatlibQuantumMachineLearning.Papers.QDistHard25.ScheffeTournament

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibQuantumMachineLearning.Concepts.Probability
open QatlibQuantumMachineLearning.Papers.QDistHard25

-- Shared probability primitives
#check @eventProb_scheffeSet_sub_eq_tvDist
#check @abs_expect_sub_le_tvDist
#check @tvDist_jointDist_eq_expect
#check @tvDist_iidDist_le
#check @klDiv_nonneg
#check @two_mul_tvDist_sq_le_klDiv

-- ComplexityModels (Lemma 2.1, polynomials, negligible functions)
#check @hoeffding_iid_two_sided_interval
#check @lemma2_1_uniform_hoeffding_interval
#check @lemma2_1_uniform_hoeffding
#check @standard_averaging_argument
#check @isNegligible_two_pow_one_sub
#check @exists_posPoly_le_two_pow

-- ProperOWPuzz (Section 3: Theorem 3.3, Remark 3.2, Lemmas 3.4–3.5, Claims 3.6–3.13, Theorem 3.16)
#check @claim3_9_likelihood_dominance_prob
#check @claim3_8_iid_tv_amplification
#check @claim3_6_mle_accuracy
#check @claim3_7_literal_threshold_counterexample
#check @repaired_claim3_7_soundness
#check @lemma3_4_owpuzz_correct
#check @lemma3_4_security_step
#check @lemma3_4_proper_qdl_implies_weak_owpuzz
#check @remark3_2_io_proper_qdl_implies_io_weak_owpuzz
#check @claim3_12_bad_mu_check_le
#check @claim3_13_all_pairs_good
#check @claim3_10_distinguisher_on_gen
#check @claim3_11_distinguisher_on_unif
#check @lemma3_5_nuQPRG_implies_proper_qdl
#check @theorem3_3_owpuzz_iff_average_proper_qdl
#check @improper_hardness_implies_proper_hardness
#check @theorem3_16_classical_four_way_equiv

-- KLAgnosticQMLE (Section 4: Theorem 4.4, Remark 4.3, Lemmas 4.5, 4.7–4.8, Claim 4.9, Theorem 4.12)
#check @postBQPToSampler_prob_eq
#check @lemma4_5_qmle_decides_postBQP
#check @lemma4_5_pp_ne_bqp_implies_qmle_hardness
#check @remark4_3_pp_ne_iobqp_implies_ae_qmle_hardness
#check @lemma4_7_mixWeight_bounds
#check @lemma4_7_smoothedSampler_pos
#check @lemma4_7_point_kl_to_mle_ratio
#check @lemma4_7_qmle_to_kl_agnostic
#check @remark4_3_ae_qmle_to_kl_agnostic
#check @claim4_9_uniform_log_likelihood_transfer
#check @lemma4_8_kl_agnostic_to_qmle
#check @remark4_3_ae_kl_agnostic_to_qmle
#check @theorem4_4_pp_ne_bqp_iff_kl_agnostic_iff_qmle
#check @remark4_3_ioBQP_three_way_equiv
#check @theorem4_12_classical_three_way_equiv

-- AgnosticSDLearning (Section 5 & Appendices A–B: Theorems 5.3–5.4, 5.9, 5.11–5.13, Corollaries 5.5–5.6, Claims 5.14–5.18)
#check @claim5_16_ratio_set_accept
#check @claim5_17_reverse_set_reject
#check @theorem5_13_approx_scheffe_distinguisher
#check @binarySearchBit_spec
#check @sigma3PrefixDet_spec
#check @claim5_15_uniform_concentration
#check @claim5_14_prefix_learner_discrepancy
#check @scheffe_discrepancy_to_agnostic_sd_bound
#check @theorem5_3_sigma3_agnostic_classical_dl
#check @theorem5_4_sigma2PP_agnostic_quantum_dl
#check @corollary5_5_np_sub_bpp
#check @corollary5_6_pp_sub_bqp
#check @theorem5_11_assumption5_7_implies_samp_sep
#check @theorem5_12_pp_blackbox_implies_samp_sep
#check @avg_proper_qdl_hard_implies_agnostic_sd_hard
#check @theorem5_9_qaa_implies_assumption5_7

-- ScheffeTournament & CryptoReductions (existing quantitative interfaces)
#check @scheffe_pairwise_winner_bound
#check @yatracosScore_le
#check @scheffe_yatracos_three_approx
#check @exists_scheffe_yatracos_learner
#check @claim518_ratioSeparated_mass_gap
#check @approx_scheffe_distinguisher_advantage
#check @distOWPuzz_iff_average_proper_qdl
#check @proper_qdl_breaks_distOWPuzz
#check @distOWPuzz_inverter_gives_proper_qdl
#check @proper_qdl_markov_error_event
#check @sample_product_tv_bound
#check @kl_agnostic_iff_qmle_approx
#check @kl_small_implies_tv_le_sqrt
#check @four_mul_le_log_bernoulli_odds
#check @pp_gap_to_qmle_separation
#check @improper_classical_qdl_impossible_of_samp_separation
#check @sampBQP_separation_from_agnostic_hardness

-- Ordinary-consumer concrete invocations exercising the new theorems
example : ∃ (pZ pStar pH : FinDist Bool),
    tvDist pZ pStar < 1 / (2 * (2 : ℝ)) ∧
    tvDist pStar pH < 3 / (2 * (2 : ℝ)) ∧
    1 / (2 : ℝ) < tvDist pZ pH :=
  claim3_7_literal_threshold_counterexample (by norm_num)

example (M : Section3Model) {OWPuzzExists : Prop}
    (h1 : M.WeakOWPuzzExists → OWPuzzExists)
    (h2 : OWPuzzExists → M.NuQPRGExists) :
    OWPuzzExists ↔ M.ProperDLHard :=
  theorem3_3_owpuzz_iff_average_proper_qdl M h1 h2

example (M : Section4Model)
    (h46 : (∀ L, M.InPostClass L → M.InBaseClass L) → ¬ M.ExistsQMLEHard) :
    ((∃ L, M.InPostClass L ∧ ¬ M.InBaseClass L) ↔ M.ExistsKLAgnosticHard) ∧
    (M.ExistsKLAgnosticHard ↔ M.ExistsQMLEHard) :=
  theorem4_4_pp_ne_bqp_iff_kl_agnostic_iff_qmle M h46

example (S : KeyedSampler) (ϵ δ : PosPoly)
    (SR : SampleRealization S)
    (Dpp : ExactPPDistinguisher S)
    (T : ∀ n, FinDist (BitStr (S.outLen n))) :
    EventuallyAtTop (fun n =>
      1 - 1 / (δ n : ℝ) ≤
        agnosticSDSuccess S (thm5_3_samplePoly ϵ δ) ϵ
          (sigma3AgnosticLearner S ϵ δ SR (exactPPDis_to_approxScheffe S ϵ Dpp)) T n) :=
  theorem5_4_sigma2PP_agnostic_quantum_dl S ϵ δ SR Dpp T
