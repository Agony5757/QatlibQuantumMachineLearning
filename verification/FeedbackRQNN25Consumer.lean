module

import QatlibQuantumMachineLearning.Papers.FeedbackRQNN25.CircuitAndRepresentation
import QatlibQuantumMachineLearning.Papers.FeedbackRQNN25.FilterApproximationAndESP

set_option autoImplicit false

open QatlibQuantumMachineLearning.Papers.FeedbackRQNN25
open scoped Matrix

#check @rzGate_mul
#check @rzGate_list_prod
#check @hadamard_rz_hadamard_eq_rx
#check @rxGate_unitary
#check @ryGate_unitary
#check @blockGate4_unitary
#check @circuitProb_nonneg
#check @circuitProb_sum_one
#check @prop_4_1_rqnn_representation
#check @rqnnComponent_hasDerivAt_coord
#check @rqnnComponent_abs_le
#check @rqnnComponent_align_R_n
#check @erratum_e001_printed_qubit_count_undercounts
#check @erratum_e001_concrete_witness_n2
#check @erratum_e001_true_qubit_count
#check @erratum_e002_bernoulli_split_exceeds_one
#check @polarSignFold_spec
#check @prop_4_2_simultaneous_L2_approx
#check @lemma_B_1_simultaneous_markov
#check @cor_4_3_bounded_weights_L2_approx
#check @prop_4_4_polar_rademacher_moments
#check @prop_4_4_constant_aggregation
#check @cor_4_5_C1_triangle_approx
#check @box_subset_closedEuclidBall
#check @contractive_hasEchoStateProperty
#check @thm_4_6_contractivity_threshold
#check @jacobian_frobenius_perturbation_le
#check @thm_4_6_contractive_filter_approx
#check @erratum_e003_lip_square_counterexample
#check @lemma47ShiftMatrix_strictlyBlockUpper
#check @lemma_4_7_unconditional_esp
#check @erratum_e003_thm48_induction_factor_gap
#check @thm_4_8_repaired_delay_induction_sq
#check @thm_4_8_fading_memory_universality_assembly

example (θ : ℝ) : hadamardGate * rzGate θ * hadamardGate = rxGate θ :=
  hadamard_rz_hadamard_eq_rx θ

example :
    2 ^ Nat.clog 2 (2 * 2) = 4 ∧ 4 < 4 * 2 ∧ Nat.clog 2 (4 * 2) = 3 ∧ 2 ^ 3 = 4 * 2 :=
  erratum_e001_concrete_witness_n2

example :
    let z : ℂ := 1 + Complex.I
    (|z.re| + |z.im|) / ‖z‖ = Real.sqrt 2 ∧ 1 < (|z.re| + |z.im|) / ‖z‖ :=
  erratum_e002_bernoulli_split_exceeds_one

example :
    let Fbar : ℝ → ℝ := fun x => (1 / 2 : ℝ) * x
    let L : ℝ := 1 / 2
    L ^ 2 * |1 - 0| < |Fbar 1 - Fbar 0| :=
  erratum_e003_lip_square_counterexample

example (n : ℕ) (hn : 1 ≤ n) :
    Nat.clog 2 (4 * n) = 2 + Nat.clog 2 n ∧
    4 * n ≤ 2 ^ (2 + Nat.clog 2 n) ∧
    ∃ κ : ℕ, 2 ^ (2 + Nat.clog 2 n) = 4 * n + 4 * κ :=
  erratum_e001_true_qubit_count n hn

example {N d K : ℕ} (part : StatePartition N K)
    (P : Fin N → Matrix (Fin N) (Fin N) ℝ) (hP : IsStrictlyBlockUpper part P)
    (g : Fin N → (Fin N → ℝ) → (Fin d → ℝ) → ℝ) :
    HasEchoStateProperty (preprocessedReservoirMap P g) Set.univ Set.univ :=
  lemma_4_7_unconditional_esp part P hP g
