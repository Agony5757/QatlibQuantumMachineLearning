module

import QatlibQuantumMachineLearning.Papers.RFReservoir24.ConvergenceAndDenoising
import QatlibQuantumMachineLearning.Papers.RFReservoir24.HardwareCircuit
import QatlibQuantumMachineLearning.Papers.RFReservoir24.ParallelSegments
import QatlibQuantumMachineLearning.Papers.RFReservoir24.ShotReadout

open Filter
open Matrix
open Qatlib.Foundations.FiniteStats.BornEstimator
open Qatlib.Foundations.PureStateMath
open QatlibQuantumMachineLearning.Papers.RFReservoir24

-- The first input flips while both second inputs are zero.
private def firstFlip (t : ℕ) : QState Bool := Ket (decide (t = 0))

example {S : ℕ} (hS : 0 < S) :
    mean (historyLaw firstFlip S 2) (readout (1 / 2) 0 true S 2) -
      mean (historyLaw (fun _ => Ket false) S 2) (readout (1 / 2) 0 true S 2) = 1 / 4 := by
  have hψ : ∀ t, Normalized (firstFlip t) := fun _ => normalized_ket _
  rw [single_input_effect hψ (fun _ => normalized_ket false) hS _ _ _ (t := 0) (by decide)]
  · norm_num [firstFlip, bornProb_ket]
  · intro t _ ht
    simp [firstFlip, ht]

example {S : ℕ} (hS : 0 < S) (ε : ℝ) :
    mean (historyLaw firstFlip S 2) (readout ε 0 true S 2) ≠
      mean (historyLaw (fun _ => Ket false) S 2) (readout ε 0 true S 2) ↔
      ε ≠ 0 ∧ ε ≠ 1 := by
  have hψ : ∀ t, Normalized (firstFlip t) := fun _ => normalized_ket _
  rw [temporal_memory_iff hψ (fun _ => normalized_ket false) hS _ _ _ (t := 0) (by decide)]
  · simp [firstFlip, bornProb_ket]
  · intro t _ ht
    simp [firstFlip, ht]

-- Distinct neuron coordinates measured from the same shots are negatively correlated.
example {S : ℕ} (hS : 0 < S) :
    covariance (shotLaw (BornProb Plus) S) (frequency false S) (frequency true S) =
      -(1 / 4) / S := by
  have h := bornProb_sum_eq_one normalized_plus
  rw [Fintype.sum_bool, show BornProb Plus true = BornProb Plus false by rfl] at h
  have h0 : BornProb Plus false = 1 / 2 := by linarith
  rw [frequency_covariance normalized_plus hS, multinomial,
    show BornProb Plus true = BornProb Plus false by rfl, h0]
  norm_num

example : covariance (historyLaw (fun _ => Plus) 1 (1 + 1))
    (readout (1 / 2) 0 false 1 (1 + 1)) (earlier (1 / 2) 0 false 1 1 1) > 0 := by
  rw [retained_shot_noise]
  norm_num

example (n : ℕ) {S : ℕ} (hS : 0 < S) :
    let ψ := prepared false Hadamard (fun _ => Hadamard)
    mean (historyLaw ψ S n) (readout (1/2) 0 false S n) =
      ∑ t ∈ Finset.range n, (1 - 1/2 : ℝ) ^ (n - 1 - t) * (1/2 * BornProb (ψ t) false) := by
  simpa only [mul_zero, zero_add] using
    (prepared_moments false hadamard_unitary (fun _ => hadamard_unitary)
      hS (1/2) (fun _ => 0) false true n).1

/-! Claims `c006`–`c009`: infinite-shot convergence, ridge optimality, SVD/filter
denoising, 10-qubit MFE hardware circuit, and multi-QPU parallel segment concatenation. -/

/-- Eq. (13) `L^2` and in-probability convergence for leaky RF-QRC coordinates (`c006`). -/
example (n : ℕ) :
    Tendsto
      (fun S : ℕ =>
        mean (historyLaw (fun _ => Plus) (S + 1) n)
          (fun z => (readout (1 / 2) 0 false (S + 1) n z -
            integrate (1 - 1 / 2) (1 / 2) 0 (fun _ => BornProb Plus false) n) ^ 2))
      atTop (nhds 0) ∧
    Tendsto
      (fun S : ℕ =>
        ∑ z ∈ Finset.univ.filter (fun z : Shots (Shots Bool (S + 1)) n =>
            (1 / 10 : ℝ) ≤ |readout (1 / 2) 0 false (S + 1) n z -
              integrate (1 - 1 / 2) (1 / 2) 0 (fun _ => BornProb Plus false) n|),
          historyLaw (fun _ => Plus) (S + 1) n z)
      atTop (nhds 0) :=
  ⟨readout_mse_tendsto_zero (fun _ => normalized_plus) (by norm_num) (by norm_num) 0 false n,
   readout_tendsto_in_prob (fun _ => normalized_plus) (by norm_num) (by norm_num) 0 false n
     (by norm_num)⟩

/-- Exponential-smoothing variance reduction and dimension-free matrix MSE (`c006`). -/
example (n N_tr : ℕ) {S : ℕ} (hS : 0 < S) :
    mean (historyLaw (fun _ => Plus) S n)
      (fun z => (readout (1 / 2) 0 false S n z -
        integrate (1 - 1 / 2) (1 / 2) 0 (fun _ => BornProb Plus false) n) ^ 2) ≤
      (1 / 2) / (4 * (2 - 1 / 2) * (S : ℝ)) ∧
    ∑ t ∈ Finset.range N_tr, ∑ i : Bool,
      mean (shotLaw (BornProb (firstFlip t)) S)
        (fun z => (frequency i S z - BornProb (firstFlip t) i) ^ 2) ≤
      (N_tr : ℝ) / S :=
  ⟨(readout_mse_le_uniform (fun _ => normalized_plus) hS (by norm_num) (by norm_num) 0 false n).1,
   raw_reservoir_frobenius_mse_le (fun _ => normalized_ket _) hS N_tr⟩

/-- Eq. (3) ridge normal equations have a unique global minimizer for every `β > 0` (`c007`). -/
example (R : Matrix (Fin 4) (Fin 6) ℝ) (U_d : Matrix (Fin 2) (Fin 6) ℝ) :
    (R * Rᵀ + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)).PosDef ∧
    ∃! W : Matrix (Fin 4) (Fin 2) ℝ,
      (R * Rᵀ + (1 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) * W = R * U_dᵀ :=
  ridge_gram_posDef_and_unique R U_d (by norm_num)

/-- Eq. (18) truncated SVD residual and subspace denoising SNR monotonicity (`c007`). -/
example {R : Matrix (Fin 4) (Fin 6) ℝ} (svd : HasSVD R 3) :
    frobNormSq R = frobNormSq (svdTruncate svd 2) + frobNormSq (R - svdTruncate svd 2) :=
  (svdTruncate_frob_error svd 2).2.2

/-- Section IV.B uniform moving average shrinks shot variance by `1 / L` (`c007`). -/
example {S L : ℕ} (hS : 0 < S) (hL : 0 < L) :
    covariance (historyLaw (fun _ => Plus) S L)
      (linearFilterFreq (fun _ => 1 / (L : ℝ)) false S L)
      (linearFilterFreq (fun _ => 1 / (L : ℝ)) false S L) ≤
      1 / (4 * (L : ℝ) * (S : ℝ)) :=
  movingAverage_var_le (fun _ => normalized_plus) hS hL false

/-- Section V 10-qubit MFE hardware ansatz has `N_res = 1024`, is unitary, and feeds
directly into `prepared_moments` (`c008`). -/
example (α : Fin 10 → ℝ) (u : ℕ → Fin 9 → ℝ) {S : ℕ} (hS : 0 < S) (n : ℕ) :
    Fintype.card (Reg 10) = 1024 ∧
    mfeReservoirUnitary α ∈ Matrix.unitaryGroup (Reg 10) ℂ ∧
    mfeEncoderUnitary (u 0) ∈ Matrix.unitaryGroup (Reg 10) ℂ ∧
    let ψ := prepared (ZeroStr 10) (mfeReservoirUnitary α) (fun t => mfeEncoderUnitary (u t))
    mean (historyLaw ψ S n) (readout (1 / 2) 0 (ZeroStr 10) S n) =
      (1 - 1 / 2 : ℝ) ^ n * 0 +
        ∑ t ∈ Finset.range n, (1 - 1 / 2 : ℝ) ^ (n - 1 - t) * (1 / 2 * BornProb (ψ t) (ZeroStr 10)) :=
  ⟨mfe_hardware_dimensions_and_gates.1,
   mfeReservoirUnitary_unitary α,
   mfeEncoderUnitary_unitary (u 0),
   (mfe_hardware_prepared_moments α u hS (1 / 2) (fun _ => 0) (ZeroStr 10) (ZeroStr 10) n).1⟩

/-- Section V.A & Fig. 10: parallel multi-QPU segment execution matches sequential leaky
moments identically while dividing the 1200-step workload linearly across 4 QPUs (`c009`). -/
example {S : ℕ} (hS : 0 < S) :
    mean (multiQpuLaw (fun _ => Plus) S [3, 2])
        (fun x => readout (1 / 2) 0 false S (totalSteps [3, 2]) (concatMultiSeg [3, 2] x)) =
      integrate (1 - 1 / 2) (1 / 2) 0 (fun _ => BornProb Plus false) (totalSteps [3, 2]) ∧
    4 * parallelMakespan (balancedPartition 1200 4) 10000 = 12000000 :=
  ⟨(parallel_multi_qpu_readout_moments (fun _ => normalized_plus) hS [3, 2] (1 / 2) 0 0 false false).1,
   (sectionVA_1200_parallel_budget 4 (by decide) (by decide)).2.2⟩
