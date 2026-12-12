module

import QatlibQuantumMachineLearning.Papers.RFReservoir24.ShotReadout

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
