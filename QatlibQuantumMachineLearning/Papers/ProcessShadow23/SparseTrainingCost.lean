module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.LocalObservableBudget

/-! Sparse feature evaluation and counted post-query work for Algorithm 1. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)

/-- Evaluate the stabilizer feature from the nonidentity sites alone. -/
def sparseStabilizerFeature {n : ℕ} (p : Fin n → Fin 4) (sample : StabilizerDraw n) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => p i ≠ 0),
    if p i = (sample i).1.succ then stabilizerSign (sample i).2 else 0

/-- The sparse product evaluates precisely the training feature of the
physical product stabilizer state. -/
theorem sparse_stabilizer_feature_eq {n : ℕ} (p : Fin n → Fin 4) (sample : StabilizerDraw n) :
    sparseStabilizerFeature p sample = stabilizerWordFeature p sample := by
  rw [sparseStabilizerFeature, Finset.prod_filter, stabilizerWordFeature]
  apply Finset.prod_congr rfl
  intro i _
  rw [single_qubit_stabilizer_feature]
  by_cases hi : p i = 0 <;> simp [hi]

/-- The same learned coefficient can be evaluated using only the
stored nonidentity sites for each sample in its empirical average. -/
theorem learned_pauli_coefficient_eq_sparse {n : ℕ} {S : Type*} [Fintype S]
    (k : ℕ) (accuracy scale : ℝ) (draw : S → StabilizerDraw n) (reply : S → ℝ)
    (p : Fin n → Fin 4) (hp : pauliWeight p ≤ k) :
    learnedPauliCoefficient k accuracy scale draw reply p =
      thresholdedPauliEstimate (pauliWeight p) accuracy scale
        (empiricalReply (fun s => sparseStabilizerFeature p (draw s)) reply) := by
  simp [learnedPauliCoefficient, hp, sparse_stabilizer_feature_eq]

/-- Count one local lookup and one product update per active site, two
accumulation operations per sample, and one final normalization for
each retained word. This counts the post-query coefficient loop with
provided sparse supports and local sample lookup. -/
def sparsePauliAccumulationOps (n k samples : ℕ) : ℕ :=
  ∑ p : {p : Fin n → Fin 4 // pauliWeight p ≤ k},
    (samples * (2 * pauliWeight p.val + 2) + 1)

/-- The arithmetic and lookup count for assembling the retained
coefficient averages scales with the number of low-weight Pauli
words, rather than with the total matrix dimension. -/
theorem sparse_pauli_accumulation_ops_le (n k samples : ℕ) :
    sparsePauliAccumulationOps n k samples ≤
      (6 * max n 1)^k * (samples * (2*k+2) + 1) := by
  let W := {p : Fin n → Fin 4 // pauliWeight p ≤ k}
  calc
    _ ≤ ∑ _p : W, (samples * (2*k+2) + 1) := by
      unfold sparsePauliAccumulationOps
      apply Finset.sum_le_sum
      intro p _
      have h := p.property
      gcongr
    _ = Fintype.card W * (samples * (2*k+2) + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _
      ((card_low_degree_pauli_le n k).trans (pauli_feature_cap_le_pow n k))

/-- Accumulation and filtering work for a batch. After lookup of the
degree-dependent constants, six extra operations per retained word are
sufficient for the two comparisons, absolute value, conjunction,
constant lookup and coefficient rescaling. -/
def sparsePauliTrainingOps (n k observables samples : ℕ) : ℕ :=
  observables * (sparsePauliAccumulationOps n k samples +
    6 * Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k})

/-- For the post-query training loop, the counted work is bounded by
the total query count times a factor polynomial in the retained Pauli
word count and linear in the cut-off. Support enumeration, producing
the degree-dependent constants and the oracle work are separate. -/
theorem sparse_pauli_training_ops_le (n k observables samples : ℕ) (hSamples : 0 < samples) :
    sparsePauliTrainingOps n k observables samples ≤
      (observables * samples) * ((6 * max n 1)^k * (2*k+9)) := by
  let cap := (6 * max n 1)^k
  have hCard : Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} ≤ cap :=
    (card_low_degree_pauli_le n k).trans (pauli_feature_cap_le_pow n k)
  unfold sparsePauliTrainingOps
  calc
    _ ≤ observables * (cap * (samples * (2*k+2) + 1) + 6 * cap) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (sparse_pauli_accumulation_ops_le n k samples)
        (Nat.mul_le_mul_left _ hCard))
    _ = observables * (cap * (samples * (2*k+2) + 7)) := by ring
    _ ≤ observables * (cap * (samples * (2*k+9))) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      calc
        samples * (2*k+2) + 7 ≤ samples * (2*k+2) + samples * 7 :=
          Nat.add_le_add_left (by simpa only [one_mul] using Nat.mul_le_mul_right 7 hSamples) _
        _ = samples * (2*k+9) := by ring
    _ = (observables * samples) * ((6 * max n 1)^k * (2*k+9)) := by
      change _ = (observables * samples) * (cap * (2*k+9))
      ring

/-- To evaluate the trained predictor, only the retained Pauli-state
features are required from the target-state description. -/
theorem learned_pauli_prediction_eq_low_sum {n : ℕ} {S : Type*} [Fintype S]
    (k : ℕ) (accuracy scale : ℝ) (draw : S → StabilizerDraw n) (reply : S → ℝ)
    (ρ : MState (Reg n)) :
    pauliPrediction (learnedPauliCoefficient k accuracy scale draw reply) ρ =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n → Fin 4 => pauliWeight p ≤ k),
        learnedPauliCoefficient k accuracy scale draw reply p * pauliStateFeature p ρ := by
  unfold pauliPrediction
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : pauliWeight p ≤ k <;> simp [hp, learnedPauliCoefficient]

/-- The Algorithm 1 predictor can sum over the generated low-weight list.
This evaluates the same predictor on the physical target state. -/
theorem learned_pauli_prediction_eq_enumerated {n : ℕ} {S : Type*} [Fintype S]
    (k : ℕ) (accuracy scale : ℝ) (draw : S → StabilizerDraw n) (reply : S → ℝ)
    (ρ : MState (Reg n)) :
    pauliPrediction (learnedPauliCoefficient k accuracy scale draw reply) ρ =
      (((enumeratePauliWords n k).1).map (fun p =>
        learnedPauliCoefficient k accuracy scale draw reply p * pauliStateFeature p ρ)).sum := by
  rw [sum_enumerated_pauli_words, learned_pauli_prediction_eq_low_sum]

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
