module

public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.Basic
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Uniform labeled examples and TNN readout

arXiv:2309.00561v1, Definitions 2.1–2.2, Eq. (4), Proposition 3.1, and the
independent measurement calculation in Proposition 3.3.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

variable {I : Type}

/-- A labeled input, indexed by its input and the target bit. -/
def labelEmbedding (c : I → Bool) : I ↪ I × Bool :=
  ⟨fun x => (x, c x), fun _ _ h => congrArg Prod.fst h⟩

/-- The support of the uniform quantum example is the graph of the target concept. -/
def labelGraph [Fintype I] (c : I → Bool) : Finset (I × Bool) := univ.map (labelEmbedding c)

/-- Membership is equivalent to matching the assigned target bit. -/
@[simp] theorem mem_labelGraph [Fintype I] (c : I → Bool) (z : I × Bool) :
    z ∈ labelGraph c ↔ c z.1 = z.2 := by
  constructor
  · intro hz
    obtain ⟨x, _, rfl⟩ := mem_map.mp hz
    rfl
  · intro hz
    exact mem_map.mpr ⟨z.1, mem_univ _, Prod.ext rfl hz⟩

/-- Each input contributes exactly one labeled outcome. -/
@[simp] theorem card_labelGraph [Fintype I] (c : I → Bool) :
    (labelGraph c).card = Fintype.card I := by
  simp [labelGraph]

/-- The sample-only oracle of Definition 2.2 is the normalized marked vector on the label graph. -/
noncomputable def uniformExample [Fintype I] [DecidableEq I] (c : I → Bool) : QState (I × Bool) :=
  MarkedVector (labelGraph c) (Real.sqrt (Fintype.card I) : ℂ)⁻¹ 0

/-- The uniform scalar amplitude has squared norm equal to the reciprocal input cardinality. -/
private theorem normSq_uniformAmplitude [Fintype I] :
    Complex.normSq ((Real.sqrt (Fintype.card I) : ℂ))⁻¹ = (Fintype.card I : ℝ)⁻¹ := by
  rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- The example oracle returns a unit vector on a nonempty input basis. -/
theorem uniformExample_normalized [Fintype I] [DecidableEq I] [Nonempty I] (c : I → Bool) :
    Normalized (uniformExample c) := by
  rw [uniformExample, normalized_markedVector_iff, normSq_uniformAmplitude, card_labelGraph]
  simp [Fintype.card_ne_zero]

/-- The elementary Born weight is uniform on the label graph. -/
theorem uniformExample_born [Fintype I] [DecidableEq I] (c : I → Bool) (x : I) (b : Bool) :
    BornProb (uniformExample c) (x, b) = if c x = b then (Fintype.card I : ℝ)⁻¹ else 0 := by
  unfold BornProb
  rw [← Complex.normSq_eq_norm_sq]
  by_cases hb : c x = b
  · simp [uniformExample, MarkedVector, hb]
  · simp [uniformExample, MarkedVector, hb]

/-- The target-bit action used in Definition 2.1 and by a TNN expressing `h` in Eq. (4). -/
def xorLabel (h : I → Bool) (z : I × Bool) : I × Bool := (z.1, Bool.xor z.2 (h z.1))

/-- XORing the same label twice leaves the computational basis state unchanged. -/
theorem xorLabel_involutive (h : I → Bool) : Function.Involutive (xorLabel h) := by
  intro z
  rcases z with ⟨x, b⟩
  cases hh : h x <;> cases b <;> simp [xorLabel, hh]

/-- The reversible target-bit XOR gate. -/
def tnnGate [DecidableEq I] (h : I → Bool) : Matrix (I × Bool) (I × Bool) ℂ := permMatrix (xorLabel h)

/-- The TNN evaluation gate is unitary. -/
theorem tnnGate_unitary [Fintype I] [DecidableEq I] (h : I → Bool) :
    tnnGate h ∈ Matrix.unitaryGroup (I × Bool) ℂ :=
  permMatrix_unitary (xorLabel_involutive h)

/-- The erroneous prediction set of the current hypothesis. -/
def tnnErrors [Fintype I] (c h : I → Bool) : Finset I := univ.filter fun x => h x ≠ c x

/-- Equation (4) as an equality of actual quantum states in the labeled basis. -/
theorem tnn_readout_graph [Fintype I] [DecidableEq I] (c h : I → Bool) :
    ApplyGate (tnnGate h) (uniformExample c) = uniformExample (fun x => Bool.xor (c x) (h x)) := by
  funext z
  rw [tnnGate, applyGate_permMatrix (xorLabel_involutive h)]
  rcases z with ⟨x, b⟩
  cases hc : c x <;> cases hh : h x <;> cases b <;>
    simp [uniformExample, MarkedVector, xorLabel, hc, hh]

/-- Outcomes with the readout qubit in state 1. -/
def labelOne (I : Type) [Fintype I] : Finset (I × Bool) := univ.filter fun z => z.2 = true

/-- The readout-1 Born probability of a graph vector is its 1-label fraction. -/
theorem uniformExample_labelOne [Fintype I] [DecidableEq I] (c : I → Bool) :
    MeasureProb (uniformExample c) (labelOne I) =
      ((univ.filter (fun x => c x = true)).card : ℝ) / Fintype.card I := by
  unfold MeasureProb labelOne
  rw [sum_filter, Fintype.sum_prod_type]
  have hb (x : I) : (∑ b : Bool, if b = true then BornProb (uniformExample c) (x, b) else 0) =
      if c x = true then (Fintype.card I : ℝ)⁻¹ else 0 := by
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ true), uniformExample_born]
  simp_rw [hb]
  rw [← sum_filter]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- Proposition 3.1 for a finite input basis. The flagged outcomes are exactly the mismatches. -/
theorem tnn_readout_error_probability [Fintype I] [DecidableEq I] (c h : I → Bool) :
    MeasureProb (ApplyGate (tnnGate h) (uniformExample c)) (labelOne I) =
      ((tnnErrors c h).card : ℝ) / Fintype.card I := by
  rw [tnn_readout_graph, uniformExample_labelOne]
  have he (x : I) : Bool.xor (c x) (h x) = true ↔ h x ≠ c x := by
    cases c x <;> cases h x <;> decide
  simp [tnnErrors, he]

/-- Proposition 3.1, Eq. (5), on the source's `n`-bit input domain. -/
theorem tnn_bitstring_error_probability {n : ℕ} (c h : Reg n → Bool) :
    MeasureProb (ApplyGate (tnnGate h) (uniformExample c)) (labelOne (Reg n)) =
      ((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n := by
  simpa only [card_reg, Nat.cast_pow, Nat.cast_ofNat] using tnn_readout_error_probability c h

/-- A positive readout error on `n` bits has probability at least `2⁻ⁿ`. -/
theorem tnn_bitstring_error_floor {n : ℕ} (c h : Reg n → Bool) (he : (tnnErrors c h).Nonempty) :
    ((2 : ℝ) ^ n)⁻¹ ≤ MeasureProb (ApplyGate (tnnGate h) (uniformExample c)) (labelOne (Reg n)) := by
  rw [tnn_bitstring_error_probability]
  rw [← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast he.card_pos

/-- Computational-basis readout of a normalized state as a finite distribution. -/
noncomputable def basisReadout [Fintype I] (ψ : QState I) (hψ : Normalized ψ) : FinDist I where
  prob := BornProb ψ
  nonneg := bornProb_nonneg ψ
  sum_one := bornProb_sum_eq_one hψ

/-- An all-miss event for independent repeats is the one-shot miss mass to the sample power. -/
theorem tnn_independent_miss_eq [Fintype I] [DecidableEq I] (ψ : QState (I × Bool))
    (hψ : Normalized ψ) (s : ℕ) :
    (basisReadout ψ hψ).probEvent (L := s) (fun r => ∀ j, ¬ (r j).2 = true) =
      (1 - MeasureProb ψ (labelOne I)) ^ s := by
  let bad : Finset (I × Bool) := univ.filter fun x => ¬ x.2 = true
  have hset : (univ : Finset (Fin s → I × Bool)).filter (fun r => ∀ j, ¬ (r j).2 = true) =
      Fintype.piFinset (fun _ : Fin s => bad) := by
    ext r
    simp [bad, Fintype.mem_piFinset]
  have hbad : (∑ x ∈ bad, BornProb ψ x) = 1 - MeasureProb ψ (labelOne I) := by
    have hsum := sum_filter_add_sum_filter_not univ (fun x : I × Bool => x.2 = true) (BornProb ψ)
    change MeasureProb ψ (labelOne I) + (∑ x ∈ bad, BornProb ψ x) = _ at hsum
    rw [bornProb_sum_eq_one hψ] at hsum
    linarith
  rw [FinDist.probEvent, hset]
  change (∑ r ∈ Fintype.piFinset (fun _ : Fin s => bad), ∏ j, BornProb ψ (r j)) = _
  rw [← Finset.prod_univ_sum (t := fun _ : Fin s => bad) (f := fun _ x => BornProb ψ x), hbad]
  simp

/-- A measurement event has mass at most the total mass of a normalized state. -/
private theorem labelOne_probability_le_one [Fintype I] [DecidableEq I] (ψ : QState (I × Bool))
    (hψ : Normalized ψ) : MeasureProb ψ (labelOne I) ≤ 1 := by
  unfold MeasureProb
  rw [← bornProb_sum_eq_one hψ]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => bornProb_nonneg ψ x)

/-- With only fresh copies of the example, the unamplified test misses a nonempty error set
with probability at most `(1 - 2⁻ⁿ)^s`. -/
theorem tnn_sampleOnly_miss_bound {n : ℕ} (c h : Reg n → Bool) (s : ℕ)
    (he : (tnnErrors c h).Nonempty) :
    let ψ := ApplyGate (tnnGate h) (uniformExample c)
    let hψ := normalized_applyGate (tnnGate_unitary h) (uniformExample_normalized c)
    (basisReadout ψ hψ).probEvent (L := s) (fun r => ∀ j, ¬ (r j).2 = true) ≤
      (1 - ((2 : ℝ) ^ n)⁻¹) ^ s := by
  intro ψ hψ
  rw [tnn_independent_miss_eq]
  exact pow_le_pow_left₀ (sub_nonneg.mpr (labelOne_probability_le_one ψ hψ))
    (sub_le_sub_left (tnn_bitstring_error_floor c h he) 1) s

/-- With at least half flagged mass, five or more fresh measurements miss all flags with
probability at most 0.05. -/
theorem tnn_half_mass_miss [Fintype I] [DecidableEq I] (ψ : QState (I × Bool))
    (hψ : Normalized ψ) (hhalf : 1 / 2 ≤ MeasureProb ψ (labelOne I)) {s : ℕ} (hs : 5 ≤ s) :
    (basisReadout ψ hψ).probEvent (L := s) (fun r => ∀ j, ¬ (r j).2 = true) ≤ 1 / 20 := by
  rw [tnn_independent_miss_eq]
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hs
  calc
    _ ≤ (1 / 2 : ℝ) ^ (5 + extra) :=
      pow_le_pow_left₀ (sub_nonneg.mpr (labelOne_probability_le_one ψ hψ)) (by linarith) _
    _ = (1 / 2 : ℝ) ^ 5 * (1 / 2) ^ extra := pow_add _ _ _
    _ ≤ (1 / 2 : ℝ) ^ 5 * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
    _ ≤ _ := by norm_num

end QatlibQuantumMachineLearning.Papers.ExactTNN23
