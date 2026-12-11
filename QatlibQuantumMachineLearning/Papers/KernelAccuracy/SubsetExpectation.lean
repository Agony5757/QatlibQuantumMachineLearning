module

public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.QuantileCoverage
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Expected maximum accuracy under uniform sampling without replacement. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.KernelAccuracy

variable {J : Type*}

/-- The best score in the sample, using zero for the empty sample. -/
noncomputable def subsetMaximum (sample : Finset J) (score : J → ℝ) : ℝ :=
  if h : sample.Nonempty then sampledAxisScore sample h score else 0

/-- The expectation of the best score in a uniformly drawn size-`t` subset.
The empty sample has score zero. -/
noncomputable def uniformSubsetExpectation (axes : Finset J) (score : J → ℝ) (t : ℕ) : ℝ :=
  (∑ sample ∈ axes.powersetCard t, subsetMaximum sample score) /
    (axes.powersetCard t).card

private theorem subset_maximum_mono {a b : Finset J} (score : J → ℝ)
    (ha : a.Nonempty) (hab : a ⊆ b) : subsetMaximum a score ≤ subsetMaximum b score := by
  classical
  have hb := ha.mono hab
  simp only [subsetMaximum, dite_eq_left ha, dite_eq_left hb]
  rw [le_sampled_axis_score_iff]
  obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp
    (Finset.max'_mem (a.image score) (ha.image score))
  exact ⟨j, hab hj, heq.ge⟩

private theorem card_adjacent_supersets [DecidableEq J] {axes a : Finset J} {t : ℕ}
    (ha : a ∈ axes.powersetCard t) :
    ((axes.powersetCard (t + 1)).filter (a ⊆ ·)).card = axes.card - t := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp ha
  rw [Finset.card_filter_powersetCard_subset a axes (t + 1) hsub (by omega), hcard]
  simp

private theorem card_adjacent_subsets [DecidableEq J] {axes b : Finset J} {t : ℕ}
    (hb : b ∈ axes.powersetCard (t + 1)) :
    ((axes.powersetCard t).filter (· ⊆ b)).card = t + 1 := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hb
  have hEq : (axes.powersetCard t).filter (· ⊆ b) = b.powersetCard t := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hsub, h.2⟩, h.1⟩⟩
  rw [hEq, Finset.card_powersetCard, hcard, Nat.choose_succ_self_right]

private theorem sum_adjacent_subset_max (axes : Finset J) (score : J → ℝ)
    (t : ℕ) (ht : 0 < t) :
    (∑ a ∈ axes.powersetCard t, subsetMaximum a score) * ((axes.card - t : ℕ) : ℝ) ≤
      (∑ b ∈ axes.powersetCard (t + 1), subsetMaximum b score) * (t + 1 : ℝ) := by
  classical
  let smaller := axes.powersetCard t
  let larger := axes.powersetCard (t + 1)
  let pairs := (smaller ×ˢ larger).filter (fun p => p.1 ⊆ p.2)
  have hLeft : ∑ p ∈ pairs, subsetMaximum p.1 score =
      (∑ a ∈ smaller, subsetMaximum a score) * ((axes.card - t : ℕ) : ℝ) := by
    simp only [pairs, Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [← Finset.sum_filter, Finset.sum_const, card_adjacent_supersets ha, nsmul_eq_mul, mul_comm]
  have hRight : ∑ p ∈ pairs, subsetMaximum p.2 score =
      (∑ b ∈ larger, subsetMaximum b score) * (t + 1 : ℝ) := by
    simp only [pairs, Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b hb
    rw [← Finset.sum_filter, Finset.sum_const, card_adjacent_subsets hb, nsmul_eq_mul, mul_comm]
    simp
  rw [← hLeft, ← hRight]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hpmem, hab⟩ := Finset.mem_filter.mp hp
  have hcard := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hpmem).1).2
  exact subset_maximum_mono score (Finset.card_pos.mp (hcard ▸ ht)) hab

private theorem uniform_subset_expectation_le_succ (axes : Finset J) (score : J → ℝ)
    {t : ℕ} (ht : 0 < t) (hNext : t + 1 ≤ axes.card) :
    uniformSubsetExpectation axes score t ≤ uniformSubsetExpectation axes score (t + 1) := by
  have h := sum_adjacent_subset_max axes score t ht
  have hl : (0 : ℝ) < axes.card.choose t := by
    exact_mod_cast Nat.choose_pos (show t ≤ axes.card by omega)
  have hr : (0 : ℝ) < axes.card.choose (t + 1) := by exact_mod_cast Nat.choose_pos hNext
  have hc : (0 : ℝ) < ((axes.card - t : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < axes.card - t by omega)
  have hChoose : (axes.card.choose (t + 1) : ℝ) * (t + 1 : ℝ) =
      (axes.card.choose t : ℝ) * ((axes.card - t : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq axes.card t
  unfold uniformSubsetExpectation
  rw [Finset.card_powersetCard, Finset.card_powersetCard, div_le_div_iff₀ hl hr]
  apply le_of_mul_le_mul_right _ hc
  calc
    _ = ((∑ a ∈ axes.powersetCard t, subsetMaximum a score) * ((axes.card - t : ℕ) : ℝ)) *
        (axes.card.choose (t + 1) : ℝ) := by ring
    _ ≤ ((∑ b ∈ axes.powersetCard (t + 1), subsetMaximum b score) * (t + 1 : ℝ)) *
        (axes.card.choose (t + 1) : ℝ) := mul_le_mul_of_nonneg_right h hr.le
    _ = _ := by rw [mul_assoc, mul_comm (t + 1 : ℝ), hChoose, ← mul_assoc]

/-- For Theorem 2, the expected maximum score is nondecreasing as the size of
a nonempty uniform sample increases. -/
theorem uniform_subset_expectation_mono (axes : Finset J) (score : J → ℝ)
    {r t : ℕ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ axes.card) :
    uniformSubsetExpectation axes score r ≤ uniformSubsetExpectation axes score t := by
  induction t, hrt using Nat.le_induction with
  | base => exact le_rfl
  | succ t hrt ih =>
    exact (ih (by omega)).trans (uniform_subset_expectation_le_succ axes score (hr.trans_le hrt) ht)

private theorem axis_accuracy_le_coordinate {S : Type*} [Fintype S] [Nonempty S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) (threshold : ℝ) (flip : Bool) :
    empiricalAccuracy label (axisRule features j threshold flip) ≤ coordinateAccuracy features label j := by
  unfold coordinateAccuracy
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro value ⟨⟨cut, bit⟩, rfl⟩
    have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    change (∑ s, (if axisRule features j cut bit s = label s then 1 else 0 : ℝ)) /
      Fintype.card S ≤ 1
    rw [div_le_iff₀ hcard, one_mul]
    calc
      _ ≤ ∑ _s : S, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split <;> norm_num)
      _ = _ := by simp
  · exact ⟨(threshold, flip), rfl⟩

/-- At full sample size, Theorem 2's estimator has expectation exactly the
generalized minimum accuracy across all feature axes. -/
theorem uniform_subset_expectation_full_eq_min_axis_accuracy
    {S : Type*} [Fintype S] [Fintype J] [Nonempty S] [Nonempty J]
    (features : S → J → ℝ) (label : S → Bool) :
    uniformSubsetExpectation Finset.univ (coordinateAccuracy features label) (Fintype.card J) =
      minAxisAccuracy features label := by
  classical
  rw [← Finset.card_univ]
  unfold uniformSubsetExpectation
  rw [Finset.powersetCard_self, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
  rw [subsetMaximum, dite_eq_left Finset.univ_nonempty]
  apply le_antisymm
  · obtain ⟨j, _, heq⟩ := Finset.mem_image.mp
      (Finset.max'_mem _ (Finset.univ_nonempty.image (coordinateAccuracy features label)))
    change coordinateAccuracy features label j =
      sampledAxisScore Finset.univ Finset.univ_nonempty (coordinateAccuracy features label) at heq
    rw [← heq]
    exact coordinate_accuracy_le_minimum features label j
  · unfold minAxisAccuracy
    apply csSup_le (Set.range_nonempty _)
    rintro value ⟨⟨j, threshold, flip⟩, rfl⟩
    apply (axis_accuracy_le_coordinate features label j threshold flip).trans
    rw [le_sampled_axis_score_iff]
    exact ⟨j, Finset.mem_univ _, le_rfl⟩

end QatlibQuantumMachineLearning.Papers.KernelAccuracy
