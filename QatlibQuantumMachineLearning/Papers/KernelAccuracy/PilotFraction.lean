module

public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.QuantileCoverage

/-! Interpretation of the pilot sample in Section 5.3. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.KernelAccuracy

/-- If a pilot axis reaches the selected threshold, the final maximum does as
well whenever the final sample retains the pilot axes. -/
theorem pilot_target_le_final_score {J : Type*} {pilot final : Finset J}
    (retained : pilot ⊆ final) (nonempty : final.Nonempty) (score : J → ℝ) (η : ℝ)
    (hit : ∃ j ∈ pilot, η ≤ score j) :
    η ≤ sampledAxisScore final nonempty score := by
  obtain ⟨j, hj, meets⟩ := hit
  exact (le_sampled_axis_score_iff final nonempty score η).2 ⟨j, retained hj, meets⟩

/-- The Z, X, Y and identity Pauli features of the two labeled computational-basis
states used in the pilot example. -/
def oneGoodAxis (label : Bool) (axis : Fin 4) : ℝ :=
  if axis = 0 then (if label then -1 else 1) else if axis = 3 then 1 else 0

private theorem coordinate_accuracy_one_good (axis : Fin 4) :
    coordinateAccuracy oneGoodAxis id axis = if axis = 0 then 1 else 1 / 2 := by
  classical
  unfold coordinateAccuracy
  split_ifs with hAxis
  · subst axis
    have upper : ∀ y ∈ Set.range (fun params : ℝ × Bool =>
        empiricalAccuracy id (axisRule oneGoodAxis 0 params.1 params.2)), y ≤ 1 := by
      rintro y ⟨⟨t, flip⟩, rfl⟩
      simp only [empiricalAccuracy, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, id_eq]
      split <;> split <;> norm_num
    apply le_antisymm (csSup_le (Set.range_nonempty _) upper)
    apply le_csSup ⟨1, upper⟩
    refine ⟨(0, true), ?_⟩
    have classifier : axisRule oneGoodAxis 0 0 true = id := by
      funext label
      cases label <;> norm_num [axisRule, oneGoodAxis]
    change empiricalAccuracy id (axisRule oneGoodAxis 0 0 true) = 1
    rw [classifier]
    norm_num [empiricalAccuracy, Fintype.sum_bool]
  · have score_eq (t : ℝ) (flip : Bool) :
        empiricalAccuracy id (axisRule oneGoodAxis axis t flip) = 1 / 2 := by
      have hc : axisRule oneGoodAxis axis t flip false = axisRule oneGoodAxis axis t flip true := by
        simp [axisRule, oneGoodAxis, hAxis]
      simp only [empiricalAccuracy, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat, id_eq, hc]
      cases axisRule oneGoodAxis axis t flip true <;> norm_num
    have hrange : Set.range (fun params : ℝ × Bool =>
        empiricalAccuracy id (axisRule oneGoodAxis axis params.1 params.2)) = {1 / 2} := by
      ext x
      constructor
      · rintro ⟨⟨t, flip⟩, rfl⟩
        exact Set.mem_singleton_iff.mpr (score_eq t flip)
      · intro hx
        exact ⟨(0, false), (score_eq _ _).trans (Set.mem_singleton_iff.mp hx).symm⟩
    rw [hrange, csSup_singleton]

/-- For a binary dataset with four axes and one perfect axis, a possible
one-element pilot has a good-axis fraction of one, while the population has
fraction one quarter. The uniform pilot draws this perfect axis with
probability one quarter. -/
theorem pilot_fraction_can_overestimate :
    let good := fun axis : Fin 4 => (1 : ℝ) ≤ coordinateAccuracy oneGoodAxis id axis
    ({0} : Finset (Fin 4)) ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1 ∧
    goodAxisFraction ({0} : Finset (Fin 4)) good = 1 ∧
    goodAxisFraction (Finset.univ : Finset (Fin 4)) good = 1 / 4 ∧
    axisHitProbability (Finset.univ : Finset (Fin 4)) good 1 = 1 / 4 := by
  classical
  let good := fun axis : Fin 4 => (1 : ℝ) ≤ coordinateAccuracy oneGoodAxis id axis
  have hGood : good = (· = 0) := by
    funext axis
    dsimp [good]
    rw [coordinate_accuracy_one_good]
    by_cases h : axis = 0 <;> norm_num [h]
  change ({0} : Finset (Fin 4)) ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1 ∧
    goodAxisFraction ({0} : Finset (Fin 4)) good = 1 ∧
    goodAxisFraction (Finset.univ : Finset (Fin 4)) good = 1 / 4 ∧
    axisHitProbability (Finset.univ : Finset (Fin 4)) good 1 = 1 / 4
  have same_good (axes : Finset (Fin 4)) : axes.filter good = axes.filter (· = 0) := by
    ext j
    simp only [Finset.mem_filter]
    rw [hGood]
  have same_bad (axes : Finset (Fin 4)) :
      axes.filter (fun j => ¬ good j) = axes.filter (fun j => ¬ j = 0) := by
    ext j
    simp only [Finset.mem_filter]
    rw [hGood]
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have h : (({0} : Finset (Fin 4)).filter (· = 0)).card = 1 := by decide
    have n : ({0} : Finset (Fin 4)).card = 1 := by decide
    rw [goodAxisFraction, same_good, h, n]
    norm_num
  · have h : ((Finset.univ : Finset (Fin 4)).filter (· = 0)).card = 1 := by decide
    have n : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    rw [goodAxisFraction, same_good, h, n]
    norm_num
  · rw [axis_hit_probability_eq _ _ _ (by decide)]
    have h : ((Finset.univ : Finset (Fin 4)).filter (fun j => ¬ j = 0)).card = 3 := by decide
    have n : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
    rw [same_bad, h, n]
    norm_num [Nat.choose_one_right]

/-- For a singleton pilot, the retained score is its percentile threshold and the
estimated good-axis fraction is one. The resulting uncapped plug-in budget at
failure level `exp (-3)` is three. With two further uniform distinct draws,
the fixed perfect-accuracy threshold is missed with probability one quarter.
Each equally likely pair records the pilot axis and the omitted axis. -/
theorem singleton_pilot_fixed_optimum_miss :
    let score := coordinateAccuracy oneGoodAxis id
    let runs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun pair => pair.1 ≠ pair.2)
    (∀ pilot : Fin 4,
      goodAxisFraction {pilot} (fun axis => score pilot ≤ score axis) = 1) ∧
    ⌈(1 : ℝ)⁻¹ * Real.log (1 / Real.exp (-3))⌉₊ = 3 ∧
    (((runs.filter fun pair =>
      ¬ ∃ axis ∈ (Finset.univ : Finset (Fin 4)).erase pair.2, 1 ≤ score axis).card : ℝ)
      / runs.card = 1 / 4) ∧
    Real.exp (-3) < 1 / 4 := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro pilot
    have keep : ({pilot} : Finset (Fin 4)).filter (fun axis =>
        coordinateAccuracy oneGoodAxis id pilot ≤ coordinateAccuracy oneGoodAxis id axis) =
        {pilot} := by
      ext axis
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨And.left, fun equal => equal ▸ ⟨rfl, le_rfl⟩⟩
    rw [goodAxisFraction, keep]
    simp
  · rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num
  · let runs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun pair => pair.1 ≠ pair.2)
    have good_iff (axis : Fin 4) : 1 ≤ coordinateAccuracy oneGoodAxis id axis ↔ axis = 0 := by
      rw [coordinate_accuracy_one_good]
      by_cases h : axis = 0 <;> norm_num [h]
    have miss (pair : Fin 4 × Fin 4) :
        (¬ ∃ axis ∈ (Finset.univ : Finset (Fin 4)).erase pair.2,
          1 ≤ coordinateAccuracy oneGoodAxis id axis) ↔ pair.2 = 0 := by
      simp [good_iff, eq_comm]
    have count : (runs.filter fun pair => pair.2 = 0).card = 3 := by decide
    have total : runs.card = 12 := by decide
    change (((runs.filter fun pair =>
      ¬ ∃ axis ∈ (Finset.univ : Finset (Fin 4)).erase pair.2,
        1 ≤ coordinateAccuracy oneGoodAxis id axis).card : ℝ) / runs.card = 1 / 4)
    simp only [miss, count, total]
    norm_num
  · rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)]

end QatlibQuantumMachineLearning.Papers.KernelAccuracy
