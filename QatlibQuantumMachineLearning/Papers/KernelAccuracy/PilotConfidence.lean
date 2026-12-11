module

public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.QuantileCoverage
public import Mathlib.Data.Finset.Prod

/-! Exact lower confidence bounds for the good-axis fraction at a fixed threshold. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.KernelAccuracy

/-- The hypergeometric upper tail for a uniform sample of size `m` from
`d` axes when `k` of the axes meet a fixed threshold. -/
def pilotUpperTail (d k m x : ℕ) : ℚ :=
  ((∑ j ∈ (Finset.range (m + 1)).filter (x ≤ ·), k.choose j * (d - k).choose (m - j) : ℕ) : ℚ) /
    d.choose m

private theorem pilot_count_fiber {J : Type*} [DecidableEq J]
    (axes good : Finset J) (hgood : good ⊆ axes) (m j : ℕ) (hj : j ≤ m) :
    (((axes.powersetCard m).filter fun sample => (sample ∩ good).card = j).card) =
      good.card.choose j * (axes \ good).card.choose (m - j) := by
  rw [← Finset.card_powersetCard j good, ← Finset.card_powersetCard (m - j) (axes \ good), ← Finset.card_product]
  have split_union (left right : Finset J) (hl : left ⊆ good)
      (hr : right ⊆ axes \ good) :
      ((left ∪ right) ∩ good, (left ∪ right) \ good) = (left, right) := by
    apply Prod.ext
    · change (left ∪ right) ∩ good = left
      ext a
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hg⟩
        · exact ha
        · exact ((Finset.mem_sdiff.mp (hr hb)).2 hg).elim
      · intro ha
        exact ⟨Or.inl ha, hl ha⟩
    · change (left ∪ right) \ good = right
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hg⟩
        · exact (hg (hl ha)).elim
        · exact hb
      · intro hb
        exact ⟨Or.inr hb, (Finset.mem_sdiff.mp (hr hb)).2⟩
  refine Finset.card_nbij' (fun sample => (sample ∩ good, sample \ good))
    (fun parts => parts.1 ∪ parts.2) ?_ ?_ ?_ ?_
  · intro sample hs
    obtain ⟨hpool, hcard⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsub, hm⟩ := Finset.mem_powersetCard.mp hpool
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard⟩,
       Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left good hsub, by
        change (sample \ good).card = m - j
        have hc := Finset.card_sdiff_add_card_inter sample good
        omega⟩⟩
  · intro parts hparts
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hparts
    obtain ⟨has, hac⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hbs, hbc⟩ := Finset.mem_powersetCard.mp hb
    have hd : Disjoint parts.1 parts.2 :=
      (Finset.disjoint_sdiff : Disjoint good (axes \ good)).mono has hbs
    have hi := congrArg Prod.fst (split_union parts.1 parts.2 has hbs)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset (has.trans hgood)
        (hbs.trans Finset.sdiff_subset), by
          change (parts.1 ∪ parts.2).card = m
          rw [Finset.card_union_of_disjoint hd, hac, hbc]
          omega⟩,
       by change ((parts.1 ∪ parts.2) ∩ good).card = j
          rw [show (parts.1 ∪ parts.2) ∩ good = parts.1 from hi, hac]⟩
  · intro sample _
    change (sample ∩ good) ∪ (sample \ good) = sample
    rw [Finset.union_comm, Finset.sdiff_union_inter]
  · intro parts hparts
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hparts
    exact split_union parts.1 parts.2 (Finset.mem_powersetCard.mp ha).1 (Finset.mem_powersetCard.mp hb).1

/-- The count formula for the upper tail equals the fraction of all
without-replacement subsets having at least the observed number of good axes. -/
theorem pilot_upper_tail_eq_frequency {J : Type*} [DecidableEq J]
    (axes good : Finset J) (hgood : good ⊆ axes) (m x : ℕ) :
    pilotUpperTail axes.card good.card m x =
      ((((axes.powersetCard m).filter fun sample => x ≤ (sample ∩ good).card).card : ℕ) : ℚ) /
        (axes.powersetCard m).card := by
  unfold pilotUpperTail
  rw [Finset.card_powersetCard, ← Finset.card_sdiff_of_subset hgood]
  congr 2
  let counts := (Finset.range (m + 1)).filter (x ≤ ·)
  calc
    ∑ j ∈ counts, good.card.choose j * (axes \ good).card.choose (m - j)
        = ∑ j ∈ counts, ((axes.powersetCard m).filter fun sample => (sample ∩ good).card = j).card := by
          apply Finset.sum_congr rfl
          intro j hj
          exact (pilot_count_fiber axes good hgood m j (by
            have hr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
            omega)).symm
    _ = _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      ext sample
      simp only [Finset.mem_filter, Finset.mem_range, counts]
      exact and_congr_right fun hs => ⟨And.right, fun hx => ⟨
        Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_left).trans_eq
          (Finset.mem_powersetCard.mp hs).2), hx⟩⟩

/-- The smallest population count whose upper tail reaches the error level.
An empty set of plausible counts gives the trivial lower bound zero. -/
def pilotLowerCount (d m x : ℕ) (error : ℚ) : ℕ := by
  let plausible := (Finset.range (d + 1)).filter (fun k => error ≤ pilotUpperTail d k m x)
  exact if h : plausible.Nonempty then plausible.min' h else 0

private theorem pilot_lower_count_le {d m x k : ℕ} {error : ℚ} (hk : k ≤ d)
    (hplausible : error ≤ pilotUpperTail d k m x) :
    pilotLowerCount d m x error ≤ k := by
  have hmem : k ∈ (Finset.range (d + 1)).filter (fun j => error ≤ pilotUpperTail d j m x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hplausible⟩
  unfold pilotLowerCount
  rw [dite_eq_left ⟨k, hmem⟩]
  exact Finset.min'_le _ _ hmem

private theorem upper_tail_rejection_frequency {A : Type*} (pool : Finset A)
    (score : A → ℕ) {error : ℚ} (herror : 0 ≤ error) :
    let tail := fun x : ℕ => (((pool.filter fun a => x ≤ score a).card : ℕ) : ℚ) / pool.card
    ((((pool.filter fun a => tail (score a) < error).card : ℕ) : ℚ) / pool.card) ≤ error := by
  classical
  dsimp only
  let rejected := pool.filter (fun a =>
    ((((pool.filter fun b => score a ≤ score b).card : ℕ) : ℚ) / pool.card) < error)
  change (rejected.card : ℚ) / pool.card ≤ error
  by_cases hn : rejected.Nonempty
  · let scores := rejected.image score
    have hsn : scores.Nonempty := hn.image _
    let cutoff := scores.min' hsn
    obtain ⟨w, hw, hwscore⟩ := Finset.mem_image.mp (Finset.min'_mem scores hsn)
    change score w = cutoff at hwscore
    have htail : (((pool.filter fun b => cutoff ≤ score b).card : ℕ) : ℚ) / pool.card < error := by
      rw [← hwscore]
      exact (Finset.mem_filter.mp hw).2
    have hsub : rejected ⊆ pool.filter (fun b => cutoff ≤ score b) := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,
        Finset.min'_le _ _ (Finset.mem_image_of_mem score hb)⟩
    apply le_trans _ htail.le
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa [hempty] using herror

/-- Under a uniform size-`m` pilot without replacement and a fixed population
of good axes, the inferred lower count exceeds the true count with fraction
at most `error` of all possible pilot subsets. -/
theorem pilot_lower_count_error_le {J : Type*} [DecidableEq J]
    (axes good : Finset J) (hgood : good ⊆ axes) (m : ℕ) (hm : m ≤ axes.card)
    {error : ℚ} (herror : 0 ≤ error) :
    let pool := axes.powersetCard m
    ((((pool.filter fun sample =>
      good.card < pilotLowerCount axes.card m (sample ∩ good).card error).card : ℕ) : ℚ) /
        pool.card) ≤ error := by
  classical
  dsimp only
  let pool := axes.powersetCard m
  let rejected := fun sample : Finset J =>
    (((pool.filter fun b => (sample ∩ good).card ≤ (b ∩ good).card).card : ℕ) : ℚ) /
      pool.card < error
  have hsub : pool.filter (fun sample =>
      good.card < pilotLowerCount axes.card m (sample ∩ good).card error) ⊆ pool.filter rejected := by
    intro sample hsample
    obtain ⟨hpool, hwrong⟩ := Finset.mem_filter.mp hsample
    refine Finset.mem_filter.mpr ⟨hpool, ?_⟩
    change _ < error
    rw [← pilot_upper_tail_eq_frequency axes good hgood m]
    exact lt_of_not_ge fun hplausible =>
      (not_lt_of_ge (pilot_lower_count_le (Finset.card_le_card hgood) hplausible)) hwrong
  apply le_trans _ (upper_tail_rejection_frequency pool (fun a => (a ∩ good).card) herror)
  have hcards : 0 < pool.card := by
    change 0 < (axes.powersetCard m).card
    rw [Finset.card_powersetCard]
    exact Nat.choose_pos hm
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)

private theorem threshold_filter_mem {J : Type*} [DecidableEq J]
    (axes : Finset J) (score : J → ℝ) (η : ℝ) :
    (axes.filter (η ≤ score ·)) ∈ insert ∅ (axes.image fun j => axes.filter (score j ≤ score ·)) := by
  let good := axes.filter (η ≤ score ·)
  change good ∈ insert ∅ _
  by_cases hg : good.Nonempty
  · obtain ⟨j, hj, hleast⟩ := Finset.exists_min_image good score hg
    have hfilter : axes.filter (score j ≤ score ·) = good := by
      ext i
      simp only [good, Finset.mem_filter]
      exact and_congr_right fun hi =>
        ⟨(Finset.mem_filter.mp hj).2.trans, fun h => hleast i (Finset.mem_filter.mpr ⟨hi, h⟩)⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, (Finset.mem_filter.mp hj).1, hfilter⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hg]
    exact Finset.mem_insert_self _ _

/-- A simultaneous pilot confidence bound remains valid for a threshold chosen
from the same sampled axes. Divide the error budget by the population size
plus one, which bounds the number of distinct threshold sets. -/
theorem pilot_lower_count_adaptive_threshold_error_le {J : Type*} [DecidableEq J]
    (axes : Finset J) (score : J → ℝ) (chooseThreshold : Finset J → ℝ)
    (m : ℕ) (hm : m ≤ axes.card) {error : ℚ} (herror : 0 ≤ error) :
    let pool := axes.powersetCard m
    let budget := error / (axes.card + 1 : ℕ)
    ((((pool.filter fun sample =>
      let good := axes.filter (chooseThreshold sample ≤ score ·)
      good.card < pilotLowerCount axes.card m (sample ∩ good).card budget).card : ℕ) : ℚ) /
        pool.card) ≤ error := by
  classical
  dsimp only
  let pool := axes.powersetCard m
  let budget : ℚ := error / (axes.card + 1 : ℕ)
  let family := insert ∅ (axes.image fun j => axes.filter (score j ≤ score ·))
  let bad := fun good : Finset J => pool.filter fun sample =>
    good.card < pilotLowerCount axes.card m (sample ∩ good).card budget
  let badAdaptive := pool.filter fun sample => sample ∈ bad (axes.filter (chooseThreshold sample ≤ score ·))
  have badAdaptive_eq :
      (pool.filter fun sample =>
        let good := axes.filter (chooseThreshold sample ≤ score ·)
        good.card < pilotLowerCount axes.card m (sample ∩ good).card budget) = badAdaptive := by
    ext sample
    simp [badAdaptive, bad]
  rw [badAdaptive_eq]
  have hfamily : family.card ≤ axes.card + 1 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hsubset : badAdaptive ⊆ family.biUnion bad := by
    intro sample hs
    exact Finset.mem_biUnion.mpr ⟨_, threshold_filter_mem axes score (chooseThreshold sample),
      (Finset.mem_filter.mp hs).2⟩
  have pointwise : ∀ good ∈ family, ((bad good).card : ℚ) / pool.card ≤ budget := by
    intro good hg
    have hgood : good ⊆ axes := by
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Finset.empty_subset _
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hg
        exact Finset.filter_subset _ _
    exact pilot_lower_count_error_le axes good hgood m hm (div_nonneg herror (by positivity))
  have hcount : badAdaptive.card ≤ ∑ good ∈ family, (bad good).card :=
    (Finset.card_le_card hsubset).trans Finset.card_biUnion_le
  calc
    (badAdaptive.card : ℚ) / pool.card
        ≤ ((∑ good ∈ family, (bad good).card : ℕ) : ℚ) / pool.card := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
    _ = ∑ good ∈ family, ((bad good).card : ℚ) / pool.card := by
      push_cast
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ ∑ _good ∈ family, budget := Finset.sum_le_sum pointwise
    _ = (family.card : ℚ) * budget := by simp
    _ ≤ ((axes.card + 1 : ℕ) : ℚ) * budget := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hfamily)
      exact div_nonneg herror (by positivity)
    _ = error := by
      have hpos : (0 : ℚ) < ((axes.card + 1 : ℕ) : ℚ) := by positivity
      dsimp only [budget]
      field_simp

/-- The lower population count reported as a fraction of all axes. -/
def pilotLowerFraction (d m x : ℕ) (error : ℚ) : ℚ :=
  (pilotLowerCount d m x error : ℚ) / d

/-- The multiplicity-adjusted lower fraction has the same error guarantee
when the score threshold is selected after viewing the sample. -/
theorem pilot_lower_fraction_adaptive_threshold_error_le {J : Type*} [DecidableEq J]
    (axes : Finset J) (score : J → ℝ) (chooseThreshold : Finset J → ℝ)
    (m : ℕ) (hm : m ≤ axes.card) {error : ℚ} (herror : 0 ≤ error) :
    let pool := axes.powersetCard m
    let budget := error / (axes.card + 1 : ℕ)
    ((((pool.filter fun sample =>
      let good := axes.filter (chooseThreshold sample ≤ score ·)
      (good.card : ℚ) / axes.card <
        pilotLowerFraction axes.card m (sample ∩ good).card budget).card : ℕ) : ℚ) /
        pool.card) ≤ error := by
  dsimp only
  let pool := axes.powersetCard m
  let budget : ℚ := error / (axes.card + 1 : ℕ)
  apply le_trans _ (pilot_lower_count_adaptive_threshold_error_le axes score chooseThreshold m hm herror)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro sample hsample
  obtain ⟨hpool, hbad⟩ := Finset.mem_filter.mp hsample
  refine Finset.mem_filter.mpr ⟨hpool, ?_⟩
  let good := axes.filter (chooseThreshold sample ≤ score ·)
  change good.card < _
  change (good.card : ℚ) / axes.card <
    (pilotLowerCount axes.card m (sample ∩ good).card budget : ℚ) / axes.card at hbad
  by_contra! h
  exact hbad.not_ge (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity))

end QatlibQuantumMachineLearning.Papers.KernelAccuracy
