module

public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.MinimumAccuracy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Finite-population sampling of the Pauli-feature axes in Section 4.2. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.KernelAccuracy

variable {J : Type*}

/-- The probability that a uniformly chosen size-t subset contains an axis
meeting the accuracy threshold, represented as its exact fraction of subsets. -/
noncomputable def axisHitProbability (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (t : ℕ) : ℝ :=
  (((axes.powersetCard t).filter (fun sample => ∃ j ∈ sample, good j)).card : ℝ) /
    (axes.powersetCard t).card

/-- The population fraction of axes meeting the accuracy threshold. -/
noncomputable def goodAxisFraction (axes : Finset J) (good : J → Prop) [DecidablePred good] : ℝ :=
  ((axes.filter good).card : ℝ) / axes.card

private theorem desc_ratio_bound {m d : ℕ} (hd : 0 < d) (hm : m ≤ d) (t : ℕ) :
    (m.descFactorial t : ℝ) ≤ ((m : ℝ) / d)^t * (d.descFactorial t : ℝ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : m < t+1
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr ht, Nat.cast_zero]
      positivity
    · have htm : t ≤ m := by omega
      have htd : t ≤ d := htm.trans hm
      have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
      have hmR : (m : ℝ) ≤ d := by exact_mod_cast hm
      have hFactor : ((m-t : ℕ) : ℝ) ≤ ((m : ℝ)/d) * ((d-t : ℕ) : ℝ) := by
        rw [Nat.cast_sub htm, Nat.cast_sub htd, div_mul_eq_mul_div]
        apply (le_div_iff₀ hdR).2
        nlinarith only [mul_nonneg (show 0 ≤ (t : ℝ) by positivity) (sub_nonneg.mpr hmR)]
      simp only [Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
      calc
        _ ≤ (((m : ℝ)/d) * ((d-t : ℕ) : ℝ)) * (((m : ℝ)/d)^t * (d.descFactorial t : ℝ)) :=
          mul_le_mul hFactor ih (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring

/-- The hypergeometric miss fraction is bounded by the corresponding
with-replacement miss probability. -/
theorem choose_ratio_le_pow {m d t : ℕ} (hd : 0 < d) (hm : m ≤ d) (ht : t ≤ d) :
    ((m.choose t : ℕ) : ℝ) / (d.choose t : ℕ) ≤ ((m : ℝ) / d)^t := by
  have hChoose : 0 < (d.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hFactorial : 0 < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have h := desc_ratio_bound hd hm t
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at h
  apply (div_le_iff₀ hChoose).2
  apply le_of_mul_le_mul_left _ hFactorial
  exact h.trans_eq (by ring)

private theorem miss_count (axes : Finset J) (good : J → Prop) [DecidablePred good] (t : ℕ) :
    ((axes.powersetCard t).filter (fun sample => ¬ ∃ j ∈ sample, good j)).card =
      ((axes.filter (fun j => ¬ good j)).card).choose t := by
  have hEq :
      (axes.powersetCard t).filter (fun sample => ¬ ∃ j ∈ sample, good j) =
      (axes.filter (fun j => ¬ good j)).powersetCard t := by
    ext sample
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSub, hCard⟩, hMiss⟩
      exact ⟨fun j hj => Finset.mem_filter.mpr ⟨hSub hj, fun hg => hMiss ⟨j, hj, hg⟩⟩, hCard⟩
    · rintro ⟨hSub, hCard⟩
      exact ⟨⟨fun j hj => (Finset.mem_filter.mp (hSub hj)).1, hCard⟩,
        fun ⟨j, hj, hg⟩ => (Finset.mem_filter.mp (hSub hj)).2 hg⟩
  rw [hEq, Finset.card_powersetCard]

/-- The exact hit probability in Eq. (18). The numerator for misses is the
number of size-t subsets of the below-threshold axes. -/
theorem axis_hit_probability_eq (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (t : ℕ) (ht : t ≤ axes.card) :
    axisHitProbability axes good t =
      1 - (((axes.filter (fun j => ¬ good j)).card.choose t : ℕ) : ℝ) / (axes.card.choose t : ℕ) := by
  let pool := axes.powersetCard t
  have hCount := Finset.card_filter_add_card_filter_not (s := pool)
    (p := fun sample => ∃ j ∈ sample, good j)
  change ((pool.filter (fun sample => ∃ j ∈ sample, good j)).card : ℝ) / (pool.card : ℝ) = _
  have hPool : 0 < (pool.card : ℝ) := by
    dsimp [pool]
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_pos ht
  have hPoolCount : pool.card = axes.card.choose t := Finset.card_powersetCard _ _
  have hMiss := miss_count axes good t
  change (pool.filter (fun sample => ¬ ∃ j ∈ sample, good j)).card = _ at hMiss
  rw [← hPoolCount, ← hMiss]
  change ((pool.filter (fun sample => ∃ j ∈ sample, good j)).card : ℝ) / (pool.card : ℝ) =
    1 - ((pool.filter (fun sample => ¬ ∃ j ∈ sample, good j)).card : ℝ) / (pool.card : ℝ)
  rw [← div_self hPool.ne', ← sub_div]
  congr 1
  exact (eq_sub_iff_add_eq).2 (by exact_mod_cast hCount)

/-- The quantile coverage guarantee in Theorem 3, for uniform sampling
without replacement from a nonempty set of axes. -/
theorem axis_quantile_coverage (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (hAxes : axes.Nonempty) (t : ℕ) (ht : t ≤ axes.card) :
    1 - (1 - goodAxisFraction axes good)^t ≤ axisHitProbability axes good t := by
  have hCount := Finset.card_filter_add_card_filter_not (s := axes) (p := good)
  have hCard : 0 < (axes.card : ℝ) := by exact_mod_cast hAxes.card_pos
  have heq : 1 - goodAxisFraction axes good = ((axes.filter (fun j => ¬ good j)).card : ℝ) / axes.card := by
    rw [goodAxisFraction, ← div_self hCard.ne', ← sub_div]
    congr 1
    exact (sub_eq_iff_eq_add).2 (by exact_mod_cast hCount.symm.trans (Nat.add_comm _ _))
  rw [axis_hit_probability_eq axes good t ht, heq]
  exact sub_le_sub_left (choose_ratio_le_pow hAxes.card_pos (Finset.card_filter_le _ _) ht) 1

/-- With a positive lower bound p on the fraction of good axes, the
sample-size threshold of Corollary 1 gives failure probability at most δ. -/
theorem axis_quantile_coverage_of_log_samples
    (axes : Finset J) (good : J → Prop) [DecidablePred good] (hAxes : axes.Nonempty)
    {p δ : ℝ} (hp : 0 < p) (hpδ : 0 < δ) (hGood : p ≤ goodAxisFraction axes good)
    (t : ℕ) (ht : t ≤ axes.card) (hSize : Real.log (1/δ)/p ≤ t) :
    1-δ ≤ axisHitProbability axes good t := by
  have hCard : 0 < (axes.card : ℝ) := by exact_mod_cast hAxes.card_pos
  have hFrac : goodAxisFraction axes good ≤ 1 := by
    unfold goodAxisFraction
    apply (div_le_iff₀ hCard).2
    simpa only [one_mul] using (show ((axes.filter good).card : ℝ) ≤ axes.card by
      exact_mod_cast Finset.card_filter_le axes good)
  have hPow : (1 - goodAxisFraction axes good)^t ≤ δ := by
    have hStep : 1 - goodAxisFraction axes good ≤ Real.exp (-p) := by
      linarith only [hGood, Real.add_one_le_exp (-p)]
    calc
      _ ≤ (Real.exp (-p))^t := pow_le_pow_left₀ (sub_nonneg.mpr hFrac) hStep t
      _ = Real.exp ((t : ℝ)*(-p)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (Real.log δ) := by
        apply Real.exp_le_exp.2
        have hSize' := (div_le_iff₀ hp).1 hSize
        rw [one_div, Real.log_inv] at hSize'
        linarith only [hSize']
      _ = δ := Real.exp_log hpδ
  exact (sub_le_sub_left hPow 1).trans (axis_quantile_coverage axes good hAxes t ht)


/-- The estimator of Eq. (15) is the maximum axis score among the sampled axes. -/
noncomputable def sampledAxisScore (sample : Finset J) (hSample : sample.Nonempty)
    (score : J → ℝ) : ℝ := (sample.image score).max' (hSample.image score)

/-- The sampled estimator reaches the target exactly when a sampled axis does. -/
theorem le_sampled_axis_score_iff (sample : Finset J) (hSample : sample.Nonempty)
    (score : J → ℝ) (η : ℝ) :
    η ≤ sampledAxisScore sample hSample score ↔ ∃ j ∈ sample, η ≤ score j := by
  classical
  constructor
  · intro h
    obtain ⟨j, hj, hs⟩ := Finset.mem_image.mp
      (Finset.max'_mem (sample.image score) (hSample.image score))
    exact ⟨j, hj, hs ▸ h⟩
  · rintro ⟨j, hj, hs⟩
    exact hs.trans (Finset.le_max' _ _ (Finset.mem_image_of_mem score hj))

/-- The sampled accuracy is below the full axis accuracy, and hence below
the full linear accuracy, as in the deterministic part of Theorem 2. -/
theorem sampled_axis_accuracy_le_optimum {S : Type*} [Fintype S] [Fintype J]
    [Nonempty S] [Nonempty J] (features : S → J → ℝ) (label : S → Bool)
    (sample : Finset J) (hSample : sample.Nonempty) :
    sampledAxisScore sample hSample (coordinateAccuracy features label) ≤ minAxisAccuracy features label ∧
      minAxisAccuracy features label ≤ optimumLinearAccuracy features label := by
  have hTop := (le_sampled_axis_score_iff sample hSample (coordinateAccuracy features label) _).1 le_rfl
  obtain ⟨j, _, hj⟩ := hTop
  exact ⟨hj.trans (coordinate_accuracy_le_minimum features label j),
    min_axis_accuracy_le_optimum features label⟩

end QatlibQuantumMachineLearning.Papers.KernelAccuracy
