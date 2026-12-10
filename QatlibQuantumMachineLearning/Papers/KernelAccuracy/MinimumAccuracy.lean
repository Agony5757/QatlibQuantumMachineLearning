module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.KernelAccuracy

variable {S J : Type*} [Fintype S] [Fintype J]

private theorem finite_strict_cut (x : S → ℝ) (t : ℝ) :
    ∃ t' : ℝ, ∀ s, x s < t ↔ x s ≤ t' := by
  classical
  let below := Finset.univ.filter (fun s => x s < t)
  by_cases h : below.Nonempty
  · obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image below x h
    have hst : x s < t := (Finset.mem_filter.mp hs).2
    exact ⟨x s, fun i => ⟨fun hi => hmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩),
      fun hi => lt_of_le_of_lt hi hst⟩⟩
  · refine ⟨t - 1, fun i => ?_⟩
    have hx : ¬ x i < t := fun hi => h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    constructor
    · exact fun hi => (hx hi).elim
    · intro hi
      linarith

/-- Empirical accuracy is the proportion of correctly labelled observations. -/
noncomputable def empiricalAccuracy (label classifier : S → Bool) : ℝ :=
  (∑ s, (if classifier s = label s then 1 else 0 : ℝ)) / Fintype.card S

private theorem accuracy_le_one [Nonempty S] (label classifier : S → Bool) :
    empiricalAccuracy label classifier ≤ 1 := by
  have hcard : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  rw [empiricalAccuracy, div_le_iff₀ hcard, one_mul]
  calc
    _ ≤ ∑ _s : S, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split <;> norm_num)
    _ = _ := by simp

/-- An axis rule has a feature coordinate, a threshold, and a label orientation.
The unflipped positive label includes equality at the threshold. -/
noncomputable def axisRule (features : S → J → ℝ) (j : J) (t : ℝ)
    (flip : Bool) (s : S) : Bool :=
  if flip then decide (features s j < t) else decide (t ≤ features s j)

/-- A linear rule predicts the positive label when its affine score is nonnegative. -/
noncomputable def linearRule (features : S → J → ℝ) (w : J → ℝ)
    (bias : ℝ) (s : S) : Bool :=
  decide (0 ≤ (∑ j, w j * features s j) + bias)

private theorem threshold_on_axis_is_linear (features : S → J → ℝ)
    (j : J) (t : ℝ) (flip : Bool) :
    ∃ (w : J → ℝ) (bias : ℝ), axisRule features j t flip = linearRule features w bias := by
  classical
  have sum_single (r : ℝ) (s : S) :
      ∑ i : J, ((if i = j then r else 0)) * features s i = r * features s j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · simp
  cases flip with
  | false =>
    refine ⟨(fun i => if i = j then 1 else 0), -t, ?_⟩
    funext s
    simp only [axisRule, Bool.false_eq_true, ite_false, linearRule, sum_single, one_mul]
    exact decide_eq_decide.mpr (by rw [← sub_eq_add_neg, sub_nonneg])
  | true =>
    obtain ⟨t', ht⟩ := finite_strict_cut (fun s => features s j) t
    refine ⟨(fun i => if i = j then -1 else 0), t', ?_⟩
    funext s
    simp only [axisRule, ite_true, linearRule, sum_single, neg_one_mul]
    exact decide_eq_decide.mpr ((ht s).trans (by rw [add_comm, ← sub_eq_add_neg, sub_nonneg]))

/-- The generalized minimum accuracy is the supremum of empirical accuracy of
the axis-aligned classifiers, allowing either label orientation. -/
noncomputable def minAxisAccuracy (features : S → J → ℝ) (label : S → Bool) : ℝ :=
  sSup (Set.range fun q : J × ℝ × Bool =>
    empiricalAccuracy label (axisRule features q.1 q.2.1 q.2.2))

/-- Optimal empirical accuracy over all affine classifiers in the feature space. -/
noncomputable def optimumLinearAccuracy (features : S → J → ℝ) (label : S → Bool) : ℝ :=
  sSup (Set.range fun q : (J → ℝ) × ℝ =>
    empiricalAccuracy label (linearRule features q.1 q.2))

/-- Theorem 1 of the minimum-accuracy paper. On a nonempty finite dataset and
a nonempty finite feature space, the generalized minimum accuracy is a lower
bound on the optimal empirical accuracy of a linear classifier. -/
theorem min_axis_accuracy_le_optimum [Nonempty S] [Nonempty J]
    (features : S → J → ℝ) (label : S → Bool) :
    minAxisAccuracy features label ≤ optimumLinearAccuracy features label := by
  unfold minAxisAccuracy optimumLinearAccuracy
  apply csSup_le (Set.range_nonempty _)
  rintro score ⟨⟨j,t,flip⟩, rfl⟩
  obtain ⟨w, bias, heq⟩ := threshold_on_axis_is_linear features j t flip
  change empiricalAccuracy label (axisRule features j t flip) ≤ _
  rw [heq]
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro v ⟨q, rfl⟩
    exact accuracy_le_one _ _
  · exact ⟨(w,bias), rfl⟩


/-- The best empirical score on one coordinate, with either orientation. -/
noncomputable def coordinateAccuracy (features : S → J → ℝ) (label : S → Bool) (j : J) : ℝ :=
  sSup (Set.range fun params : ℝ × Bool =>
    empiricalAccuracy label (axisRule features j params.1 params.2))

omit [Fintype J] in
/-- The single-coordinate score is bounded by the full axis search. -/
theorem coordinate_accuracy_le_minimum [Nonempty S]
    (features : S → J → ℝ) (label : S → Bool) (j : J) :
    coordinateAccuracy features label j ≤ minAxisAccuracy features label := by
  unfold coordinateAccuracy minAxisAccuracy
  apply csSup_le (Set.range_nonempty _)
  rintro value ⟨⟨threshold, flip⟩, rfl⟩
  apply le_csSup
  · use 1
    rintro x ⟨params, rfl⟩
    exact accuracy_le_one _ _
  · exact ⟨(j, threshold, flip), rfl⟩

end QatlibQuantumMachineLearning.Papers.KernelAccuracy
