/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

/-!
# Coordinate medians of the measured phase ratios

A coordinate order statistic implements the finite median in Proposition 2.3
of [Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2).
Repetitions are kept as distinct rows. The upper median is used when the
number of rows is even.
-/

set_option autoImplicit false

open MeasureTheory Finset

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

/-- The upper median of the real values in a nonempty finite row tuple. -/
def hkotRealMedian (k : Fin D) (f : Fin D → ℝ) : ℝ :=
  f (Tuple.sort f ⟨D / 2, by have hk := k.isLt; omega⟩)

/-- The sorted upper median lies below a threshold exactly when the threshold includes
more than the middle index many values, counted with multiplicity. -/
theorem hkot_real_median_le_iff (k : Fin D) (f : Fin D → ℝ) (a : ℝ) :
    hkotRealMedian k f ≤ a ↔ D / 2 < (univ.filter (fun i => f i ≤ a)).card := by
  classical
  let m : Fin D := ⟨D / 2, by have hk := k.isLt; omega⟩
  have hc : (univ.filter (fun i => (f ∘ Tuple.sort f) i ≤ a)).card =
      (univ.filter (fun i => f i ≤ a)).card :=
    Finset.card_equiv (Tuple.sort f) (by intro i; simp)
  change (f ∘ Tuple.sort f) m ≤ a ↔ m.val < _
  rw [← hc]
  exact (Tuple.lt_card_le_iff_apply_le_of_monotone (j := m) (Tuple.monotone_sort f)).symm

/-- The strict lower-threshold version of the median count identity. -/
theorem hkot_real_median_lt_iff (k : Fin D) (f : Fin D → ℝ) (a : ℝ) :
    hkotRealMedian k f < a ↔ D / 2 < (univ.filter (fun i => f i < a)).card := by
  classical
  let m : Fin D := ⟨D / 2, by have hk := k.isLt; omega⟩
  have hc : (univ.filter (fun i => (f ∘ Tuple.sort f) i < a)).card =
      (univ.filter (fun i => f i < a)).card :=
    Finset.card_equiv (Tuple.sort f) (by intro i; simp)
  change (f ∘ Tuple.sort f) m < a ↔ m.val < _
  rw [← hc]
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := m) (Tuple.monotone_sort f)).symm

/-- A closed interval containing strictly more than half the rows contains the median. -/
theorem hkot_real_median_in_interval (k : Fin D) (f : Fin D → ℝ) (G : Finset (Fin D))
    (hG : D < 2 * G.card) (lo hi : ℝ) (h : ∀ i ∈ G, lo ≤ f i ∧ f i ≤ hi) :
    lo ≤ hkotRealMedian k f ∧ hkotRealMedian k f ≤ hi := by
  classical
  constructor
  · by_contra! hlt
    let B := univ.filter (fun i => f i < lo)
    have hB : D / 2 < B.card := (hkot_real_median_lt_iff k f lo).mp hlt
    have hdis : Disjoint G B := Finset.disjoint_left.mpr (by
      intro i hiG hiB
      exact (not_lt_of_ge (h i hiG).1) (Finset.mem_filter.mp hiB).2)
    have hbound : G.card + B.card ≤ D := by
      rw [← Finset.card_union_of_disjoint hdis]
      exact (card_le_univ (G ∪ B)).trans (by simp)
    omega
  · apply (hkot_real_median_le_iff k f hi).mpr
    have hc : G.card ≤ (univ.filter (fun i => f i ≤ hi)).card :=
      card_le_card (fun i hmem => mem_filter.mpr ⟨mem_univ _, (h i hmem).2⟩)
    omega

/-- A coordinatewise uniform perturbation increases the upper median by at most the
same amount. -/
theorem hkot_real_median_le_add (k : Fin D) (f g : Fin D → ℝ) (c : ℝ)
    (h : ∀ i, f i ≤ g i + c) :
    hkotRealMedian k f ≤ hkotRealMedian k g + c := by
  classical
  apply (hkot_real_median_le_iff k f _).mpr
  refine ((hkot_real_median_le_iff k g _).mp le_rfl).trans_le (card_le_card ?_)
  intro i hi
  have hout := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, by linarith only [h i, hout]⟩

/-- The real median is continuous for the supremum norm on the finite row tuple. -/
theorem hkot_real_median_continuous (k : Fin D) : Continuous (hkotRealMedian k) := by
  apply (show LipschitzWith 1 (hkotRealMedian k) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, Real.norm_eq_abs]
  have h (i : Fin D) : |f i - g i| ≤ ‖f - g‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (f - g) i)
  have hfg := hkot_real_median_le_add k f g ‖f - g‖ (fun i => by
    linarith only [(abs_le.mp (h i)).2])
  have hgf := hkot_real_median_le_add k g f ‖f - g‖ (fun i => by
    linarith only [(abs_le.mp (h i)).1])
  exact abs_le.mpr ⟨by linarith only [hgf], by linarith only [hfg]⟩

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
