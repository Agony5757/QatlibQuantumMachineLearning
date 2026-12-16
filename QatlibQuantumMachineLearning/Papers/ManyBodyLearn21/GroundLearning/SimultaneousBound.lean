/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.HeterogeneousBlockMedian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite union and integer sample count for site subsets

[ManyBodyLearn21], Appendix A, Eqs. (A7) and (A13).
The nonempty subsets of at most the prescribed size are images of
fixed-length site words. The empty subsystem may be removed when its
error is exactly zero. A finite union then uses one uniform bound for
the individual subsystem events, with no independence across them.
The real threshold in Eq. (A7) supplies the appropriate upper bound
for any natural sample count at least that threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace Qatlib.Papers.ManyBodyLearn21.GroundLearning

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical

/-- The nonempty subsets of the site labels with size at most the prescribed budget. -/
def nonemptySiteSets (n r : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun s => s.Nonempty ∧ s.card ≤ r)

/-- Nonempty site sets of size at most r are images of r-tuples. Any unused slot
is filled with a member of the same site set. -/
theorem nonempty_site_sets_card_le (n r : ℕ) : (nonemptySiteSets n r).card ≤ n^r := by
  let images := (Finset.univ : Finset (Fin r → Fin n)).image (fun f => Finset.univ.image f)
  have hsub : nonemptySiteSets n r ⊆ images := by
    intro s hs
    have h := (Finset.mem_filter.mp hs).2
    obtain ⟨x, hx⟩ := h.1
    let e := Fintype.equivFin ↥s
    let f (i : Fin r) : Fin n := if hi : i.val < Fintype.card ↥s then
      (e.symm ⟨i.val, hi⟩).val else x
    apply Finset.mem_image.mpr
    refine ⟨f, Finset.mem_univ _, ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      unfold f
      split
      · exact (e.symm _).prop
      · exact hx
    · intro hy
      let i := e ⟨y, hy⟩
      have hi : i.val < r := i.isLt.trans_le (by simpa using h.2)
      refine ⟨⟨i.val, hi⟩, ?_⟩
      simpa only [f, dite_eq_left i.isLt, Fin.eta, e.symm_apply_apply] using
        (show (e.symm i).val = y from congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩))
  calc
    _ ≤ images.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin r → Fin n)).card := Finset.card_image_le
    _ = _ := by simp

/-- Remove the no-op empty subsystem before applying the union bound from Appendix A. -/
theorem site_family_failure_le {Ω : Type} [Fintype Ω] (p : FinDist Ω) (n r : ℕ)
    (error : Finset (Fin n) → Ω → ℝ) (ε b : ℝ) (hε : 0 < ε) (hb : 0 ≤ b)
    (hempty : ∀ ω, error ∅ ω = 0)
    (hsite : ∀ s ∈ nonemptySiteSets n r,
      (∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ error s ω), p.prob ω) ≤ b) :
    (∑ ω ∈ Finset.univ.filter (fun ω => ∃ s : Finset (Fin n), s.card ≤ r ∧ ε ≤ error s ω),
      p.prob ω) ≤ (n : ℝ)^r * b := by
  let S := nonemptySiteSets n r
  have same (ω : Ω) : (∃ s : Finset (Fin n), s.card ≤ r ∧ ε ≤ error s ω) ↔
      ∃ s : ↥S, ε ≤ error s.val ω := by
    constructor
    · rintro ⟨s, hsize, hfail⟩
      have hne : s.Nonempty := by
        by_contra! hn
        rw [hn, hempty] at hfail
        exact (not_le_of_gt hε) hfail
      exact ⟨⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hsize⟩⟩, hfail⟩
    · rintro ⟨s, hs⟩
      exact ⟨s.val, (Finset.mem_filter.mp s.prop).2.2, hs⟩
  simp_rw [same]
  calc
    _ ≤ ∑ s : ↥S, ∑ ω ∈ Finset.univ.filter (fun ω => ε ≤ error s.val ω), p.prob ω :=
      fintype_union_bound_mass p.prob p.nonneg (fun s : ↥S => fun ω => ε ≤ error s.val ω)
    _ ≤ ∑ _ : ↥S, b := Finset.sum_le_sum fun s _ => hsite s.val s.prop
    _ = (S.card : ℝ) * b := by simp
    _ ≤ (n : ℝ)^r * b :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nonempty_site_sets_card_le n r) hb

/-- The rounded number of samples in Eq. (A7) suffices for the exponential
quantity displayed in Eq. (A13b), for positive subsystem size. -/
theorem source_sample_count_controls_union (n r T : ℕ) (hn : 0 < n) (hr : 0 < r)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hT : (8/3 : ℝ) * 12^r *
      ((r : ℝ) * (Real.log n + Real.log 12) + Real.log (1/δ)) / ε^2 ≤ T) :
    (n : ℝ)^r * 2^(r+1) *
      Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^r))) ≤ δ := by
  let L : ℝ := (r : ℝ) * (Real.log n + Real.log 12) + Real.log (1/δ)
  have hk : L ≤ 3 * (T : ℝ) * ε^2 / (8 * 12^r) := by
    apply (le_div_iff₀ (by positivity)).2
    have hT' := (div_le_iff₀ (sq_pos_of_pos hε)).mp hT
    change (8/3 : ℝ) * 12^r * L ≤ _ at hT'
    nlinarith [mul_le_mul_of_nonneg_left hT' (show (0:ℝ) ≤ 3 by norm_num)]
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL : Real.exp L = ((n : ℝ) * 12)^r * (1/δ) := by
    dsimp only [L]
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_add, Real.exp_log hnR,
      Real.exp_log (by norm_num : (0:ℝ) < 12), Real.exp_log (one_div_pos.mpr hδ)]
  have hcoef : (2 : ℝ)^(r+1) ≤ 12^r := by
    rw [pow_succ]
    have h6 : (2:ℝ) ≤ 6^r := by
      calc
        _ ≤ (6:ℝ)^1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
    calc
      _ ≤ (2 : ℝ)^r * 6^r := mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  calc
    _ ≤ ((n : ℝ) * 12)^r * Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^r))) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef (by positivity)) (by positivity)
    _ ≤ ((n : ℝ) * 12)^r * Real.exp (-L) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hk)) (by positivity)
    _ = δ := by
      rw [Real.exp_neg, hL]
      field_simp [hδ.ne', hnR.ne']

end Qatlib.Papers.ManyBodyLearn21.GroundLearning
