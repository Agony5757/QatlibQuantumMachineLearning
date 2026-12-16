/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-!
# Measurable minimization over a compact metric space

This selection applies to the unit-sphere maximization and the
nearest-unitary rounding in the HKOT column learner. It makes a
measurable tie choice even when the optimum has multiple witnesses.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Topology Filter Metric

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

set_option maxHeartbeats 800000 in
/-- A jointly continuous loss admits a Borel minimizing selection on a nonempty compact
metric decision space. Ties are resolved using nested closed balls with shrinking radii. -/
theorem hkot_exists_measurable_minimizer (f : X → Y → ℝ) (hf : Continuous (Function.uncurry f)) :
    ∃ pick : X → Y, Measurable pick ∧ ∀ x y, f x (pick x) ≤ f x y := by
  classical
  let rad (n : ℕ) := (1 / 2 : ℝ) ^ n
  have hrad (n : ℕ) : 0 < rad n := by dsimp only [rad]; positivity
  have hradLim : Tendsto rad atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let c := TopologicalSpace.denseSeq Y
  have hc : DenseRange c := TopologicalSpace.denseRange_denseSeq Y
  let K : List ℕ → Set Y := List.rec Set.univ
    (fun i l Kl => Kl ∩ closedBall (c i) (rad l.length))
  have hK : ∀ l, IsCompact (K l) := by
    intro l
    induction l with
    | nil => exact isCompact_univ
    | cons i l ih => exact ih.inter_right isClosed_closedBall
  let m (x : X) := sInf (f x '' (Set.univ : Set Y))
  have hm : Continuous m := isCompact_univ.continuous_sInf hf
  have hfₓ (x : X) : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
  have hmin (x : X) (y : Y) : m x ≤ f x y :=
    csInf_le ((isCompact_univ.image (hfₓ x)).bddBelow) (mem_image_of_mem _ trivial)
  let opt (l : List ℕ) (x : X) := ∃ y ∈ K l, f x y = m x
  have opt₀ (x : X) : opt [] x := by
    obtain ⟨y, _, hy⟩ := ((isCompact_univ.image (hfₓ x)).sInf_mem
      (Set.univ_nonempty.image (f x)))
    exact ⟨y, trivial, hy⟩
  have hopt (l : List ℕ) : MeasurableSet {x | opt l x} := by
    by_cases hl : (K l).Nonempty
    · let mK (x : X) := sInf (f x '' K l)
      have hmk : Continuous mK := (hK l).continuous_sInf hf
      have heq : {x | opt l x} = {x | mK x = m x} := by
        ext x
        constructor
        · rintro ⟨y, hy, he⟩
          change mK x = m x
          apply le_antisymm
          · rw [← he]
            exact csInf_le ((hK l).image (hfₓ x)).bddBelow (mem_image_of_mem _ hy)
          · apply le_csInf (hl.image _)
            rintro _ ⟨z, hz, rfl⟩
            exact hmin x z
        · intro hx
          obtain ⟨y, hy, he⟩ := ((hK l).image (hfₓ x)).sInf_mem (hl.image _)
          exact ⟨y, hy, he.trans hx⟩
      rw [heq]
      exact measurableSet_eq_fun hmk.measurable hm.measurable
    · have heq : {x | opt l x} = (∅ : Set X) := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro _ ⟨y, hy, _⟩
        exact hl ⟨y, hy⟩
      rw [heq]
      exact MeasurableSet.empty
  have hchild (l : List ℕ) (x : X) (hx : opt l x) : ∃ i, opt (i :: l) x := by
    obtain ⟨y, hy, he⟩ := hx
    obtain ⟨i, hi⟩ := hc.exists_dist_lt y (hrad l.length)
    exact ⟨i, y, ⟨hy, hi.le⟩, he⟩
  let P (l : List ℕ) (x : X) (i : ℕ) :=
    opt (i :: l) x ∨ ((¬ ∃ j, opt (j :: l) x) ∧ i = 0)
  have hP (l : List ℕ) (x : X) : ∃ i, P l x i := by
    rcases Classical.em (∃ i : ℕ, opt (i :: l) x) with h | h
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, Or.inl hi⟩
    · exact ⟨0, Or.inr ⟨h, rfl⟩⟩
  let : ∀ (l : List ℕ) (x : X), DecidablePred (P l x) :=
    fun l x i => Classical.propDecidable (P l x i)
  let next (l : List ℕ) (x : X) := Nat.find (hP l x)
  have hconst (p : Prop) : MeasurableSet {x : X | p} := by
    by_cases hp : p <;> simp [hp]
  have hnext (l : List ℕ) : Measurable (next l) := by
    apply measurable_find (hP l)
    intro i
    have hex : MeasurableSet {x | ∃ j, opt (j :: l) x} := by
      have heq : {x | ∃ j, opt (j :: l) x} = ⋃ j : ℕ, {x | opt (j :: l) x} := by
        ext x
        simp
      rw [heq]
      exact MeasurableSet.iUnion fun j => hopt (j :: l)
    have hp : {x | P l x i} =
        {x | opt (i :: l) x} ∪ ({x | ∃ j, opt (j :: l) x}ᶜ ∩ {x : X | i = 0}) := by
      ext x
      rfl
    rw [hp]
    exact (hopt (i :: l)).union (hex.compl.inter (hconst (i = 0)))
  let hist (n : ℕ) (x : X) : List ℕ :=
    Nat.rec [] (fun _ l => next l x :: l) n
  have hh (n : ℕ) (x : X) : opt (hist n x) x := by
    induction n with
    | zero => exact opt₀ x
    | succ n ih =>
      have h := Nat.find_spec (hP (hist n x) x)
      exact h.resolve_right (fun hbad => hbad.1 (hchild _ _ ih))
  have hlen (n : ℕ) (x : X) : (hist n x).length = n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (hist n x).length + 1 = n + 1
      rw [ih]
  have hhist (n : ℕ) (l : List ℕ) : MeasurableSet {x | hist n x = l} := by
    induction n generalizing l with
    | zero =>
      change MeasurableSet {x : X | [] = l}
      exact hconst _
    | succ n ih =>
      cases l with
      | nil =>
        have he : {x | hist (n + 1) x = []} = (∅ : Set X) := by
          ext x
          simp [hist]
        rw [he]
        exact MeasurableSet.empty
      | cons i l =>
        have he : {x | hist (n + 1) x = i :: l} =
            {x | hist n x = l} ∩ {x | next l x = i} := by
          ext x
          change (next (hist n x) x :: hist n x) = i :: l ↔ _
          simp only [List.cons.injEq, mem_inter_iff, mem_ofPred_eq]
          constructor
          · rintro ⟨hi, hl⟩
            exact ⟨hl, hl ▸ hi⟩
          · rintro ⟨hl, hi⟩
            exact ⟨hl ▸ hi, hl⟩
        rw [he]
        exact (ih l).inter ((hnext l) (measurableSet_singleton i))
  let v (n : ℕ) (x : X) := c (next (hist n x) x)
  have hv (n : ℕ) : Measurable (v n) := by
    let : MeasurableSpace (List ℕ) := ⊤
    let : MeasurableSingletonClass (List ℕ) := ⟨fun _ => trivial⟩
    have h : Measurable (hist (n + 1)) := measurable_to_countable' (hhist (n + 1))
    exact (measurable_of_countable (fun l : List ℕ => c (l.headD 0))).comp h
  have hsub (x : X) : Antitone (fun n => K (hist n x)) :=
    antitone_nat_of_succ_le (fun n => Set.inter_subset_left)
  have hball (n : ℕ) (x : X) : K (hist (n + 1) x) ⊆ closedBall (v n x) (rad n) := by
    change K (hist n x) ∩ closedBall (v n x) (rad (hist n x).length) ⊆ _
    rw [hlen]
    exact Set.inter_subset_right
  have hvDist (x : X) (n m : ℕ) : dist (v n x) (v m x) ≤ rad n + rad m := by
    obtain ⟨y, hy, _⟩ := hh (max n m + 1) x
    have hy₁ := hball n x (hsub x (Nat.add_le_add_right (le_max_left n m) 1) hy)
    have hy₂ := hball m x (hsub x (Nat.add_le_add_right (le_max_right n m) 1) hy)
    have hn : dist y (v n x) ≤ rad n := Metric.mem_closedBall.mp hy₁
    rw [dist_comm y] at hn
    exact (dist_triangle _ y _).trans (add_le_add hn (Metric.mem_closedBall.mp hy₂))
  have hCauchy (x : X) : CauchySeq (fun n => v n x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 hradLim).2 _ (half_pos hε))
    exact ⟨N, fun m hm n hn =>
      (hvDist x m n).trans_lt (by linarith only [hN m hm, hN n hn])⟩
  choose pick hlim using fun x => cauchySeq_tendsto_of_complete (hCauchy x)
  refine ⟨pick, measurable_of_tendsto_metrizable hv (tendsto_pi_nhds.mpr hlim), ?_⟩
  intro x y
  choose a ha hval using fun n => hh (n + 1) x
  have haLim : Tendsto a atTop (𝓝 (pick x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [(tendsto_order.1 hradLim).2 _ (half_pos hε),
      Metric.tendsto_nhds.mp (hlim x) _ (half_pos hε)] with n hr he
    have hn : dist (a n) (v n x) ≤ rad n := hball n x (ha n)
    exact (dist_triangle _ (v n x) _).trans_lt (by linarith only [hn, hr, he])
  have hcst : Tendsto (fun n => f x (a n)) atTop (𝓝 (m x)) := by
    simpa only [hval] using tendsto_const_nhds
  have hlim' : Tendsto (fun n => f x (a n)) atTop (𝓝 (f x (pick x))) :=
    (hfₓ x).continuousAt.tendsto.comp haLim
  exact (tendsto_nhds_unique hlim' hcst).le.trans (hmin x y)

end Qatlib.Papers.AmpInvReqTang26.Reductions
