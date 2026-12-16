/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTAdaptiveLaw

@[expose] public section

/-!
# Confidence of the final adaptive estimate

Theorem 3.3(a) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
sums the geometric failure allowances. A final estimation error above
the requested tolerance requires that some actual stage failed.
The finite adaptive law therefore inherits the stated confidence
without deriving it indirectly from the second moment.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- Over a finite family of failure events the event mass of any failure is bounded
by the sum of their separate masses. -/
private theorem eventMass_union_finite {J R : Type*} [Fintype J] [Fintype R]
    (p : FinDist R) (E : J → R → Prop) [hEach : ∀ j, DecidablePred (E j)]
    [hAny : DecidablePred (fun x => ∃ j, E j x)] :
    @eventMass R _ p (fun x => ∃ j, E j x) hAny ≤
      ∑ j, @eventMass R _ p (E j) (hEach j) := by
  simp only [eventMass, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∃ j, E j x
  · obtain ⟨j, hj⟩ := hx
    rw [ite_eq_left (show ∃ j, E j x from ⟨j, hj⟩)]
    have h := Finset.single_le_sum
      (f := fun j : J => if E j x then p.prob x else 0)
      (by intro k _; split_ifs; exacts [p.nonneg x, le_rfl]) (Finset.mem_univ j)
    simpa only [ite_eq_left hj] using h
  · rw [ite_eq_right hx]
    exact Finset.sum_nonneg (fun j _ => by split_ifs; exacts [p.nonneg x, le_rfl])

/-- The geometric stage allowances sum to at most the original confidence parameter. -/
theorem hkot_confidence_sum (T : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    (∑ j : Fin (T + 1), η / (8 * 8 ^ (T - j.val))) ≤ η := by
  have hseries (n : ℕ) : (∑ j ∈ Finset.range n, (1 / 8 : ℝ) ^ j) ≤ 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_zero, pow_succ, ← Finset.sum_mul]
      linarith only [ih]
  rw [Fin.sum_univ_eq_sum_range (fun j => η / (8 * 8 ^ (T - j))) (T + 1)]
  have hreflect := Finset.sum_range_reflect (fun j => η / (8 * 8 ^ j)) (T + 1)
  simp only [Nat.add_sub_cancel] at hreflect
  rw [hreflect]
  have hdiv (j : ℕ) : η / (8 * 8 ^ j) = (η / 8) * (1 / 8 : ℝ) ^ j := by
    rw [div_pow, one_pow]
    ring
  simp_rw [hdiv, ← Finset.mul_sum]
  calc
    _ ≤ (η / 8) * 2 := mul_le_mul_of_nonneg_left (hseries (T + 1)) (by positivity)
    _ ≤ _ := by linarith only [hη]

/-- The actual final estimate over the adaptive law meets projective error ε with
probability at least 1−η, under the stated raw experiment and stage budgets. -/
theorem hkot_adaptive_success {D : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (N : ℕ → ℕ) (hN : ∀ j, 0 < N j) (hD : 0 < D)
    (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (base : ℕ → Matrix.unitaryGroup (Fin D) ℂ → FinDist A)
    (estimate : ℕ → A → Matrix.unitaryGroup (Fin D) ℂ)
    (T : ℕ) (η ε : ℝ) (hη : 0 ≤ η) (hprecision : (1 / 2 : ℝ) ^ T ≤ ε)
    (hbase : ∀ j target, (51 / 100 : ℝ) ≤ eventMass (base j target)
      (fun x => projectiveOperatorError target.val (estimate j x).val ≤ 1 / 600))
    (hbudget : ∀ j ≤ T, Real.exp (-(N j : ℝ) / 20000) ≤ η / (8 * 8 ^ (T - j))) :
    1 - η ≤ eventMass (hkotAdaptiveLaw N hN Z base estimate (T + 1)) (fun h =>
      projectiveOperatorError Z.val
        (hkotRecordEstimate (hkotHistoryReadout N hN estimate (T + 1) h) (T + 1)).val ≤ ε) := by
  let law := hkotAdaptiveLaw N hN Z base estimate (T + 1)
  let record := hkotHistoryReadout N hN estimate (T + 1)
  let good (x : HKOTHistory A N (T + 1)) : Prop :=
    projectiveOperatorError Z.val (hkotRecordEstimate (record x) (T + 1)).val ≤ ε
  let failed (j : Fin (T + 1)) (x : HKOTHistory A N (T + 1)) : Prop :=
    ¬ HKOTRecordGood Z.val (record x) j.val
  have hbad (x : HKOTHistory A N (T + 1)) (h : ¬ good x) :
      ∃ j, failed j x := by
    by_contra! hnone
    have hprefix := hkot_record_good_prefix hD Z.val Z.property (record x) (T + 1)
      (by positivity) (fun k hk => by simpa [failed] using hnone ⟨k, hk⟩)
    have hrate : (1 / 16 : ℝ) * (1 / 2) ^ (T + 1) ≤ (1 / 2) ^ T := by
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) T]
    exact h (hprefix.trans (hrate.trans hprecision))
  have hfailMass : eventMass law (fun x => ¬ good x) ≤ η := calc
    _ ≤ eventMass law (fun x => ∃ j, failed j x) := eventMass_mono _ _ _ hbad
    _ ≤ ∑ j, eventMass law (failed j) := eventMass_union_finite law failed
    _ ≤ ∑ j : Fin (T + 1), η / (8 * 8 ^ (T - j.val)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (hkot_adaptive_stage_failure N hN Z base estimate hbase j.val (T + 1) j.isLt).trans
        (hbudget j.val (Nat.le_of_lt_succ j.isLt))
    _ ≤ _ := hkot_confidence_sum T η hη
  have hsum : eventMass law good + eventMass law (fun x => ¬ good x) = 1 := by
    simp only [eventMass, Finset.sum_filter, ← Finset.sum_add_distrib, ← law.sum_one]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : good x <;> simp [hx]
  change 1 - η ≤ eventMass law good
  linarith only [hfailMass, hsum]

end Qatlib.Papers.AmpInvReqTang26.Reductions
