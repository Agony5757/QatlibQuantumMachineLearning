/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordUpdate
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTFailureMoment
public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfaces

@[expose] public section

/-!
# Second moment of the final classical unitary estimate

For Algorithm 1 in
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
a finite record of coarse estimates determines the final matrix. This
module labels the first failed stage by testing the actual powered
residual against the coarse estimate at that stage. It derives the
final second moment under the stated per-stage failure masses.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Classical Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {D : ℕ}

/-- The early and late estimates on one record differ by at most the sum of the
physical update radii over the intervening stages. -/
theorem hkot_record_tail_radius (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ)
    (f k : ℕ) (hk : f ≤ k) :
    ‖(hkotRecordEstimate record k).val - (hkotRecordEstimate record f).val‖ ≤
      ∑ j ∈ Finset.Ico f k, Real.pi * (1 / 2 : ℝ) ^ j := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk]
    have htri := dist_triangle (hkotRecordEstimate record (k + 1)).val
      (hkotRecordEstimate record k).val (hkotRecordEstimate record f).val
    simp only [dist_eq_norm] at htri
    exact htri.trans ((add_le_add (hkot_record_step_radius record k) ih).trans_eq (add_comm _ _))

/-- The projective error on a record stays small after the first failed stage because
every subsequent estimate update has a bounded displacement. -/
theorem hkot_record_failure_error (hD : 0 < D) (Z : Matrix (Fin D) (Fin D) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (T f : ℕ) (hf : f ≤ T)
    (hprior : ∀ j < f, HKOTRecordGood Z record j) :
    projectiveOperatorError Z (hkotRecordEstimate record (T + 1)).val ≤
      7 * (1 / 2 : ℝ) ^ f := by
  cases f with
  | zero =>
    apply (projective_operator_error_le_iff _ _ _).2
    refine ⟨1, by simp, ?_⟩
    simp only [one_smul, pow_zero, mul_one]
    have hn := norm_sub_le Z (hkotRecordEstimate record (T + 1)).val
    have hz := l2_norm_unitary_le_one hZ
    have hV := l2_norm_unitary_le_one (hkotRecordEstimate record (T + 1)).property
    linarith only [hn, hz, hV]
  | succ f =>
    let j := f + 1
    let Vf := (hkotRecordEstimate record j).val
    let Vt := (hkotRecordEstimate record (T + 1)).val
    obtain ⟨φ, hφ, herr⟩ := (projective_operator_error_le_iff _ _ _).1
      (hkot_record_good_prefix hD Z hZ record j (by positivity) hprior)
    have htail : ‖Vt - Vf‖ ≤ ∑ i ∈ Finset.Ico j (T + 1), Real.pi * (1 / 2 : ℝ) ^ i :=
      hkot_record_tail_radius record j (T + 1) (by omega)
    apply (projective_operator_error_le_iff _ _ _).2
    refine ⟨φ, hφ, ?_⟩
    change ‖Z - φ • Vt‖ ≤ 7 * (1 / 2 : ℝ) ^ j
    have htri := dist_triangle Z (φ • Vf) (φ • Vt)
    simp only [dist_eq_norm, ← smul_sub, norm_smul, hφ, one_mul, norm_sub_rev Vf Vt] at htri
    exact htri.trans ((add_le_add herr htail).trans (hkot_failed_update_radius j T))

/-- The first stage whose coarse observation exceeds the prescribed projective error. -/
noncomputable def hkotFirstFailure (Z : Matrix (Fin D) (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (T : ℕ) : Option (Fin (T + 1)) := by
  classical
  let bad := Finset.univ.filter (fun j : Fin (T + 1) => ¬ HKOTRecordGood Z record j.val)
  exact if h : bad.Nonempty then some (bad.min' h) else none

/-- A record without a failure label passed every stage through T. -/
theorem hkot_no_failure_good (Z : Matrix (Fin D) (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (T : ℕ)
    (h : hkotFirstFailure Z record T = none) :
    ∀ j < T + 1, HKOTRecordGood Z record j := by
  classical
  intro j hj
  by_contra hbad
  have hnonempty : (Finset.univ.filter
      (fun j : Fin (T + 1) => ¬ HKOTRecordGood Z record j.val)).Nonempty :=
    ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩⟩
  simp [hkotFirstFailure, hnonempty] at h

/-- A first failure both certifies failure at its own stage and certifies success
of the preceding record. -/
theorem hkot_first_failure_good_prefix (Z : Matrix (Fin D) (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (T : ℕ) (j : Fin (T + 1))
    (h : hkotFirstFailure Z record T = some j) :
    (¬ HKOTRecordGood Z record j.val) ∧ ∀ i < j.val, HKOTRecordGood Z record i := by
  classical
  let bad := Finset.univ.filter (fun j : Fin (T + 1) => ¬ HKOTRecordGood Z record j.val)
  by_cases hn : bad.Nonempty
  · have heq : bad.min' hn = j := by simpa [hkotFirstFailure, bad, hn] using h
    have hm : j ∈ bad := heq ▸ Finset.min'_mem bad hn
    refine ⟨(Finset.mem_filter.mp hm).2, ?_⟩
    intro i hi
    by_contra hiBad
    let i' : Fin (T + 1) := ⟨i, by omega⟩
    have hiMem : i' ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiBad⟩
    have hl := Finset.min'_le bad i' hiMem
    rw [heq] at hl
    exact (not_le_of_gt hi) (show j.val ≤ i from hl)
  · simp [hkotFirstFailure, bad, hn] at h

/-- For any law of finite records of the actual update, the source confidence schedule
bounds the expected squared projective operator error of the final matrix. -/
theorem hkot_actual_record_second_moment {R : Type*} [Fintype R] [DecidableEq R]
    (hD : 0 < D) (Z : Matrix (Fin D) (Fin D) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (p : FinDist R) (record : R → ℕ → Matrix.unitaryGroup (Fin D) ℂ)
    (T : ℕ) (η eps : ℝ) (hη : 0 ≤ η) (hprecision : (1 / 2 : ℝ) ^ T ≤ eps)
    (hconfidence : ∀ j : Fin (T + 1),
      eventMass p (fun x => ¬ HKOTRecordGood Z (record x) j.val) ≤ η / (8 * 8 ^ (T - j.val))) :
    p.expect (fun x => (projectiveOperatorError Z (hkotRecordEstimate (record x) (T + 1)).val) ^ 2) ≤
      (1 + 32 * η) * eps ^ 2 := by
  classical
  let first (x : R) := hkotFirstFailure Z (record x) T
  let err (x : R) := projectiveOperatorError Z (hkotRecordEstimate (record x) (T + 1)).val
  have herr (x : R) : 0 ≤ err x := by
    obtain ⟨_, _, h⟩ := projective_operator_error_attained Z (hkotRecordEstimate (record x) (T + 1)).val
    rw [show err x = _ from h.symm]
    exact norm_nonneg _
  have hall (x : R) (hx : first x = none) : err x ≤ eps := by
    have hp := hkot_record_good_prefix hD Z hZ (record x) (T + 1) (by positivity)
      (hkot_no_failure_good Z (record x) T hx)
    have hdyadic : (1 / 16 : ℝ) * (1 / 2) ^ (T + 1) ≤ (1 / 2) ^ T := by
      rw [pow_succ]
      nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) T]
    exact hp.trans (hdyadic.trans hprecision)
  have hfail (x : R) (j : Fin (T + 1)) (hx : first x = some j) :
      err x ≤ 7 * (1 / 2 : ℝ) ^ j.val :=
    hkot_record_failure_error hD Z hZ (record x) T j.val (Nat.le_of_lt_succ j.isLt)
      (hkot_first_failure_good_prefix Z (record x) T j hx).2
  have hmass (j : Fin (T + 1)) : eventMass p (fun x => first x = some j) ≤
      η / (8 * 8 ^ (T - j.val)) := by
    refine (eventMass_mono _ _ _ ?_).trans (hconfidence j)
    exact fun x h => (hkot_first_failure_good_prefix Z (record x) T j h).1
  exact hkot_moment_precision T η eps _ hη hprecision
    (hkot_first_failure_second_moment p T first err η eps hη herr hall hfail hmass)

end Qatlib.Papers.AmpInvReqTang26.Reductions
