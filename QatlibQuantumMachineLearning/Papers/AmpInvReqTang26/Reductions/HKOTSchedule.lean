/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The dyadic precision and confidence schedule

Algorithm 1 in
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
uses powers of two and a confidence budget decreasing with the number of
remaining stages. The integer choices below meet both requirements and
retain the linear stage weights in the ordinary forward query ledger.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- For error in (0,1), the first dyadic scale below the error has inverse scale
less than twice the inverse error. -/
theorem hkot_dyadic_stage (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ T : ℕ, 0 < T ∧ (1 / 2 : ℝ) ^ T ≤ ε ∧ (2 : ℝ) ^ (T + 1) ≤ 4 / ε := by
  classical
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hex : ∃ T : ℕ, (1 / 2 : ℝ) ^ T ≤ ε := by
    have eventually := hlim.eventually (gt_mem_nhds hε)
    obtain ⟨T, hT⟩ := eventually.exists
    exact ⟨T, hT.le⟩
  let T := Nat.find hex
  have hT : (1 / 2 : ℝ) ^ T ≤ ε := Nat.find_spec hex
  have hpos : 0 < T := by
    by_contra! h
    have hz : T = 0 := by omega
    rw [hz, pow_zero] at hT
    exact (not_le_of_gt hε1) hT
  refine ⟨T, hpos, hT, ?_⟩
  have hprev : ε < (1 / 2 : ℝ) ^ (T - 1) :=
    lt_of_not_ge (Nat.find_min hex (by change T - 1 < T; omega))
  rw [div_pow, one_pow] at hprev
  have h := (lt_div_iff₀ (show 0 < (2 : ℝ) ^ (T - 1) by positivity)).mp hprev
  apply (le_div_iff₀ hε).2
  have heq : (2 : ℝ) ^ (T + 1) = 4 * (2 : ℝ) ^ (T - 1) := by
    rw [show T + 1 = (T - 1) + 2 by omega, pow_add]
    ring
  rw [heq]
  nlinarith only [h]

/-- A linear number of repetitions in the stage weight gives the source geometric
confidence budget. The same integer weight is charged in the query ledger. -/
theorem hkot_stage_confidence_count (η : ℝ) (hη : 0 < η) (m T j : ℕ)
    (hlog : -Real.log η ≤ (m : ℝ)) :
    Real.exp (-((140000 * (T - j + 1 + m) : ℕ) : ℝ) / 20000) ≤
      η / (8 * 8 ^ (T - j)) := by
  have htarget : 0 < η / (8 * (8 : ℝ) ^ (T - j)) := by positivity
  calc
    _ ≤ Real.exp (Real.log (η / (8 * 8 ^ (T - j)))) := by
      apply Real.exp_le_exp.mpr
      rw [Real.log_div hη.ne' (by positivity), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
      push_cast
      have h8 : Real.log 8 ≤ 7 := by
        simpa only [show (8 : ℝ) - 1 = 7 by norm_num] using
          Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)
      have hmul := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (T - j))
      linarith only [h8, hmul, hlog, (show 0 ≤ (m : ℝ) from Nat.cast_nonneg m)]
    _ = _ := Real.exp_log htarget

end Qatlib.Papers.AmpInvReqTang26.Reductions
