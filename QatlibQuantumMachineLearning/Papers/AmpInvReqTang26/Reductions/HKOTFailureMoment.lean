/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Second moment of the first failed tomography stage

[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v1),
Theorem 3.3 and Equation (63), control squared final error by the first
stage where base tomography fails. The estimate below starts with the
last successful estimate, immediately before the first failed update.
It combines the stated confidence schedule with a bound on the effect
of all remaining updates, including the failed one.
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- After the first failed update at stage j, a radius of (1/16)·2⁻ʲ
and updates of size at most π·2⁻ᵏ for k≥j give final error at most 7·2⁻ʲ. -/
theorem hkot_failed_update_radius (j T : ℕ) :
    (1 / 16 : ℝ) * (1 / 2) ^ j + ∑ k ∈ Finset.Ico j (T + 1),
      Real.pi * (1 / 2 : ℝ) ^ k ≤ 7 * (1 / 2 : ℝ) ^ j := by
  have hsum (n : ℕ) :
      (∑ k ∈ Finset.Ico j (j + n), (1 / 2 : ℝ) ^ k)
        = 2 * (1 / 2 : ℝ) ^ j - 2 * (1 / 2 : ℝ) ^ (j + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show j + (n + 1) = j + n + 1 from rfl,
        Finset.sum_Ico_succ_top (Nat.le_add_right j n), ih, pow_succ]
      ring
  have htail : (∑ k ∈ Finset.Ico j (T + 1), (1 / 2 : ℝ) ^ k) ≤ 2 * (1 / 2 : ℝ) ^ j := by
    by_cases h : j ≤ T + 1
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le h
      rw [hn, hsum]
      exact sub_le_self _ (by positivity)
    · rw [Finset.Ico_eq_empty_of_le (by omega)]
      simp
  rw [← Finset.mul_sum]
  have hp := mul_le_mul_of_nonneg_left htail Real.pi_pos.le
  have hpi : Real.pi ≤ 7 / 2 - 1 / 32 := by linarith [Real.pi_lt_d2]
  have hp' := mul_le_mul_of_nonneg_right hpi (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j)
  linarith only [hp, hp']

/-- The confidence schedule compensates the squared error on earlier first-failure stages. -/
theorem hkot_failure_weight (T : ℕ) (η : ℝ) (hη : 0 ≤ η) :
    (∑ j : Fin (T + 1), (η / (8 * 8 ^ (T - (j : ℕ)))) * (7 * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2)
      ≤ (49 / 4 : ℝ) * η / 4 ^ T := by
  have hgeom (n : ℕ) : (∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j) =
      2 - 2 * (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  have hhalves : (∑ j : Fin (T + 1), (1 / 2 : ℝ) ^ (T - (j : ℕ))) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (T - j)) (T + 1)]
    have heq := Finset.sum_range_reflect (fun j => (1 / 2 : ℝ) ^ j) (T + 1)
    simp only [Nat.add_sub_cancel] at heq
    rw [heq, hgeom]
    exact sub_le_self _ (by positivity)
  have hterm (j : Fin (T + 1)) :
      (η / (8 * 8 ^ (T - (j : ℕ)))) * (7 * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 =
        (49 * η / (8 * 4 ^ T)) * (1 / 2 : ℝ) ^ (T - (j : ℕ)) := by
    have hj : (j : ℕ) ≤ T := Nat.le_of_lt_succ j.isLt
    have hpow : (4 : ℝ) ^ T = 4 ^ (j : ℕ) * 4 ^ (T - (j : ℕ)) := by
      conv_lhs => rw [← Nat.add_sub_of_le hj, pow_add]
    have h4 (k : ℕ) : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      norm_num
    have h8 (k : ℕ) : (8 : ℝ) ^ k = 4 ^ k * 2 ^ k := by
      rw [← mul_pow]
      norm_num
    simp only [hpow, h8 (T - (j : ℕ)), h4 (j : ℕ), mul_pow, div_pow, one_pow]
    field_simp; ring
  simp only [hterm, ← Finset.mul_sum]
  have hcoeff : 0 ≤ 49 * η / (8 * (4 : ℝ) ^ T) := by positivity
  calc
    _ ≤ (49 * η / (8 * (4 : ℝ) ^ T)) * 2 := mul_le_mul_of_nonneg_left hhalves hcoeff
    _ = _ := by ring

/-- A finite record may carry the first failed stage or record success of every stage.
The confidence and error on those events imply the required order of squared final error. -/
theorem hkot_first_failure_second_moment {R : Type*} [Fintype R] [DecidableEq R]
    (p : FinDist R) (T : ℕ) (first : R → Option (Fin (T + 1))) (error : R → ℝ)
    (η eps : ℝ) (hη : 0 ≤ η) (herr : ∀ x, 0 ≤ error x)
    (hgood : ∀ x, first x = none → error x ≤ eps)
    (hfail : ∀ x j, first x = some j → error x ≤ 7 * (1 / 2 : ℝ) ^ (j : ℕ))
    (hconfidence : ∀ j : Fin (T + 1),
      eventMass p (fun x => first x = some j) ≤ η / (8 * 8 ^ (T - (j : ℕ)))) :
    p.expect (fun x => error x ^ 2) ≤ eps ^ 2 + (49 / 4 : ℝ) * η / 4 ^ T := by
  let penalty (x : R) (j : Fin (T + 1)) : ℝ :=
    if first x = some j then (7 * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 else 0
  have hpoint (x : R) : error x ^ 2 ≤ eps ^ 2 + ∑ j, penalty x j := by
    cases hx : first x with
    | none =>
      have he := pow_le_pow_left₀ (herr x) (hgood x hx) 2
      simpa [penalty, hx] using he
    | some j =>
      have he := pow_le_pow_left₀ (herr x) (hfail x j hx) 2
      have hterm : (7 * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 ≤ ∑ k, penalty x k := by
        rw [← show penalty x j = (7 * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 by simp [penalty, hx]]
        exact Finset.single_le_sum (fun k _ => by
          by_cases hk : first x = some k <;> simp [penalty, hk]) (Finset.mem_univ j)
      linarith only [he, hterm, sq_nonneg eps]
  have hgroup :
      (∑ x, p.prob x * (eps ^ 2 + ∑ j, penalty x j)) =
        eps ^ 2 + ∑ j : Fin (T + 1), eventMass p (fun x => first x = some j) *
          (7 * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one, one_mul,
      Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [eventMass, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : first x = some j <;> simp [penalty, hx]
  unfold FinDist.expect
  calc
    _ ≤ ∑ x, p.prob x * (eps ^ 2 + ∑ j, penalty x j) :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (p.nonneg x))
    _ = _ := hgroup
    _ ≤ eps ^ 2 + ∑ j : Fin (T + 1), (η / (8 * 8 ^ (T - (j : ℕ)))) *
        (7 * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 :=
      add_le_add (le_refl _) (Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (hconfidence j) (sq_nonneg _)))
    _ ≤ _ := add_le_add (le_refl _) (hkot_failure_weight T η hη)

/-- Choosing a final stage with 2⁻ᵀ≤ε gives the constant in Theorem 3.3(b). -/
theorem hkot_moment_precision (T : ℕ) (η eps moment : ℝ) (hη : 0 ≤ η)
    (hprecision : (1 / 2 : ℝ) ^ T ≤ eps)
    (hmoment : moment ≤ eps ^ 2 + (49 / 4 : ℝ) * η / 4 ^ T) :
    moment ≤ (1 + 32 * η) * eps ^ 2 := by
  have hpow : ((1 / 2 : ℝ) ^ T) ^ 2 = 1 / 4 ^ T := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num,
      div_pow, one_pow]
  have hsquare := pow_le_pow_left₀ (by positivity) hprecision 2
  rw [hpow] at hsquare
  have hscaled := mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ (49 / 4 : ℝ) * η by positivity)
  have hcoeff : (49 / 4 : ℝ) * η ≤ 32 * η :=
    mul_le_mul_of_nonneg_right (by norm_num) hη
  have hscaled' := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg eps)
  calc
    moment ≤ eps ^ 2 + (49 / 4 : ℝ) * η / 4 ^ T := hmoment
    _ ≤ eps ^ 2 + (49 / 4 : ℝ) * η * eps ^ 2 := by
      rw [div_eq_mul_one_div ((49 / 4 : ℝ) * η)]
      exact add_le_add (le_refl _) hscaled
    _ ≤ _ := by linarith only [hscaled']

end Qatlib.Papers.AmpInvReqTang26.Reductions
