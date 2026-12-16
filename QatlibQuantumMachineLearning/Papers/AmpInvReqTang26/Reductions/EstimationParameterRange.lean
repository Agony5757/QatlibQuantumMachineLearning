/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ForwardSubstitution
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Error and dimension ranges of the forward estimation lower bound

The proof of Theorem 1.5 in [TangWright2025] uses small positive error and
sufficiently large dimension. For the strict additive guarantee in
Problem 1.1, amplitude-zero and amplitude-one preparations force at
least one query through error one half, including that endpoint. This
extends the asymptotic lower bound across bounded dimensions and
positive errors up to one half. Above one half the constant midpoint is
a valid estimate with zero queries.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel

section ZeroQueries

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [Fintype A] [DecidableEq A] in
/-- A basis permutation prepares its designated basis vector with amplitude
one or zero according to the good predicate. -/
private theorem permutation_preparation_amplitude (σ : I → I) (start : I) (good : I → Bool) :
    preparationAmplitude start good (permMatrix σ) = if good (σ start) then 1 else 0 := by
  unfold preparationAmplitude preparationGoodMass
  rw [Finset.sum_eq_single (σ start)]
  · cases good (σ start) <;> simp [permMatrix]
  · intro i _ hi
    simp [permMatrix, hi]
  · simp

/-- Two unitary preparations with amplitudes zero and one have disjoint
correct-output events at strict additive error at most one half. A
zero-query output cannot give each of the two events mass at least 0.99. -/
theorem not_solves_estimation_zero (Alg : PreparationAlgorithm I A) (eps : ℝ)
    (heps : eps ≤ 1 / 2) (hstart : Alg.goodData Alg.start = true)
    (bad : I) (hbad : Alg.goodData bad = false) : ¬ SolvesEstimation Alg 0 eps := by
  intro hsolve
  let swap := Equiv.swap Alg.start bad
  let X := permMatrix swap
  let Y : Matrix I I ℂ := permMatrix id
  have hs : Function.Involutive (swap : I → I) := fun i => swap.symm_apply_apply i
  have hX : Xᴴ * X = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (permMatrix_unitary hs)
  have hY : Yᴴ * Y = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (permMatrix_unitary (show Function.Involutive (@id I) from fun _ => rfl))
  have ham0 : preparationAmplitude Alg.start Alg.goodData X = 0 := by
    simpa [X, swap, hbad] using permutation_preparation_amplitude swap Alg.start Alg.goodData
  have ham1 : preparationAmplitude Alg.start Alg.goodData Y = 1 := by
    simpa [Y, hstart] using permutation_preparation_amplitude id Alg.start Alg.goodData
  let weight (y : I × A) := ‖(Alg.step 0 *ᵥ Alg.init) y‖ ^ 2
  let E0 (y : I × A) : Prop := |Alg.value y - 0| < eps
  let E1 (y : I × A) : Prop := |Alg.value y - 1| < eps
  have h0 := hsolve X hX
  have h1 := hsolve Y hY
  rw [ham0] at h0
  rw [ham1] at h1
  change 0.99 ≤ ∑ y, if E0 y then weight y else 0 at h0
  change 0.99 ≤ ∑ y, if E1 y then weight y else 0 at h1
  have hn : (∑ y, weight y) = 1 := preparationRun_normalized Alg X hX 0
  have hsum : (∑ y, if E0 y then weight y else 0) + (∑ y, if E1 y then weight y else 0) ≤ 1 := by
    conv_rhs => rw [← hn]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases hE0 : E0 y
    · have hE1 : ¬ E1 y := by
        intro hh
        exact (by
          linarith [(abs_lt.mp (show |Alg.value y - 0| < eps from hE0)).2,
            (abs_lt.mp (show |Alg.value y - 1| < eps from hh)).1] : False)
      simp [hE0, hE1]
    · by_cases hE1 : E1 y
      · simp [hE0, hE1]
      · simpa only [hE0, hE1, ite_false, zero_add] using sq_nonneg ‖(Alg.step 0 *ᵥ Alg.init) y‖
  linarith

omit [Fintype A] [DecidableEq A] in
/-- If the allowed error exceeds one half, the midpoint is a valid
zero-query estimate for every unitary in Problem 1.1. -/
theorem exists_zero_query_midpoint_estimator (start : I) (good : I → Bool) (eps : ℝ)
    (heps : 1 / 2 < eps) :
    ∃ Alg : PreparationAlgorithm I (Fin 1),
      Alg.start = start ∧ Alg.goodData = good ∧ SolvesEstimation Alg 0 eps := by
  let Alg : PreparationAlgorithm I (Fin 1) := {
    start := start
    goodData := good
    init := Qatlib.Foundations.PureStateMath.Ket (start, 0)
    hinit := normalized_ket (start, 0)
    step := fun _ => 1
    hstep := by simp
    value := fun _ => 1 / 2 }
  refine ⟨Alg, rfl, rfl, ?_⟩
  intro X hX
  obtain ⟨ha0, ha1⟩ := preparationAmplitude_bounds start good X hX
  have herr : |(1 / 2 : ℝ) - preparationAmplitude start good X| < eps :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  change 0.99 ≤ ∑ y, if |(1 / 2 : ℝ) - preparationAmplitude start good X| < eps
    then ‖preparationRun Alg X 0 y‖ ^ 2 else 0
  rw [show (∑ y, if |(1 / 2 : ℝ) - preparationAmplitude start good X| < eps
    then ‖preparationRun Alg X 0 y‖ ^ 2 else 0) = 1 by
      simp only [herr, ite_true, preparationRun_normalized Alg X hX 0]]
  norm_num

end ZeroQueries

/-- **Theorem 1.5** of [TangWright2025] for every even oracle dimension at
least two and every positive strict additive error through one half. The
bound uses the asymptotic theorem where available and the unit query
lower bound in the complementary bounded regimes. -/
theorem forward_estimation_lower_bound_at_most_half :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)) (hd : 0 < d),
        0 < eps → eps ≤ 1 / 2 →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesEstimation Alg n eps →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) := by
  obtain ⟨k, C, hk, _, hFixed⟩ := theorem1_5_forward_estimation
  let M : ℝ := max (8 * C) 1600
  have hM : 0 < M := (show (0 : ℝ) < 1600 by norm_num).trans_le (le_max_right _ _)
  refine ⟨min k (1 / M), lt_min hk (by positivity), ?_⟩
  intro d anc eps n Alg hd he hhalf hstart hgood hSolve
  by_cases hHard : eps < 0.025 ∧ 8 * C < ((2 * d : ℕ) : ℝ)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hFixed d anc eps n Alg hd he hHard.1 hHard.2 hstart hgood hSolve)
  have hStart : Alg.goodData Alg.start = true := by simp [hstart, hgood, hd]
  let bad : Fin (2 * d) := ⟨d, by omega⟩
  have hBad : Alg.goodData bad = false := by simp [hgood, bad]
  have hn : 1 ≤ n := by
    by_contra h
    have hz : n = 0 := by omega
    exact not_solves_estimation_zero Alg eps hhalf hStart bad hBad (hz ▸ hSolve)
  have hMin : min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ M := by
    rcases le_or_gt ((2 * d : ℕ) : ℝ) (8 * C) with hsmall | hlarge
    · exact (min_le_left _ _).trans (hsmall.trans (le_max_left _ _))
    · have he' : 0.025 ≤ eps := le_of_not_gt fun hlt => hHard ⟨hlt, hlarge⟩
      have hInv : 1 / eps ^ 2 ≤ 1 / (0.025 : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) he' 2)
      have hInv' : 1 / eps ^ 2 ≤ 1600 := by
        convert hInv using 1
        norm_num
      exact (min_le_right _ _).trans (hInv'.trans (le_max_right _ _))
  calc
    _ ≤ (1 / M) * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hMin (by positivity)
    _ = 1 := by field_simp
    _ ≤ (n : ℝ) := by exact_mod_cast hn

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
