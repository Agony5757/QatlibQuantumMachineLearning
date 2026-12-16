/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.LeafLikelihood
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adaptive likelihood on complete finite measurement tapes

For [PurifyLearn24], Appendix C.1, each new measurement can use all
previous outcomes. The reference-weighted sum of centered local scores
has mean zero and second moment equal to the sum of local squared
scores. This identity keeps the expectation under the reference
transcript law throughout the computation.
-/

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- A tape with exactly `n` consecutive outcomes at one fixed branching type. -/
def MeasureTape (X : Type) : ℕ → Type
  | 0 => PUnit
  | n + 1 => X × MeasureTape X n

instance {X : Type} [Fintype X] (n : ℕ) : Fintype (MeasureTape X n) := by
  induction n with
  | zero => change Fintype PUnit; infer_instance
  | succ n ih =>
    letI := ih
    change Fintype (X × MeasureTape X n)
    infer_instance

instance {X : Type} [DecidableEq X] (n : ℕ) : DecidableEq (MeasureTape X n) := by
  induction n with
  | zero => change DecidableEq PUnit; infer_instance
  | succ n ih =>
    letI := ih
    change DecidableEq (X × MeasureTape X n)
    infer_instance

variable {X : Type} [Fintype X]

/-- Reference probability of a suffix, with the measurement selected using
the current observed history. The history stores its newest outcome first. -/
def adaptiveMass (q : List X → FinDist X) : (n : ℕ) → List X → MeasureTape X n → ℝ
  | 0, _, _ => 1
  | n + 1, u, (x, xs) => (q u).prob x * adaptiveMass q n (x :: u) xs

/-- Every adaptive tape has nonnegative mass. -/
theorem adaptive_nonneg (q : List X → FinDist X) (n : ℕ) (u : List X)
    (xs : MeasureTape X n) : 0 ≤ adaptiveMass q n u xs := by
  induction n generalizing u with
  | zero => norm_num [adaptiveMass]
  | succ n ih =>
    obtain ⟨x, xs⟩ := xs
    exact mul_nonneg ((q u).nonneg x) (ih (x :: u) xs)

/-- Successive normalization of the conditional laws normalizes the complete tape. -/
theorem adaptive_sum (q : List X → FinDist X) (n : ℕ) (u : List X) :
    (∑ xs : MeasureTape X n, adaptiveMass q n u xs) = 1 := by
  induction n generalizing u with
  | zero => simp [MeasureTape, adaptiveMass]
  | succ n ih =>
    change (∑ xs : X × MeasureTape X n, (q u).prob xs.1 * adaptiveMass q n (xs.1 :: u) xs.2) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ih, mul_one, FinDist.sum_one]

/-- The complete finite transcript law from a given starting history. -/
def adaptiveLaw (q : List X → FinDist X) (n : ℕ) (u : List X) : FinDist (MeasureTape X n) :=
  ⟨adaptiveMass q n u, adaptive_nonneg q n u, adaptive_sum q n u⟩

/-- Local centered scores, accumulated along the reference tape. -/
def tapeIncrement (f : List X → X → ℝ) : (n : ℕ) → List X → MeasureTape X n → ℝ
  | 0, _, _ => 0
  | n + 1, u, (x, xs) => f u x + tapeIncrement f n (x :: u) xs

/-- The sum of squared local centered scores on one adaptive tape. -/
def tapeVariation (f : List X → X → ℝ) : (n : ℕ) → List X → MeasureTape X n → ℝ
  | 0, _, _ => 0
  | n + 1, u, (x, xs) => f u x ^ 2 + tapeVariation f n (x :: u) xs

omit [Fintype X] in
/-- The square sum on a tape is nonnegative. -/
theorem tape_variation_nonneg (f : List X → X → ℝ) (n : ℕ) (u : List X) (xs : MeasureTape X n) :
    0 ≤ tapeVariation f n u xs := by
  induction n generalizing u with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨x, xs⟩ := xs
    exact add_nonneg (sq_nonneg _) (ih (x :: u) xs)

/-- A succession of reference-centered local scores remains centered
over the complete transcript even when the measurements are adaptive. -/
theorem adaptive_increment_center (q : List X → FinDist X) (f : List X → X → ℝ)
    (hf : ∀ u, ∑ x, (q u).prob x * f u x = 0) (n : ℕ) (u : List X) :
    (∑ xs : MeasureTape X n, adaptiveMass q n u xs * tapeIncrement f n u xs) = 0 := by
  induction n generalizing u with
  | zero => simp [tapeIncrement]
  | succ n ih =>
    change (∑ xs : X × MeasureTape X n, (q u).prob xs.1 * adaptiveMass q n (xs.1 :: u) xs.2 *
      (f u xs.1 + tapeIncrement f n (xs.1 :: u) xs.2)) = 0
    rw [Fintype.sum_prod_type]
    have hx (x : X) :
        (∑ xs : MeasureTape X n, (q u).prob x * adaptiveMass q n (x :: u) xs *
          (f u x + tapeIncrement f n (x :: u) xs)) = (q u).prob x * f u x := by
      let p := (q u).prob x
      let w := adaptiveMass q n (x :: u)
      let S := tapeIncrement f n (x :: u)
      change (∑ xs, p * w xs * (f u x + S xs)) = _
      calc
        _ = p * ((∑ xs, w xs) * f u x + ∑ xs, w xs * S xs) := by
          simp only [mul_assoc, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = _ := by
          rw [show ∑ xs, w xs * S xs = 0 from ih (x :: u),
            show ∑ xs, w xs = 1 from adaptive_sum q n (x :: u), one_mul, add_zero]
    exact (Finset.sum_congr rfl fun x _ => hx x).trans (hf u)

/-- The transcript's reference-weighted squared increment equals its
reference-weighted accumulated quadratic variation. This equality
uses exact centering at every branch and requires no independence of
the outcome distributions across measurement rounds. -/
theorem adaptive_increment_second (q : List X → FinDist X) (f : List X → X → ℝ)
    (hf : ∀ u, ∑ x, (q u).prob x * f u x = 0) (n : ℕ) (u : List X) :
    (∑ xs : MeasureTape X n, adaptiveMass q n u xs * (tapeIncrement f n u xs) ^ 2) =
      ∑ xs : MeasureTape X n, adaptiveMass q n u xs * tapeVariation f n u xs := by
  induction n generalizing u with
  | zero => simp [tapeIncrement, tapeVariation]
  | succ n ih =>
    change (∑ xs : X × MeasureTape X n, (q u).prob xs.1 * adaptiveMass q n (xs.1 :: u) xs.2 *
      (f u xs.1 + tapeIncrement f n (xs.1 :: u) xs.2) ^ 2) =
        ∑ xs : X × MeasureTape X n, (q u).prob xs.1 * adaptiveMass q n (xs.1 :: u) xs.2 *
          (f u xs.1 ^ 2 + tapeVariation f n (xs.1 :: u) xs.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    let a := f u x
    let p := (q u).prob x
    let w := adaptiveMass q n (x :: u)
    let S := tapeIncrement f n (x :: u)
    let V := tapeVariation f n (x :: u)
    change (∑ xs : MeasureTape X n, p * w xs * (a + S xs) ^ 2) =
      ∑ xs : MeasureTape X n, p * w xs * (a ^ 2 + V xs)
    have hpoly (xs : MeasureTape X n) :
        p * w xs * (a + S xs) ^ 2 =
          p * w xs * (a ^ 2 + S xs ^ 2) + (2 * p * a) * (w xs * S xs) := by ring
    have hc : (∑ xs, w xs * S xs) = 0 := adaptive_increment_center q f hf n (x :: u)
    calc
      _ = (∑ xs, p * w xs * (a ^ 2 + S xs ^ 2)) + (2 * p * a) * (∑ xs, w xs * S xs) := by
        simp only [hpoly, Finset.sum_add_distrib, Finset.mul_sum]
      _ = p * ((∑ xs, w xs) * a ^ 2 + ∑ xs, w xs * S xs ^ 2) := by
        rw [hc, mul_zero, add_zero]
        simp only [mul_assoc, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      _ = p * ((∑ xs, w xs) * a ^ 2 + ∑ xs, w xs * V xs) := by
        rw [show (∑ xs, w xs * S xs ^ 2) = ∑ xs, w xs * V xs from ih (x :: u)]
      _ = _ := by
        simp only [mul_assoc, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

/-- The expected quadratic variation is at most the number of rounds
times a uniform bound on the local reference second moment. -/
theorem adaptive_variation_le (q : List X → FinDist X) (f : List X → X → ℝ)
    (B : ℝ) (hB : ∀ u, ∑ x, (q u).prob x * (f u x) ^ 2 ≤ B) (n : ℕ) (u : List X) :
    (∑ xs : MeasureTape X n, adaptiveMass q n u xs * tapeVariation f n u xs) ≤ (n : ℝ) * B := by
  induction n generalizing u with
  | zero => simp [tapeVariation]
  | succ n ih =>
    change (∑ xs : X × MeasureTape X n, (q u).prob xs.1 * adaptiveMass q n (xs.1 :: u) xs.2 *
      (f u xs.1 ^ 2 + tapeVariation f n (xs.1 :: u) xs.2)) ≤ ((n + 1 : ℕ) : ℝ) * B
    rw [Fintype.sum_prod_type]
    have he (x : X) :
        (∑ xs : MeasureTape X n, (q u).prob x * adaptiveMass q n (x :: u) xs *
          (f u x ^ 2 + tapeVariation f n (x :: u) xs)) =
            (q u).prob x * (f u x ^ 2 + ∑ xs, adaptiveMass q n (x :: u) xs *
              tapeVariation f n (x :: u) xs) := by
      calc
        _ = (q u).prob x * ((∑ xs, adaptiveMass q n (x :: u) xs) * f u x ^ 2 +
            ∑ xs, adaptiveMass q n (x :: u) xs * tapeVariation f n (x :: u) xs) := by
          simp only [mul_assoc, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
        _ = _ := by rw [adaptive_sum, one_mul]
    simp only [he]
    calc
      _ ≤ ∑ x, ((q u).prob x * (f u x ^ 2 + (n : ℝ) * B)) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl (ih (x :: u)))
          ((q u).nonneg x)
      _ = (∑ x, (q u).prob x * f u x ^ 2) + (n : ℝ) * B := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (q u).sum_one, one_mul]
      _ ≤ B + (n : ℝ) * B := add_le_add (hB u) le_rfl
      _ = _ := by push_cast; ring

end Qatlib.Papers.PurifyLearn24.MainResults
