/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.TranscriptConcentration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Adaptive likelihood with a single hidden ensemble parameter

[PurifyLearn24], Appendix C.1 draws the state once and uses it throughout
the transcript. Averaging the complete tape laws bounds total variation
by reference-weighted quadratic variation. The local second moment is
averaged over the original ensemble at each node, while the history
weights remain those of the reference experiment.
-/

set_option autoImplicit false

open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {Θ : Type*} [MeasurableSpace Θ] {Y : Type*} [Fintype Y]
variable (μ : Measure Θ) [IsProbabilityMeasure μ]

/-- Measurable probability masses are integrable for every probability measure. -/
theorem ensemble_prob_integrable (P : Θ → FinDist Y)
    (hP : ∀ y, Measurable (fun θ => (P θ).prob y)) (y : Y) :
    Integrable (fun θ => (P θ).prob y) μ := by
  apply (integrable_const (1 : ℝ)).mono' (hP y).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun θ => ?_
  rw [Real.norm_of_nonneg ((P θ).nonneg y), ← (P θ).sum_one]
  exact Finset.single_le_sum (fun x _ => (P θ).nonneg x) (Finset.mem_univ _)

/-- The marginal law of a finite outcome after drawing a hidden parameter
from a probability space. -/
noncomputable def meanFiniteLaw (P : Θ → FinDist Y)
    (hP : ∀ y, Measurable (fun θ => (P θ).prob y)) : FinDist Y := by
  refine ⟨fun y => ∫ θ, (P θ).prob y ∂μ, fun y => integral_nonneg (fun θ => (P θ).nonneg y), ?_⟩
  rw [← integral_finsetSum _ (fun y _ => ensemble_prob_integrable μ P hP y)]
  simp only [FinDist.sum_one, integral_const, probReal_univ, one_smul]

variable [DecidableEq Y]

private theorem mean_tv_bound (P : Θ → FinDist Y)
    (hP : ∀ y, Measurable (fun θ => (P θ).prob y)) (q : FinDist Y) :
    tvDist (meanFiniteLaw μ P hP) q ≤ ∫ θ, tvDist (P θ) q ∂μ := by
  unfold tvDist
  change (1 / 2) * ∑ y, |(∫ θ, (P θ).prob y ∂μ) - q.prob y| ≤ _
  have hi (y : Y) : Integrable (fun θ => |(P θ).prob y - q.prob y|) μ :=
    ((ensemble_prob_integrable μ P hP y).sub (integrable_const _)).abs
  have he : (∫ θ, ∑ y, |(P θ).prob y - q.prob y| ∂μ) =
      ∑ y, ∫ θ, |(P θ).prob y - q.prob y| ∂μ :=
    integral_finsetSum Finset.univ (fun y _ => hi y)
  rw [integral_const_mul, he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine Finset.sum_le_sum fun y _ => ?_
  have hd : (∫ θ, (P θ).prob y - q.prob y ∂μ) = (∫ θ, (P θ).prob y ∂μ) - q.prob y := by
    rw [integral_sub (ensemble_prob_integrable μ P hP y) (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
  rw [← hd]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (μ := μ) (fun θ => (P θ).prob y - q.prob y))

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
/-- Measurable conditional masses give measurable complete tape masses. -/
theorem adaptive_measurable (P : Θ → List X → FinDist X)
    (hP : ∀ u x, Measurable (fun θ => (P θ u).prob x)) (n : ℕ) (u : List X)
    (z : MeasureTape X n) :
    Measurable (fun θ => (adaptiveLaw (P θ) n u).prob z) := by
  induction n generalizing u with
  | zero =>
    change Measurable (fun _ : Θ => (1 : ℝ))
    exact measurable_const
  | succ n ih =>
    obtain ⟨x, z⟩ := z
    change Measurable (fun θ => (P θ u).prob x * (adaptiveLaw (P θ) n (x :: u)).prob z)
    exact (hP u x).mul (ih (x :: u) z)

/-- The full outcome law when the same hidden parameter controls all
conditional measurements and is averaged out after the final round. -/
noncomputable def ensembleTape (P : Θ → List X → FinDist X)
    (hP : ∀ u x, Measurable (fun θ => (P θ u).prob x)) (n : ℕ) (u : List X) :
    FinDist (MeasureTape X n) :=
  meanFiniteLaw μ (fun θ => adaptiveLaw (P θ) n u) (adaptive_measurable P hP n u)

private def expectedVariation (q : List X → FinDist X) (f : List X → X → ℝ)
    (n : ℕ) (u : List X) : ℝ :=
  ∑ z, adaptiveMass q n u z * tapeVariation f n u z

omit [DecidableEq X] in
private theorem expected_succ (q : List X → FinDist X) (f : List X → X → ℝ)
    (n : ℕ) (u : List X) :
    expectedVariation q f (n + 1) u =
      ∑ x, (q u).prob x * ((f u x) ^ 2 + expectedVariation q f n (x :: u)) := by
  unfold expectedVariation
  change (∑ z : X × MeasureTape X n, (q u).prob z.1 * adaptiveMass q n (z.1 :: u) z.2 *
    (f u z.1 ^ 2 + tapeVariation f n (z.1 :: u) z.2)) = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he (x : X) : (∑ z : MeasureTape X n, (q u).prob x * adaptiveMass q n (x :: u) z *
      (f u x ^ 2 + tapeVariation f n (x :: u) z)) =
    (q u).prob x * ((∑ z : MeasureTape X n, adaptiveMass q n (x :: u) z) * f u x ^ 2 +
      ∑ z : MeasureTape X n, adaptiveMass q n (x :: u) z * tapeVariation f n (x :: u) z) := by
    simp only [mul_assoc, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  rw [he, adaptive_sum, one_mul]

/-- A local ensemble-averaged bound at each node bounds variation on
the full reference tape. In particular the hidden parameter is never
conditioned on the candidate transcript. -/
theorem ensemble_tv_local (P : Θ → List X → FinDist X) (q : List X → FinDist X)
    (hP : ∀ u x, Measurable (fun θ => (P θ u).prob x))
    (hz : ∀ θ u x, (q u).prob x = 0 → (P θ u).prob x = 0)
    (hi : ∀ u x, Integrable (fun θ => (centeredRatio (P θ) q u x) ^ 2) μ)
    (B : ℝ) (hB : ∀ u, (∫ θ, ∑ x, (q u).prob x * (centeredRatio (P θ) q u x) ^ 2 ∂μ) ≤ B)
    (n : ℕ) (u : List X) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    tvDist (ensembleTape μ P hP n u) (adaptiveLaw q n u) ≤
      (1 / ε ^ 2 + 1 / ε) * ((n : ℝ) * B) + (1 - Real.exp (-3 * ε)) := by
  let f (θ : Θ) := centeredRatio (P θ) q
  let V (n : ℕ) (u : List X) (θ : Θ) := expectedVariation q (f θ) n u
  have hV (n : ℕ) (u : List X) : Integrable (V n u) μ := by
    induction n generalizing u with
    | zero =>
      have he : V 0 u = fun _ => 0 := by funext θ; simp [V, expectedVariation, tapeVariation]
      rw [he]
      exact integrable_const _
    | succ n ih =>
      have he : V (n + 1) u = fun θ => ∑ x, (q u).prob x *
          (f θ u x ^ 2 + V n (x :: u) θ) := funext fun θ => expected_succ q (f θ) n u
      rw [he]
      exact integrable_finsetSum _ fun x _ => ((hi u x).add (ih (x :: u))).const_mul _
  have hbound (n : ℕ) (u : List X) : (∫ θ, V n u θ ∂μ) ≤ (n : ℝ) * B := by
    induction n generalizing u with
    | zero => simp [V, expectedVariation, tapeVariation]
    | succ n ih =>
      have hlocal : (∫ θ, ∑ x, (q u).prob x * f θ u x ^ 2 ∂μ) ≤ B := hB u
      have he (θ : Θ) : V (n + 1) u θ =
          (∑ x, (q u).prob x * f θ u x ^ 2) + ∑ x, (q u).prob x * V n (x :: u) θ := by
        rw [show V (n + 1) u θ = _ from expected_succ q (f θ) n u]
        simp only [mul_add, Finset.sum_add_distrib, V]
      simp_rw [he]
      rw [integral_add (integrable_finsetSum _ (fun x _ => (hi u x).const_mul _))
        (integrable_finsetSum _ (fun x _ => (hV n (x :: u)).const_mul _)),
        integral_finsetSum _ (fun x _ => (hV n (x :: u)).const_mul _)]
      simp_rw [integral_const_mul]
      calc
        _ ≤ B + ∑ x, (q u).prob x * ((n : ℝ) * B) :=
          add_le_add hlocal (Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (ih (x :: u)) ((q u).nonneg x))
        _ = _ := by rw [← Finset.sum_mul, (q u).sum_one, one_mul]; push_cast; ring
  let a : ℝ := 1 / ε ^ 2 + 1 / ε
  let b : ℝ := 1 - Real.exp (-3 * ε)
  have ha : 0 ≤ a := by positivity
  let Q := adaptiveLaw q n u
  let F (θ : Θ) := adaptiveLaw (P θ) n u
  have hF := adaptive_measurable P hP n u
  have hFt : Integrable (fun θ => tvDist (F θ) Q) μ := by
    unfold tvDist
    exact (integrable_finsetSum _ fun z _ =>
      ((ensemble_prob_integrable μ F hF z).sub (integrable_const _)).abs).const_mul _
  have hV' : Integrable (fun θ => a * V n u θ + b) μ :=
    ((hV n u).const_mul a).add (integrable_const b)
  calc
    _ ≤ ∫ θ, tvDist (F θ) Q ∂μ := mean_tv_bound μ F hF Q
    _ ≤ ∫ θ, a * V n u θ + b ∂μ := integral_mono hFt hV' fun θ =>
      adaptive_tv_from_variation (P θ) q (hz θ) n u hε hε₁
    _ = a * (∫ θ, V n u θ ∂μ) + b := by
      rw [integral_add ((hV n u).const_mul a) (integrable_const b), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hbound n u) ha) le_rfl

end Qatlib.Papers.PurifyLearn24.MainResults
