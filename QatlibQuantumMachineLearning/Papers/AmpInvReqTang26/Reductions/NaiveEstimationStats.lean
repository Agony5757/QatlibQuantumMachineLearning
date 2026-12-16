/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.OneShotChebyshev

@[expose] public section

/-!
# Square-root estimates from independent flag outcomes

The naive estimator in [TangWright2025], Section 1, samples a flag with
probability `a^2` and estimates the amplitude `a`. Its empirical flag
mean has variance at most `a^2 / N`. Taking the square root gives uniform
additive error on the amplitude scale, including the case `a = 0`.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces

/-- The real-valued indicator of a successful flag measurement. -/
def flagHitValue (hit : Bool) : ℝ := if hit then 1 else 0

/-- Estimate the amplitude by the square root of the empirical success frequency. -/
def naiveAmplitudeEstimate {N : ℕ} (record : Fin N → Bool) : ℝ :=
  Real.sqrt (FinDist.avg flagHitValue record)

/-- The real empirical frequency is nonnegative, including on the empty record. -/
private theorem avg_flag_hit_nonneg {N : ℕ} (record : Fin N → Bool) :
    0 ≤ FinDist.avg flagHitValue record := by
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  cases record i <;> simp [flagHitValue]

/-- The exact mean and variance of a binary flag with success mass `p`. -/
private theorem flag_moments (law : FinDist Bool) (p : ℝ)
    (ht : law.prob true = p) (hf : law.prob false = 1 - p) :
    law.expect flagHitValue = p ∧ law.variance flagHitValue = p * (1 - p) := by
  have hμ : law.expect flagHitValue = p := by
    simp [FinDist.expect, flagHitValue, ht]
  refine ⟨hμ, ?_⟩
  rw [FinDist.variance, hμ]
  simp [FinDist.expect, flagHitValue, ht, hf]
  ring

/-- A large error on the amplitude scale forces a proportional error on
the probability scale. This compares absolute deviations at the endpoints
as well as at interior empirical frequencies. -/
private theorem amplitude_error_implies_probability_error {N : ℕ}
    (record : Fin N → Bool) (a eps : ℝ) (ha : 0 ≤ a)
    (h : eps ≤ |naiveAmplitudeEstimate record - a|) :
    eps * a ≤ |FinDist.avg flagHitValue record - a ^ 2| := by
  let q := FinDist.avg flagHitValue record
  let b := naiveAmplitudeEstimate record
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq : b ^ 2 = q := Real.sq_sqrt (avg_flag_hit_nonneg record)
  have hfactor : q - a ^ 2 = (b - a) * (b + a) := by nlinarith
  change eps * a ≤ |q - a ^ 2|
  rw [hfactor, abs_mul, abs_of_nonneg (add_nonneg hb ha)]
  exact (mul_le_mul_of_nonneg_right h ha).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hb) (abs_nonneg _))

/-- The square root of the empirical flag frequency has probability at
most `1/(N*eps^2)` of an amplitude error at least `eps`, uniformly for
`0 ≤ a ≤ 1`. No lower bound on the unknown amplitude is needed. -/
theorem naive_amplitude_estimate_failure_mass {N : ℕ} (hN : 0 < N)
    (law : FinDist Bool) (a eps : ℝ) (ha : 0 ≤ a) (haOne : a ≤ 1) (he : 0 < eps)
    (ht : law.prob true = a ^ 2) (hf : law.prob false = 1 - a ^ 2) :
    eventMass (independent (fun _ : Fin N => law))
      (fun record => eps ≤ |naiveAmplitudeEstimate record - a|) ≤ 1 / ((N : ℝ) * eps ^ 2) := by
  let P := independent (fun _ : Fin N => law)
  let mean := FinDist.avg (L := N) flagHitValue
  obtain ⟨hμ, hv⟩ := flag_moments law (a ^ 2) ht hf
  have hMean : P.expect mean = a ^ 2 :=
    (FinDist.expect_avg law flagHitValue hN).trans hμ
  have hVar : P.variance mean = law.variance flagHitValue / (N : ℝ) := by
    change (∑ record : Fin N → Bool, law.probOf record *
      (FinDist.avg flagHitValue record - P.expect mean) ^ 2) = _
    rw [hMean, ← hμ]
    exact FinDist.expect_avg_sub_sq law flagHitValue hN
  have hVarAvg : P.variance mean = a ^ 2 * (1 - a ^ 2) / (N : ℝ) := by rw [hVar, hv]
  rcases eq_or_lt_of_le ha with hzero | hpos
  · have hzero' : a = 0 := hzero.symm
    have hc := chebyshev P mean (eps ^ 2) (sq_pos_of_pos he)
    rw [hMean, hVarAvg, hzero'] at hc
    have hc0 : eventMass P (fun ω => eps ^ 2 ≤ |mean ω|) ≤ 0 := by simpa using hc
    have hIncl : ∀ ω, eps ≤ |naiveAmplitudeEstimate ω - a| → eps ^ 2 ≤ |mean ω| := by
      intro ω hw
      have hb : 0 ≤ naiveAmplitudeEstimate ω := Real.sqrt_nonneg _
      have hroot : eps ≤ naiveAmplitudeEstimate ω := by simpa [hzero', abs_of_nonneg hb] using hw
      have hsq := pow_le_pow_left₀ he.le hroot 2
      have hsqRoot : naiveAmplitudeEstimate ω ^ 2 = mean ω :=
        Real.sq_sqrt (avg_flag_hit_nonneg ω)
      exact hsq.trans_eq (hsqRoot.trans (abs_of_nonneg (avg_flag_hit_nonneg ω)).symm)
    exact ((eventMass_mono P _ _ hIncl).trans hc0).trans (by positivity)
  · have hc := chebyshev P mean (eps * a) (mul_pos he hpos)
    rw [hMean, hVarAvg] at hc
    have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
    have haSq : a ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ha haOne 2
    have hvarLe : a ^ 2 * (1 - a ^ 2) ≤ a ^ 2 := by
      exact mul_le_of_le_one_right (sq_nonneg a) (by linarith [sq_nonneg a])
    calc
      _ ≤ eventMass P (fun ω => eps * a ≤ |mean ω - a ^ 2|) :=
        eventMass_mono P _ _ fun ω => amplitude_error_implies_probability_error ω a eps ha
      _ ≤ (a ^ 2 * (1 - a ^ 2) / (N : ℝ)) / (eps * a) ^ 2 := hc
      _ ≤ (a ^ 2 / (N : ℝ)) / (eps * a) ^ 2 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hvarLe hNreal.le) (sq_nonneg _)
      _ = 1 / ((N : ℝ) * eps ^ 2) := by
        field_simp

/-- The original strict additive error holds with probability at least
`0.99` when `N*eps^2 ≥ 100`. -/
theorem naive_amplitude_estimate_success_mass {N : ℕ} (hN : 0 < N)
    (law : FinDist Bool) (a eps : ℝ) (ha : 0 ≤ a) (haOne : a ≤ 1) (he : 0 < eps)
    (ht : law.prob true = a ^ 2) (hf : law.prob false = 1 - a ^ 2)
    (hBudget : 100 ≤ (N : ℝ) * eps ^ 2) :
    0.99 ≤ eventMass (independent (fun _ : Fin N => law))
      (fun record => |naiveAmplitudeEstimate record - a| < eps) := by
  let P := independent (fun _ : Fin N => law)
  let good : (Fin N → Bool) → Prop := fun record => |naiveAmplitudeEstimate record - a| < eps
  have hsum := eventMass_compl P good
  have ht := naive_amplitude_estimate_failure_mass hN law a eps ha haOne he ht hf
  have hfrac : 1 / ((N : ℝ) * eps ^ 2) ≤ 0.01 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hFail : eventMass P (fun record => ¬ good record) ≤ 0.01 := by
    simpa only [P, good, not_lt] using ht.trans hfrac
  change 0.99 ≤ eventMass P good
  linarith only [hsum, hFail]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
