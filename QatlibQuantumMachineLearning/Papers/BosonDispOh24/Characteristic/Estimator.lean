/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Foundations.Probability.Distributions.ProbabilityCore.Concentration.ComplexHoeffding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Sampling error of the deconvolved characteristic function

[BosonDispOh24], Supplement S2.A, Eqs. (S43)–(S47), averages unit phases
computed from independent Bell outcomes at a fixed query and rescales by a
positive gain. The bound below is valid for any probability space, including
continuous outcomes, and any positive confidence parameter below one. The
optical identification of the scaled expectation with the channel's
characteristic function is the separate Fourier identity of Eq. (5).
-/

public section

namespace Qatlib.Papers.BosonDispOh24

open MeasureTheory ProbabilityTheory Qatlib.Foundations.ProbabilityCore

/-- Sample bound for independent unit-disk observations with a common mean,
after multiplication by the deconvolution gain of a fixed frequency. -/
theorem deconvolved_sample_bound {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    (x : Fin n → Ω → ℂ) (hm : ∀ i, Measurable (x i)) (hi : iIndepFun x μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, ‖x i ω‖ ≤ 1) (mean : ℂ) (he : ∀ i, ∫ ω, x i ω ∂μ = mean)
    (gain ε δ : ℝ) (hg : 0 < gain) (hε : 0 < ε) (hδ : 0 < δ)
    (hbudget : 8 * gain ^ 2 / ε ^ 2 * Real.log (4 / δ) ≤ n) :
    μ.real {ω | ε ≤ ‖((gain / n : ℝ) : ℂ) * (∑ i, x i ω) - (gain : ℂ) * mean‖} ≤ δ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hgain : 0 < gain / n := div_pos hg hn'
  let t := (n : ℝ) * ε / gain
  have tail := complex_centered_sum_tail x hm hi hb t (by dsimp [t]; positivity)
  have hsub : {ω | ε ≤ ‖((gain / n : ℝ) : ℂ) * (∑ i, x i ω) - (gain : ℂ) * mean‖} ⊆
      {ω | t ≤ ‖∑ i, (x i ω - ∫ v, x i v ∂μ)‖} := by
    intro ω hω
    have hfac : ((gain / n : ℝ) : ℂ) * (∑ i, x i ω - ∑ _ : Fin n, mean) =
        ((gain / n : ℝ) : ℂ) * (∑ i, x i ω) - (gain : ℂ) * mean := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      push_cast
      field_simp [hnc]
    have hh : ε ≤ (gain/n) * ‖(∑ i, x i ω) - ∑ _ : Fin n, mean‖ := by
      simpa only [Set.mem_ofPred_eq, ← hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hgain] using hω
    simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib, he]
    dsimp [t]
    apply (div_le_iff₀ hg).mpr
    have := mul_le_mul_of_nonneg_left hh hn'.le
    calc
      _ ≤ _ := this
      _ = _ := by field_simp
  have hx : -(t ^ 2) / (8 * n) ≤ -Real.log (4/δ) := by
    dsimp [t]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8*n)]
    have hb' : 8 * gain^2 * Real.log (4/δ) ≤ n * ε^2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hbudget
      exact hbudget
    have := mul_le_mul_of_nonneg_left hb' hn'.le
    field_simp
    nlinarith
  have hl : Real.exp (-Real.log (4/δ)) = δ/4 := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
  calc
    _ ≤ _ := (measureReal_mono hsub).trans tail
    _ ≤ 4 * Real.exp (-Real.log (4/δ)) := by gcongr
    _ = _ := by rw [hl]; ring

end Qatlib.Papers.BosonDispOh24
