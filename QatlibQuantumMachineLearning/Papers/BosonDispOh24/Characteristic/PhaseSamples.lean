/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMachineLearning.Papers.BosonDispOh24.Characteristic.Estimator
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Fourier phases of multimode Bell outcomes

[BosonDispOh24], Eq. (5), postprocesses each complex outcome vector at a
fixed query frequency. The estimator is unbiased for the scaled Fourier
moment of the outcome law, and its deviation is controlled by Eq. (S47).
The channel-to-outcome Fourier identity is the optical input to this step.
-/

@[expose] public section

namespace Qatlib.Papers.BosonDispOh24

open MeasureTheory ProbabilityTheory

/-- The Fourier phase of a complex Bell outcome at a query frequency, written
as the exponential of twice the imaginary part of their Hermitian pairing. -/
noncomputable def bellPhase {d : ℕ} (β z : Fin d → ℂ) : ℂ :=
  Complex.exp ((2 * (∑ i, (star (z i) * β i).im) : ℝ) * Complex.I)

/-- This phase uses exactly the antisymmetric pairing in Eq. (5). -/
theorem bell_phase_eq {d : ℕ} (β z : Fin d → ℂ) :
    bellPhase β z = Complex.exp (∑ i, (star (z i) * β i - star (β i) * z i)) := by
  unfold bellPhase
  congr 1
  apply Complex.ext
  · simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, RCLike.star_def,
      mul_comm]
  · simp [Complex.mul_re, Complex.mul_im, Complex.im_sum, RCLike.star_def,
      Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

/-- One phase observation has norm one for every outcome and frequency. -/
theorem norm_bell_phase {d : ℕ} (β z : Fin d → ℂ) : ‖bellPhase β z‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Fourier phase postprocessing is measurable, including for continuous outcomes. -/
theorem measurable_bell_phase {d : ℕ} (β : Fin d → ℂ) : Measurable (bellPhase β) := by
  unfold bellPhase
  fun_prop

/-- At one post-acquisition query, the scaled empirical Fourier estimate of
the outcome law has expectation equal to its scaled Fourier moment. -/
theorem bell_estimator_unbiased {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    (z : Fin n → Ω → Fin d → ℂ) (hz : ∀ i, Measurable (z i))
    (β : Fin d → ℂ) (gain : ℝ) (moment : ℂ)
    (he : ∀ i, ∫ ω, bellPhase β (z i ω) ∂μ = moment) :
    ∫ ω, ((gain / n : ℝ) : ℂ) * ∑ i, bellPhase β (z i ω) ∂μ = (gain : ℂ) * moment := by
  have hI (i : Fin n) : Integrable (fun ω => bellPhase β (z i ω)) μ :=
    Integrable.of_bound ((measurable_bell_phase β).comp (hz i)).aestronglyMeasurable 1
      (ae_of_all _ (fun ω => (norm_bell_phase β (z i ω)).le))
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hI i)]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp [hnc]

/-- Postprocessing independent Bell outcomes by the source phases costs the
sample count in Eq. (S47) for a single fixed query and its Fourier moment. -/
theorem bell_estimator_failure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d n : ℕ} (hn : 0 < n)
    (z : Fin n → Ω → Fin d → ℂ) (hz : ∀ i, Measurable (z i)) (hi : iIndepFun z μ)
    (β : Fin d → ℂ) (moment : ℂ) (he : ∀ i, ∫ ω, bellPhase β (z i ω) ∂μ = moment)
    (u ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ)
    (hncost : 8 * Real.exp (2*u) / ε^2 * Real.log (4/δ) ≤ n) :
    μ.real {ω | ε ≤ ‖((Real.exp u / n : ℝ) : ℂ) * (∑ i, bellPhase β (z i ω)) -
      (Real.exp u : ℂ) * moment‖} ≤ δ := by
  apply deconvolved_sample_bound hn (fun i ω => bellPhase β (z i ω))
    (fun i => (measurable_bell_phase β).comp (hz i))
    (hi.comp (fun _ => bellPhase β) (fun _ => measurable_bell_phase β))
    (fun i => ae_of_all _ (fun ω => (norm_bell_phase β (z i ω)).le))
    moment he _ _ _ (Real.exp_pos _) hε hδ
  simpa [two_mul, Real.exp_add, pow_two] using hncost

end Qatlib.Papers.BosonDispOh24
