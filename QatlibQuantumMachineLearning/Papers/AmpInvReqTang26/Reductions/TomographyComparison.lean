/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.TomographyReadout
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.OneShotChebyshev
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.RecordMixtures
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Amplitude readout from a finite family of unitary estimates

The tomography comparison in [TangWright2025], Section 1, uses the
classical descriptions returned by unitary-channel tomography. Given
a finite output law, phase-aligned operator error and its second moment,
the readout has the source success probability for estimation and the
source unconditional trace-distance guarantee for amplification.
The underlying tomography circuit and its query count are inputs to
the comparison, not constructed here.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.ProbabilityCore.Concentration.ProbabilityInterfaces (eventMass_mono)
open Qatlib.Concepts.MixedFidelity.FidelityMetric.RecordMixtureTraceError (bad_record_budget)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (outerProduct_density)
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct)
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped Matrix.Norms.L2Operator ComplexOrder

/-- The mass of records whose error is at least `r` is bounded by the
second moment of the errors divided by `r²`. -/
private theorem tomography_tail {T : Type} [Fintype T]
    (p : FinDist T) (delta : T → ℝ) (r : ℝ) (hr : 0 < r) :
    eventMass p (fun t => r ≤ delta t) ≤ p.expect (fun t => delta t ^ 2) / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  calc
    _ ≤ ∑ t with r ≤ delta t, p.prob t * delta t ^ 2 / r ^ 2 := by
      apply Finset.sum_le_sum
      intro t ht
      have htd : r ≤ delta t := (Finset.mem_filter.mp ht).2
      apply (le_div_iff₀ hr2).mpr
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le htd 2) (p.nonneg t)
    _ = (∑ t with r ≤ delta t, p.prob t * delta t ^ 2) / r ^ 2 :=
      (Finset.sum_div _ _ _).symm
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hr2.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun t _ _ => mul_nonneg (p.nonneg t) (sq_nonneg _))

/-- For the amplitude-estimation tolerance `eps`, tomography RMS error
at most `eps/10` suffices for success probability at least `0.99`. -/
theorem tomography_estimation_success {D : ℕ} {T : Type} [Fintype T]
    (start : Fin D) (good : Fin D → Bool) (X : Matrix (Fin D) (Fin D) ℂ)
    (p : FinDist T) (Y : T → Matrix (Fin D) (Fin D) ℂ) (phase : T → ℂ)
    (delta : T → ℝ) (hPhase : ∀ t, ‖phase t‖ = 1)
    (hClose : ∀ t, ‖X - phase t • Y t‖ ≤ delta t) (eps : ℝ) (heps : 0 < eps)
    (hMoment : p.expect (fun t => delta t ^ 2) ≤ (eps / 10) ^ 2) :
    (99 / 100 : ℝ) ≤ eventMass p (fun t =>
      |preparationAmplitude start good (Y t) - preparationAmplitude start good X| < eps) := by
  let success := fun t => |preparationAmplitude start good (Y t) -
    preparationAmplitude start good X| < eps
  have hm : eventMass p (fun t => ¬ success t) ≤ eventMass p (fun t => eps ≤ delta t) :=
    eventMass_mono p _ _ fun t h => ((not_lt.mp h).trans
      (tomography_amplitude_readout start good X (Y t) (phase t) (hPhase t) (delta t) (hClose t)))
  have ht := tomography_tail p delta eps heps
  have hratio : p.expect (fun t => delta t ^ 2) / eps ^ 2 ≤ 1 / 100 := by
    apply (div_le_iff₀ (sq_pos_of_pos heps)).mpr
    nlinarith
  have hbad := hm.trans (ht.trans hratio)
  have hsum := eventMass_compl p success
  change (99 / 100 : ℝ) ≤ eventMass p success
  linarith

/-- For each estimate, prepare its normalized good component, using the
designated basis state if the estimate has zero good mass. -/
def tomographyOutput {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (Y : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  if 0 < preparationAmplitude start good Y then
    outerProduct (preparationGoodVector start good Y)
  else outerProduct (Ket start)

/-- Every outcome, including the fallback, gives a density matrix. -/
theorem tomography_output_density {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (Y : Matrix (Fin D) (Fin D) ℂ) :
    IsDensityOperator (tomographyOutput start good Y) := by
  unfold tomographyOutput
  split
  · exact outerProduct_density (preparationGoodVector_normalized start good Y ‹_›)
  · exact outerProduct_density (normalized_ket start)

/-- For the amplitude-amplification promise `aMin > 0`, tomography RMS
error at most `aMin/8000` suffices for trace distance at most `0.01` of
the unconditional physical output, including all fallback outcomes. -/
theorem tomography_amplification_success {D : ℕ} {T : Type} [Fintype T]
    (start : Fin D) (good : Fin D → Bool) (X : Matrix (Fin D) (Fin D) ℂ)
    (p : FinDist T) (Y : T → Matrix (Fin D) (Fin D) ℂ) (phase : T → ℂ)
    (delta : T → ℝ) (hPhase : ∀ t, ‖phase t‖ = 1)
    (hClose : ∀ t, ‖X - phase t • Y t‖ ≤ delta t)
    (aMin : ℝ) (hMin : 0 < aMin) (hPromise : aMin ≤ preparationAmplitude start good X)
    (hMoment : p.expect (fun t => delta t ^ 2) ≤ (aMin / 8000) ^ 2) :
    ((∑ t, (p.prob t : ℂ) • tomographyOutput start good (Y t)) -
      outerProduct (preparationGoodVector start good X)).traceNorm / 2 ≤ 1 / 100 := by
  classical
  let radius := aMin / 400
  let selected := Finset.univ.filter (fun t => delta t < radius)
  let σ := fun t => tomographyOutput start good (Y t)
  let ρ := outerProduct (preparationGoodVector start good X)
  have ha : 0 < preparationAmplitude start good X := hMin.trans_le hPromise
  have hsigma (t : T) : (σ t).PosSemidef ∧ Matrix.trace (σ t) = 1 :=
    tomography_output_density start good (Y t)
  have hrho : ρ.PosSemidef ∧ ρ.trace = 1 :=
    outerProduct_density (preparationGoodVector_normalized start good X ha)
  have hgood : ∀ t ∈ selected, (σ t - ρ).traceNorm / 2 ≤ 1 / 200 := by
    intro t ht
    have htr : delta t < radius := (Finset.mem_filter.mp ht).2
    have hta : delta t < preparationAmplitude start good X := by
      apply htr.trans_le
      have hrMin : radius ≤ aMin := by dsimp [radius]; linarith
      exact hrMin.trans hPromise
    obtain ⟨hb, hErr⟩ := tomography_amplification_readout start good X (Y t)
      (phase t) (hPhase t) (delta t) (hClose t) ha hta
    dsimp only [σ, ρ, tomographyOutput]
    rw [ite_eq_left hb]
    have he : (outerProduct (preparationGoodVector start good (Y t)) -
        outerProduct (preparationGoodVector start good X)).traceNorm =
        (vecMulVec (preparationGoodVector start good X) (star (preparationGoodVector start good X)) -
          vecMulVec (preparationGoodVector start good (Y t)) (star (preparationGoodVector start good (Y t)))).traceNorm := by
      rw [← Matrix.traceNorm_neg, neg_sub]
      rfl
    rw [he]
    apply hErr.trans
    apply (div_le_iff₀ ha).mpr
    dsimp [radius] at htr
    linarith
  have hbad : (∑ t : T, if t ∈ selected then 0 else p.prob t) ≤ 1 / 400 := by
    have he : (∑ t : T, if t ∈ selected then 0 else p.prob t) =
        eventMass p (fun t => radius ≤ delta t) := by
      simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [eventMass, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : delta t < radius <;> simp [ht, not_lt.mp]
    have hr : 0 < radius := by dsimp [radius]; positivity
    rw [he]
    apply (tomography_tail p delta radius hr).trans
    apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
    dsimp [radius]
    nlinarith
  exact (bad_record_budget p.prob p.nonneg p.sum_one σ hsigma ρ hrho selected
    (1 / 200) (1 / 400) (by norm_num) hgood hbad).trans (by norm_num)

/-- A forward tomography budget at target error `eps/10` has scaling
`D²/eps` for amplitude estimation. -/
theorem tomography_estimation_budget (D q : ℕ) (C eps : ℝ)
    (h : (q : ℝ) ≤ C * (D : ℝ) ^ 2 / (eps / 10)) :
    (q : ℝ) ≤ 10 * C * (D : ℝ) ^ 2 / eps := by
  calc
    _ ≤ C * (D : ℝ) ^ 2 / (eps / 10) := h
    _ = _ := by ring

/-- A forward tomography budget at target error `aMin/8000` has scaling
`D²/aMin` for amplitude amplification. -/
theorem tomography_amplification_budget (D q : ℕ) (C aMin : ℝ)
    (h : (q : ℝ) ≤ C * (D : ℝ) ^ 2 / (aMin / 8000)) :
    (q : ℝ) ≤ 8000 * C * (D : ℝ) ^ 2 / aMin := by
  calc
    _ ≤ C * (D : ℝ) ^ 2 / (aMin / 8000) := h
    _ = _ := by ring

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
