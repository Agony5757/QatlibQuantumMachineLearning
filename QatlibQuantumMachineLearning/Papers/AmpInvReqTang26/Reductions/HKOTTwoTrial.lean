/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordTrial
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTBaseFourier
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPhaseRecovery

@[expose] public section

/-!
# The actual two-trial estimator up to global phase

The two experiments of Proposition 2.3 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
are independent runs on the original and Fourier-pre-rotated oracle.
The product record and the emitted estimator use their actual respective
observations. The analytic Haar completions occur only in the proof.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Rec" => (Fin D → Fin N → QState (Fin D))

/-- The actual base output from the two raw, independently observed records. -/
def hkotTwoTrialEstimate [NeZero D] (k : Fin D) (r s : Rec) : Mat :=
  hkotRecoverPhases (hkotFourier D) (hkotTrialEstimate k r) (hkotTrialEstimate k s) k

/-- The actual two-trial estimate is unitary for every pair of records. -/
theorem hkot_two_trial_unitary [NeZero D] (k : Fin D) (r s : Rec) :
    hkotTwoTrialEstimate k r s ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  hkot_recover_phases_unitary _ _ _ k (hkot_trial_estimate_unitary k r)

/-- A known DFT adjoint composes with the original oracle in chronological gate order. -/
def hkotFourierInput [NeZero D] (Z : Matrix.unitaryGroup (Fin D) ℂ) :
    Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨(Z : Mat) * (hkotFourier D)ᴴ, mul_mem Z.property (by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem (hkot_fourier_unitary D))⟩

/-- The two physical experiments achieve the source error bound up to global phase on
a measurable event of mass at least (24/25). Each experimental slice uses the appropriate
original or Fourier-pre-rotated input columns. -/
theorem hkot_two_trial_source_accuracy [NeZero D] (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (k : Fin D) (l : J)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (eF : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (hkotFourierInput Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (hD : Fintype.card J + 1 = D) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    let N := hkotRawCopyCount D ((ε / 82) ^ 2)
    let X := Fin D → (Fin N → QState (Fin D)) × QState J
    let γ := gkktHaarVectorLaw l
    let ν (U : Mat) : Measure X :=
      Measure.pi (fun i => (Measure.pi (fun _ : Fin N =>
        gkktHaarMeasurementLaw (fun row => U row i))).prod γ)
    ∃ S : Set (X × X), MeasurableSet S ∧ (24 / 25 : ℝ) ≤
      ((ν Z.val).prod (ν (hkotFourierInput Z).val)).real S ∧
      ∀ r ∈ S, ∃ ζ : ℂ, ‖ζ‖ = 1 ∧
        ‖ζ • Z.val - hkotTwoTrialEstimate k (fun i => (r.1 i).1) (fun i => (r.2 i).1)‖ ≤ 25 * ε := by
  intro N X γ ν
  let ZF := hkotFourierInput Z
  have hε₁ : ε ≤ 1 := hε'.trans (by norm_num)
  obtain ⟨S, hS, hmass, hSacc⟩ := hkot_trial_column_accuracy Z k l e hD ε hε hε₁
  obtain ⟨SF, hSF, hmassF, hSFacc⟩ := hkot_trial_column_accuracy ZF k l eF hD ε hε hε₁
  let fixProb (U : Matrix.unitaryGroup (Fin D) ℂ) (i : Fin D) :
      IsProbabilityMeasure (gkktHaarMeasurementLaw (fun row => (U : Mat) row i)) := by
    have hn : Normalized (fun row => (U : Mat) row i) := by
      rw [show (fun row => (U : Mat) row i) = ApplyGate (U : Mat) (Ket i) from
        funext (fun row => (applyGate_eq_mulVec_ket (U : Mat) i row).symm)]
      exact normalized_applyGate U.property (normalized_ket i)
    exact ⟨gkkt_haar_measurement_univ _ hn⟩
  let : IsProbabilityMeasure γ := ⟨gkkt_haar_vector_univ l⟩
  have hprob (U : Matrix.unitaryGroup (Fin D) ℂ) : IsProbabilityMeasure (ν U.val) := by
    let : ∀ i, IsProbabilityMeasure (gkktHaarMeasurementLaw (fun row => (U : Mat) row i)) :=
      fixProb U
    dsimp only [ν]
    infer_instance
  let : IsProbabilityMeasure (ν Z.val) := hprob Z
  let : IsProbabilityMeasure (ν ZF.val) := hprob ZF
  refine ⟨S ×ˢ SF, hS.prod hSF, ?_, ?_⟩
  · rw [measureReal_prod_prod]
    calc
      (24 / 25 : ℝ) ≤ (1 - 1 / 50) * (1 - 1 / 50) := by norm_num
      _ ≤ (ν Z.val).real S * (ν ZF.val).real SF :=
        mul_le_mul hmass hmassF (by norm_num) (measureReal_nonneg)
  · intro r hr
    obtain ⟨p, hp, hV⟩ := hSacc r.1 hr.1
    obtain ⟨q, hq, hG⟩ := hSFacc r.2 hr.2
    let V := hkotTrialEstimate k (fun i => (r.1 i).1)
    let G := hkotTrialEstimate k (fun i => (r.2 i).1)
    refine ⟨p k, hp k, ?_⟩
    exact (hkot_relative_phase_recovery k Z.val (hkotFourier D) V G Z.property
      (hkot_fourier_unitary D) (hkot_trial_estimate_unitary k _)
      (hkot_fourier_flat D) p q hp hq ε hε.le hV hG).2

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
