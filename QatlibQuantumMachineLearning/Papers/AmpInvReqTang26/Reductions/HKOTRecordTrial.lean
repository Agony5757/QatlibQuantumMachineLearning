/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordEstimate

@[expose] public section

/-!
# A base learning trial with unknown column phases

For the first part of Theorem 2.1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
the same observable record matrix determines a rounded estimate. On a
measurable event of mass at least `49/50`, its distance to the oracle up
to independent column phases satisfies the prescribed tolerance.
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
local notation "Rec" => (Fin N → QState (Fin D))
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The estimate before SVD is assembled from the actual observed top vectors alone. -/
def hkotTrialMatrix (k : Fin D) (r : Fin D → Rec) : Mat :=
  hkotColumnMatrix (fun i => WithLp.ofLp (hkotRecordTopVector k (r i)))

/-- The source SVD estimate depends only on the records of the observed columns. -/
def hkotTrialEstimate (k : Fin D) (r : Fin D → Rec) : Mat :=
  Classical.choose (hkot_svd_unitary_rounding (hkotTrialMatrix k r))

/-- The source SVD estimate is unitary at every record, including failed estimates. -/
theorem hkot_trial_estimate_unitary (k : Fin D) (r : Fin D → Rec) :
    hkotTrialEstimate k r ∈ Matrix.unitaryGroup (Fin D) ℂ :=
  (Classical.choose_spec (hkot_svd_unitary_rounding (hkotTrialMatrix k r))).1

/-- A prescribed positive tolerance up to one is achieved, up to unknown diagonal phases,
on a measurable event of mass at least `49/50` of the physical augmented trial. -/
theorem hkot_trial_column_accuracy (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (k : Fin D) (l : J)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (hD : Fintype.card J + 1 = D) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let ε := (δ / 82) ^ 2
    let N := hkotRawCopyCount D ε
    let ψ (i : Fin D) : QState (Fin D) := fun row => (Z : Mat) row i
    let γ := gkktHaarVectorLaw l
    let μ i := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw (ψ i))
    ∃ G : Set (Fin D → (Fin N → QState (Fin D)) × QState J), MeasurableSet G ∧
      1 - (1 / 50 : ℝ) ≤ (Measure.pi (fun i => (μ i).prod γ)).real G ∧
      ∀ r ∈ G, ∃ phase : Fin D → ℂ, (∀ i, ‖phase i‖ = 1) ∧
        ‖hkotTrialEstimate k (fun i => (r i).1) - (Z : Mat) * diagonal phase‖ ≤ δ := by
  intro ε N ψ γ μ
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε' : ε < 1 := by
    dsimp only [ε]
    have h₁ : δ / 82 < 1 := by linarith
    exact (pow_lt_one₀ (by positivity) h₁ (by decide : (2 : ℕ) ≠ 0))
  have hψ (i : Fin D) : Normalized (ψ i) := by
    have hEq : ψ i = ApplyGate (Z : Mat) (Ket i) := funext (fun row =>
      (applyGate_eq_mulVec_ket (Z : Mat) i row).symm)
    rw [hEq]
    exact normalized_applyGate Z.property (normalized_ket i)
  let X := Fin D → (Fin N → QState (Fin D)) × QState J
  let W (r : X) := hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
      (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))
  let G := {r : X | (∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2) ∧ ‖W r‖ ≤ 40}
  have hW : Measurable (fun r : X => ‖W r‖) := hkot_column_matrix_continuous.norm.measurable.comp
    (Measurable.of_eval (fun i => ((hkot_direction_in_measurable (ψ i) (e i)).comp
      (hkot_completed_direction_measurable (ψ i) (hψ i) (e i))).comp (measurable_pi_apply i)))
  have hG₁ (i : Fin D) : MeasurableSet {r : X |
      hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2} :=
    measurableSet_le ((hkot_record_error_measurable (ψ i)).comp
      (measurable_fst.comp (measurable_pi_apply i))) measurable_const
  have hG : MeasurableSet G := by
    have hset : (⋂ i : Fin D, {r : X | hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2}) ∩
        {r : X | ‖W r‖ ≤ 40} = G := by
      ext r
      simp [G]
    rw [← hset]
    exact (MeasurableSet.iInter hG₁).inter (measurableSet_le hW measurable_const)
  refine ⟨G, hG, hkot_physical_columns_joint_good k l ψ hψ e hD hε hε'.le, ?_⟩
  intro r hr
  obtain ⟨phase, hphase, hA⟩ :=
    hkot_record_matrix_aligned k ψ hψ Z.property e r hε.le hε' hr.1 hr.2
  let U := hkotTrialMatrix k (fun i => (r i).1)
  have hZphase : (Z : Mat) * diagonal phase ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    mul_mem Z.property (diagonal_mem_unitaryGroup phase hphase)
  have hSvd := ((Classical.choose_spec (hkot_svd_unitary_rounding U)).2 _ hZphase).2
  have hscale : Real.sqrt ε = δ / 82 := by
    dsimp only [ε]
    exact Real.sqrt_sq (by positivity)
  change ‖U - (Z : Mat) * diagonal phase‖ ≤ 41 * Real.sqrt ε at hA
  rw [hscale] at hA
  refine ⟨phase, hphase, ?_⟩
  change ‖Classical.choose (hkot_svd_unitary_rounding U) - (Z : Mat) * diagonal phase‖ ≤ δ
  linarith only [hSvd, hA]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
