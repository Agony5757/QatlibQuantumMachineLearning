/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTBorelAlignment
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTTwoTrial
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPhaseBorel
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTProjectiveMetric

@[expose] public section

/-!
# Raw Haar record laws and a measurable tomography output

The raw and augmented observation laws of HKOT Proposition 2.3 have an exact
marginal relation. The two-trial estimator and its projective error event are
Borel. Each individual arm has a measurable augmented event on which the
estimate is close after diagonal phase alignment.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule Topology
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "ColumnRec" => (Fin N → QState (Fin D))
local notation "Rec" => (Fin D → ColumnRec)
local notation "Aug" => (Fin D → ColumnRec × QState J)

local instance hkotRawEntriesMeasurable (D : ℕ) : MeasurableSpace (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin D → Fin D → ℂ))

local instance hkotRawEntriesBorel (D : ℕ) : BorelSpace (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (BorelSpace (Fin D → Fin D → ℂ))

local instance hkotRawEntriesCountable (D : ℕ) :
    SecondCountableTopology (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin D → Fin D → ℂ))

/-- Actual independent Haar Born measurements of the given oracle columns. -/
def hkotRawTrialLaw (Z : Matrix.unitaryGroup (Fin D) ℂ) (N : ℕ) : Measure (Fin D → Fin N → QState (Fin D)) :=
  Measure.pi (fun i => Measure.pi (fun _ : Fin N =>
    gkktHaarMeasurementLaw (fun row => (Z : Mat) row i)))

/-- Analytic Haar completion adjoins independent variates at each observed column. -/
def hkotAugTrialLaw (Z : Matrix.unitaryGroup (Fin D) ℂ) (l : J) (N : ℕ) :
    Measure (Fin D → (Fin N → QState (Fin D)) × QState J) :=
  Measure.pi (fun i => (Measure.pi (fun _ : Fin N =>
    gkktHaarMeasurementLaw (fun row => (Z : Mat) row i))).prod (gkktHaarVectorLaw l))

/-- A column of a unitary input is the normalized physical state of its basis shot. -/
theorem hkot_oracle_column_normalized (Z : Matrix.unitaryGroup (Fin D) ℂ) (i : Fin D) :
    Normalized (fun row => (Z : Mat) row i) := by
  rw [show (fun row => (Z : Mat) row i) = ApplyGate (Z : Mat) (Ket i) from
    funext (fun row => (applyGate_eq_mulVec_ket (Z : Mat) i row).symm)]
  exact normalized_applyGate Z.property (normalized_ket i)

/-- Every column experiment produces a probability law. -/
theorem hkot_raw_trial_probability (Z : Matrix.unitaryGroup (Fin D) ℂ) (N : ℕ) :
    IsProbabilityMeasure (hkotRawTrialLaw Z N) := by
  let : ∀ i, IsProbabilityMeasure (gkktHaarMeasurementLaw (fun row => (Z : Mat) row i)) :=
    fun i => ⟨gkkt_haar_measurement_univ _ (hkot_oracle_column_normalized Z i)⟩
  unfold hkotRawTrialLaw
  infer_instance

/-- The independent variates used for analytic completion have total mass one. -/
theorem hkot_aug_trial_probability (Z : Matrix.unitaryGroup (Fin D) ℂ) (l : J) (N : ℕ) :
    IsProbabilityMeasure (hkotAugTrialLaw Z l N) := by
  let : ∀ i, IsProbabilityMeasure (gkktHaarMeasurementLaw (fun row => (Z : Mat) row i)) :=
    fun i => ⟨gkkt_haar_measurement_univ _ (hkot_oracle_column_normalized Z i)⟩
  let : IsProbabilityMeasure (gkktHaarVectorLaw l) := ⟨gkkt_haar_vector_univ l⟩
  unfold hkotAugTrialLaw
  infer_instance

/-- Projecting away the analytic completions preserves the original raw record law exactly. -/
theorem hkot_raw_trial_marginal (Z : Matrix.unitaryGroup (Fin D) ℂ) (l : J) (N : ℕ) :
    MeasurePreserving (fun r : Fin D → (Fin N → QState (Fin D)) × QState J => fun i => (r i).1) (hkotAugTrialLaw Z l N)
      (hkotRawTrialLaw Z N) := by
  let γ := gkktHaarVectorLaw l
  let μ i := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw (fun row => (Z : Mat) row i))
  let : ∀ i, IsProbabilityMeasure (gkktHaarMeasurementLaw (fun row => (Z : Mat) row i)) :=
    fun i => ⟨gkkt_haar_measurement_univ _ (hkot_oracle_column_normalized Z i)⟩
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => by dsimp only [μ]; infer_instance
  let : IsProbabilityMeasure γ := ⟨gkkt_haar_vector_univ l⟩
  refine ⟨Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)), ?_⟩
  let R := Fin N → QState (Fin D)
  have hmap (i : Fin D) : ((μ i).prod γ).map (@Prod.fst R (QState J)) = μ i :=
    (measurePreserving_fst (μ := μ i) (ν := γ)).map_eq
  let : ∀ i, IsProbabilityMeasure (((μ i).prod γ).map (@Prod.fst R (QState J))) :=
    fun _ => inferInstance
  change (Measure.pi (fun i => (μ i).prod γ)).map (fun r : Fin D → R × QState J => fun i => (r i).1) = Measure.pi μ
  rw [Measure.pi_map_pi (fun _ => measurable_fst.aemeasurable)]
  congr 1
  funext i
  exact hmap i

/-- The Borel relative phase output is unitary for all actual pairs of raw observations. -/
def hkotBorelTwoTrial [NeZero D] (k : Fin D) (r : Rec × Rec) : Matrix.unitaryGroup (Fin D) ℂ :=
  ⟨hkotRecoverPhases (hkotFourier D) (hkotBorelTrialEstimate k r.1)
      (hkotBorelTrialEstimate k r.2) k,
    hkot_recover_phases_unitary _ _ _ _ (hkotBorelTrialEstimate k r.1).property⟩

/-- Phase alignment composed with both actual learned estimates is Borel. -/
theorem hkot_borel_two_trial_measurable [NeZero D] (k : Fin D) :
    Measurable (hkotBorelTwoTrial (N := N) k) := by
  have h := measurable_subtype_coe.comp (hkot_borel_trial_estimate_measurable (N := N) k)
  have hx : Measurable (fun r : Rec × Rec => (hkotBorelTrialEstimate k r.1 : Mat)) := h.comp measurable_fst
  have hy : Measurable (fun r : Rec × Rec => (hkotBorelTrialEstimate k r.2 : Mat)) := h.comp measurable_snd
  exact ((hkot_recover_phases_measurable (hkotFourier D) k).comp (hx.prodMk hy)).subtype_mk

/-- Projective operator error is continuous for the entry topology of both matrices. -/
theorem hkot_projective_entry_continuous (D : ℕ) :
    Continuous (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ =>
      projectiveOperatorError p.1 p.2) := by
  let f (p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ) (z : ℂ) :=
    ‖hkotEntryOperator D (p.1 - z • p.2)‖
  have hf : Continuous (Function.uncurry f) :=
    ((hkotEntryOperator D).continuous.comp
      ((continuous_fst.comp continuous_fst).sub (continuous_snd.smul (continuous_snd.comp continuous_fst)))).norm
  exact (isCompact_sphere (0 : ℂ) 1).continuous_sInf hf

/-- Projective error comparisons of measured matrices are Borel. -/
theorem hkot_projective_entry_measurable (D : ℕ) :
    Measurable (fun p : Matrix (Fin D) (Fin D) ℂ × Matrix (Fin D) (Fin D) ℂ =>
      projectiveOperatorError p.1 p.2) :=
  (hkot_projective_entry_continuous D).measurable

open scoped Matrix.Norms.L2Operator in
/-- An explicit global phase certifies the projective operator metric bound. -/
theorem hkot_projective_of_alignment (X Y : Mat) (ζ : ℂ) (hζ : ‖ζ‖ = 1) {δ : ℝ}
    (h : ‖ζ • Y - X‖ ≤ δ) : projectiveOperatorError X Y ≤ δ :=
  (projective_operator_error_le_iff X Y δ).mpr ⟨ζ, hζ, (norm_sub_rev X (ζ • Y)).le.trans h⟩

open scoped Matrix.Norms.L2Operator in
/-- The actual Borel base arm obeys the diagonal-phase bound on a measurable
subset of the physical augmented records of mass at least (49/50). -/
theorem hkot_borel_arm_accuracy (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (k : Fin D) (l : J)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (hD : Fintype.card J + 1 = D) (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    let ε := (δ / 82) ^ 2
    let N := hkotRawCopyCount D ε
    ∃ S : Set (Fin D → (Fin N → QState (Fin D)) × QState J),
      MeasurableSet S ∧ 1 - (1 / 50 : ℝ) ≤ (hkotAugTrialLaw Z l N).real S ∧
      ∀ r ∈ S, ∃ phase : Fin D → ℂ, (∀ i, ‖phase i‖ = 1) ∧
        ‖(hkotBorelTrialEstimate k (fun i => (r i).1) : Mat) - Z.val * diagonal phase‖ ≤ δ := by
  intro ε N
  let X := Fin D → (Fin N → QState (Fin D)) × QState J
  let ψ (i : Fin D) : QState (Fin D) := fun row => (Z : Mat) row i
  have hψ (i : Fin D) : Normalized (ψ i) := hkot_oracle_column_normalized Z i
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε' : ε < 1 := by
    dsimp only [ε]
    exact pow_lt_one₀ (by positivity) (by linarith : δ / 82 < 1) (by decide : (2 : ℕ) ≠ 0)
  let W (r : X) := hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
      (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))
  let S := {r : X | (∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2) ∧ ‖W r‖ ≤ 40}
  have hW : Measurable (fun r : X => ‖W r‖) := hkot_column_matrix_continuous.norm.measurable.comp
    (Measurable.of_eval (fun i => ((hkot_direction_in_measurable (ψ i) (e i)).comp
      (hkot_completed_direction_measurable (ψ i) (hψ i) (e i))).comp (measurable_pi_apply i)))
  have hp (i : Fin D) : MeasurableSet {r : X | hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2} :=
    measurableSet_le ((hkot_record_error_measurable (ψ i)).comp
      (measurable_fst.comp (measurable_pi_apply i))) measurable_const
  have hS : MeasurableSet S := by
    have heq : (⋂ i : Fin D, {r : X | hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε / 2}) ∩
        {r : X | ‖W r‖ ≤ 40} = S := by ext r; simp [S]
    rw [← heq]
    exact (MeasurableSet.iInter hp).inter (measurableSet_le hW measurable_const)
  refine ⟨S, hS, hkot_physical_columns_joint_good k l ψ hψ e hD hε hε'.le, ?_⟩
  intro r hr
  obtain ⟨phase, hphase, hdist⟩ := hkot_borel_trial_aligned k ψ hψ Z.property e r hε.le hε' hr.1 hr.2
  have hs : Real.sqrt ε = δ / 82 := by
    dsimp only [ε]
    exact Real.sqrt_sq (by positivity)
  refine ⟨phase, hphase, hdist.trans_eq ?_⟩
  rw [hs]
  ring

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
