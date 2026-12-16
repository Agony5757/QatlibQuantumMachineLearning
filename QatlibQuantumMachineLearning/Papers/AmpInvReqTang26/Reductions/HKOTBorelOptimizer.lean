/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTBorelChoice
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordTrial

@[expose] public section

/-!
# Borel choices for the two classical optimization steps

The unit top vector and the nearest unitary in HKOT Theorem 2.1 can be
chosen measurably from their respective input estimates on the entire
record space, including spectral ties and singular matrices.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Matrix InnerProductSpace Topology
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ}

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Op" => (Vec →L[ℂ] Vec)
local notation "Sphere" => Metric.sphere (0 : Vec) 1

local instance hkotEstimateBorelSpace (D : ℕ) :
    MeasurableSpace (EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) := borel _

local instance hkotEstimateBorel (D : ℕ) :
    BorelSpace (EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) := ⟨rfl⟩

local instance hkotEntriesMeasurable (D : ℕ) : MeasurableSpace (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin D → Fin D → ℂ))

local instance hkotEntriesBorel (D : ℕ) : BorelSpace (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (BorelSpace (Fin D → Fin D → ℂ))

/-- Every operator has a Borel choice of a real-quadratic maximizer on the unit sphere. -/
theorem hkot_top_optimizer_exists (k : Fin D) :
    ∃ pick : Op → Sphere, Measurable pick ∧
      ∀ A : Op, ∀ w : Sphere, (inner ℂ (w : Vec) (A w)).re ≤
        (inner ℂ (pick A : Vec) (A (pick A))).re := by
  let : CompactSpace Sphere := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let w : Vec := WithLp.toLp 2 (Ket k)
  have hw : ‖w‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec (Ket k)).mp (normalized_ket k)
  let : Nonempty Sphere := ⟨⟨w, by rwa [Metric.mem_sphere, dist_zero_right]⟩⟩
  let f (A : Op) (x : Sphere) := -(inner ℂ (x : Vec) (A x)).re
  have hvec : Continuous (fun p : Op × Sphere => (p.2 : Vec)) :=
    continuous_subtype_val.comp continuous_snd
  have happ : Continuous (fun p : Op × Sphere => p.1 p.2) :=
    continuous_fst.clm_apply hvec
  have hf : Continuous (Function.uncurry f) :=
    (Complex.continuous_re.comp (hvec.inner happ)).neg
  obtain ⟨q, hq, hbest⟩ := hkot_exists_measurable_minimizer f hf
  exact ⟨q, hq, fun A y => neg_le_neg_iff.mp (hbest A y)⟩

/-- A Borel unit top-vector estimate from the actual Haar record. -/
def hkotBorelRecordVector (k : Fin D) (r : Fin N → QState (Fin D)) : Vec :=
  Classical.choose (hkot_top_optimizer_exists k) (gkktEstimate r)

/-- The Borel tie choice of top vector is measurable on the entire record space. -/
theorem hkot_borel_record_vector_measurable (k : Fin D) :
    Measurable (hkotBorelRecordVector (N := N) k) := by
  exact measurable_subtype_coe.comp
    ((Classical.choose_spec (hkot_top_optimizer_exists k)).1.comp hkot_record_estimator_continuous.measurable)

/-- The Borel top vector has unit norm and maximizes the actual Rayleigh score. -/
theorem hkot_borel_record_vector_spec (k : Fin D) (r : Fin N → QState (Fin D)) :
    ‖hkotBorelRecordVector k r‖ = 1 ∧ ∀ w : Vec, ‖w‖ = 1 →
      (inner ℂ w (gkktEstimate r w)).re ≤
        (inner ℂ (hkotBorelRecordVector k r) (gkktEstimate r (hkotBorelRecordVector k r))).re := by
  let q := Classical.choose (hkot_top_optimizer_exists k)
  have h : (q (gkktEstimate r) : Vec) ∈ (Sphere : Set Vec) := (q (gkktEstimate r)).property
  rw [Metric.mem_sphere, dist_zero_right] at h
  refine ⟨h, fun w hw => ?_⟩
  exact (Classical.choose_spec (hkot_top_optimizer_exists k)).2 _ ⟨w, by
    rwa [Metric.mem_sphere, dist_zero_right]⟩

/-- The operator representation of matrices is continuous for the entry topology. -/
def hkotEntryOperator (D : ℕ) :
    Matrix (Fin D) (Fin D) ℂ →L[ℂ]
      (EuclideanSpace ℂ (Fin D) →L[ℂ] EuclideanSpace ℂ (Fin D)) :=
  (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.toContinuousLinearMap

/-- The entry-topology operator map acts by the actual Euclidean matrix operator. -/
theorem hkot_entry_operator_apply (D : ℕ) (A : Matrix (Fin D) (Fin D) ℂ) :
    hkotEntryOperator D A = Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) A := rfl

open scoped Matrix.Norms.Elementwise in
set_option maxHeartbeats 600000 in
/-- Operator-norm nearest-unitary rounding admits a Borel choice in the entry topology. -/
theorem hkot_unitary_optimizer_exists (D : ℕ) :
    ∃ pick : Matrix (Fin D) (Fin D) ℂ → Matrix.unitaryGroup (Fin D) ℂ,
      Measurable pick ∧ ∀ A : Matrix (Fin D) (Fin D) ℂ, ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
        ‖hkotEntryOperator D (A - (pick A : Matrix (Fin D) (Fin D) ℂ))‖ ≤
          ‖hkotEntryOperator D (A - (U : Matrix (Fin D) (Fin D) ℂ))‖ := by
  let f (A : Matrix (Fin D) (Fin D) ℂ) (U : Matrix.unitaryGroup (Fin D) ℂ) :=
    ‖hkotEntryOperator D (A - (U : Matrix (Fin D) (Fin D) ℂ))‖
  have hf : Continuous (Function.uncurry f) :=
    ((hkotEntryOperator D).continuous.comp
      (continuous_fst.sub (continuous_subtype_val.comp continuous_snd))).norm
  exact hkot_exists_measurable_minimizer f hf

/-- Borel nearest-unitary rounding after assembling the actual Borel top vectors. -/
def hkotBorelTrialEstimate (k : Fin D) (r : Fin D → Fin N → QState (Fin D)) :
    Matrix.unitaryGroup (Fin D) ℂ :=
  Classical.choose (hkot_unitary_optimizer_exists D)
    (hkotColumnMatrix (fun i => WithLp.ofLp (hkotBorelRecordVector k (r i))))

/-- The chosen unitary estimate is Borel on every actual physical record. -/
theorem hkot_borel_trial_estimate_measurable (k : Fin D) :
    Measurable (hkotBorelTrialEstimate (N := N) k) := by
  have hu := (Classical.choose_spec (hkot_unitary_optimizer_exists D)).1
  have hcols : Measurable (fun r : Fin D → Fin N → QState (Fin D) =>
      hkotColumnMatrix (fun i => WithLp.ofLp (hkotBorelRecordVector k (r i)))) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    let conv := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)
    exact (measurable_pi_apply i).comp (conv.continuous.measurable.comp
      ((hkot_borel_record_vector_measurable k).comp (measurable_pi_apply j)))
  exact hu.comp hcols

open scoped Matrix.Norms.L2Operator in
/-- The Borel output is nearest in the actual matrix operator norm. -/
theorem hkot_borel_trial_nearest (k : Fin D) (r : Fin D → Fin N → QState (Fin D))
    (U : Matrix.unitaryGroup (Fin D) ℂ) :
    let A := hkotColumnMatrix (fun i => WithLp.ofLp (hkotBorelRecordVector k (r i)))
    ‖A - (hkotBorelTrialEstimate k r : Mat)‖ ≤ ‖A - (U : Mat)‖ := by
  intro A
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def, ← hkot_entry_operator_apply, ← hkot_entry_operator_apply]
  exact (Classical.choose_spec (hkot_unitary_optimizer_exists D)).2 A U

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
