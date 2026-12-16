/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarRotation
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
# Uniqueness of the unitary-invariant sphere law

For the orthogonal error direction in Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
invariance under every unitary in the error subspace characterizes its
distribution. On a nonempty finite complex coordinate space, the
invariant probability supported on unit vectors is exactly the actual
unweighted Haar basis-vector law.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Matrix
open scoped BigOperators ENNReal Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Trainability23.HaarAverages (haarUnitaryGroup haarUnitaryGroup_univ)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

local instance sphereMatrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance sphereMatrixBorel (m n : Type*) [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Joint application of a sampled unitary to its input state is measurable. -/
private theorem gkkt_haar_gate_joint_measurable :
    Measurable (fun p : Matrix.unitaryGroup I ℂ × QState I =>
      ApplyGate (p.1 : Matrix I I ℂ) p.2) := by
  apply Measurable.of_eval
  intro j
  have hm (i : I) :
      Continuous (fun p : Matrix.unitaryGroup I ℂ × QState I => (p.1 : Matrix I I ℂ) j i) :=
    (((continuous_apply i : Continuous (fun x : I → ℂ => x i)).comp
      (continuous_apply j : Continuous (fun A : I → I → ℂ => A j))).comp
      continuous_subtype_val).comp continuous_fst
  have hv (i : I) : Continuous (fun p : Matrix.unitaryGroup I ℂ × QState I => p.2 i) :=
    (continuous_apply i).comp continuous_snd
  unfold ApplyGate Matrix.mulVec dotProduct
  exact (continuous_finsetSum _ (fun i _ => (hm i).mul (hv i))).measurable

/-- All unit inputs tested after an actual Haar rotation have the same nonnegative test
integral, by transitivity and Haar right invariance. -/
private theorem gkkt_haar_unit_orbit (k : I) (z : QState I) (hz : Normalized z)
    (f : QState I → ℝ≥0∞) :
    (∫⁻ V : Matrix.unitaryGroup I ℂ, f (ApplyGate (V : Matrix I I ℂ) z) ∂haarUnitaryGroup I) =
    ∫⁻ V : Matrix.unitaryGroup I ℂ, f (ApplyGate (V : Matrix I I ℂ) (Ket k)) ∂haarUnitaryGroup I := by
  let : (haarUnitaryGroup I).IsMulRightInvariant := gkkt_haar_measure_right_invariant
  obtain ⟨U, hU, hcol⟩ := Qatlib.Concepts.CoherentSim.ResetDiscard.existsUnitaryColumn k z hz
  let U' : Matrix.unitaryGroup I ℂ := ⟨U, hU⟩
  have hstate : ApplyGate U (Ket k) = z := by
    funext j
    exact (applyGate_eq_mulVec_ket U k j).trans (hcol j)
  calc
    _ = ∫⁻ V : Matrix.unitaryGroup I ℂ,
        f (ApplyGate ((V * U' : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) (Ket k)) ∂haarUnitaryGroup I := by
      apply lintegral_congr
      intro V
      change f (ApplyGate (V : Matrix I I ℂ) z) =
        f (ApplyGate ((V : Matrix I I ℂ) * U) (Ket k))
      rw [applyGate_mul, hstate]
    _ = _ := lintegral_mul_right_eq_self
      (fun V : Matrix.unitaryGroup I ℂ => f (ApplyGate (V : Matrix I I ℂ) (Ket k))) U'

/-- Haar averaging identifies the test integral of any invariant probability concentrated
on the unit sphere. -/
private theorem gkkt_haar_invariant_average (k : I) (ν : Measure (QState I))
    [IsProbabilityMeasure ν] (hunit : ∀ᵐ z ∂ν, Normalized z)
    (hinv : ∀ V : Matrix.unitaryGroup I ℂ, Measure.map (ApplyGate (V : Matrix I I ℂ)) ν = ν)
    (f : QState I → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂ν) =
      ∫⁻ V : Matrix.unitaryGroup I ℂ, f (ApplyGate (V : Matrix I I ℂ) (Ket k)) ∂haarUnitaryGroup I := by
  let μ := haarUnitaryGroup I
  let : IsProbabilityMeasure μ := ⟨haarUnitaryGroup_univ I⟩
  let F (V : Matrix.unitaryGroup I ℂ) (z : QState I) := f (ApplyGate (V : Matrix I I ℂ) z)
  have hF : Measurable (Function.uncurry F) := hf.comp gkkt_haar_gate_joint_measurable
  have htest (V : Matrix.unitaryGroup I ℂ) : (∫⁻ z, F V z ∂ν) = ∫⁻ z, f z ∂ν := by
    have hV : Measurable (ApplyGate (V : Matrix I I ℂ)) :=
      gkkt_haar_gate_joint_measurable.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ z, f (ApplyGate (V : Matrix I I ℂ) z) ∂ν) = _
    rw [← lintegral_map (μ := ν) hf hV, hinv V]
  calc
    _ = ∫⁻ V, (∫⁻ z, F V z ∂ν) ∂μ := by simp only [htest, lintegral_const, measure_univ, mul_one]
    _ = ∫⁻ z, (∫⁻ V, F V z ∂μ) ∂ν := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := by
      let c := ∫⁻ V : Matrix.unitaryGroup I ℂ, f (ApplyGate (V : Matrix I I ℂ) (Ket k)) ∂μ
      have heq : (fun z => ∫⁻ V, F V z ∂μ) =ᵐ[ν] fun _ => c := by
        filter_upwards [hunit] with z hz
        exact gkkt_haar_unit_orbit k z hz f
      rw [lintegral_congr_ae heq, lintegral_const, measure_univ, mul_one]

/-- A probability concentrated on unit vectors and invariant under all unitary actions must
be the actual Haar basis-vector law. No conclusion about its law is assumed. -/
theorem gkkt_haar_sphere_law_unique (k : I) (ν : Measure (QState I))
    [IsProbabilityMeasure ν] (hunit : ∀ᵐ z ∂ν, Normalized z)
    (hinv : ∀ V : Matrix.unitaryGroup I ℂ, Measure.map (ApplyGate (V : Matrix I I ℂ)) ν = ν) :
    ν = gkktHaarVectorLaw k := by
  have hμ : gkktHaarVectorLaw k Set.univ = 1 := by
    rw [gkktHaarVectorLaw, Measure.map_apply (gkkt_haar_basis_vector_measurable k)
      MeasurableSet.univ, Set.preimage_univ, haarUnitaryGroup_univ]
  let : IsProbabilityMeasure (gkktHaarVectorLaw k) := ⟨hμ⟩
  have hnorm_meas : MeasurableSet {z : QState I | Normalized z} := by
    have hc : Continuous (fun z : QState I => ∑ i, ‖z i‖ ^ 2) :=
      continuous_finsetSum _ (fun i _ => (continuous_apply i).norm.pow 2)
    exact hc.measurable (measurableSet_singleton (1 : ℝ))
  have hsource_norm : ∀ᵐ z ∂gkktHaarVectorLaw k, Normalized z := by
    rw [gkktHaarVectorLaw, ae_map_iff (gkkt_haar_basis_vector_measurable k).aemeasurable hnorm_meas]
    exact Filter.Eventually.of_forall (fun V => gkkt_haar_basis_vector_normalized V k)
  have hsource_rot (V : Matrix.unitaryGroup I ℂ) :
      Measure.map (ApplyGate (V : Matrix I I ℂ)) (gkktHaarVectorLaw k) = gkktHaarVectorLaw k := by
    have hV : (V : Matrix I I ℂ)ᴴ ∈ Matrix.unitaryGroup I ℂ := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem V.property
    let V' : Matrix.unitaryGroup I ℂ := ⟨(V : Matrix I I ℂ)ᴴ, hV⟩
    have hV' : (V' : Matrix I I ℂ)ᴴ = (V : Matrix I I ℂ) :=
      Matrix.conjTranspose_conjTranspose _
    rw [← hV']
    exact gkkt_haar_vector_rotation V' k
  apply Measure.ext_of_lintegral
  intro f hf
  exact (gkkt_haar_invariant_average k ν hunit hinv f hf).trans
    (gkkt_haar_invariant_average k (gkktHaarVectorLaw k) hsource_norm hsource_rot f hf).symm

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
