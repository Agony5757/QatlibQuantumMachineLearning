/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordDir
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTOrthRotate
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTSphereLaw
public import Qatlib.Concepts.Query.Oracles.CompressedQuery.CyclicRecord.Action

@[expose] public section

/-!
# Haar law of the nonzero orthogonal residual

For Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
the observed record has an invariant law under the stabilizer of the
input. The nonzero analyzed direction inherits that invariance in the
orthogonal-complement coordinates. Its restricted physical law equals
the sphere Haar law times the mass of that event.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)
open Qatlib.Concepts.CompressedQuery.CyclicRecord (matrixAction matrixAction_apply)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- The analyzed physical residual in any orthonormal coordinates of the true input's
orthogonal complement. -/
def hkotDirectionCoord (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) (r : Fin N → QState (Fin D)) : QState J :=
  WithLp.ofLp (e ⟨hkotRecordDirection ψ hψ r,
    mem_orthogonal_singleton_iff_inner_right.mpr (hkot_record_direction_orthogonal ψ hψ r).1⟩)

omit [DecidableEq J] in
/-- The transported orthogonal direction is measurable on the full observed record. -/
theorem hkot_direction_coord_measurable (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) : Measurable (hkotDirectionCoord (N := N) ψ hψ e) := by
  have h := (hkot_record_direction_measurable (N := N) ψ hψ).subtype_mk
    (h := fun r => mem_orthogonal_singleton_iff_inner_right.mpr
      (hkot_record_direction_orthogonal ψ hψ r).1)
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).continuous.measurable.comp
    (e.continuous.measurable.comp h)

omit [DecidableEq J] in
/-- The coordinates are normalized exactly on the nonzero orthogonal-residual event. -/
theorem hkot_direction_coord_unit_iff (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) (r : Fin N → QState (Fin D)) :
    Normalized (hkotDirectionCoord ψ hψ e r) ↔ hkotRecordDirection ψ hψ r ≠ 0 := by
  rw [normalized_iff_norm_toEuclidean_fromVec]
  change ‖e ⟨hkotRecordDirection ψ hψ r, _⟩‖ = 1 ↔ hkotRecordDirection ψ hψ r ≠ 0
  rw [e.norm_map]
  change ‖hkotRecordDirection ψ hψ r‖ = 1 ↔ _
  rcases (hkot_record_direction_orthogonal ψ hψ r).2 with h | h
  · simp [h]
  · have hn : hkotRecordDirection ψ hψ r ≠ 0 := by
      intro he
      rw [he, norm_zero] at h
      exact zero_ne_one h
    exact ⟨fun _ => hn, fun _ => h⟩

/-- Every unitary in the orthogonal coordinates preserves the law of the actual record's
transported direction, including the zero value assigned off the nonzero good event. -/
theorem hkot_direction_coord_law_invariant (k : Fin D) (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) (U : Matrix.unitaryGroup J ℂ) (N : ℕ) :
    let ν := (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)).map (hkotDirectionCoord ψ hψ e)
    ν.map (ApplyGate (U : Matrix J J ℂ)) = ν := by
  intro ν
  let C := hkotDirectionCoord (N := N) ψ hψ e
  let μ := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)
  let W : Matrix J J ℂ := U
  let R := matrixAction W (by
    have h : Wᴴ * W = 1 := Unitary.star_mul_self_of_mem U.property
    convert h using 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h])
  let K : Submodule ℂ Vec := ℂ ∙ (WithLp.toLp 2 ψ : Vec)
  let S : Kᗮ ≃ₗᵢ[ℂ] Kᗮ := e.trans (R.trans e.symm)
  let T := hkotPerpRotate K S
  have hfix : T (WithLp.toLp 2 ψ) = (WithLp.toLp 2 ψ : Vec) :=
    hkot_perp_rotate_fixes K S ⟨WithLp.toLp 2 ψ, mem_span_singleton_self _⟩
  let F (r : Fin N → QState (Fin D)) := fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))
  have hμ : μ.map F = μ := hkot_haar_record_isometry k ψ hψ T hfix N
  have hC : Measurable C := hkot_direction_coord_measurable ψ hψ e
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)).continuous.measurable.comp
      (T.continuous.measurable.comp
        ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)).symm.continuous.measurable.comp
          (measurable_pi_apply i)))
  have hGate : ApplyGate W = fun x => WithLp.ofLp (R (WithLp.toLp 2 x)) := rfl
  have hGateM : Measurable (ApplyGate W) := by
    rw [hGate]
    exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).continuous.measurable.comp
      (R.continuous.measurable.comp
        (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).symm.continuous.measurable)
  have hcomp : ApplyGate W ∘ C = C ∘ F := by
    funext r
    rw [Function.comp_apply, Function.comp_apply, hGate]
    apply congrArg WithLp.ofLp
    have hr := hkot_record_direction_covariant ψ hψ T hfix r
    let z : Kᗮ := ⟨hkotRecordDirection ψ hψ r,
      mem_orthogonal_singleton_iff_inner_right.mpr (hkot_record_direction_orthogonal ψ hψ r).1⟩
    let z' : Kᗮ := ⟨hkotRecordDirection ψ hψ (F r),
      mem_orthogonal_singleton_iff_inner_right.mpr (hkot_record_direction_orthogonal ψ hψ (F r)).1⟩
    have hS : z' = S z := by
      apply Subtype.ext
      exact hr.trans (hkot_perp_rotate_on_orthogonal K S z)
    change R (e z) = e z'
    rw [hS]
    change R (e z) = e (e.symm (R (e z)))
    rw [e.apply_symm_apply]
  change (μ.map C).map (ApplyGate W) = μ.map C
  rw [Measure.map_map hGateM hC, hcomp, ← Measure.map_map hC hF, hμ]

/-- The invariant part of a probability measure on normalized vectors is a scalar multiple of
the actual Haar basis-vector law. The formula also covers zero mass of the unit sphere. -/
theorem hkot_unit_restrict_eq_scaled_haar (l : J) (ν : Measure (QState J)) [IsProbabilityMeasure ν]
    (hInv : ∀ U : Matrix.unitaryGroup J ℂ, ν.map (ApplyGate (U : Matrix J J ℂ)) = ν) :
    let S := {v : QState J | Normalized v}
    ν.restrict S = ν S • gkktHaarVectorLaw l := by
  intro S
  have hS : MeasurableSet S := by
    have hc : Continuous (fun v : QState J => ∑ j, ‖v j‖ ^ 2) :=
      continuous_finsetSum _ (fun j _ => (continuous_apply j).norm.pow 2)
    exact hc.measurable (measurableSet_singleton (1 : ℝ))
  let p := ν S
  by_cases hp : p = 0
  · rw [Measure.restrict_eq_zero.mpr hp, show ν S = 0 from hp, zero_smul]
  have hpTop : p ≠ ⊤ := measure_ne_top _ _
  let η := p⁻¹ • ν.restrict S
  have hη : η Set.univ = 1 := by
    change (p⁻¹ • ν.restrict S) Set.univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp hpTop
  let : IsProbabilityMeasure η := ⟨hη⟩
  have hn : ∀ᵐ z ∂η, Normalized z := Measure.ae_smul_measure (ae_restrict_mem hS) _
  have hηInv (U : Matrix.unitaryGroup J ℂ) : η.map (ApplyGate (U : Matrix J J ℂ)) = η := by
    let F := ApplyGate (U : Matrix J J ℂ)
    have hf : Measurable F := by
      apply Measurable.of_eval
      intro j
      unfold F ApplyGate Matrix.mulVec dotProduct
      exact (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).measurable
    have hpre : F ⁻¹' S = S := by
      ext v
      change Normalized (F v) ↔ Normalized v
      refine ⟨fun hv => ?_, normalized_applyGate U.property⟩
      have hU : (U : Matrix J J ℂ)ᴴ ∈ Matrix.unitaryGroup J ℂ := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Unitary.star_mem U.property
      have hh := normalized_applyGate hU hv
      change Normalized (ApplyGate (U : Matrix J J ℂ)ᴴ (ApplyGate (U : Matrix J J ℂ) v)) at hh
      have hstar : (U : Matrix J J ℂ)ᴴ * (U : Matrix J J ℂ) = 1 :=
        Unitary.star_mul_self_of_mem U.property
      rw [← applyGate_mul, hstar, applyGate_one] at hh
      exact hh
    have hrv : (ν.restrict S).map F = ν.restrict S := by
      calc
        _ = (ν.restrict (F ⁻¹' S)).map F := by rw [hpre]
        _ = (ν.map F).restrict S := (restrict_map hf hS).symm
        _ = _ := by rw [show ν.map F = ν from hInv U]
    change (p⁻¹ • ν.restrict S).map F = p⁻¹ • ν.restrict S
    rw [Measure.map_smul _ hf.aemeasurable, hrv]
  have hhaar := gkkt_haar_sphere_law_unique l η hn hηInv
  change ν.restrict S = p • gkktHaarVectorLaw l
  rw [← hhaar]
  change ν.restrict S = p • (p⁻¹ • ν.restrict S)
  rw [smul_smul, ENNReal.mul_inv_cancel hp hpTop, one_smul]

/-- The physical Haar record restricted to its nonzero analyzed direction pushes forward to
the orthogonal sphere Haar law multiplied by exactly the mass of this event. -/
theorem hkot_nonzero_record_direction_haar (k : Fin D) (l : J) (ψ : QState (Fin D))
    (hψ : Normalized ψ) (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) (N : ℕ) :
    let μ := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)
    let E := {r : Fin N → QState (Fin D) | hkotRecordDirection ψ hψ r ≠ 0}
    (μ.restrict E).map (hkotDirectionCoord ψ hψ e) = μ E • gkktHaarVectorLaw l := by
  intro μ E
  let C := hkotDirectionCoord (N := N) ψ hψ e
  let ν := μ.map C
  let S := {v : QState J | Normalized v}
  let : IsProbabilityMeasure (gkktHaarMeasurementLaw ψ) := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hC : Measurable C := hkot_direction_coord_measurable ψ hψ e
  let : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hC.aemeasurable).mpr inferInstance
  have hS : MeasurableSet S := by
    have hc : Continuous (fun v : QState J => ∑ j, ‖v j‖ ^ 2) :=
      continuous_finsetSum _ (fun j _ => (continuous_apply j).norm.pow 2)
    exact hc.measurable (measurableSet_singleton (1 : ℝ))
  have hE : C ⁻¹' S = E := Set.ext fun r => hkot_direction_coord_unit_iff ψ hψ e r
  have hmass : ν S = μ E := by
    change μ.map C S = μ E
    rw [Measure.map_apply hC hS, hE]
  have h := hkot_unit_restrict_eq_scaled_haar l ν (fun U => hkot_direction_coord_law_invariant k ψ hψ e U N)
  change (μ.map C).restrict S = ν S • gkktHaarVectorLaw l at h
  rw [restrict_map hC hS, hE, hmass] at h
  exact h

/-- The required coordinates exist in the actual dimension d perpendicular to a unit input
in complex dimension d+1. -/
def hkotOrthogonalCoordinates (d : ℕ) (ψ : QState (Fin (d + 1))) (hψ : Normalized ψ) :
    (ℂ ∙ (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Fin (d + 1))))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) := by
  let w : EuclideanSpace ℂ (Fin (d + 1)) := WithLp.toLp 2 ψ
  have hw : ‖w‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  have h0 : w ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hw
    exact zero_ne_one hw
  let : Fact (Module.finrank ℂ (EuclideanSpace ℂ (Fin (d + 1))) = d + 1) := ⟨by simp⟩
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton d h0).repr

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
