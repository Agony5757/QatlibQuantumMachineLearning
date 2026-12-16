/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTDirLaw

@[expose] public section

/-!
# Conditional Haar law on invariant record events

The orthogonal direction in Proposition 2.2 and Section 2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
remains uniformly distributed after restriction to any measurable
input-stabilizer-invariant event on which the good residual is nonzero.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CompressedQuery.CyclicRecord (matrixAction)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Record" => (Fin N → QState (Fin D))

/-- The simultaneous action of a known isometry on each observed vector. -/
def hkotRotateRecords (T : Vec ≃ₗᵢ[ℂ] Vec) (r : Record) : Record :=
  fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))

/-- The isometry acts measurably on the finite record. -/
theorem hkot_rotate_records_measurable (T : Vec ≃ₗᵢ[ℂ] Vec) :
    Measurable (hkotRotateRecords (N := N) T) := by
  apply Measurable.of_eval
  intro i
  exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)).continuous.measurable.comp
    (T.continuous.measurable.comp
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)).symm.continuous.measurable.comp
        (measurable_pi_apply i)))

/-- A physical-record event preserved by every unitary fixing the input. -/
def HkotInvariantRecordEvent (ψ : QState (Fin D)) (A : Set Record) : Prop :=
  ∀ T : Vec ≃ₗᵢ[ℂ] Vec, T (WithLp.toLp 2 ψ) = WithLp.toLp 2 ψ →
    hkotRotateRecords T ⁻¹' A = A

/-- Every orthogonal-coordinate unitary lifts to a physical record rotation fixing the input,
with the same action on the transported direction. -/
theorem hkot_direction_coord_lift (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (U : Matrix.unitaryGroup J ℂ) :
    ∃ T : Vec ≃ₗᵢ[ℂ] Vec, T (WithLp.toLp 2 ψ) = WithLp.toLp 2 ψ ∧
      ApplyGate (U : Matrix J J ℂ) ∘ hkotDirectionCoord (N := N) ψ hψ e =
        hkotDirectionCoord ψ hψ e ∘ hkotRotateRecords T := by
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
    hkot_perp_rotate_fixes K S ⟨_, mem_span_singleton_self _⟩
  refine ⟨T, hfix, ?_⟩
  funext r
  let z : Kᗮ := ⟨hkotRecordDirection ψ hψ r,
    mem_orthogonal_singleton_iff_inner_right.mpr (hkot_record_direction_orthogonal ψ hψ r).1⟩
  let z' : Kᗮ := ⟨hkotRecordDirection ψ hψ (hkotRotateRecords T r),
    mem_orthogonal_singleton_iff_inner_right.mpr
      (hkot_record_direction_orthogonal ψ hψ (hkotRotateRecords T r)).1⟩
  have hS : z' = S z := by
    apply Subtype.ext
    exact (hkot_record_direction_covariant ψ hψ T hfix r).trans
      (hkot_perp_rotate_on_orthogonal K S z)
  change WithLp.ofLp (R (e z)) = WithLp.ofLp (e z')
  rw [hS]
  change WithLp.ofLp (R (e z)) = WithLp.ofLp (e (e.symm (R (e z))))
  rw [e.apply_symm_apply]

/-- The event that the analyzed orthogonal residual is nonzero is preserved by the stabilizer. -/
theorem hkot_nonzero_direction_event_invariant (ψ : QState (Fin D)) (hψ : Normalized ψ) :
    HkotInvariantRecordEvent ψ {r : Record | hkotRecordDirection ψ hψ r ≠ 0} := by
  intro T hT
  ext r
  change hkotRecordDirection ψ hψ (hkotRotateRecords T r) ≠ 0 ↔
    hkotRecordDirection ψ hψ r ≠ 0
  rw [show hkotRecordDirection ψ hψ (hkotRotateRecords T r) = T (hkotRecordDirection ψ hψ r)
    from hkot_record_direction_covariant ψ hψ T hT r]
  simp

/-- On any measurable invariant event, the nonzero residual has precisely its event mass
times the genuine Haar sphere law in orthogonal coordinates. -/
theorem hkot_nonzero_direction_haar_given (k : Fin D) (l : J) (ψ : QState (Fin D))
    (hψ : Normalized ψ) (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (A : Set Record) (hA : MeasurableSet A) (hInv : HkotInvariantRecordEvent ψ A) :
    let μ := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)
    let B := A ∩ {r : Record | hkotRecordDirection ψ hψ r ≠ 0}
    (μ.restrict B).map (hkotDirectionCoord ψ hψ e) = μ B • gkktHaarVectorLaw l := by
  intro μ B
  let C := hkotDirectionCoord (N := N) ψ hψ e
  let p := μ B
  let : IsProbabilityMeasure (gkktHaarMeasurementLaw ψ) := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hC : Measurable C := hkot_direction_coord_measurable ψ hψ e
  have hB : MeasurableSet B := hA.inter
    ((hkot_record_direction_measurable (N := N) ψ hψ) (measurableSet_singleton (0 : Vec)).compl)
  change (μ.restrict B).map C = p • gkktHaarVectorLaw l
  by_cases hp : p = 0
  · rw [Measure.restrict_eq_zero.mpr hp, Measure.map_zero, hp, zero_smul]
  let ν := (μ.restrict B).map C
  let η := p⁻¹ • ν
  have hpTop : p ≠ ⊤ := measure_ne_top _ _
  have hη : η Set.univ = 1 := by
    change (p⁻¹ • ((μ.restrict B).map C)) Set.univ = 1
    rw [Measure.smul_apply, Measure.map_apply hC MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hp hpTop
  let : IsProbabilityMeasure η := ⟨hη⟩
  have hn : ∀ᵐ z ∂ν, Normalized z := by
    have hS : MeasurableSet {z : QState J | Normalized z} := by
      have hc : Continuous (fun z : QState J => ∑ j, ‖z j‖ ^ 2) :=
        continuous_finsetSum _ (fun j _ => (continuous_apply j).norm.pow 2)
      exact hc.measurable (measurableSet_singleton (1 : ℝ))
    change ∀ᵐ z ∂(μ.restrict B).map C, Normalized z
    rw [ae_map_iff hC.aemeasurable hS]
    filter_upwards [ae_restrict_mem hB] with r hr
    exact (hkot_direction_coord_unit_iff ψ hψ e r).2 hr.2
  have hηInv (U : Matrix.unitaryGroup J ℂ) : η.map (ApplyGate (U : Matrix J J ℂ)) = η := by
    obtain ⟨T, hT, he⟩ := hkot_direction_coord_lift (N := N) ψ hψ e U
    let F := hkotRotateRecords (N := N) T
    let V := ApplyGate (U : Matrix J J ℂ)
    have hF : Measurable F := hkot_rotate_records_measurable T
    have hV : Measurable V := by
      apply Measurable.of_eval
      intro j
      unfold V ApplyGate Matrix.mulVec dotProduct
      exact (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).measurable
    have hpre : F ⁻¹' B = B := by
      change F ⁻¹' (A ∩ {r | hkotRecordDirection ψ hψ r ≠ 0}) = _
      rw [Set.preimage_inter, hInv T hT, hkot_nonzero_direction_event_invariant ψ hψ T hT]
    have hμF : μ.map F = μ := hkot_haar_record_isometry k ψ hψ T hT N
    have hrest : (μ.restrict B).map F = μ.restrict B := by
      rw [← hpre]
      nth_rw 1 [← restrict_map hF hB]
      rw [hμF, hpre]
    change (p⁻¹ • ν).map V = p⁻¹ • ν
    rw [Measure.map_smul _ hV.aemeasurable]
    congr 1
    change ((μ.restrict B).map C).map V = (μ.restrict B).map C
    rw [Measure.map_map hV hC, he, ← Measure.map_map hC hF, hrest]
  have hhaar := gkkt_haar_sphere_law_unique l η (Measure.ae_smul_measure hn _) hηInv
  change ν = p • gkktHaarVectorLaw l
  rw [← hhaar]
  change ν = p • (p⁻¹ • ν)
  rw [smul_smul, ENNReal.mul_inv_cancel hp hpTop, one_smul]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
