/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRecordLabels
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-!
# Completing the HKOT direction without changing the good spectral estimate

A fresh orthogonal Haar draw supplies the harmless direction at a zero good
residual, and an analysis direction on failure. The completed direction has the
exact Haar law independently of every measurable input-invariant record label.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix ENNReal
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Record" => (Fin N → QState (Fin D))

/-- Complete the analysis direction at zero by borrowing a direction from the independent draw. -/
def hkotCompletedDirection (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (x : Record × QState J) : QState J := by
  classical
  exact if hkotRecordDirection ψ hψ x.1 = 0 then x.2 else hkotDirectionCoord ψ hψ e x.1

omit [DecidableEq J] in
/-- The completed direction is jointly measurable in the record and independent draw. -/
theorem hkot_completed_direction_measurable (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) :
    Measurable (hkotCompletedDirection (N := N) ψ hψ e) := by
  classical
  unfold hkotCompletedDirection
  exact Measurable.ite
    (((hkot_record_direction_measurable ψ hψ).comp measurable_fst) (measurableSet_singleton (0 : Vec)))
    measurable_snd ((hkot_direction_coord_measurable ψ hψ e).comp measurable_fst)

/-- Completing the zeros and failures with independent Haar preserves the full Haar law
on every measurable invariant event, with the exact event mass as its weight. -/
theorem hkot_completed_direction_haar_given (k : Fin D) (l : J) (ψ : QState (Fin D))
    (hψ : Normalized ψ) (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (A : Set Record) (hA : MeasurableSet A) (hInv : HkotInvariantRecordEvent ψ A) :
    let μ := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)
    let γ := gkktHaarVectorLaw l
    ((μ.restrict A).prod γ).map (hkotCompletedDirection ψ hψ e) = μ A • γ := by
  intro μ γ
  let E := {r : Record | hkotRecordDirection ψ hψ r ≠ 0}
  let B := A ∩ E
  let Z := A ∩ Eᶜ
  let C := hkotDirectionCoord (N := N) ψ hψ e
  let F := hkotCompletedDirection (N := N) ψ hψ e
  let : IsProbabilityMeasure (gkktHaarMeasurementLaw ψ) := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let : IsProbabilityMeasure γ := ⟨gkkt_haar_vector_univ l⟩
  have hE : MeasurableSet E :=
    ((hkot_record_direction_measurable ψ hψ) (measurableSet_singleton (0 : Vec))).compl
  have hB : MeasurableSet B := hA.inter hE
  have hZ : MeasurableSet Z := hA.inter hE.compl
  have hF : Measurable F := hkot_completed_direction_measurable ψ hψ e
  have hsplit : μ.restrict B + μ.restrict Z = μ.restrict A := by
    simpa only [Measure.restrict_restrict hE, Measure.restrict_restrict hE.compl, B, Z, Set.inter_comm]
      using (Measure.restrict_add_restrict_compl (μ := μ.restrict A) hE)
  have haeB : ∀ᵐ x ∂(μ.restrict B).prod γ, x.1 ∈ B :=
    (measurePreserving_fst (μ := μ.restrict B) (ν := γ)).quasiMeasurePreserving.ae (ae_restrict_mem hB)
  have haeZ : ∀ᵐ x ∂(μ.restrict Z).prod γ, x.1 ∈ Z :=
    (measurePreserving_fst (μ := μ.restrict Z) (ν := γ)).quasiMeasurePreserving.ae (ae_restrict_mem hZ)
  have mapB : ((μ.restrict B).prod γ).map F = μ B • γ := by
    calc
      _ = ((μ.restrict B).prod γ).map (C ∘ Prod.fst) := by
        apply Measure.map_congr
        filter_upwards [haeB] with x hx
        exact ite_eq_right hx.2
      _ = (μ.restrict B).map C := by
        rw [← Measure.map_map (hkot_direction_coord_measurable ψ hψ e) measurable_fst,
          (measurePreserving_fst (μ := μ.restrict B) (ν := γ)).map_eq]
      _ = _ := hkot_nonzero_direction_haar_given k l ψ hψ e A hA hInv
  have mapZ : ((μ.restrict Z).prod γ).map F = μ Z • γ := by
    calc
      _ = ((μ.restrict Z).prod γ).map Prod.snd := by
        apply Measure.map_congr
        filter_upwards [haeZ] with x hx
        exact ite_eq_left (not_not.mp hx.2)
      _ = _ := by rw [Measure.map_snd_prod, Measure.restrict_apply_univ]
  have hm : μ B + μ Z = μ A := by
    simpa only [Measure.add_apply, Measure.restrict_apply_univ]
      using congrArg (fun m : Measure Record => m Set.univ) hsplit
  calc
    ((μ.restrict A).prod γ).map F = ((μ.restrict B).prod γ + (μ.restrict Z).prod γ).map F := by
      rw [← Measure.add_prod, hsplit]
    _ = μ A • γ := by rw [Measure.map_add _ _ hF, mapB, mapZ, ← add_smul, hm]

omit [DecidableEq J] in
/-- On the actual good record, completing a zero residual keeps the exact Eq. (20)
decomposition for every supplied fallback vector. -/
theorem hkot_good_completed_decomposition (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (r : HkotGoodRecord ψ N) (z : QState J) :
    let w : Vec := WithLp.toLp 2 ψ
    let v : Vec := hkotGoodTop w ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
      (hkotGoodRecordOperator ψ r)
    let ε := hkotRecordInfidelity ψ hψ r.val
    let y : Vec := (e.symm (WithLp.toLp 2 (hkotCompletedDirection ψ hψ e (r.val, z))) :
      (ℂ ∙ w)ᗮ)
    v = (Real.sqrt (1 - ε) : ℂ) • w + (Real.sqrt ε : ℂ) • y := by
  classical
  intro w v ε y
  have hw : ‖w‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ
  have hv := hkot_good_top_spec w hw (hkotGoodRecordOperator ψ r)
  have hε : ε = 1 - ‖inner ℂ w v‖ ^ 2 := by
    change hkotRecordInfidelity ψ hψ r.val = _
    unfold hkotRecordInfidelity
    rw [dite_eq_left (show hkotRecordError ψ r.val < 1 / 2 from r.property)]
  have hrec : hkotRecordDirection ψ hψ r.val = hkotResidualDirection w v := by
    unfold hkotRecordDirection
    rw [dite_eq_left r.property]
  have hdec : v = (Real.sqrt (1 - ε) : ℂ) • w +
      (Real.sqrt ε : ℂ) • hkotRecordDirection ψ hψ r.val := by
    rw [hrec, hε]
    exact hkot_positive_residual_decomposition w v hw hv.1 hv.2.1 hv.2.2.1
  by_cases hzero : hkotRecordDirection ψ hψ r.val = 0
  · have hz : hkotOrthResidual w v = 0 := by
      by_contra h
      have hn := (hkot_residual_direction_unit w v hw h).1
      rw [← hrec, hzero, norm_zero] at hn
      exact zero_ne_one hn
    have hε0 : ε = 0 := by
      rw [hε, ← hkot_residual_norm_sq w v hw hv.1, hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [hε0] at hdec ⊢
    simpa only [Real.sqrt_zero, Complex.ofReal_zero, zero_smul] using hdec
  · have hy : y = hkotRecordDirection ψ hψ r.val := by
      unfold y hkotCompletedDirection
      rw [ite_eq_right hzero]
      change ((e.symm (e ⟨hkotRecordDirection ψ hψ r.val, _⟩) : (ℂ ∙ w)ᗮ) : Vec) = _
      rw [e.symm_apply_apply]
    rw [hy]
    exact hdec

omit [DecidableEq J] in
/-- On spectral failure the completed analysis direction is exactly the independent draw. -/
theorem hkot_completed_direction_of_bad (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (r : Record) (z : QState J) (hbad : ¬ hkotRecordError ψ r < 1 / 2) :
    hkotCompletedDirection ψ hψ e (r, z) = z := by
  classical
  unfold hkotCompletedDirection
  exact ite_eq_left (hkot_record_direction_eq_zero_of_bad ψ hψ r hbad)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
