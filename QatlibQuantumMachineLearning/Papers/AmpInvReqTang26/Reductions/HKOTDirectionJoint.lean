/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTDirComplete

@[expose] public section

/-!
# Joint invariant-label and independent-column laws

The completed orthogonal noise is independent of every measurable
stabilizer-invariant label of the physical record. Per-column experiments
used in the proof of HKOT Theorem 2.1 therefore give genuinely independent
orthogonal Haar directions on the product of their actual record laws.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix ENNReal
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Record" => (Fin N → QState (Fin D))

/-- The joint pushforward of an invariant measured label and the completed noise
is exactly the product of the label law and the orthogonal Haar law. -/
theorem hkot_label_direction_product (k : Fin D) (l : J) (ψ : QState (Fin D))
    (hψ : Normalized ψ) (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    {L : Type} [MeasurableSpace L] (label : Record → L) (hlabel : Measurable label)
    (hInv : ∀ (T : Vec ≃ₗᵢ[ℂ] Vec), T (WithLp.toLp 2 ψ) = WithLp.toLp 2 ψ →
      ∀ r, label (hkotRotateRecords T r) = label r) :
    let μ := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)
    let γ := gkktHaarVectorLaw l
    (μ.prod γ).map (fun x => (label x.1, hkotCompletedDirection ψ hψ e x)) =
      (μ.map label).prod γ := by
  intro μ γ
  let : IsProbabilityMeasure (gkktHaarMeasurementLaw ψ) := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  let : IsProbabilityMeasure γ := ⟨gkkt_haar_vector_univ l⟩
  let : IsProbabilityMeasure (μ.map label) := inferInstance
  let F := hkotCompletedDirection (N := N) ψ hψ e
  let G (x : Record × QState J) := (label x.1, F x)
  have hF : Measurable F := hkot_completed_direction_measurable ψ hψ e
  have hG : Measurable G := (hlabel.comp measurable_fst).prodMk hF
  apply Eq.symm
  apply Measure.prod_eq
  intro s t hs ht
  let A := label ⁻¹' s
  have hA : MeasurableSet A := hlabel hs
  have hfixA : HkotInvariantRecordEvent ψ A := by
    intro T hT
    ext r
    change label (hkotRotateRecords T r) ∈ s ↔ label r ∈ s
    rw [hInv T hT]
  change ((μ.prod γ).map G) (s ×ˢ t) = (μ.map label) s * γ t
  calc
    _ = (((μ.restrict A).prod γ).map F) t := by
      rw [Measure.map_apply hG (hs.prod ht), Measure.map_apply hF ht,
        Measure.restrict_prod_eq_prod_univ, Measure.restrict_apply (hF ht)]
      congr 1
      ext x
      change (label x.1 ∈ s ∧ F x ∈ t) ↔ (F x ∈ t ∧ x.1 ∈ A ∧ x.2 ∈ Set.univ)
      simp [A, and_comm]
    _ = _ := by
      rw [hkot_completed_direction_haar_given k l ψ hψ e A hA hfixA, Measure.smul_apply,
        smul_eq_mul, Measure.map_apply hlabel hs]

/-- Embed an orthogonal coordinate vector as a physical vector of the same norm. -/
def hkotDirectionIn (ψ : QState (Fin D))
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (z : QState J) : QState (Fin D) := WithLp.ofLp (e.symm (WithLp.toLp 2 z) : Vec)

omit [DecidableEq J] in
/-- Orthogonal-coordinate embedding is measurable. -/
theorem hkot_direction_in_measurable (ψ : QState (Fin D))
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) :
    Measurable (hkotDirectionIn ψ e) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)).continuous.measurable.comp
    (measurable_subtype_coe.comp (e.symm.continuous.measurable.comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).symm.continuous.measurable))

/-- Independent actual physical column records, with independent analytic fallback draws,
produce independent Haar noise columns in their respective input-orthogonal complements. -/
theorem hkot_completed_columns_law (k : Fin D) (l : J) (ψ : Fin D → QState (Fin D))
    (hψ : ∀ i, Normalized (ψ i))
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J) :
    let γ := gkktHaarVectorLaw l
    let μ i := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw (ψ i))
    (Measure.pi (fun i => (μ i).prod γ)).map (fun (r : Fin D → Record × QState J) i =>
      hkotDirectionIn (ψ i) (e i) (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i))) =
      Measure.pi (fun i => γ.map (hkotDirectionIn (ψ i) (e i))) := by
  intro γ μ
  let : ∀ i, IsProbabilityMeasure (gkktHaarMeasurementLaw (ψ i)) :=
    fun i => ⟨gkkt_haar_measurement_univ (ψ i) (hψ i)⟩
  let : ∀ i, IsProbabilityMeasure (μ i) := fun i => by dsimp only [μ]; infer_instance
  let : IsProbabilityMeasure γ := ⟨gkkt_haar_vector_univ l⟩
  let F i := hkotDirectionIn (ψ i) (e i) ∘ hkotCompletedDirection (N := N) (ψ i) (hψ i) (e i)
  have hC i : Measurable (hkotCompletedDirection (N := N) (ψ i) (hψ i) (e i)) :=
    hkot_completed_direction_measurable (ψ i) (hψ i) (e i)
  have hT i : Measurable (hkotDirectionIn (ψ i) (e i)) := hkot_direction_in_measurable (ψ i) (e i)
  have hF i : Measurable (F i) := (hT i).comp (hC i)
  have hcol i : ((μ i).prod γ).map (F i) = γ.map (hkotDirectionIn (ψ i) (e i)) := by
    have h := hkot_completed_direction_haar_given (N := N) k l (ψ i) (hψ i) (e i) Set.univ
      MeasurableSet.univ (by intro T hT; exact Set.preimage_univ)
    have hH : ((μ i).prod γ).map (hkotCompletedDirection (ψ i) (hψ i) (e i)) = γ := by
      simpa only [Measure.restrict_univ, measure_univ, one_smul] using h
    rw [← Measure.map_map (hT i) (hC i), hH]
  let : ∀ i, IsProbabilityMeasure (((μ i).prod γ).map (F i)) :=
    fun _ => inferInstance
  change (Measure.pi (fun i => (μ i).prod γ)).map (fun r i => F i (r i)) = _
  rw [Measure.pi_map_pi (fun i => (hF i).aemeasurable)]
  congr 1
  funext i
  exact hcol i

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
