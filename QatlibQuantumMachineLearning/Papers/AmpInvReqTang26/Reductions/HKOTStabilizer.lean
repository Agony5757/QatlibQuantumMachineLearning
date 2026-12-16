/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarRotation
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Stabilizer invariance of physical Haar tomography records

The orthogonal-direction symmetry in Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
starts with invariance of the actual observed vectors under every known
unitary fixing the input state. This property also holds for the
complete record of independent observations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- Applying a fixed actual quantum gate to coordinate states is measurable. -/
private theorem hkot_gate_measurable (U : Matrix I I ℂ) :
    Measurable (ApplyGate U) := by
  apply Measurable.of_eval
  intro j
  unfold ApplyGate Matrix.mulVec dotProduct
  exact (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))).measurable

/-- The physical measurement law is invariant under the adjoint action of a known unitary whose
adjoint fixes the input state. -/
theorem hkot_haar_born_stabilizer (k : I) (ψ : QState I)
    (U : Matrix.unitaryGroup I ℂ) (hfix : ApplyGate (U : Matrix I I ℂ)ᴴ ψ = ψ) :
    Measure.map (ApplyGate (U : Matrix I I ℂ)ᴴ) (gkktHaarMeasurementLaw ψ) =
      gkktHaarMeasurementLaw ψ := by
  let A := ApplyGate (U : Matrix I I ℂ)ᴴ
  let μ := gkktHaarMeasurementLaw ψ
  let ν := gkktHaarVectorLaw k
  have hA : Measurable A := hkot_gate_measurable _
  have hU : (U : Matrix I I ℂ)ᴴ ∈ Matrix.unitaryGroup I ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem U.property
  have hW (v : QState I) : gkktBornWeight ψ (A v) = gkktBornWeight ψ v := by
    have hi := inner_applyGate hU v ψ
    rw [hfix] at hi
    simp only [gkktBornWeight, A, hi]
  have hν : Measure.map A ν = ν := gkkt_haar_vector_rotation U k
  have hν' : ∀ f : QState I → ℝ≥0∞, Measurable f →
      (∫⁻ v, f (A v) ∂ν) = ∫⁻ v, f v ∂ν := by
    intro f hf
    rw [← lintegral_map (μ := ν) hf hA, hν]
  change Measure.map A μ = μ
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map (μ := μ) hf hA]
  change (∫⁻ v, f (A v) ∂gkktHaarMeasurementLaw ψ) =
     ∫⁻ v, f v ∂gkktHaarMeasurementLaw ψ
  have hmeas : Measurable (fun v => f (A v)) := hf.comp hA
  rw [gkkt_haar_measurement_weighted ψ k, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_withDensity_eq_lintegral_mul (gkktHaarVectorLaw k)
      (gkkt_born_weight_measurable ψ) hmeas,
    lintegral_withDensity_eq_lintegral_mul (gkktHaarVectorLaw k)
      (gkkt_born_weight_measurable ψ) hf]
  apply congrArg ((Fintype.card I : ℝ≥0∞) • ·)
  calc
    _ = ∫⁻ v, (gkktBornWeight ψ * f) (A v) ∂ν := by
      apply lintegral_congr
      intro v
      simp only [Pi.mul_apply, hW]
    _ = _ := hν' (gkktBornWeight ψ * f) ((gkkt_born_weight_measurable ψ).mul hf)

/-- The same action preserves the joint law of all independent physical observations. -/
theorem hkot_haar_record_stabilizer (k : I) (ψ : QState I) (hψ : Normalized ψ)
    (U : Matrix.unitaryGroup I ℂ) (hfix : ApplyGate (U : Matrix I I ℂ)ᴴ ψ = ψ) (N : ℕ) :
    Measure.map (fun r : Fin N → QState I => fun i => ApplyGate (U : Matrix I I ℂ)ᴴ (r i))
      (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)) =
    Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ) := by
  let μ := gkktHaarMeasurementLaw ψ
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  rw [Measure.pi_map_pi (μ := fun _ : Fin N => μ)
    (f := fun _ => ApplyGate (U : Matrix I I ℂ)ᴴ)
    (fun _ => (hkot_gate_measurable _).aemeasurable)]
  simp only [μ, hkot_haar_born_stabilizer k ψ U hfix]

end Qatlib.Papers.AmpInvReqTang26.Reductions
