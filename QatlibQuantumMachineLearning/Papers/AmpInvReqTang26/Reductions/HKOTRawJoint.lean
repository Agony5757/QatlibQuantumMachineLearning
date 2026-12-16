/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTBorelTrialLaw

@[expose] public section

/-!
# Joint success on the two raw tomography records

[Haah, Kothari, O'Donnell and Tang](https://arxiv.org/abs/2302.14066v2),
Proposition 2.3, applies column tomography to independent preparations with
inputs `Z` and `Z Fᴴ`. Each arm may select different diagonal phases from its
own record. The Fourier comparison leaves one global phase, measured by the
projective operator error. Projecting the augmented experiments back to their
physical records preserves the joint success probability.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Rec" => (Fin D → Fin N → QState (Fin D))

local instance hkotJointEntries (D : ℕ) : MeasurableSpace (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin D → Fin D → ℂ))

/-- An entrywise Borel pair of matrix estimates has a measurable projective-error
sublevel set, including when the two estimates share the same record. -/
theorem hkot_projective_sublevel {Ω : Type*} [MeasurableSpace Ω] (a b : Ω → Mat)
    (ha : Measurable a) (hb : Measurable b) (δ : ℝ) :
    MeasurableSet {ω | projectiveOperatorError (a ω) (b ω) ≤ δ} := by
  let error : Mat × Mat → ℝ := fun z => projectiveOperatorError z.1 z.2
  let pair : Ω → Mat × Mat := fun ω => (a ω, b ω)
  have he : Measurable error := hkot_projective_entry_measurable D
  have hp : Measurable pair := ha.prodMk hb
  change MeasurableSet ((error ∘ pair) ⁻¹' Set.Iic δ)
  exact (he.comp hp) measurableSet_Iic

/-- The observable projective-error threshold is an event of the two raw records. -/
theorem hkot_two_trial_success_measurable [NeZero D] (k : Fin D)
    (Z : Matrix.unitaryGroup (Fin D) ℂ) (δ : ℝ) :
    MeasurableSet {r : Rec × Rec | projectiveOperatorError (hkotBorelTwoTrial k r).val Z.val ≤ δ} := by
  have hV : Measurable (fun r : Rec × Rec => (hkotBorelTwoTrial k r).val) :=
    measurable_subtype_coe.comp (hkot_borel_two_trial_measurable k)
  exact hkot_projective_sublevel (fun r : Rec × Rec => (hkotBorelTwoTrial k r).val)
    (fun _ => Z.val) hV measurable_const δ

/-- Independently sampling two augmented records and projecting both to their
physical marginals preserves the lower bound from a product of good events. -/
private theorem hkot_product_success {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {μ' ν' : Measure Y} {f : X → Y} (hμ : MeasurePreserving f μ μ')
    (hν : MeasurePreserving f ν ν') {S T : Set X} {B : Set (Y × Y)} (hB : MeasurableSet B)
    (hST : ∀ x ∈ S, ∀ y ∈ T, (f x, f y) ∈ B) :
    μ.real S * ν.real T ≤ (μ'.prod ν').real B := by
  rw [← (hμ.prod hν).measureReal_preimage hB.nullMeasurableSet, ← measureReal_prod_prod]
  exact measureReal_mono (fun r hr => hST r.1 hr.1 r.2 hr.2) (measure_ne_top _ _)

open scoped Matrix.Norms.L2Operator in
/-- On a pair of successful records the two diagonal alignments determine a
single global phase of the recovered unitary. -/
private theorem hkot_aligned_pair_error [NeZero D] (k : Fin D) (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (x y : Rec) (p q : Fin D → ℂ) (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hx : ‖(hkotBorelTrialEstimate k x).val - Z.val * diagonal p‖ ≤ ε)
    (hy : ‖(hkotBorelTrialEstimate k y).val - (hkotFourierInput Z).val * diagonal q‖ ≤ ε) :
    projectiveOperatorError (hkotBorelTwoTrial k (x, y)).val Z.val ≤ 25 * ε := by
  apply hkot_projective_of_alignment _ _ (p k) (hp k)
  exact (hkot_relative_phase_recovery k Z.val (hkotFourier D) (hkotBorelTrialEstimate k x).val
    (hkotBorelTrialEstimate k y).val Z.property (hkot_fourier_unitary D)
    (hkotBorelTrialEstimate k x).property (hkot_fourier_flat D) p q hp hq ε hε hx hy).2

/-- Fresh standard-basis and Fourier-prepared records achieve projective
operator error at most `25 * ε` with probability at least `(49 / 50)² = 2401 / 2500`. -/
theorem hkot_borel_two_trial_accuracy [NeZero D] (Z : Matrix.unitaryGroup (Fin D) ℂ)
    (k : Fin D) (l : J)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (eF : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (hkotFourierInput Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (hD : Fintype.card J + 1 = D) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    let N := hkotRawCopyCount D ((ε / 82) ^ 2)
    (2401 / 2500 : ℝ) ≤ ((hkotRawTrialLaw Z N).prod (hkotRawTrialLaw (hkotFourierInput Z) N)).real
      {r : (Fin D → Fin N → QState (Fin D)) × (Fin D → Fin N → QState (Fin D)) |
        projectiveOperatorError (hkotBorelTwoTrial k r).val Z.val ≤ 25 * ε} := by
  intro N
  let ZF := hkotFourierInput Z
  have hε₁ : ε ≤ 1 := hε'.trans (by norm_num)
  obtain ⟨S, _, hm, hS⟩ := hkot_borel_arm_accuracy Z k l e hD ε hε hε₁
  obtain ⟨T, _, hn, hT⟩ := hkot_borel_arm_accuracy ZF k l eF hD ε hε hε₁
  let : IsProbabilityMeasure (hkotAugTrialLaw Z l N) := hkot_aug_trial_probability Z l N
  let : IsProbabilityMeasure (hkotAugTrialLaw ZF l N) := hkot_aug_trial_probability ZF l N
  have hmass : (2401 / 2500 : ℝ) ≤ (hkotAugTrialLaw Z l N).real S * (hkotAugTrialLaw ZF l N).real T :=
    (show (2401 / 2500 : ℝ) ≤ (1 - 1 / 50) * (1 - 1 / 50) by norm_num).trans
      (mul_le_mul hm hn (by norm_num) measureReal_nonneg)
  refine hmass.trans (hkot_product_success (hkot_raw_trial_marginal Z l N)
    (hkot_raw_trial_marginal ZF l N) (hkot_two_trial_success_measurable k Z (25 * ε)) ?_)
  intro x hx y hy
  obtain ⟨p, hp, hV⟩ := hS x hx
  obtain ⟨q, hq, hG⟩ := hT y hy
  exact hkot_aligned_pair_error k Z _ _ p q hp hq ε hε.le hV hG

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
