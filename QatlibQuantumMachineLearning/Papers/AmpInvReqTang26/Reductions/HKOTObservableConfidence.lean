/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRawJoint
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRawConfidenceTail
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTConfidence

@[expose] public section

/-!
# Actual repeated observations and confidence amplification

The central observation chosen in HKOT Proposition 2.4 is Borel in the
recorded unitary estimates. It selects one already observed estimate.
On the product of complete raw two-arm records it has the source
threefold error and exponential failure bound.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N M : ℕ} {J Ω : Type} [Fintype J] [DecidableEq J] [MeasurableSpace Ω]

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "U" => Matrix.unitaryGroup (Fin D) ℂ
local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Rec" => (Fin D → Fin N → QState (Fin D))

local instance hkotConfidenceEntriesMeasurable (D : ℕ) :
    MeasurableSpace (Matrix (Fin D) (Fin D) ℂ) :=
  inferInstanceAs (MeasurableSpace (Fin D → Fin D → ℂ))

/-- A finite filter is measurable in the discrete sigma algebra if every membership event
is measurable. -/
private theorem hkot_filter_measurable {I : Type} [Fintype I] [DecidableEq I]
    (p : Ω → I → Prop) [∀ r, DecidablePred (p r)]
    (h : ∀ i, MeasurableSet {r | p r i}) :
    @Measurable Ω (Finset I) inferInstance ⊤ (fun r => Finset.univ.filter (p r)) := by
  let : MeasurableSpace (Finset I) := ⊤
  apply measurable_to_countable'
  intro s
  have heq : (fun r => Finset.univ.filter (p r)) ⁻¹' {s} =
      ⋂ i : I, {r | p r i ↔ i ∈ s} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · intro hEq i
      rw [← hEq, Finset.mem_filter]
      simp
    · intro hEq
      ext i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hEq i
  rw [heq]
  exact MeasurableSet.iInter (fun i => by
    by_cases hi : i ∈ s
    · simpa only [hi, iff_true] using h i
    · simp only [hi, iff_false]
      change MeasurableSet ({r : Ω | p r i}ᶜ)
      exact (h i).compl)

/-- The source central output uses the projective operator distance. -/
def hkotObservableCenter (v : Fin M → U) (δ : ℝ) (fallback : Fin M) : U := by
  let : PseudoMetricSpace U := hkotProjectiveMetric D
  exact hkotCenter v δ fallback

set_option maxHeartbeats 800000 in
/-- The source central estimate is Borel for the entrywise law of each observed input estimate. -/
theorem hkot_observable_center_measurable (v : Ω → Fin M → U)
    (hv : ∀ i, Measurable (fun r => v r i)) (δ : ℝ) (fallback : Fin M) :
    Measurable (fun r => hkotObservableCenter (v r) δ fallback) := by
  classical
  let : PseudoMetricSpace U := hkotProjectiveMetric D
  let : MeasurableSpace (Finset (Fin M)) := ⊤
  let : MeasurableSingletonClass (Finset (Fin M)) := ⟨fun _ => trivial⟩
  have hentry (i : Fin M) : Measurable (fun r => (v r i).val) :=
    measurable_subtype_coe.comp (hv i)
  have hnear (i : Fin M) : Measurable (fun r => hkotNeighbors (v r) (2 * δ) (v r i)) := by
    unfold hkotNeighbors
    apply hkot_filter_measurable
    intro j
    change MeasurableSet {r | projectiveOperatorError (v r j).val (v r i).val ≤ 2 * δ}
    exact hkot_projective_sublevel (fun r => (v r j).val) (fun r => (v r i).val)
      (hentry j) (hentry i) (2 * δ)
  have hcentral : Measurable (fun r => hkotCentral (v r) δ) := by
    unfold hkotCentral
    apply hkot_filter_measurable
    intro i
    have hcard := (measurable_of_countable (fun s : Finset (Fin M) => 200 * s.card)).comp (hnear i)
    exact measurableSet_le measurable_const hcard
  let pick (s : Finset (Fin M)) : Fin M := if h : s.Nonempty then s.min' h else fallback
  have hidx : Measurable (fun r => pick (hkotCentral (v r) δ)) :=
    (measurable_of_countable pick).comp hcentral
  have hall : Measurable v := Measurable.of_eval hv
  have hEval : Measurable (fun p : Fin M × (Fin M → U) => p.2 p.1) :=
    measurable_from_prod_countable_right (fun i => measurable_pi_apply i)
  have hchoose : (fun r => hkotObservableCenter (v r) δ fallback) =
      (fun r => v r (pick (hkotCentral (v r) δ))) := by
    funext r
    by_cases hc : (hkotCentral (v r) δ).Nonempty <;>
      simp [hkotObservableCenter, hkotCenter, pick, hc]
  rw [hchoose]
  exact hEval.comp (hidx.prodMk hall)

/-- Select a central observed unitary from repeated complete raw two-arm records. -/
def hkotRepeatedBorelOutput [NeZero D] (k : Fin D) (ε : ℝ) (fallback : Fin M)
    (r : Fin M → Rec × Rec) : U :=
  hkotObservableCenter (fun i => hkotBorelTwoTrial k (r i)) (25 * ε) fallback

/-- The actual confidence-boosted output on repeated raw trials is Borel. -/
theorem hkot_repeated_borel_output_measurable [NeZero D] (k : Fin D) (ε : ℝ) (fallback : Fin M) :
    Measurable (hkotRepeatedBorelOutput (N := N) k ε fallback) :=
  hkot_observable_center_measurable _ (fun i =>
    (hkot_borel_two_trial_measurable k).comp (measurable_pi_apply i)) _ _

set_option maxHeartbeats 800000 in
/-- The physically repeated two-arm experiment attains the source threefold error
with exponentially small failure on its actual raw record law. -/
theorem hkot_repeated_borel_source_accuracy [NeZero D] (Z : U) (k : Fin D) (l : J)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (eF : ∀ i, (ℂ ∙ (WithLp.toLp 2 (fun row => (hkotFourierInput Z : Mat) row i) : Vec))ᗮ
      ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (hD : Fintype.card J + 1 = D) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (fallback : Fin M) :
    let N := hkotRawCopyCount D ((ε / 82) ^ 2)
    let μ := (hkotRawTrialLaw Z N).prod (hkotRawTrialLaw (hkotFourierInput Z) N)
    (Measure.pi (fun _ : Fin M => μ)).real
      {r : Fin M → (Fin D → Fin N → QState (Fin D)) × (Fin D → Fin N → QState (Fin D)) |
        75 * ε < projectiveOperatorError (hkotRepeatedBorelOutput k ε fallback r).val Z.val} ≤
      Real.exp (-(M : ℝ) / 4) := by
  classical
  intro N μ
  let X := (Fin D → Fin N → QState (Fin D)) × (Fin D → Fin N → QState (Fin D))
  let S := {r : X | projectiveOperatorError (hkotBorelTwoTrial k r).val Z.val ≤ 25 * ε}
  let : IsProbabilityMeasure (hkotRawTrialLaw Z N) := hkot_raw_trial_probability Z N
  let : IsProbabilityMeasure (hkotRawTrialLaw (hkotFourierInput Z) N) :=
    hkot_raw_trial_probability (hkotFourierInput Z) N
  let : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  have hS : MeasurableSet S := hkot_two_trial_success_measurable (N := N) k Z (25 * ε)
  have hp : (24 / 25 : ℝ) ≤ μ.real S :=
    (show (24 / 25 : ℝ) ≤ 2401 / 2500 by norm_num).trans
      (hkot_borel_two_trial_accuracy Z k l e eF hD ε hε hε')
  have htail := hkot_raw_confidence_count μ S hS hp M
  let ν := Measure.pi (fun _ : Fin M => μ)
  have hsub : {r : Fin M → X |
      75 * ε < projectiveOperatorError (hkotRepeatedBorelOutput k ε fallback r).val Z.val} ⊆
      {r : Fin M → X | 200 * (Finset.univ.filter (fun i => r i ∈ S)).card < 101 * M} := by
    intro r hr
    let : PseudoMetricSpace U := hkotProjectiveMetric D
    let v (i : Fin M) := hkotBorelTwoTrial k (r i)
    by_contra! h
    change ¬200 * (Finset.univ.filter (fun i => r i ∈ S)).card < 101 * M at h
    have hgood : hkotNeighbors v (25 * ε) Z = Finset.univ.filter (fun i => r i ∈ S) := by
      ext i
      simp only [hkotNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hcount : 101 * M ≤ 200 * (hkotNeighbors v (25 * ε) Z).card := by
      rw [hgood]
      exact Nat.le_of_not_gt h
    have hnear := hkot_center_error v Z (25 * ε) fallback hcount
    change projectiveOperatorError (hkotRepeatedBorelOutput k ε fallback r).val Z.val ≤ 3 * (25 * ε) at hnear
    change 75 * ε < projectiveOperatorError (hkotRepeatedBorelOutput k ε fallback r).val Z.val at hr
    linarith only [hr, hnear]
  exact (measureReal_mono hsub (measure_ne_top ν _)).trans htail

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
