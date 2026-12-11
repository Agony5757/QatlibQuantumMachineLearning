module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.MeasuredPrediction
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Adaptive Pauli query lower bounds for arbitrary seed probability spaces. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21 (NonidentityPauli)
open MeasureTheory

open Classical in
/-- The adaptive lower bound for an arbitrary distribution of learner
seeds. Only the transcript decision events for the fixed admissible
oracles need to be measurable. -/
theorem measured_seed_adaptive_pauli_query_lower_bound {n t : ℕ} {S : Type*} [MeasurableSpace S]
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure] (C : Finset (NonidentityPauli n))
    (ε τ δ : ℝ) (hε : 3 * ε ∈ Set.Icc (-1 : ℝ) 1)
    (test : AdaptiveProcessTest n t S)
    (hTolerance : ∀ s i history, (test.query s i history).tolerance = τ) :
    let nullBad := {s | test.decide s (test.transcript s nullReply) = true}
    let alternativeBad := fun a => {s | test.decide s
      (test.transcript s (compatibleReply (pauliPreparation a ε hε))) = false}
    MeasurableSet nullBad → seedMeasure.real nullBad ≤ δ →
    (∀ a ∈ C, MeasurableSet (alternativeBad a)) →
    (∀ a ∈ C, seedMeasure.real (alternativeBad a) ≤ δ) →
    (C.card : ℝ) * (1 - 2 * δ) * τ^2 ≤ (t : ℝ) * (3 * ε)^2 := by
  intro nullBad alternativeBad hNullMeas hNullProb hAltMeas hAltProb
  let good a := (nullBad ∪ alternativeBad a)ᶜ
  let seen s a := ∃ i,
    let q := test.query s i fun j => test.transcript s nullReply ⟨j.val, j.isLt.trans i.isLt⟩
    ¬q.accepts (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply q)
  have hGoodMeas (a) (ha : a ∈ C) : MeasurableSet (good a) :=
    (hNullMeas.union (hAltMeas a ha)).compl
  have hGoodProb (a) (ha : a ∈ C) : 1 - 2 * δ ≤ seedMeasure.real (good a) := by
    rw [measureReal_compl (hNullMeas.union (hAltMeas a ha)), probReal_univ]
    have hu := measureReal_union_le (μ := seedMeasure) nullBad (alternativeBad a)
    linarith [hAltProb a ha]
  have hDetect (s : S) (a) (hs : s ∈ good a) : seen s a := by
    by_contra! h
    have hSame : test.transcript s (compatibleReply (pauliPreparation a ε hε)) =
        test.transcript s nullReply := by
      funext i
      apply transcript_eq_of_agreement
      intro j
      apply ite_eq_left
      by_contra hReject
      exact h ⟨j, hReject⟩
    have hBad : s ∉ nullBad ∧ s ∉ alternativeBad a := by simpa [good] using hs
    change test.decide s (test.transcript s nullReply) ≠ true ∧
      test.decide s (test.transcript s (compatibleReply (pauliPreparation a ε hε))) ≠ false at hBad
    rw [hSame] at hBad
    cases test.decide s (test.transcript s nullReply) <;> simp_all
  let number s := ∑ a ∈ C, (good a).indicator (fun _ : S => (1 : ℝ)) s
  have hPoint (s : S) : number s * τ^2 ≤ (t : ℝ) * (3 * ε)^2 := by
    let queries (i : Fin t) := test.query s i fun j =>
      test.transcript s nullReply ⟨j.val, j.isLt.trans i.isLt⟩
    let detected := C.filter (seen s)
    have hCard := pauli_separating_queries_lower_bound detected ε τ hε queries
      (fun i => hTolerance s i _) (fun a ha => (Finset.mem_filter.mp ha).2)
    have hBound : number s ≤ (detected.card : ℝ) := by
      change (∑ a ∈ C, (good a).indicator (fun _ : S => (1 : ℝ)) s) ≤ _
      have hCount : (detected.card : ℝ) = ∑ _a ∈ detected, (1 : ℝ) := by simp
      rw [hCount]
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro a _
      by_cases hs : s ∈ good a
      · rw [Set.indicator_of_mem hs, ite_eq_left (hDetect s a hs)]
      · rw [Set.indicator_of_notMem hs]
        split <;> norm_num
    exact (mul_le_mul_of_nonneg_right hBound (sq_nonneg _)).trans hCard
  have hTerm (a) (ha : a ∈ C) :
      Integrable ((good a).indicator (fun _ : S => (1 : ℝ))) seedMeasure :=
    (integrable_const _).indicator (hGoodMeas a ha)
  have hNumber : Integrable number seedMeasure := integrable_finsetSum C hTerm
  have hRate : (C.card : ℝ) * (1 - 2 * δ) ≤ ∫ s, number s ∂seedMeasure := by
    change _ ≤ ∫ s, ∑ a ∈ C, (good a).indicator (fun _ : S => (1 : ℝ)) s ∂seedMeasure
    rw [integral_finsetSum _ hTerm, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    change _ ≤ ∫ s, (good a).indicator (1 : S → ℝ) s ∂seedMeasure
    rw [integral_indicator_one (hGoodMeas a ha)]
    exact hGoodProb a ha
  calc
    _ ≤ (∫ s, number s ∂seedMeasure) * τ^2 := mul_le_mul_of_nonneg_right hRate (sq_nonneg _)
    _ = ∫ s, number s * τ^2 ∂seedMeasure := (integral_mul_const ..).symm
    _ ≤ ∫ _s : S, (t : ℝ) * (3 * ε)^2 ∂seedMeasure :=
      integral_mono (hNumber.mul_const _) (integrable_const _) hPoint
    _ = _ := by simp only [integral_const, probReal_univ, one_smul]

open Classical in
/-- The lower bound of the prediction task holds for arbitrary input and
random-seed probability spaces. The learner's own mean-square guarantee
under admissible replies implies the testing guarantee. -/
theorem measured_seed_shadow_pauli_query_lower_bound {n t : ℕ} {S X : Type*}
    [MeasurableSpace S] [MeasurableSpace X]
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (μ : Measure X) [IsProbabilityMeasure μ] (C : Finset (NonidentityPauli n))
    (ε τ δ : ℝ) (hε : 0 < ε) (hPhysical : 3 * ε ∈ Set.Icc (-1 : ℝ) 1)
    (input : X → MState (Reg n))
    (query : S → (i : Fin t) → (Fin i.val → ℝ) → ProcessQuery (Reg n))
    (predict : S → (Fin t → ℝ) → X → NonidentityPauli n → ℝ)
    (hTolerance : ∀ s i history, (query s i history).tolerance = τ) :
    let test := predictionTest μ C ε query predict
    (∀ oracle : ProcessQuery (Reg n) → ℝ,
      MeasurableSet {s | test.decide s (test.transcript s oracle) = true}) →
    (∀ (chosen : Option (NonidentityPauli n)), (∀ a, chosen = some a → a ∈ C) →
      ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ q : ProcessQuery (Reg n),
        q.accepts (CPTPMap.replacement (preparedOutput chosen ε hPhysical)) (oracle q)) →
      seedMeasure.real {s | ¬ PredictionAccurate μ C ε
        (CPTPMap.replacement (preparedOutput chosen ε hPhysical)) input
        (predict s (test.transcript s oracle))} ≤ δ) →
    (C.card : ℝ) * (1 - 2 * δ) * τ^2 ≤ (t : ℝ) * (3 * ε)^2 := by
  intro test hDecidable hGuarantee
  have hMiss (chosen : Option (NonidentityPauli n)) (hChosen : ∀ a, chosen = some a → a ∈ C)
      (oracle : ProcessQuery (Reg n) → ℝ)
      (hOracle : ∀ q : ProcessQuery (Reg n), q.accepts
        (CPTPMap.replacement (preparedOutput chosen ε hPhysical)) (oracle q)) :
      seedMeasure.real {s | test.decide s (test.transcript s oracle) ≠ chosen.isSome} ≤ δ := by
    refine (measureReal_mono ?_ (measure_ne_top seedMeasure _)).trans
      (hGuarantee chosen hChosen oracle hOracle)
    intro s hWrong hGood
    apply hWrong
    rw [Bool.eq_iff_iff]
    change decide (∃ a ∈ C, 3 * ε / 2 < ∫ x, predict s (test.transcript s oracle) x a ∂μ) =
      true ↔ _
    rw [decide_eq_true_eq]
    exact measured_predictor_detects_pauli_preparation μ C chosen hChosen ε hε hPhysical input _ hGood
  apply measured_seed_adaptive_pauli_query_lower_bound seedMeasure C ε τ δ hPhysical test hTolerance
  · exact hDecidable nullReply
  · have hNull (q : ProcessQuery (Reg n)) :
        q.accepts (CPTPMap.replacement (preparedOutput none ε hPhysical)) (nullReply q) := by
      rw [replacement_query_iff, preparedOutput, nullReply, sub_self, abs_zero]
      exact q.tolerance_nonneg
    simpa using hMiss none (by simp) nullReply hNull
  · intro a _
    have hEq : {s | test.decide s
        (test.transcript s (compatibleReply (pauliPreparation a ε hPhysical))) = false} =
        {s | test.decide s
          (test.transcript s (compatibleReply (pauliPreparation a ε hPhysical))) = true}ᶜ := by
      ext s
      change _ = false ↔ ¬ _ = true
      cases test.decide s (test.transcript s (compatibleReply (pauliPreparation a ε hPhysical))) <;> simp
    change MeasurableSet {s | test.decide s
      (test.transcript s (compatibleReply (pauliPreparation a ε hPhysical))) = false}
    rw [hEq]
    exact (hDecidable _).compl
  · intro a ha
    have hAllowed : ∀ q : ProcessQuery (Reg n),
        q.accepts (CPTPMap.replacement (preparedOutput (some a) ε hPhysical))
          (compatibleReply (pauliPreparation a ε hPhysical) q) :=
      compatible_reply_admissible _
    simpa using hMiss (some a) (by intro b hb; cases hb; exact ha) _ hAllowed

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
