module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.AdaptiveQueries
public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PredictionReduction
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! The averaged predictor reduction for a measurable input distribution. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open MeasureTheory
open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21 (NonidentityPauli)
open scoped RealInnerProductSpace

/-- The expectation of the predictor estimates its constant target with error
at most the root mean square error, for a general probability measure. -/
theorem abs_integral_sub_le_of_mean_square {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (guess : X → ℝ) (a : ℝ)
    {ε : ℝ} (hε : 0 ≤ ε) (hGuess : Integrable guess μ)
    (hSquare : Integrable (fun x => (guess x - a) ^ 2) μ)
    (hError : (∫ x, (guess x - a) ^ 2 ∂μ) ≤ ε ^ 2) :
    |(∫ x, guess x ∂μ) - a| ≤ ε := by
  have hConvex : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
    (show Even (2 : ℕ) by decide).convexOn_pow
  have hJensen := hConvex.map_integral_le (continuous_id.pow 2).continuousOn
    isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    (hGuess.sub (integrable_const a)) hSquare
  change (∫ x, guess x - a ∂μ) ^ 2 ≤ ∫ x, (guess x - a) ^ 2 ∂μ at hJensen
  rw [integral_sub hGuess (integrable_const a), integral_const, Measure.real, measure_univ,
    ENNReal.toReal_one, one_smul] at hJensen
  exact (sq_le_sq.mp (hJensen.trans hError)).trans_eq (abs_of_nonneg hε)

/-- The mean-square guarantee of Problem 2 on the input distribution and the
indicated list of Pauli observables, with explicit integrability. -/
def PredictionAccurate {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (C : Finset (NonidentityPauli n)) (ε : ℝ) (channel : CPTPMap (Reg n) (Reg n))
    (input : X → MState (Reg n)) (guess : X → NonidentityPauli n → ℝ) : Prop :=
    ∀ a ∈ C, Integrable (fun x => guess x a) μ ∧
      Integrable (fun x => (guess x a - inner ℝ (pauliObservable a.val)
        (channel (input x)).M) ^ 2) μ ∧
      (∫ x, (guess x a - inner ℝ (pauliObservable a.val)
        (channel (input x)).M) ^ 2 ∂μ) ≤ ε ^ 2

/-- The threshold test is correct whenever the hypothesis passes the
paper's distribution-averaged prediction guarantee on each selected Pauli. -/
theorem measured_predictor_detects_pauli_preparation
    {n : ℕ} {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (C : Finset (NonidentityPauli n))
    (chosen : Option (NonidentityPauli n)) (hChosen : ∀ a, chosen = some a → a ∈ C)
    (ε : ℝ) (hε : 0 < ε) (hPhysical : 3 * ε ∈ Set.Icc (-1 : ℝ) 1)
    (input : X → MState (Reg n)) (guess : X → NonidentityPauli n → ℝ)
    (hError : PredictionAccurate μ C ε
      (CPTPMap.replacement (preparedOutput chosen ε hPhysical)) input guess) :
    (∃ a ∈ C, 3 * ε / 2 < ∫ x, guess x a ∂μ) ↔ chosen.isSome = true := by
  cases chosen with
  | none =>
    constructor
    · rintro ⟨a, ha, hBig⟩
      obtain ⟨hInt, hSq, hRisk⟩ := hError a ha
      simp only [preparedOutput, depolarizing_pauli_expectation] at hSq hRisk
      have hClose := abs_integral_sub_le_of_mean_square μ
        (fun x => guess x a) 0 hε.le hInt hSq hRisk
      have hBound := (le_abs_self _).trans hClose
      linarith only [hBig, hBound, hε]
    · intro h
      cases h
  | some a =>
    obtain ⟨hInt, hSq, hRisk⟩ := hError a (hChosen a rfl)
    simp only [preparedOutput, pauli_preparation_expectation] at hSq hRisk
    have hClose := abs_integral_sub_le_of_mean_square μ
      (fun x => guess x a) (3 * ε) hε.le hInt hSq hRisk
    have hBound := (abs_le.mp hClose).1
    exact ⟨fun _ => rfl, fun _ => ⟨a, hChosen a rfl, by linarith only [hBound, hε]⟩⟩

/-- Postprocess a learner's hypothesis using an average over inputs. The query
policy is retained, so this test has the learner's original query budget. -/
noncomputable def predictionTest {n t : ℕ} {S X : Type*} [MeasurableSpace X]
    (μ : Measure X) (C : Finset (NonidentityPauli n)) (ε : ℝ)
    (query : S → (i : Fin t) → (Fin i.val → ℝ) → ProcessQuery (Reg n))
    (predict : S → (Fin t → ℝ) → X → NonidentityPauli n → ℝ) :
    AdaptiveProcessTest n t S where
  query := query
  decide s answers := by
    classical
    exact decide (∃ a ∈ C, 3 * ε / 2 < ∫ x, predict s answers x a ∂μ)

open Classical in
/-- The Pauli lower bound for Problem 2 with an arbitrary input probability
distribution and a finite weighted seed. The hypothesis is the learner's
own distribution-averaged squared error guarantee against admissible replies. -/
theorem shadow_pauli_query_lower_bound {n t : ℕ} {S X : Type*} [Fintype S] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (C : Finset (NonidentityPauli n))
    (ε τ δ : ℝ) (hε : 0 < ε) (hPhysical : 3 * ε ∈ Set.Icc (-1 : ℝ) 1)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hMass : ∑ s, p s = 1)
    (input : X → MState (Reg n))
    (query : S → (i : Fin t) → (Fin i.val → ℝ) → ProcessQuery (Reg n))
    (predict : S → (Fin t → ℝ) → X → NonidentityPauli n → ℝ)
    (hTolerance : ∀ s i history, (query s i history).tolerance = τ) :
    let test := predictionTest μ C ε query predict
    (∀ (chosen : Option (NonidentityPauli n)), (∀ a, chosen = some a → a ∈ C) →
      ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ q : ProcessQuery (Reg n),
        q.accepts (CPTPMap.replacement (preparedOutput chosen ε hPhysical)) (oracle q)) →
      (∑ s, if PredictionAccurate μ C ε
        (CPTPMap.replacement (preparedOutput chosen ε hPhysical)) input
        (predict s (test.transcript s oracle)) then 0 else p s) ≤ δ) →
    (C.card : ℝ) * (1 - 2 * δ) * τ ^ 2 ≤ (t : ℝ) * (3 * ε) ^ 2 := by
  classical
  intro test hGuarantee
  have hMiss (chosen : Option (NonidentityPauli n)) (hChosen : ∀ a, chosen = some a → a ∈ C)
      (oracle : ProcessQuery (Reg n) → ℝ)
      (hOracle : ∀ q : ProcessQuery (Reg n),
        q.accepts (CPTPMap.replacement (preparedOutput chosen ε hPhysical)) (oracle q)) :
      (∑ s, if test.decide s (test.transcript s oracle) ≠ chosen.isSome then p s else 0) ≤ δ := by
    refine (Finset.sum_le_sum fun s _ => ?_).trans (hGuarantee chosen hChosen oracle hOracle)
    split_ifs with hWrong hGood
    · exfalso
      apply hWrong
      rw [Bool.eq_iff_iff]
      change decide (∃ a ∈ C, 3 * ε / 2 < ∫ x, predict s (test.transcript s oracle) x a ∂μ) = true ↔ _
      rw [decide_eq_true_eq]
      exact measured_predictor_detects_pauli_preparation μ C chosen hChosen ε hε hPhysical input _ hGood
    · exact le_rfl
    · exact le_rfl
    · exact hp s
  apply adaptive_pauli_query_lower_bound C ε τ δ hPhysical p hp hMass test hTolerance
  · have hNull (q : ProcessQuery (Reg n)) :
        q.accepts (CPTPMap.replacement (preparedOutput none ε hPhysical)) (nullReply q) := by
      rw [replacement_query_iff, preparedOutput, nullReply, sub_self, abs_zero]
      exact q.tolerance_nonneg
    simpa using hMiss none (by simp) nullReply hNull
  · intro a ha oracle hOracle
    simpa using hMiss (some a) (by intro b hb; cases hb; exact ha) oracle hOracle

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
