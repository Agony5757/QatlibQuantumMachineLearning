module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.UnbiasedCorollary1
public import Mathlib.MeasureTheory.Integral.Prod

/-! Security analysis of CR-QPUF authentication Protocol 2 and Algorithm 3
(Section 6: Definition 19, Protocol 2, Algorithm 3, Theorem 5, Eqs. (118)–(119),
pp. 25–27).

This module formalizes:
1. Protocol 2's acceptance predicate `|y - y'| ≤ 2τ` and honest completeness.
2. An exact counterexample refuting the boundary step in the paper's proof of
   Theorem 5: satisfying `E[(h - μ)²] = τ²`, `E[|h - μ|] < τ` (Eq. (118)), and
   `|y - μ| ≤ τ` (Eq. (119)) does not prevent the acceptance probability
   `Pr[|y - h| ≤ 2τ]` from being an arbitrarily small `p ∈ (0, 1)`.
3. Two repaired end-to-end versions of Theorem 5 routed through Algorithm 1 and
   the repaired Corollary 1 (`repaired_corollary1_few_body_end_to_end`):
   - **Repair A** (arbitrary admissible verifier replies satisfying Eq. (119)):
     tightening Algorithm 3's accuracy parameter to `ε = c τ` (`0 < c < 1`)
     guarantees acceptance probability `≥ 1 - c²` on every good training run
     (joint success `≥ (1 - δ)(1 - c²)`).
   - **Repair B** (keeping Algorithm 3's original `ε = τ` under Assumption 1
     unbiased verifier database replies): Markov's inequality on both the
     challenge error (`|h - μ| ≤ (3/2)τ` with probability `≥ 5/9`) and the
     unbiased verifier reply (`|y - h| ≤ 2τ` conditionally with probability
     `≥ 1/3`) guarantees acceptance probability `≥ 5/27` on every good run. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath (Reg)
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Protocol 2 acceptance predicate and honest completeness -/

/-- Verification predicate of Protocol 2, Step 2(e) (p. 25): verifier `V`
accepts prover response `y'` against stored CRP value `y` iff `|y - y'| ≤ 2τ`. -/
def crqpufAccepts (τ y y' : ℝ) : Prop :=
  |y - y'| ≤ 2 * τ

/-- Honest completeness of Protocol 2 (Section 6.2, p. 25): when both the
verifier's stored value `y` and the honest prover's response `y'` are valid
`τ`-tolerant `QPStat_E` replies for the same challenge expectation `μ`,
authentication succeeds deterministically. -/
theorem crqpuf_honest_completeness {τ μ y y' : ℝ}
    (hy : |y - μ| ≤ τ) (hy' : |y' - μ| ≤ τ) :
    crqpufAccepts τ y y' := by
  unfold crqpufAccepts
  have hTri : |y - y'| ≤ |y - μ| + |μ - y'| := abs_sub_le y μ y'
  rw [abs_sub_comm μ y'] at hTri
  linarith

/-! ### Refutation of the `ε = τ` Eq. (118) boundary step in Theorem 5 -/

/-- Exact counterexample to the boundary deduction in Theorem 5 (Eqs. (118)–(119),
p. 27): for every tolerance `τ > 0` and every arbitrarily small target pass
probability `p ∈ (0, 1)`, there is a challenge probability measure `ν` on `Bool`,
an exact expectation function `μ`, a predictor `h`, and an admissible verifier
reply `y` (satisfying Eq. (119): `∀ b, |y b - μ b| ≤ τ`) such that:
- `E_ν[(h - μ)²] = τ²` (the exact `ε = τ` guarantee of Corollary 1),
- `E_ν[|h - μ|] < τ` (strictly satisfying Eq. (118)), yet
- the Protocol 2 verification pass probability is `ν.real {b | |y b - h b| ≤ 2τ} = p`. -/
theorem crqpuf_average_error_boundary_counterexample {τ p : ℝ}
    (hτ : 0 < τ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν) (μ h y : Bool → ℝ),
      (∀ b, |y b - μ b| ≤ τ) ∧
      (∫ b, (h b - μ b) ^ 2 ∂ν) = τ ^ 2 ∧
      (∫ b, |h b - μ b| ∂ν) < τ ∧
      ν.real {b | crqpufAccepts τ (y b) (h b)} = p := by
  let ν : Measure Bool := ENNReal.ofReal p • Measure.dirac false +
    ENNReal.ofReal (1 - p) • Measure.dirac true
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hProb : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_add hp0.le h1mp.le]
    norm_num
  let μ : Bool → ℝ := fun _ => 0
  let h : Bool → ℝ := fun b => if b then τ / Real.sqrt (1 - p) else 0
  let y : Bool → ℝ := fun _ => -τ
  refine ⟨ν, hProb, μ, h, y, ?_, ?_, ?_, ?_⟩
  · intro b
    simp [y, μ, abs_of_pos hτ]
  · have hInt (f : Bool → ℝ) : (∫ b, f b ∂ν) = p * f false + (1 - p) * f true := by
      have hInt1 : Integrable f (ENNReal.ofReal p • Measure.dirac false) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hInt2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac true) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      dsimp only [ν]
      rw [integral_add_measure hInt1 hInt2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0.le,
        ENNReal.toReal_ofReal h1mp.le, smul_eq_mul, smul_eq_mul]
    rw [hInt]
    simp only [h, μ, Bool.false_eq_true, ↓reduceIte, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, zero_add, div_pow, Real.sq_sqrt h1mp.le]
    field_simp [h1mp.ne']
  · have hInt (f : Bool → ℝ) : (∫ b, f b ∂ν) = p * f false + (1 - p) * f true := by
      have hInt1 : Integrable f (ENNReal.ofReal p • Measure.dirac false) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hInt2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac true) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      dsimp only [ν]
      rw [integral_add_measure hInt1 hInt2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac, ENNReal.toReal_ofReal hp0.le,
        ENNReal.toReal_ofReal h1mp.le, smul_eq_mul, smul_eq_mul]
    rw [hInt]
    simp only [h, μ, Bool.false_eq_true, ↓reduceIte, sub_zero, abs_zero, mul_zero, zero_add]
    have hSqrtPos : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1mp
    have hSqrtLt1 : Real.sqrt (1 - p) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]
      linarith
    rw [abs_of_pos (div_pos hτ hSqrtPos)]
    have hEq : (1 - p) * (τ / Real.sqrt (1 - p)) = Real.sqrt (1 - p) * τ := by
      have hSq : 1 - p = Real.sqrt (1 - p) * Real.sqrt (1 - p) := (Real.mul_self_sqrt h1mp.le).symm
      conv_lhs => arg 1; rw [hSq]
      field_simp [hSqrtPos.ne']
    rw [hEq]
    nlinarith
  · have hSet : {b : Bool | crqpufAccepts τ (y b) (h b)} = {false} := by
      ext b
      cases b with
      | false =>
        simp [crqpufAccepts, y, h, abs_of_pos hτ]
        linarith
      | true =>
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Bool.true_eq_false, iff_false,
          crqpufAccepts, y, h, ↓reduceIte, not_le]
        have hSqrtPos : 0 < Real.sqrt (1 - p) := Real.sqrt_pos.mpr h1mp
        have hSqrtLt1 : Real.sqrt (1 - p) < 1 := by
          rw [Real.sqrt_lt' zero_lt_one]
          linarith
        have hRatioGt : τ < τ / Real.sqrt (1 - p) := by
          rw [lt_div_iff₀ hSqrtPos]
          nlinarith
        have hNeg : -τ - τ / Real.sqrt (1 - p) < 0 := by linarith
        rw [abs_of_neg hNeg]
        linarith
    rw [hSet]
    simp [Measure.real, ν, ENNReal.toReal_ofReal hp0.le]

/-! ### Repair A: Markov acceptance bound and end-to-end attack for `ε = c τ` (`0 < c < 1`) -/

/-- Markov acceptance lower bound for Protocol 2: if a predictor `h` achieves
mean squared error `E_ν[(h - μ)²] ≤ (c τ)²` with `0 < c < 1`, then against any
admissible verifier database reply `y` satisfying `|y(ρ) - μ(ρ)| ≤ τ` (Eq. (119)),
the acceptance probability over `ρ ∼ ν` is at least `1 - c²`. -/
theorem crqpuf_forgery_pass_prob_ge_of_mse {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (μ h y : X → ℝ) (τ c : ℝ) (hτ : 0 < τ) (hc : 0 < c)
    (hAdmissible : ∀ x, |y x - μ x| ≤ τ)
    (hInt : Integrable (fun x => (h x - μ x) ^ 2) ν)
    (hBadMeas : MeasurableSet {x | τ < |h x - μ x|})
    (hMSE : (∫ x, (h x - μ x) ^ 2 ∂ν) ≤ (c * τ) ^ 2) :
    1 - c ^ 2 ≤ ν.real {x | crqpufAccepts τ (y x) (h x)} := by
  let bad : Set X := {x | τ < |h x - μ x|}
  have hMarkov : ν.real bad * τ ^ 2 ≤ ∫ x, (h x - μ x) ^ 2 ∂ν := calc
    ν.real bad * τ ^ 2 = ∫ _ in bad, τ ^ 2 ∂ν := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in bad, (h x - μ x) ^ 2 ∂ν := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top ν bad))
            hInt.integrableOn hBadMeas fun x hx => ?_
          change τ < |h x - μ x| at hx
          have hsq : τ ^ 2 ≤ |h x - μ x| ^ 2 := pow_le_pow_left₀ hτ.le (le_of_lt hx) 2
          simpa only [sq_abs] using hsq
    _ ≤ ∫ x, (h x - μ x) ^ 2 ∂ν :=
          setIntegral_le_integral hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hBadLe : ν.real bad ≤ c ^ 2 := by
    have h1 : ν.real bad * τ ^ 2 ≤ c ^ 2 * τ ^ 2 := by
      have hEq : (c * τ) ^ 2 = c ^ 2 * τ ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hτ)
  have hSub : badᶜ ⊆ {x | crqpufAccepts τ (y x) (h x)} := by
    intro x hx
    have hNot : ¬ τ < |h x - μ x| := hx
    push Not at hNot
    change |y x - h x| ≤ 2 * τ
    have hTri : |y x - h x| ≤ |y x - μ x| + |μ x - h x| := abs_sub_le (y x) (μ x) (h x)
    rw [abs_sub_comm (μ x) (h x)] at hTri
    linarith [hAdmissible x]
  have hCompl : ν.real badᶜ = 1 - ν.real bad := by
    rw [measureReal_compl hBadMeas, probReal_univ]
  have hGoodLe : ν.real badᶜ ≤ ν.real {x | crqpufAccepts τ (y x) (h x)} :=
    measureReal_mono hSub (measure_ne_top ν _)
  have _ := hc
  linarith

private theorem predict_sparse_pauli_measurable_and_bounded {n : ℕ}
    [MeasurableSpace (MState (Reg n))]
    (hMeasν : ∀ p : Fin n → Fin 4, Measurable (pauliStateFeature p))
    (model : List (SparsePauliWord n × ℝ)) :
    Measurable (fun ρ : MState (Reg n) =>
      (predictSparsePauli model (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ : MState (Reg n),
      |(predictSparsePauli model (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value| ≤ B := by
  induction model with
  | nil =>
    refine ⟨measurable_const, 0, le_rfl, fun _ => by simp [predictSparsePauli]⟩
  | cons hd tl ih =>
    rcases hd with ⟨w, coeff⟩
    rcases ih with ⟨hMeasTl, B, hB, hBoundTl⟩
    refine ⟨?_, |coeff| + B, by positivity, ?_⟩
    · simp only [predictSparsePauli]
      exact (measurable_const.mul (hMeasν (sparseWordToDense w))).add hMeasTl
    · intro ρ
      simp only [predictSparsePauli]
      have hFeat : |pauliStateFeature (sparseWordToDense w) ρ| ≤ 1 := by
        unfold pauliStateFeature
        exact observable_expectation_abs_le_one (pauliObservable (sparseWordToDense w)) ρ
          pauli_observable_opNorm_le
      calc
        |coeff * pauliStateFeature (sparseWordToDense w) ρ +
            (predictSparsePauli tl (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value|
            ≤ |coeff * pauliStateFeature (sparseWordToDense w) ρ| +
              |(predictSparsePauli tl (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value| :=
              abs_add_le _ _
        _ ≤ |coeff| * 1 + B := by
              rw [abs_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left hFeat (abs_nonneg _)) (hBoundTl ρ)
        _ = |coeff| + B := by ring

/-- Repaired Theorem 5 (Version A — arbitrary admissible verifier database
replies, `ε = c τ` with `0 < c < 1`): under Assumption 1 on the adversary's
training queries to the CR-QPUF `E`, for any single few-body observable `O`
(`‖O‖_∞ ≤ 1`, locality `≤ κ`, degree `≤ cDeg`), any locally Clifford-invariant
challenge distribution `ν`, and any `0 < c < 1` with `c * τ ≤ 1/2`, running
Algorithm 1 with `ε = c * τ` uses
`N ≤ max 1 ⌈128 (1 + τ)² log(2n/δ) exp(C log n log(1 / (c τ)))⌉₊` queries and
produces a sparse predictor `h_ω` such that:
1. Outside a bad training event of probability `≤ δ`, against **every**
   admissible verifier database reply `y` satisfying Eq. (119), `h_ω` passes
   Protocol 2 verification with probability `≥ 1 - c²` over `ρ ∼ ν`.
2. Whenever the joint acceptance event is measurable on `Ω × MState (Reg n)`,
   the overall acceptance probability over `(ω, ρ) ∼ μ × ν` is at least
   `(1 - δ) * (1 - c²)`. -/
theorem repaired_crqpuf_attack_admissible_verifier (κ cDeg : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
        [MeasurableSpace (MState (Reg n))]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
        (_hPauli : ∀ site axis,
          MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
        (_hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
        (_hMeasν : ∀ p : Fin n → Fin 4, Measurable (pauliStateFeature p))
        (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
        (_hMeasExp : Measurable (fun ρ : MState (Reg n) => inner ℝ O (E ρ).M))
        (terms : Finset I) (sites : I → Finset (Fin n))
        (localObs : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
        (_hSites : ∀ i ∈ terms, (sites i).card ≤ κ)
        (_hDeg : ∀ q : Fin n, (terms.filter fun i => q ∈ sites i).card ≤ cDeg)
        (_hEmpty : (terms.filter fun i => sites i = ∅).card ≤ cDeg)
        (_hExpansion : O = ∑ i ∈ terms, embedFewBody (sites i) (localObs i))
        (τ c δ : ℝ) (_hn : 2 ≤ n) (_hτ : 0 < τ) (_hc0 : 0 < c) (_hc1 : c < 1)
        (_hcτUpper : c * τ ≤ 1 / 2) (_hδ : 0 < δ) (_hδ1 : δ ≤ 1),
        let ε := c * τ
        let k := calibratedPauliDegree ε
        let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε
        let N := unbiasedStabilizerQuerySamples n k 1 accuracy τ δ
        let R := Real.exp (C * Real.log (n : ℝ) * Real.log (1 / ε))
        ∀ (draw : Ω → Fin N → StabilizerDraw n) (reply : Ω → Fin N → ℝ),
          (∀ ω s, (stabilizerProcessQuery O hO τ _hτ.le (draw ω s)).accepts E (reply ω s)) →
          (∀ p, pauliWeight p ≤ k →
            iIndepFun (fun s ω => stabilizerWordFeature p (draw ω s) * reply ω s) μ) →
          (∀ p, pauliWeight p ≤ k → ∀ s,
            AEMeasurable (fun ω => stabilizerWordFeature p (draw ω s) * reply ω s) μ) →
          (∀ p, pauliWeight p ≤ k → ∀ s,
            (∫ ω, stabilizerWordFeature p (draw ω s) * reply ω s ∂μ) =
              processPauliCoefficient E O p * (1 / 3 : ℝ) ^ pauliWeight p) →
          let trained := fun ω =>
            runSparsePauliTraining terms.toList sites localObs k accuracy
              ((List.finRange N).map fun s => (draw ω s, reply ω s))
          let predictor := fun ω (ρ : MState (Reg n)) =>
            (predictSparsePauli (trained ω).1
              (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value
          let badTrain : Set Ω :=
            {ω | ε ^ 2 < ∫ ρ, (inner ℝ O (E ρ).M - predictor ω ρ) ^ 2 ∂ν}
          μ.real badTrain ≤ δ ∧
          (∀ (y : MState (Reg n) → ℝ),
            (∀ ρ, |y ρ - inner ℝ O (E ρ).M| ≤ τ) →
            ∀ ω, ω ∉ badTrain →
              1 - c ^ 2 ≤ ν.real {ρ | crqpufAccepts τ (y ρ) (predictor ω ρ)}) ∧
          (∀ (y : MState (Reg n) → ℝ),
            (∀ ρ, |y ρ - inner ℝ O (E ρ).M| ≤ τ) →
            MeasurableSet badTrain →
            MeasurableSet {p : Ω × MState (Reg n) | crqpufAccepts τ (y p.2) (predictor p.1 p.2)} →
            (1 - δ) * (1 - c ^ 2) ≤
              (μ.prod ν).real {p : Ω × MState (Reg n) | crqpufAccepts τ (y p.2) (predictor p.1 p.2)}) ∧
          N ≤ max 1 ⌈128 * (1 + τ) ^ 2 * Real.log (2 * (n : ℝ) / δ) * R⌉₊ ∧
          (∀ ω, ((trained ω).2 : ℝ) ≤ (N : ℝ) * R) ∧
          (∀ ω (readFeature : SparsePauliWord n → ℝ),
            ((predictSparsePauli (trained ω).1 readFeature).featureReads : ℝ) ≤ R ∧
            ((predictSparsePauli (trained ω).1 readFeature).totalOps : ℝ) ≤ R) := by
  obtain ⟨C, hC, hEnd⟩ := repaired_corollary1_few_body_end_to_end κ cDeg
  refine ⟨C, hC, ?_⟩
  intro n Ω I _ _ _ μ _ ν _ hPauli hCycle hMeasν E O hO hMeasExp terms sites localObs
    hSites hDeg hEmpty hExpansion τ c δ hn hτ hc0 hc1 hcτUpper hδ hδ1
    ε k accuracy N R draw reply hReply hIndep hMeas hUnbiased trained predictor badTrain
  have hεPos : 0 < ε := mul_pos hc0 hτ
  have hMain := hEnd (J := Unit) μ ν hPauli hCycle
    (fun p => (hMeasν p).aemeasurable)
    E (fun _ => O) (fun _ => hO)
    (I := fun _ => I) (fun _ => terms) (fun _ => sites) (fun _ => localObs)
    (fun _ => hSites) (fun _ => hDeg) (fun _ => hEmpty) (fun _ => hExpansion)
    ε τ δ hn hεPos hcτUpper hτ.le hδ hδ1
    (fun ω _ s => draw ω s) (fun ω _ s => reply ω s)
    (fun ω _ s => hReply ω s)
    (fun _ p hp => hIndep p hp)
    (fun _ p hp s => hMeas p hp s)
    (fun _ p hp s => hUnbiased p hp s)
  rcases hMain with ⟨hFail, hNBound, hTrainTime, hPredTime⟩
  have hBadLe : μ.real badTrain ≤ δ := by
    have hSetEq :
        {ω : Ω | ∃ _j : Unit, ε ^ 2 < ∫ ρ, (inner ℝ O (E ρ).M -
          (predictSparsePauli
            (runSparsePauliTraining terms.toList sites localObs k accuracy
              ((List.finRange (unbiasedStabilizerQuerySamples n k (Fintype.card Unit) accuracy τ δ)).map
                fun s => (draw ω s, reply ω s))).1
            (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 ∂ν} = badTrain := by
      ext ω
      simp [badTrain, predictor, trained, N, accuracy, k, ε]
    rw [← hSetEq]
    exact hFail
  have hPassOnGood :
      ∀ (y : MState (Reg n) → ℝ),
        (∀ ρ, |y ρ - inner ℝ O (E ρ).M| ≤ τ) →
        ∀ ω, ω ∉ badTrain →
          1 - c ^ 2 ≤ ν.real {ρ | crqpufAccepts τ (y ρ) (predictor ω ρ)} := by
    intro y hy ω hω
    have hMSE' : (∫ ρ, (inner ℝ O (E ρ).M - predictor ω ρ) ^ 2 ∂ν) ≤ ε ^ 2 := by
      have hNot : ¬ ε ^ 2 < ∫ ρ, (inner ℝ O (E ρ).M - predictor ω ρ) ^ 2 ∂ν := hω
      exact le_of_not_gt hNot
    have hMSE : (∫ ρ, (predictor ω ρ - inner ℝ O (E ρ).M) ^ 2 ∂ν) ≤ (c * τ) ^ 2 := by
      have hSwap : (fun ρ => (predictor ω ρ - inner ℝ O (E ρ).M) ^ 2) =
          fun ρ => (inner ℝ O (E ρ).M - predictor ω ρ) ^ 2 := by
        funext ρ; ring
      rw [hSwap]
      exact hMSE'
    obtain ⟨hPredMeas, B, hB, hPredBound⟩ :=
      predict_sparse_pauli_measurable_and_bounded hMeasν (trained ω).1
    have hDiffMeas : Measurable (fun ρ => predictor ω ρ - inner ℝ O (E ρ).M) :=
      hPredMeas.sub hMeasExp
    have hInt : Integrable (fun ρ => (predictor ω ρ - inner ℝ O (E ρ).M) ^ 2) ν := by
      refine (integrable_const ((B + 1) ^ 2)).mono (hDiffMeas.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ρ => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      have h1 : |predictor ω ρ - inner ℝ O (E ρ).M| ≤ B + 1 := by
        calc
          |predictor ω ρ - inner ℝ O (E ρ).M|
              ≤ |predictor ω ρ| + |inner ℝ O (E ρ).M| := abs_sub _ _
          _ ≤ B + 1 := add_le_add (hPredBound ρ) (observable_expectation_abs_le_one O (E ρ) hO)
      have hSq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs] using hSq
    have hBadMeas : MeasurableSet {ρ | τ < |predictor ω ρ - inner ℝ O (E ρ).M|} :=
      measurableSet_Ioi.preimage (continuous_abs.measurable.comp hDiffMeas)
    exact crqpuf_forgery_pass_prob_ge_of_mse ν (fun ρ => inner ℝ O (E ρ).M) (predictor ω) y τ c
      hτ hc0 hy hInt hBadMeas hMSE
  refine ⟨hBadLe, hPassOnGood, ?_, ?_, ?_, ?_⟩
  · intro y hy hBadMeas hAccMeas
    let A : Set (Ω × MState (Reg n)) := {p | crqpufAccepts τ (y p.2) (predictor p.1 p.2)}
    have hProdENN :
        ENNReal.ofReal ((1 - δ) * (1 - c ^ 2)) ≤ (μ.prod ν) A := by
      rw [Measure.prod_apply hAccMeas]
      have hGoodMeas : MeasurableSet badTrainᶜ := hBadMeas.compl
      have hGoodMass : ENNReal.ofReal (1 - δ) ≤ μ badTrainᶜ := by
        have hReal : 1 - δ ≤ μ.real badTrainᶜ := by
          rw [measureReal_compl hBadMeas, probReal_univ]
          linarith
        calc
          ENNReal.ofReal (1 - δ) ≤ ENNReal.ofReal (μ.real badTrainᶜ) := ENNReal.ofReal_le_ofReal hReal
          _ = μ badTrainᶜ := ENNReal.ofReal_toReal (measure_ne_top μ _)
      have hSlice (ω : Ω) (hω : ω ∈ badTrainᶜ) :
          ENNReal.ofReal (1 - c ^ 2) ≤ ν (Prod.mk ω ⁻¹' A) := by
        have hReal := hPassOnGood y hy ω hω
        calc
          ENNReal.ofReal (1 - c ^ 2) ≤ ENNReal.ofReal (ν.real (Prod.mk ω ⁻¹' A)) :=
            ENNReal.ofReal_le_ofReal hReal
          _ = ν (Prod.mk ω ⁻¹' A) := ENNReal.ofReal_toReal (measure_ne_top ν _)
      have hNonneg1 : 0 ≤ 1 - δ := by linarith
      have hNonneg2 : 0 ≤ 1 - c ^ 2 := by nlinarith
      calc
        ENNReal.ofReal ((1 - δ) * (1 - c ^ 2))
            = ENNReal.ofReal (1 - δ) * ENNReal.ofReal (1 - c ^ 2) := ENNReal.ofReal_mul hNonneg1
        _ ≤ μ badTrainᶜ * ENNReal.ofReal (1 - c ^ 2) := by gcongr
        _ = ∫⁻ _ in badTrainᶜ, ENNReal.ofReal (1 - c ^ 2) ∂μ := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ ω in badTrainᶜ, ν (Prod.mk ω ⁻¹' A) ∂μ :=
              setLIntegral_mono_ae (Measurable.aemeasurable (measurable_measure_prodMk_left hAccMeas))
                (Filter.Eventually.of_forall fun ω hω => hSlice ω hω)
        _ ≤ ∫⁻ ω, ν (Prod.mk ω ⁻¹' A) ∂μ := setLIntegral_le_lintegral _ _
    have hToReal := ENNReal.toReal_mono (measure_ne_top (μ.prod ν) A) hProdENN
    have hNonneg : 0 ≤ (1 - δ) * (1 - c ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    rwa [ENNReal.toReal_ofReal hNonneg] at hToReal
  · simpa [N, accuracy, k, ε, R] using hNBound
  · intro ω
    simpa [trained, N, accuracy, k, ε, R] using hTrainTime ω
  · intro ω readFeature
    obtain ⟨h1, _, h3⟩ := hPredTime ω () readFeature
    exact ⟨by simpa [trained, N, accuracy, k, ε, R] using h1,
      by simpa [trained, N, accuracy, k, ε, R] using h3⟩

/-! ### Repair B: Keeping `ε = τ` under Assumption 1 unbiased verifier replies -/

/-- Conditional acceptance lower bound for a fixed challenge when the verifier's
stored CRP value `y` is both `τ`-tolerant (`|y - μ| ≤ τ`) and unbiased
(`E[y] = μ`, Assumption 1): if the adversary's prediction satisfies
`|h - μ| ≤ (3/2) τ`, then `Pr[|y - h| ≤ 2τ] ≥ 1/3`. -/
theorem crqpuf_unbiased_verifier_cond_pass_ge {Υ : Type*} [MeasurableSpace Υ]
    (μV : Measure Υ) [IsProbabilityMeasure μV]
    (y : Υ → ℝ) (μ h τ : ℝ) (hτ : 0 < τ)
    (hMeasY : Measurable y)
    (hTol : ∀ η, |y η - μ| ≤ τ)
    (hUnbiased : (∫ η, y η ∂μV) = μ)
    (hErr : |h - μ| ≤ (3 / 2 : ℝ) * τ) :
    (1 / 3 : ℝ) ≤ μV.real {η | crqpufAccepts τ (y η) h} := by
  have hYInt : Integrable y μV := by
    refine (integrable_const (|μ| + τ)).mono hMeasY.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg μ) hτ.le)]
    have h1 := hTol η
    have h2 : |y η| ≤ |y η - μ| + |μ| := by
      simpa using abs_add_le (y η - μ) μ
    linarith
  have hSubInt : Integrable (fun η => y η - μ) μV := hYInt.sub (integrable_const μ)
  rcases le_total μ h with hGe | hLe
  · -- `0 ≤ h - μ ≤ (3/2) τ`: acceptance holds whenever `y η ≥ μ - (1/2) τ`
    let Z : Υ → ℝ := fun η => τ - (y η - μ)
    have hZNonneg (η : Υ) : 0 ≤ Z η := by
      dsimp [Z]; linarith [(abs_le.mp (hTol η)).2]
    have hZInt : Integrable Z μV :=
      (integrable_const τ).sub hSubInt
    have hZMean : (∫ η, Z η ∂μV) = τ := by
      dsimp only [Z]
      rw [integral_sub (integrable_const τ) hSubInt,
        integral_sub hYInt (integrable_const μ), integral_const, integral_const, probReal_univ,
        one_smul, one_smul, hUnbiased]
      ring
    let bad : Set Υ := {η | (3 / 2 : ℝ) * τ < Z η}
    have hBadMeas : MeasurableSet bad :=
      measurableSet_Ioi.preimage (measurable_const.sub (hMeasY.sub measurable_const))
    have hMarkov : μV.real bad * ((3 / 2 : ℝ) * τ) ≤ ∫ η, Z η ∂μV := calc
      μV.real bad * ((3 / 2 : ℝ) * τ)
          = ∫ _ in bad, ((3 / 2 : ℝ) * τ) ∂μV := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ η in bad, Z η ∂μV :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hZInt.integrableOn
              hBadMeas fun η hη => le_of_lt hη
      _ ≤ ∫ η, Z η ∂μV := setIntegral_le_integral hZInt (Filter.Eventually.of_forall hZNonneg)
    have hBadLe : μV.real bad ≤ 2 / 3 := by
      rw [hZMean] at hMarkov
      nlinarith
    have hSub : badᶜ ⊆ {η | crqpufAccepts τ (y η) h} := by
      intro η hη
      have hNot : ¬ (3 / 2 : ℝ) * τ < Z η := hη
      push Not at hNot
      dsimp [Z] at hNot
      have hUpper := (abs_le.mp (hTol η)).2
      have hErrUpper := (abs_le.mp hErr).2
      change |y η - h| ≤ 2 * τ
      rw [abs_le]
      constructor <;> linarith
    have hCompl : μV.real badᶜ = 1 - μV.real bad := by
      rw [measureReal_compl hBadMeas, probReal_univ]
    have hMono : μV.real badᶜ ≤ μV.real {η | crqpufAccepts τ (y η) h} :=
      measureReal_mono hSub (measure_ne_top _ _)
    linarith
  · -- `-(3/2) τ ≤ h - μ ≤ 0`: acceptance holds whenever `y η ≤ μ + (1/2) τ`
    let Z : Υ → ℝ := fun η => τ + (y η - μ)
    have hZNonneg (η : Υ) : 0 ≤ Z η := by
      dsimp [Z]; linarith [(abs_le.mp (hTol η)).1]
    have hZInt : Integrable Z μV :=
      (integrable_const τ).add hSubInt
    have hZMean : (∫ η, Z η ∂μV) = τ := by
      dsimp only [Z]
      rw [integral_add (integrable_const τ) hSubInt,
        integral_sub hYInt (integrable_const μ), integral_const, integral_const, probReal_univ,
        one_smul, one_smul, hUnbiased]
      ring
    let bad : Set Υ := {η | (3 / 2 : ℝ) * τ < Z η}
    have hBadMeas : MeasurableSet bad :=
      measurableSet_Ioi.preimage (measurable_const.add (hMeasY.sub measurable_const))
    have hMarkov : μV.real bad * ((3 / 2 : ℝ) * τ) ≤ ∫ η, Z η ∂μV := calc
      μV.real bad * ((3 / 2 : ℝ) * τ)
          = ∫ _ in bad, ((3 / 2 : ℝ) * τ) ∂μV := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ η in bad, Z η ∂μV :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hZInt.integrableOn
              hBadMeas fun η hη => le_of_lt hη
      _ ≤ ∫ η, Z η ∂μV := setIntegral_le_integral hZInt (Filter.Eventually.of_forall hZNonneg)
    have hBadLe : μV.real bad ≤ 2 / 3 := by
      rw [hZMean] at hMarkov
      nlinarith
    have hSub : badᶜ ⊆ {η | crqpufAccepts τ (y η) h} := by
      intro η hη
      have hNot : ¬ (3 / 2 : ℝ) * τ < Z η := hη
      push Not at hNot
      dsimp [Z] at hNot
      have hLower := (abs_le.mp (hTol η)).1
      have hErrLower := (abs_le.mp hErr).1
      change |y η - h| ≤ 2 * τ
      rw [abs_le]
      constructor <;> linarith
    have hCompl : μV.real badᶜ = 1 - μV.real bad := by
      rw [measureReal_compl hBadMeas, probReal_univ]
    have hMono : μV.real badᶜ ≤ μV.real {η | crqpufAccepts τ (y η) h} :=
      measureReal_mono hSub (measure_ne_top _ _)
    linarith

/-- Joint acceptance lower bound under Assumption 1 unbiased verifier replies
with the original `ε = τ` MSE bound `E_ν[(h - μ)²] ≤ τ²`: over challenge
`ρ ∼ ν` and verifier setup noise `η ∼ μV`, the acceptance probability is at
least `(5/9) * (1/3) = 5/27`. -/
theorem crqpuf_unbiased_verifier_joint_pass_ge {X Υ : Type*}
    [MeasurableSpace X] [MeasurableSpace Υ]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (μV : Measure Υ) [IsProbabilityMeasure μV]
    (μ h : X → ℝ) (y : X → Υ → ℝ) (τ : ℝ) (hτ : 0 < τ)
    (hMeasY : ∀ x, Measurable (y x))
    (hTol : ∀ x η, |y x η - μ x| ≤ τ)
    (hUnbiased : ∀ x, (∫ η, y x η ∂μV) = μ x)
    (hInt : Integrable (fun x => (h x - μ x) ^ 2) ν)
    (hBadMeas : MeasurableSet {x | (3 / 2 : ℝ) * τ < |h x - μ x|})
    (hAccMeas : MeasurableSet {p : X × Υ | crqpufAccepts τ (y p.1 p.2) (h p.1)})
    (hMSE : (∫ x, (h x - μ x) ^ 2 ∂ν) ≤ τ ^ 2) :
    (5 / 27 : ℝ) ≤ (ν.prod μV).real {p : X × Υ | crqpufAccepts τ (y p.1 p.2) (h p.1)} := by
  let badX : Set X := {x | (3 / 2 : ℝ) * τ < |h x - μ x|}
  have hMarkovX : ν.real badX * ((3 / 2 : ℝ) * τ) ^ 2 ≤ ∫ x, (h x - μ x) ^ 2 ∂ν := calc
    ν.real badX * ((3 / 2 : ℝ) * τ) ^ 2
        = ∫ _ in badX, ((3 / 2 : ℝ) * τ) ^ 2 ∂ν := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in badX, (h x - μ x) ^ 2 ∂ν := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
            hInt.integrableOn hBadMeas fun x hx => ?_
          change (3 / 2 : ℝ) * τ < |h x - μ x| at hx
          have hsq : ((3 / 2 : ℝ) * τ) ^ 2 ≤ |h x - μ x| ^ 2 :=
            pow_le_pow_left₀ (by positivity) (le_of_lt hx) 2
          simpa only [sq_abs] using hsq
    _ ≤ ∫ x, (h x - μ x) ^ 2 ∂ν :=
          setIntegral_le_integral hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hBadXLe : ν.real badX ≤ 4 / 9 := by
    have h1 : ν.real badX * ((9 / 4 : ℝ) * τ ^ 2) ≤ 1 * τ ^ 2 := by
      have hSq : ((3 / 2 : ℝ) * τ) ^ 2 = (9 / 4 : ℝ) * τ ^ 2 := by ring
      linarith
    have h2 : ν.real badX * (9 / 4 : ℝ) ≤ 1 := by
      have hMul : (ν.real badX * (9 / 4 : ℝ)) * τ ^ 2 ≤ 1 * τ ^ 2 := by linarith
      exact le_of_mul_le_mul_right hMul (sq_pos_of_pos hτ)
    linarith
  have hGoodXGe : (5 / 9 : ℝ) ≤ ν.real badXᶜ := by
    rw [measureReal_compl hBadMeas, probReal_univ]
    linarith
  let A : Set (X × Υ) := {p | crqpufAccepts τ (y p.1 p.2) (h p.1)}
  have hENN : ENNReal.ofReal (5 / 27 : ℝ) ≤ (ν.prod μV) A := by
    rw [Measure.prod_apply hAccMeas]
    have hGoodMass : ENNReal.ofReal (5 / 9 : ℝ) ≤ ν badXᶜ := calc
      ENNReal.ofReal (5 / 9 : ℝ) ≤ ENNReal.ofReal (ν.real badXᶜ) := ENNReal.ofReal_le_ofReal hGoodXGe
      _ = ν badXᶜ := ENNReal.ofReal_toReal (measure_ne_top ν _)
    have hSlice (x : X) (hx : x ∈ badXᶜ) : ENNReal.ofReal (1 / 3 : ℝ) ≤ μV (Prod.mk x ⁻¹' A) := by
      have hErr : |h x - μ x| ≤ (3 / 2 : ℝ) * τ := le_of_not_gt hx
      have hCond := crqpuf_unbiased_verifier_cond_pass_ge μV (y x) (μ x) (h x) τ hτ (hMeasY x)
        (hTol x) (hUnbiased x) hErr
      calc
        ENNReal.ofReal (1 / 3 : ℝ) ≤ ENNReal.ofReal (μV.real (Prod.mk x ⁻¹' A)) :=
          ENNReal.ofReal_le_ofReal hCond
        _ = μV (Prod.mk x ⁻¹' A) := ENNReal.ofReal_toReal (measure_ne_top μV _)
    have hProdEq : (5 / 27 : ℝ) = (5 / 9 : ℝ) * (1 / 3 : ℝ) := by norm_num
    calc
      ENNReal.ofReal (5 / 27 : ℝ)
          = ENNReal.ofReal (5 / 9 : ℝ) * ENNReal.ofReal (1 / 3 : ℝ) := by
            rw [hProdEq, ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ν badXᶜ * ENNReal.ofReal (1 / 3 : ℝ) := by gcongr
      _ = ∫⁻ _ in badXᶜ, ENNReal.ofReal (1 / 3 : ℝ) ∂ν := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in badXᶜ, μV (Prod.mk x ⁻¹' A) ∂ν :=
            setLIntegral_mono_ae (Measurable.aemeasurable (measurable_measure_prodMk_left hAccMeas))
              (Filter.Eventually.of_forall fun x hx => hSlice x hx)
      _ ≤ ∫⁻ x, μV (Prod.mk x ⁻¹' A) ∂ν := setLIntegral_le_lintegral _ _
  have hToReal := ENNReal.toReal_mono (measure_ne_top (ν.prod μV) A) hENN
  rwa [ENNReal.toReal_ofReal (by norm_num)] at hToReal

/-- Repaired Theorem 5 (Version B — keeping Algorithm 3's original parameter
`ε = τ` with Assumption 1 unbiased verifier database replies): under
`0 < τ ≤ 1/2`, running Algorithm 1 with `ε = τ` uses
`N ≤ max 1 ⌈128 (1 + τ)² log(2n/δ) exp(C log n log(1/τ))⌉₊` queries and outside
a bad training event of probability `≤ δ` produces a sparse predictor `h_ω`
that passes Protocol 2 with probability `≥ 5/27` over `(ρ, η) ∼ ν × μV`. -/
theorem repaired_crqpuf_attack_unbiased_verifier_eps_eq_tau (κ cDeg : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {Ω Υ I : Type*} [MeasurableSpace Ω] [MeasurableSpace Υ] [DecidableEq I]
        [MeasurableSpace (MState (Reg n))]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
        (μV : Measure Υ) [IsProbabilityMeasure μV]
        (_hPauli : ∀ site axis,
          MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
        (_hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
        (_hMeasν : ∀ p : Fin n → Fin 4, Measurable (pauliStateFeature p))
        (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
        (_hMeasExp : Measurable (fun ρ : MState (Reg n) => inner ℝ O (E ρ).M))
        (terms : Finset I) (sites : I → Finset (Fin n))
        (localObs : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
        (_hSites : ∀ i ∈ terms, (sites i).card ≤ κ)
        (_hDeg : ∀ q : Fin n, (terms.filter fun i => q ∈ sites i).card ≤ cDeg)
        (_hEmpty : (terms.filter fun i => sites i = ∅).card ≤ cDeg)
        (_hExpansion : O = ∑ i ∈ terms, embedFewBody (sites i) (localObs i))
        (τ δ : ℝ) (_hn : 2 ≤ n) (_hτ : 0 < τ) (_hτUpper : τ ≤ 1 / 2)
        (_hδ : 0 < δ) (_hδ1 : δ ≤ 1),
        let k := calibratedPauliDegree τ
        let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) τ
        let N := unbiasedStabilizerQuerySamples n k 1 accuracy τ δ
        let R := Real.exp (C * Real.log (n : ℝ) * Real.log (1 / τ))
        ∀ (draw : Ω → Fin N → StabilizerDraw n) (reply : Ω → Fin N → ℝ),
          (∀ ω s, (stabilizerProcessQuery O hO τ _hτ.le (draw ω s)).accepts E (reply ω s)) →
          (∀ p, pauliWeight p ≤ k →
            iIndepFun (fun s ω => stabilizerWordFeature p (draw ω s) * reply ω s) μ) →
          (∀ p, pauliWeight p ≤ k → ∀ s,
            AEMeasurable (fun ω => stabilizerWordFeature p (draw ω s) * reply ω s) μ) →
          (∀ p, pauliWeight p ≤ k → ∀ s,
            (∫ ω, stabilizerWordFeature p (draw ω s) * reply ω s ∂μ) =
              processPauliCoefficient E O p * (1 / 3 : ℝ) ^ pauliWeight p) →
          let trained := fun ω =>
            runSparsePauliTraining terms.toList sites localObs k accuracy
              ((List.finRange N).map fun s => (draw ω s, reply ω s))
          let predictor := fun ω (ρ : MState (Reg n)) =>
            (predictSparsePauli (trained ω).1
              (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value
          let badTrain : Set Ω :=
            {ω | τ ^ 2 < ∫ ρ, (inner ℝ O (E ρ).M - predictor ω ρ) ^ 2 ∂ν}
          μ.real badTrain ≤ δ ∧
          (∀ (y : MState (Reg n) → Υ → ℝ),
            (∀ ρ, Measurable (y ρ)) →
            (∀ ρ η, |y ρ η - inner ℝ O (E ρ).M| ≤ τ) →
            (∀ ρ, (∫ η, y ρ η ∂μV) = inner ℝ O (E ρ).M) →
            ∀ ω, ω ∉ badTrain →
              MeasurableSet {p : MState (Reg n) × Υ | crqpufAccepts τ (y p.1 p.2) (predictor ω p.1)} →
              (5 / 27 : ℝ) ≤
                (ν.prod μV).real {p : MState (Reg n) × Υ | crqpufAccepts τ (y p.1 p.2) (predictor ω p.1)}) ∧
          N ≤ max 1 ⌈128 * (1 + τ) ^ 2 * Real.log (2 * (n : ℝ) / δ) * R⌉₊ ∧
          (∀ ω, ((trained ω).2 : ℝ) ≤ (N : ℝ) * R) ∧
          (∀ ω (readFeature : SparsePauliWord n → ℝ),
            ((predictSparsePauli (trained ω).1 readFeature).featureReads : ℝ) ≤ R ∧
            ((predictSparsePauli (trained ω).1 readFeature).totalOps : ℝ) ≤ R) := by
  obtain ⟨C, hC, hEnd⟩ := repaired_corollary1_few_body_end_to_end κ cDeg
  refine ⟨C, hC, ?_⟩
  intro n Ω Υ I _ _ _ _ μ _ ν _ μV _ hPauli hCycle hMeasν E O hO hMeasExp terms sites localObs
    hSites hDeg hEmpty hExpansion τ δ hn hτ hτUpper hδ hδ1
    k accuracy N R draw reply hReply hIndep hMeas hUnbiased trained predictor badTrain
  have hMain := hEnd (J := Unit) μ ν hPauli hCycle
    (fun p => (hMeasν p).aemeasurable)
    E (fun _ => O) (fun _ => hO)
    (I := fun _ => I) (fun _ => terms) (fun _ => sites) (fun _ => localObs)
    (fun _ => hSites) (fun _ => hDeg) (fun _ => hEmpty) (fun _ => hExpansion)
    τ τ δ hn hτ hτUpper hτ.le hδ hδ1
    (fun ω _ s => draw ω s) (fun ω _ s => reply ω s)
    (fun ω _ s => hReply ω s)
    (fun _ p hp => hIndep p hp)
    (fun _ p hp s => hMeas p hp s)
    (fun _ p hp s => hUnbiased p hp s)
  rcases hMain with ⟨hFail, hNBound, hTrainTime, hPredTime⟩
  have hBadLe : μ.real badTrain ≤ δ := by
    have hSetEq :
        {ω : Ω | ∃ _j : Unit, τ ^ 2 < ∫ ρ, (inner ℝ O (E ρ).M -
          (predictSparsePauli
            (runSparsePauliTraining terms.toList sites localObs k accuracy
              ((List.finRange (unbiasedStabilizerQuerySamples n k (Fintype.card Unit) accuracy τ δ)).map
                fun s => (draw ω s, reply ω s))).1
            (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 ∂ν} = badTrain := by
      ext ω
      simp [badTrain, predictor, trained, N, accuracy, k]
    rw [← hSetEq]
    exact hFail
  refine ⟨hBadLe, ?_, ?_, ?_, ?_⟩
  · intro y hMeasY hTol hUnb ω hω hAccMeas
    have hMSE' : (∫ ρ, (inner ℝ O (E ρ).M - predictor ω ρ) ^ 2 ∂ν) ≤ τ ^ 2 :=
      le_of_not_gt hω
    have hMSE : (∫ ρ, (predictor ω ρ - inner ℝ O (E ρ).M) ^ 2 ∂ν) ≤ τ ^ 2 := by
      have hSwap : (fun ρ => (predictor ω ρ - inner ℝ O (E ρ).M) ^ 2) =
          fun ρ => (inner ℝ O (E ρ).M - predictor ω ρ) ^ 2 := by
        funext ρ; ring
      rw [hSwap]
      exact hMSE'
    obtain ⟨hPredMeas, B, hB, hPredBound⟩ :=
      predict_sparse_pauli_measurable_and_bounded hMeasν (trained ω).1
    have hDiffMeas : Measurable (fun ρ => predictor ω ρ - inner ℝ O (E ρ).M) :=
      hPredMeas.sub hMeasExp
    have hInt : Integrable (fun ρ => (predictor ω ρ - inner ℝ O (E ρ).M) ^ 2) ν := by
      refine (integrable_const ((B + 1) ^ 2)).mono (hDiffMeas.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ρ => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg _)]
      have h1 : |predictor ω ρ - inner ℝ O (E ρ).M| ≤ B + 1 := by
        calc
          |predictor ω ρ - inner ℝ O (E ρ).M|
              ≤ |predictor ω ρ| + |inner ℝ O (E ρ).M| := abs_sub _ _
          _ ≤ B + 1 := add_le_add (hPredBound ρ) (observable_expectation_abs_le_one O (E ρ) hO)
      have hSq := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa only [sq_abs] using hSq
    have hBadMeas : MeasurableSet {ρ | (3 / 2 : ℝ) * τ < |predictor ω ρ - inner ℝ O (E ρ).M|} :=
      measurableSet_Ioi.preimage (continuous_abs.measurable.comp hDiffMeas)
    exact crqpuf_unbiased_verifier_joint_pass_ge ν μV (fun ρ => inner ℝ O (E ρ).M) (predictor ω)
      y τ hτ hMeasY hTol hUnb hInt hBadMeas hAccMeas hMSE
  · simpa [N, accuracy, k, R] using hNBound
  · intro ω
    simpa [trained, N, accuracy, k, R] using hTrainTime ω
  · intro ω readFeature
    obtain ⟨h1, _, h3⟩ := hPredTime ω () readFeature
    exact ⟨by simpa [trained, N, accuracy, k, R] using h1,
      by simpa [trained, N, accuracy, k, R] using h3⟩

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
