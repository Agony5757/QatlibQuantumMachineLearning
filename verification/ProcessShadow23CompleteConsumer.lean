module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.CRQPUFSecurity
import QatlibQuantumMachineLearning.Papers.ProcessShadow23.HaarConcentrationLowerBound

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ProcessShadow23
open QatlibQuantumMachineLearning.Papers.ScramblerGrad (normalizedUnitaryHaar)
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign (hsNormSq)
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator

-- Ordinary consumer check for ProcessShadow23 Sections 4–6 additions:
-- Corollary 1 counterexample & repaired end-to-end bound, Lemmas 4–8,
-- Theorems 2–4 (exact/approx 2-design & unconditional Haar concentration),
-- and CR-QPUF Protocol 2 / Algorithm 3 counterexample & repaired Theorem 5 (A & B).

example
    [MeasurableSpace (StabilizerDraw 1)] [MeasurableSingletonClass (StabilizerDraw 1)]
    [MeasurableSpace (MState (Reg 1))] [DiscreteMeasurableSpace (MState (Reg 1))]
    (S : ℕ) (hS : 1 ≤ S) (k : ℕ) (accuracy scale : ℝ) :
    let E : CPTPMap (Reg 1) (Reg 1) := CPTPMap.id
    let O : HermitianMat (Reg 1) ℂ := pauliObservable oneQubitZWord
    let exactReply : StabilizerDraw 1 → ℝ := fun draw =>
      inner ℝ O (E (stabilizerTrainingState draw)).M
    let μ := Measure.pi (fun _ : Fin S => stabilizerDrawLaw 1)
    let ν : Measure (MState (Reg 1)) :=
      Measure.map stabilizerTrainingState (stabilizerDrawLaw 1)
    (2 / 3 : ℝ) ^ S ≤
      μ.real {draw : Fin S → StabilizerDraw 1 |
        |1 / 3 - empiricalReply (fun s => stabilizerWordFeature oneQubitZWord (draw s))
            (fun s => exactReply (draw s))| = 1 / 3 ∧
        (∫ ρ, (inner ℝ O (E ρ).M -
          pauliPrediction (learnedPauliCoefficient k accuracy scale draw
            (fun s => exactReply (draw s))) ρ) ^ 2 ∂ν) = 1 / 3} ∧
    (∀ draw : Fin 1 → StabilizerDraw 1,
      (1 / 3 : ℝ) ≤ |1 / 3 - empiricalReply
        (fun s => stabilizerWordFeature oneQubitZWord (draw s))
        (fun s => exactReply (draw s))|) :=
  corollary1_tau_sq_counterexample S hS k accuracy scale

example [MeasurableSpace (StabilizerDraw 1)] [MeasurableSingletonClass (StabilizerDraw 1)] :
    let E : CPTPMap (Reg 1) (Reg 1) := CPTPMap.id
    let O : HermitianMat (Reg 1) ℂ := pauliObservable oneQubitZWord
    let exactReply : StabilizerDraw 1 → ℝ := fun draw =>
      inner ℝ O (E (stabilizerTrainingState draw)).M
    let Z : StabilizerDraw 1 → ℝ := fun draw =>
      stabilizerWordFeature oneQubitZWord draw * exactReply draw
    (∀ (τ : ℝ) (hτ : 0 ≤ τ) (draw : StabilizerDraw 1),
      (stabilizerProcessQuery O pauli_observable_opNorm_le τ hτ draw).accepts E (exactReply draw)) ∧
    (∫ draw, Z draw ∂stabilizerDrawLaw 1) = 1 / 3 ∧
    (∫ draw, (Z draw - 1 / 3) ^ 2 ∂stabilizerDrawLaw 1) = 2 / 9 :=
  corollary1_exact_oracle_single_qubit_variance

example (κ c : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] [Nonempty J]
        [MeasurableSpace (MState (Reg n))]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
        (_hPauli : ∀ site axis,
          MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
        (_hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
        (_hMeasν : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
        (E : CPTPMap (Reg n) (Reg n)) (O : J → HermitianMat (Reg n) ℂ)
        (hO : ∀ j, ‖(O j).mat‖ ≤ 1)
        {I : J → Type*} [∀ j, DecidableEq (I j)]
        (terms : ∀ j, Finset (I j))
        (sites : ∀ j, I j → Finset (Fin n))
        (localObs : ∀ j i, HermitianMat (Reg (sites j i).card) ℂ)
        (_hSites : ∀ j i, i ∈ terms j → (sites j i).card ≤ κ)
        (_hDeg : ∀ j (q : Fin n), ((terms j).filter fun i => q ∈ sites j i).card ≤ c)
        (_hEmpty : ∀ j, ((terms j).filter fun i => sites j i = ∅).card ≤ c)
        (_hExpansion : ∀ j, O j = ∑ i ∈ terms j, embedFewBody (sites j i) (localObs j i))
        (ε τ δ : ℝ) (_hn : 2 ≤ n) (_hε : 0 < ε) (_hεUpper : ε ≤ 1 / 2)
        (_hτ : 0 ≤ τ) (_hδ : 0 < δ) (_hδ1 : δ ≤ 1),
        let k := calibratedPauliDegree ε
        let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε
        let S := unbiasedStabilizerQuerySamples n k (Fintype.card J) accuracy τ δ
        let N := Fintype.card J * S
        let R := Real.exp (C * Real.log (n : ℝ) * Real.log (1 / ε))
        ∀ (draw : Ω → J → Fin S → StabilizerDraw n) (reply : Ω → J → Fin S → ℝ),
          (∀ ω j s, (stabilizerProcessQuery (O j) (hO j) τ _hτ (draw ω j s)).accepts E
            (reply ω j s)) →
          (∀ j p, pauliWeight p ≤ k →
            iIndepFun (fun s ω => stabilizerWordFeature p (draw ω j s) * reply ω j s) μ) →
          (∀ j p, pauliWeight p ≤ k → ∀ s,
            AEMeasurable (fun ω => stabilizerWordFeature p (draw ω j s) * reply ω j s) μ) →
          (∀ j p, pauliWeight p ≤ k → ∀ s,
            (∫ ω, stabilizerWordFeature p (draw ω j s) * reply ω j s ∂μ) =
              processPauliCoefficient E (O j) p * (1 / 3 : ℝ) ^ pauliWeight p) →
          let trained := fun j ω =>
            runSparsePauliTraining (terms j).toList (sites j) (localObs j) k accuracy
              ((List.finRange S).map fun s => (draw ω j s, reply ω j s))
          μ.real {ω | ∃ j, ε ^ 2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
            (predictSparsePauli (trained j ω).1
              (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 ∂ν} ≤ δ ∧
          N ≤ Fintype.card J *
            max 1 ⌈128 * (1 + τ) ^ 2 * Real.log (2 * (n : ℝ) * Fintype.card J / δ) * R⌉₊ ∧
          (∀ ω, (∑ j : J, (trained j ω).2 : ℝ) ≤ (N : ℝ) * R) ∧
          (∀ ω j (readFeature : SparsePauliWord n → ℝ),
            ((predictSparsePauli (trained j ω).1 readFeature).featureReads : ℝ) ≤ R ∧
            (predictSparsePauli (trained j ω).1 readFeature).totalOps ≤
              (k + 4) * ((k + 1) * (3 * n) ^ k) ∧
            ((predictSparsePauli (trained j ω).1 readFeature).totalOps : ℝ) ≤ R) :=
  repaired_corollary1_few_body_end_to_end κ c

example {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [MeasurableSpace S]
    (μ : Measure (Matrix.unitaryGroup (Reg n) ℂ)) [IsProbabilityMeasure μ]
    (hDesign : IsExactUnitary2Design μ)
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β : ℝ) (hτ : 0 < τ) (hτε : τ ≤ ε) (hβ : 0 ≤ β)
    (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (learner : AdaptiveUnitaryLearner n q S)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ)
    (C' : Set (Matrix.unitaryGroup (Reg n) ℂ)) (hC'Meas : MeasurableSet C')
    (hC'Prob : β ≤ μ.real C')
    (hLearn : ∀ U ∈ C', ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ qry : ProcessQuery (Reg n), qry.accepts (CPTPMap.ofUnitary U) (oracle qry)) →
      α ≤ seedMeasure.real {s | ∃ Φ, learner.output s (learner.transcript s oracle) = some Φ ∧
        diamondDistance (CPTPMap.ofUnitary U) Φ ≤ ENNReal.ofReal ε})
    (hDistMeas : MeasurableSet
      {p : Matrix.unitaryGroup (Reg n) ℂ × S | ∃ i : Fin (q + 1),
        let dist := learner.toDistinguisher ε τ hτ.le
        let qry := dist.query p.2 i fun j =>
          dist.transcript p.2 (exactOracle (depolarizingChannel n)) ⟨j.val, j.isLt.trans i.isLt⟩
        τ < |inner ℝ qry.observable ((CPTPMap.ofUnitary p.1) qry.input).M -
          inner ℝ qry.observable ((depolarizingChannel n) qry.input).M|}) :
    (2 * α - 1) * β * τ ^ 2 * ((2 : ℝ) ^ n + 1) ≤ (q : ℝ) + 1 :=
  exact_two_design_learning_lower_bound μ hDesign seedMeasure ε τ α β hτ hτε hβ hGap
    learner hTolerance C' hC'Meas hC'Prob hLearn hDistMeas

example {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [MeasurableSpace S]
    (ν : Measure (Matrix.unitaryGroup (Reg n) ℂ)) [IsProbabilityMeasure ν]
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hDesign1 : IsExactUnitary1Design ν) (hDesign2 : IsApproxUnitary2Design ν δ)
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β : ℝ) (hτ : 0 < τ) (hτε : τ ≤ ε) (hβ : 0 ≤ β)
    (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (learner : AdaptiveUnitaryLearner n q S)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ)
    (C' : Set (Matrix.unitaryGroup (Reg n) ℂ)) (hC'Meas : MeasurableSet C')
    (hC'Prob : β ≤ ν.real C')
    (hLearn : ∀ U ∈ C', ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ qry : ProcessQuery (Reg n), qry.accepts (CPTPMap.ofUnitary U) (oracle qry)) →
      α ≤ seedMeasure.real {s | ∃ Φ, learner.output s (learner.transcript s oracle) = some Φ ∧
        diamondDistance (CPTPMap.ofUnitary U) Φ ≤ ENNReal.ofReal ε})
    (hDistMeas : MeasurableSet
      {p : Matrix.unitaryGroup (Reg n) ℂ × S | ∃ i : Fin (q + 1),
        let dist := learner.toDistinguisher ε τ hτ.le
        let qry := dist.query p.2 i fun j =>
          dist.transcript p.2 (exactOracle (depolarizingChannel n)) ⟨j.val, j.isLt.trans i.isLt⟩
        τ < |inner ℝ qry.observable ((CPTPMap.ofUnitary p.1) qry.input).M -
          inner ℝ qry.observable ((depolarizingChannel n) qry.input).M|}) :
    (2 * α - 1) * β * τ ^ 2 / (1 / ((2 : ℝ) ^ n + 1) + 3 * δ) ≤ (q : ℝ) + 1 ∧
    (0 < δ → (1 / 4 : ℝ) * (2 * α - 1) * β * τ ^ 2 * min ((2 : ℝ) ^ n) (1 / δ) ≤
      (q : ℝ) + 1) :=
  approx_two_design_learning_lower_bound ν δ hδ hDesign1 hDesign2 seedMeasure ε τ α β
    hτ hτε hβ hGap learner hTolerance C' hC'Meas hC'Prob hLearn hDistMeas

example {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [MeasurableSpace S]
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β : ℝ) (hτ : 0 < τ) (hτε : τ ≤ ε) (hβ : 0 ≤ β)
    (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (learner : AdaptiveUnitaryLearner n q S)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ)
    (C' : Set (Matrix.unitaryGroup (Reg n) ℂ)) (hC'Meas : MeasurableSet C')
    (hC'Prob : β ≤ normalizedUnitaryHaar.real C')
    (hLearn : ∀ U ∈ C', ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ qry : ProcessQuery (Reg n), qry.accepts (CPTPMap.ofUnitary U) (oracle qry)) →
      α ≤ seedMeasure.real {s | ∃ Φ, learner.output s (learner.transcript s oracle) = some Φ ∧
        diamondDistance (CPTPMap.ofUnitary U) Φ ≤ ENNReal.ofReal ε})
    (hDistMeas : MeasurableSet
      {p : Matrix.unitaryGroup (Reg n) ℂ × S | ∃ i : Fin (q + 1),
        let dist := learner.toDistinguisher ε τ hτ.le
        let qry := dist.query p.2 i fun j =>
          dist.transcript p.2 (exactOracle (depolarizingChannel n)) ⟨j.val, j.isLt.trans i.isLt⟩
        τ < |inner ℝ qry.observable ((CPTPMap.ofUnitary p.1) qry.input).M -
          inner ℝ qry.observable ((depolarizingChannel n) qry.input).M|}) :
    (α - 1 / 2) * β * Real.exp ((2 : ℝ) ^ n * τ ^ 2 / 48) ≤ (q : ℝ) + 1 :=
  haar_unitary_learning_lower_bound seedMeasure ε τ α β hτ hτε hβ hGap
    learner hTolerance C' hC'Meas hC'Prob hLearn hDistMeas

example {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I)
    (U V : Matrix.unitaryGroup I ℂ) (τ : ℝ) (hτ : 0 < τ) :
    |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - inner ℝ O ((CPTPMap.ofUnitary V) ρ).M| ≤
      2 * Real.sqrt (hsNormSq ((U : Matrix I I ℂ) - (V : Matrix I I ℂ))) ∧
    normalizedUnitaryHaar.real
      {W : Matrix.unitaryGroup I ℂ |
        τ < |inner ℝ O ((CPTPMap.ofUnitary W) ρ).M - O.mat.trace.re / (Fintype.card I : ℝ)|} ≤
      2 * Real.exp (-((Fintype.card I : ℝ) * τ ^ 2 / 48)) :=
  ⟨haar_expectation_hs_lipschitz O hO ρ U V, haar_expectation_two_sided_tail_le O hO ρ τ hτ⟩

example :
    ∃ (ν : Measure Bool) (_ : IsProbabilityMeasure ν) (μ h y : Bool → ℝ),
      (∀ b, |y b - μ b| ≤ (1 / 4 : ℝ)) ∧
      (∫ b, (h b - μ b) ^ 2 ∂ν) = (1 / 4 : ℝ) ^ 2 ∧
      (∫ b, |h b - μ b| ∂ν) < (1 / 4 : ℝ) ∧
      ν.real {b | crqpufAccepts (1 / 4 : ℝ) (y b) (h b)} = (1 / 1000 : ℝ) :=
  crqpuf_average_error_boundary_counterexample (by norm_num) (by norm_num) (by norm_num)

example : crqpufAccepts (1 / 8 : ℝ) (1 / 2 + 1 / 8) (1 / 2 - 1 / 8) :=
  crqpuf_honest_completeness (μ := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)

example (κ cDeg : ℕ) :
    (∃ C : ℝ, 0 < C) ∧ (∃ C' : ℝ, 0 < C') := by
  obtain ⟨C, hC, _⟩ := repaired_crqpuf_attack_admissible_verifier.{0, 0} κ cDeg
  obtain ⟨C', hC', _⟩ := repaired_crqpuf_attack_unbiased_verifier_eps_eq_tau.{0, 0, 0} κ cDeg
  exact ⟨⟨C, hC⟩, ⟨C', hC'⟩⟩
