module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.EndToEndAlgorithmCost

/-! Audit, counterexample, and repaired sample complexity for Corollary 1
under Assumption 1 (unbiased QPStat replies), Eqs. (53)–(57). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open MeasureTheory ProbabilityTheory
open Qatlib.Foundations.PureStateMath (Reg)
open scoped ENNReal NNReal RealInnerProductSpace Matrix.Norms.L2Operator

/-! ### Variance decomposition separating state-sampling and oracle-noise variance -/

/-- When oracle noise `η` has zero mean and is uncorrelated with the exact
random statistic `X` (as follows from conditional unbiasedness in Eq. (53)),
the total variance splits into the sampling variance of `X` plus the variance
of `η`. Even as the oracle tolerance `τ → 0` (so `η → 0`), the sampling
variance of `X` persists. -/
theorem unbiased_reply_variance_add {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X η : Ω → ℝ)
    (hX : Integrable X μ) (hη : Integrable η μ)
    (hX2 : Integrable (fun ω => X ω ^ 2) μ) (hη2 : Integrable (fun ω => η ω ^ 2) μ)
    (hXη : Integrable (fun ω => X ω * η ω) μ)
    (hMean : (∫ ω, η ω ∂μ) = 0)
    (hOrth : (∫ ω, X ω * η ω ∂μ) = 0) :
    (∫ ω, (X ω + η ω) ∂μ) = (∫ ω, X ω ∂μ) ∧
    (∫ ω, (X ω + η ω - ∫ x, (X x + η x) ∂μ) ^ 2 ∂μ) =
      (∫ ω, (X ω - ∫ x, X x ∂μ) ^ 2 ∂μ) + (∫ ω, (η ω) ^ 2 ∂μ) := by
  have hMeanEq : (∫ ω, (X ω + η ω) ∂μ) = ∫ ω, X ω ∂μ := by
    rw [integral_add hX hη, hMean, add_zero]
  refine ⟨hMeanEq, ?_⟩
  set m : ℝ := ∫ x, X x ∂μ
  rw [hMeanEq]
  have hCrossInt : Integrable (fun ω => 2 * (X ω - m) * η ω) μ := by
    have h1 : Integrable (fun ω => 2 * (X ω * η ω) - (2 * m) * η ω) μ :=
      (hXη.const_mul 2).sub (hη.const_mul (2 * m))
    refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
    ring
  have hCrossZero : (∫ ω, 2 * (X ω - m) * η ω ∂μ) = 0 := by
    have hEq : (fun ω => 2 * (X ω - m) * η ω) =
        fun ω => 2 * (X ω * η ω) - (2 * m) * η ω := by
      funext ω; ring
    rw [hEq, integral_sub (hXη.const_mul 2) (hη.const_mul (2 * m)),
      integral_const_mul, integral_const_mul, hOrth, hMean]
    ring
  have hXSub2 : Integrable (fun ω => (X ω - m) ^ 2) μ := by
    have h1 : Integrable (fun ω => X ω ^ 2 - (2 * m) * X ω + m ^ 2) μ :=
      (hX2.sub (hX.const_mul (2 * m))).add (integrable_const _)
    refine h1.congr (Filter.Eventually.of_forall fun ω => ?_)
    ring
  have hExpand : (fun ω => (X ω + η ω - m) ^ 2) =
      fun ω => ((X ω - m) ^ 2 + 2 * (X ω - m) * η ω) + (η ω) ^ 2 := by
    funext ω; ring
  have hSumInt : Integrable (fun ω => (X ω - m) ^ 2 + 2 * (X ω - m) * η ω) μ :=
    hXSub2.add hCrossInt
  calc
    (∫ ω, (X ω + η ω - m) ^ 2 ∂μ)
        = ∫ ω, ((X ω - m) ^ 2 + 2 * (X ω - m) * η ω) + (η ω) ^ 2 ∂μ := by rw [hExpand]
    _ = (∫ ω, ((X ω - m) ^ 2 + 2 * (X ω - m) * η ω) ∂μ) + (∫ ω, (η ω) ^ 2 ∂μ) :=
          integral_add hSumInt hη2
    _ = ((∫ ω, (X ω - m) ^ 2 ∂μ) + (∫ ω, 2 * (X ω - m) * η ω ∂μ)) + (∫ ω, (η ω) ^ 2 ∂μ) := by
          rw [integral_add hXSub2 hCrossInt]
    _ = (∫ ω, (X ω - m) ^ 2 ∂μ) + (∫ ω, (η ω) ^ 2 ∂μ) := by rw [hCrossZero, add_zero]

/-! ### Counterexample refuting the literal `τ²` scaling in Corollary 1, Eq. (54) -/

/-- The single-qubit Pauli-`Z` word used in the Corollary 1 counterexample. -/
def oneQubitZWord : Fin 1 → Fin 4 := fun _ => (3 : Fin 4)

private theorem oneQubitZWord_feature (draw : StabilizerDraw 1) :
    stabilizerWordFeature oneQubitZWord draw =
      if (draw 0).1 = 2 then (if (draw 0).2 then (1 : ℝ) else -1) else 0 := by
  simp only [stabilizerWordFeature, oneQubitZWord, Fin.prod_univ_one]
  rcases draw 0 with ⟨axis, sign⟩
  rw [single_qubit_stabilizer_feature 3 axis sign]
  fin_cases axis <;> cases sign <;> simp [stabilizerSign]

private theorem oneQubitZ_exact_reply (draw : StabilizerDraw 1) :
    inner ℝ (pauliObservable oneQubitZWord)
      ((CPTPMap.id : CPTPMap (Reg 1) (Reg 1)) (stabilizerTrainingState draw)).M =
      stabilizerWordFeature oneQubitZWord draw := by
  simpa using stabilizer_training_state_feature oneQubitZWord draw

private theorem oneQubitZ_process_coeff :
    processPauliCoefficient (CPTPMap.id : CPTPMap (Reg 1) (Reg 1))
        (pauliObservable oneQubitZWord) oneQubitZWord *
      (1 / 3 : ℝ) ^ pauliWeight oneQubitZWord = 1 / 3 := by
  have hRec := stabilizer_channel_recovers_pauli_coefficient
    (CPTPMap.id : CPTPMap (Reg 1) (Reg 1)) (pauliObservable oneQubitZWord) oneQubitZWord
  have hRec' :
      (∑ sample : StabilizerDraw 1,
        stabilizerWordFeature oneQubitZWord sample *
          inner ℝ (pauliObservable oneQubitZWord)
            ((CPTPMap.id : CPTPMap (Reg 1) (Reg 1)) (stabilizerTrainingState sample)).M) /
          (6 : ℝ) ^ 1 =
      processPauliCoefficient (CPTPMap.id : CPTPMap (Reg 1) (Reg 1))
        (pauliObservable oneQubitZWord) oneQubitZWord *
          (1 / 3 : ℝ) ^ pauliWeight oneQubitZWord := by
    simpa only [stabilizer_training_state_feature, pauliWeight] using hRec
  rw [← hRec']
  have hSum : (∑ draw : StabilizerDraw 1,
      stabilizerWordFeature oneQubitZWord draw *
        inner ℝ (pauliObservable oneQubitZWord)
          ((CPTPMap.id : CPTPMap (Reg 1) (Reg 1)) (stabilizerTrainingState draw)).M) = 2 := by
    simp_rw [oneQubitZ_exact_reply, oneQubitZWord_feature]
    let e : StabilizerDraw 1 ≃ Fin 3 × Bool := Equiv.funUnique (Fin 1) (Fin 3 × Bool)
    rw [Fintype.sum_equiv e (fun x : StabilizerDraw 1 =>
          (if (x 0).1 = 2 then if (x 0).2 then (1 : ℝ) else -1 else 0) *
          (if (x 0).1 = 2 then if (x 0).2 then (1 : ℝ) else -1 else 0))
        (fun c : Fin 3 × Bool =>
          (if c.1 = 2 then if c.2 then (1 : ℝ) else -1 else 0) *
          (if c.1 = 2 then if c.2 then (1 : ℝ) else -1 else 0)) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_three, Fintype.sum_bool]
  rw [hSum]
  norm_num

/-- On a single qubit with identity channel `E = id`, observable `O = Z`, and
the exact noiseless (hence unbiased for every `τ ≥ 0`) oracle
`y(ρ) = tr(Z ρ)`, the single-sample statistic `Z_l = tr(Z ρ_l) y_l` has mean
`1/3` and sampling variance `2/9`, completely independent of `τ`. -/
theorem corollary1_exact_oracle_single_qubit_variance
    [MeasurableSpace (StabilizerDraw 1)] [MeasurableSingletonClass (StabilizerDraw 1)] :
    let E : CPTPMap (Reg 1) (Reg 1) := CPTPMap.id
    let O : HermitianMat (Reg 1) ℂ := pauliObservable oneQubitZWord
    let Z : StabilizerDraw 1 → ℝ := fun draw =>
      stabilizerWordFeature oneQubitZWord draw *
        inner ℝ O (E (stabilizerTrainingState draw)).M
    (∀ (τ : ℝ) (hτ : 0 ≤ τ) (draw : StabilizerDraw 1),
      (stabilizerProcessQuery O pauli_observable_opNorm_le τ hτ draw).accepts E
        (inner ℝ O (E (stabilizerTrainingState draw)).M)) ∧
    (∫ draw, Z draw ∂(stabilizerDrawLaw 1)) = 1 / 3 ∧
    (∫ draw, (Z draw - 1 / 3) ^ 2 ∂(stabilizerDrawLaw 1)) = 2 / 9 := by
  intro E O Z
  refine ⟨?_, ?_, ?_⟩
  · intro τ hτ draw
    simp [ProcessQuery.accepts, stabilizerProcessQuery, hτ]
  · rw [integral_stabilizer_draw]
    have hRec := stabilizer_channel_recovers_pauli_coefficient E O oneQubitZWord
    calc
      (∑ draw : StabilizerDraw 1, Z draw) / (6 : ℝ) ^ 1 =
          processPauliCoefficient E O oneQubitZWord * (1 / 3 : ℝ) ^ pauliWeight oneQubitZWord := by
        simpa only [Z, stabilizer_training_state_feature, pauliWeight] using hRec
      _ = 1 / 3 := oneQubitZ_process_coeff
  · rw [integral_stabilizer_draw]
    have hVal (draw : StabilizerDraw 1) :
        (Z draw - 1 / 3) ^ 2 =
          ((if (draw 0).1 = 2 then (1 : ℝ) else 0) - 1 / 3) ^ 2 := by
      dsimp only [Z, E, O]
      rw [oneQubitZ_exact_reply, oneQubitZWord_feature]
      rcases draw 0 with ⟨axis, sign⟩
      fin_cases axis <;> cases sign <;> norm_num
    simp_rw [hVal]
    let e : StabilizerDraw 1 ≃ Fin 3 × Bool := Equiv.funUnique (Fin 1) (Fin 3 × Bool)
    have hSum : (∑ draw : StabilizerDraw 1,
        ((if (draw 0).1 = 2 then (1 : ℝ) else 0) - 1 / 3) ^ 2) = 4 / 3 := by
      rw [Fintype.sum_equiv e (fun draw : StabilizerDraw 1 =>
            ((if (draw 0).1 = 2 then (1 : ℝ) else 0) - 1 / 3) ^ 2)
          (fun c : Fin 3 × Bool =>
            ((if c.1 = 2 then (1 : ℝ) else 0) - 1 / 3) ^ 2) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_three, Fintype.sum_bool]
    rw [hSum]
    norm_num

/-- Concrete refutation of the literal `τ²` query-count scaling in Corollary 1,
Eq. (54), for both single-coefficient estimation (Eq. (57)) and full Algorithm 1
prediction error (Problem 2). With `n = 1`, `E = id`, `O = Z`, target law
`D = stab₁`, and the exact noiseless (unbiased for every `τ ≥ 0`) oracle:
1. For any `S ≥ 1`, all `S` draws are transverse (`X`/`Y` eigenstates) with
   probability `(2/3)^S`, forcing `x̂_Z(Z) = 0` (`|x_Z(Z) - x̂_Z(Z)| = 1/3`)
   and forcing Algorithm 1 to output the identically zero predictor `h ≡ 0`,
   whose mean-square prediction error on `D = stab₁` is `1/3`.
2. At `S = 1`, `|x_Z(Z) - x̂_Z(Z)| ≥ 1/3` holds deterministically (with
   probability `1`), so for any `0 < ε̃ < 1/3` and `0 < ε < 1/√3`, no bound of
   the form `N = O(τ² · f(n, M, ε, δ))` that drops to `N ≤ 1` as `τ → 0⁺` can
   succeed with probability `> 1/3`. -/
theorem corollary1_tau_sq_counterexample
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
        (fun s => exactReply (draw s))|) := by
  intro E O exactReply μ ν
  have hSpos : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp (by omega)
  let T : Set (StabilizerDraw 1) := {d | (d 0).1 ≠ 2}
  let allT : Set (Fin S → StabilizerDraw 1) := Set.univ.pi (fun _ => T)
  have hTProb : (stabilizerDrawLaw 1) T = ENNReal.ofReal (2 / 3 : ℝ) := by
    rw [stabilizerDrawLaw, Measure.smul_apply, Measure.count_apply (Set.to_countable _).measurableSet]
    have hFin : (Finset.univ.filter (fun d : StabilizerDraw 1 => (d 0).1 ≠ 2)).card = 4 := by
      let e : StabilizerDraw 1 ≃ Fin 3 × Bool := Equiv.funUnique (Fin 1) (Fin 3 × Bool)
      have hEq : (Finset.univ.filter (fun d : StabilizerDraw 1 => (d 0).1 ≠ 2)).card =
          (Finset.univ.filter (fun c : Fin 3 × Bool => c.1 ≠ 2)).card := by
        refine Finset.card_bij (fun d _ => e d) (fun d hd => ?_) (fun d₁ _ d₂ _ h => e.injective h)
          (fun c hc => ⟨e.symm c, ?_, e.apply_symm_apply c⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          exact hd
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc
      rw [hEq]
      decide
    have hSet : T = ((Finset.univ.filter (fun d : StabilizerDraw 1 => (d 0).1 ≠ 2) :
        Finset (StabilizerDraw 1)) : Set (StabilizerDraw 1)) := by
      ext d; simp [T]
    have hCard : T.encard = 4 := by
      rw [hSet, Set.encard_coe_eq_coe_finsetCard, hFin]
      rfl
    rw [hCard, pow_one, smul_eq_mul]
    rw [show (2 / 3 : ℝ) = (4 : ℝ) / 6 by norm_num,
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 6)]
    simp [div_eq_mul_inv, mul_comm]
  have hAllTProb : μ.real allT = (2 / 3 : ℝ) ^ S := by
    rw [Measure.real, Measure.pi_pi]
    simp_rw [hTProb]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (by norm_num),
      ENNReal.toReal_ofReal (by positivity)]
  have hZeroMSE : (∫ ρ, (inner ℝ O (E ρ).M - 0) ^ 2 ∂ν) = 1 / 3 := by
    have hMeasState : Measurable (stabilizerTrainingState (n := 1)) := Measurable.of_discrete
    have hMeasFun : StronglyMeasurable (fun ρ : MState (Reg 1) => (inner ℝ O (E ρ).M - 0) ^ 2) :=
      (Measurable.of_discrete).stronglyMeasurable
    rw [integral_map hMeasState.aemeasurable hMeasFun.aestronglyMeasurable, integral_stabilizer_draw]
    have hSq (d : StabilizerDraw 1) :
        (inner ℝ O (E (stabilizerTrainingState d)).M - 0) ^ 2 =
          if (d 0).1 = 2 then (1 : ℝ) else 0 := by
      dsimp only [E, O]
      rw [sub_zero, oneQubitZ_exact_reply, oneQubitZWord_feature]
      rcases d 0 with ⟨axis, sign⟩
      fin_cases axis <;> cases sign <;> norm_num
    simp_rw [hSq]
    let e : StabilizerDraw 1 ≃ Fin 3 × Bool := Equiv.funUnique (Fin 1) (Fin 3 × Bool)
    have hSum : (∑ d : StabilizerDraw 1, if (d 0).1 = 2 then (1 : ℝ) else 0) = 2 := by
      rw [Fintype.sum_equiv e (fun d : StabilizerDraw 1 => if (d 0).1 = 2 then (1 : ℝ) else 0)
        (fun c : Fin 3 × Bool => if c.1 = 2 then (1 : ℝ) else 0) (fun _ => rfl),
        Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_three, Fintype.sum_bool]
    rw [hSum]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [← hAllTProb]
    apply measureReal_mono _ (measure_ne_top μ _)
    intro draw hDraw
    have hReplyZero (s : Fin S) : exactReply (draw s) = 0 := by
      have hs : (draw s 0).1 ≠ 2 := hDraw s (Set.mem_univ s)
      dsimp only [exactReply, E, O]
      rw [oneQubitZ_exact_reply, oneQubitZWord_feature, ite_eq_right hs]
    have hEmpZero (f : Fin S → ℝ) : empiricalReply f (fun s => exactReply (draw s)) = 0 := by
      simp [empiricalReply, hReplyZero]
    refine ⟨?_, ?_⟩
    · rw [hEmpZero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    · have hPredZero (ρ : MState (Reg 1)) :
          pauliPrediction (learnedPauliCoefficient k accuracy scale draw
            (fun s => exactReply (draw s))) ρ = 0 := by
        unfold pauliPrediction
        apply Finset.sum_eq_zero
        intro p _
        have hCoeffZero : learnedPauliCoefficient k accuracy scale draw
            (fun s => exactReply (draw s)) p = 0 := by
          unfold learnedPauliCoefficient
          split_ifs
          · unfold thresholdedPauliEstimate
            rw [hEmpZero]
            dsimp only
            split_ifs <;> ring
          · rfl
        rw [hCoeffZero, zero_mul]
      simp_rw [hPredZero]
      exact hZeroMSE
  · intro draw
    have hCard : (Fintype.card (Fin 1) : ℝ) = 1 := by simp
    dsimp only [empiricalReply, exactReply, E, O]
    rw [Fin.sum_univ_one, hCard, div_one, oneQubitZ_exact_reply, oneQubitZWord_feature]
    rcases draw 0 0 with ⟨axis, sign⟩
    fin_cases axis <;> cases sign <;> norm_num

/-! ### Repaired Corollary 1 under Assumption 1 (independent unbiased replies) -/

/-- Hoeffding concentration for independent statistics bounded by `B > 0`. -/
theorem bounded_empirical_mean_deviation_le {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [Nonempty S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : S → Ω → ℝ) (B : ℝ) (hB : 0 < B)
    (hIndep : iIndepFun X μ) (hMeasurable : ∀ s, AEMeasurable (X s) μ)
    (hBounded : ∀ s, ∀ᵐ ω ∂μ, |X s ω| ≤ B) (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ s, X s ω) / Fintype.card S -
      (∑ s, ∫ x, X s x ∂μ) / Fintype.card S|} ≤
        2 * Real.exp (-(Fintype.card S : ℝ) * t ^ 2 / (2 * B ^ 2)) := by
  let X' : S → Ω → ℝ := fun s ω => X s ω / B
  have hIndep' : iIndepFun X' μ :=
    hIndep.comp (fun _ x => x / B) (fun _ => by fun_prop)
  have hMeas' (s : S) : AEMeasurable (X' s) μ := (hMeasurable s).div_const B
  have hBdd' (s : S) : ∀ᵐ ω ∂μ, |X' s ω| ≤ 1 := by
    filter_upwards [hBounded s] with ω hω
    dsimp only [X']
    rw [abs_div, abs_of_pos hB, div_le_one hB]
    exact hω
  have hMain := empirical_mean_deviation_le μ X' hIndep' hMeas' hBdd' (t / B)
    (div_nonneg ht hB.le)
  have hSetEq :
      {ω | t ≤ |(∑ s, X s ω) / Fintype.card S - (∑ s, ∫ x, X s x ∂μ) / Fintype.card S|} =
      {ω | t / B ≤ |(∑ s, X' s ω) / Fintype.card S -
        (∑ s, ∫ x, X' s x ∂μ) / Fintype.card S|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, X']
    have h1 : (∑ s, X s ω / B) / Fintype.card S =
        ((∑ s, X s ω) / Fintype.card S) / B := by
      rw [← Finset.sum_div, div_right_comm]
    have h2 : (∑ s, ∫ x, X s x / B ∂μ) / Fintype.card S =
        ((∑ s, ∫ x, X s x ∂μ) / Fintype.card S) / B := by
      simp_rw [integral_div]
      rw [← Finset.sum_div, div_right_comm]
    rw [h1, h2]
    rw [← sub_div ((∑ s, X s ω) / ↑(Fintype.card S))
      ((∑ s, ∫ x, X s x ∂μ) / ↑(Fintype.card S)) B, abs_div, abs_of_pos hB,
      div_le_div_iff_of_pos_right hB]
  rw [hSetEq]
  refine hMain.trans_eq ?_
  congr 2
  field_simp [hB.ne']

/-- Repaired per-observable stabilizer training failure bound under Assumption 1:
when the `|S|` query pairs `(draw s, reply s)` are independent across `s : S`,
each reply satisfies Definition 17 at tolerance `τ ≥ 0`, and each weighted reply
`tr(P ρ_s) y_s` is unbiased (Assumption 1, Eqs. (53) and (56)), the empirical
estimates concentrate within `accuracy` without requiring `τ < accuracy`, at
the true variance proxy `(1 + τ)²` rather than `τ²`. -/
theorem unbiased_stabilizer_training_failure_le {Ω S L : Type*} {n : ℕ}
    [MeasurableSpace Ω] [Fintype S] [Nonempty S] [Fintype L]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (p : L → Fin n → Fin 4) (draw : Ω → S → StabilizerDraw n) (reply : Ω → S → ℝ)
    (accuracy τ : ℝ) (hAcc : 0 ≤ accuracy) (hτ : 0 ≤ τ)
    (hReply : ∀ ω s, (stabilizerProcessQuery O hO τ hτ (draw ω s)).accepts E (reply ω s))
    (hIndep : ∀ l, iIndepFun (fun s ω =>
      stabilizerWordFeature (p l) (draw ω s) * reply ω s) μ)
    (hMeas : ∀ l s, AEMeasurable (fun ω =>
      stabilizerWordFeature (p l) (draw ω s) * reply ω s) μ)
    (hUnbiased : ∀ l s,
      (∫ ω, stabilizerWordFeature (p l) (draw ω s) * reply ω s ∂μ) =
        processPauliCoefficient E O (p l) * (1 / 3 : ℝ) ^ pauliWeight (p l)) :
    let feature := fun l ω s => stabilizerWordFeature (p l) (draw ω s)
    let coefficient := fun l => processPauliCoefficient E O (p l) *
      (1 / 3 : ℝ) ^ pauliWeight (p l)
    μ.real {ω | ∃ l, accuracy < |coefficient l - empiricalReply (feature l ω) (reply ω)|} ≤
      (Fintype.card L : ℝ) *
        (2 * Real.exp (-(Fintype.card S : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2))) := by
  intro feature coefficient
  have hB : 0 < 1 + τ := by linarith
  have hCardPos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos (α := S)
  let X (l : L) (s : S) (ω : Ω) : ℝ := feature l ω s * reply ω s
  have hBound (l : L) (s : S) : ∀ᵐ ω ∂μ, |X l s ω| ≤ 1 + τ := by
    apply Filter.Eventually.of_forall
    intro ω
    dsimp only [X, feature]
    rw [abs_mul, ← stabilizer_training_state_feature]
    have hFeat : |inner ℝ (pauliObservable (p l)) (stabilizerTrainingState (draw ω s)).M| ≤ 1 :=
      observable_expectation_abs_le_one (pauliObservable (p l))
        (stabilizerTrainingState (draw ω s)) pauli_observable_opNorm_le
    have hExact : |inner ℝ O (E (stabilizerTrainingState (draw ω s))).M| ≤ 1 :=
      observable_expectation_abs_le_one O (E (stabilizerTrainingState (draw ω s))) hO
    have hAccReply : |reply ω s - inner ℝ O (E (stabilizerTrainingState (draw ω s))).M| ≤ τ :=
      hReply ω s
    have hRepLe : |reply ω s| ≤ 1 + τ := by
      calc
        |reply ω s| = |(reply ω s - inner ℝ O (E (stabilizerTrainingState (draw ω s))).M) +
            inner ℝ O (E (stabilizerTrainingState (draw ω s))).M| := by ring_nf
        _ ≤ |reply ω s - inner ℝ O (E (stabilizerTrainingState (draw ω s))).M| +
            |inner ℝ O (E (stabilizerTrainingState (draw ω s))).M| := abs_add_le _ _
        _ ≤ τ + 1 := add_le_add hAccReply hExact
        _ = 1 + τ := add_comm _ _
    calc
      |inner ℝ (pauliObservable (p l)) (stabilizerTrainingState (draw ω s)).M| * |reply ω s|
          ≤ 1 * (1 + τ) := mul_le_mul hFeat hRepLe (abs_nonneg _) zero_le_one
      _ = 1 + τ := one_mul _
  let fail (l : L) : Set Ω :=
    {ω | accuracy ≤ |(∑ s, X l s ω) / Fintype.card S -
      (∑ s, ∫ x, X l s x ∂μ) / Fintype.card S|}
  have hAvg (l : L) : (∑ s : S, ∫ x, X l s x ∂μ) / Fintype.card S = coefficient l := by
    simp_rw [show ∀ s, (∫ x, X l s x ∂μ) = coefficient l from hUnbiased l]
    simp [hCardPos.ne']
  calc
    _ ≤ μ.real (⋃ l, fail l) := by
      apply measureReal_mono _ (measure_ne_top μ _)
      rintro ω ⟨l, hl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨l, ?_⟩
      change accuracy ≤ |(∑ s, X l s ω) / Fintype.card S -
        (∑ s, ∫ x, X l s x ∂μ) / Fintype.card S|
      rw [hAvg l, abs_sub_comm]
      exact hl.le
    _ ≤ ∑ l, μ.real (fail l) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _l : L, 2 * Real.exp (-(Fintype.card S : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2)) :=
      Finset.sum_le_sum fun l _ =>
        bounded_empirical_mean_deviation_le μ (X l) (1 + τ) hB (hIndep l) (hMeas l)
          (hBound l) accuracy hAcc
    _ = _ := by simp

/-- Repaired per-observable query count for Corollary 1 under Assumption 1:
scales as `(1 + τ)² / accuracy²`, removing the `τ < accuracy` restriction of
Theorem 1 while accounting for both state-sampling and oracle-noise variance. -/
noncomputable def unbiasedStabilizerQuerySamples (n k observables : ℕ)
    (accuracy τ δ : ℝ) : ℕ :=
  max 1 ⌈2 * (1 + τ) ^ 2 *
    Real.log (2 * pauliFeatureCap n k / (δ / observables)) / accuracy ^ 2⌉₊

/-- Sufficient-sample bound converting `unbiased_stabilizer_training_failure_le`
into the target failure budget `δ`. -/
theorem unbiased_pauli_training_failure_bound_le (n k samples : ℕ)
    (accuracy τ δ : ℝ) (hδ : 0 < δ)
    (hSamples : Real.log (2 * ((k + 1) * (3 * max n 1) ^ k : ℕ) / δ) ≤
      (samples : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2)) :
    (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) *
      (2 * Real.exp (-(samples : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2))) ≤ δ := by
  let count : ℝ := ((k + 1) * (3 * max n 1) ^ k : ℕ)
  have hcNat : 0 < (k + 1) * (3 * max n 1) ^ k := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hc : 0 < count := by
    change 0 < (((k + 1) * (3 * max n 1) ^ k : ℕ) : ℝ)
    exact_mod_cast hcNat
  have hArg : 0 < 2 * count / δ := by positivity
  have hCount : (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) ≤ count := by
    change _ ≤ (((k + 1) * (3 * max n 1) ^ k : ℕ) : ℝ)
    exact_mod_cast card_low_degree_pauli_le n k
  have hExp : Real.exp (-(samples : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2)) ≤
      Real.exp (-Real.log (2 * count / δ)) := by
    apply Real.exp_le_exp.mpr
    have hNeg : -(samples : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2) =
        -((samples : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2)) := by ring
    rw [hNeg]
    exact neg_le_neg hSamples
  calc
    _ ≤ count * (2 * Real.exp (-(samples : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2))) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ ≤ count * (2 * Real.exp (-Real.log (2 * count / δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num)) hc.le
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log hArg]
      field_simp

/-- Single-observable prediction failure bound under Assumption 1 for arbitrary
nonnegative oracle tolerance `τ ≥ 0`. -/
theorem unbiased_learned_channel_prediction_failure_le {Ω S : Type*} {n : ℕ}
    [MeasurableSpace Ω] [Fintype S] [Nonempty S]
    [MeasurableSpace (MState (Reg n))]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
    (hPauli : ∀ site axis,
      MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
    (hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
    (hMeasν : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
    (E : CPTPMap (Reg n) (Reg n)) (O : HermitianMat (Reg n) ℂ) (hO : ‖O.mat‖ ≤ 1)
    (k : ℕ) (accuracy τ δ : ℝ) (hAcc : 0 ≤ accuracy) (hτ : 0 ≤ τ) (hδ : 0 < δ)
    (hSamples : Real.log (2 * ((k + 1) * (3 * max n 1) ^ k : ℕ) / δ) ≤
      (Fintype.card S : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2))
    (draw : Ω → S → StabilizerDraw n) (reply : Ω → S → ℝ)
    (hReply : ∀ ω s, (stabilizerProcessQuery O hO τ hτ (draw ω s)).accepts E (reply ω s))
    (hIndep : ∀ p : Fin n → Fin 4, pauliWeight p ≤ k →
      iIndepFun (fun s ω => stabilizerWordFeature p (draw ω s) * reply ω s) μ)
    (hMeas : ∀ p : Fin n → Fin 4, pauliWeight p ≤ k → ∀ s,
      AEMeasurable (fun ω => stabilizerWordFeature p (draw ω s) * reply ω s) μ)
    (hUnbiased : ∀ p : Fin n → Fin 4, pauliWeight p ≤ k → ∀ s,
      (∫ ω, stabilizerWordFeature p (draw ω s) * reply ω s ∂μ) =
        processPauliCoefficient E O p * (1 / 3 : ℝ) ^ pauliWeight p) :
    let scale := observablePauliOneNorm O
    let error := (3 : ℝ) ^ k * accuracy * max 2 (1 + 2 * Real.sqrt ((3 : ℝ) ^ k) * scale)
    let budget := ((k + 1) * (3 * max n 1) ^ k : ℕ) * error ^ 2 + (2 / 3 : ℝ) ^ (k + 1)
    μ.real {ω | budget < ∫ ρ, (inner ℝ O (E ρ).M -
      pauliPrediction (learnedPauliCoefficient k accuracy scale (draw ω) (reply ω)) ρ) ^ 2 ∂ν} ≤ δ := by
  intro scale error budget
  let L := {p : Fin n → Fin 4 // pauliWeight p ≤ k}
  let bad : Set Ω := {ω | ∃ p : L, accuracy <
    |processPauliCoefficient E O p.val * (1 / 3 : ℝ) ^ pauliWeight p.val -
      empiricalReply (fun s => stabilizerWordFeature p.val (draw ω s)) (reply ω)|}
  have hScale : 0 ≤ scale := by dsimp [scale, observablePauliOneNorm]; positivity
  have hTail :
      (∑ p : Fin n → Fin 4, if pauliWeight p ≤ k then error ^ 2 else
        (2 / 3 : ℝ) ^ (k + 1) * (processPauliCoefficient E O p) ^ 2) ≤ budget := by
    let low := Finset.univ.filter (fun p : Fin n → Fin 4 => pauliWeight p ≤ k)
    have hCard : low.card = Fintype.card L := by
      let e : low ≃ L := Equiv.subtypeEquivRight (fun p => by simp [low])
      rw [← Fintype.card_coe, Fintype.card_congr e]
    calc
      _ = (∑ p : Fin n → Fin 4, if pauliWeight p ≤ k then error ^ 2 else 0) +
          (∑ p : Fin n → Fin 4, if pauliWeight p ≤ k then 0 else
            (2 / 3 : ℝ) ^ (k + 1) * (processPauliCoefficient E O p) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      _ ≤ ((k + 1) * (3 * max n 1) ^ k : ℕ) * error ^ 2 + (2 / 3 : ℝ) ^ (k + 1) := by
        apply add_le_add
        · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          change (low.card : ℝ) * error ^ 2 ≤ _
          rw [hCard]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_low_degree_pauli_le n k)
            (sq_nonneg _)
        · calc
            _ ≤ ∑ p : Fin n → Fin 4, (2 / 3 : ℝ) ^ (k + 1) * (processPauliCoefficient E O p) ^ 2 := by
              apply Finset.sum_le_sum
              intro p _
              split_ifs
              · positivity
              · exact le_rfl
            _ = (2 / 3 : ℝ) ^ (k + 1) * ∑ p, (processPauliCoefficient E O p) ^ 2 :=
              (Finset.mul_sum ..).symm
            _ ≤ (2 / 3 : ℝ) ^ (k + 1) := by
              simpa only [mul_one] using
                mul_le_mul_of_nonneg_left (process_pauli_coefficient_squares_le_one E O hO)
                  (by positivity)
  calc
    _ ≤ μ.real bad := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro ω hω
      by_contra hNotBad
      have hEst (p : Fin n → Fin 4) (hp : pauliWeight p ≤ k) :
          |processPauliCoefficient E O p * ((3 : ℝ) ^ pauliWeight p)⁻¹ -
            empiricalReply (fun s => stabilizerWordFeature p (draw ω s)) (reply ω)| ≤ accuracy := by
        apply le_of_not_gt
        intro hgt
        exact hNotBad ⟨⟨p, hp⟩, by simpa only [one_div, inv_pow] using hgt⟩
      have hErr := learned_pauli_prediction_error_le ν hPauli hCycle hMeasν E O k accuracy scale 1
        hAcc hScale (draw ω) (reply ω) (process_pauli_coefficient_abs_le_one E O hO) hEst
      have hErr' :
          (∫ ρ, (inner ℝ O (E ρ).M -
            pauliPrediction (learnedPauliCoefficient k accuracy scale (draw ω) (reply ω)) ρ) ^ 2 ∂ν) ≤
            budget := by
        have hErr1 :
            (∫ ρ, (inner ℝ O (E ρ).M -
              pauliPrediction (learnedPauliCoefficient k accuracy scale (draw ω) (reply ω)) ρ) ^ 2 ∂ν) ≤
              ∑ p, if pauliWeight p ≤ k then error ^ 2 else
                (2 / 3 : ℝ) ^ (k + 1) * (processPauliCoefficient E O p) ^ 2 := by
          simpa only [mul_one, error] using hErr
        exact hErr1.trans hTail
      exact (not_lt_of_ge hErr') hω
    _ ≤ (Fintype.card L : ℝ) *
          (2 * Real.exp (-(Fintype.card S : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2))) :=
      unbiased_stabilizer_training_failure_le μ E O hO (fun p : L => p.val) draw reply
        accuracy τ hAcc hτ hReply (fun p => hIndep p.val p.property)
        (fun p => hMeas p.val p.property) (fun p => hUnbiased p.val p.property)
    _ ≤ δ := unbiased_pauli_training_failure_bound_le n k (Fintype.card S) accuracy τ δ hδ hSamples

/-- Uniform exponential bound for per-sample classical training and prediction
overhead at arbitrary sample size `S ≥ 1`, reusing `calibrated_pauli_degree_lt_log`. -/
private theorem unbiased_end_to_end_exp_factor (κ c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 / 2 →
      let k := calibratedPauliDegree ε
      let Wk := pauliFeatureCap n k
      let tMax := c * n + c
      let LMax := tMax * 4 ^ κ
      let preMax :=
        tMax * localTermExpansionCap κ + LMax * (LMax + 1) * (κ + 3) + 2 * LMax
      ((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ) ≤
        Real.exp (C * Real.log (n : ℝ) * Real.log (1 / ε)) ∧
      (((k + 4) * Wk : ℕ) : ℝ) ≤
        Real.exp (C * Real.log (n : ℝ) * Real.log (1 / ε)) := by
  let l : ℝ := Real.log 2
  let d : ℝ := Real.log (3 / 2)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hd : 0 < d := Real.log_pos (by norm_num)
  let K : ℝ := 3 / d + 1 / l
  let A : ℕ :=
    (2 * c) * localTermExpansionCap κ + (2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3) +
      2 * (2 * c * 4 ^ κ) + 2 * c + 40
  have hA : 1 ≤ (A : ℝ) := by
    have : 1 ≤ A := by dsimp [A]; omega
    exact_mod_cast this
  let Cconst : ℝ := Real.log (A : ℝ) / (l * l)
  let Cpow : ℝ := 4 * (2 * K + 2 / l)
  let C : ℝ := Cconst + Cpow + 1
  have hCconst : 0 ≤ Cconst := div_nonneg (Real.log_nonneg hA) (by positivity)
  have hCpow : 0 < Cpow := by dsimp [Cpow, K]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro n ε hn hε hεUpper k Wk tMax LMax preMax
  let L := Real.log (1 / ε)
  let N := Real.log (n : ℝ)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := (by norm_num : (0 : ℝ) < 2).trans_le hnR
  have hnLog : l ≤ N := Real.log_le_log (by norm_num) hnR
  have hN : 0 < N := hl.trans_le hnLog
  have hL : l ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hε).2 (by linarith))
  have hL0 : 0 < L := hl.trans_le hL
  have hNL : l * l ≤ N * L := mul_le_mul hnLog hL hl.le hN.le
  have hKBound : (k : ℝ) ≤ K * L := by
    have hLog := (calibrated_pauli_degree_lt_log ε hε (by linarith)).le
    have hNum : (l + 2 * L) / d ≤ (3 * L) / d :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    have hNorm : 1 ≤ L / l := (le_div_iff₀ hl).2 (by simpa using hL)
    calc
      (k : ℝ) ≤ (l + 2 * L) / d + 1 := hLog
      _ ≤ (3 * L) / d + L / l := add_le_add hNum hNorm
      _ = K * L := by dsimp [K]; ring
  have hBase : Real.log (6 * (n : ℝ)) ≤ 4 * N := by
    have h := Real.log_le_log (by positivity : 0 < 6 * (n : ℝ))
      (show 6 * (n : ℝ) ≤ 8 * (n : ℝ) by linarith)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_mul (show (2 : ℝ) ^ 3 ≠ 0 by norm_num) hnPos.ne',
      Real.log_pow, Nat.cast_ofNat] at h
    change Real.log (6 * (n : ℝ)) ≤ 3 * l + N at h
    linarith
  let r : ℝ := 6 * (n : ℝ)
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hPowExp : r ^ (2 * k + 2) ≤ Real.exp (Cpow * N * L) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_pow, Real.log_exp]
    have h2 : (2 : ℝ) ≤ (2 / l) * L := by
      have hOne : 1 ≤ L / l := (le_div_iff₀ hl).2 (by simpa using hL)
      calc
        (2 : ℝ) = 2 * 1 := (mul_one _).symm
        _ ≤ 2 * (L / l) := mul_le_mul_of_nonneg_left hOne (by norm_num)
        _ = (2 / l) * L := by ring
    have hExp : (2 * (k : ℝ) + 2) ≤ (2 * K + 2 / l) * L := by
      linarith [mul_le_mul_of_nonneg_left hKBound (by norm_num : (0 : ℝ) ≤ 2)]
    have hCast : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    rw [hCast]
    calc
      (2 * (k : ℝ) + 2) * Real.log r
          ≤ ((2 * K + 2 / l) * L) * (4 * N) :=
            mul_le_mul hExp hBase (Real.log_nonneg hr1) (by positivity)
      _ = Cpow * N * L := by dsimp [Cpow]; ring
  have hAExp : (A : ℝ) ≤ Real.exp (Cconst * N * L) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_exp]
    have h1 : Real.log (A : ℝ) = Cconst * (l * l) := by
      dsimp [Cconst]; field_simp
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left hNL hCconst
  have hFullExp : (A : ℝ) * r ^ (2 * k + 2) ≤ Real.exp (C * N * L) := by
    calc
      (A : ℝ) * r ^ (2 * k + 2)
          ≤ Real.exp (Cconst * N * L) * Real.exp (Cpow * N * L) :=
            mul_le_mul hAExp hPowExp (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((Cconst + Cpow) * N * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C * N * L) := by
            apply Real.exp_le_exp.mpr
            have hPosNL : 0 < N * L := mul_pos hN hL0
            dsimp [C]; nlinarith
  have hn1 : 1 ≤ n := by omega
  have hWkPow : (Wk : ℝ) ≤ r ^ k := by
    have hCap := pauli_feature_cap_le_pow n k
    have hCapR : (pauliFeatureCap n k : ℝ) ≤ ((6 * max n 1) ^ k : ℕ) := by exact_mod_cast hCap
    simpa [Wk, r, max_eq_left hn1] using hCapR
  have hkPow : (k : ℝ) + 1 ≤ r ^ k := by
    have hk2R : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
    exact hk2R.trans (pow_le_pow_left₀ (by norm_num) (by linarith) k)
  have hRn2 : (n : ℝ) ^ 2 ≤ r ^ 2 :=
    pow_le_pow_left₀ hnPos.le (by dsimp [r]; linarith) 2
  have hR2k : r ^ k * r ^ k = r ^ (2 * k) := by rw [← pow_add, two_mul]
  have hR2k2 : r ^ (2 * k) * r ^ 2 = r ^ (2 * k + 2) := by rw [← pow_add]
  have hPreNat : preMax + tMax ≤ (A - 40) * n ^ 2 := by
    have htLe : tMax ≤ 2 * c * n := by dsimp [tMax]; nlinarith
    have htLe2 : tMax ≤ (2 * c) * n ^ 2 := by
      calc
        tMax ≤ 2 * c * n := htLe
        _ ≤ 2 * c * n * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (2 * c) * n ^ 2 := by ring
    have hLLe : LMax ≤ (2 * c * 4 ^ κ) * n := by
      dsimp [LMax]
      calc
        tMax * 4 ^ κ ≤ (2 * c * n) * 4 ^ κ := Nat.mul_le_mul_right _ htLe
        _ = (2 * c * 4 ^ κ) * n := by ring
    have hL1 : LMax + 1 ≤ (2 * c * 4 ^ κ + 1) * n := by nlinarith
    have hTerm1 : tMax * localTermExpansionCap κ ≤ (2 * c * localTermExpansionCap κ) * n ^ 2 := by
      calc
        tMax * localTermExpansionCap κ ≤ (2 * c * n) * localTermExpansionCap κ :=
          Nat.mul_le_mul_right _ htLe
        _ ≤ (2 * c * n) * localTermExpansionCap κ * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (2 * c * localTermExpansionCap κ) * n ^ 2 := by ring
    have hTerm2 : LMax * (LMax + 1) * (κ + 3) ≤
        ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3)) * n ^ 2 := by
      have hProd : LMax * (LMax + 1) ≤ ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1)) * n ^ 2 := by
        calc
          LMax * (LMax + 1) ≤ ((2 * c * 4 ^ κ) * n) * ((2 * c * 4 ^ κ + 1) * n) :=
            Nat.mul_le_mul hLLe hL1
          _ = ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1)) * n ^ 2 := by ring
      calc
        LMax * (LMax + 1) * (κ + 3)
            ≤ ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1)) * n ^ 2 * (κ + 3) :=
              Nat.mul_le_mul_right _ hProd
        _ = ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3)) * n ^ 2 := by ring
    have hTerm3 : 2 * LMax ≤ (2 * (2 * c * 4 ^ κ)) * n ^ 2 := by
      calc
        2 * LMax ≤ 2 * ((2 * c * 4 ^ κ) * n) := Nat.mul_le_mul_left 2 hLLe
        _ ≤ 2 * ((2 * c * 4 ^ κ) * n) * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (2 * (2 * c * 4 ^ κ)) * n ^ 2 := by ring
    have hASub : A - 40 = (2 * c) * localTermExpansionCap κ +
        (2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3) + 2 * (2 * c * 4 ^ κ) + 2 * c := by
      dsimp [A]; omega
    rw [hASub]
    dsimp [preMax]
    linarith
  have hPreReal : ((preMax + tMax : ℕ) : ℝ) ≤ ((A - 40 : ℕ) : ℝ) * r ^ (2 * k + 2) := by
    have h1 : ((preMax + tMax : ℕ) : ℝ) ≤ ((A - 40 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast hPreNat
    have h2 : (n : ℝ) ^ 2 ≤ r ^ (2 * k + 2) := by
      calc
        (n : ℝ) ^ 2 ≤ r ^ 2 := hRn2
        _ = 1 * r ^ 2 := (one_mul _).symm
        _ ≤ r ^ (2 * k) * r ^ 2 := mul_le_mul_of_nonneg_right (one_le_pow₀ hr1) (by positivity)
        _ = r ^ (2 * k + 2) := hR2k2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hTwoReal : (2 : ℝ) ≤ 2 * r ^ (2 * k + 2) := by
    have h1 : (1 : ℝ) ≤ r ^ (2 * k + 2) := one_le_pow₀ hr1
    linarith
  have hEnumReal : (3 * ((n : ℝ) + 1) * (Wk : ℝ)) ≤ 6 * r ^ (2 * k + 2) := by
    have hnPlus : (n : ℝ) + 1 ≤ r := by dsimp [r]; linarith
    have h1 : (n : ℝ) + 1 ≤ r ^ 2 := by
      calc
        (n : ℝ) + 1 ≤ r := hnPlus
        _ = r * 1 := (mul_one _).symm
        _ ≤ r * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = r ^ 2 := (sq r).symm
    have h2 : (Wk : ℝ) ≤ r ^ (2 * k) := hWkPow.trans (pow_le_pow_right₀ hr1 (by omega))
    calc
      3 * ((n : ℝ) + 1) * (Wk : ℝ) ≤ 3 * r ^ 2 * r ^ (2 * k) := by
        have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        linarith
      _ = 3 * r ^ (2 * k + 2) := by rw [mul_assoc, mul_comm (r ^ 2), hR2k2]
      _ ≤ 6 * r ^ (2 * k + 2) := by nlinarith [pow_pos (show 0 < r by linarith) (2 * k + 2)]
  have hTableReal : (4 * (k : ℝ) + 2) ≤ 4 * r ^ (2 * k + 2) := by
    have h2 : (k : ℝ) + 1 ≤ r ^ (2 * k + 2) := hkPow.trans (pow_le_pow_right₀ hr1 (by omega))
    linarith
  have hLoopReal : (Wk : ℝ) * (3 * (k : ℝ) + 14) ≤ 14 * r ^ (2 * k + 2) := by
    have h1 : 3 * (k : ℝ) + 14 ≤ 14 * ((k : ℝ) + 1) := by linarith
    have h2 : (Wk : ℝ) * (3 * (k : ℝ) + 14) ≤ r ^ k * (14 * r ^ k) :=
      mul_le_mul hWkPow (h1.trans (mul_le_mul_of_nonneg_left hkPow (by norm_num)))
        (by positivity) (by positivity)
    have h3 : r ^ k * (14 * r ^ k) = 14 * r ^ (2 * k) := by rw [← hR2k]; ring
    have h4 : r ^ (2 * k) ≤ r ^ (2 * k + 2) := pow_le_pow_right₀ hr1 (by omega)
    linarith
  have hPredReal : ((k : ℝ) + 4) * (Wk : ℝ) ≤ 4 * r ^ (2 * k + 2) := by
    have h1 : (k : ℝ) + 4 ≤ 4 * ((k : ℝ) + 1) := by linarith
    have h2 : ((k : ℝ) + 4) * (Wk : ℝ) ≤ (4 * r ^ k) * r ^ k :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hkPow (by norm_num))) hWkPow
        (Nat.cast_nonneg _) (by positivity)
    have h3 : (4 * r ^ k) * r ^ k = 4 * r ^ (2 * k) := by rw [mul_assoc, hR2k]
    have h4 : r ^ (2 * k) ≤ r ^ (2 * k + 2) := pow_le_pow_right₀ hr1 (by omega)
    linarith
  have hASplit : ((A - 40 : ℕ) : ℝ) + 40 = (A : ℝ) := by
    have h40 : 40 ≤ A := by dsimp [A]; omega
    exact_mod_cast Nat.sub_add_cancel h40
  have hRPos : 0 ≤ r ^ (2 * k + 2) := by positivity
  refine ⟨?_, ?_⟩
  · have hSum :
        ((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ) ≤
          (A : ℝ) * r ^ (2 * k + 2) := by
      have hCast :
          ((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ) =
            ((preMax + tMax : ℕ) : ℝ) + 2 + (3 * ((n : ℝ) + 1) * (Wk : ℝ)) + (4 * (k : ℝ) + 2) +
              ((Wk : ℝ) * (3 * (k : ℝ) + 14)) := by push_cast; ring
      rw [hCast]
      have hAdd :
          ((preMax + tMax : ℕ) : ℝ) + 2 + 3 * ((n : ℝ) + 1) * (Wk : ℝ) + (4 * (k : ℝ) + 2) +
              (Wk : ℝ) * (3 * (k : ℝ) + 14) ≤
            ((A - 40 : ℕ) : ℝ) * r ^ (2 * k + 2) + 2 * r ^ (2 * k + 2) + 6 * r ^ (2 * k + 2) +
              4 * r ^ (2 * k + 2) + 14 * r ^ (2 * k + 2) :=
        add_le_add (add_le_add (add_le_add (add_le_add hPreReal hTwoReal) hEnumReal) hTableReal)
          hLoopReal
      have hCoeff : ((A - 40 : ℕ) : ℝ) + 2 + 6 + 4 + 14 ≤ (A : ℝ) := by linarith only [hASplit]
      calc
        _ ≤ (((A - 40 : ℕ) : ℝ) + 2 + 6 + 4 + 14) * r ^ (2 * k + 2) := by linarith only [hAdd]
        _ ≤ (A : ℝ) * r ^ (2 * k + 2) := mul_le_mul_of_nonneg_right hCoeff hRPos
    exact hSum.trans hFullExp
  · have hPredLe : (((k + 4) * Wk : ℕ) : ℝ) ≤ (A : ℝ) * r ^ (2 * k + 2) := by
      have hA4 : (4 : ℝ) ≤ (A : ℝ) := by
        have : 4 ≤ A := by dsimp [A]; omega
        exact_mod_cast this
      have hCast : (((k + 4) * Wk : ℕ) : ℝ) = ((k : ℝ) + 4) * (Wk : ℝ) := by push_cast; ring
      rw [hCast]
      exact hPredReal.trans (mul_le_mul_of_nonneg_right hA4 hRPos)
    exact hPredLe.trans hFullExp

/-- Repaired Corollary 1 (replacing the refuted `τ²` factor in Eq. (54) by
`(1 + τ)²`): under Assumption 1 (independent unbiased `τ`-tolerant `QPStat_E`
replies for **any** `τ ≥ 0`, without requiring `τ < ε̃`), Algorithm 1's actual
end-to-end sparse pipeline simultaneously achieves Eq. (30) average squared
prediction error `≤ ε²` on all `M` few-body observables with failure probability
`≤ δ`, using `N ≤ M * max 1 ⌈128 (1 + τ)² log(2nM/δ) exp(C log n log(1/ε))⌉₊`
queries and classical training/prediction time bounded by `N · R` and `R`. -/
theorem repaired_corollary1_few_body_end_to_end (κ c : ℕ) :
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
            ((predictSparsePauli (trained j ω).1 readFeature).totalOps : ℝ) ≤ R) := by
  obtain ⟨C₀, hC₀, hRates⟩ := calibrated_local_uniform_resource_rates κ
  obtain ⟨C₁, hC₁, hEndExp⟩ := unbiased_end_to_end_exp_factor κ c
  let C := C₀ + C₁
  have hC : 0 < C := add_pos hC₀ hC₁
  refine ⟨C, hC, ?_⟩
  intro n Ω J _ _ _ _ μ _ ν _ hPauli hCycle hMeasν E O hO I _ terms sites localObs
    hSites hDeg hEmpty hExpansion ε τ δ hn hε hεUpper hτ hδ hδ1
    k accuracy S N R draw reply hReply hIndep hMeas hUnbiased trained
  have hM : 0 < Fintype.card J := Fintype.card_pos
  have hMR : (0 : ℝ) < Fintype.card J := by exact_mod_cast hM
  have hn1 : 1 ≤ n := by omega
  have hNLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hLLog : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  let R₀ := Real.exp (C₀ * Real.log (n : ℝ) * Real.log (1 / ε))
  let R₁ := Real.exp (C₁ * Real.log (n : ℝ) * Real.log (1 / ε))
  have hRProd : R₀ * R₁ = R := by
    dsimp only [R₀, R₁, R, C]
    rw [← Real.exp_add]
    congr 1
    ring
  have hR1Le : R₁ ≤ R := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C) hNLog) hLLog
  obtain ⟨_, hTol, _⟩ := hRates n (Fintype.card J) ε δ hn hM hε hεUpper hδ hδ1
  obtain ⟨hOpsExp, hPredExp⟩ := hEndExp n ε hn hε hεUpper
  have hCountN : 0 < pauliFeatureCap n k := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hCount : (0 : ℝ) < pauliFeatureCap n k := by exact_mod_cast hCountN
  have hBase : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  let scaleCap : ℝ := pauliFeatureCap n κ
  let factor : ℝ := (3 : ℝ) ^ k * max 2 (1 + 2 * Real.sqrt ((3 : ℝ) ^ k) * scaleCap)
  have hFactor : 0 < factor :=
    mul_pos hBase ((by norm_num : (0 : ℝ) < 2).trans_le (le_max_left _ _))
  have hRoot : 0 < Real.sqrt (2 * (pauliFeatureCap n k : ℝ)) := Real.sqrt_pos.2 (by positivity)
  have hAccPos : 0 < accuracy := div_pos hε (mul_pos hRoot hFactor)
  have hSPos : 1 ≤ S := le_max_left _ _
  have hSNonempty : Nonempty (Fin S) := Fin.pos_iff_nonempty.mp (by omega)
  have hOnePlusTau : 0 < 1 + τ := by linarith
  have hSamples :
      Real.log (2 * ((k + 1) * (3 * max n 1) ^ k : ℕ) / (δ / Fintype.card J)) ≤
        (Fintype.card (Fin S) : ℝ) * accuracy ^ 2 / (2 * (1 + τ) ^ 2) := by
    have hCeil := Nat.le_ceil
      (2 * (1 + τ) ^ 2 * Real.log (2 * pauliFeatureCap n k / (δ / Fintype.card J)) / accuracy ^ 2)
    have hMax :
        (⌈2 * (1 + τ) ^ 2 * Real.log (2 * pauliFeatureCap n k / (δ / Fintype.card J)) /
          accuracy ^ 2⌉₊ : ℝ) ≤ (Fintype.card (Fin S) : ℝ) := by
      rw [Fintype.card_fin]
      exact Nat.cast_le.mpr (le_max_right 1 _)
    have hBound := hCeil.trans hMax
    rw [div_le_iff₀ (sq_pos_of_pos hAccPos)] at hBound
    rw [le_div_iff₀ (by positivity : 0 < 2 * (1 + τ) ^ 2)]
    dsimp only [pauliFeatureCap] at hBound
    linarith
  have hScaleJ (j : J) : observablePauliOneNorm (O j) ≤ scaleCap := by
    have hLocal : O j ∈ pauliDegreeSubspace n κ := by
      rw [hExpansion j]
      exact sum_embedded_few_body_in_degree (terms j) (sites j) (localObs j) (hSites j)
    exact observable_pauli_one_norm_le_of_degree (O j) (hO j)
      (fun p hp => inner_pauli_eq_zero_of_degree hLocal p hp)
  have hBudgetLe (j : J) :
      ((k + 1) * (3 * max n 1) ^ k : ℕ) *
        ((3 : ℝ) ^ k * accuracy *
          max 2 (1 + 2 * Real.sqrt ((3 : ℝ) ^ k) * observablePauliOneNorm (O j))) ^ 2 +
        (2 / 3 : ℝ) ^ (k + 1) ≤ ε ^ 2 := by
    have hTail : (2 / 3 : ℝ) ^ (k + 1) ≤ ε ^ 2 / 2 := calibrated_pauli_degree_tail_le ε hε
    have hSmall : 0 ≤ (3 : ℝ) ^ k * accuracy *
        max 2 (1 + 2 * Real.sqrt ((3 : ℝ) ^ k) * observablePauliOneNorm (O j)) :=
      mul_nonneg (mul_nonneg hBase.le hAccPos.le) ((by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left _ _))
    have hErr : (3 : ℝ) ^ k * accuracy *
        max 2 (1 + 2 * Real.sqrt ((3 : ℝ) ^ k) * observablePauliOneNorm (O j)) ≤
        factor * accuracy := by
      unfold factor
      rw [mul_right_comm ((3 : ℝ) ^ k) _ accuracy]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hBase.le hAccPos.le)
      exact max_le_max le_rfl
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hScaleJ j) (by positivity)))
    have hErrSq := (sq_le_sq₀ hSmall (mul_nonneg hFactor.le hAccPos.le)).2 hErr
    have hExact : (pauliFeatureCap n k : ℝ) * (factor * accuracy) ^ 2 = ε ^ 2 / 2 := by
      have hVal : factor * accuracy = ε / Real.sqrt (2 * (pauliFeatureCap n k : ℝ)) := by
        dsimp only [accuracy, calibratedPauliAccuracy, factor, scaleCap]
        field_simp
      have hSq : Real.sqrt (2 * (pauliFeatureCap n k : ℝ)) ^ 2 = 2 * (pauliFeatureCap n k : ℝ) :=
        Real.sq_sqrt (by positivity)
      rw [hVal, div_pow, hSq]
      field_simp
    have hCast : (((k + 1) * (3 * max n 1) ^ k : ℕ) : ℝ) = (pauliFeatureCap n k : ℝ) := rfl
    rw [hCast]
    exact (add_le_add (mul_le_mul_of_nonneg_left hErrSq hCount.le) hTail).trans_eq (by
      rw [hExact]; ring)
  have hCardLeCap : Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} ≤ pauliFeatureCap n k :=
    card_low_degree_pauli_le n k
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. End-to-end Eq. (30) prediction accuracy for arbitrary τ ≥ 0
    let failJ (j : J) : Set Ω := {ω | ε ^ 2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
      (predictSparsePauli (trained j ω).1
        (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 ∂ν}
    have hFailJ (j : J) : μ.real (failJ j) ≤ δ / Fintype.card J := by
      let bJ := ((k + 1) * (3 * max n 1) ^ k : ℕ) *
        ((3 : ℝ) ^ k * accuracy *
          max 2 (1 + 2 * Real.sqrt ((3 : ℝ) ^ k) * observablePauliOneNorm (O j))) ^ 2 +
        (2 / 3 : ℝ) ^ (k + 1)
      have hSpec (ω : Ω) :
          (∫ ρ, (inner ℝ (O j) (E ρ).M -
            (predictSparsePauli (trained j ω).1
              (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 ∂ν) =
          (∫ ρ, (inner ℝ (O j) (E ρ).M -
            pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
              (draw ω j) (reply ω j)) ρ) ^ 2 ∂ν) := by
        congr 1
        funext ρ
        have hEq := (run_sparse_pauli_training_spec (terms j) (sites j) (localObs j)
          (hSites j) k accuracy (draw ω j) (reply ω j)).2.2.1 ρ
        dsimp only [trained]
        rw [hEq, ← hExpansion j]
      calc
        μ.real (failJ j) ≤ μ.real {ω | bJ < ∫ ρ, (inner ℝ (O j) (E ρ).M -
            pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
              (draw ω j) (reply ω j)) ρ) ^ 2 ∂ν} := by
          apply measureReal_mono _ (measure_ne_top μ _)
          intro ω hω
          change bJ < _
          rw [← hSpec ω]
          exact lt_of_le_of_lt (hBudgetLe j) hω
        _ ≤ δ / Fintype.card J :=
          unbiased_learned_channel_prediction_failure_le μ ν hPauli hCycle hMeasν E (O j) (hO j)
            k accuracy τ (δ / Fintype.card J) hAccPos.le hτ (div_pos hδ hMR) hSamples
            (fun ω => draw ω j) (fun ω => reply ω j) (fun ω => hReply ω j)
            (hIndep j) (hMeas j) (hUnbiased j)
    calc
      _ ≤ μ.real (⋃ j, failJ j) := by
        apply measureReal_mono _ (measure_ne_top μ _)
        rintro ω ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j, hj⟩
      _ ≤ ∑ j, μ.real (failJ j) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _j : J, δ / Fintype.card J := Finset.sum_le_sum fun j _ => hFailJ j
      _ = δ := by simp [hMR.ne', mul_div_cancel₀]
  · -- 2. Repaired Eq. (54) query count with `(1 + τ)²`
    apply Nat.mul_le_mul_left
    apply max_le_max le_rfl
    apply Nat.ceil_le_ceil
    have hInvAcc : 1 / accuracy ^ 2 ≤ 32 * R₀ := by
      have hEq : 1 / (accuracy / 2) ^ 2 = 4 * (1 / accuracy ^ 2) := by
        field_simp [hAccPos.ne']
        norm_num
      linarith
    have hLogCap : Real.log (2 * pauliFeatureCap n k / (δ / Fintype.card J)) ≤
        (2 * (k : ℝ) + 1) * Real.log (2 * (n : ℝ) * Fintype.card J / δ) := by
      let nr : ℝ := n
      let mr : ℝ := Fintype.card J
      let a := 2 * mr / δ
      let b := 2 * nr * mr / δ
      let r := 6 * nr
      have hnR : 2 ≤ nr := by dsimp [nr]; exact_mod_cast hn
      have hM1 : 1 ≤ mr := by dsimp [mr]; exact_mod_cast (show 1 ≤ Fintype.card J by omega)
      have hn0 : 0 < nr := by linarith
      have hA : 2 ≤ a := (le_div_iff₀ hδ).2 (by linarith)
      have hA0 : 0 < a := by linarith
      have hBProd : b = nr * a := by dsimp [a, b]; ring
      have hb : 2 * nr ≤ b := by
        rw [hBProd, mul_comm 2 nr]
        exact mul_le_mul_of_nonneg_left hA hn0.le
      have hR0 : 0 < r := by dsimp [r]; positivity
      have hCap : (pauliFeatureCap n k : ℝ) ≤ r ^ k := by
        have h := pauli_feature_cap_le_pow n k
        rw [max_eq_left hn1] at h
        dsimp [r, nr]
        exact_mod_cast h
      have hLogA : Real.log a ≤ Real.log b :=
        Real.log_le_log hA0 (by rw [hBProd]; exact le_mul_of_one_le_left hA0.le (by linarith))
      have hLogR : Real.log r ≤ 2 * Real.log b := by
        have hLe : r ≤ b ^ 2 := calc
          r ≤ (2 * nr) ^ 2 := by
            dsimp [r]; nlinarith [mul_nonneg hn0.le (show 0 ≤ nr - 2 by linarith)]
          _ ≤ b ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
        simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hR0 hLe
      have hArg : 2 * (pauliFeatureCap n k : ℝ) / (δ / mr) = a * (pauliFeatureCap n k : ℝ) := by
        dsimp [a]; rw [div_div_eq_mul_div]; ring
      rw [hArg]
      calc
        Real.log (a * (pauliFeatureCap n k : ℝ))
            ≤ Real.log (a * r ^ k) :=
          Real.log_le_log (mul_pos hA0 hCount) (mul_le_mul_of_nonneg_left hCap hA0.le)
        _ = Real.log a + (k : ℝ) * Real.log r := by
          rw [Real.log_mul hA0.ne' (pow_ne_zero _ hR0.ne'), Real.log_pow]
        _ ≤ (2 * (k : ℝ) + 1) * Real.log b := by
          have hk := mul_le_mul_of_nonneg_left hLogR (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
          linarith
    have hTwoK : 2 * (k : ℝ) + 1 ≤ 2 * R₁ := by
      have hNat : 2 * k + 1 ≤ 2 * ((k + 4) * pauliFeatureCap n k) := by
        have := Nat.mul_le_mul_left (k + 4) (show 1 ≤ pauliFeatureCap n k by omega)
        omega
      have hReal : (2 * (k : ℝ) + 1) ≤ 2 * (((k + 4) * pauliFeatureCap n k : ℕ) : ℝ) := by
        exact_mod_cast hNat
      exact hReal.trans (mul_le_mul_of_nonneg_left hPredExp (by norm_num))
    have hConfNonneg : 0 ≤ Real.log (2 * (n : ℝ) * Fintype.card J / δ) := by
      apply Real.log_nonneg
      apply (le_div_iff₀ hδ).2
      have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hM1 : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (show 1 ≤ Fintype.card J by omega)
      nlinarith
    have hLogR1 : Real.log (2 * pauliFeatureCap n k / (δ / Fintype.card J)) ≤
        2 * R₁ * Real.log (2 * (n : ℝ) * Fintype.card J / δ) :=
      hLogCap.trans (mul_le_mul_of_nonneg_right hTwoK hConfNonneg)
    calc
      2 * (1 + τ) ^ 2 * Real.log (2 * pauliFeatureCap n k / (δ / Fintype.card J)) / accuracy ^ 2
          = 2 * (1 + τ) ^ 2 * Real.log (2 * pauliFeatureCap n k / (δ / Fintype.card J)) *
              (1 / accuracy ^ 2) := by ring
      _ ≤ 2 * (1 + τ) ^ 2 * (2 * R₁ * Real.log (2 * (n : ℝ) * Fintype.card J / δ)) *
            (32 * R₀) := by
          have hStep1 :
              2 * (1 + τ) ^ 2 * Real.log (2 * pauliFeatureCap n k / (δ / Fintype.card J)) ≤
              2 * (1 + τ) ^ 2 * (2 * R₁ * Real.log (2 * (n : ℝ) * Fintype.card J / δ)) :=
            mul_le_mul_of_nonneg_left hLogR1 (by positivity)
          have hStep2 :
              0 ≤ 2 * (1 + τ) ^ 2 * (2 * R₁ * Real.log (2 * (n : ℝ) * Fintype.card J / δ)) := by
            positivity
          exact (mul_le_mul_of_nonneg_right hStep1 (by positivity)).trans
            (mul_le_mul_of_nonneg_left hInvAcc hStep2)
      _ = 128 * (1 + τ) ^ 2 * Real.log (2 * (n : ℝ) * Fintype.card J / δ) * (R₀ * R₁) := by ring
      _ = 128 * (1 + τ) ^ 2 * Real.log (2 * (n : ℝ) * Fintype.card J / δ) * R := by rw [hRProd]
  · -- 3. Classical training ops
    intro ω
    have hSingle (j : J) : ((trained j ω).2 : ℝ) ≤ (S : ℝ) * R := by
      have hSpec := (run_sparse_pauli_training_spec (terms j) (sites j) (localObs j)
        (hSites j) k accuracy (draw ω j) (reply ω j)).2.2.2.2
      have hTermBound : (terms j).card ≤ c * n + c :=
        (few_body_term_count_le_of_qubit_degree (terms j) (sites j) (hDeg j)).trans
          (Nat.add_le_add_left (hEmpty j) _)
      let tMax := c * n + c
      let LMax := tMax * 4 ^ κ
      let preMax :=
        tMax * localTermExpansionCap κ + LMax * (LMax + 1) * (κ + 3) + 2 * LMax
      let Wk := pauliFeatureCap n k
      have hPreBound :
          (terms j).card * localTermExpansionCap κ +
            (terms j).card * 4 ^ κ * ((terms j).card * 4 ^ κ + 1) * (κ + 3) +
            2 * ((terms j).card * 4 ^ κ) ≤ preMax := by
        have h1 : (terms j).card * localTermExpansionCap κ ≤ tMax * localTermExpansionCap κ :=
          Nat.mul_le_mul_right (localTermExpansionCap κ) hTermBound
        have h2 : (terms j).card * 4 ^ κ ≤ LMax := Nat.mul_le_mul_right (4 ^ κ) hTermBound
        have h3 := Nat.mul_le_mul h2 (Nat.add_le_add_right h2 1)
        have h4 := Nat.mul_le_mul_right (κ + 3) h3
        dsimp only [preMax]
        omega
      have hLoopBound : S * (3 * k + 5) + 9 ≤ S * (3 * k + 14) := by
        have : 9 ≤ S * 9 := Nat.le_mul_of_pos_left 9 (by omega)
        nlinarith
      have hListNat : (trained j ω).2 ≤
          S * (tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14)) := by
        have hWkEq : (k + 1) * (3 * max n 1) ^ k = Wk := rfl
        have hBaseOps : (trained j ω).2 ≤
            tMax + 2 * S + preMax + 3 * (n + 1) * Wk + (4 * k + 2) +
            Wk * (S * (3 * k + 14)) := by
          have hL := Nat.mul_le_mul_left Wk hLoopBound
          dsimp only [trained]
          rw [hWkEq] at hSpec
          omega
        have hMul : ∀ a : ℕ, a ≤ S * a := fun a => Nat.le_mul_of_pos_left a (by omega)
        calc
          (trained j ω).2
              ≤ tMax + 2 * S + preMax + 3 * (n + 1) * Wk + (4 * k + 2) +
                S * (Wk * (3 * k + 14)) := by
              simpa only [Nat.mul_left_comm Wk S] using hBaseOps
          _ ≤ S * tMax + S * 2 + S * preMax + S * (3 * (n + 1) * Wk) + S * (4 * k + 2) +
                S * (Wk * (3 * k + 14)) := by
              have h2S : 2 * S = S * 2 := Nat.mul_comm 2 S
              have := hMul tMax; have := hMul preMax; have := hMul (3 * (n + 1) * Wk)
              have := hMul (4 * k + 2); omega
          _ = S * (tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14)) := by
              ring
      have hCast : ((trained j ω).2 : ℝ) ≤ (S : ℝ) *
          ((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ) := by
        exact_mod_cast hListNat
      exact hCast.trans (mul_le_mul_of_nonneg_left (hOpsExp.trans hR1Le) (Nat.cast_nonneg S))
    calc
      (∑ j : J, (trained j ω).2 : ℝ) ≤ ∑ _j : J, (S : ℝ) * R :=
        Finset.sum_le_sum fun j _ => hSingle j
      _ = (N : ℝ) * R := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        dsimp only [N]
        push_cast
        ring
  · -- 4. Per-prediction reads and classical ops
    intro ω j readFeature
    have hSpec := (run_sparse_pauli_training_spec (terms j) (sites j) (localObs j)
      (hSites j) k accuracy (draw ω j) (reply ω j)).2.2.2.1 readFeature
    have hWkEq : (k + 1) * (3 * max n 1) ^ k = pauliFeatureCap n k := rfl
    have hReadsNat : (predictSparsePauli (trained j ω).1 readFeature).featureReads ≤
        (k + 4) * pauliFeatureCap n k :=
      (hSpec.1.trans_eq hWkEq).trans (Nat.le_mul_of_pos_left _ (by omega))
    have hOpsNat : (predictSparsePauli (trained j ω).1 readFeature).totalOps ≤
        (k + 4) * pauliFeatureCap n k :=
      hSpec.2.trans_eq (congrArg ((k + 4) * ·) hWkEq)
    have hReadsR : ((predictSparsePauli (trained j ω).1 readFeature).featureReads : ℝ) ≤ R :=
      (by exact_mod_cast hReadsNat :
          ((predictSparsePauli (trained j ω).1 readFeature).featureReads : ℝ) ≤
            (((k + 4) * pauliFeatureCap n k : ℕ) : ℝ)).trans (hPredExp.trans hR1Le)
    have hOpsR : ((predictSparsePauli (trained j ω).1 readFeature).totalOps : ℝ) ≤ R :=
      (by exact_mod_cast hOpsNat :
          ((predictSparsePauli (trained j ω).1 readFeature).totalOps : ℝ) ≤
            (((k + 4) * pauliFeatureCap n k : ℕ) : ℝ)).trans (hPredExp.trans hR1Le)
    exact ⟨hReadsR, by simpa only [max_eq_left hn1] using hSpec.2, hOpsR⟩

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
