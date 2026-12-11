module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.EmpiricalReply
public import Mathlib.Probability.Moments.SubGaussian

/-! Concentration of a bounded empirical statistic before oracle error. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open MeasureTheory ProbabilityTheory
open scoped NNReal RealInnerProductSpace Matrix.Norms.L2Operator

/-- For independent real training statistics bounded in absolute value by
one, the arithmetic mean concentrates around its mean. This yields the
per-coefficient sampling step of Eq. (48). -/
theorem empirical_mean_deviation_le {Ω S : Type*} [MeasurableSpace Ω]
    [Fintype S] [Nonempty S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : S → Ω → ℝ) (hIndep : iIndepFun X μ)
    (hMeasurable : ∀ s, AEMeasurable (X s) μ) (hBounded : ∀ s, ∀ᵐ ω ∂μ, |X s ω| ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ s, X s ω) / Fintype.card S -
      (∑ s, ∫ x, X s x ∂μ) / Fintype.card S|} ≤
        2 * Real.exp (-(Fintype.card S : ℝ) * t^2 / 2) := by
  let n : ℝ := Fintype.card S
  have hn : 0 < n := by
    change 0 < (Fintype.card S : ℝ)
    exact_mod_cast Fintype.card_pos (α := S)
  let Y s ω := X s ω - ∫ x, X s x ∂μ
  let Z s ω := -(Y s ω)
  have hYIndep : iIndepFun Y μ :=
    hIndep.comp (fun s x => x - ∫ ω, X s ω ∂μ) (fun _ => by fun_prop)
  have hZIndep : iIndepFun Z μ :=
    hYIndep.comp (fun _ x => -x) (fun _ => by fun_prop)
  have hY (s : S) : HasSubgaussianMGF (Y s) 1 μ := by
    have hb : ∀ᵐ ω ∂μ, X s ω ∈ Set.Icc (-1 : ℝ) 1 :=
      (hBounded s).mono (fun _ h => abs_le.mp h)
    have hParam : (‖(1 : ℝ) - (-1)‖₊ / 2)^2 = (1 : ℝ≥0) := by
      apply NNReal.eq
      norm_num [Real.norm_eq_abs]
    rw [← hParam]
    exact hasSubgaussianMGF_of_mem_Icc (hMeasurable s) hb
  have hZ (s : S) : HasSubgaussianMGF (Z s) 1 μ := (hY s).neg
  have htn : 0 ≤ t * n := mul_nonneg ht hn.le
  have tail (A : S → Ω → ℝ) (hi : iIndepFun A μ) (hA : ∀ s, HasSubgaussianMGF (A s) 1 μ) :
      μ.real {ω | t * n ≤ ∑ s, A s ω} ≤ Real.exp (-n * t^2 / 2) := by
    have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi
      (s := Finset.univ) (c := fun _ => (1 : ℝ≥0)) (fun s _ => hA s) htn
    refine h.trans_eq ?_
    congr 1
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    change -(t * n)^2 / (2 * n) = _
    field_simp
  let y := {ω | t * n ≤ ∑ s, Y s ω}
  let z := {ω | t * n ≤ ∑ s, Z s ω}
  calc
    _ ≤ μ.real (y ∪ z) := by
      apply measureReal_mono _ (measure_ne_top μ _)
      intro ω hω
      change t ≤ |(∑ s, X s ω) / n - (∑ s, ∫ x, X s x ∂μ) / n| at hω
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn,
        le_div_iff₀ hn, le_abs] at hω
      rcases hω with h | h
      · exact Or.inl h
      · right
        change t * n ≤ ∑ s, -(Y s ω)
        rwa [Finset.sum_neg_distrib]
    _ ≤ μ.real y + μ.real z := measureReal_union_le _ _
    _ ≤ Real.exp (-n * t^2 / 2) + Real.exp (-n * t^2 / 2) :=
      add_le_add (tail Y hYIndep hY) (tail Z hZIndep hZ)
    _ = _ := (two_mul _).symm

/-- A union bound controls all features computed from the same query
replies, as in Eqs. (48)–(52). Independence is required across training
samples for each exact statistic. The oracle replies may be correlated
and may depend on the samples. -/
theorem empirical_observable_reply_failure_le {Ω I S L : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S] [Fintype L]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : CPTPMap I I)
    (q : Ω → S → ProcessQuery I) (P : L → HermitianMat I ℂ) (reply : Ω → S → ℝ)
    (hP : ∀ l, ‖(P l).mat‖ ≤ 1)
    (accuracy τ : ℝ) (hMargin : 0 ≤ accuracy - τ)
    (hTolerance : ∀ ω s, (q ω s).tolerance ≤ τ)
    (hReply : ∀ ω s, (q ω s).accepts E (reply ω s)) :
    let feature := fun l ω s => inner ℝ (P l) (q ω s).input.M
    let X := fun l s ω =>
      feature l ω s * inner ℝ (q ω s).observable (E (q ω s).input).M
    let target := fun l => (∑ s, ∫ ω, X l s ω ∂μ) / Fintype.card S
    (∀ l, iIndepFun (X l) μ) →
    (∀ l s, AEMeasurable (X l s) μ) →
    μ.real {ω | ∃ l, accuracy < |target l - empiricalReply (feature l ω) (reply ω)|} ≤
      (Fintype.card L : ℝ) * (2 * Real.exp (-(Fintype.card S : ℝ) * (accuracy - τ)^2 / 2)) := by
  intro feature X target hIndep hMeasurable
  let failure := fun l => {ω | accuracy - τ ≤
    |(∑ s, X l s ω) / Fintype.card S - target l|}
  have hPoint (l : L) (s : S) : ∀ᵐ ω ∂μ, |X l s ω| ≤ 1 := by
    apply ae_of_all
    intro ω
    dsimp only [X, feature]
    rw [abs_mul]
    simpa using mul_le_mul
      (observable_expectation_abs_le_one (P l) (q ω s).input (hP l))
      (observable_expectation_abs_le_one (q ω s).observable (E (q ω s).input) (q ω s).norm_le)
      (abs_nonneg _) zero_le_one
  calc
    _ ≤ μ.real (⋃ l, failure l) := by
      apply measureReal_mono _ (measure_ne_top μ _)
      rintro ω ⟨l, hl⟩
      apply Set.mem_iUnion.mpr
      refine ⟨l, ?_⟩
      change accuracy - τ ≤ |(∑ s, X l s ω) / Fintype.card S - target l|
      apply le_of_not_gt
      intro h
      have hs : |target l - empiricalReply (feature l ω)
          (fun s => inner ℝ (q ω s).observable (E (q ω s).input).M)| ≤ accuracy - τ := by
        rw [abs_sub_comm]
        exact h.le
      exact (not_lt_of_ge (empirical_observable_reply_accurate E (q ω) (P l) (reply ω)
        (target l) accuracy τ (hP l) (hTolerance ω) (hReply ω) hs)) hl
    _ ≤ ∑ l, μ.real (failure l) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _l : L, 2 * Real.exp (-(Fintype.card S : ℝ) * (accuracy - τ)^2 / 2) :=
      Finset.sum_le_sum (fun l _ => empirical_mean_deviation_le μ (X l) (hIndep l)
        (hMeasurable l) (hPoint l) _ hMargin)
    _ = _ := by simp

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
