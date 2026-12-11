module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.QueryModel
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm

/-! Stability of the empirical learning statistic under bounded query error. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [Nonempty S]

/-- The Born expectation of a norm-bounded Hermitian observable is bounded
by one on every normalized quantum state. -/
theorem observable_expectation_abs_le_one (P : HermitianMat I ℂ) (ρ : MState I)
    (hP : ‖P.mat‖ ≤ 1) : |inner ℝ P ρ.M| ≤ 1 := by
  have hPos := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hTraceNorm : ρ.M.mat.traceNorm = 1 := by
    have h := congrArg Complex.re hPos.traceNorm_eq_trace
    change ρ.M.mat.traceNorm = ρ.M.trace at h
    exact h.trans ρ.tr
  rw [HermitianMat.inner_eq_re_trace]
  exact (Complex.abs_re_le_norm _).trans ((Matrix.abs_trace_le_traceNorm _).trans
    ((Matrix.traceNorm_mul_le_opNorm_traceNorm _ _).trans (by simpa [hTraceNorm] using hP)))

/-- The empirical weighted feature in Eqs. (46) and (47), with one
statistical query per training sample. -/
noncomputable def empiricalReply (feature reply : S → ℝ) : ℝ :=
  (∑ s, feature s * reply s) / Fintype.card S

/-- The empirical coefficient changes by at most the oracle tolerance
when each feature has absolute value at most one, as in Eqs. (49)–(51). -/
theorem empirical_reply_error_le
    (E : CPTPMap I I) (q : S → ProcessQuery I) (feature reply : S → ℝ)
    (τ : ℝ) (hFeature : ∀ s, |feature s| ≤ 1)
    (hTolerance : ∀ s, (q s).tolerance ≤ τ) (hReply : ∀ s, (q s).accepts E (reply s)) :
    let exactReply := fun s => inner ℝ (q s).observable (E (q s).input).M
    |empiricalReply feature exactReply - empiricalReply feature reply| ≤ τ := by
  intro exactReply
  have hCard : 0 < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := S)
  have hSum :
      (∑ s, feature s * exactReply s) - (∑ s, feature s * reply s) =
        ∑ s, feature s * (exactReply s - reply s) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [empiricalReply, empiricalReply, ← sub_div, hSum, abs_div, abs_of_pos hCard]
  apply (div_le_iff₀ hCard).2
  calc
    _ ≤ ∑ s, |feature s * (exactReply s - reply s)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : S, τ := by
      apply Finset.sum_le_sum
      intro s _
      have hExact : |exactReply s - reply s| ≤ τ := by
        rw [abs_sub_comm]
        exact (hReply s).trans (hTolerance s)
      rw [abs_mul]
      calc
        _ ≤ 1 * |exactReply s - reply s| :=
          mul_le_mul_of_nonneg_right (hFeature s) (abs_nonneg _)
        _ ≤ τ := by simpa only [one_mul] using hExact
    _ = τ * Fintype.card S := by simp [mul_comm]

/-- On the sampling event of Eq. (48), replacing exact channel values by
admissible oracle replies preserves the target accuracy of Eq. (52). -/
theorem empirical_reply_accurate
    (E : CPTPMap I I) (q : S → ProcessQuery I) (feature reply : S → ℝ)
    (target accuracy τ : ℝ) (hFeature : ∀ s, |feature s| ≤ 1)
    (hTolerance : ∀ s, (q s).tolerance ≤ τ) (hReply : ∀ s, (q s).accepts E (reply s))
    (hSample : |target - empiricalReply feature
      (fun s => inner ℝ (q s).observable (E (q s).input).M)| ≤ accuracy - τ) :
    |target - empiricalReply feature reply| ≤ accuracy := by
  let exact := empiricalReply feature (fun s => inner ℝ (q s).observable (E (q s).input).M)
  have h := empirical_reply_error_le E q feature reply τ hFeature hTolerance hReply
  calc
    _ ≤ |target - exact| + |exact - empiricalReply feature reply| := abs_sub_le _ _ _
    _ ≤ (accuracy - τ) + τ := add_le_add hSample h
    _ = accuracy := sub_add_cancel _ _

/-- The empirical coefficient bound applies to the actual Born features
of the training query states and their output observables. -/
theorem empirical_observable_reply_accurate
    (E : CPTPMap I I) (q : S → ProcessQuery I) (P : HermitianMat I ℂ) (reply : S → ℝ)
    (target accuracy τ : ℝ) (hP : ‖P.mat‖ ≤ 1)
    (hTolerance : ∀ s, (q s).tolerance ≤ τ) (hReply : ∀ s, (q s).accepts E (reply s)) :
    let feature := fun s => inner ℝ P (q s).input.M
    (|target - empiricalReply feature
      (fun s => inner ℝ (q s).observable (E (q s).input).M)| ≤ accuracy - τ) →
      |target - empiricalReply feature reply| ≤ accuracy := by
  intro feature hSample
  exact empirical_reply_accurate E q feature reply target accuracy τ
    (fun s => observable_expectation_abs_le_one P (q s).input hP) hTolerance hReply hSample

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
