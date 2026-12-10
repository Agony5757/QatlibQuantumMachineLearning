module

public import QuantumInfo.Channels.CPTP
public import QuantumInfo.ForMathlib.HermitianMat.Inner
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Quantum process statistical queries and the finite replacement-channel reduction. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A physical input state, a norm-bounded observable, and a nonnegative
tolerance form a process statistical query in Definition 17. -/
structure ProcessQuery (I : Type*) [Fintype I] [DecidableEq I] where
  input : MState I
  observable : HermitianMat I ℂ
  norm_le : ‖observable.mat‖ ≤ 1
  tolerance : ℝ
  tolerance_nonneg : 0 ≤ tolerance

/-- Definition 17 tests the reply against the Born expectation after the
actual completely positive trace-preserving map is applied. -/
def ProcessQuery.accepts (q : ProcessQuery I) (E : CPTPMap I I) (reply : ℝ) : Prop :=
  |reply - inner ℝ q.observable (E q.input).M| ≤ q.tolerance

noncomputable instance (q : ProcessQuery I) (E : CPTPMap I I) (reply : ℝ) :
    Decidable (q.accepts E reply) := by
  unfold ProcessQuery.accepts
  infer_instance

/-- A preparation channel admits exactly the statistical replies determined
by its output state. Changing the input costs no extra state query. -/
theorem replacement_query_iff [Nonempty I] (q : ProcessQuery I) (out : MState I) (reply : ℝ) :
    q.accepts (CPTPMap.replacement out) reply ↔
      |reply - inner ℝ q.observable out.M| ≤ q.tolerance := by
  rw [ProcessQuery.accepts, CPTPMap.replacement_apply]

/-- The finite weighted version of the RMS-to-mean step in Eqs. (38)–(41). -/
theorem mean_error_le_of_mean_square {S : Type*} [Fintype S]
    (p guess : S → ℝ) (hp : ∀ i, 0 ≤ p i) (hMass : ∑ i, p i = 1)
    (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hError : ∑ i, p i * (guess i-a)^2 ≤ ε^2) :
    |(∑ i, p i * guess i)-a| ≤ ε := by
  have hWeighted : ∑ i, p i * (guess i-a) = (∑ i, p i * guess i)-a := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hMass, one_mul]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i)*(guess i-a))
  have hSqrt (i : S) : (Real.sqrt (p i))^2 = p i := Real.sq_sqrt (hp i)
  have hProd (i : S) : Real.sqrt (p i)*(Real.sqrt (p i)*(guess i-a)) = p i*(guess i-a) := by
    rw [← mul_assoc, Real.mul_self_sqrt (hp i)]
  simp_rw [hProd, hSqrt, mul_pow, hSqrt, hMass, one_mul, hWeighted] at hCS
  apply (sq_le_sq₀ (abs_nonneg _) hε).mp
  rw [sq_abs]
  exact hCS.trans hError

/-- On a preparation channel, averaging a predictor over a finite input
distribution recovers the fixed expectation within the RMS error. -/
theorem average_replacement_prediction [Nonempty I] {S J : Type*} [Fintype S]
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hMass : ∑ s, p s = 1)
    (inputs : S → MState I) (obs : J → HermitianMat I ℂ) (out : MState I)
    (guess : S → J → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hError : ∀ j, (∑ s, p s * (guess s j -
      inner ℝ (obs j) ((CPTPMap.replacement out) (inputs s)).M)^2) ≤ ε^2) :
    ∀ j, |(∑ s, p s * guess s j) - inner ℝ (obs j) out.M| ≤ ε := by
  intro j
  exact mean_error_le_of_mean_square p (fun s => guess s j) hp hMass _ hε (by
    simpa only [CPTPMap.replacement_apply] using hError j)

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
