module

public import QatlibQuantumMachineLearning.Papers.DataReupload19.SU2Geometry
public import Qatlib.Concepts.ManyBody.Fields.SpinorSampling.Model.BornCurrentRecords
public import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Classical and quantum kernel fusion for two-sample testing (`FuseTwoSample26`)

Formalizes exact finite-sample statements from Y. Terada, Y. Ogio, K. Arai, H. Tezuka,
and Y. Tanaka (`arXiv:2511.20941v2`):

* Section 4.1.2, Eq. (2): unbiasedness of the ordered-pair and cross-sample squared-MMD estimator;
* Section 4.1.3–4.1.6, Eqs. (4), (5), and (9): the FUSE log-sum-exp statistic, permutation
  distribution invariance, conservative ties, and the constant-statistic counterexample `e001`
  to the printed weak-quantile rejection rule;
* Section 4.1.5, Eqs. (7)–(8): the single-qubit `R_y|+⟩` overlap and fidelity identity.

A general Type-I bound for randomized permutation subsets and arbitrary tie configurations remains
open. Empirical test-power comparisons are outside the theorem scope.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.SpinorSampling.Model
open QatlibQuantumMachineLearning.Papers.DataReupload19

namespace QatlibQuantumMachineLearning.Papers.FuseTwoSample26

noncomputable section

/-- The empirical cumulative distribution function used by the permutation quantile. -/
def empiricalCDF {ι : Type*} [Fintype ι] (f : ι → ℝ) (r : ℝ) : ℝ :=
  ((Finset.univ.filter fun a => f a ≤ r).card : ℝ) / Fintype.card ι

/-- The finite-sample quantile in Eq. (3), written as an infimum over empirical-CDF levels. -/
def empiricalQuantile {ι : Type*} [Fintype ι] (q : ℝ) (f : ι → ℝ) : ℝ :=
  sInf {r : ℝ | q ≤ empiricalCDF f r}

lemma empiricalCDF_const {ι : Type*} [Fintype ι] [Nonempty ι] (c r : ℝ) :
    empiricalCDF (fun _ : ι => c) r = if c ≤ r then 1 else 0 := by
  classical
  unfold empiricalCDF
  by_cases h : c ≤ r <;> simp [h, Fintype.card_ne_zero]

/-- For a constant permutation family, the quantile is the same constant and the printed weak
rule rejects with probability one; the strict rule rejects with probability zero (`e001`). -/
theorem constant_quantile_rejection_e001 {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (c : ℝ) :
    empiricalQuantile q (fun _ : ι => c) = c ∧
      ((∑ _a : ι, if c ≥ empiricalQuantile q (fun _ : ι => c) then (1 : ℝ) else 0) /
        Fintype.card ι = 1) ∧
      ((∑ _a : ι, if c > empiricalQuantile q (fun _ : ι => c) then (1 : ℝ) else 0) /
        Fintype.card ι = 0) := by
  have hset : {r : ℝ | q ≤ empiricalCDF (fun _ : ι => c) r} = Set.Ici c := by
    ext r
    by_cases h : c ≤ r <;> simp [empiricalCDF_const, h, hq0, hq1]
  have hq : empiricalQuantile q (fun _ : ι => c) = c := by
    unfold empiricalQuantile
    rw [hset, csInf_Ici]
  refine ⟨hq, ?_, ?_⟩
  · simp [hq, Fintype.card_ne_zero]
  · simp [hq]

/-- The single-qubit state `R_y(x)|+⟩` used in Eq. (7). -/
noncomputable def encodedState (x : ℝ) : Fin 2 → ℂ := (rotY x).mulVec ketPlus

/-- The inner product of two `R_y|+⟩` encodings is `cos((x-x')/2)`. -/
theorem encodedState_inner (x x' : ℝ) :
    star (encodedState x) ⬝ᵥ encodedState x' = (Real.cos ((x - x') / 2) : ℂ) := by
  simp only [encodedState, rotY, ketPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
    map_add, map_mul, map_neg, map_div₀, map_one, Complex.conj_ofReal, Matrix.of_apply,
    Matrix.cons_val_fin_one]
  rw [show (x - x') / 2 = x / 2 - x' / 2 by ring, Real.cos_sub]
  have hsqR : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast hsqR
  have hsq' : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [pow_two]
    exact hsq
  have hs0R : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hs0R)
  push_cast
  field_simp [hs0]
  rw [hsq']
  ring

/-- Eq. (8): the pure-state fidelity of the two single-qubit encodings is `cos²((x-x')/2)`. -/
theorem encodedState_fidelity (x x' : ℝ) :
    pureFidelity (encodedState x) (encodedState x') = Real.cos ((x - x') / 2) ^ 2 := by
  rw [pureFidelity, encodedState_inner, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The two-draw kernel mean used by each within-sample term of squared MMD. -/
def kernelMean {X : Type*} [Fintype X] [DecidableEq X] (p : FinDist X)
    (k : X → X → ℝ) : ℝ := p.expect (fun x => p.expect (k x))

/-- The independent two-draw kernel mean for the cross-sample term. -/
def crossKernelMean {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (p : FinDist X) (q : FinDist Y) (k : X → Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p.prob x * q.prob y * k x y

/-- The empirical average over all `n*m` cross-sample kernel evaluations. -/
def crossMean {X Y : Type*} {n m : ℕ} (k : X → Y → ℝ)
    (ω : Fin n → X) (ν : Fin m → Y) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin m, k (ω i) (ν j)) / (n * m : ℕ)

/-- The unbiased squared-MMD estimator in Eq. (2). -/
def mmdStatistic {X : Type*} [DecidableEq X] {n m : ℕ}
    (k : X → X → ℝ) (ω : Fin n → X) (ν : Fin m → X) : ℝ :=
  orderedUStatistic (fun x x' : X => k x x') ω +
    orderedUStatistic (fun y y' : X => k y y') ν - 2 * crossMean k ω ν

private lemma joint_expect_left {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n m : ℕ} (p : FinDist X) (q : FinDist Y)
    (f : (Fin n → X) → ℝ) :
    (∑ z : (Fin n → X) × (Fin m → Y), p.probOf z.1 * q.probOf z.2 * f z.1) =
      ∑ ω : Fin n → X, p.probOf ω * f ω := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ ω : Fin n → X, (p.probOf ω * f ω) * ∑ ν : Fin m → Y, q.probOf ν := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      ring
    _ = _ := by simp [FinDist.sum_probOf]

private lemma joint_expect_right {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n m : ℕ} (p : FinDist X) (q : FinDist Y)
    (f : (Fin m → Y) → ℝ) :
    (∑ z : (Fin n → X) × (Fin m → Y), p.probOf z.1 * q.probOf z.2 * f z.2) =
      ∑ ν : Fin m → Y, q.probOf ν * f ν := by
  rw [Fintype.sum_prod_type]
  change (∑ ω : Fin n → X, ∑ ν : Fin m → Y, p.probOf ω * q.probOf ν * f ν) = _
  calc
    _ = ∑ ω : Fin n → X, p.probOf ω * (∑ ν : Fin m → Y, q.probOf ν * f ν) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      ring
    _ = _ := by rw [← Finset.sum_mul, p.sum_probOf, one_mul]

private lemma cross_coordinate_expect {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n m : ℕ} (p : FinDist X) (q : FinDist Y)
    (k : X → Y → ℝ) (i : Fin n) (j : Fin m) :
    (∑ z : (Fin n → X) × (Fin m → Y), p.probOf z.1 * q.probOf z.2 * k (z.1 i) (z.2 j)) =
      crossKernelMean p q k := by
  rw [Fintype.sum_prod_type]
  change (∑ ω : Fin n → X, ∑ ν : Fin m → Y,
    p.probOf ω * q.probOf ν * k (ω i) (ν j)) = _
  calc
    _ = ∑ ω : Fin n → X, p.probOf ω *
          (∑ ν : Fin m → Y, q.probOf ν * k (ω i) (ν j)) := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ν _
      ring
    _ = ∑ x, p.prob x * (∑ ν : Fin m → Y, q.probOf ν * k x (ν j)) := by
      exact FinDist.expect_coord p i
        (fun x => ∑ ν : Fin m → Y, q.probOf ν * k x (ν j))
    _ = ∑ x, p.prob x * q.expect (k x) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [FinDist.expect_coord q j (k x)]
      rfl
    _ = crossKernelMean p q k := by
      simp only [FinDist.expect, crossKernelMean, Finset.mul_sum, mul_assoc]

private lemma record_pair_sum_swap {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n m : ℕ}
    (A : (Fin n → X) → (Fin m → Y) → Fin n → Fin m → ℝ) :
    (∑ ω : Fin n → X, ∑ ν : Fin m → Y, ∑ i : Fin n, ∑ j : Fin m, A ω ν i j) =
      ∑ i : Fin n, ∑ j : Fin m, ∑ ω : Fin n → X, ∑ ν : Fin m → Y, A ω ν i j := by
  calc
    _ = ∑ ω : Fin n → X, ∑ i : Fin n, ∑ ν : Fin m → Y, ∑ j : Fin m, A ω ν i j := by
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ ω : Fin n → X, ∑ ν : Fin m → Y, ∑ j : Fin m, A ω ν i j :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ ω : Fin n → X, ∑ j : Fin m, ∑ ν : Fin m → Y, A ω ν i j := by
          apply Finset.sum_congr rfl
          intro ω _
          rw [Finset.sum_comm]
        _ = _ := Finset.sum_comm

/-- The cross-sample average is unbiased for the independent two-draw kernel mean. -/
theorem crossMean_unbiased {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {n m : ℕ} (p : FinDist X) (q : FinDist Y)
    (k : X → Y → ℝ) (hn : 0 < n) (hm : 0 < m) :
    (∑ z : (Fin n → X) × (Fin m → Y), p.probOf z.1 * q.probOf z.2 * crossMean k z.1 z.2) =
      crossKernelMean p q k := by
  have hD : ((n * m : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_ne_zero hn.ne' hm.ne')
  simp only [crossMean, ← mul_div_assoc]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.sum_div]
  simp_rw [Finset.mul_sum]
  rw [record_pair_sum_swap]
  calc
    _ = (∑ _i : Fin n, ∑ _j : Fin m, crossKernelMean p q k) / (n * m : ℕ) := by
      apply congrArg (fun a : ℝ => a / (n * m : ℕ))
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      have h := cross_coordinate_expect p q k i j
      rw [Fintype.sum_prod_type] at h
      exact h
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ← Nat.cast_mul]
      exact mul_div_cancel_left₀ _ hD

/-- Eq. (2) is unbiased for squared MMD under independent finite samples with `n,m ≥ 2`. -/
theorem mmdStatistic_unbiased {X : Type*} [Fintype X]
    [DecidableEq X] {n m : ℕ} (p q : FinDist X)
    (k : X → X → ℝ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (∑ z : (Fin n → X) × (Fin m → X), p.probOf z.1 * q.probOf z.2 * mmdStatistic k z.1 z.2) =
      kernelMean p (fun x x' => k x x') + kernelMean q (fun y y' => k y y') -
        2 * crossKernelMean p q k := by
  have hlin : ∀ z : (Fin n → X) × (Fin m → X),
      p.probOf z.1 * q.probOf z.2 * mmdStatistic k z.1 z.2 =
        p.probOf z.1 * q.probOf z.2 * orderedUStatistic (fun x x' : X => k x x') z.1 +
          p.probOf z.1 * q.probOf z.2 * orderedUStatistic (fun y y' : X => k y y') z.2 -
          2 * (p.probOf z.1 * q.probOf z.2 * crossMean k z.1 z.2) := by
    intro z
    unfold mmdStatistic
    ring
  simp only [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [joint_expect_left, joint_expect_right, crossMean_unbiased p q k (by omega) (by omega),
    ordered_ustatistic_unbiased p _ hn, ordered_ustatistic_unbiased q _ hm]
  rfl

/-- FUSE-1's finite-prior log-sum-exp statistic (Eq. 5). -/
def fuseStatistic {κ : Type*} [Fintype κ] (π : κ → ℝ) (lam : ℝ) (values : κ → ℝ) : ℝ :=
  (1 / lam) * Real.log (∑ k, π k * Real.exp (lam * values k))

/-- The uniform finite-group average of any real-valued permutation statistic. -/
def permutationMean {ι : Type*} [Fintype ι] [Group ι] (τ : ι → ℝ) : ℝ :=
  (∑ σ : ι, τ σ) / Fintype.card ι

/-- Left multiplication preserves every permutation-statistic average, including FUSE-1. -/
theorem permutationMean_mul_left {ι : Type*} [Fintype ι] [Group ι]
    (τ : ι → ℝ) (σ : ι) : permutationMean (fun π => τ (σ * π)) = permutationMean τ := by
  unfold permutationMean
  congr 1
  exact (Group.mulLeft_bijective σ).sum_comp τ

/-- The empirical CDF of a permutation-statistic family. -/
def permutationCDF {ι : Type*} [Fintype ι] [Group ι] (τ : ι → ℝ) (r : ℝ) : ℝ :=
  permutationMean (fun π => if τ π ≤ r then 1 else 0)

/-- The whole permutation distribution is invariant under left relabelling. -/
theorem permutationCDF_mul_left {ι : Type*} [Fintype ι] [Group ι]
    (τ : ι → ℝ) (σ : ι) (r : ℝ) :
    permutationCDF (fun π => τ (σ * π)) r = permutationCDF τ r := by
  exact permutationMean_mul_left (fun π => if τ π ≤ r then 1 else 0) σ

/-- Conservative permutation p-value, counting all ties at least as extreme as the observation. -/
def conservativePValue {ι : Type*} [Fintype ι] [Group ι] (τ : ι → ℝ) : ℝ :=
  permutationMean (fun π => if τ 1 ≤ τ π then 1 else 0)

/-- The conservative tie rule never rejects a constant statistic at any level below one. -/
theorem conservativePValue_const {ι : Type*} [Fintype ι] [Group ι] [Nonempty ι] (c : ℝ) :
    conservativePValue (fun _ : ι => c) = 1 := by
  simp [conservativePValue, permutationMean, Fintype.card_ne_zero]

end

end QatlibQuantumMachineLearning.Papers.FuseTwoSample26
