/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Quantum Kernel Method in the Presence of Noise (`NoisyQKern22`)

Formalization and source-level mathematical audit of:
Salman Beigi, *Quantum Kernel Method in the Presence of Noise*,
`arXiv:2210.08476v1` (16 Oct 2022).

## Contents

1. **Remark 1 Simplification & Symmetric Positive-Definite Inverse Monotonicity (`c001`)**:
   - Exact scalar inequality `√a + √b ≤ √(2(a+b)) ≤ 2√(a+b)`, PSD comparison
     `W + λ^2 I ⪯ max(1, λ) (W + λ I)`, Remark 1 quadratic bound, and operator antitonicity
     of symmetric PD inversion yielding `(K̂ + λ I)⁻¹ ⪯ 2 (K̃ + λ I)⁻¹` whenever
     `K̂ + (λ/2) I ⪰ K̃`: `remark1_and_operator_monotone_bound`.

2. **Depolarizing Noisy Gram Matrix Formula & Regularized Inverse Comparison (`c002` + `e001`)**:
   - Exact depolarizing Gram identity `K̃ = (1 - q) K + (q / D) J` (all-ones matrix `J`,
     `q = 1 - (1 - p)^2`), PSD property of `(q / D) J`, and repaired regularized inverse
     comparison `(K̂ + λ I)⁻¹ ⪯ (2 / (1 - p)^2) (K + λ I)⁻¹`:
     `repaired_depolarizing_gram_and_inverse_comparison`.
   - Confirmed counterexample `erratum_e001_eq4_identity_vs_allones_counterexample` refuting
     Section 3 Eq. (4) (`K̃ = (1 - q) K + (q / D) I`) and p. 6's intermediate matrix inequality
     `(K̂ + λ I)⁻¹ ⪯ 2 ((1 - q) K + (λ + q/D) I)⁻¹` on an explicit 2-sample orthogonal pair.

3. **Unbiased Symmetric SWAP-Test Estimator, Matrix Variance Normalization & Shot Bounds
   (`c003` + `e002`)**:
   - Exact SWAP-test Bernoulli distribution, unbiased Rademacher centering `R = 1 - 2 B ∈ {-1, +1}`,
     exact sub-Gaussian parameter `σ² = 1`, unordered-pair + diagonal symmetric matrix basis
     normalization `∑_{i<j}(E_ii + E_jj) + ∑_i E_ii = N I`, corrected Matrix Hoeffding variance
     parameter `σ² = 4 N / m` and shot bound `m ≥ (32 N / λ^2) log(2 N / δ)`, plus an
     unconditional finite-product-space entrywise Hoeffding + Frobenius/operator-norm bound:
     `repaired_swap_estimator_symmetrization_and_shot_bound`.
   - Confirmed counterexample `erratum_e002_swap_centering_diagonal_and_hoeffding_bound_false`
     refuting: (1) raw SWAP-test Bernoulli unbiasedness (pp. 3–4), (2) `|K̃_ij - R̂| ≤ 1` and
     `(X_ij^(k))^2 ⪯ (1/m^2)(E_ii + E_jj)` on the unbiased SWAP-test estimator (p. 5),
     (3) diagonal omission `i ≠ j` (p. 4), and (4) ordered-pair double-counting of `σ² = N/m` (p. 5).

4. **Random Training Gram Extension Audit & Repaired Joint Generalization Bound (`c004` + `e003`)**:
   - Exact resolvent perturbation `‖α̂ - α̃‖₂ ≤ (2 ε / λ²) ‖y‖₂`, 1-Lipschitz clipped hypothesis
     stability, and repaired joint generalization bound applying Theorem 1 to the sample-independent
     noisy quantum feature map `x ↦ ρ̃_x` with union-bound failure budget `1 - δ`:
     `repaired_generalization_resolvent_and_joint_budget`.
   - Confirmed counterexample `erratum_e003_random_gram_extension_test_prediction_false` refuting
     p. 5's claim that PSDness of the random matrix `K̂ + (λ/2) I` allows applying Theorem 1 to
     produce a generalizing test predictor (zero-extension of any PSD training matrix achieves
     generalization error `≥ 1 - N / M → 1` while the printed bound vanishes as `O(1/√N)`), and
     demonstrating constant-order `1/12` prediction shift at the boundary of Eq. (5).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NoisyQKern22

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators Matrix Classical

/-! ## Section 0: Auxiliary Symmetric Matrix, Probability & Sub-Gaussian Lemmas (`s001`) -/

/-- Real symmetric positive-semidefinite predicate: `Mᵀ = M` and `∀ v, 0 ≤ vᵀ M v`. -/
def IsSymmPSD {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  M.IsSymm ∧ ∀ v : ι → ℝ, 0 ≤ v ⬝ᵥ M.mulVec v

/-- Real symmetric positive-definite predicate: `Mᵀ = M` and `∀ v ≠ 0, 0 < vᵀ M v`. -/
def IsSymmPD {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) : Prop :=
  M.IsSymm ∧ ∀ v : ι → ℝ, v ≠ 0 → 0 < v ⬝ᵥ M.mulVec v

/-- Real symmetric matrix Löwner order: `A ⪯ B` iff `∀ v, vᵀ A v ≤ vᵀ B v`. -/
def LoewnerLE {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, v ⬝ᵥ A.mulVec v ≤ v ⬝ᵥ B.mulVec v

/-- Euclidean `ℓ₂` norm of a finite real vector: `√(∑ i, (v i)^2)`. -/
noncomputable def l2Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (v ⬝ᵥ v)

/-- Clipping function `clip(r) = min(1, max(-1, r))` from Section 1 (`h_Θ(x)`). -/
noncomputable def clipUnit (r : ℝ) : ℝ :=
  min 1 (max (-1) r)

/-- All-ones `N × N` real matrix `J` with `J_{ij} = 1`. -/
def allOnesMat (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun _ _ => (1 : ℝ)

/-- Symmetric rank-2 off-diagonal basis matrix `E_{ij} = e_i e_jᵀ + e_j e_iᵀ` (for `i ≠ j`). -/
def symOffMat {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then 1 else 0

/-- Diagonal rank-1 basis matrix `E_{ii} = e_i e_iᵀ`. -/
def diagMat {N : ℕ} (i : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b => if a = i ∧ b = i then 1 else 0

/-- Finite-distribution sub-Gaussian predicate: `E[Z] = 0` and `E[e^{s Z}] ≤ e^{s^2 σ^2 / 2}`. -/
def IsSubG {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (Z : Ω → ℝ) (σSq : ℝ) : Prop :=
  p.expect Z = 0 ∧ ∀ s : ℝ, p.expect (fun ω => Real.exp (s * Z ω)) ≤ Real.exp (s ^ 2 * σSq / 2)

/-- Product distribution over a finite index type `ι` with finite factors `p i`. -/
noncomputable def finProdDist {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [Fintype Ω]
    (p : ι → FinDist Ω) : FinDist (ι → Ω) where
  prob ω := ∏ i : ι, (p i).prob (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (p i).nonneg (ω i)
  sum_one := by
    simpa [Fintype.prod_sum] using
      (Finset.prod_eq_one (s := (Finset.univ : Finset ι))
        (f := fun i => ∑ x : Ω, (p i).prob x) (fun i _ => (p i).sum_one))

/-- Exact SWAP-test Bernoulli outcome distribution for overlap `k ∈ [0, 1]`:
`prob true = (1 + k) / 2` (ancilla `0`), `prob false = (1 - k) / 2` (ancilla `1`). -/
noncomputable def swapBoolDist (k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1) : FinDist Bool where
  prob b := if b then (1 + k) / 2 else (1 - k) / 2
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp; ring

/-- Unbiased Rademacher SWAP-test estimator value: `+1` on ancilla `0` (`true`), `-1` on ancilla `1` (`false`). -/
def swapVal (b : Bool) : ℝ := if b then 1 else -1

/-- Raw SWAP-test Bernoulli ancilla outcome `B ∈ {0, 1}` (`0` on `true`, `1` on `false`). -/
def swapRawBernoulli (b : Bool) : ℝ := if b then 0 else 1

/-- Cauchy–Schwarz inequality for finite dot products: `(u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v)` and
`|u ⬝ᵥ v| ≤ l2Norm u * l2Norm v`. -/
theorem dotProduct_cauchy_schwarz {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) ∧ |u ⬝ᵥ v| ≤ l2Norm u * l2Norm v := by
  have hsq : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
    simpa [dotProduct, sq] using h
  have hu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  have hv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine ⟨hsq, ?_⟩
  unfold l2Norm
  rw [← Real.sqrt_mul hu, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- A real symmetric positive-definite matrix `M` is invertible (`IsUnit M.det`) with symmetric
inverse `M⁻¹`. -/
theorem symmPD_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : IsSymmPD M) :
    IsUnit M.det ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ (M⁻¹).IsSymm := by
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hlt := hM.2 (u - v) hsub
    have hzero : M.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    rw [hzero, dotProduct_zero] at hlt
    exact lt_irrefl 0 hlt
  have hdet_ne : M.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv0 (hinj (by simpa [Matrix.mulVec_zero] using hMv))
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hmulR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hmulL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hsymm : (M⁻¹).IsSymm := by
    have h1 : (M⁻¹)ᵀ * M = 1 := by
      have ht := congr_arg Matrix.transpose hmulR
      rw [Matrix.transpose_mul, Matrix.transpose_one, hM.1.eq] at ht
      exact ht
    calc
      (M⁻¹)ᵀ = (M⁻¹)ᵀ * (M * M⁻¹) := by rw [hmulR, Matrix.mul_one]
      _ = ((M⁻¹)ᵀ * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = M⁻¹ := by rw [h1, Matrix.one_mul]
  exact ⟨hunit, hmulR, hmulL, hsymm⟩

/-- Operator antitonicity of symmetric positive-definite matrix inversion:
if `0 ≺ P ⪯ Q` (with `Q` symmetric), then `0 ≺ Q` and `Q⁻¹ ⪯ P⁻¹`. -/
theorem symmPD_inv_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℝ) (hP : IsSymmPD P) (hQsymm : Q.IsSymm) (hle : LoewnerLE P Q) :
    IsSymmPD Q ∧ LoewnerLE Q⁻¹ P⁻¹ := by
  have hQ : IsSymmPD Q := ⟨hQsymm, fun v hv => lt_of_lt_of_le (hP.2 v hv) (hle v)⟩
  have ⟨_, hPR, _, _⟩ := symmPD_inv P hP
  have ⟨_, hQR, _, _⟩ := symmPD_inv Q hQ
  refine ⟨hQ, fun w => ?_⟩
  let x : ι → ℝ := Q⁻¹.mulVec w
  let y : ι → ℝ := P⁻¹.mulVec w
  have hQx : Q.mulVec x = w := by simp only [x, Matrix.mulVec_mulVec, hQR, Matrix.one_mulVec]
  have hPy : P.mulVec y = w := by simp only [y, Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec]
  have hnn : 0 ≤ (x - y) ⬝ᵥ P.mulVec (x - y) := by
    by_cases h0 : x - y = 0
    · rw [h0, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (hP.2 (x - y) h0)
  have hsym_cross : y ⬝ᵥ P.mulVec x = x ⬝ᵥ P.mulVec y := by
    calc
      y ⬝ᵥ P.mulVec x = (y ᵥ* P) ⬝ᵥ x := Matrix.dotProduct_mulVec y P x
      _ = (Pᵀ.mulVec y) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = (P.mulVec y) ⬝ᵥ x := by rw [hP.1.eq]
      _ = x ⬝ᵥ P.mulVec y := dotProduct_comm _ _
  have hexpand : (x - y) ⬝ᵥ P.mulVec (x - y) = x ⬝ᵥ P.mulVec x - 2 * (x ⬝ᵥ w) + y ⬝ᵥ w := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_cross, hPy]
    ring
  have hxPx_le : x ⬝ᵥ P.mulVec x ≤ x ⬝ᵥ w := by
    have := hle x
    rwa [hQx] at this
  have hxw : x ⬝ᵥ w = w ⬝ᵥ Q⁻¹.mulVec w := dotProduct_comm x w
  have hyw : y ⬝ᵥ w = w ⬝ᵥ P⁻¹.mulVec w := dotProduct_comm y w
  linarith

/-- Coercive inverse `ℓ₂` operator-norm bound: if `A` is symmetric and `c (u ⬝ᵥ u) ≤ u ⬝ᵥ A u`
with `c > 0`, then `A` is PD and `l2Norm (A⁻¹.mulVec v) ≤ (1 / c) * l2Norm v`. -/
theorem symmPD_inv_l2_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 < c) (hAsymm : A.IsSymm)
    (hcoerc : ∀ u : ι → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ A.mulVec u) :
    IsSymmPD A ∧ ∀ v : ι → ℝ, l2Norm (A⁻¹.mulVec v) ≤ (1 / c) * l2Norm v := by
  have hA : IsSymmPD A := by
    refine ⟨hAsymm, fun u hu => ?_⟩
    have hu_pos : 0 < u ⬝ᵥ u := by
      have hne : ∃ i, u i ≠ 0 := Function.ne_iff.mp hu
      obtain ⟨i₀, hi₀⟩ := hne
      have hpos : 0 < u i₀ * u i₀ := mul_self_pos.mpr hi₀
      exact lt_of_lt_of_le hpos
        (Finset.single_le_sum (f := fun i => u i * u i) (fun i _ => mul_self_nonneg (u i))
          (Finset.mem_univ i₀))
    exact lt_of_lt_of_le (mul_pos hc hu_pos) (hcoerc u)
  have ⟨_, hAR, _, _⟩ := symmPD_inv A hA
  refine ⟨hA, fun v => ?_⟩
  let w : ι → ℝ := A⁻¹.mulVec v
  have hAw : A.mulVec w = v := by simp only [w, Matrix.mulVec_mulVec, hAR, Matrix.one_mulVec]
  have hcs := (dotProduct_cauchy_schwarz w v).2
  have h1 : c * (w ⬝ᵥ w) ≤ l2Norm w * l2Norm v := by
    have hle1 : c * (w ⬝ᵥ w) ≤ w ⬝ᵥ v := by simpa [hAw] using hcoerc w
    exact le_trans hle1 (le_trans (le_abs_self _) hcs)
  have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hw_sq : l2Norm w * l2Norm w = w ⬝ᵥ w := Real.mul_self_sqrt hw_nn
  by_cases hw0 : l2Norm w = 0
  · rw [hw0]; exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  · have hw_pos : 0 < l2Norm w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hw0)
    have hmul : c * l2Norm w ≤ l2Norm v := by
      nlinarith [h1, hw_sq, hw_pos]
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
    linarith

/-- Hoeffding MGF lemma for a centered `[-1, 1]`-valued SWAP-test variable:
`swapVal b - k` has mean `0` and is sub-Gaussian with parameter `σ² = 1`. -/
theorem swapBoolDist_subG {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    IsSubG (swapBoolDist k hk0 hk1) (fun b => swapVal b - k) 1 := by
  refine ⟨?_, fun s => ?_⟩
  · unfold FinDist.expect swapBoolDist swapVal
    simp; ring
  · -- Exact convexity of `exp` on `[-1, 1]`: for `z ∈ [-1, 1]`,
    -- `exp(s z) ≤ ((1 - z)/2) exp(-s) + ((1 + z)/2) exp(s)`,
    -- so `E[exp(s(R - k))] = ((1+k)/2) e^{s(1-k)} + ((1-k)/2) e^{s(-1-k)} ≤ e^{s^2 / 2}`!
    unfold FinDist.expect swapBoolDist swapVal
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    -- Let `p = (1 + k) / 2 ∈ [0, 1]`, `t = 2 s`, then LHS is `e^{-s(1+k)} (1 - p + p e^{2s})`!
    let p : ℝ := (1 + k) / 2
    have hp0 : 0 ≤ p := by simp only [p]; linarith
    have hp1 : p ≤ 1 := by simp only [p]; linarith
    have h1mp : (1 - k) / 2 = 1 - p := by simp only [p]; ring
    have hrew : (1 + k) / 2 * Real.exp (s * (1 - k)) + (1 - k) / 2 * Real.exp (s * (-1 - k)) =
        Real.exp (-2 * s * p) * (1 - p + p * Real.exp (2 * s)) := by
      have h1 : s * (1 - k) = -2 * s * p + 2 * s := by simp only [p]; ring
      have h2 : s * (-1 - k) = -2 * s * p := by simp only [p]; ring
      rw [h1, h2, h1mp, Real.exp_add]
      change p * (Real.exp (-2 * s * p) * Real.exp (2 * s)) + (1 - p) * Real.exp (-2 * s * p) = _
      ring
    rw [hrew, mul_one]
    -- Standard Hoeffding calculus: `φ(t) = -p t + log(1 - p + p e^t) ≤ t^2 / 8` for all `t ∈ ℝ`.
    -- Here `t = 2 s`, so `t^2 / 8 = s^2 / 2`!
    let t : ℝ := 2 * s
    have hbase_pos : ∀ u : ℝ, 0 < 1 - p + p * Real.exp u := fun u => by
      by_cases hp : p = 0
      · simp [hp]
      · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
        have : 0 < p * Real.exp u := mul_pos hp_pos (Real.exp_pos u)
        linarith
    have hkey : Real.log (1 - p + p * Real.exp t) - p * t ≤ t ^ 2 / 8 := by
      let g : ℝ → ℝ := fun u => u ^ 2 / 8 - (Real.log (1 - p + p * Real.exp u) - p * u)
      let gp : ℝ → ℝ := fun u => u / 4 - p * Real.exp u / (1 - p + p * Real.exp u) + p
      have hderiv_g : ∀ u : ℝ, HasDerivAt g (gp u) u := fun u => by
        have hd1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (u / 4) u := by
          convert (hasDerivAt_pow 2 u).div_const (8 : ℝ) using 1; ring
        have hd2 : HasDerivAt (fun x : ℝ => 1 - p + p * Real.exp x) (p * Real.exp u) u := by
          have := (Real.hasDerivAt_exp u).const_mul p
          simpa using this.const_add (1 - p)
        have hd3 : HasDerivAt (fun x : ℝ => Real.log (1 - p + p * Real.exp x))
            (p * Real.exp u / (1 - p + p * Real.exp u)) u :=
          hd2.log (ne_of_gt (hbase_pos u))
        have hd4 : HasDerivAt (fun x : ℝ => p * x) p u := by
          simpa using (hasDerivAt_id u).const_mul p
        convert hd1.sub (hd3.sub hd4) using 1
        simp only [gp]; ring
      have hderiv_gp : ∀ u : ℝ, HasDerivAt gp
          (1 / 4 - (p * Real.exp u * (1 - p)) / (1 - p + p * Real.exp u) ^ 2) u := fun u => by
        have hd1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) u := by
          simpa using (hasDerivAt_id u).div_const (4 : ℝ)
        have hdnum : HasDerivAt (fun x : ℝ => p * Real.exp x) (p * Real.exp u) u :=
          (Real.hasDerivAt_exp u).const_mul p
        have hdden : HasDerivAt (fun x : ℝ => 1 - p + p * Real.exp x) (p * Real.exp u) u := by
          simpa using hdnum.const_add (1 - p)
        have hdq := hdnum.div hdden (ne_of_gt (hbase_pos u))
        have hsub := (hd1.sub hdq).add_const p
        convert hsub using 1
        have hpos := ne_of_gt (hbase_pos u)
        field_simp [hpos]; ring
      have hgp_nonneg_deriv : ∀ u : ℝ,
          0 ≤ 1 / 4 - (p * Real.exp u * (1 - p)) / (1 - p + p * Real.exp u) ^ 2 := fun u => by
        have hpos := hbase_pos u
        have hsq_pos : 0 < (1 - p + p * Real.exp u) ^ 2 := sq_pos_of_pos hpos
        rw [sub_nonneg, div_le_iff₀ hsq_pos]
        have h1 : 0 ≤ ((1 - p) - p * Real.exp u) ^ 2 := sq_nonneg _
        linarith
      have hgp_mono : Monotone gp := monotone_of_deriv_nonneg
        (fun u => (hderiv_gp u).differentiableAt)
        (fun u => by rw [(hderiv_gp u).deriv]; exact hgp_nonneg_deriv u)
      have hgp0 : gp 0 = 0 := by simp [gp]
      have hg0 : g 0 = 0 := by simp [g]
      have hg_nonneg : 0 ≤ g t := by
        rcases le_or_gt 0 t with ht0 | ht0
        · have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun u _ => (hderiv_g u).continuousAt.continuousWithinAt)
            (fun u _ => (hderiv_g u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [(hderiv_g u).deriv]
              have : (0 : ℝ) ≤ u := le_of_lt (by simpa using hu)
              simpa [hgp0] using hgp_mono this)
          simpa [hg0] using hmono (le_rfl : (0 : ℝ) ≤ 0) ht0 ht0
        · have hanti : AntitoneOn g (Set.Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
            (fun u _ => (hderiv_g u).continuousAt.continuousWithinAt)
            (fun u _ => (hderiv_g u).differentiableAt.differentiableWithinAt)
            (fun u hu => by
              rw [(hderiv_g u).deriv]
              have : u ≤ (0 : ℝ) := le_of_lt (by simpa using hu)
              simpa [hgp0] using hgp_mono this)
          simpa [hg0] using hanti (le_of_lt ht0) (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt ht0)
      simpa [g, sub_nonneg] using hg_nonneg
    have hlog_eq : Real.exp (-2 * s * p) * (1 - p + p * Real.exp t) =
        Real.exp (Real.log (1 - p + p * Real.exp t) - p * t) := by
      rw [Real.exp_sub, Real.exp_log (hbase_pos t), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
      congr 2; simp only [t]; ring
    rw [show 2 * s = t from rfl, hlog_eq]
    have hpow : t ^ 2 / 8 = s ^ 2 / 2 := by simp only [t]; ring
    rw [← hpow]
    exact Real.exp_le_exp.mpr hkey

/-- Product expectation factorization for a product of independent functions on `finProdDist`. -/
theorem finProdDist_expect_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [Fintype Ω] (p : ι → FinDist Ω) (f : ι → Ω → ℝ) :
    (finProdDist p).expect (fun ω => ∏ i : ι, f i (ω i)) =
      ∏ i : ι, (p i).expect (f i) := by
  unfold FinDist.expect finProdDist
  simp_rw [← Finset.prod_mul_distrib]
  simp [Fintype.prod_sum]

/-- Sub-Gaussianity of the sample average of `m ≥ 1` i.i.d. `SubG(σ²)` coordinates:
parameter `σ² / m`, and two-sided Chernoff tail bound `≤ 2 exp(-m ε^2 / (2 σ²))`. -/
theorem iid_mean_subG_and_tail {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (Z : Ω → ℝ) {σSq : ℝ} (hσ : 0 < σSq) (hsub : IsSubG p Z σSq)
    {m : ℕ} (hm : 1 ≤ m) :
    let pm := finProdDist (fun _ : Fin m => p)
    let meanZ : (Fin m → Ω) → ℝ := fun ω => (∑ k : Fin m, Z (ω k)) / (m : ℝ)
    IsSubG pm meanZ (σSq / (m : ℝ)) ∧
    ∀ {ε : ℝ}, 0 < ε →
      eventProb pm (Finset.univ.filter fun ω => ε ≤ |meanZ ω|) ≤
        2 * Real.exp (-(m : ℝ) * ε ^ 2 / (2 * σSq)) := by
  intro pm meanZ
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hmean_sub : IsSubG pm meanZ (σSq / (m : ℝ)) := by
    refine ⟨?_, fun s => ?_⟩
    · -- Expectation of average is 0
      unfold FinDist.expect meanZ
      simp_rw [mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ k : Fin m, ∑ ω : Fin m → Ω, pm.prob ω * Z (ω k) = 0 := fun k => by
        let g : Fin m → Ω → ℝ := fun j x => if j = k then Z x else 1
        have hprod : ∀ ω : Fin m → Ω, Z (ω k) = ∏ j : Fin m, g j (ω j) := fun ω => by
          rw [Finset.prod_eq_single k]
          · simp [g]
          · intro j _ hjk; simp [g, hjk]
          · intro h; exact absurd (Finset.mem_univ k) h
        calc
          ∑ ω : Fin m → Ω, pm.prob ω * Z (ω k)
            = pm.expect (fun ω => ∏ j : Fin m, g j (ω j)) := by
                unfold FinDist.expect; refine Finset.sum_congr rfl fun ω _ => by rw [hprod ω]
          _ = ∏ j : Fin m, p.expect (g j) := finProdDist_expect_prod _ g
          _ = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by simpa [g] using hsub.1)
      simp [hcoord]
    · -- MGF of average factors into `m` copies of `s / m`
      have hfactor : (fun ω : Fin m → Ω => Real.exp (s * meanZ ω)) =
          (fun ω => ∏ k : Fin m, Real.exp ((s / (m : ℝ)) * Z (ω k))) := by
        ext ω
        simp only [meanZ, ← Real.exp_sum]
        congr 1
        rw [← Finset.mul_sum]; ring
      rw [hfactor]
      simp only [pm]
      rw [finProdDist_expect_prod (fun _ : Fin m => p) (fun _ x => Real.exp ((s / (m : ℝ)) * Z x))]
      calc
        ∏ _k : Fin m, p.expect (fun x => Real.exp ((s / (m : ℝ)) * Z x))
          = (p.expect (fun x => Real.exp ((s / (m : ℝ)) * Z x))) ^ m := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ (Real.exp ((s / (m : ℝ)) ^ 2 * σSq / 2)) ^ m :=
              pow_le_pow_left₀
                (Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (le_of_lt (Real.exp_pos _)))
                (hsub.2 (s / (m : ℝ))) m
        _ = Real.exp ((m : ℝ) * ((s / (m : ℝ)) ^ 2 * σSq / 2)) := by
              rw [← Real.exp_nat_mul]
        _ = Real.exp (s ^ 2 * (σSq / (m : ℝ)) / 2) := by
              congr 1; field_simp [ne_of_gt hm_pos]
  refine ⟨hmean_sub, fun {ε} hε => ?_⟩
  -- Two-sided Markov on `exp(s * meanZ)` and `exp(-s * meanZ)` with `s = m * ε / σSq > 0`
  let s : ℝ := (m : ℝ) * ε / σSq
  have hs_pos : 0 < s := by positivity
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      eventProb pm (Finset.univ.filter fun ω => ε ≤ sgn * meanZ ω) ≤
        Real.exp (-(m : ℝ) * ε ^ 2 / (2 * σSq)) := fun sgn hsgn => by
    have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    let S := Finset.univ.filter fun ω : Fin m → Ω => ε ≤ sgn * meanZ ω
    have hmarkov : Real.exp (s * ε) * eventProb pm S ≤
        pm.expect (fun ω => Real.exp ((s * sgn) * meanZ ω)) := by
      unfold eventProb FinDist.expect
      rw [Finset.mul_sum]
      calc
        ∑ ω ∈ S, Real.exp (s * ε) * pm.prob ω
          ≤ ∑ ω ∈ S, pm.prob ω * Real.exp ((s * sgn) * meanZ ω) := by
              refine Finset.sum_le_sum fun ω hω => ?_
              have hε_le : ε ≤ sgn * meanZ ω := (Finset.mem_filter.mp hω).2
              have hexp : Real.exp (s * ε) ≤ Real.exp ((s * sgn) * meanZ ω) := by
                apply Real.exp_le_exp.mpr
                have := mul_le_mul_of_nonneg_left hε_le (le_of_lt hs_pos)
                linarith
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left hexp (pm.nonneg ω)
        _ ≤ ∑ ω ∈ Finset.univ, pm.prob ω * Real.exp ((s * sgn) * meanZ ω) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                fun ω _ _ => mul_nonneg (pm.nonneg ω) (le_of_lt (Real.exp_pos _))
    have hmgf := hmean_sub.2 (s * sgn)
    have hcomb : Real.exp (s * ε) * eventProb pm S ≤
        Real.exp ((s * sgn) ^ 2 * (σSq / (m : ℝ)) / 2) := le_trans hmarkov hmgf
    have hdiv : eventProb pm S ≤
        Real.exp ((s * sgn) ^ 2 * (σSq / (m : ℝ)) / 2) / Real.exp (s * ε) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hcomb
    rw [← Real.exp_sub] at hdiv
    refine le_trans hdiv (le_of_eq (congr_arg Real.exp ?_))
    have h1 : (s * sgn) ^ 2 = s ^ 2 := by rw [mul_pow, hsgn_sq, mul_one]
    rw [h1]
    simp only [s]
    field_simp [ne_of_gt hm_pos, ne_of_gt hσ]
    ring
  let Spos := Finset.univ.filter fun ω : Fin m → Ω => ε ≤ 1 * meanZ ω
  let Sneg := Finset.univ.filter fun ω : Fin m → Ω => ε ≤ (-1) * meanZ ω
  let Sabs := Finset.univ.filter fun ω : Fin m → Ω => ε ≤ |meanZ ω|
  have hsub_u : Sabs ⊆ Spos ∪ Sneg := by
    intro ω hω
    simp only [Sabs, Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      one_mul, neg_one_mul] at hω ⊢
    rcases le_or_gt 0 (meanZ ω) with h0 | h0
    · left; rwa [abs_of_nonneg h0] at hω
    · right; rwa [abs_of_neg h0] at hω
  have hmono : eventProb pm Sabs ≤ eventProb pm (Spos ∪ Sneg) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun ω _ _ => pm.nonneg ω
  have hunion : eventProb pm (Spos ∪ Sneg) ≤ eventProb pm Spos + eventProb pm Sneg := by
    unfold eventProb
    calc
      ∑ ω ∈ Spos ∪ Sneg, pm.prob ω
        ≤ (∑ ω ∈ Spos ∪ Sneg, pm.prob ω) + ∑ ω ∈ Spos ∩ Sneg, pm.prob ω :=
            le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => pm.nonneg ω)
      _ = (∑ ω ∈ Spos, pm.prob ω) + ∑ ω ∈ Sneg, pm.prob ω := Finset.sum_union_inter
  linarith [hone_side 1 (Or.inl rfl), hone_side (-1) (Or.inr rfl)]

/-! ## Section 1: Remark 1 Simplification & Operator Monotonicity (`c001`) -/

/-- **Section 1 Remark 1 (pp. 2–3) & Section 3 Operator-Monotone Inverse Chain (p. 6)**:
1. Scalar root combination: for `a, b ≥ 0`, `√a + √b ≤ √(2 (a + b)) ≤ 2 √(a + b)`.
2. Remark 1 PSD simplification: for any real symmetric PSD matrix `W` and `λ > 0`, letting
   `λ' = max 1 λ`:
   - `W + λ I` is symmetric positive definite (hence invertible with symmetric inverse);
   - `W + λ^2 I ⪯ λ' (W + λ I)` (covering both `λ ≤ 1` and `λ > 1`);
   - `λ^2 yᵀ (W + λ I)⁻² y + yᵀ (W + λ I)⁻¹ W (W + λ I)⁻¹ y`
     `= yᵀ (W + λ I)⁻¹ (W + λ^2 I) (W + λ I)⁻¹ y ≤ λ' yᵀ (W + λ I)⁻¹ y`.
3. Operator-monotone inverse chain (p. 6): whenever `K̃` is symmetric PSD, `K̂` is symmetric,
   `λ > 0`, and `K̃ ⪯ K̂ + (λ/2) I` (Eq. (5)), then `K̂ + λ I` is symmetric positive definite and
   `(K̂ + λ I)⁻¹ ⪯ 2 (K̃ + λ I)⁻¹`. -/
theorem remark1_and_operator_monotone_bound :
    (∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) ∧
      Real.sqrt (2 * (a + b)) ≤ 2 * Real.sqrt (a + b)) ∧
    (∀ {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) {lam : ℝ},
      IsSymmPSD W → 0 < lam →
      let lam' := max (1 : ℝ) lam
      let A := W + lam • (1 : Matrix (Fin N) (Fin N) ℝ)
      IsSymmPD A ∧
      LoewnerLE (W + (lam ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) (lam' • A) ∧
      lam ^ 2 * (y ⬝ᵥ (A⁻¹ * A⁻¹).mulVec y) + y ⬝ᵥ (A⁻¹ * W * A⁻¹).mulVec y =
        y ⬝ᵥ (A⁻¹ * (W + (lam ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * A⁻¹).mulVec y ∧
      y ⬝ᵥ (A⁻¹ * (W + (lam ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * A⁻¹).mulVec y ≤
        lam' * (y ⬝ᵥ A⁻¹.mulVec y)) ∧
    (∀ {N : ℕ} (KTilde KHat : Matrix (Fin N) (Fin N) ℝ) {lam : ℝ},
      IsSymmPSD KTilde → KHat.IsSymm → 0 < lam →
      LoewnerLE KTilde (KHat + (lam / 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) →
      IsSymmPD (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
      LoewnerLE (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
        ((2 : ℝ) • (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: `√a + √b ≤ √(2(a+b)) ≤ 2√(a+b)`
    intro a b ha hb
    have h1 : Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
      have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
        have hdiff : 0 ≤ (Real.sqrt a - Real.sqrt b) ^ 2 := sq_nonneg _
        have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
        have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
        nlinarith
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
      exact Real.sqrt_le_sqrt hsq
    have h2 : Real.sqrt (2 * (a + b)) ≤ 2 * Real.sqrt (a + b) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg _)
    exact ⟨h1, h2⟩
  · -- Part 2: Remark 1 PSD simplification
    intro N W y lam hW hlam lam' A
    have hAsymm : A.IsSymm := by
      simp only [A, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hW.1.eq]
    have hA_coerc : ∀ u : Fin N → ℝ, lam * (u ⬝ᵥ u) ≤ u ⬝ᵥ A.mulVec u := fun u => by
      simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith [hW.2 u]
    have hA_pd : IsSymmPD A := (symmPD_inv_l2_bound A hlam hAsymm hA_coerc).1
    have ⟨_, hAR, _, hAinv_symm⟩ := symmPD_inv A hA_pd
    have hloew : LoewnerLE (W + (lam ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) (lam' • A) := by
      intro v
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      have hvWv : 0 ≤ v ⬝ᵥ W.mulVec v := hW.2 v
      simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      rcases le_or_gt lam 1 with hle1 | hgt1
      · have hlam'_eq : lam' = 1 := max_eq_left hle1
        rw [hlam'_eq]
        have hsq_le : lam ^ 2 ≤ lam := by nlinarith
        nlinarith
      · have hlam'_eq : lam' = lam := max_eq_right (le_of_lt hgt1)
        rw [hlam'_eq]
        nlinarith
    have hEq :
        lam ^ 2 * (y ⬝ᵥ (A⁻¹ * A⁻¹).mulVec y) + y ⬝ᵥ (A⁻¹ * W * A⁻¹).mulVec y =
          y ⬝ᵥ (A⁻¹ * (W + (lam ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * A⁻¹).mulVec y := by
      have hmat :
          A⁻¹ * (W + (lam ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * A⁻¹ =
            (lam ^ 2) • (A⁻¹ * A⁻¹) + A⁻¹ * W * A⁻¹ := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          add_comm]
      rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hLe :
        y ⬝ᵥ (A⁻¹ * (W + (lam ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) * A⁻¹).mulVec y ≤
          lam' * (y ⬝ᵥ A⁻¹.mulVec y) := by
      let u : Fin N → ℝ := A⁻¹.mulVec y
      have hquad : ∀ M : Matrix (Fin N) (Fin N) ℝ,
          y ⬝ᵥ (A⁻¹ * M * A⁻¹).mulVec y = u ⬝ᵥ M.mulVec u := fun M => by
        calc
          y ⬝ᵥ (A⁻¹ * M * A⁻¹).mulVec y
            = y ⬝ᵥ A⁻¹.mulVec (M.mulVec u) := by
                simp only [u, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = (y ᵥ* A⁻¹) ⬝ᵥ M.mulVec u := Matrix.dotProduct_mulVec y A⁻¹ _
          _ = ((A⁻¹)ᵀ.mulVec y) ⬝ᵥ M.mulVec u := by rw [Matrix.mulVec_transpose]
          _ = u ⬝ᵥ M.mulVec u := by rw [hAinv_symm.eq]
      rw [hquad]
      have h1 := hloew u
      have hAu : A.mulVec u = y := by simp only [u, Matrix.mulVec_mulVec, hAR, Matrix.one_mulVec]
      have h2 : u ⬝ᵥ (lam' • A).mulVec u = lam' * (y ⬝ᵥ A⁻¹.mulVec y) := by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hAu, dotProduct_comm u y]
      linarith
    exact ⟨hA_pd, hloew, hEq, hLe⟩
  · -- Part 3: Operator-monotone inverse chain `(K̂ + λ I)⁻¹ ⪯ 2 (K̃ + λ I)⁻¹`
    intro N KTilde KHat lam hKT hKH_symm hlam hEq5
    let P : Matrix (Fin N) (Fin N) ℝ := (1 / 2 : ℝ) • (KTilde + lam • 1)
    let Q : Matrix (Fin N) (Fin N) ℝ := KHat + lam • 1
    have hPsymm : P.IsSymm := by
      simp only [P, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_one, hKT.1.eq]
    have hQsymm : Q.IsSymm := by
      simp only [Q, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hKH_symm.eq]
    have hP_coerc : ∀ u : Fin N → ℝ, (lam / 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ P.mulVec u := fun u => by
      simp only [P, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
        dotProduct_add, smul_eq_mul]
      linarith [hKT.2 u]
    have hP_pd : IsSymmPD P := (symmPD_inv_l2_bound P (half_pos hlam) hPsymm hP_coerc).1
    have hPQ : LoewnerLE P Q := fun v => by
      have h5 := hEq5 v
      have hkv := hKT.2 v
      simp only [P, Q, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
        dotProduct_add, smul_eq_mul] at h5 ⊢
      linarith
    have ⟨hQ_pd, hanti⟩ := symmPD_inv_antitone P Q hP_pd hQsymm hPQ
    -- Note `P⁻¹ = ((1/2) • (KTilde + lam I))⁻¹ = 2 • (KTilde + lam I)⁻¹`
    have hKTlam_symm : (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hKT.1.eq]
    have hKTlam_pd : IsSymmPD (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      (symmPD_inv_l2_bound _ hlam hKTlam_symm fun u => by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        linarith [hKT.2 u]).1
    have ⟨_, hKTR, _, _⟩ := symmPD_inv _ hKTlam_pd
    have ⟨_, _, hPL, _⟩ := symmPD_inv P hP_pd
    have hPinv : P⁻¹ = (2 : ℝ) • (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
      have hmul : P * ((2 : ℝ) • (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) = 1 := by
        simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKTR]
        norm_num
      calc
        P⁻¹ = P⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = P⁻¹ * (P * ((2 : ℝ) • (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹)) := by rw [hmul]
        _ = (P⁻¹ * P) * ((2 : ℝ) • (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = (2 : ℝ) • (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
            rw [hPL, Matrix.one_mul]
    rw [hPinv] at hanti
    exact ⟨hQ_pd, hanti⟩

/-! ## Section 2: Depolarizing Noisy Gram Formula & Counterexample `e001` (`c002` + `e001`) -/

/-- **Repaired Section 2 Eq. (3), Section 3 Eq. (4) & p. 6 Regularized Inverse Comparison**:
1. Exact depolarizing noisy Gram formula: for any `D ≥ 1`, trace-1 matrices `ρ_i : Matrix (Fin D) (Fin D) ℝ`,
   and depolarizing parameter `p ∈ [0, 1)`, defining `ρ̃_i = (1 - p) ρ_i + (p / D) I` and
   `q = 1 - (1 - p)^2`, every entry `(i, j)` satisfies
   `Tr(ρ̃_i ρ̃_j) = (1 - q) Tr(ρ_i ρ_j) + q / D`,
   i.e., `K̃ = (1 - q) K + (q / D) J` (all-ones matrix `J`, NOT `I`).
2. The corrected offset `(q / D) J` is symmetric PSD (`vᵀ ((q / D) J) v = (q / D) (∑ v_i)^2 ≥ 0`),
   so `K̃ ⪰ (1 - q) K ⪰ 0` whenever `K ⪰ 0`.
3. Repaired regularized inverse comparison (p. 6): for any symmetric PSD `K`, `0 ≤ p < 1`, `λ > 0`,
   and symmetric `K̂` satisfying `K̃ ⪯ K̂ + (λ/2) I`:
   `K̂ + λ I` is symmetric PD and `(K̂ + λ I)⁻¹ ⪯ (2 / (1 - p)^2) (K + λ I)⁻¹`,
   hence `yᵀ (K̂ + λ I)⁻¹ y ≤ (2 / (1 - p)^2) yᵀ (K + λ I)⁻¹ y`. -/
theorem repaired_depolarizing_gram_and_inverse_comparison :
    (∀ {N D : ℕ} (ρ : Fin N → Matrix (Fin D) (Fin D) ℝ) {p : ℝ},
      1 ≤ D → (∀ i, (ρ i).trace = 1) →
      let ρTilde : Fin N → Matrix (Fin D) (Fin D) ℝ :=
        fun i => (1 - p) • ρ i + (p / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)
      let K : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (ρ i * ρ j).trace
      let KTilde : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j => (ρTilde i * ρTilde j).trace
      let q : ℝ := 1 - (1 - p) ^ 2
      KTilde = (1 - q) • K + (q / (D : ℝ)) • allOnesMat N) ∧
    (∀ (N D : ℕ) {p : ℝ}, 1 ≤ D → 0 ≤ p → p < 1 →
      let q : ℝ := 1 - (1 - p) ^ 2
      0 ≤ q ∧ q < 1 ∧ 1 - q = (1 - p) ^ 2 ∧
      IsSymmPSD ((q / (D : ℝ)) • allOnesMat N)) ∧
    (∀ {N D : ℕ} (K KHat : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) {p lam : ℝ},
      1 ≤ D → 0 ≤ p → p < 1 → 0 < lam →
      IsSymmPSD K → KHat.IsSymm →
      let q : ℝ := 1 - (1 - p) ^ 2
      let KTilde : Matrix (Fin N) (Fin N) ℝ := (1 - q) • K + (q / (D : ℝ)) • allOnesMat N
      LoewnerLE KTilde (KHat + (lam / 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) →
      IsSymmPD (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
      LoewnerLE (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
        ((2 / (1 - p) ^ 2) • (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) ∧
      y ⬝ᵥ (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y ≤
        (2 / (1 - p) ^ 2) * (y ⬝ᵥ (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y)) := by
  have hJ_psd : ∀ (N : ℕ), IsSymmPSD (allOnesMat N) := fun N => by
    refine ⟨by ext i j; simp [allOnesMat], fun v => ?_⟩
    have h : v ⬝ᵥ (allOnesMat N).mulVec v = (∑ i : Fin N, v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, allOnesMat, Matrix.of_apply, one_mul, sq,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h]; exact sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Exact depolarizing trace identity `K̃ = (1 - q) K + (q / D) J`
    intro N D ρ p hD htr ρTilde K KTilde q
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
    have htr1 : (1 : Matrix (Fin D) (Fin D) ℝ).trace = (D : ℝ) := by
      simp [Matrix.trace, Matrix.diag]
    ext i j
    simp only [KTilde, K, ρTilde, allOnesMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, mul_one]
    have hmul :
        ((1 - p) • ρ i + (p / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) *
          ((1 - p) • ρ j + (p / (D : ℝ)) • (1 : Matrix (Fin D) (Fin D) ℝ)) =
        ((1 - p) ^ 2) • (ρ i * ρ j) + ((1 - p) * (p / (D : ℝ))) • ρ i +
          ((p / (D : ℝ)) * (1 - p)) • ρ j + ((p / (D : ℝ)) ^ 2) • (1 : Matrix (Fin D) (Fin D) ℝ) := by
      ext a b
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.mul_one, Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, htr i, htr j, htr1]
    simp only [smul_eq_mul, q]
    field_simp [ne_of_gt hDpos]
    ring
  · -- Part 2: `0 ≤ q < 1`, `1 - q = (1 - p)^2`, and `(q / D) J ⪰ 0`
    intro N D p hD hp0 hp1 q
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
    have hq0 : 0 ≤ q := by simp only [q]; nlinarith
    have hq1 : q < 1 := by simp only [q]; nlinarith
    have h1mq : 1 - q = (1 - p) ^ 2 := by simp only [q]; ring
    refine ⟨hq0, hq1, h1mq, ?_, fun v => ?_⟩
    · simp only [Matrix.IsSymm, Matrix.transpose_smul, (hJ_psd N).1.eq]
    · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_nonneg (div_nonneg hq0 (le_of_lt hDpos)) ((hJ_psd N).2 v)
  · -- Part 3: Repaired regularized inverse comparison
    intro N D K KHat y p lam hD hp0 hp1 hlam hK hKH_symm q KTilde hEq5
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
    have hq0 : 0 ≤ q := by simp only [q]; nlinarith
    have h1mq : 1 - q = (1 - p) ^ 2 := by simp only [q]; ring
    have h1mp_pos : 0 < (1 - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp1)
    have hKT_psd : IsSymmPSD KTilde := by
      refine ⟨?_, fun v => ?_⟩
      · simp only [KTilde, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
          hK.1.eq, (hJ_psd N).1.eq]
      · simp only [KTilde, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
          smul_eq_mul, h1mq]
        have h1 : 0 ≤ (1 - p) ^ 2 * (v ⬝ᵥ K.mulVec v) :=
          mul_nonneg (le_of_lt h1mp_pos) (hK.2 v)
        have h2 : 0 ≤ (q / (D : ℝ)) * (v ⬝ᵥ (allOnesMat N).mulVec v) :=
          mul_nonneg (div_nonneg hq0 (le_of_lt hDpos)) ((hJ_psd N).2 v)
        linarith
    have ⟨hKH_pd, hstep1⟩ := remark1_and_operator_monotone_bound.2.2 KTilde KHat hKT_psd hKH_symm hlam hEq5
    -- Second step: `(1 - q)(K + λ I) ⪯ K̃ + λ I`, hence `(K̃ + λ I)⁻¹ ⪯ (1/(1-q))(K + λ I)⁻¹`!
    let P : Matrix (Fin N) (Fin N) ℝ := ((1 - p) ^ 2) • (K + lam • 1)
    let Q : Matrix (Fin N) (Fin N) ℝ := KTilde + lam • 1
    have hPsymm : P.IsSymm := by
      simp only [P, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_one, hK.1.eq]
    have hQsymm : Q.IsSymm := by
      simp only [Q, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hKT_psd.1.eq]
    have hP_pd : IsSymmPD P :=
      (symmPD_inv_l2_bound P (mul_pos h1mp_pos hlam) hPsymm fun u => by
        simp only [P, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
          dotProduct_add, smul_eq_mul]
        have := hK.2 u
        nlinarith).1
    have hPQ : LoewnerLE P Q := fun v => by
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      have hJv : 0 ≤ v ⬝ᵥ (allOnesMat N).mulVec v := (hJ_psd N).2 v
      have h1mp_le1 : (1 - p) ^ 2 ≤ 1 := by nlinarith
      simp only [P, Q, KTilde, h1mq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      have hqJ : 0 ≤ q / (D : ℝ) * (v ⬝ᵥ (allOnesMat N).mulVec v) :=
        mul_nonneg (div_nonneg hq0 (le_of_lt hDpos)) hJv
      have hlam_le : (1 - p) ^ 2 * (lam * (v ⬝ᵥ v)) ≤ lam * (v ⬝ᵥ v) := by
        nlinarith [mul_nonneg (le_of_lt hlam) hvv]
      nlinarith
    have ⟨_, hanti2⟩ := symmPD_inv_antitone P Q hP_pd hQsymm hPQ
    -- Relate `P⁻¹ = (1/(1-p)^2) • (K + λ I)⁻¹`
    have hKlam_symm : (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm := by
      simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hK.1.eq]
    have hKlam_pd : IsSymmPD (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      (symmPD_inv_l2_bound _ hlam hKlam_symm fun u => by
        simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
        linarith [hK.2 u]).1
    have ⟨_, hKR, _, _⟩ := symmPD_inv _ hKlam_pd
    have ⟨_, _, hPL, _⟩ := symmPD_inv P hP_pd
    have hPinv : P⁻¹ = (1 / (1 - p) ^ 2) • (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
      have hmul : P * ((1 / (1 - p) ^ 2) • (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) = 1 := by
        simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKR]
        rw [one_div_mul_cancel (ne_of_gt h1mp_pos), one_smul]
      calc
        P⁻¹ = P⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = P⁻¹ * (P * ((1 / (1 - p) ^ 2) • (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹)) := by
            rw [hmul]
        _ = (P⁻¹ * P) * ((1 / (1 - p) ^ 2) • (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) :=
            (Matrix.mul_assoc _ _ _).symm
        _ = (1 / (1 - p) ^ 2) • (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
            rw [hPL, Matrix.one_mul]
    rw [hPinv] at hanti2
    have hfinal : LoewnerLE (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
        ((2 / (1 - p) ^ 2) • (K + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) := fun v => by
      have h1 := hstep1 v
      have h2 := hanti2 v
      simp only [Q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
      have hcoeff : 2 / (1 - p) ^ 2 = 2 * (1 / (1 - p) ^ 2) := by ring
      rw [hcoeff]
      linarith
    refine ⟨hKH_pd, hfinal, ?_⟩
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hfinal y

/-- **Confirmed Erratum `e001`** (Section 3 Eq. (4), p. 4; Section 3 inverse step, p. 6):
Eq. (4) asserts `K̃ = (1 - q) K + (q / D) I` (identity matrix `I`) instead of `(1 - q) K + (q / D) J`
(all-ones matrix `J`), and p. 6 uses Eq. (4) to write `(K̂ + λ I)⁻¹ ⪯ 2 ((1 - q) K + (λ + q/D) I)⁻¹`.
Two-sample counterexample (`N = 2, D = 2`, orthogonal pure states `ρ_0 = |0⟩⟨0|`, `ρ_1 = |1⟩⟨1|`,
`p = 1/2`, `q = 3/4`, `λ = 1`):
1. Exact `K = I₂`, exact `K̃_{0,1} = Tr(ρ̃_0 ρ̃_1) = 3/8 ≠ 0 = ((1 - q) K + (q / D) I₂)_{0,1}`.
2. On the antisymmetric vector `v = (1, -1)ᵀ` (`vᵀ J v = 0`, `vᵀ I v = 2`), the printed matrix
   `M_print = (1 - q) K + (λ + q/D) I₂` strictly exceeds `K̃ + λ I₂`:
   `vᵀ (K̃ + λ I₂) v = 5/2 < 13/4 = vᵀ M_print v`.
3. Even at the exact boundary of Eq. (5) (`K̂ = K̃ - (λ/2) I₂`, so `K̂ + λ I₂ = K̃ + (λ/2) I₂`),
   `vᵀ (K̂ + λ I₂)⁻¹ v = 8/3 > 32/13 = 2 (vᵀ M_print⁻¹ v)`, directly refuting p. 6's printed
   intermediate inequality `(K̂ + λ I)⁻¹ ⪯ 2 ((1 - q) K + (λ + q/D) I)⁻¹`! -/
theorem erratum_e001_eq4_identity_vs_allones_counterexample :
    let ρ : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i => if i = 0 then diagMat 0 else diagMat 1
    let p : ℝ := 1 / 2
    let q : ℝ := 1 - (1 - p) ^ 2
    let ρTilde : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      fun i => (1 - p) • ρ i + (p / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (ρ i * ρ j).trace
    let KTilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => (ρTilde i * ρTilde j).trace
    let KPrint : Matrix (Fin 2) (Fin 2) ℝ := (1 - q) • K + (q / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let lam : ℝ := 1
    let MPrint : Matrix (Fin 2) (Fin 2) ℝ := (1 - q) • K + (lam + q / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let KHat : Matrix (Fin 2) (Fin 2) ℝ := KTilde - (lam / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let v : Fin 2 → ℝ := ![1, -1]
    (∀ i, (ρ i).trace = 1) ∧
    K = 1 ∧
    KTilde 0 1 = 3 / 8 ∧ KPrint 0 1 = 0 ∧ KTilde ≠ KPrint ∧
    v ⬝ᵥ (KTilde + lam • 1).mulVec v = 5 / 2 ∧
    v ⬝ᵥ MPrint.mulVec v = 13 / 4 ∧
    v ⬝ᵥ (KTilde + lam • 1).mulVec v < v ⬝ᵥ MPrint.mulVec v ∧
    v ⬝ᵥ (KHat + lam • 1)⁻¹.mulVec v = 8 / 3 ∧
    2 * (v ⬝ᵥ MPrint⁻¹.mulVec v) = 32 / 13 ∧
    2 * (v ⬝ᵥ MPrint⁻¹.mulVec v) < v ⬝ᵥ (KHat + lam • 1)⁻¹.mulVec v := by
  intro ρ p q ρTilde K KTilde KPrint lam MPrint KHat v
  have htr : ∀ i : Fin 2, (ρ i).trace = 1 := fun i => by
    fin_cases i <;> simp [ρ, diagMat, Matrix.trace]
  have hK : K = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K, ρ, diagMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hKT_eq : KTilde = (1 - q) • K + (q / 2) • allOnesMat 2 := by
    simpa [KTilde, K, ρTilde, q] using
      (repaired_depolarizing_gram_and_inverse_comparison.1 ρ (p := p) (by norm_num) htr)
  have hq_val : q = 3 / 4 := by norm_num [q, p]
  have hKT01 : KTilde 0 1 = 3 / 8 := by
    rw [hKT_eq, hK, hq_val]
    simp [allOnesMat]
    norm_num
  have hKP01 : KPrint 0 1 = 0 := by
    simp only [KPrint, hK, hq_val]
    simp
  have hne : KTilde ≠ KPrint := by
    intro h
    have := congr_fun (congr_fun h 0) 1
    linarith
  have hv_KT : v ⬝ᵥ (KTilde + lam • 1).mulVec v = 5 / 2 := by
    rw [hKT_eq, hK, hq_val]
    simp [v, lam, allOnesMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hv_MP : v ⬝ᵥ MPrint.mulVec v = 13 / 4 := by
    simp only [MPrint, hK, hq_val, lam]
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  have hMP_eq : MPrint = (13 / 8 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [MPrint, hK, hq_val, lam]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hMP_inv_v : MPrint⁻¹.mulVec v = (8 / 13 : ℝ) • v := by
    have hdet : IsUnit MPrint.det := by
      rw [hMP_eq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one]
      norm_num
    have hmul : MPrint.mulVec ((8 / 13 : ℝ) • v) = v := by
      rw [hMP_eq, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.one_mulVec, smul_smul]
      norm_num
    calc
      MPrint⁻¹.mulVec v = MPrint⁻¹.mulVec (MPrint.mulVec ((8 / 13 : ℝ) • v)) := by rw [hmul]
      _ = (MPrint⁻¹ * MPrint).mulVec ((8 / 13 : ℝ) • v) := Matrix.mulVec_mulVec _ _ _
      _ = (8 / 13 : ℝ) • v := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hKH_add : KHat + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (3 / 8 : ℝ) • allOnesMat 2 := by
    ext i j
    simp only [KHat, hKT_eq, hK, hq_val, lam, allOnesMat]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hKH_pd : IsSymmPD (KHat + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [hKH_add]
    refine ⟨?_, fun u hu => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [allOnesMat]
    · have hu_pos : 0 < u 0 ^ 2 + u 1 ^ 2 := by
        by_contra hle; push Not at hle
        have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        have h1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        exact hu (funext fun i => by fin_cases i <;> assumption)
      have hquad : u ⬝ᵥ ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            (3 / 8 : ℝ) • allOnesMat 2).mulVec u =
          (3 / 4 : ℝ) * (u 0 ^ 2 + u 1 ^ 2) + (3 / 8 : ℝ) * (u 0 + u 1) ^ 2 := by
        simp [allOnesMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
        ring
      rw [hquad]
      nlinarith [sq_nonneg (u 0 + u 1)]
  have hKH_inv_v : (KHat + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.mulVec v = (4 / 3 : ℝ) • v := by
    have ⟨_, _, hL, _⟩ := symmPD_inv _ hKH_pd
    have hmul : (KHat + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ((4 / 3 : ℝ) • v) = v := by
      rw [hKH_add]
      ext i
      fin_cases i <;> simp [v, allOnesMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    calc
      (KHat + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.mulVec v
        = (KHat + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹.mulVec
            ((KHat + lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVec ((4 / 3 : ℝ) • v)) := by rw [hmul]
      _ = ((KHat + lam • 1)⁻¹ * (KHat + lam • 1)).mulVec ((4 / 3 : ℝ) • v) :=
          Matrix.mulVec_mulVec _ _ _
      _ = (4 / 3 : ℝ) • v := by rw [hL, Matrix.one_mulVec]
  have hv_KHinv : v ⬝ᵥ (KHat + lam • 1)⁻¹.mulVec v = 8 / 3 := by
    rw [hKH_inv_v, dotProduct_smul, smul_eq_mul]
    simp [v, dotProduct, Fin.sum_univ_two]; norm_num
  have hv_MPinv : 2 * (v ⬝ᵥ MPrint⁻¹.mulVec v) = 32 / 13 := by
    rw [hMP_inv_v, dotProduct_smul, smul_eq_mul]
    simp [v, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨htr, hK, hKT01, hKP01, hne, hv_KT, hv_MP, by linarith, hv_KHinv, hv_MPinv, by linarith⟩

/-! ## Section 3: SWAP-Test Estimator, Matrix Variance Normalization & Shot Bounds (`c003` + `e002`) -/

/-- **Repaired Section 2 p. 3 & Section 3 pp. 4–5 (Unbiased SWAP-Test Estimator, Symmetric Matrix
Variance Normalization, Corrected Matrix Hoeffding Constant `32 N / λ²`, & Unconditional Entrywise
Frobenius/Operator-Norm Shot Bound)**:
1. Unbiased SWAP-test statistics: for `k ∈ [0, 1]`, `swapVal ∈ {-1, +1}` satisfies
   `E[swapVal] = k`, `Var(swapVal) = 1 - k² ≤ 1`, and sharp bound `|k - swapVal b| ≤ 1 + k ≤ 2`.
2. Symmetric basis identities & unordered-pair + diagonal normalization:
   - `(symOffMat i j)^2 = diagMat i + diagMat j` (for `i ≠ j`), `(diagMat i)^2 = diagMat i`;
   - `(∑ p : {p : Fin N × Fin N // p.1 < p.2}, (diagMat p.1.1 + diagMat p.1.2)) + ∑ i, diagMat i = N • I`;
   - Under `|K̃_ij - R̂| ≤ 2`, summing `m` shots of `(4 / m^2) E_{ij}^2` over all unordered `i ≤ j`
     gives `(4 N / m) • I` (`σ² = 4 N / m`), so Matrix Hoeffding at `t = λ/2` yields failure
     probability `N exp(-λ^2 m / (32 N)) ≤ δ/2` whenever `m ≥ (32 N / λ^2) log(2 N / δ)`
     (and `N exp(-ε^2 m / (8 N)) ≤ δ/2` whenever `m ≥ (8 N / ε^2) log(2 N / δ)`).
3. Unconditional finite-probability entrywise Hoeffding + Frobenius/operator-norm bound:
   Estimating all `N(N+1)/2` symmetric entries `e = (i, j)` (`i ≤ j`) via `m` independent SWAP
   tests each yields a symmetric matrix `K̂` with exact `E[K̂] = K̃`, and whenever
   `m ≥ (2 N^2 / ε^2) log(2 N (N + 1) / δ)` (`N ≥ 1, ε > 0, 0 < δ ≤ 1`), with probability at least
   `1 - δ/2` simultaneously:
   - `∀ i j, |K̂_ij - K̃_ij| ≤ ε / N`;
   - `∀ u, l2Norm ((K̃ - K̂).mulVec u) ≤ ε * l2Norm u` (operator-norm bound);
   - `∀ v, |v ⬝ᵥ (K̃ - K̂).mulVec v| ≤ ε * (v ⬝ᵥ v)` (in particular `K̃ ⪯ K̂ + ε I`). -/
theorem repaired_swap_estimator_symmetrization_and_shot_bound :
    (∀ {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1),
      (swapBoolDist k hk0 hk1).expect swapVal = k ∧
      (swapBoolDist k hk0 hk1).expect (fun b => (swapVal b - k) ^ 2) = 1 - k ^ 2 ∧
      (∀ b : Bool, |k - swapVal b| ≤ 1 + k ∧ |k - swapVal b| ≤ 2)) ∧
    (∀ {N : ℕ} (i j : Fin N), i ≠ j →
      (symOffMat i j).IsSymm ∧
      symOffMat i j * symOffMat i j = diagMat i + diagMat j ∧
      (diagMat i).IsSymm ∧
      diagMat i * diagMat i = diagMat i) ∧
    (∀ (N : ℕ),
      (∑ p : {p : Fin N × Fin N // p.1 < p.2}, (diagMat p.1.1 + diagMat p.1.2)) +
        ∑ i : Fin N, diagMat i = (N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
    (∀ {N m : ℕ} {lam ε δ : ℝ}, 1 ≤ N → 1 ≤ m → 0 < lam → 0 < ε → 0 < δ →
      ((32 * (N : ℝ) / lam ^ 2) * Real.log (2 * (N : ℝ) / δ) ≤ (m : ℝ) →
        (N : ℝ) * Real.exp (-(lam ^ 2) * (m : ℝ) / (32 * (N : ℝ))) ≤ δ / 2) ∧
      ((8 * (N : ℝ) / ε ^ 2) * Real.log (2 * (N : ℝ) / δ) ≤ (m : ℝ) →
        (N : ℝ) * Real.exp (-(ε ^ 2) * (m : ℝ) / (8 * (N : ℝ))) ≤ δ / 2)) ∧
    (∀ {N m : ℕ} (KTilde : Matrix (Fin N) (Fin N) ℝ) {ε δ : ℝ},
      1 ≤ N → 1 ≤ m → 0 < ε → 0 < δ →
      KTilde.IsSymm → (hKT_rng : ∀ i j, 0 ≤ KTilde i j ∧ KTilde i j ≤ 1) →
      (2 * (N : ℝ) ^ 2 / ε ^ 2) * Real.log (2 * (N : ℝ) * ((N : ℝ) + 1) / δ) ≤ (m : ℝ) →
      let U := {p : Fin N × Fin N // p.1 ≤ p.2}
      let pU : U → FinDist (Fin m → Bool) := fun e =>
        finProdDist (fun _ : Fin m => swapBoolDist (KTilde e.1.1 e.1.2)
          (hKT_rng e.1.1 e.1.2).1 (hKT_rng e.1.1 e.1.2).2)
      let dist := finProdDist pU
      let KHat : (U → Fin m → Bool) → Matrix (Fin N) (Fin N) ℝ := fun ω =>
        Matrix.of fun i j =>
          if h : i ≤ j then (∑ k : Fin m, swapVal (ω ⟨(i, j), h⟩ k)) / (m : ℝ)
          else (∑ k : Fin m, swapVal (ω ⟨(j, i), le_of_not_ge h⟩ k)) / (m : ℝ)
      (∀ ω, (KHat ω).IsSymm) ∧
      (∀ i j, dist.expect (fun ω => KHat ω i j) = KTilde i j) ∧
      1 - δ / 2 ≤ eventProb dist (Finset.univ.filter fun ω =>
        (∀ i j, |KHat ω i j - KTilde i j| ≤ ε / (N : ℝ)) ∧
        (∀ u : Fin N → ℝ, l2Norm ((KTilde - KHat ω).mulVec u) ≤ ε * l2Norm u) ∧
        (∀ v : Fin N → ℝ, |v ⬝ᵥ (KTilde - KHat ω).mulVec v| ≤ ε * (v ⬝ᵥ v)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Unbiased SWAP-test statistics
    intro k hk0 hk1
    refine ⟨?_, ?_, fun b => ?_⟩
    · unfold FinDist.expect swapBoolDist swapVal; simp; ring
    · unfold FinDist.expect swapBoolDist swapVal; simp; ring
    · cases b <;> simp only [swapVal, ↓reduceIte, Bool.false_eq_true]
      · rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; constructor <;> linarith
      · rw [abs_of_nonpos (by linarith)]; constructor <;> linarith
  · -- Part 2: Symmetric basis matrix square identities
    intro N i j hij
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext a b; simp [symOffMat, and_comm, or_comm]
    · ext a b
      simp only [Matrix.mul_apply, symOffMat, diagMat, Matrix.add_apply, Matrix.of_apply]
      by_cases hai : a = i
      · rw [hai]
        rw [Finset.sum_eq_single j]
        · by_cases hbi : b = i <;> simp [hbi, hij, hij.symm]
        · intro c _ hcj; simp [hcj, hij]
        · intro h; exact absurd (Finset.mem_univ j) h
      · by_cases haj : a = j
        · rw [haj]
          rw [Finset.sum_eq_single i]
          · by_cases hbj : b = j <;> simp [hbj, hij, hij.symm]
          · intro c _ hci; simp [hci, hij.symm]
          · intro h; exact absurd (Finset.mem_univ i) h
        · simp [hai, haj]
    · ext a b; simp [diagMat, and_comm]
    · ext a b
      simp only [Matrix.mul_apply, diagMat, Matrix.of_apply]
      by_cases hai : a = i
      · rw [hai]
        rw [Finset.sum_eq_single i]
        · by_cases hbi : b = i <;> simp [hbi]
        · intro c _ hci; simp [hci]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp [hai]
  · -- Part 3: Unordered off-diagonal + diagonal normalization `= N • I`
    intro N
    ext a b
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      diagMat, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      -- Diagonal `(a, a)`: `a` appears in `N - 1` unordered pairs `(i < j)` + `1` diagonal entry = `N`!
      have hdiag : ∑ i : Fin N, (if a = i ∧ a = i then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hia; simp [Ne.symm hia]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hoff : ∑ p : {p : Fin N × Fin N // p.1 < p.2},
            ((if a = p.1.1 ∧ a = p.1.1 then (1 : ℝ) else 0) +
             (if a = p.1.2 ∧ a = p.1.2 then (1 : ℝ) else 0)) = (N : ℝ) - 1 := by
        have hsplit :
            (∑ p : {p : Fin N × Fin N // p.1 < p.2},
              ((if a = p.1.1 ∧ a = p.1.1 then (1 : ℝ) else 0) +
               (if a = p.1.2 ∧ a = p.1.2 then (1 : ℝ) else 0))) =
            (∑ j : Fin N, if a < j then (1 : ℝ) else 0) +
              (∑ i : Fin N, if i < a then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · -- Pairs with `p.1.1 = a` biject with `{j : Fin N | a < j}`
            symm
            rw [← Finset.sum_filter]
            have hL : ∑ p : {p : Fin N × Fin N // p.1 < p.2},
                  (if a = p.1.1 ∧ a = p.1.1 then (1 : ℝ) else 0) =
                ∑ p ∈ Finset.univ.filter (fun p : {p : Fin N × Fin N // p.1 < p.2} => a = p.1.1),
                  (1 : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => by simp
            rw [hL]
            refine Finset.sum_bij (fun j hj => ⟨(a, j), (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
            · intro j _; simp
            · intro j₁ _ j₂ _ h; exact congrArg (fun x => x.1.2) h
            · intro p hp
              have hpa : a = p.1.1 := (Finset.mem_filter.mp hp).2
              refine ⟨p.1.2, ?_, ?_⟩
              · simp [hpa, p.2]
              · apply Subtype.ext; exact Prod.ext hpa rfl
            · intro _ _; rfl
          · -- Pairs with `p.1.2 = a` biject with `{i : Fin N | i < a}`
            symm
            rw [← Finset.sum_filter]
            have hR : ∑ p : {p : Fin N × Fin N // p.1 < p.2},
                  (if a = p.1.2 ∧ a = p.1.2 then (1 : ℝ) else 0) =
                ∑ p ∈ Finset.univ.filter (fun p : {p : Fin N × Fin N // p.1 < p.2} => a = p.1.2),
                  (1 : ℝ) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => by simp
            rw [hR]
            refine Finset.sum_bij (fun i hi => ⟨(i, a), (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro i _; simp
            · intro i₁ _ i₂ _ h; exact congrArg (fun x => x.1.1) h
            · intro p hp
              have hpa : a = p.1.2 := (Finset.mem_filter.mp hp).2
              refine ⟨p.1.1, ?_, ?_⟩
              · simp [hpa, p.2]
              · apply Subtype.ext; exact Prod.ext rfl hpa
            · intro _ _; rfl
        rw [hsplit, ← Finset.sum_add_distrib]
        have hpt : ∀ x : Fin N,
            (if a < x then (1 : ℝ) else 0) + (if x < a then (1 : ℝ) else 0) =
              if x = a then 0 else 1 := fun x => by
          rcases lt_trichotomy x a with hlt | rfl | hgt
          · simp [hlt, not_lt_of_gt hlt, ne_of_lt hlt]
          · simp
          · simp [hgt, not_lt_of_gt hgt, ne_of_gt hgt]
        simp_rw [hpt]
        have hsum_all : (∑ x : Fin N, (if x = a then (0 : ℝ) else 1)) + 1 = (N : ℝ) := by
          have h1 : (∑ x : Fin N, (if x = a then (0 : ℝ) else 1)) +
              (∑ x : Fin N, (if x = a then (1 : ℝ) else 0)) = ∑ _x : Fin N, (1 : ℝ) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> norm_num
          have h2 : ∑ x : Fin N, (if x = a then (1 : ℝ) else 0) = 1 := by simp
          have h3 : ∑ _x : Fin N, (1 : ℝ) = (N : ℝ) := by simp
          linarith
        linarith
      simp only [↓reduceIte, mul_one]
      linarith
    · -- Off-diagonal `(a, b)` with `a ≠ b`: every `diagMat` entry is `0`!
      have h0 : ∀ i : Fin N, (if a = i ∧ b = i then (1 : ℝ) else 0) = 0 := fun i => by
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hab
        · rfl
      simp [hab, h0]
  · -- Part 4: Shot-count algebraic inequalities under Matrix Hoeffding (`σ² = 4N/m`)
    intro N m lam ε δ hN hm hlam hε hδ
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    constructor
    · intro hm_ge
      have h1 : Real.log (2 * (N : ℝ) / δ) ≤ lam ^ 2 * (m : ℝ) / (32 * (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ lam ^ 2 / (32 * (N : ℝ)))
        have hl : lam ^ 2 / (32 * (N : ℝ)) * ((32 * (N : ℝ) / lam ^ 2) * Real.log (2 * (N : ℝ) / δ)) =
            Real.log (2 * (N : ℝ) / δ) := by field_simp [ne_of_gt hNpos, ne_of_gt hlam]
        have hr : lam ^ 2 / (32 * (N : ℝ)) * (m : ℝ) = lam ^ 2 * (m : ℝ) / (32 * (N : ℝ)) := by ring
        linarith
      have h2 : Real.exp (-(lam ^ 2) * (m : ℝ) / (32 * (N : ℝ))) ≤ δ / (2 * (N : ℝ)) := by
        have hneg : -(lam ^ 2) * (m : ℝ) / (32 * (N : ℝ)) ≤ -Real.log (2 * (N : ℝ) / δ) := by
          have : -(lam ^ 2) * (m : ℝ) / (32 * (N : ℝ)) = -(lam ^ 2 * (m : ℝ) / (32 * (N : ℝ))) := by ring
          linarith
        calc
          Real.exp (-(lam ^ 2) * (m : ℝ) / (32 * (N : ℝ)))
            ≤ Real.exp (-Real.log (2 * (N : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
          _ = (Real.exp (Real.log (2 * (N : ℝ) / δ)))⁻¹ := Real.exp_neg _
          _ = (2 * (N : ℝ) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = δ / (2 * (N : ℝ)) := by field_simp [ne_of_gt hNpos, ne_of_gt hδ]
      calc
        (N : ℝ) * Real.exp (-(lam ^ 2) * (m : ℝ) / (32 * (N : ℝ)))
          ≤ (N : ℝ) * (δ / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left h2 (le_of_lt hNpos)
        _ = δ / 2 := by field_simp [ne_of_gt hNpos]
    · intro hm_ge
      have h1 : Real.log (2 * (N : ℝ) / δ) ≤ ε ^ 2 * (m : ℝ) / (8 * (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ ε ^ 2 / (8 * (N : ℝ)))
        have hl : ε ^ 2 / (8 * (N : ℝ)) * ((8 * (N : ℝ) / ε ^ 2) * Real.log (2 * (N : ℝ) / δ)) =
            Real.log (2 * (N : ℝ) / δ) := by field_simp [ne_of_gt hNpos, ne_of_gt hε]
        have hr : ε ^ 2 / (8 * (N : ℝ)) * (m : ℝ) = ε ^ 2 * (m : ℝ) / (8 * (N : ℝ)) := by ring
        linarith
      have h2 : Real.exp (-(ε ^ 2) * (m : ℝ) / (8 * (N : ℝ))) ≤ δ / (2 * (N : ℝ)) := by
        have hneg : -(ε ^ 2) * (m : ℝ) / (8 * (N : ℝ)) ≤ -Real.log (2 * (N : ℝ) / δ) := by
          have : -(ε ^ 2) * (m : ℝ) / (8 * (N : ℝ)) = -(ε ^ 2 * (m : ℝ) / (8 * (N : ℝ))) := by ring
          linarith
        calc
          Real.exp (-(ε ^ 2) * (m : ℝ) / (8 * (N : ℝ)))
            ≤ Real.exp (-Real.log (2 * (N : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
          _ = (Real.exp (Real.log (2 * (N : ℝ) / δ)))⁻¹ := Real.exp_neg _
          _ = (2 * (N : ℝ) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
          _ = δ / (2 * (N : ℝ)) := by field_simp [ne_of_gt hNpos, ne_of_gt hδ]
      calc
        (N : ℝ) * Real.exp (-(ε ^ 2) * (m : ℝ) / (8 * (N : ℝ)))
          ≤ (N : ℝ) * (δ / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left h2 (le_of_lt hNpos)
        _ = δ / 2 := by field_simp [ne_of_gt hNpos]
  · -- Part 5: Unconditional finite-probability entrywise Hoeffding + Frobenius/operator-norm bound
    intro N m KTilde ε δ hN hm hε hδ hKT_symm hKT_rng hm_ge U pU dist KHat
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    -- Symmetry of `KHat ω`
    have hKH_symm : ∀ ω, (KHat ω).IsSymm := fun ω => by
      ext i j
      simp only [KHat, Matrix.transpose_apply, Matrix.of_apply]
      by_cases hij : j ≤ i
      · by_cases hji : i ≤ j
        · have heq : i = j := le_antisymm hji hij
          subst heq; simp
        · simp [hij, hji]
      · have hji : i ≤ j := le_of_not_ge hij
        simp [hij, hji]
    -- Helper: expectation of a single coordinate `e : U` on `finProdDist pU`
    have hcoord_exp : ∀ (e : U) (f : (Fin m → Bool) → ℝ),
        dist.expect (fun ω => f (ω e)) = (pU e).expect f := fun e f => by
      let g : U → (Fin m → Bool) → ℝ := fun e' x => if e' = e then f x else 1
      have hprod : ∀ ω : U → Fin m → Bool, f (ω e) = ∏ e' : U, g e' (ω e') := fun ω => by
        rw [Finset.prod_eq_single e]
        · simp [g]
        · intro e' _ hne; simp [g, hne]
        · intro h; exact absurd (Finset.mem_univ e) h
      calc
        dist.expect (fun ω => f (ω e))
          = dist.expect (fun ω => ∏ e' : U, g e' (ω e')) := by
              unfold FinDist.expect
              refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hprod ω]
        _ = ∏ e' : U, (pU e').expect (g e') := finProdDist_expect_prod pU g
        _ = (pU e).expect f := by
              rw [Finset.prod_eq_single e]
              · simp [g]
              · intro e' _ hne
                have : g e' = fun _ => (1 : ℝ) := funext fun _ => by simp [g, hne]
                rw [this]; unfold FinDist.expect; simp [(pU e').sum_one]
              · intro h; exact absurd (Finset.mem_univ e) h
    -- Entrywise unbiasedness `E[K̂_ij] = K̃_ij`
    have hunbiased : ∀ i j : Fin N, dist.expect (fun ω => KHat ω i j) = KTilde i j := by
      have hunb_e : ∀ e : U,
          (pU e).expect (fun x => (∑ k : Fin m, swapVal (x k)) / (m : ℝ)) =
            KTilde e.1.1 e.1.2 := fun e => by
        have hsub0 := swapBoolDist_subG (hKT_rng e.1.1 e.1.2).1 (hKT_rng e.1.1 e.1.2).2
        have hmean0 := (iid_mean_subG_and_tail _ _ zero_lt_one hsub0 hm).1.1
        have hrew : (fun x : Fin m → Bool => (∑ k : Fin m, (swapVal (x k) - KTilde e.1.1 e.1.2)) / (m : ℝ)) =
            (fun x => (∑ k : Fin m, swapVal (x k)) / (m : ℝ) - KTilde e.1.1 e.1.2) := by
          ext x
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hmpos)]
        rw [hrew] at hmean0
        have hsub_exp :
            (pU e).expect (fun x => (∑ k : Fin m, swapVal (x k)) / (m : ℝ) - KTilde e.1.1 e.1.2) =
            (pU e).expect (fun x => (∑ k : Fin m, swapVal (x k)) / (m : ℝ)) - KTilde e.1.1 e.1.2 := by
          unfold FinDist.expect
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (pU e).sum_one, one_mul]
        linarith
      intro i j
      by_cases hij : i ≤ j
      · have heq : (fun ω => KHat ω i j) =
            fun ω => (∑ k : Fin m, swapVal (ω ⟨(i, j), hij⟩ k)) / (m : ℝ) := by
          ext ω; simp [KHat, hij]
        rw [heq, hcoord_exp ⟨(i, j), hij⟩ (fun x => (∑ k : Fin m, swapVal (x k)) / (m : ℝ)),
          hunb_e ⟨(i, j), hij⟩]
      · have hji : j ≤ i := le_of_not_ge hij
        have heq : (fun ω => KHat ω i j) =
            fun ω => (∑ k : Fin m, swapVal (ω ⟨(j, i), hji⟩ k)) / (m : ℝ) := by
          ext ω; simp [KHat, hij]
        rw [heq, hcoord_exp ⟨(j, i), hji⟩ (fun x => (∑ k : Fin m, swapVal (x k)) / (m : ℝ)),
          hunb_e ⟨(j, i), hji⟩]
        have hsym := congr_fun (congr_fun hKT_symm.eq i) j
        simpa [Matrix.transpose_apply] using hsym
    -- Card of `U`: `2 * card U = N * (N + 1)`
    have hcardU : 2 * (Fintype.card U : ℝ) = (N : ℝ) * ((N : ℝ) + 1) := by
      let Sle := Finset.univ.filter fun p : Fin N × Fin N => p.1 ≤ p.2
      let Sgt := Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1
      let Seq := Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2
      have hdisj : Disjoint Sle Sgt := Finset.disjoint_filter.mpr fun p _ h1 h2 => not_lt_of_ge h1 h2
      have hunion_all : Sle ∪ Sgt = Finset.univ := by
        ext p; simp only [Sle, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact le_or_gt p.1 p.2
      have hcard_sum : Sle.card + Sgt.card = N * N := by
        have := Finset.card_union_of_disjoint hdisj
        rw [hunion_all, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
        omega
      have hSle_split : Sle.card = Sgt.card + Seq.card := by
        let Slt := Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2
        have hdisj2 : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun p _ h1 h2 => ne_of_lt h1 h2
        have hu2 : Slt ∪ Seq = Sle := by
          ext p; simp only [Slt, Seq, Sle, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact le_iff_lt_or_eq.symm
        have hbij : Slt.card = Sgt.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro a _ b _ hab; cases a; cases b; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2 hab.1
          · intro b hb; refine ⟨(b.2, b.1), ?_, rfl⟩
            simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
        rw [← hu2, Finset.card_union_of_disjoint hdisj2, hbij]
      have hSeq_card : Seq.card = N := by
        have : Seq = Finset.univ.image (fun i : Fin N => (i, i)) := by
          ext ⟨i, j⟩
          simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨k, hk1, hk2⟩ => hk1.symm.trans hk2⟩
        rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h),
          Finset.card_univ, Fintype.card_fin]
      have hU_eq : Fintype.card U = Sle.card := Fintype.card_subtype _
      have hnat : 2 * Fintype.card U = N * (N + 1) := by
        have hsq : N * (N + 1) = N * N + N := by ring
        omega
      have hreal : ((2 * Fintype.card U : ℕ) : ℝ) = ((N * (N + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hreal; exact hreal
    -- Single-entry bad event probability `≤ δ / (2 * card U)`
    have hentry_bad : ∀ e : U,
        eventProb dist (Finset.univ.filter fun ω =>
          ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|) ≤
          δ / (2 * (Fintype.card U : ℝ)) := fun e => by
      let B_e : Finset (Fin m → Bool) := Finset.univ.filter fun x =>
        ε / (N : ℝ) ≤ |(∑ k : Fin m, (swapVal (x k) - KTilde e.1.1 e.1.2)) / (m : ℝ)|
      have hsub_ind : ∀ ω : U → Fin m → Bool,
          (if ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|
            then (1 : ℝ) else 0) ≤
          (if ω e ∈ B_e then (1 : ℝ) else 0) := fun ω => by
        have hrew : (∑ k : Fin m, (swapVal (ω e k) - KTilde e.1.1 e.1.2)) / (m : ℝ) =
            (∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hmpos)]
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          simp only [B_e, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hrew]
          exact le_of_lt h1
        · norm_num
        · exact le_rfl
      have hprob_le : eventProb dist (Finset.univ.filter fun ω =>
            ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|) ≤
          eventProb (pU e) B_e := by
        have hL : eventProb dist (Finset.univ.filter fun ω =>
              ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|) =
            dist.expect (fun ω =>
              if ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|
                then (1 : ℝ) else 0) := by
          unfold eventProb FinDist.expect
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ω _ => by
            by_cases h : ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|
            · simp [h]
            · simp [h]
        have hR : eventProb (pU e) B_e =
            dist.expect (fun ω => if ω e ∈ B_e then (1 : ℝ) else 0) := by
          rw [hcoord_exp e (fun x => if x ∈ B_e then (1 : ℝ) else 0)]
          unfold eventProb FinDist.expect
          have hfilt : B_e = Finset.univ.filter (fun x => x ∈ B_e) := by ext x; simp
          conv_lhs => rw [hfilt]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases hx : x ∈ B_e <;> simp [hx]
        rw [hL, hR]
        unfold FinDist.expect
        exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hsub_ind ω) (dist.nonneg ω)
      have hsub0 := swapBoolDist_subG (hKT_rng e.1.1 e.1.2).1 (hKT_rng e.1.1 e.1.2).2
      have htail := (iid_mean_subG_and_tail _ _ zero_lt_one hsub0 hm).2 (div_pos hε hNpos)
      have h2exp : 2 * Real.exp (-(m : ℝ) * (ε / (N : ℝ)) ^ 2 / (2 * 1)) ≤
          δ / (2 * (Fintype.card U : ℝ)) := by
        rw [hcardU]
        have hlog_le : Real.log (2 * (N : ℝ) * ((N : ℝ) + 1) / δ) ≤
            (m : ℝ) * (ε / (N : ℝ)) ^ 2 / 2 := by
          have := mul_le_mul_of_nonneg_left hm_ge (by positivity : 0 ≤ (ε / (N : ℝ)) ^ 2 / 2)
          have hl : (ε / (N : ℝ)) ^ 2 / 2 *
              ((2 * (N : ℝ) ^ 2 / ε ^ 2) * Real.log (2 * (N : ℝ) * ((N : ℝ) + 1) / δ)) =
              Real.log (2 * (N : ℝ) * ((N : ℝ) + 1) / δ) := by
            field_simp [ne_of_gt hNpos, ne_of_gt hε]
          have hr : (ε / (N : ℝ)) ^ 2 / 2 * (m : ℝ) = (m : ℝ) * (ε / (N : ℝ)) ^ 2 / 2 := by ring
          linarith
        have hexp_le : Real.exp (-(m : ℝ) * (ε / (N : ℝ)) ^ 2 / (2 * 1)) ≤
            δ / (2 * (N : ℝ) * ((N : ℝ) + 1)) := by
          have hneg : -(m : ℝ) * (ε / (N : ℝ)) ^ 2 / (2 * 1) ≤
              -Real.log (2 * (N : ℝ) * ((N : ℝ) + 1) / δ) := by linarith
          calc
            Real.exp (-(m : ℝ) * (ε / (N : ℝ)) ^ 2 / (2 * 1))
              ≤ Real.exp (-Real.log (2 * (N : ℝ) * ((N : ℝ) + 1) / δ)) := Real.exp_le_exp.mpr hneg
            _ = (Real.exp (Real.log (2 * (N : ℝ) * ((N : ℝ) + 1) / δ)))⁻¹ := Real.exp_neg _
            _ = (2 * (N : ℝ) * ((N : ℝ) + 1) / δ)⁻¹ := by rw [Real.exp_log (by positivity)]
            _ = δ / (2 * (N : ℝ) * ((N : ℝ) + 1)) := by
                field_simp [ne_of_gt hNpos, ne_of_gt hδ]
        calc
          2 * Real.exp (-(m : ℝ) * (ε / (N : ℝ)) ^ 2 / (2 * 1))
            ≤ 2 * (δ / (2 * (N : ℝ) * ((N : ℝ) + 1))) := mul_le_mul_of_nonneg_left hexp_le (by norm_num)
          _ = δ / ((N : ℝ) * ((N : ℝ) + 1)) := by field_simp [ne_of_gt hNpos]
      exact le_trans hprob_le (le_trans htail h2exp)
    -- Union bound over all `e : U` + deterministic entrywise `≤ ε/N` ⇒ Frobenius/operator norm `≤ ε`
    let BadU : Finset (U → Fin m → Bool) :=
      Finset.univ.biUnion fun e : U =>
        Finset.univ.filter fun ω =>
          ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|
    have hBad_le : eventProb dist BadU ≤ δ / 2 := by
      have hunion_bi : ∀ (S : Finset U) (F : U → Finset (U → Fin m → Bool)),
          eventProb dist (S.biUnion F) ≤ ∑ e ∈ S, eventProb dist (F e) := fun S F => by
        induction S using Finset.induction_on with
        | empty => unfold eventProb; simp
        | @insert a s has ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert has]
          have h2 : eventProb dist (F a ∪ s.biUnion F) ≤
              eventProb dist (F a) + eventProb dist (s.biUnion F) := by
            unfold eventProb
            calc
              ∑ ω ∈ F a ∪ s.biUnion F, dist.prob ω
                ≤ (∑ ω ∈ F a ∪ s.biUnion F, dist.prob ω) +
                    ∑ ω ∈ F a ∩ s.biUnion F, dist.prob ω :=
                    le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => dist.nonneg ω)
              _ = (∑ ω ∈ F a, dist.prob ω) + ∑ ω ∈ s.biUnion F, dist.prob ω := Finset.sum_union_inter
          linarith
      have hcard_pos : (0 : ℝ) < (Fintype.card U : ℝ) := by linarith [mul_pos hNpos (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
      calc
        eventProb dist BadU
          ≤ ∑ e : U, eventProb dist (Finset.univ.filter fun ω =>
              ε / (N : ℝ) < |(∑ k : Fin m, swapVal (ω e k)) / (m : ℝ) - KTilde e.1.1 e.1.2|) :=
              hunion_bi Finset.univ _
        _ ≤ ∑ _e : U, δ / (2 * (Fintype.card U : ℝ)) :=
              Finset.sum_le_sum fun e _ => hentry_bad e
        _ = (Fintype.card U : ℝ) * (δ / (2 * (Fintype.card U : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = δ / 2 := by field_simp [ne_of_gt hcard_pos]
    let Good := Finset.univ.filter fun ω : U → Fin m → Bool =>
      (∀ i j, |KHat ω i j - KTilde i j| ≤ ε / (N : ℝ)) ∧
      (∀ u : Fin N → ℝ, l2Norm ((KTilde - KHat ω).mulVec u) ≤ ε * l2Norm u) ∧
      (∀ v : Fin N → ℝ, |v ⬝ᵥ (KTilde - KHat ω).mulVec v| ≤ ε * (v ⬝ᵥ v))
    have hsub_good : BadUᶜ ⊆ Good := by
      intro ω hω
      simp only [Finset.mem_compl, BadU, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter,
        true_and, not_exists, not_lt] at hω
      have hent : ∀ i j : Fin N, |KHat ω i j - KTilde i j| ≤ ε / (N : ℝ) := fun i j => by
        by_cases hij : i ≤ j
        · simpa [KHat, hij] using hω ⟨(i, j), hij⟩
        · have hji : j ≤ i := le_of_not_ge hij
          have hsym := congr_fun (congr_fun hKT_symm.eq i) j
          simp only [Matrix.transpose_apply] at hsym
          rw [← hsym]
          simpa [KHat, hij] using hω ⟨(j, i), hji⟩
      have hop : ∀ u : Fin N → ℝ, l2Norm ((KTilde - KHat ω).mulVec u) ≤ ε * l2Norm u := fun u => by
        let E : Matrix (Fin N) (Fin N) ℝ := KTilde - KHat ω
        have hE_ent : ∀ i j, |E i j| ≤ ε / (N : ℝ) := fun i j => by
          simpa [E, abs_sub_comm] using hent i j
        have hrow : ∀ i : Fin N, (E.mulVec u i) ^ 2 ≤ (ε ^ 2 / (N : ℝ)) * (u ⬝ᵥ u) := fun i => by
          have hcs := (dotProduct_cauchy_schwarz (fun j => E i j) u).1
          have hrow_sq : (fun j => E i j) ⬝ᵥ (fun j => E i j) ≤ ε ^ 2 / (N : ℝ) := by
            calc
              ∑ j : Fin N, E i j * E i j
                = ∑ j : Fin N, |E i j| ^ 2 := by
                    refine Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
              _ ≤ ∑ _j : Fin N, (ε / (N : ℝ)) ^ 2 :=
                    Finset.sum_le_sum fun j _ => sq_le_sq' (by linarith [abs_nonneg (E i j), div_nonneg (le_of_lt hε) (le_of_lt hNpos)]) (hE_ent i j)
              _ = (N : ℝ) * (ε / (N : ℝ)) ^ 2 := by
                    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              _ = ε ^ 2 / (N : ℝ) := by field_simp [ne_of_gt hNpos]
          have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun j _ => mul_self_nonneg (u j)
          calc
            (E.mulVec u i) ^ 2 = ((fun j => E i j) ⬝ᵥ u) ^ 2 := rfl
            _ ≤ ((fun j => E i j) ⬝ᵥ (fun j => E i j)) * (u ⬝ᵥ u) := hcs
            _ ≤ (ε ^ 2 / (N : ℝ)) * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right hrow_sq huu
        have htot : (E.mulVec u) ⬝ᵥ (E.mulVec u) ≤ ε ^ 2 * (u ⬝ᵥ u) := by
          calc
            ∑ i : Fin N, E.mulVec u i * E.mulVec u i
              = ∑ i : Fin N, (E.mulVec u i) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => by rw [sq]
            _ ≤ ∑ _i : Fin N, (ε ^ 2 / (N : ℝ)) * (u ⬝ᵥ u) := Finset.sum_le_sum fun i _ => hrow i
            _ = (N : ℝ) * ((ε ^ 2 / (N : ℝ)) * (u ⬝ᵥ u)) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = ε ^ 2 * (u ⬝ᵥ u) := by field_simp [ne_of_gt hNpos]
        unfold l2Norm
        calc
          Real.sqrt ((E.mulVec u) ⬝ᵥ (E.mulVec u))
            ≤ Real.sqrt (ε ^ 2 * (u ⬝ᵥ u)) := Real.sqrt_le_sqrt htot
          _ = ε * Real.sqrt (u ⬝ᵥ u) := by
              rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq (le_of_lt hε)]
      have hquad : ∀ v : Fin N → ℝ, |v ⬝ᵥ (KTilde - KHat ω).mulVec v| ≤ ε * (v ⬝ᵥ v) := fun v => by
        have hcs := (dotProduct_cauchy_schwarz v ((KTilde - KHat ω).mulVec v)).2
        have hv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
        calc
          |v ⬝ᵥ (KTilde - KHat ω).mulVec v|
            ≤ l2Norm v * l2Norm ((KTilde - KHat ω).mulVec v) := hcs
          _ ≤ l2Norm v * (ε * l2Norm v) := mul_le_mul_of_nonneg_left (hop v) (Real.sqrt_nonneg _)
          _ = ε * (l2Norm v * l2Norm v) := by ring
          _ = ε * (v ⬝ᵥ v) := by rw [l2Norm, Real.mul_self_sqrt hv_nn]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hent, hop, hquad⟩
    have hcompl := eventProb_add_compl dist BadU
    have hmono : eventProb dist BadUᶜ ≤ eventProb dist Good :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_good fun ω _ _ => dist.nonneg ω
    exact ⟨hKH_symm, hunbiased, by linarith⟩

/-- **Confirmed Erratum `e002`** (Section 2 p. 3; Section 3 pp. 4–5):
Refutes all four coupled errors in Beigi's SWAP-test matrix estimator & Matrix Hoeffding derivation:
1. Raw SWAP-test Bernoulli outcome `B ∈ {0, 1}` (`Pr[B=0] = (1+k)/2`) is NOT unbiased for `k`:
   `E[B] = (1 - k)/2 ≠ k` for every `k ≠ 1/3` (and `E[1 - B] = (1 + k)/2 ≠ k` for every `k ≠ 1`).
2. The unbiased SWAP-test estimator `R̂ = 1 - 2 B ∈ {-1, +1}` violates p. 5's `|K̃_ij - R̂| ≤ 1`
   on outcome `-1` for EVERY `K̃_ij > 0` (concretely at `D = 2, p = 1/2, K̃_01 = 3/8`:
   `|K̃_01 - (-1)| = 11/8 > 1`, so `((K̃_01 - (-1))/m E_01)^2` exceeds `(1/m^2)(E_00 + E_11)` by
   `57 / (64 m^2) > 0` on `e_0`).
3. Omitting diagonal entries `i = j` (p. 4 defines `K̂` only for `i ≠ j`) breaks `E[K̂] = K̃`:
   even for pure `|0⟩⟨0|` under `p = 1/2, D = 2`, `K̃_00 = 5/8 ∉ {0, 1}`.
4. Summing symmetric `E_ij = E_ji` over all ordered `i ≠ j` (p. 5) gives
   `∑_{i ≠ j} (E_ii + E_jj) = 2 (N - 1) I` (strictly exceeding `N I` for every `N ≥ 3`, e.g. `4 > 3`
   at `N = 3`), NOT `N I`. -/
theorem erratum_e002_swap_centering_diagonal_and_hoeffding_bound_false :
    -- 1. Raw SWAP-test Bernoulli is biased
    (∀ {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1),
      (swapBoolDist k hk0 hk1).expect swapRawBernoulli = (1 - k) / 2 ∧
      (k ≠ 1 / 3 → (swapBoolDist k hk0 hk1).expect swapRawBernoulli ≠ k)) ∧
    -- 2. Unbiased SWAP-test estimator violates `|K̃_ij - R̂| ≤ 1` and `(X_ij)^2 ⪯ (1/m^2)(E_ii + E_jj)`
    (∀ {k : ℝ}, 0 < k → 1 < |k - swapVal false|) ∧
    (∀ {m : ℕ}, 1 ≤ m →
      let k : ℝ := 3 / 8
      let X : Matrix (Fin 2) (Fin 2) ℝ := ((k - swapVal false) / (m : ℝ)) • symOffMat 0 1
      let A2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / (m : ℝ) ^ 2) • (diagMat 0 + diagMat 1)
      let e0 : Fin 2 → ℝ := ![1, 0]
      e0 ⬝ᵥ A2.mulVec e0 < e0 ⬝ᵥ (X * X).mulVec e0) ∧
    -- 3. Diagonal entry under depolarizing noise is `5/8 ∉ {0, 1}`
    (let p : ℝ := 1 / 2
     let q : ℝ := 1 - (1 - p) ^ 2
     (1 - q) * 1 + q / 2 = (5 / 8 : ℝ) ∧ ((5 / 8 : ℝ) ≠ 0 ∧ (5 / 8 : ℝ) ≠ 1)) ∧
    -- 4. Ordered off-diagonal sum `∑_{i ≠ j} (E_ii + E_jj) = 2 (N - 1) I` exceeds `N I` for `N ≥ 3`
    (∀ (N : ℕ),
      (∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
        (diagMat p.1 + diagMat p.2)) = (2 * ((N : ℝ) - 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
    (∀ N : ℕ, 3 ≤ N → (N : ℝ) < 2 * ((N : ℝ) - 1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk0 hk1
    have hexp : (swapBoolDist k hk0 hk1).expect swapRawBernoulli = (1 - k) / 2 := by
      unfold FinDist.expect swapBoolDist swapRawBernoulli; simp
    refine ⟨hexp, fun hne heq => hne ?_⟩
    linarith
  · intro k hk
    simp only [swapVal, Bool.false_eq_true, ↓reduceIte, sub_neg_eq_add]
    rw [abs_of_pos (by linarith)]; linarith
  · intro m hm k X A2 e0
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    have hsq := (repaired_swap_estimator_symmetrization_and_shot_bound.2.1 (0 : Fin 2) (1 : Fin 2)
      (by decide)).2.1
    have hXX : X * X = (((k - swapVal false) / (m : ℝ)) ^ 2) • (diagMat (0 : Fin 2) + diagMat 1) := by
      simp only [X, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, sq]
    rw [hXX]
    have hquad : e0 ⬝ᵥ (diagMat (0 : Fin 2) + diagMat 1).mulVec e0 = 1 := by
      simp [e0, diagMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    simp only [A2, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hquad, mul_one, k, swapVal,
      Bool.false_eq_true, ↓reduceIte]
    have h1 : (1 : ℝ) < (3 / 8 - (-1 : ℝ)) ^ 2 := by norm_num
    have hden : 0 < (m : ℝ) ^ 2 := sq_pos_of_pos hmpos
    rw [div_pow]
    exact div_lt_div_of_pos_right h1 hden
  · norm_num
  · intro N
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      diagMat, Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      have h1 : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
            (if a = p.1 ∧ a = p.1 then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
        rw [Finset.sum_filter]
        have hrew : ∑ p : Fin N × Fin N,
              (if p.1 ≠ p.2 then if a = p.1 ∧ a = p.1 then (1 : ℝ) else 0 else 0) =
            ∑ y : Fin N, if a ≠ y then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · refine Finset.sum_congr rfl fun y _ => by by_cases h : a = y <;> simp [h]
          · intro x _ hxa
            refine Finset.sum_eq_zero fun y _ => by simp [Ne.symm hxa]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hrew]
        have htot : (∑ y : Fin N, if a ≠ y then (1 : ℝ) else 0) +
            (∑ y : Fin N, if a = y then (1 : ℝ) else 0) = (N : ℝ) := by
          rw [← Finset.sum_add_distrib]
          calc
            ∑ y : Fin N, ((if a ≠ y then (1 : ℝ) else 0) + (if a = y then 1 else 0))
              = ∑ _y : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun y _ => by
                  by_cases h : a = y <;> simp [h]
            _ = (N : ℝ) := by simp
        have heq1 : ∑ y : Fin N, (if a = y then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro y _ hya; simp [Ne.symm hya]
          · intro h; exact absurd (Finset.mem_univ a) h
        linarith
      have h2 : ∑ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 ≠ p.2),
            (if a = p.2 ∧ a = p.2 then (1 : ℝ) else 0) = (N : ℝ) - 1 := by
        rw [Finset.sum_filter]
        have hrew : ∑ p : Fin N × Fin N,
              (if p.1 ≠ p.2 then if a = p.2 ∧ a = p.2 then (1 : ℝ) else 0 else 0) =
            ∑ x : Fin N, if x ≠ a then (1 : ℝ) else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single a]
          · by_cases hxa : x = a <;> simp [hxa]
          · intro y _ hya; simp [Ne.symm hya]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hrew]
        have htot : (∑ x : Fin N, if x ≠ a then (1 : ℝ) else 0) +
            (∑ x : Fin N, if x = a then (1 : ℝ) else 0) = (N : ℝ) := by
          rw [← Finset.sum_add_distrib]
          calc
            ∑ x : Fin N, ((if x ≠ a then (1 : ℝ) else 0) + (if x = a then 1 else 0))
              = ∑ _x : Fin N, (1 : ℝ) := Finset.sum_congr rfl fun x _ => by
                  by_cases h : x = a <;> simp [h]
            _ = (N : ℝ) := by simp
        have heq1 : ∑ x : Fin N, (if x = a then (1 : ℝ) else 0) = 1 := by simp
        linarith
      rw [Finset.sum_add_distrib, h1, h2]
      simp only [↓reduceIte, mul_one]; ring
    · have h0 : ∀ i : Fin N, (if a = i ∧ b = i then (1 : ℝ) else 0) = 0 := fun i => by
        split_ifs with h
        · exact absurd (h.1.trans h.2.symm) hab
        · rfl
      simp [hab, h0]
  · intro N hN
    have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith

/-! ## Section 4: Resolvent Stability, Joint Generalization Bound & Counterexample `e003`
(`c004` + `e003`) -/

/-- **Repaired Section 2 Theorem 2 & Section 3 Eq. (6) (Resolvent Perturbation, Clipped Hypothesis
Stability & Joint Generalization Bound)**:
Applying Theorem 1 to the *sample-independent deterministic noisy feature map* `x ↦ ρ̃_x` (NOT the
random matrix `K̂ + (λ/2) I`), combined with the exact resolvent perturbation between `K̃` and `K̂`:
1. Clipped predictor `clipUnit` is 1-Lipschitz: `|clipUnit a - clipUnit b| ≤ |a - b|`.
2. Resolvent stability: if `K̃ ⪰ 0`, `K̂` is symmetric, `λ > 0`, `0 ≤ ε ≤ λ/2`, and
   `∀ u, l2Norm ((K̃ - K̂).mulVec u) ≤ ε * l2Norm u`, then `α̃ = (K̃ + λ I)⁻¹ y` and
   `α̂ = (K̂ + λ I)⁻¹ y` satisfy:
   - `l2Norm α̃ ≤ (1 / λ) * l2Norm y`, `l2Norm α̂ ≤ (2 / λ) * l2Norm y`;
   - `l2Norm (α̂ - α̃) ≤ (2 ε / λ) * l2Norm α̃ ≤ (2 ε / λ²) * l2Norm y`.
3. Pointwise clipped test prediction error: for any test overlap vectors `k̃, k̂` with
   `l2Norm k̃ ≤ √N` and `l2Norm (k̂ - k̃) ≤ ε_test * √N` and labels `∀ i, |y i| ≤ 1`:
   `|clipUnit (k̂ ⬝ᵥ α̂) - clipUnit (k̃ ⬝ᵥ α̃)| ≤ (2 ε N / λ²) + (2 ε_test N / λ)`.
4. Joint failure-budget generalization bound: on any finite joint probability space where
   - Theorem 1 for the deterministic noisy feature map `x ↦ ρ̃_x` holds except on an event of
     probability `≤ δ/2`, and
   - Matrix concentration `‖K̃ - K̂‖_op ≤ ε ≤ λ/2` holds except on an event of probability `≤ δ/2`,
   with probability at least `1 - δ` simultaneously:
   `E_x[|h_{K̂}(x) - f(x)|] ≤ C (√(λ' yᵀ (K + λ I)⁻¹ y / ((1 - p)² N)) + √(log(2/δ) / N))`
   `+ 2 ε N / λ² + 2 ε_test N / λ`! -/
theorem repaired_generalization_resolvent_and_joint_budget :
    (∀ a b : ℝ, |clipUnit a - clipUnit b| ≤ |a - b|) ∧
    (∀ {N : ℕ} (KTilde KHat : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) {lam ε : ℝ},
      IsSymmPSD KTilde → KHat.IsSymm → 0 < lam → 0 ≤ ε → ε ≤ lam / 2 →
      (∀ u : Fin N → ℝ, l2Norm ((KTilde - KHat).mulVec u) ≤ ε * l2Norm u) →
      let αTilde := (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y
      let αHat := (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y
      IsSymmPD (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
      l2Norm αTilde ≤ (1 / lam) * l2Norm y ∧
      l2Norm αHat ≤ (2 / lam) * l2Norm y ∧
      l2Norm (αHat - αTilde) ≤ (2 * ε / lam) * l2Norm αTilde ∧
      l2Norm (αHat - αTilde) ≤ (2 * ε / lam ^ 2) * l2Norm y) ∧
    (∀ {N : ℕ} (KTilde KHat : Matrix (Fin N) (Fin N) ℝ) (y kTilde kHat : Fin N → ℝ)
      {lam ε εTest : ℝ},
      IsSymmPSD KTilde → KHat.IsSymm → 0 < lam → 0 ≤ ε → ε ≤ lam / 2 → 0 ≤ εTest →
      (∀ u : Fin N → ℝ, l2Norm ((KTilde - KHat).mulVec u) ≤ ε * l2Norm u) →
      (∀ i : Fin N, |y i| ≤ 1) →
      l2Norm kTilde ≤ Real.sqrt (N : ℝ) →
      l2Norm (kHat - kTilde) ≤ εTest * Real.sqrt (N : ℝ) →
      let αTilde := (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y
      let αHat := (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y
      |clipUnit (kHat ⬝ᵥ αHat) - clipUnit (kTilde ⬝ᵥ αTilde)| ≤
        2 * ε * (N : ℝ) / lam ^ 2 + 2 * εTest * (N : ℝ) / lam) ∧
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (pJ : FinDist Ω)
      {N D : ℕ} (K : Ω → Matrix (Fin N) (Fin N) ℝ) (KHat : Ω → Matrix (Fin N) (Fin N) ℝ)
      (y : Ω → Fin N → ℝ) (errTilde errHat : Ω → ℝ)
      {p lam C ε εTest δ : ℝ},
      1 ≤ N → 1 ≤ D → 0 ≤ p → p < 1 → 0 < lam → 0 ≤ C → 0 ≤ ε → ε ≤ lam / 2 → 0 ≤ εTest →
      0 < δ → δ ≤ 1 →
      let q : ℝ := 1 - (1 - p) ^ 2
      let lam' : ℝ := max 1 lam
      let KTilde : Ω → Matrix (Fin N) (Fin N) ℝ :=
        fun ω => (1 - q) • K ω + (q / (D : ℝ)) • allOnesMat N
      (∀ ω, IsSymmPSD (K ω) ∧ (KHat ω).IsSymm) →
      (∀ ω, (∀ u, l2Norm ((KTilde ω - KHat ω).mulVec u) ≤ ε * l2Norm u) →
        errHat ω ≤ errTilde ω + 2 * ε * (N : ℝ) / lam ^ 2 + 2 * εTest * (N : ℝ) / lam) →
      eventProb pJ (Finset.univ.filter fun ω =>
        C * (Real.sqrt (lam' * (y ω ⬝ᵥ (KTilde ω + lam • 1)⁻¹.mulVec (y ω)) / (N : ℝ)) +
          Real.sqrt (Real.log (2 / δ) / (N : ℝ))) < errTilde ω) ≤ δ / 2 →
      eventProb pJ (Finset.univ.filter fun ω =>
        ¬(∀ u, l2Norm ((KTilde ω - KHat ω).mulVec u) ≤ ε * l2Norm u)) ≤ δ / 2 →
      1 - δ ≤ eventProb pJ (Finset.univ.filter fun ω =>
        errHat ω ≤
          C * (Real.sqrt (lam' * (y ω ⬝ᵥ (K ω + lam • 1)⁻¹.mulVec (y ω)) / ((1 - p) ^ 2 * (N : ℝ))) +
            Real.sqrt (Real.log (2 / δ) / (N : ℝ))) +
          2 * ε * (N : ℝ) / lam ^ 2 + 2 * εTest * (N : ℝ) / lam)) := by
  have hclip_lip : ∀ a b : ℝ, |clipUnit a - clipUnit b| ≤ |a - b| := fun a b => by
    have hmax : ∀ x y : ℝ, |max (-1 : ℝ) x - max (-1 : ℝ) y| ≤ |x - y| := fun x y => by
      rcases le_total (-1) x with hx | hx <;> rcases le_total (-1) y with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    have hmin : ∀ x y : ℝ, |min (1 : ℝ) x - min (1 : ℝ) y| ≤ |x - y| := fun x y => by
      rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
      · rw [min_eq_right hx, min_eq_right hy]
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_left hx, min_eq_left hy, sub_self, abs_zero]; exact abs_nonneg _
    exact le_trans (hmin _ _) (hmax a b)
  have hres : ∀ {N : ℕ} (KTilde KHat : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) {lam ε : ℝ},
      IsSymmPSD KTilde → KHat.IsSymm → 0 < lam → 0 ≤ ε → ε ≤ lam / 2 →
      (∀ u : Fin N → ℝ, l2Norm ((KTilde - KHat).mulVec u) ≤ ε * l2Norm u) →
      let αTilde := (KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y
      let αHat := (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y
      IsSymmPD (KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) ∧
      l2Norm αTilde ≤ (1 / lam) * l2Norm y ∧
      l2Norm αHat ≤ (2 / lam) * l2Norm y ∧
      l2Norm (αHat - αTilde) ≤ (2 * ε / lam) * l2Norm αTilde ∧
      l2Norm (αHat - αTilde) ≤ (2 * ε / lam ^ 2) * l2Norm y := by
    intro N KTilde KHat y lam ε hKT hKH_symm hlam hε0 hε_le hop αTilde αHat
    let AT := KTilde + lam • (1 : Matrix (Fin N) (Fin N) ℝ)
    let AH := KHat + lam • (1 : Matrix (Fin N) (Fin N) ℝ)
    have hAT_symm : AT.IsSymm := by
      simp only [AT, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hKT.1.eq]
    have hAH_symm : AH.IsSymm := by
      simp only [AH, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_one, hKH_symm.eq]
    have hAT_bnd := symmPD_inv_l2_bound AT hlam hAT_symm fun u => by
      simp only [AT, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith [hKT.2 u]
    have hAH_coerc : ∀ u : Fin N → ℝ, (lam / 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ AH.mulVec u := fun u => by
      have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
      have hdiff_le : |u ⬝ᵥ (KTilde - KHat).mulVec u| ≤ ε * (u ⬝ᵥ u) := by
        have hcs := (dotProduct_cauchy_schwarz u ((KTilde - KHat).mulVec u)).2
        calc
          |u ⬝ᵥ (KTilde - KHat).mulVec u|
            ≤ l2Norm u * l2Norm ((KTilde - KHat).mulVec u) := hcs
          _ ≤ l2Norm u * (ε * l2Norm u) := mul_le_mul_of_nonneg_left (hop u) (Real.sqrt_nonneg _)
          _ = ε * (l2Norm u * l2Norm u) := by ring
          _ = ε * (u ⬝ᵥ u) := by rw [l2Norm, Real.mul_self_sqrt huu]
      have hsplit : u ⬝ᵥ AH.mulVec u = u ⬝ᵥ KTilde.mulVec u + lam * (u ⬝ᵥ u) -
          u ⬝ᵥ (KTilde - KHat).mulVec u := by
        have : AH = KTilde + lam • 1 - (KTilde - KHat) := by simp only [AH]; abel
        rw [this, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 : u ⬝ᵥ (KTilde - KHat).mulVec u ≤ (lam / 2) * (u ⬝ᵥ u) :=
        le_trans (le_abs_self _) (le_trans hdiff_le (mul_le_mul_of_nonneg_right hε_le huu))
      linarith [hKT.2 u]
    have hAH_bnd := symmPD_inv_l2_bound AH (half_pos hlam) hAH_symm hAH_coerc
    have ⟨_, hATR, _, _⟩ := symmPD_inv AT hAT_bnd.1
    have ⟨_, hAHR, hAHL, _⟩ := symmPD_inv AH hAH_bnd.1
    have hinv_half : (1 : ℝ) / (lam / 2) = 2 / lam := by field_simp [ne_of_gt hlam]
    have hαT_le : l2Norm αTilde ≤ (1 / lam) * l2Norm y := hAT_bnd.2 y
    have hαH_le : l2Norm αHat ≤ (2 / lam) * l2Norm y := by
      simpa [hinv_half] using hAH_bnd.2 y
    -- Resolvent identity: `αHat - αTilde = AH⁻¹ ((KTilde - KHat) αTilde)`
    have hres_eq : αHat - αTilde = AH⁻¹.mulVec ((KTilde - KHat).mulVec αTilde) := by
      have hmul : AH.mulVec (αHat - αTilde) = (KTilde - KHat).mulVec αTilde := by
        have hAH_αH : AH.mulVec αHat = y := by
          simp only [αHat, AH, Matrix.mulVec_mulVec, hAHR, Matrix.one_mulVec]
        have hAT_αT : AT.mulVec αTilde = y := by
          simp only [αTilde, AT, Matrix.mulVec_mulVec, hATR, Matrix.one_mulVec]
        have hdiffM : AT - AH = KTilde - KHat := by simp only [AT, AH]; abel
        calc
          AH.mulVec (αHat - αTilde) = AH.mulVec αHat - AH.mulVec αTilde := Matrix.mulVec_sub _ _ _
          _ = AT.mulVec αTilde - AH.mulVec αTilde := by rw [hAH_αH, hAT_αT]
          _ = (AT - AH).mulVec αTilde := (Matrix.sub_mulVec AT AH αTilde).symm
          _ = (KTilde - KHat).mulVec αTilde := by rw [hdiffM]
      calc
        αHat - αTilde = (AH⁻¹ * AH).mulVec (αHat - αTilde) := by rw [hAHL, Matrix.one_mulVec]
        _ = AH⁻¹.mulVec (AH.mulVec (αHat - αTilde)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = AH⁻¹.mulVec ((KTilde - KHat).mulVec αTilde) := by rw [hmul]
    have hdiff1 : l2Norm (αHat - αTilde) ≤ (2 * ε / lam) * l2Norm αTilde := by
      rw [hres_eq]
      calc
        l2Norm (AH⁻¹.mulVec ((KTilde - KHat).mulVec αTilde))
          ≤ (2 / lam) * l2Norm ((KTilde - KHat).mulVec αTilde) := by
              simpa [hinv_half] using hAH_bnd.2 ((KTilde - KHat).mulVec αTilde)
        _ ≤ (2 / lam) * (ε * l2Norm αTilde) :=
              mul_le_mul_of_nonneg_left (hop αTilde) (by positivity)
        _ = (2 * ε / lam) * l2Norm αTilde := by ring
    have hdiff2 : l2Norm (αHat - αTilde) ≤ (2 * ε / lam ^ 2) * l2Norm y := by
      calc
        l2Norm (αHat - αTilde)
          ≤ (2 * ε / lam) * l2Norm αTilde := hdiff1
        _ ≤ (2 * ε / lam) * ((1 / lam) * l2Norm y) :=
              mul_le_mul_of_nonneg_left hαT_le (by positivity)
        _ = (2 * ε / lam ^ 2) * l2Norm y := by ring
    exact ⟨hAH_bnd.1, hαT_le, hαH_le, hdiff1, hdiff2⟩
  refine ⟨hclip_lip, hres, ?_, ?_⟩
  · -- Part 3: Pointwise clipped prediction stability
    intro N KTilde KHat y kTilde kHat lam ε εTest hKT hKH_symm hlam hε0 hε_le hεT0 hop hy1 hkT hkDiff
      αTilde αHat
    have hres_all := hres KTilde KHat y hKT hKH_symm hlam hε0 hε_le hop
    have hy_norm : l2Norm y ≤ Real.sqrt (N : ℝ) := by
      unfold l2Norm
      apply Real.sqrt_le_sqrt
      calc
        ∑ i : Fin N, y i * y i = ∑ i : Fin N, |y i| ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => by rw [sq_abs, sq]
        _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have := hy1 i; nlinarith [abs_nonneg (y i)]
        _ = (N : ℝ) := by simp
    have hsplit : kHat ⬝ᵥ αHat - kTilde ⬝ᵥ αTilde =
        (kHat - kTilde) ⬝ᵥ αHat + kTilde ⬝ᵥ (αHat - αTilde) := by
      rw [sub_dotProduct, dotProduct_sub]; ring
    have hcs1 := (dotProduct_cauchy_schwarz (kHat - kTilde) αHat).2
    have hcs2 := (dotProduct_cauchy_schwarz kTilde (αHat - αTilde)).2
    have hrtN_sq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg N)
    have hterm1 : |(kHat - kTilde) ⬝ᵥ αHat| ≤ 2 * εTest * (N : ℝ) / lam := by
      calc
        |(kHat - kTilde) ⬝ᵥ αHat|
          ≤ l2Norm (kHat - kTilde) * l2Norm αHat := hcs1
        _ ≤ (εTest * Real.sqrt (N : ℝ)) * ((2 / lam) * Real.sqrt (N : ℝ)) := by
            have hαH : l2Norm αHat ≤ (2 / lam) * Real.sqrt (N : ℝ) :=
              le_trans hres_all.2.2.1 (mul_le_mul_of_nonneg_left hy_norm (by positivity))
            exact mul_le_mul hkDiff hαH (Real.sqrt_nonneg _) (by positivity)
        _ = 2 * εTest * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / lam := by ring
        _ = 2 * εTest * (N : ℝ) / lam := by rw [hrtN_sq]
    have hterm2 : |kTilde ⬝ᵥ (αHat - αTilde)| ≤ 2 * ε * (N : ℝ) / lam ^ 2 := by
      calc
        |kTilde ⬝ᵥ (αHat - αTilde)|
          ≤ l2Norm kTilde * l2Norm (αHat - αTilde) := hcs2
        _ ≤ Real.sqrt (N : ℝ) * ((2 * ε / lam ^ 2) * Real.sqrt (N : ℝ)) := by
            have hαD : l2Norm (αHat - αTilde) ≤ (2 * ε / lam ^ 2) * Real.sqrt (N : ℝ) :=
              le_trans hres_all.2.2.2.2 (mul_le_mul_of_nonneg_left hy_norm (by positivity))
            exact mul_le_mul hkT hαD (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 2 * ε * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / lam ^ 2 := by ring
        _ = 2 * ε * (N : ℝ) / lam ^ 2 := by rw [hrtN_sq]
    calc
      |clipUnit (kHat ⬝ᵥ αHat) - clipUnit (kTilde ⬝ᵥ αTilde)|
        ≤ |kHat ⬝ᵥ αHat - kTilde ⬝ᵥ αTilde| := hclip_lip _ _
      _ ≤ |(kHat - kTilde) ⬝ᵥ αHat| + |kTilde ⬝ᵥ (αHat - αTilde)| := by
            rw [hsplit]; exact abs_add_le _ _
      _ ≤ 2 * ε * (N : ℝ) / lam ^ 2 + 2 * εTest * (N : ℝ) / lam := by linarith
  · -- Part 4: Joint failure-budget generalization bound (`1 - δ`)
    intro Ω _ _ pJ N D K KHat y errTilde errHat p lam C ε εTest δ
      hN hD hp0 hp1 hlam hC hε0 hε_le hεT0 hδ0 hδ1 q lam' KTilde hKall hstab hBad1 hBad2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have h1mp_pos : 0 < (1 - p) ^ 2 := sq_pos_of_pos (sub_pos.mpr hp1)
    have hlam'_pos : 0 < lam' := lt_of_lt_of_le zero_lt_one (le_max_left 1 lam)
    -- Deterministic inverse comparison: `(K̃ + λ I)⁻¹ ⪯ (1 / (1 - p)^2) (K + λ I)⁻¹`
    have hinv_KT : ∀ ω, y ω ⬝ᵥ (KTilde ω + lam • 1)⁻¹.mulVec (y ω) ≤
        (1 / (1 - p) ^ 2) * (y ω ⬝ᵥ (K ω + lam • 1)⁻¹.mulVec (y ω)) := fun ω => by
      have hK := (hKall ω).1
      have hq0 : 0 ≤ q := by simp only [q]; nlinarith
      have h1mq : 1 - q = (1 - p) ^ 2 := by simp only [q]; ring
      have hJ_psd : IsSymmPSD (allOnesMat N) := by
        refine ⟨by ext i j; simp [allOnesMat], fun v => ?_⟩
        have h : v ⬝ᵥ (allOnesMat N).mulVec v = (∑ i : Fin N, v i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, allOnesMat, Matrix.of_apply, one_mul, sq,
            Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
        rw [h]; exact sq_nonneg _
      let P : Matrix (Fin N) (Fin N) ℝ := ((1 - p) ^ 2) • (K ω + lam • 1)
      let Q : Matrix (Fin N) (Fin N) ℝ := KTilde ω + lam • 1
      have hPsymm : P.IsSymm := by
        simp only [P, Matrix.IsSymm, Matrix.transpose_smul, Matrix.transpose_add,
          Matrix.transpose_one, hK.1.eq]
      have hQsymm : Q.IsSymm := by
        simp only [Q, KTilde, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_one, hK.1.eq, hJ_psd.1.eq]
      have hP_pd : IsSymmPD P :=
        (symmPD_inv_l2_bound P (mul_pos h1mp_pos hlam) hPsymm fun u => by
          simp only [P, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_smul,
            dotProduct_add, smul_eq_mul]
          nlinarith [hK.2 u]).1
      have hPQ : LoewnerLE P Q := fun v => by
        have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
        have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hD)
        have h1mp_le1 : (1 - p) ^ 2 ≤ 1 := by nlinarith
        have hqJ : 0 ≤ q / (D : ℝ) * (v ⬝ᵥ (allOnesMat N).mulVec v) :=
          mul_nonneg (div_nonneg hq0 (le_of_lt hDpos)) (hJ_psd.2 v)
        simp only [P, Q, KTilde, h1mq, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
          dotProduct_smul, dotProduct_add, smul_eq_mul]
        have hlam_le : (1 - p) ^ 2 * (lam * (v ⬝ᵥ v)) ≤ lam * (v ⬝ᵥ v) := by
          nlinarith [mul_nonneg (le_of_lt hlam) hvv]
        nlinarith
      have ⟨_, hanti⟩ := symmPD_inv_antitone P Q hP_pd hQsymm hPQ
      have hKlam_symm : (K ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ)).IsSymm := by
        simp only [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
          Matrix.transpose_one, hK.1.eq]
      have hKlam_pd : IsSymmPD (K ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
        (symmPD_inv_l2_bound _ hlam hKlam_symm fun u => by
          simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul]
          linarith [hK.2 u]).1
      have ⟨_, hKR, _, _⟩ := symmPD_inv _ hKlam_pd
      have ⟨_, _, hPL, _⟩ := symmPD_inv P hP_pd
      have hPinv : P⁻¹ = (1 / (1 - p) ^ 2) • (K ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
        have hmul : P * ((1 / (1 - p) ^ 2) • (K ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) = 1 := by
          simp only [P, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hKR]
          rw [one_div_mul_cancel (ne_of_gt h1mp_pos), one_smul]
        calc
          P⁻¹ = P⁻¹ * 1 := (Matrix.mul_one _).symm
          _ = P⁻¹ * (P * ((1 / (1 - p) ^ 2) • (K ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹)) := by
              rw [hmul]
          _ = (P⁻¹ * P) * ((1 / (1 - p) ^ 2) • (K ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) :=
              (Matrix.mul_assoc _ _ _).symm
          _ = (1 / (1 - p) ^ 2) • (K ω + lam • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
              rw [hPL, Matrix.one_mul]
      rw [hPinv] at hanti
      simpa [Q, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hanti (y ω)
    let B1 := Finset.univ.filter fun ω : Ω =>
      C * (Real.sqrt (lam' * (y ω ⬝ᵥ (KTilde ω + lam • 1)⁻¹.mulVec (y ω)) / (N : ℝ)) +
        Real.sqrt (Real.log (2 / δ) / (N : ℝ))) < errTilde ω
    let B2 := Finset.univ.filter fun ω : Ω =>
      ¬(∀ u, l2Norm ((KTilde ω - KHat ω).mulVec u) ≤ ε * l2Norm u)
    let Good := Finset.univ.filter fun ω : Ω =>
      errHat ω ≤
        C * (Real.sqrt (lam' * (y ω ⬝ᵥ (K ω + lam • 1)⁻¹.mulVec (y ω)) / ((1 - p) ^ 2 * (N : ℝ))) +
          Real.sqrt (Real.log (2 / δ) / (N : ℝ))) +
        2 * ε * (N : ℝ) / lam ^ 2 + 2 * εTest * (N : ℝ) / lam
    have hsub : (B1 ∪ B2)ᶜ ⊆ Good := by
      intro ω hω
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt, not_not, B1, B2, Good] at hω ⊢
      have h1 := hstab ω hω.2
      have h2 := hinv_KT ω
      have hsqrt_le :
          Real.sqrt (lam' * (y ω ⬝ᵥ (KTilde ω + lam • 1)⁻¹.mulVec (y ω)) / (N : ℝ)) ≤
          Real.sqrt (lam' * (y ω ⬝ᵥ (K ω + lam • 1)⁻¹.mulVec (y ω)) / ((1 - p) ^ 2 * (N : ℝ))) := by
        apply Real.sqrt_le_sqrt
        have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hlam'_pos)
        have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hNpos)
        have hr : lam' * (1 / (1 - p) ^ 2 * (y ω ⬝ᵥ (K ω + lam • 1)⁻¹.mulVec (y ω))) / (N : ℝ) =
            lam' * (y ω ⬝ᵥ (K ω + lam • 1)⁻¹.mulVec (y ω)) / ((1 - p) ^ 2 * (N : ℝ)) := by
          field_simp [ne_of_gt h1mp_pos, ne_of_gt hNpos]
        linarith
      have hCmul :
          C * (Real.sqrt (lam' * (y ω ⬝ᵥ (KTilde ω + lam • 1)⁻¹.mulVec (y ω)) / (N : ℝ)) +
            Real.sqrt (Real.log (2 / δ) / (N : ℝ))) ≤
          C * (Real.sqrt (lam' * (y ω ⬝ᵥ (K ω + lam • 1)⁻¹.mulVec (y ω)) / ((1 - p) ^ 2 * (N : ℝ))) +
            Real.sqrt (Real.log (2 / δ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hC
      linarith
    have hunion : eventProb pJ (B1 ∪ B2) ≤ eventProb pJ B1 + eventProb pJ B2 := by
      unfold eventProb
      calc
        ∑ ω ∈ B1 ∪ B2, pJ.prob ω
          ≤ (∑ ω ∈ B1 ∪ B2, pJ.prob ω) + ∑ ω ∈ B1 ∩ B2, pJ.prob ω :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => pJ.nonneg ω)
        _ = (∑ ω ∈ B1, pJ.prob ω) + ∑ ω ∈ B2, pJ.prob ω := Finset.sum_union_inter
    have hcompl := eventProb_add_compl pJ (B1 ∪ B2)
    have hmono : eventProb pJ (B1 ∪ B2)ᶜ ≤ eventProb pJ Good :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => pJ.nonneg ω
    linarith

/-- **Confirmed Erratum `e003`** (Section 3, p. 5 bottom & p. 6 Eq. (6)):
Page 5 asserts that because `W = K̂ + (λ/2) I ⪰ 0` on the high-probability event (5), "`K̂ + (λ/2) I`
can be considered as a kernel matrix" and directly substituted into Theorem 1 (Huang et al. [3])
to produce a hypothesis `h(x)` satisfying Eq. (6). This step is invalid because Theorem 1 requires
a *sample-independent* feature map `x ↦ φ_x` on the entire domain `X`, whereas an `N × N` PSD
training Gram matrix `W` does NOT determine test-time overlaps `⟨φ_x, φ_{x_i}⟩`:
1. Zero-extension counterexample: for ANY `N ≥ 1`, finite domain `X = Fin M` (`N < M`, uniform),
   constant state `ρ_x = |0⟩⟨0|` (`K = J_N`), `O = I` (`f(x) ≡ 1`, `y = 1`), and ANY `N × N` PSD
   matrix `W = Bᵀ B`, the Hilbert-space feature map `φ(x) = B e_i` on training inputs `x_i = i` and
   `φ(x) = 0` on all unseen inputs `x ≥ N` has exact training Gram matrix `W`, yet its regularized
   clipped predictor `h_Θ(x) = clipUnit ⟨φ(x), Θ⟩` predicts `0` on every unseen point `x ≥ N`,
   yielding exact generalization error `E_x[|h_Θ(x) - f(x)|] ≥ 1 - N / M` (e.g., `≥ 99 / 100` at
   `M = 100 N`), whereas `yᵀ (K + I)⁻¹ y / N = 1 / (N + 1) → 0`!
2. Constant-order prediction shift at the boundary of Eq. (5): even when using the true overlaps
   with `K = K̃ = I_N`, `p = 0`, `λ = 1`, `y_i = 1/2`, the boundary perturbation `K̂ = K̃ - (λ/2) I`
   satisfies Eq. (5) (`K̂ + (λ/2) I = K̃`), yet shifts the predictor weights from
   `((K̃ + I)⁻¹ y)_i = 1/4` to `((K̂ + I)⁻¹ y)_i = 1/3` (constant error `1/12` independent of `N`). -/
theorem erratum_e003_random_gram_extension_test_prediction_false :
    (∀ {N M : ℕ} (B : Matrix (Fin N) (Fin N) ℝ) (Θ : Fin N → ℝ),
      1 ≤ N → (hNM : N < M) →
      let W : Matrix (Fin N) (Fin N) ℝ := Bᵀ * B
      let φ : Fin M → Fin N → ℝ := fun x =>
        if h : x.val < N then fun k => B k ⟨x.val, h⟩ else 0
      let hΘ : Fin M → ℝ := fun x => clipUnit (φ x ⬝ᵥ Θ)
      let y : Fin N → ℝ := fun _ => 1
      let K : Matrix (Fin N) (Fin N) ℝ := allOnesMat N
      -- Exact training Gram matrix equals `W`
      (∀ i j : Fin N, φ ⟨i.val, lt_trans i.isLt hNM⟩ ⬝ᵥ φ ⟨j.val, lt_trans j.isLt hNM⟩ = W i j) ∧
      -- Predictor vanishes on every unseen point `x ≥ N`
      (∀ x : Fin M, N ≤ x.val → hΘ x = 0) ∧
      -- Uniform generalization error against `f(x) ≡ 1` is at least `1 - N / M`
      1 - (N : ℝ) / (M : ℝ) ≤ (∑ x : Fin M, |hΘ x - 1|) / (M : ℝ) ∧
      -- Meanwhile the noiseless RKHS complexity term `yᵀ (K + I)⁻¹ y / N = 1 / (N + 1)`!
      (y ⬝ᵥ (K + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y) / (N : ℝ) = 1 / ((N : ℝ) + 1)) ∧
    (∀ {N : ℕ}, 1 ≤ N →
      let K : Matrix (Fin N) (Fin N) ℝ := 1
      let KHat : Matrix (Fin N) (Fin N) ℝ := K - (1 / 2 : ℝ) • 1
      let y : Fin N → ℝ := fun _ => 1 / 2
      LoewnerLE K (KHat + (1 / 2 : ℝ) • 1) ∧
      ∀ i : Fin N,
        (KHat + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y i -
          (K + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y i = 1 / 12) := by
  refine ⟨?_, ?_⟩
  · intro N M B Θ hN hNM W φ hΘ y K
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (lt_trans (lt_of_lt_of_le Nat.zero_lt_one hN) hNM)
    have hgram : ∀ i j : Fin N,
        φ ⟨i.val, lt_trans i.isLt hNM⟩ ⬝ᵥ φ ⟨j.val, lt_trans j.isLt hNM⟩ = W i j := fun i j => by
      simp only [φ, W, i.isLt, j.isLt, ↓reduceDIte, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply]
    have hzero : ∀ x : Fin M, N ≤ x.val → hΘ x = 0 := fun x hx => by
      have hnot : ¬(x.val < N) := not_lt_of_ge hx
      simp [hΘ, φ, hnot, clipUnit]
    have herr : 1 - (N : ℝ) / (M : ℝ) ≤ (∑ x : Fin M, |hΘ x - 1|) / (M : ℝ) := by
      let Unseen := Finset.univ.filter fun x : Fin M => N ≤ x.val
      have hcard_unseen : (Unseen.card : ℝ) = (M : ℝ) - (N : ℝ) := by
        let Seen := Finset.univ.filter fun x : Fin M => x.val < N
        have hdisj : Disjoint Seen Unseen :=
          Finset.disjoint_filter.mpr fun x _ h1 h2 => not_lt_of_ge h2 h1
        have hu : Seen ∪ Unseen = Finset.univ := by
          ext x; simp only [Seen, Unseen, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]
          exact lt_or_ge x.val N
        have hSeen_card : Seen.card = N := by
          have hbij : Seen.card = (Finset.univ : Finset (Fin N)).card := by
            refine Finset.card_bij (fun x hx => (⟨x.val, (Finset.mem_filter.mp hx).2⟩ : Fin N))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ hab => Fin.ext (congrArg (fun z : Fin N => z.val) hab))
              (fun i _ => ⟨⟨i.val, lt_trans i.isLt hNM⟩, by simp [Seen, i.isLt], rfl⟩)
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        have hsum : Seen.card + Unseen.card = M := by
          have := Finset.card_union_of_disjoint hdisj
          rw [hu, Finset.card_univ, Fintype.card_fin] at this
          omega
        have hnat : Unseen.card + N = M := by omega
        have hreal : ((Unseen.card + N : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hnat
        push_cast at hreal; linarith
      have hsum_ge : (M : ℝ) - (N : ℝ) ≤ ∑ x : Fin M, |hΘ x - 1| := by
        calc
          (M : ℝ) - (N : ℝ) = (Unseen.card : ℝ) := hcard_unseen.symm
          _ = ∑ _x ∈ Unseen, (1 : ℝ) := by simp
          _ = ∑ x ∈ Unseen, |hΘ x - 1| := by
                refine Finset.sum_congr rfl fun x hx => ?_
                rw [hzero x (Finset.mem_filter.mp hx).2]; norm_num
          _ ≤ ∑ x : Fin M, |hΘ x - 1| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Unseen)
                  fun x _ _ => abs_nonneg _
      have hdiv := div_le_div_of_nonneg_right hsum_ge (le_of_lt hMpos)
      have hl : ((M : ℝ) - (N : ℝ)) / (M : ℝ) = 1 - (N : ℝ) / (M : ℝ) := by
        field_simp [ne_of_gt hMpos]
      linarith
    -- Compute `yᵀ (J_N + I_N)⁻¹ y / N = 1 / (N + 1)` using `(J_N + I_N) y = (N + 1) y`!
    have hK_psd : IsSymmPSD K := by
      refine ⟨by ext i j; simp [K, allOnesMat], fun v => ?_⟩
      have h : v ⬝ᵥ K.mulVec v = (∑ i : Fin N, v i) ^ 2 := by
        simp only [K, dotProduct, Matrix.mulVec, allOnesMat, Matrix.of_apply, one_mul, sq,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h]; exact sq_nonneg _
    have hKI_pd : IsSymmPD (K + (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      (symmPD_inv_l2_bound (K + 1) zero_lt_one
        (by simp [Matrix.IsSymm, Matrix.transpose_add, hK_psd.1.eq]) fun u => by
        simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
        linarith [hK_psd.2 u]).1
    have ⟨_, _, hL, _⟩ := symmPD_inv _ hKI_pd
    have hKI_y : (K + (1 : Matrix (Fin N) (Fin N) ℝ)).mulVec ((1 / ((N : ℝ) + 1)) • y) = y := by
      have hN1 : (N : ℝ) + 1 ≠ 0 := by linarith
      rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec]
      ext i
      simp only [K, y, allOnesMat, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hN1]
    have hinv_y : (K + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y = (1 / ((N : ℝ) + 1)) • y := by
      calc
        (K + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y
          = (K + 1)⁻¹.mulVec ((K + 1).mulVec ((1 / ((N : ℝ) + 1)) • y)) := by rw [hKI_y]
        _ = ((K + 1)⁻¹ * (K + 1)).mulVec ((1 / ((N : ℝ) + 1)) • y) :=
            Matrix.mulVec_mulVec _ _ _
        _ = (1 / ((N : ℝ) + 1)) • y := by rw [hL, Matrix.one_mulVec]
    have hrkhs : (y ⬝ᵥ (K + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹.mulVec y) / (N : ℝ) =
        1 / ((N : ℝ) + 1) := by
      have hN1 : (N : ℝ) + 1 ≠ 0 := by linarith
      rw [hinv_y, dotProduct_smul, smul_eq_mul]
      have hyy : y ⬝ᵥ y = (N : ℝ) := by simp [y, dotProduct]
      rw [hyy]
      field_simp [ne_of_gt hNpos, hN1]
    exact ⟨hgram, hzero, herr, hrkhs⟩
  · -- Part 2: Constant-order `1/12` prediction shift at boundary of Eq. (5)
    intro N hN K KHat y
    have hEq5 : LoewnerLE K (KHat + (1 / 2 : ℝ) • 1) := fun v => by
      have : KHat + (1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) = K := by
        simp only [KHat, K]; abel
      rw [this]
    have hK_add : K + (1 : Matrix (Fin N) (Fin N) ℝ) = (2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j; simp only [K, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hKH_add : KHat + (1 : Matrix (Fin N) (Fin N) ℝ) = (3 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      ext i j; simp only [KHat, K, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hK_inv : (K + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [hK_add]
      have hdet : IsUnit ((2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)).det := by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact isUnit_iff_ne_zero.mpr (pow_ne_zero N (by norm_num))
      have hmul : ((2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) * ((1 / 2 : ℝ) • 1) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]; norm_num
      calc
        ((2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
          = ((2 : ℝ) • 1)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((2 : ℝ) • 1)⁻¹ * (((2 : ℝ) • 1) * ((1 / 2 : ℝ) • 1)) := by rw [hmul]
        _ = (((2 : ℝ) • 1)⁻¹ * ((2 : ℝ) • 1)) * ((1 / 2 : ℝ) • 1) := (Matrix.mul_assoc _ _ _).symm
        _ = (1 / 2 : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    have hKH_inv : (KHat + (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ = (2 / 3 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [hKH_add]
      have hdet : IsUnit ((3 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)).det := by
        rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
        exact isUnit_iff_ne_zero.mpr (pow_ne_zero N (by norm_num))
      have hmul : ((3 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) * ((2 / 3 : ℝ) • 1) = 1 := by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one]; norm_num
      calc
        ((3 / 2 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹
          = ((3 / 2 : ℝ) • 1)⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = ((3 / 2 : ℝ) • 1)⁻¹ * (((3 / 2 : ℝ) • 1) * ((2 / 3 : ℝ) • 1)) := by rw [hmul]
        _ = (((3 / 2 : ℝ) • 1)⁻¹ * ((3 / 2 : ℝ) • 1)) * ((2 / 3 : ℝ) • 1) := (Matrix.mul_assoc _ _ _).symm
        _ = (2 / 3 : ℝ) • 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
    refine ⟨hEq5, fun i => ?_⟩
    rw [hKH_inv, hK_inv]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, y]
    norm_num

end QatlibQuantumMachineLearning.Papers.NoisyQKern22
