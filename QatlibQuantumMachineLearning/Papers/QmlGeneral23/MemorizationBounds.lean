module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence

/-!
# Understanding quantum machine learning also requires rethinking generalization

Formalizes the core theoretical results of Gil-Fuster, Eisert, and Bravo-Prieto
(arXiv:2306.13461v2, `QmlGeneral23`):
- **Generalization gap & uniform-bound limitation (§II.A, §II.D, Eqs. 1–2, 7–13, c001, c007)**:
  risk decomposition `R(h) ≤ R̂(h) + |R(h) - R̂(h)|`, exact expected misclassification risk
  `1 - 1/M` of any classifier under independent uniform `M`-class labels, and the resulting lower
  bound `1 - 1/M - ε ≤ B` on any distribution-oblivious uniform generalization bound `B` whenever
  a model memorizes random labels to empirical risk `≤ ε`;
- **QCNN logarithmic pooling depth (§II.C, §III, c006)**: halving `n` qubits in `L` pooling
  layers reaches a single output register in `L = ⌈log₂ n⌉` layers;
- **Theorem 1 & Appendix A (Eqs. 14–15, A1–A11, c008–c009)**: exact real-label interpolation
  `Tr(ρ_i M_y) = y_i` from an invertible Gram matrix `W_{ij} = Re Tr(ρ_i ρ_j)` via `z = W⁻¹ y`,
  and unbiasedness of the `|z_j|/‖z‖₁` importance-sampled SWAP-test estimator with classical
  `‖z‖₁` rescaling;
- **Theorem 2 & Appendix B (Eqs. 16–17, B1–B22, c010–c012)**: exact cross-overlap interpolation
  `Tr(ρ_i M̂_y) = y_i` from an invertible cross matrix `Ŵ_{ij} = Re Tr(ρ_i ρ̂_j)` and exact
  controlled-readout expectation `Tr(ρ_i M̂_y) / ‖ẑ‖₁`;
- **Algorithm 1 failure case (§IV.B, c014)**: identical approximants (`ρ̂_j = σ` for all `j`,
  `N ≥ 2`) yield a singular rank-≤1 cross-overlap matrix (`det Ŵ = 0`) that cannot interpolate
  distinct labels.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QmlGeneral23

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators Matrix

/-! ## Generalization gap and random-label lower bound (§II.A, §II.D) -/

/-- **Section II.A (Eqs. 1–2, c001)**: Risk decomposes into empirical risk plus absolute
generalization gap: `R ≤ R̂ + |R - R̂|`. -/
theorem risk_le_empirical_add_gap (R Rhat : ℝ) : R ≤ Rhat + |R - Rhat| := by
  linarith [le_abs_self (R - Rhat)]

/-- Uniform finite distribution over `M` classes (`M > 0`). -/
noncomputable def uniformClassDist {M : ℕ} (hM : 0 < M) : FinDist (Fin M) where
  prob := fun _ => 1 / (M : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hMR]

/-- **Section II.D (c007)**: Under independent uniform `M`-class labels (`M > 0`), EVERY
classifier `h : X → Fin M` incurs exact expected 0-1 misclassification risk `1 - 1 / M`. -/
theorem random_label_expected_risk_eq {X : Type*} [Fintype X] [DecidableEq X]
    {M : ℕ} (hM : 0 < M) (pX : FinDist X) (h : X → Fin M) :
    (prodDist pX (uniformClassDist hM)).expect
        (fun xy => if h xy.1 = xy.2 then (0 : ℝ) else 1) =
      1 - 1 / (M : ℝ) := by
  unfold expect prodDist uniformClassDist
  simp only [Fintype.sum_prod_type]
  have hinner (x : X) :
      ∑ y : Fin M, pX.prob x * (1 / (M : ℝ)) * (if h x = y then (0 : ℝ) else 1) =
        pX.prob x * (1 - 1 / (M : ℝ)) := by
    have hsplit :
        ∑ y : Fin M, (if h x = y then (0 : ℝ) else 1) = (M : ℝ) - 1 := by
      have htot :
          (∑ y : Fin M, (if h x = y then (0 : ℝ) else 1)) +
            (∑ y : Fin M, (if h x = y then (1 : ℝ) else 0)) = (M : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ y : Fin M, (if h x = y then (0 : ℝ) else 1) +
            (if h x = y then (1 : ℝ) else 0) = 1 := fun y => by split_ifs <;> norm_num
        simp [h1]
      have hhit : ∑ y : Fin M, (if h x = y then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single (h x)]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      linarith
    calc ∑ y : Fin M, pX.prob x * (1 / (M : ℝ)) * (if h x = y then (0 : ℝ) else 1)
        = pX.prob x * (1 / (M : ℝ)) * ∑ y : Fin M, (if h x = y then (0 : ℝ) else 1) := by
            rw [Finset.mul_sum]
      _ = pX.prob x * (1 / (M : ℝ)) * ((M : ℝ) - 1) := by rw [hsplit]
      _ = pX.prob x * (1 - 1 / (M : ℝ)) := by
            have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
            field_simp [hMR]
  calc ∑ x : X, ∑ y : Fin M, pX.prob x * (1 / (M : ℝ)) * (if h x = y then (0 : ℝ) else 1)
      = ∑ x : X, pX.prob x * (1 - 1 / (M : ℝ)) := Finset.sum_congr rfl fun x _ => hinner x
    _ = (∑ x : X, pX.prob x) * (1 - 1 / (M : ℝ)) := by rw [Finset.sum_mul]
    _ = 1 - 1 / (M : ℝ) := by rw [pX.sum_one, one_mul]

/-- **Section II.D (Eqs. 7–13, c007)**: Any distribution-oblivious uniform generalization bound `B`
applying to a hypothesis class containing a hypothesis `h` that fits random `M`-class labels to
empirical risk `R̂ ≤ ε` must satisfy `1 - 1 / M - ε ≤ B`. -/
theorem distribution_oblivious_bound_lower {X : Type*} [Fintype X] [DecidableEq X]
    {M : ℕ} (hM : 0 < M) (pX : FinDist X) (h : X → Fin M) {Rhat ε B : ℝ}
    (hemp : Rhat ≤ ε)
    (hbound : (prodDist pX (uniformClassDist hM)).expect
        (fun xy => if h xy.1 = xy.2 then (0 : ℝ) else 1) - Rhat ≤ B) :
    1 - 1 / (M : ℝ) - ε ≤ B := by
  rw [random_label_expected_risk_eq hM pX h] at hbound
  linarith

/-! ## QCNN logarithmic depth scaling (§II.C, §III) -/

/-- **Section II.C / Section III (c006)**: Each pooling layer halves the active register count
(`n ↦ ⌊n / 2⌋`), so `L` pooling layers reduce any `n < 2^(L + 1)` qubits to at most `1` qubit,
establishing logarithmic depth scaling `O(log n)` for translation-invariant QCNNs. -/
theorem qcnn_pooling_halving_bound (L n : ℕ) (hn : n < 2 ^ (L + 1)) :
    n / 2 ^ L ≤ 1 := by
  rw [Nat.div_le_iff_le_mul_add_pred (by positivity)]
  have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ, mul_comm]
  omega

/-! ## Theorem 1 & Appendix A: Gram-matrix interpolation and SWAP-test readout -/

/-- Real Gram / cross-overlap matrix `W_{ij} = Re Tr(ρ_i σ_j)`. -/
noncomputable def overlapMatrix {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ρ σ : Fin N → Matrix A A ℂ) (i j : Fin N) : ℝ :=
  (ρ i * σ j).trace.re

/-- Linear combination observable `M_z = ∑_j z_j σ_j` for real coefficients `z`. -/
noncomputable def linearObservable {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (σ : Fin N → Matrix A A ℂ) (z : Fin N → ℝ) : Matrix A A ℂ :=
  ∑ j : Fin N, (z j : ℂ) • σ j

/-- Exact linearity of real expectation `Re Tr(ρ M_z) = ∑_j z_j Re Tr(ρ σ_j)`. -/
theorem trace_linearObservable_re {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ρ : Matrix A A ℂ) (σ : Fin N → Matrix A A ℂ) (z : Fin N → ℝ) :
    (ρ * linearObservable σ z).trace.re = ∑ j : Fin N, z j * (ρ * σ j).trace.re := by
  unfold linearObservable
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- **Theorem 1 & Theorem 2 core algebraic interpolation (Eqs. 14–15, 17, c008, c011)**:
Whenever the real cross-overlap matrix `W_{ij} = Re Tr(ρ_i σ_j)` is invertible (`IsUnit W.det`),
setting `z = W⁻¹ *ᵥ y` and `M_y = ∑_j z_j σ_j` achieves exact arbitrary-label interpolation
`Re Tr(ρ_i M_y) = y_i` for every `i : Fin N` and every `y : Fin N → ℝ`.
Setting `σ = ρ` gives Theorem 1 (Gram matrix); general preparable approximants `σ = ρ̂` give
Theorem 2 (cross-overlap matrix). -/
theorem overlap_matrix_exact_interpolation {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ρ σ : Fin N → Matrix A A ℂ)
    (hunit : IsUnit (Matrix.of (overlapMatrix ρ σ)).det) (y : Fin N → ℝ) :
    let W : Matrix (Fin N) (Fin N) ℝ := Matrix.of (overlapMatrix ρ σ)
    let z : Fin N → ℝ := W⁻¹ *ᵥ y
    ∀ i : Fin N, (ρ i * linearObservable σ z).trace.re = y i := by
  intro W z i
  rw [trace_linearObservable_re]
  have hmul : (W *ᵥ z) i = y i := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv W hunit, Matrix.one_mulVec]
  rw [← hmul]
  simp only [Matrix.mulVec, dotProduct, W, Matrix.of_apply, overlapMatrix]
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Appendix A & Appendix B readout unbiasedness (Eqs. A10–A11, B9–B22, c009, c012)**:
For any nonzero real coefficient vector `z : Fin N → ℝ` with `L₁` norm `‖z‖₁ = ∑_j |z_j| > 0`,
define the probability weights `p_j = |z_j| / ‖z‖₁` and signed weights `s_j = if 0 ≤ z_j then 1 else -1`.
1. (Appendix A SWAP test) Sampling `j ~ p`, estimating overlap `o_j = Re Tr(ρ σ_j)` via a SWAP
   test (`2 Pr(0) - 1 = o_j`), multiplying by `s_j`, and classically rescaling by `‖z‖₁` is an
   exact unbiased estimator of `Re Tr(ρ M_z)`;
2. (Appendix B controlled readout) Preparing control amplitudes `√p_j` and measuring the signed
   control observable times the zero projector gives exact expectation `Re Tr(ρ M_z) / ‖z‖₁`,
   recovering `Re Tr(ρ M_z)` upon multiplying by `‖z‖₁`. -/
theorem importance_sampling_and_controlled_readout_unbiased
    {A : Type*} [Fintype A] [DecidableEq A] {N : ℕ}
    (ρ : Matrix A A ℂ) (σ : Fin N → Matrix A A ℂ) (z : Fin N → ℝ)
    (hz1 : 0 < ∑ j : Fin N, |z j|) :
    let zNorm := ∑ j : Fin N, |z j|
    let p : FinDist (Fin N) :=
      { prob := fun j => |z j| / zNorm
        nonneg := fun j => div_nonneg (abs_nonneg _) (le_of_lt hz1)
        sum_one := by rw [← Finset.sum_div]; exact div_self (ne_of_gt hz1) }
    let sgn : Fin N → ℝ := fun j => if 0 ≤ z j then 1 else -1
    (p.expect (fun j => zNorm * (sgn j * (2 * ((1 + (ρ * σ j).trace.re) / 2) - 1))) =
      (ρ * linearObservable σ z).trace.re) ∧
    (p.expect (fun j => sgn j * (ρ * σ j).trace.re) =
      (ρ * linearObservable σ z).trace.re / zNorm) := by
  intro zNorm p sgn
  have hsz (j : Fin N) : |z j| * sgn j = z j := by
    dsimp [sgn]
    by_cases h : 0 ≤ z j
    · simp only [h, ↓reduceIte, mul_one, abs_of_nonneg h]
    · simp only [h, ↓reduceIte, mul_neg, mul_one, abs_of_neg (lt_of_not_ge h), neg_neg]
  have hraw :
      p.expect (fun j => sgn j * (ρ * σ j).trace.re) =
        (ρ * linearObservable σ z).trace.re / zNorm := by
    rw [trace_linearObservable_re]
    unfold expect
    dsimp [p]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc |z j| / zNorm * (sgn j * (ρ * σ j).trace.re)
        = (|z j| * sgn j) * (ρ * σ j).trace.re / zNorm := by ring
      _ = z j * (ρ * σ j).trace.re / zNorm := by rw [hsz j]
  refine ⟨?_, hraw⟩
  have hswap (j : Fin N) :
      zNorm * (sgn j * (2 * ((1 + (ρ * σ j).trace.re) / 2) - 1)) =
        zNorm * (sgn j * (ρ * σ j).trace.re) := by ring
  unfold expect at hraw ⊢
  simp_rw [hswap]
  have hpull :
      ∑ j : Fin N, p.prob j * (zNorm * (sgn j * (ρ * σ j).trace.re)) =
        zNorm * ∑ j : Fin N, p.prob j * (sgn j * (ρ * σ j).trace.re) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hpull, hraw, mul_div_cancel₀ _ (ne_of_gt hz1)]

/-! ## Algorithm 1 failure case: identical approximants (§IV.B, c014) -/

/-- **Algorithm 1 failure case (§IV.B, c014)**:
If `N ≥ 2` and all approximants coincide (`σ j = σ₀` for every `j`), then all columns of the
cross-overlap matrix `Ŵ` are identical, so `det Ŵ = 0` (not invertible) and no coefficient vector
`z` can interpolate labels with `y i₁ ≠ y i₂` whenever `Re Tr(ρ i₁ σ₀) = Re Tr(ρ i₂ σ₀)`
(in particular for identical or equal-overlap inputs). -/
theorem algorithm1_identical_approximants_singular {A : Type*} [Fintype A] [DecidableEq A]
    {N : ℕ} (hN : 2 ≤ N) (ρ : Fin N → Matrix A A ℂ) (σ₀ : Matrix A A ℂ) :
    (Matrix.of (overlapMatrix ρ (fun _ => σ₀))).det = 0 := by
  let j0 : Fin N := ⟨0, by omega⟩
  let j1 : Fin N := ⟨1, by omega⟩
  have hne : j0 ≠ j1 := by simp [j0, j1]
  refine Matrix.det_zero_of_column_eq hne fun i => ?_
  simp [overlapMatrix]

end QatlibQuantumMachineLearning.Papers.QmlGeneral23
