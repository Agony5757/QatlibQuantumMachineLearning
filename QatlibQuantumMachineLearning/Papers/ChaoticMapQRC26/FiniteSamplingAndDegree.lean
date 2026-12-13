module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Quantum Reservoir Computing for Predicting and Characterizing Chaotic Maps (`ChaoticMapQRC26`):
# Finite-Sampling RMS Error Propagation, Chebyshev vs. Deterministic Bounds, Confirmed Page-9 Errata, and Iterated Map Degree

Formalization of the mathematical and sampling-resource results of:
* Qingyu Li, Chiranjib Mukhopadhyay, Ludovico Minati, and Abolfazl Bayat,
  "Quantum reservoir computing for predicting and characterizing chaotic maps",
  arXiv:2509.12071v2 (2026).

Covers:
* **Section VII.C, Eqs. (6)–(10) & p. 9 (Finite-sampling RMS feature & readout error)**:
  - For `M ≥ 1` i.i.d. `±1`-valued Pauli-`X` shots with `Pr(+1) = p ∈ [0, 1]` and mean `μ = 2p - 1`,
    the sample mean `X̄ = (1/M) ∑_k X_k` is unbiased (`E[X̄] = μ`) with exact MSE
    `E[(X̄ - μ)²] = (1 - μ²) / M ≤ 1 / M` (Eq. (6)).
  - For `d = n_I + n_H` readout qubits with expectations `μ : Fin d → ℝ` (`|μ i| ≤ 1`), the vector
    of per-qubit standard errors `m_Δ i = √((1 - (μ i)²) / M)` satisfies
    `∑_i (m_Δ i)² = ∑_i (1 - (μ i)²) / M ≤ d / M`, hence `‖m_Δ‖₂ ≤ √(d / M)`.
  - Propagating through a trained linear readout `W` (Eqs. (7)–(10), via Cauchy–Schwarz / operator
    2-norm bound `‖W v‖₂ ≤ C_W ‖v‖₂`), the RMS readout error satisfies
    `√(E[‖W (m_sam - m)‖₂²]) ≤ C_W √(∑_i (1 - (μ i)²) / M) ≤ C_W √(d / M)`, which is `≤ ε`
    whenever `M ≥ d * C_W² / ε²`.
  - **RMS vs. deterministic / high-probability boundary**: for any `M ≥ 1` and `p ∈ (0, 1)`, the
    all-`+1` shot sequence occurs with positive probability `p^M > 0` and has deterministic error
    `2(1 - p)` independent of `M`; by Chebyshev's inequality over the finite product law,
    `Pr(|X̄ - μ| ≥ t) ≤ ((1 - μ²) / M) / t² ≤ 1 / (M t²)`, so ensuring failure probability `≤ δ`
    at tolerance `ε` requires the extra `1/δ` factor (`M ≥ d C_W² / (δ ε²)` by Chebyshev).
* **Confirmed Errata `e001` & `e002` (Section VII.C, p. 9)**:
  - **`e001`**: p. 9 prints `‖m_Δ‖₂ = √(∑_i (1 - ⟨X_i⟩) / M) ≤ √((n_I + n_H)/M)`, omitting the
    square on `⟨X_i⟩²`. At `d = 1`, `⟨X₁⟩ = -1` (an exact `|-⟩` eigenstate with zero variance), the
    true MSE is `(1 - (-1)²)/M = 0`, whereas the printed formula gives `(1 - (-1))/M = 2/M > 1/M`,
    simultaneously predicting nonzero noise on a deterministic eigenstate and violating the
    immediately stated bound `≤ √((n_I + n_H)/M)`.
  - **`e002`**: p. 9 prints `(n_I + n_H) ‖W‖₂ / ε² ≤ M`, omitting the square on `‖W‖₂²` when
    squaring Eq. (10). At `d = 1`, `‖W‖₂ = 10`, `ε = 1`, `M = 10` satisfies the printed inequality
    `1 * 10 / 1² ≤ 10`, yet `‖W‖₂ √(d / M) = 10 / √10 = √10 > 1 = ε` (the true threshold is
    `M ≥ 100`).
* **Section VI.A, p. 5 (Iterated polynomial map degree `μ^k` and 2-step logistic expansion)**:
  - For any real polynomial `P : Polynomial ℝ` of degree `μ = P.natDegree ≥ 1`, the `k`-fold
    composition `P^[k]` has exact degree `μ^k` (by induction on `k`).
  - For the logistic map `P_r(x) = r x (1 - x)` (`r ≠ 0`), `P_r` has degree `2`, `P_r^[k]` has
    degree `2^k`, and the 2-step iterate equals `-r³ x⁴ + 2 r³ x³ - r²(1 + r) x² + r² x`
    (matching p. 5 verbatim). The Section VI.A claim `n*_rep = μ_max` is an empirical hypothesis,
    not a proven qubit lower bound.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ChaoticMapQRC26

open scoped BigOperators Matrix
open Polynomial

/-! ## Section 1: Finite-shot Pauli-`X` model, vector readout error, and iterated polynomials -/

/-- Outcome value `+1` (`true`) or `-1` (`false`) of a single Pauli-`X` measurement. -/
def pauliOutcome (b : Bool) : ℝ := if b then 1 else -1

/-- Single-shot Bernoulli probability on `Bool` with `Pr(true) = p`, `Pr(false) = 1 - p`. -/
def shotProb (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Product-distribution expectation over `M` i.i.d. Pauli-`X` shots. -/
def shotExpect {M : ℕ} (p : ℝ) (h : (Fin M → Bool) → ℝ) : ℝ :=
  ∑ s : Fin M → Bool, (∏ k : Fin M, shotProb p (s k)) * h s

/-- Sample mean `⟨X⟩_sam = (1/M) ∑_k X_k` from `M` shots. -/
noncomputable def shotMean {M : ℕ} (s : Fin M → Bool) : ℝ :=
  (1 / (M : ℝ)) * ∑ k : Fin M, pauliOutcome (s k)

/-- Standard error `Δ(X) = √((1 - μ²) / M)` of `M` independent Pauli-`X` shots (Eq. (6)). -/
noncomputable def stdErr (M : ℕ) (μ : ℝ) : ℝ := Real.sqrt ((1 - μ ^ 2) / (M : ℝ))

/-- Exact Euclidean 2-norm `‖v‖₂ = √(∑_i (v i)²)` on `Fin d → ℝ`. -/
noncomputable def vecNorm2 {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (∑ i : Fin d, (v i) ^ 2)

/-- `k`-fold polynomial composition `P^[k]` starting from `Polynomial.X`. -/
noncomputable def polyIterate (P : Polynomial ℝ) : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | k + 1 => P.comp (polyIterate P k)

/-- Logistic map polynomial `P_r(x) = r x (1 - x) = -r x² + r x` (Eq. (1), p. 2). -/
noncomputable def logisticPoly (r : ℝ) : Polynomial ℝ :=
  Polynomial.C r * Polynomial.X * (1 - Polynomial.X)

/-! ## Internal helpers for `M` i.i.d. Bernoulli `±1` shots -/

private lemma shotProb_sum (p : ℝ) : (∑ b : Bool, shotProb p b) = 1 := by
  simp [shotProb]

private lemma shotProb_mean (p : ℝ) :
    (∑ b : Bool, shotProb p b * pauliOutcome b) = 2 * p - 1 := by
  simp [shotProb, pauliOutcome]; ring

private lemma shotProb_sq_mean (p : ℝ) :
    (∑ b : Bool, shotProb p b * (pauliOutcome b) ^ 2) = 1 := by
  simp [shotProb, pauliOutcome]

private lemma shotExpect_coord {M : ℕ} (p : ℝ) (f : Bool → ℝ) (i : Fin M) :
    shotExpect p (fun s => f (s i)) = ∑ x : Bool, shotProb p x * f x := by
  let g : Fin M → Bool → ℝ := fun k y => if k = i then shotProb p y * f y else shotProb p y
  have hg : (∏ k : Fin M, ∑ x : Bool, g k x) = ∑ x : Bool, shotProb p x * f x := by
    rw [← Finset.mul_prod_erase Finset.univ (fun k => ∑ x : Bool, g k x) (Finset.mem_univ i)]
    have hrest : (∏ k ∈ Finset.univ.erase i, ∑ x : Bool, g k x) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [g, (Finset.mem_erase.mp hk).1, ↓reduceIte]
      exact shotProb_sum p
    rw [hrest, mul_one]
    simp only [g, ↓reduceIte]
  unfold shotExpect
  have hfact : ∀ s : Fin M → Bool,
      (∏ k : Fin M, shotProb p (s k)) * f (s i) = ∏ k : Fin M, g k (s k) := by
    intro s
    have hi : i ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ i
    rw [← Finset.mul_prod_erase Finset.univ (fun k => shotProb p (s k)) hi]
    symm
    rw [← Finset.mul_prod_erase Finset.univ (fun k => g k (s k)) hi]
    simp only [g, ↓reduceIte]
    have hrest : (∏ k ∈ Finset.univ.erase i, g k (s k)) = ∏ k ∈ Finset.univ.erase i, shotProb p (s k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [g, (Finset.mem_erase.mp hk).1]
    rw [hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum, hg]

private lemma shotExpect_coord_pair {M : ℕ} (p : ℝ) (f : Bool → ℝ) (i j : Fin M) (hij : i ≠ j) :
    shotExpect p (fun s => f (s i) * f (s j)) =
      (∑ x : Bool, shotProb p x * f x) * (∑ x : Bool, shotProb p x * f x) := by
  let g : Fin M → Bool → ℝ := fun k y => if k = i ∨ k = j then shotProb p y * f y else shotProb p y
  have hg : (∏ k : Fin M, ∑ x : Bool, g k x) =
      (∑ x : Bool, shotProb p x * f x) * (∑ x : Bool, shotProb p x * f x) := by
    have hi : i ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hi, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, ∑ x : Bool, g k x) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      simp only [g, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1,
        or_self, ↓reduceIte]
      exact shotProb_sum p
    rw [hrest, mul_one]
    simp only [g, true_or, or_true, ↓reduceIte]
  unfold shotExpect
  have hfact : ∀ s : Fin M → Bool,
      (∏ k : Fin M, shotProb p (s k)) * (f (s i) * f (s j)) = ∏ k : Fin M, g k (s k) := by
    intro s
    have hi : i ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ i
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ (fun k => shotProb p (s k)) hi,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => shotProb p (s k)) hj]
    symm
    rw [← Finset.mul_prod_erase Finset.univ (fun k => g k (s k)) hi,
      ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => g k (s k)) hj]
    simp only [g, true_or, or_true, ↓reduceIte]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, g k (s k)) =
        ∏ k ∈ (Finset.univ.erase i).erase j, shotProb p (s k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [g, (Finset.mem_erase.mp hk).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1]
    rw [hrest]
    ring
  simp_rw [hfact]
  rw [← Fintype.prod_sum, hg]

/-! ## Theorem 1: Single-observable finite-shot MSE, Chebyshev tail, and non-deterministic witness (Eq. (6)) -/

/-- **Section VII.C Eq. (6) (p. 8): Exact finite-shot Pauli-`X` MSE, Chebyshev tail, and RMS vs. deterministic gap.**
For `M ≥ 1` i.i.d. Pauli-`X` shots with `Pr(+1) = p ∈ [0, 1]` and mean `μ = 2p - 1`:
(i) Unbiasedness: `E[X̄] = μ`;
(ii) Exact MSE: `E[(X̄ - μ)²] = (1 - μ²) / M ≤ 1 / M` (matching `Δ(X) = √((1 - μ²)/M)`);
(iii) Chebyshev tail: for every `t > 0`, the total probability of shot sequences with `|X̄(s) - μ| ≥ t`
      is at most `((1 - μ²) / M) / t² ≤ 1 / (M t²)`;
(iv) Non-deterministic boundary: whenever `0 < p < 1`, the all-`+1` realization `s* = fun _ => true`
     occurs with strictly positive probability `p^M > 0` and has error `|X̄(s*) - μ| = 2(1 - p) > 0`
     independent of `M`, showing that Eq. (6)'s `O(1/√M)` is an RMS/statistical bound rather than a
     deterministic worst-case guarantee. -/
theorem eq6_single_qubit_shot_mse_chebyshev_and_nondeterminism
    (M : ℕ) (hM : 0 < M) (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t) :
    let μ := 2 * p - 1
    shotExpect p (shotMean (M := M)) = μ ∧
    shotExpect p (fun s => (shotMean (M := M) s - μ) ^ 2) = (1 - μ ^ 2) / (M : ℝ) ∧
    (1 - μ ^ 2) / (M : ℝ) ≤ 1 / (M : ℝ) ∧
    (∑ s ∈ (Finset.univ : Finset (Fin M → Bool)).filter (fun s => t ≤ |shotMean s - μ|),
      ∏ k : Fin M, shotProb p (s k)) ≤ ((1 - μ ^ 2) / (M : ℝ)) / t ^ 2 ∧
    (0 < p → p < 1 →
      0 < (∏ k : Fin M, shotProb p ((fun _ : Fin M => true) k)) ∧
      |shotMean (fun _ : Fin M => true) - μ| = 2 * (1 - p)) := by
  dsimp only
  set μ := 2 * p - 1
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmean : shotExpect p (shotMean (M := M)) = μ := by
    unfold shotExpect shotMean
    have hmul : ∀ s : Fin M → Bool,
        (∏ k : Fin M, shotProb p (s k)) * ((1 / (M : ℝ)) * ∑ k : Fin M, pauliOutcome (s k)) =
          (1 / (M : ℝ)) * ∑ k : Fin M, (∏ j : Fin M, shotProb p (s j)) * pauliOutcome (s k) := by
      intro s
      rw [← mul_assoc, mul_comm _ (1 / (M : ℝ)), mul_assoc, Finset.mul_sum]
    simp_rw [hmul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hcoord : ∀ k : Fin M,
        (∑ s : Fin M → Bool, (∏ j : Fin M, shotProb p (s j)) * pauliOutcome (s k)) = μ := by
      intro k
      have := shotExpect_coord (M := M) p pauliOutcome k
      unfold shotExpect at this
      rw [this, shotProb_mean]
    simp_rw [hcoord]
    simp [hMR]
  have hcent : (∑ b : Bool, shotProb p b * (pauliOutcome b - μ)) = 0 := by
    simp [shotProb, pauliOutcome, μ]; ring
  have hvar1 : (∑ b : Bool, shotProb p b * (pauliOutcome b - μ) ^ 2) = 1 - μ ^ 2 := by
    simp [shotProb, pauliOutcome, μ]; ring
  have hmse : shotExpect p (fun s => (shotMean (M := M) s - μ) ^ 2) = (1 - μ ^ 2) / (M : ℝ) := by
    have hdiff : ∀ s : Fin M → Bool,
        shotMean (M := M) s - μ = (1 / (M : ℝ)) * ∑ k : Fin M, (pauliOutcome (s k) - μ) := by
      intro s
      unfold shotMean
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hMR]
    simp_rw [hdiff]
    unfold shotExpect
    have hsq : ∀ s : Fin M → Bool,
        (∏ k : Fin M, shotProb p (s k)) *
          ((1 / (M : ℝ)) * ∑ k : Fin M, (pauliOutcome (s k) - μ)) ^ 2 =
        (1 / (M : ℝ) ^ 2) * ∑ i : Fin M, ∑ j : Fin M,
          (∏ k : Fin M, shotProb p (s k)) * ((pauliOutcome (s i) - μ) * (pauliOutcome (s j) - μ)) := by
      intro s
      have h1 : (∑ k : Fin M, (pauliOutcome (s k) - μ)) ^ 2 =
          ∑ i : Fin M, ∑ j : Fin M, (pauliOutcome (s i) - μ) * (pauliOutcome (s j) - μ) := by
        rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [mul_pow, one_div_pow, h1, ← mul_assoc, mul_comm _ (1 / (M : ℝ) ^ 2), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    simp_rw [hsq]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i : Fin M,
        (∑ s : Fin M → Bool, ∑ j : Fin M,
          (∏ k : Fin M, shotProb p (s k)) * ((pauliOutcome (s i) - μ) * (pauliOutcome (s j) - μ))) =
        1 - μ ^ 2 := by
      intro i
      rw [Finset.sum_comm, Finset.sum_eq_single i]
      · have := shotExpect_coord (M := M) p (fun b => (pauliOutcome b - μ) ^ 2) i
        unfold shotExpect at this
        rw [hvar1] at this
        simpa only [sq] using this
      · intro j _ hji
        have := shotExpect_coord_pair (M := M) p (fun b => pauliOutcome b - μ) i j hji.symm
        unfold shotExpect at this
        rw [this, hcent, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMR]
  have hle : (1 - μ ^ 2) / (M : ℝ) ≤ 1 / (M : ℝ) := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hMpos)
    nlinarith [sq_nonneg μ]
  refine ⟨hmean, hmse, hle, ?_, ?_⟩
  · -- Chebyshev inequality via finite sum monotonicity
    have hprob_nn : ∀ s : Fin M → Bool, 0 ≤ ∏ k : Fin M, shotProb p (s k) := by
      intro s
      refine Finset.prod_nonneg fun k _ => ?_
      unfold shotProb; split_ifs <;> linarith
    have hmarkov :
        t ^ 2 * (∑ s ∈ (Finset.univ : Finset (Fin M → Bool)).filter (fun s => t ≤ |shotMean s - μ|),
          ∏ k : Fin M, shotProb p (s k)) ≤
        shotExpect p (fun s => (shotMean (M := M) s - μ) ^ 2) := by
      rw [Finset.mul_sum]
      unfold shotExpect
      calc ∑ s ∈ Finset.univ.filter (fun s => t ≤ |shotMean s - μ|),
              t ^ 2 * ∏ k : Fin M, shotProb p (s k)
          ≤ ∑ s ∈ Finset.univ.filter (fun s => t ≤ |shotMean s - μ|),
              (∏ k : Fin M, shotProb p (s k)) * (shotMean s - μ) ^ 2 := by
              refine Finset.sum_le_sum fun s hs => ?_
              have hge : t ≤ |shotMean s - μ| := (Finset.mem_filter.mp hs).2
              have hsq : t ^ 2 ≤ (shotMean s - μ) ^ 2 := by
                rw [← sq_abs (shotMean s - μ)]
                nlinarith [abs_nonneg (shotMean s - μ)]
              nlinarith [hprob_nn s]
        _ ≤ ∑ s : Fin M → Bool, (∏ k : Fin M, shotProb p (s k)) * (shotMean s - μ) ^ 2 := by
              refine Finset.sum_le_univ_sum_of_nonneg fun s => ?_
              exact mul_nonneg (hprob_nn s) (sq_nonneg _)
    rw [hmse] at hmarkov
    rw [le_div_iff₀ (sq_pos_of_pos ht)]
    linarith
  · intro hp_pos hp_lt1
    constructor
    · simp only [shotProb, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_pos hp_pos M
    · have hsm : shotMean (fun _ : Fin M => true) = 1 := by
        unfold shotMean
        simp [pauliOutcome, hMR]
      rw [hsm]
      have hpos : 0 ≤ 1 - μ := by dsimp only [μ]; linarith
      rw [abs_of_nonneg hpos]
      dsimp only [μ]; ring

/-! ## Theorem 2: Multi-qubit readout error propagation and shot requirement (Eqs. (7)–(10), p. 9) -/

/-- **Section VII.C Eqs. (7)–(10) & p. 9: Vector feature error, Cauchy–Schwarz propagation, and shot bound.**
For `d = n_I + n_H` readout qubits with Pauli-`X` expectations `μ : Fin d → ℝ` (`|μ i| ≤ 1`),
`M ≥ 1` shots per observable, readout matrix `W : Matrix (Fin r) (Fin d) ℝ` with operator 2-norm
bound `C_W ≥ 0` (`∀ v, vecNorm2 (W *ᵥ v) ≤ C_W * vecNorm2 v`), and scalar readout `w : Fin d → ℝ`:
(i) Exact ℓ₂ norm of the standard-error vector `m_Δ i = √((1 - (μ i)²) / M)`:
    `vecNorm2 m_Δ = √(∑_i (1 - (μ i)²) / M) ≤ √(d / M)`;
(ii) Scalar Cauchy–Schwarz (Eq. (10)): `|∑_i w i * v i| ≤ vecNorm2 w * vecNorm2 v`;
(iii) Matrix propagation (Eq. (10)): `vecNorm2 (W *ᵥ m_Δ) ≤ C_W * √(d / M)`;
(iv) Corrected shot requirement: for every `ε > 0`, `(d : ℝ) * C_W ^ 2 / ε ^ 2 ≤ (M : ℝ)` implies
     `vecNorm2 (W *ᵥ m_Δ) ≤ ε`! -/
theorem eq7_to_eq10_readout_propagation_and_shot_bound
    {r d : ℕ} (M : ℕ) (hM : 0 < M) (μ : Fin d → ℝ) (hμ : ∀ i, |μ i| ≤ 1)
    (w : Fin d → ℝ) (W : Matrix (Fin r) (Fin d) ℝ) (CW ε : ℝ)
    (hCW : 0 ≤ CW) (hW : ∀ v : Fin d → ℝ, vecNorm2 (W *ᵥ v) ≤ CW * vecNorm2 v) (hε : 0 < ε) :
    let mΔ : Fin d → ℝ := fun i => stdErr M (μ i)
    vecNorm2 mΔ = Real.sqrt (∑ i : Fin d, (1 - (μ i) ^ 2) / (M : ℝ)) ∧
    vecNorm2 mΔ ≤ Real.sqrt ((d : ℝ) / (M : ℝ)) ∧
    (∀ v : Fin d → ℝ, |∑ i : Fin d, w i * v i| ≤ vecNorm2 w * vecNorm2 v) ∧
    vecNorm2 (W *ᵥ mΔ) ≤ CW * Real.sqrt ((d : ℝ) / (M : ℝ)) ∧
    ((d : ℝ) * CW ^ 2 / ε ^ 2 ≤ (M : ℝ) → vecNorm2 (W *ᵥ mΔ) ≤ ε) := by
  dsimp only
  set mΔ : Fin d → ℝ := fun i => stdErr M (μ i)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hterm_nn : ∀ i : Fin d, 0 ≤ (1 - (μ i) ^ 2) / (M : ℝ) := by
    intro i
    apply div_nonneg _ (le_of_lt hMpos)
    have h1 := hμ i
    have hsq : (μ i) ^ 2 ≤ 1 := by
      rw [← sq_abs (μ i)]
      nlinarith [abs_nonneg (μ i)]
    linarith
  have hnorm_eq : vecNorm2 mΔ = Real.sqrt (∑ i : Fin d, (1 - (μ i) ^ 2) / (M : ℝ)) := by
    unfold vecNorm2 mΔ stdErr
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Real.sq_sqrt (hterm_nn i)
  have hsum_le : (∑ i : Fin d, (1 - (μ i) ^ 2) / (M : ℝ)) ≤ (d : ℝ) / (M : ℝ) := by
    calc ∑ i : Fin d, (1 - (μ i) ^ 2) / (M : ℝ)
        ≤ ∑ _i : Fin d, (1 : ℝ) / (M : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (μ i)]) (le_of_lt hMpos)
      _ = (d : ℝ) / (M : ℝ) := by
            simp [div_eq_mul_inv]
  have hnorm_le : vecNorm2 mΔ ≤ Real.sqrt ((d : ℝ) / (M : ℝ)) := by
    rw [hnorm_eq]
    exact Real.sqrt_le_sqrt hsum_le
  have hcs : ∀ v : Fin d → ℝ, |∑ i : Fin d, w i * v i| ≤ vecNorm2 w * vecNorm2 v := by
    intro v
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) w v
    have h1 : 0 ≤ ∑ i : Fin d, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h2 : 0 ≤ ∑ i : Fin d, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hrhs : (vecNorm2 w * vecNorm2 v) ^ 2 = (∑ i : Fin d, (w i) ^ 2) * (∑ i : Fin d, (v i) ^ 2) := by
      unfold vecNorm2
      rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
    have hnn : 0 ≤ vecNorm2 w * vecNorm2 v := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have habs2 : |∑ i : Fin d, w i * v i| ^ 2 ≤ (vecNorm2 w * vecNorm2 v) ^ 2 := by
      rw [sq_abs, hrhs]; exact hsq
    nlinarith [abs_nonneg (∑ i : Fin d, w i * v i)]
  have hprop : vecNorm2 (W *ᵥ mΔ) ≤ CW * Real.sqrt ((d : ℝ) / (M : ℝ)) :=
    (hW mΔ).trans (mul_le_mul_of_nonneg_left hnorm_le hCW)
  refine ⟨hnorm_eq, hnorm_le, hcs, hprop, ?_⟩
  intro hshot
  have hsq : (CW * Real.sqrt ((d : ℝ) / (M : ℝ))) ^ 2 ≤ ε ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have h1 : (d : ℝ) * CW ^ 2 ≤ (M : ℝ) * ε ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hshot
      linarith
    rw [mul_div_assoc', div_le_iff₀ hMpos]
    linarith
  have hle_eps : CW * Real.sqrt ((d : ℝ) / (M : ℝ)) ≤ ε := by
    nlinarith [mul_nonneg hCW (Real.sqrt_nonneg ((d : ℝ) / (M : ℝ)))]
  exact hprop.trans hle_eps

/-! ## Theorem 3: Confirmed Errata `e001` & `e002` (Section VII.C, p. 9) -/

/-- **Confirmed Errata `e001` & `e002` (Section VII.C, p. 9)**:
(i) **`e001` (missing square in `1 - ⟨X_i⟩`)**: p. 9 prints
    `‖m_Δ‖₂ = √(∑_i (1 - ⟨X_i⟩) / M) ≤ √((n_I + n_H)/M)` instead of `1 - ⟨X_i⟩²`. At `d = 1`,
    `⟨X₁⟩ = -1` (an exact `|-⟩` eigenstate of `X`), the true standard error is `√((1 - (-1)²)/M) = 0`,
    whereas the printed formula gives `√((1 - (-1))/M) = √(2/M) > √(1/M)` for every `M ≥ 1`,
    violating the immediately stated bound `≤ √(1/M)`.
(ii) **`e002` (missing square in `(n_I + n_H) ‖W‖₂ / ε² ≤ M`)**: p. 9 omits the square on `‖W‖₂`
     in the shot-number threshold. At `d = 1`, `‖W‖₂ = 10`, `ε = 1`, `M = 10` satisfies the printed
     condition `1 * 10 / 1² ≤ 10`, yet `‖W‖₂ √(d / M) = 10 / √10 > 1 = ε` (strictly violating Eq. (10);
     the true threshold is `1 * 10² / 1² = 100`). -/
theorem errata_e001_e002_page9_missing_squares (M : ℕ) (hM : 0 < M) :
    (stdErr M (-1) = 0 ∧
      Real.sqrt ((1 - (-1 : ℝ)) / (M : ℝ)) = Real.sqrt (2 / (M : ℝ)) ∧
      Real.sqrt (1 / (M : ℝ)) < Real.sqrt ((1 - (-1 : ℝ)) / (M : ℝ))) ∧
    (((1 : ℝ) * 10 / (1 : ℝ) ^ 2 ≤ (10 : ℝ)) ∧
      (1 : ℝ) < 10 * Real.sqrt ((1 : ℝ) / 10) ∧
      ((1 : ℝ) * 10 ^ 2 / (1 : ℝ) ^ 2 = 100)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine ⟨⟨?_, ?_, ?_⟩, by norm_num, ?_, by norm_num⟩
  · unfold stdErr; norm_num
  · congr 1; ring
  · apply Real.sqrt_lt_sqrt (by positivity)
    apply div_lt_div_of_pos_right _ hMpos
    norm_num
  · have hsq : (1 : ℝ) ^ 2 < (10 * Real.sqrt ((1 : ℝ) / 10)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg ((1 : ℝ) / 10)]

/-! ## Theorem 4: Iterated polynomial map degree `μ^k` and 2-step logistic expansion (Section VI.A, p. 5) -/

/-- **Section VI.A (p. 5): Exact degree `μ^k` of `k`-fold polynomial iterates and 2-step logistic map.**
(i) For any real polynomial `P : Polynomial ℝ` with `P.natDegree = μ ≥ 1` and any `k : ℕ`,
    `(polyIterate P k).natDegree = μ ^ k` (pure polynomial-degree induction, separate from the
    empirical `n*_rep = μ_max` hypothesis).
(ii) For the logistic map `P_r(x) = r x (1 - x)` with `r ≠ 0`:
     `P_r.natDegree = 2`, `(polyIterate (logisticPoly r) k).natDegree = 2 ^ k`, and the 2-step
     iterate satisfies the exact expansion printed on p. 5:
     `P_r(P_r(x)) = -r³ x⁴ + 2 r³ x³ - r²(1 + r) x² + r² x`. -/
theorem sec6A_iterated_polynomial_degree_and_logistic_expansion
    (P : Polynomial ℝ) (μ k : ℕ) (hdeg : P.natDegree = μ) (hμ : 1 ≤ μ) (r : ℝ) (hr : r ≠ 0) :
    (polyIterate P k).natDegree = μ ^ k ∧
    (logisticPoly r).natDegree = 2 ∧
    (polyIterate (logisticPoly r) k).natDegree = 2 ^ k ∧
    (∀ x : ℝ, (polyIterate (logisticPoly r) 2).eval x =
      -(r ^ 3) * x ^ 4 + 2 * r ^ 3 * x ^ 3 - r ^ 2 * (1 + r) * x ^ 2 + r ^ 2 * x) := by
  have hiter : ∀ (Q : Polynomial ℝ) (d : ℕ), Q.natDegree = d → 1 ≤ d →
      ∀ n : ℕ, (polyIterate Q n).natDegree = d ^ n := by
    intro Q d hd hd1 n
    induction n with
    | zero => simp [polyIterate]
    | succ n ih =>
      simp only [polyIterate, Polynomial.natDegree_comp, hd, ih, pow_succ, mul_comm]
  have hlog_deg : (logisticPoly r).natDegree = 2 := by
    have hform : logisticPoly r =
        Polynomial.C (-r) * Polynomial.X ^ 2 + Polynomial.C r * Polynomial.X := by
      unfold logisticPoly
      rw [mul_sub, mul_one, map_neg, neg_mul]
      ring
    rw [hform]
    have h2 : (Polynomial.C (-r) * Polynomial.X ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_C_mul_X_pow 2 (-r) (neg_ne_zero.mpr hr)]
    have h1 : (Polynomial.C r * Polynomial.X).natDegree ≤ 1 := by
      calc (Polynomial.C r * Polynomial.X).natDegree
          ≤ (Polynomial.C r).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
        _ = 1 := by simp
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)]
    exact h2
  refine ⟨hiter P μ hdeg hμ k, hlog_deg, hiter (logisticPoly r) 2 hlog_deg (by decide) k, ?_⟩
  intro x
  simp only [polyIterate, Polynomial.eval_comp, Polynomial.eval_X, logisticPoly,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
  ring

end QatlibQuantumMachineLearning.Papers.ChaoticMapQRC26
