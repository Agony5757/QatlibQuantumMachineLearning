module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# The Capacity of Quantum Neural Networks:
# Pigeonhole Capacity Bound `C ≤ W`, Quantum Parameter Scaling, Shot-Noise Logarithmic Scaling, and Full-Rank vs. Finite-Precision Representability Audit

Formalization of the mathematical and resource results of:
* Logan G. Wright and Peter L. McMahon,
  "The Capacity of Quantum Neural Networks",
  arXiv:1908.01364v1 (2019).

Covers:
* **Definitions & Eq. (1) (pp. 2–3)**:
  - Classical-output memory capacity bound `C ≤ W` (Eq. (1)): if a learning machine has finitely
    many distinguishable trained parameter configurations `Θ` with total parameter information
    `W = log₂ |Θ| = ∑_i log₂ M_i` bits and can exactly memorize all `(2^m)^N = 2^{N m}`
    `m`-bit labelings of `N` inputs, then `2^{N m} ≤ |Θ|`, i.e., `N m ≤ log₂ |Θ| = W`;
  - Quantum-state parameterization and unitary-approximation degrees of freedom (p. 3):
    `W = m (D² - 1)` for a `D`-dimensional density operator at `m`-bit precision and
    `C ≥ m (2^{2M} - 1)` for an `M`-qubit unitary at `m`-bit precision, plus the strict
    exponential separation `m (2^{2M} - 1) > m N_w` once `2^{2M} - 1 > N_w`.
* **Shot-Noise Precision Scaling (p. 5)**:
  - When `N_w` trainable readout parameters have dynamic range `M_max > 0` and estimation noise
    `δw = c / √N_s` (`c > 0`, `N_s > 0` measurement shots), total parameter information satisfies
    `W = N_w * log₂(M_max / (c / √N_s)) = N_w * (log₂(M_max / c) + (1/2) * log₂ N_s)`,
    linear in `N_w` and logarithmic in `N_s`.
* **Supplement, "Achieving the capacity upper bound with fQRC" (p. 7) — Confirmed Erratum `e001`**:
  - **Real exact interpolation holds**: for any square invertible reservoir feature matrix
    `R_out : Matrix (Fin N) (Fin N) ℝ` (`IsUnit R_out.det`), every target vector `y : Fin N → ℝ`
    admits a unique exact real weight vector `w = R_out⁻¹ *ᵥ y` with `R_out *ᵥ w = y`;
  - **Finite `m`-bit weight sufficiency FAILS (Confirmed Erratum `e001`)**: full row rank
    `rank(R_out) = N = N_w` together with `m`-bit precision weights (`|Q_i| ≤ 2^m` values per
    coordinate) is NOT sufficient to represent all `2^{N m}` labelings in `{0, …, 2^m - 1}^N`.
    Witnessed explicitly at `N = N_w = 2, m = 1` with invertible unimodular matrix
    `R_out = !![1, 1; 0, 1]` (`det = 1`): the 4 binary labelings `y ∈ {0, 1}²` require unique
    solutions `(0,0), (1,0), (-1,1), (0,1)` whose first coordinate takes **3 distinct values**
    `{-1, 0, 1}`, impossible to cover by ANY 1-bit coordinate set `Q₁ : Finset ℝ` of cardinality
    `Q₁.card ≤ 2`!
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QNNCapacity19

open scoped BigOperators Matrix

/-! ## Section 1: Pigeonhole Memory Capacity Bound `C ≤ W` (Eq. (1), pp. 2–3) -/

/-- **Classical-Output Memory Capacity Inequality `C ≤ W` (Eq. (1), p. 2)**:
Let `Θ` be the finite type of distinguishable trained parameter configurations of a learning
machine, `N` the number of inputs, and `m` the bit width of each classical output label
(so there are `(2^m)^N = 2^(N * m)` labelings `Fin N → Fin (2 ^ m)`).
If every labeling `y : Fin N → Fin (2 ^ m)` is realized by some trained configuration `θ : Θ`
(i.e. the evaluation map `eval : Θ → (Fin N → Fin (2 ^ m))` is surjective), then:
(i) Cardinality bound: `2 ^ (N * m) ≤ Fintype.card Θ`;
(ii) Information-theoretic bound Eq. (1): `(N * m : ℝ) ≤ Real.logb 2 (Fintype.card Θ)`;
(iii) Product-parameter specialization: if `Θ ≃ ∀ i : Fin Nw, Fin (M i)` with `M i ≥ 1`, then
      `(N * m : ℝ) ≤ ∑ i : Fin Nw, Real.logb 2 (M i : ℝ)`. -/
theorem eq1_capacity_pigeonhole_bound {Θ : Type*} [Fintype Θ]
    (N m : ℕ) (eval : Θ → (Fin N → Fin (2 ^ m))) (hsurj : Function.Surjective eval) :
    2 ^ (N * m) ≤ Fintype.card Θ ∧
    ((N * m : ℕ) : ℝ) ≤ Real.logb 2 (Fintype.card Θ : ℝ) ∧
    (∀ (Nw : ℕ) (M : Fin Nw → ℕ), (∀ i, 0 < M i) → Fintype.card Θ = ∏ i : Fin Nw, M i →
      ((N * m : ℕ) : ℝ) ≤ ∑ i : Fin Nw, Real.logb 2 (M i : ℝ)) := by
  have hcard_labels : Fintype.card (Fin N → Fin (2 ^ m)) = 2 ^ (N * m) := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    rw [← pow_mul, mul_comm]
  have hcard : 2 ^ (N * m) ≤ Fintype.card Θ := by
    rw [← hcard_labels]
    exact Fintype.card_le_of_surjective eval hsurj
  have hpos_pow : (0 : ℝ) < (2 ^ (N * m) : ℝ) := by positivity
  have hle_real : (2 ^ (N * m) : ℝ) ≤ (Fintype.card Θ : ℝ) := by exact_mod_cast hcard
  have hlog : ((N * m : ℕ) : ℝ) ≤ Real.logb 2 (Fintype.card Θ : ℝ) := by
    have hlog_pow : Real.logb 2 (2 ^ (N * m) : ℝ) = ((N * m : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [← hlog_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hpos_pow hle_real
  refine ⟨hcard, hlog, ?_⟩
  intro Nw M hM hprod
  have hprodR : (Fintype.card Θ : ℝ) = ∏ i : Fin Nw, (M i : ℝ) := by
    rw [hprod]; push_cast; rfl
  have hlog_prod : Real.logb 2 (∏ i : Fin Nw, (M i : ℝ)) = ∑ i : Fin Nw, Real.logb 2 (M i : ℝ) := by
    unfold Real.logb
    rw [Real.log_prod (fun i _ => ne_of_gt (by exact_mod_cast hM i))]
    simp only [div_eq_mul_inv, Finset.sum_mul]
  rw [← hlog_prod, ← hprodR]
  exact hlog

/-! ## Section 2: Quantum Parameterization & Shot-Noise Scaling (pp. 3, 5) -/

/-- **Quantum Parameterization Degrees of Freedom & Shot-Noise Logarithmic Scaling (pp. 3, 5)**:
(i) For a `D`-dimensional quantum parameter state (`D = 2^M` for `M` qubits) at `m`-bit precision,
    `W_Q = m * (D^2 - 1) = m * (2^(2*M) - 1)`, strictly exceeding classical `m * N_w` whenever
    `N_w < 2^(2*M) - 1` and `m ≥ 1`;
(ii) For `N_w` parameters with dynamic range `M_max > 0` and shot-limited precision
     `δw = c / √N_s` (`c > 0`, `N_s > 0`),
     `N_w * log₂(M_max / (c / √N_s)) = N_w * (log₂(M_max / c) + (1 / 2) * log₂ N_s)`. -/
theorem quantum_param_and_shot_noise_scaling
    (M m Nw : ℕ) (hm : 0 < m) (hsep : Nw < 2 ^ (2 * M) - 1)
    (Mmax c Ns : ℝ) (hMmax : 0 < Mmax) (hc : 0 < c) (hNs : 0 < Ns) :
    let D := 2 ^ M
    m * (D ^ 2 - 1) = m * (2 ^ (2 * M) - 1) ∧
    m * Nw < m * (D ^ 2 - 1) ∧
    (Nw : ℝ) * Real.logb 2 (Mmax / (c / Real.sqrt Ns)) =
      (Nw : ℝ) * (Real.logb 2 (Mmax / c) + (1 / 2 : ℝ) * Real.logb 2 Ns) := by
  dsimp only
  have hD2 : (2 ^ M) ^ 2 = 2 ^ (2 * M) := by rw [← pow_mul, mul_comm]
  have hlt : m * Nw < m * ((2 ^ M) ^ 2 - 1) := by
    rw [hD2]
    exact Nat.mul_lt_mul_of_pos_left hsep hm
  have hlog : Real.logb 2 (Mmax / (c / Real.sqrt Ns)) =
      Real.logb 2 (Mmax / c) + (1 / 2 : ℝ) * Real.logb 2 Ns := by
    have hrew : Mmax / (c / Real.sqrt Ns) = (Mmax / c) * Real.sqrt Ns := by
      field_simp [ne_of_gt hc, ne_of_gt (Real.sqrt_pos.mpr hNs)]
    rw [hrew, Real.logb_mul (ne_of_gt (div_pos hMmax hc)) (ne_of_gt (Real.sqrt_pos.mpr hNs)),
      Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hNs]
  exact ⟨by rw [hD2], hlt, by rw [hlog]⟩

/-! ## Section 3: Full-Rank Real Interpolation vs. Finite `m`-Bit Weight Counterexample (Supp. p. 7 & Erratum `e001`) -/

/-- **Exact Full-Rank Real Interpolation vs. Finite `m`-Bit Representability Counterexample (Supp. p. 7 & Erratum `e001`)**:
(i) **Real interpolation holds**: for any invertible square feature matrix
    `R_out : Matrix (Fin N) (Fin N) ℝ` (`IsUnit R_out.det`), every label vector `y : Fin N → ℝ`
    admits a unique real weight vector `w : Fin N → ℝ` satisfying `R_out *ᵥ w = y`
    (namely `w = R_out⁻¹ *ᵥ y`);
(ii) **Confirmed Erratum `e001` (Supplement p. 7 sufficiency gap)**: full row rank
     `rank(R_out) = N = N_w` and `m`-bit weight precision (`|Q_i| ≤ 2^m` distinct values per
     weight coordinate) do NOT imply `C = N_w m = W`.
     For `N = N_w = 2, m = 1`, the unimodular invertible matrix `R₀ = !![1, 1; 0, 1]`
     (`R₀.det = 1`) maps `(0,0) ↦ (0,0)`, `(1,0) ↦ (1,0)`, `(-1,1) ↦ (0,1)`, and `(0,1) ↦ (1,1)`
     uniquely onto `{0, 1}²`, requiring **3 distinct values** `{-1, 0, 1}` in the first weight
     coordinate `w 0`. Hence NO 1-bit coordinate alphabets `Q₀ Q₁ : Finset ℝ` with `Q₀.card ≤ 2`
     can realize all `2² = 4` binary labelings `y : Fin 2 → ℝ` with `∀ i, y i ∈ ({0, 1} : Set ℝ)`! -/
theorem supplement_full_rank_interpolation_and_erratum_e001 {N : ℕ}
    (R_out : Matrix (Fin N) (Fin N) ℝ) (hinv : IsUnit R_out.det) :
    (∀ y : Fin N → ℝ, ∃! w : Fin N → ℝ, R_out *ᵥ w = y) ∧
    (let R₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
     IsUnit R₀.det ∧
     ∀ (Q₀ Q₁ : Finset ℝ), Q₀.card ≤ 2 →
       ¬ ∀ y : Fin 2 → ℝ, (∀ i, y i = 0 ∨ y i = 1) →
           ∃ w : Fin 2 → ℝ, w 0 ∈ Q₀ ∧ w 1 ∈ Q₁ ∧ R₀ *ᵥ w = y) := by
  have hinterp : ∀ y : Fin N → ℝ, ∃! w : Fin N → ℝ, R_out *ᵥ w = y := by
    intro y
    refine ⟨R_out⁻¹ *ᵥ y, ?_, ?_⟩
    · dsimp only
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hinv, Matrix.one_mulVec]
    · intro w hw
      calc w = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ w := (Matrix.one_mulVec w).symm
        _ = (R_out⁻¹ * R_out) *ᵥ w := by rw [Matrix.nonsing_inv_mul _ hinv]
        _ = R_out⁻¹ *ᵥ (R_out *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = R_out⁻¹ *ᵥ y := by rw [hw]
  refine ⟨hinterp, ?_⟩
  dsimp only
  have hdet : IsUnit (!![(1 : ℝ), 1; 0, 1]).det := by
    simp [Matrix.det_fin_two]
  refine ⟨hdet, ?_⟩
  intro Q₀ Q₁ hcard hall
  have hsol : ∀ (y0 y1 : ℝ), (y0 = 0 ∨ y0 = 1) → (y1 = 0 ∨ y1 = 1) → (y0 - y1) ∈ Q₀ := by
    intro y0 y1 hy0 hy1
    obtain ⟨w, hw0, _, hRw⟩ := hall ![y0, y1] (fun i => by fin_cases i <;> assumption)
    have h0 : w 0 + w 1 = y0 := by
      have := congrFun hRw 0
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1 : w 1 = y1 := by
      have := congrFun hRw 1
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have heq : w 0 = y0 - y1 := by linarith
    rwa [← heq]
  have hm1 : (-1 : ℝ) ∈ Q₀ := by simpa using hsol 0 1 (Or.inl rfl) (Or.inr rfl)
  have h0 : (0 : ℝ) ∈ Q₀ := by simpa using hsol 0 0 (Or.inl rfl) (Or.inl rfl)
  have h1 : (1 : ℝ) ∈ Q₀ := by simpa using hsol 1 0 (Or.inr rfl) (Or.inl rfl)
  have hsub : ({-1, 0, 1} : Finset ℝ) ⊆ Q₀ := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({-1, 0, 1} : Finset ℝ).card = 3 := by norm_num
  have hle : 3 ≤ Q₀.card := by
    rw [← h3]
    exact Finset.card_le_card hsub
  omega

end QatlibQuantumMachineLearning.Papers.QNNCapacity19
