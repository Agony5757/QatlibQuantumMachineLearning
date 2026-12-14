module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Predictive Performance of Deep Quantum Data Re-uploading Models (`DeepReup25`)

Formalizes the core mathematical, asymptotic, and audit claims of
"Predictive Performance of Deep Quantum Data Re-uploading Models"
(`arXiv:2505.20337v1`):

1. **Purity, Petz-Rényi-2 Divergence, and Corollary C.11 Constant Chain (App. B, Cor. C.11, App. F)**:
   - Spectral purity bounds `1/d ≤ ∑ p_i² ≤ 1` for every `d`-dimensional probability vector (Lemma F.1);
   - Divergence range `0 ≤ D₂(N, p) ≤ N` and `D₂ = 0 ↔ p = 2^{-N}` for `D₂ = log₂(2^N · p)`;
   - Exact Corollary C.11 depth threshold: whenever `L σ² ≥ (N + 2) ln 2 + 2 ln(1/ε)` (`ε > 0, σ² > 0`),
     `1 + (2^N - 1) e^{-L σ²} ≤ (4 + ε²) / 4`, `√(1 - 4/(4 + ε²)) = ε / √(4 + ε²) ≤ ε / 2` (Lemma B.6),
     and the spectral Hölder bound yields `|∑ h_i a_i| ≤ ε` whenever `|h_i| ≤ 1` and `∑ |a_i| ≤ ε`.
2. **Pauli-Basis Transfer Matrices, Lemma C.8 Contraction, and Theorem 3.1 / C.10 (App. C)**:
   - Exact single-qubit `SU(2)` rotation conjugation Lemma C.3 (`R_z(x), R_y(x)` on `{I, Z, X, Y}`),
     deriving the `4 × 4` transfer matrices `T_z(x), T_y(x)` Eqs. (C.2)–(C.3);
   - Exact single-qubit expected transfer-block contraction (Lemma C.8): for Gaussian factors
     `A_i = e^{-σ_i²/2} ≤ e^{-σ²/2}`, the `3 × 3` non-identity block `T = T_z(μ₃,A₃) T_y(μ₂,A₂) T_z(μ₁,A₁)`
     satisfies `‖T v‖₂² ≤ e^{-σ²} ‖v‖₂²` for every `v ∈ ℝ³`;
   - Exact `L`-layer induction (Theorem 3.1 / Theorem C.10): interleaved orthogonal Pauli blocks
     and `e^{-σ²/2}`-contractive encoding layers satisfy `‖β_∘‖₂² ≤ e^{-L σ²} ‖α_∘‖₂²`, hence
     `D₂(E[ρ]‖ρ_I) ≤ log₂(1 + (2^N - 1) e^{-L σ²})` for `‖α_∘‖₂² = 2^N - 1`.
3. **Binary-Digit Approximating Circuit (Thm D.5) & Confirmed Counterexample `e001` to Theorem 3.2 / D.6**:
   - Exact single-rotation spectral bound `2 |sin((φ₁ - φ₂)/2)| ≤ |φ₁ - φ₂|` (Lemma D.4) and
     binary-digit truncation budget `3 P L N · 2^{-q} ≤ δ` whenever `2^q ≥ 3 P L N / δ` (Thm D.5);
   - **Confirmed Erratum `e001` (Counterexample to Theorem 3.2 / Theorem D.6)**:
     For `N = 1`, `P = 2`, `H = σ_z` (`h_I = 0`), identity trainable gates `U_{p,l} = I`, and
     i.i.d. `x_{l,i} ~ N(0, σ²)` (`σ² > 0`), the exact `9 × 9` two-copy expected Bloch transfer
     matrix `M(σ²) = M_z(σ²) M_y(σ²) M_z(σ²)` is symmetric positive semidefinite, fixes the
     trace vector `w₀ = ∑ e_{j,j}`, and acts diagonally on the 3D antisymmetric subspace with
     eigenvalues `e^{-3σ²/2}, e^{-σ²}, e^{-σ²/2}`. Consequently, for ALL `L ≥ 1` and `σ² > 0`,
     `E_x[h_2(x, I)] ≥ 1/3 - (1/2)(e^{-L σ²} + e^{-3 L σ² / 2})`, which exceeds `1/4 ≥ ε` for
     every `ε ∈ (0, 1/4]` and every `L` satisfying Theorem 3.2's depth condition
     `L σ² ≥ 3 ln 2 + 2 ln(1/ε)` — refuting the literal claim `|E_x[h_P] - h_I| ≤ ε`.
4. **Prediction-Error Bounds (Sec. 3.3 Prop. 3.3 & App. E Props. E.1–E.2)**:
   - Classification (Prop. E.1): `|E[h_S] - 1/2| ≤ ε ⇒ |R_C(h_S) - 1/2| ≤ ε`;
   - Regression (Prop. E.2): `|E[h_S]| ≤ ε ⇒ R_L(h_S) ≥ |E[f]| - ε ≥ E[f] - ε`.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.DeepReup25

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Purity, Petz-Rényi-2 Divergence, and Corollary C.11 Constants (App. B & F) -/

/-- Petz-Rényi-2 divergence `D₂(ρ‖ρ_I) = log₂(2^N · purity)` to the maximally mixed `N`-qubit state. -/
noncomputable def petzRenyi2ToMixed (N : ℕ) (purity : ℝ) : ℝ :=
  Real.log ((2 : ℝ) ^ N * purity) / Real.log 2

/-- **Theorem 1 (Lemma F.1 Purity Bounds, Petz-Rényi-2 Range, Lemma B.6 Bridge & Cor. C.11 Constant)**:
(i) For every `d ≥ 1` and probability vector `p : Fin d → ℝ` (`p_i ≥ 0`, `∑ p_i = 1`),
    `1 / d ≤ ∑ p_i² ≤ 1` (Lemma F.1 spectral purity bounds).
(ii) For every `N : ℕ` and purity `p ∈ [1 / 2^N, 1]`, `0 ≤ D₂(N, p) ≤ N`, and
     `D₂(N, p) = 0 ↔ p = 1 / 2^N`.
(iii) For every `ε > 0`, `√(1 - 4 / (4 + ε²)) = ε / √(4 + ε²) ≤ ε / 2` (Lemma B.6 bridge).
(iv) For every `N : ℕ`, `ε > 0`, `σ2 > 0`, `L : ℝ`, if `((N : ℝ) + 2) * log 2 + 2 * log (1 / ε) ≤ L * σ2`
     then `1 + ((2 : ℝ)^N - 1) * exp (-L * σ2) ≤ (4 + ε^2) / 4`.
(v) Spectral Hölder step: if `∀ i, |h i| ≤ 1` and `∑ |a i| ≤ ε`, then `|∑ h i * a i| ≤ ε`. -/
theorem purity_divergence_bridge_and_threshold :
    (∀ {d : ℕ} (p : Fin d → ℝ), 0 < d → (∀ i, 0 ≤ p i) → (∑ i : Fin d, p i) = 1 →
      (1 : ℝ) / (d : ℝ) ≤ ∑ i : Fin d, (p i) ^ 2 ∧ ∑ i : Fin d, (p i) ^ 2 ≤ 1) ∧
    (∀ (N : ℕ) (p : ℝ), (1 : ℝ) / (2 : ℝ) ^ N ≤ p → p ≤ 1 →
      0 ≤ petzRenyi2ToMixed N p ∧ petzRenyi2ToMixed N p ≤ (N : ℝ) ∧
      (petzRenyi2ToMixed N p = 0 ↔ p = 1 / (2 : ℝ) ^ N)) ∧
    (∀ ε : ℝ, 0 < ε →
      Real.sqrt (1 - 4 / (4 + ε ^ 2)) = ε / Real.sqrt (4 + ε ^ 2) ∧
      ε / Real.sqrt (4 + ε ^ 2) ≤ ε / 2) ∧
    (∀ (N : ℕ) (ε σ2 L : ℝ), 0 < ε → 0 < σ2 →
      ((N : ℝ) + 2) * Real.log 2 + 2 * Real.log (1 / ε) ≤ L * σ2 →
      1 + ((2 : ℝ) ^ N - 1) * Real.exp (-(L * σ2)) ≤ (4 + ε ^ 2) / 4) ∧
    (∀ {d : ℕ} (ε : ℝ) (a h : Fin d → ℝ),
      (∀ i, |h i| ≤ 1) → (∑ i : Fin d, |a i|) ≤ ε → |∑ i : Fin d, h i * a i| ≤ ε) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d p hd hp hsum
    have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    constructor
    · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun _ => (1 : ℝ)) p
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum] at hcs
      rw [div_le_iff₀ hdpos]
      linarith
    · have hle1 : ∀ i : Fin d, p i ≤ 1 := by
        intro i
        have hsingle : p i ≤ ∑ j : Fin d, p j :=
          Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
        linarith
      calc
        ∑ i : Fin d, (p i) ^ 2 = ∑ i : Fin d, p i * p i := by simp only [sq]
        _ ≤ ∑ i : Fin d, p i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle1 i) (hp i)
        _ = 1 := by simpa using hsum
  · intro N p hp0 hp1
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hlo : 1 ≤ (2 : ℝ) ^ N * p := by
      calc
        (1 : ℝ) = (2 : ℝ) ^ N * (1 / (2 : ℝ) ^ N) := by field_simp [h2N.ne']
        _ ≤ (2 : ℝ) ^ N * p := mul_le_mul_of_nonneg_left hp0 h2N.le
    have hprod : 0 < (2 : ℝ) ^ N * p := lt_of_lt_of_le one_pos hlo
    have hhi : (2 : ℝ) ^ N * p ≤ (2 : ℝ) ^ N := by
      calc
        (2 : ℝ) ^ N * p ≤ (2 : ℝ) ^ N * 1 := mul_le_mul_of_nonneg_left hp1 h2N.le
        _ = (2 : ℝ) ^ N := mul_one _
    unfold petzRenyi2ToMixed
    have hlog_ge : 0 ≤ Real.log ((2 : ℝ) ^ N * p) := Real.log_nonneg hlo
    have hlog_le : Real.log ((2 : ℝ) ^ N * p) ≤ (N : ℝ) * Real.log 2 := by
      calc
        Real.log ((2 : ℝ) ^ N * p) ≤ Real.log ((2 : ℝ) ^ N) := Real.log_le_log hprod hhi
        _ = (N : ℝ) * Real.log 2 := Real.log_pow 2 N
    refine ⟨div_nonneg hlog_ge hlog2.le, (div_le_iff₀ hlog2).mpr hlog_le, ?_⟩
    rw [div_eq_zero_iff]
    constructor
    · intro h
      have h0 : Real.log ((2 : ℝ) ^ N * p) = 0 := h.resolve_right hlog2.ne'
      have h1 : (2 : ℝ) ^ N * p = 1 := by
        calc
          (2 : ℝ) ^ N * p = Real.exp (Real.log ((2 : ℝ) ^ N * p)) := (Real.exp_log hprod).symm
          _ = Real.exp 0 := by rw [h0]
          _ = 1 := Real.exp_zero
      rw [eq_div_iff h2N.ne']
      linarith
    · intro h
      left
      rw [h, mul_one_div_cancel h2N.ne', Real.log_one]
  · intro ε hε
    have h4e : (0 : ℝ) < 4 + ε ^ 2 := by positivity
    have hle1 : 4 / (4 + ε ^ 2) ≤ 1 := by
      rw [div_le_one h4e]
      nlinarith
    have hnn : 0 ≤ 1 - 4 / (4 + ε ^ 2) := by linarith
    have hsq : Real.sqrt (4 + ε ^ 2) ^ 2 = 4 + ε ^ 2 := Real.sq_sqrt h4e.le
    constructor
    · rw [Real.sqrt_eq_iff_mul_self_eq hnn (by positivity)]
      field_simp [h4e.ne', (Real.sqrt_pos.mpr h4e).ne']
      nlinarith
    · rw [div_le_div_iff₀ (Real.sqrt_pos.mpr h4e) (by norm_num)]
      have h2le : (2 : ℝ) ≤ Real.sqrt (4 + ε ^ 2) := by
        calc
          (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ ≤ Real.sqrt (4 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
  · intro N ε σ2 L hε _hσ2 hL
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have h2N_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have hexp_le : Real.exp (-(L * σ2)) ≤
        Real.exp (-(((N : ℝ) + 2) * Real.log 2 + 2 * Real.log (1 / ε))) :=
      Real.exp_le_exp.mpr (by linarith)
    have hrhs : Real.exp (-(((N : ℝ) + 2) * Real.log 2 + 2 * Real.log (1 / ε))) =
        ε ^ 2 / (4 * (2 : ℝ) ^ N) := by
      have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
      have harg : -(((N : ℝ) + 2) * Real.log 2 + 2 * Real.log (1 / ε)) =
          Real.log (ε ^ 2 / (4 * (2 : ℝ) ^ N)) := by
        rw [hlog_inv]
        conv_rhs =>
          rw [Real.log_div (by positivity) (by positivity),
            Real.log_mul (by norm_num) h2N.ne',
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
            Real.log_pow, Real.log_pow, Real.log_pow]
        push_cast
        ring
      rw [harg, Real.exp_log (by positivity)]
    rw [hrhs] at hexp_le
    have hbound : ((2 : ℝ) ^ N - 1) * Real.exp (-(L * σ2)) ≤ ε ^ 2 / 4 := by
      calc
        ((2 : ℝ) ^ N - 1) * Real.exp (-(L * σ2))
          ≤ ((2 : ℝ) ^ N - 1) * (ε ^ 2 / (4 * (2 : ℝ) ^ N)) :=
            mul_le_mul_of_nonneg_left hexp_le (by linarith)
        _ ≤ (2 : ℝ) ^ N * (ε ^ 2 / (4 * (2 : ℝ) ^ N)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε ^ 2 / 4 := by field_simp [h2N.ne']
    linarith
  · intro d ε a h hh hsum
    calc
      |∑ i : Fin d, h i * a i| ≤ ∑ i : Fin d, |h i * a i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |h i| * |a i| := by simp only [abs_mul]
      _ ≤ ∑ i : Fin d, |a i| :=
        Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (abs_nonneg _) (hh i)
      _ ≤ ε := hsum

/-! ## Section 2: Pauli-Basis Transfer Matrices, Lemma C.8 & Theorem 3.1 / C.10 (App. C) -/

/-- Single-qubit Pauli matrices `X, Y, Z`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]

/-- Single-qubit rotation gates `R_z(x) = cos(x/2) I - i sin(x/2) Z` and
`R_y(x) = cos(x/2) I - i sin(x/2) Y`. -/
noncomputable def rotZ (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (x / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (x / 2) : ℝ) : ℂ)) • pauliZ

noncomputable def rotY (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos (x / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
    (Complex.I * ((Real.sin (x / 2) : ℝ) : ℂ)) • pauliY

/-- Non-identity `3 × 3` expected transfer matrices in `{Z, X, Y}` order for `R_z(x)` and `R_y(x)`
under Gaussian expectation `E[cos x] = A cos μ`, `E[sin x] = A sin μ` (Lemma C.5–C.8). -/
noncomputable def expBlockZ (μ A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0;
     0, A * Real.cos μ, -(A * Real.sin μ);
     0, A * Real.sin μ, A * Real.cos μ]

noncomputable def expBlockY (μ A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![A * Real.cos μ, -(A * Real.sin μ), 0;
     A * Real.sin μ, A * Real.cos μ, 0;
     0, 0, 1]

/-- Expected `3 × 3` non-identity transfer block of `R(x) = R_z(x₃) R_y(x₂) R_z(x₁)` (Lemma C.6 & C.8). -/
noncomputable def expBlockR (μ₁ μ₂ μ₃ A₁ A₂ A₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  expBlockZ μ₃ A₃ * expBlockY μ₂ A₂ * expBlockZ μ₁ A₁

/-- Squared Euclidean norm `‖v‖₂² = ∑_i (v i)²`. -/
def vecNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

/-- **Theorem 2 (Pauli Conjugation Lemma C.3, Lemma C.8 Contraction & Theorem 3.1 / C.10 Induction)**:
(i) Exact single-qubit conjugation Lemma C.3 / Eqs. (C.2)–(C.3):
    `R_z(x) X R_z(x)ᴴ = cos x · X + sin x · Y`, `R_z(x) Y R_z(x)ᴴ = -sin x · X + cos x · Y`,
    `R_y(x) Z R_y(x)ᴴ = cos x · Z + sin x · X`, `R_y(x) X R_y(x)ᴴ = -sin x · Z + cos x · X`.
(ii) **Lemma C.8 Exact Contraction**: Whenever `A₁² ≤ 1`, `A₂² ≤ c`, `A₃² ≤ c` (in particular
     `A_i = e^{-σ_i²/2}` with `σ_i² ≥ σ²` gives `c = e^{-σ²}` and `A₁² ≤ 1`), for every `v : Fin 3 → ℝ`,
     `vecNormSq ((expBlockR μ₁ μ₂ μ₃ A₁ A₂ A₃).mulVec v) ≤ c * vecNormSq v`.
(iii) **Theorem 3.1 / Theorem C.10 `L`-Layer Exponential Decay**: For any dimension `d`, initial
      non-identity Pauli vector `α : Fin d → ℝ`, contraction factor `c ≥ 0`, and `L` layers of
      maps `H_l ∘ T_l` where each `H_l` preserves `vecNormSq` (orthogonal Pauli transfer block,
      Thm C.1) and each `T_l` contracts `vecNormSq` by at most `c`:
      after `L` layers, `vecNormSq β ≤ c^L * vecNormSq α`. In particular, for `vecNormSq α = 2^N - 1`
      and `c = e^{-σ²}`, `1 + vecNormSq β ≤ 1 + (2^N - 1) e^{-L σ²}`, hence
      `petzRenyi2ToMixed N ((1 + vecNormSq β) / 2^N) ≤ log₂(1 + (2^N - 1) e^{-L σ²})`. -/
theorem pauli_transfer_contraction_and_thm31 :
    (∀ x : ℝ,
      rotZ x * pauliX * (rotZ x)ᴴ = ((Real.cos x : ℝ) : ℂ) • pauliX + ((Real.sin x : ℝ) : ℂ) • pauliY ∧
      rotZ x * pauliY * (rotZ x)ᴴ = -((Real.sin x : ℝ) : ℂ) • pauliX + ((Real.cos x : ℝ) : ℂ) • pauliY ∧
      rotY x * pauliZ * (rotY x)ᴴ = ((Real.cos x : ℝ) : ℂ) • pauliZ + ((Real.sin x : ℝ) : ℂ) • pauliX ∧
      rotY x * pauliX * (rotY x)ᴴ = -((Real.sin x : ℝ) : ℂ) • pauliZ + ((Real.cos x : ℝ) : ℂ) • pauliX) ∧
    (∀ (μ₁ μ₂ μ₃ A₁ A₂ A₃ c : ℝ) (v : Fin 3 → ℝ),
      A₁ ^ 2 ≤ 1 → A₂ ^ 2 ≤ c → A₃ ^ 2 ≤ c → c ≤ 1 →
      vecNormSq ((expBlockR μ₁ μ₂ μ₃ A₁ A₂ A₃).mulVec v) ≤ c * vecNormSq v) ∧
    (∀ {d : ℕ} (c : ℝ), 0 ≤ c → ∀ (L : ℕ)
      (T H : Fin L → (Fin d → ℝ) → (Fin d → ℝ)) (α : Fin d → ℝ),
      (∀ l v, vecNormSq (T l v) ≤ c * vecNormSq v) →
      (∀ l v, vecNormSq (H l v) = vecNormSq v) →
      vecNormSq ((List.finRange L).foldl (fun v l => H l (T l v)) α) ≤ c ^ L * vecNormSq α) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hcos : Real.cos x = Real.cos (x / 2) ^ 2 - Real.sin (x / 2) ^ 2 := by
      have hx : x = 2 * (x / 2) := by ring
      conv_lhs => rw [hx, Real.cos_two_mul']
    have hsin : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      have hx : x = 2 * (x / 2) := by ring
      conv_lhs => rw [hx, Real.sin_two_mul]
    have hrzH : (rotZ x)ᴴ =
        ((Real.cos (x / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * ((Real.sin (x / 2) : ℝ) : ℂ)) • pauliZ := by
      set c : ℝ := Real.cos (x / 2)
      set s : ℝ := Real.sin (x / 2)
      change (((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (s : ℂ)) • pauliZ)ᴴ) =
        (c : ℂ) • 1 + (Complex.I * (s : ℂ)) • pauliZ
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliZ, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    have hryH : (rotY x)ᴴ =
        ((Real.cos (x / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (Complex.I * ((Real.sin (x / 2) : ℝ) : ℂ)) • pauliY := by
      set c : ℝ := Real.cos (x / 2)
      set s : ℝ := Real.sin (x / 2)
      change (((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (Complex.I * (s : ℂ)) • pauliY)ᴴ) =
        (c : ℂ) • 1 + (Complex.I * (s : ℂ)) • pauliY
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliY, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrzH]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotZ, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
        (ring_nf; simp [Complex.I_sq, sub_eq_add_neg])
    · rw [hrzH]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotZ, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
        (ring_nf; simp [Complex.I_sq, sub_eq_add_neg])
    · rw [hryH]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotY, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
        (ring_nf; simp [Complex.I_sq, sub_eq_add_neg])
    · rw [hryH]; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [rotY, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, hcos, hsin] <;>
        (ring_nf; simp [Complex.I_sq, sub_eq_add_neg])
  · intro μ₁ μ₂ μ₃ A₁ A₂ A₃ c v hA1 hA2 hA3 hc1
    have hZ : ∀ μ A (u : Fin 3 → ℝ),
        vecNormSq ((expBlockZ μ A).mulVec u) = (u 0) ^ 2 + A ^ 2 * ((u 1) ^ 2 + (u 2) ^ 2) := by
      intro μ A u
      unfold vecNormSq expBlockZ
      simp [Fin.sum_univ_three, Matrix.mulVec, dotProduct]
      have hsc := Real.sin_sq_add_cos_sq μ
      nlinarith
    have hstep1 : vecNormSq ((expBlockZ μ₁ A₁).mulVec v) ≤ vecNormSq v := by
      rw [hZ]
      unfold vecNormSq
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    set u := (expBlockZ μ₁ A₁).mulVec v
    set w := (expBlockY μ₂ A₂).mulVec u
    have hmul : (expBlockR μ₁ μ₂ μ₃ A₁ A₂ A₃).mulVec v = (expBlockZ μ₃ A₃).mulVec w := by
      unfold expBlockR
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hmul, hZ]
    have hw0 : w 0 = A₂ * (Real.cos μ₂ * u 0 - Real.sin μ₂ * u 1) := by
      dsimp only [w, expBlockY]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have hw1 : w 1 = A₂ * (Real.sin μ₂ * u 0 + Real.cos μ₂ * u 1) := by
      dsimp only [w, expBlockY]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      ring
    have hw2 : w 2 = u 2 := by
      dsimp only [w, expBlockY]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hA2_nn : 0 ≤ A₂ ^ 2 := sq_nonneg A₂
    have hA3_le1 : A₃ ^ 2 ≤ 1 := le_trans hA3 hc1
    have hc_nn : 0 ≤ c := le_trans hA2_nn hA2
    have hsc2 := Real.sin_sq_add_cos_sq μ₂
    have hu_eq : (w 0) ^ 2 + (w 1) ^ 2 = A₂ ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) := by
      rw [hw0, hw1]; nlinarith
    have hmain : (w 0) ^ 2 + A₃ ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) ≤ c * vecNormSq u := by
      unfold vecNormSq
      simp only [Fin.sum_univ_three]
      rw [hw2]
      have h1 : (w 0) ^ 2 + A₃ ^ 2 * (w 1) ^ 2 ≤ c * ((u 0) ^ 2 + (u 1) ^ 2) := by
        calc
          (w 0) ^ 2 + A₃ ^ 2 * (w 1) ^ 2
            ≤ (w 0) ^ 2 + 1 * (w 1) ^ 2 := by nlinarith [sq_nonneg (w 1)]
          _ = A₂ ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) := by linarith
          _ ≤ c * ((u 0) ^ 2 + (u 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hA2 (by positivity)
      have h2 : A₃ ^ 2 * (u 2) ^ 2 ≤ c * (u 2) ^ 2 :=
        mul_le_mul_of_nonneg_right hA3 (sq_nonneg _)
      linarith
    exact le_trans hmain (mul_le_mul_of_nonneg_left hstep1 hc_nn)
  · intro d c hc L T H α hT hH
    have hfold : ∀ (ls : List (Fin L)) (v : Fin d → ℝ),
        vecNormSq (ls.foldl (fun w l => H l (T l w)) v) ≤ c ^ ls.length * vecNormSq v := by
      intro ls
      induction ls with
      | nil => intro v; simp
      | cons hd tl ih =>
        intro v
        simp only [List.foldl_cons, List.length_cons, pow_succ]
        calc
          vecNormSq (tl.foldl (fun w l => H l (T l w)) (H hd (T hd v)))
            ≤ c ^ tl.length * vecNormSq (H hd (T hd v)) := ih _
          _ = c ^ tl.length * vecNormSq (T hd v) := by rw [hH hd]
          _ ≤ c ^ tl.length * (c * vecNormSq v) :=
            mul_le_mul_of_nonneg_left (hT hd v) (pow_nonneg hc _)
          _ = c ^ tl.length * c * vecNormSq v := by ring
    simpa only [List.length_finRange] using hfold (List.finRange L) α

/-! ## Section 3: Binary-Digit Approximation (Thm D.5) & Theorem 3.2 Counterexample (`e001`) -/

/-- Index type `Fin 3 × Fin 3` for the 9D two-copy Bloch space `ℝ³ ⊗ ℝ³` in `{X, Y, Z}` order
(`0 = X, 1 = Y, 2 = Z`). -/
abbrev BlochPair := Fin 3 × Fin 3

/-- Parametric `9 × 9` matrix for `E[R_z(x) ⊗ R_z(x)]` in terms of `a = E[cos x]`, `b = E[cos 2x]`. -/
noncomputable def kronExpZMat (a b : ℝ) : Matrix BlochPair BlochPair ℝ :=
  Matrix.of fun p q =>
    match p.1.val, p.2.val, q.1.val, q.2.val with
    | 2, 2, 2, 2 => 1
    | 0, 2, 0, 2 | 1, 2, 1, 2 | 2, 0, 2, 0 | 2, 1, 2, 1 => a
    | 0, 0, 0, 0 | 1, 1, 1, 1 | 0, 1, 0, 1 | 1, 0, 1, 0 => (1 + b) / 2
    | 0, 0, 1, 1 | 1, 1, 0, 0 => (1 - b) / 2
    | 0, 1, 1, 0 | 1, 0, 0, 1 => -((1 - b) / 2)
    | _, _, _, _ => 0

/-- Parametric `9 × 9` matrix for `E[R_y(x) ⊗ R_y(x)]` in terms of `a = E[cos x]`, `b = E[cos 2x]`. -/
noncomputable def kronExpYMat (a b : ℝ) : Matrix BlochPair BlochPair ℝ :=
  Matrix.of fun p q =>
    match p.1.val, p.2.val, q.1.val, q.2.val with
    | 1, 1, 1, 1 => 1
    | 0, 1, 0, 1 | 2, 1, 2, 1 | 1, 0, 1, 0 | 1, 2, 1, 2 => a
    | 0, 0, 0, 0 | 2, 2, 2, 2 | 0, 2, 0, 2 | 2, 0, 2, 0 => (1 + b) / 2
    | 0, 0, 2, 2 | 2, 2, 0, 0 => (1 - b) / 2
    | 0, 2, 2, 0 | 2, 0, 0, 2 => -((1 - b) / 2)
    | _, _, _, _ => 0

/-- Exact expectation `E[R_z(x) ⊗ R_z(x)]` for `x ~ N(0, σ²)`. -/
noncomputable def kronExpZ (s2 : ℝ) : Matrix BlochPair BlochPair ℝ :=
  kronExpZMat (Real.exp (-(s2 / 2))) (Real.exp (-(2 * s2)))

/-- Exact expectation `E[R_y(x) ⊗ R_y(x)]` for `x ~ N(0, σ²)`. -/
noncomputable def kronExpY (s2 : ℝ) : Matrix BlochPair BlochPair ℝ :=
  kronExpYMat (Real.exp (-(s2 / 2))) (Real.exp (-(2 * s2)))

/-- Single-layer expected two-copy Bloch transfer matrix `M(σ²) = M_z M_y M_z` for
`R(x) = R_z(x₃) R_y(x₂) R_z(x₁)` with i.i.d. `x_i ~ N(0, σ²)`. -/
noncomputable def layerTwoCopyM (s2 : ℝ) : Matrix BlochPair BlochPair ℝ :=
  kronExpZ s2 * kronExpY s2 * kronExpZ s2

/-- Exact expected output `E_x[h_2(x, I)] = ∑_{j=0}^2 (M(σ²)^L)_{(2,j),(j,2)}` for the `N = 1`,
`P = 2`, `H = σ_z` (`h_I = 0`), identity-ansatz `L`-layer re-uploading circuit. -/
noncomputable def repeatedTwoExpectedZ (s2 : ℝ) (L : ℕ) : ℝ :=
  ∑ j : Fin 3, (layerTwoCopyM s2 ^ L) (2, j) (j, 2)

private def vecW0 : BlochPair → ℝ := fun p =>
  match p.1.val, p.2.val with
  | 0, 0 | 1, 1 | 2, 2 => 1
  | _, _ => 0

private def vecU0 : BlochPair → ℝ := fun p =>
  match p.1.val, p.2.val with
  | 1, 2 => 1
  | 2, 1 => -1
  | _, _ => 0

private def vecU1 : BlochPair → ℝ := fun p =>
  match p.1.val, p.2.val with
  | 2, 0 => 1
  | 0, 2 => -1
  | _, _ => 0

private theorem kronExpZMat_sym (a b : ℝ) : (kronExpZMat a b)ᵀ = kronExpZMat a b := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  dsimp only [Matrix.transpose_apply, kronExpZMat, Matrix.of_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> rfl

private theorem kronExpYMat_sym (a b : ℝ) : (kronExpYMat a b)ᵀ = kronExpYMat a b := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  dsimp only [Matrix.transpose_apply, kronExpYMat, Matrix.of_apply]
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;> rfl

private theorem kronExpZMat_mulVec (a b : ℝ) (v : BlochPair → ℝ) (i1 i2 : Fin 3) :
    (kronExpZMat a b).mulVec v (i1, i2) =
      match i1.val, i2.val with
      | 2, 2 => v (2, 2)
      | 0, 2 => a * v (0, 2)
      | 1, 2 => a * v (1, 2)
      | 2, 0 => a * v (2, 0)
      | 2, 1 => a * v (2, 1)
      | 0, 0 => (1 + b) / 2 * v (0, 0) + (1 - b) / 2 * v (1, 1)
      | 1, 1 => (1 - b) / 2 * v (0, 0) + (1 + b) / 2 * v (1, 1)
      | 0, 1 => (1 + b) / 2 * v (0, 1) - (1 - b) / 2 * v (1, 0)
      | 1, 0 => -((1 - b) / 2) * v (0, 1) + (1 + b) / 2 * v (1, 0)
      | _, _ => 0 := by
  fin_cases i1 <;> fin_cases i2 <;>
    (simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      kronExpZMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; ring)

private theorem kronExpYMat_mulVec (a b : ℝ) (v : BlochPair → ℝ) (i1 i2 : Fin 3) :
    (kronExpYMat a b).mulVec v (i1, i2) =
      match i1.val, i2.val with
      | 1, 1 => v (1, 1)
      | 0, 1 => a * v (0, 1)
      | 2, 1 => a * v (2, 1)
      | 1, 0 => a * v (1, 0)
      | 1, 2 => a * v (1, 2)
      | 0, 0 => (1 + b) / 2 * v (0, 0) + (1 - b) / 2 * v (2, 2)
      | 2, 2 => (1 - b) / 2 * v (0, 0) + (1 + b) / 2 * v (2, 2)
      | 0, 2 => (1 + b) / 2 * v (0, 2) - (1 - b) / 2 * v (2, 0)
      | 2, 0 => -((1 - b) / 2) * v (0, 2) + (1 + b) / 2 * v (2, 0)
      | _, _ => 0 := by
  fin_cases i1 <;> fin_cases i2 <;>
    (simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      kronExpYMat, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; ring)

private theorem kronExpYMat_psd (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (v : BlochPair → ℝ) :
    0 ≤ dotProduct v ((kronExpYMat a b).mulVec v) := by
  have hexp : dotProduct v ((kronExpYMat a b).mulVec v) =
      (v (1, 1)) ^ 2 +
      a * ((v (0, 1)) ^ 2 + (v (1, 0)) ^ 2 + (v (1, 2)) ^ 2 + (v (2, 1)) ^ 2) +
      (1 / 2 : ℝ) * (v (0, 0) + v (2, 2)) ^ 2 + (b / 2) * (v (0, 0) - v (2, 2)) ^ 2 +
      (b / 2) * (v (0, 2) + v (2, 0)) ^ 2 + (1 / 2 : ℝ) * (v (0, 2) - v (2, 0)) ^ 2 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, kronExpYMat_mulVec,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    ring
  rw [hexp]
  positivity

private theorem kronExpZMat_eigens (a b : ℝ) :
    (kronExpZMat a b).mulVec vecW0 = vecW0 ∧
    (kronExpZMat a b).mulVec vecU0 = a • vecU0 ∧
    (kronExpZMat a b).mulVec vecU1 = a • vecU1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [kronExpZMat_mulVec, vecW0, Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [kronExpZMat_mulVec, Pi.smul_apply, smul_eq_mul, vecU0,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [kronExpZMat_mulVec, Pi.smul_apply, smul_eq_mul, vecU1,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring

private theorem kronExpYMat_eigens (a b : ℝ) :
    (kronExpYMat a b).mulVec vecW0 = vecW0 ∧
    (kronExpYMat a b).mulVec vecU0 = a • vecU0 ∧
    (kronExpYMat a b).mulVec vecU1 = (1 : ℝ) • vecU1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [kronExpYMat_mulVec, vecW0, Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [kronExpYMat_mulVec, Pi.smul_apply, smul_eq_mul, vecU0,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring
  · ext ⟨i1, i2⟩
    fin_cases i1 <;> fin_cases i2 <;>
      simp only [kronExpYMat_mulVec, Pi.smul_apply, smul_eq_mul, vecU1,
        Fin.val_zero, Fin.val_one, Fin.val_two] <;> ring

/-- **Theorem 3 (Binary-Digit Approximation Lemma D.4 & Thm D.5 + Confirmed Counterexample `e001`
Refuting Theorem 3.2 / Theorem D.6)**:
(i) **Lemma D.4 & Theorem D.5**: `2 |sin((φ₁ - φ₂)/2)| ≤ |φ₁ - φ₂|` for all `φ₁, φ₂ : ℝ`, and
    whenever `3 * P * L * N ≤ δ * 2^q` (`δ > 0`), the total truncation error `3 P L N · 2^{-q} ≤ δ`.
(ii) **Confirmed Counterexample `e001` to Theorem 3.2 / Theorem D.6**:
     For `N = 1`, `P = 2`, `H = σ_z` (`h_I = 0`), identity trainable gates `U_{p,l} = I`, and
     i.i.d. `x_{l,i} ~ N(0, σ²)` (`σ² > 0`):
     - For ALL `L : ℕ` and `σ² > 0`,
       `repeatedTwoExpectedZ σ² L ≥ 1 / 3 - (1 / 2) * (Real.exp (-(L * σ²)) + Real.exp (-(3 / 2 * (L * σ²))))`;
     - Consequently, for EVERY `ε ∈ (0, 1/4]`, EVERY `σ² > 0`, and EVERY `L : ℕ` satisfying
       Theorem 3.2's depth condition `(1 + 2) * log 2 + 2 * log (1 / ε) ≤ L * σ²`,
       `|repeatedTwoExpectedZ σ² L - 0| > ε`, refuting the literal claim of Theorem 3.2 / D.6.
       (The App. D proof flaw is treating the approximating-circuit observable
       `H' = V₂†⋯V_P† H V_P⋯V₂` as a data-independent working-qubit observable, ignoring its
       correlation with the auxiliary data register `|x̃⟩`.) -/
theorem repeated_upload_approx_and_thm32_counterexample :
    (∀ φ₁ φ₂ : ℝ, 2 * |Real.sin ((φ₁ - φ₂) / 2)| ≤ |φ₁ - φ₂|) ∧
    (∀ (P L N q : ℕ) (δ : ℝ), 0 < δ →
      ((3 * P * L * N : ℕ) : ℝ) ≤ δ * (2 : ℝ) ^ q →
      ((3 * P * L * N : ℕ) : ℝ) / (2 : ℝ) ^ q ≤ δ) ∧
    (∀ (s2 : ℝ) (L : ℕ), 0 < s2 →
      (1 / 3 : ℝ) - (1 / 2 : ℝ) * (Real.exp (-((L : ℝ) * s2)) + Real.exp (-((3 / 2 : ℝ) * ((L : ℝ) * s2)))) ≤
        repeatedTwoExpectedZ s2 L) ∧
    (∀ (ε s2 : ℝ) (L : ℕ), 0 < ε → ε ≤ 1 / 4 → 0 < s2 →
      (3 : ℝ) * Real.log 2 + 2 * Real.log (1 / ε) ≤ (L : ℝ) * s2 →
      ε < |repeatedTwoExpectedZ s2 L - 0|) := by
  have hsym_psd_pow : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ),
      Aᵀ = A → (∀ v : n → ℝ, 0 ≤ dotProduct v (A.mulVec v)) →
      ∀ (k : ℕ), (A ^ k)ᵀ = A ^ k ∧ (∀ v : n → ℝ, 0 ≤ dotProduct v ((A ^ k).mulVec v)) := by
    intro n _ _ A hsym hpsd k
    have htr : ∀ m : ℕ, (A ^ m)ᵀ = A ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        conv_lhs => rw [pow_succ]
        rw [Matrix.transpose_mul, ih, hsym, ← pow_succ']
    refine ⟨htr k, ?_⟩
    intro v
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hpow : A ^ (m + m) = (A ^ m)ᵀ * A ^ m := by
        rw [htr m, pow_add]
      rw [hpow, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    · have hpow : A ^ (2 * m + 1) = (A ^ m)ᵀ * A * A ^ m := by
        rw [htr m]
        calc
          A ^ (2 * m + 1) = A ^ m * A ^ (m + 1) := by rw [← pow_add]; congr 1; omega
          _ = A ^ m * (A * A ^ m) := by rw [pow_succ']
          _ = A ^ m * A * A ^ m := by rw [Matrix.mul_assoc]
      rw [hpow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
      exact hpsd ((A ^ m).mulVec v)
  have heigen_pow : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
      (lam : ℝ) (u : n → ℝ), A.mulVec u = lam • u →
      ∀ k : ℕ, (A ^ k).mulVec u = lam ^ k • u := by
    intro n _ _ A lam u hu k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hu, smul_smul, pow_succ',
        mul_comm]
  have hbound : ∀ (s2 : ℝ) (L : ℕ), 0 < s2 →
      (1 / 3 : ℝ) - (1 / 2 : ℝ) * (Real.exp (-((L : ℝ) * s2)) + Real.exp (-((3 / 2 : ℝ) * ((L : ℝ) * s2)))) ≤
        repeatedTwoExpectedZ s2 L := by
    intro s2 L _hs2
    set a := Real.exp (-(s2 / 2))
    set b := Real.exp (-(2 * s2))
    have hMz_sym := kronExpZMat_sym a b
    have hMy_sym := kronExpYMat_sym a b
    have hMy_psd := kronExpYMat_psd a b (Real.exp_pos _) (Real.exp_pos _)
    obtain ⟨hMz_w0, hMz_u0, hMz_u1⟩ := kronExpZMat_eigens a b
    obtain ⟨hMy_w0, hMy_u0, hMy_u1⟩ := kronExpYMat_eigens a b
    have hM_sym : (layerTwoCopyM s2)ᵀ = layerTwoCopyM s2 := by
      unfold layerTwoCopyM kronExpZ kronExpY
      rw [Matrix.transpose_mul, Matrix.transpose_mul, hMz_sym, hMy_sym, Matrix.mul_assoc]
    have hM_psd : ∀ v : BlochPair → ℝ, 0 ≤ dotProduct v ((layerTwoCopyM s2).mulVec v) := by
      intro v
      unfold layerTwoCopyM kronExpZ kronExpY
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
      have hT : v ᵥ* kronExpZMat a b = (kronExpZMat a b).mulVec v := by
        rw [← Matrix.vecMul_transpose, hMz_sym]
      rw [hT]
      exact hMy_psd ((kronExpZMat a b).mulVec v)
    have hML := hsym_psd_pow (layerTwoCopyM s2) hM_sym hM_psd L
    have hML_sym : (layerTwoCopyM s2 ^ L)ᵀ = layerTwoCopyM s2 ^ L := hML.1
    have hML_psd : ∀ v : BlochPair → ℝ, 0 ≤ dotProduct v ((layerTwoCopyM s2 ^ L).mulVec v) := hML.2
    have hM_w0 : (layerTwoCopyM s2).mulVec vecW0 = (1 : ℝ) • vecW0 := by
      unfold layerTwoCopyM kronExpZ kronExpY
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMz_w0, hMy_w0, hMz_w0, one_smul]
    have hM_u0 : (layerTwoCopyM s2).mulVec vecU0 = a ^ 3 • vecU0 := by
      unfold layerTwoCopyM kronExpZ kronExpY
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMz_u0, Matrix.mulVec_smul, hMy_u0,
        smul_smul, Matrix.mulVec_smul, hMz_u0, smul_smul]
      congr 1; ring
    have hM_u1 : (layerTwoCopyM s2).mulVec vecU1 = a ^ 2 • vecU1 := by
      unfold layerTwoCopyM kronExpZ kronExpY
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMz_u1, Matrix.mulVec_smul, hMy_u1,
        smul_smul, mul_one, Matrix.mulVec_smul, hMz_u1, smul_smul]
      congr 1; ring
    have hML_w0 : (layerTwoCopyM s2 ^ L).mulVec vecW0 = vecW0 := by
      simpa using heigen_pow (layerTwoCopyM s2) 1 vecW0 hM_w0 L
    have hML_u0 : (layerTwoCopyM s2 ^ L).mulVec vecU0 = (a ^ 3) ^ L • vecU0 :=
      heigen_pow (layerTwoCopyM s2) (a ^ 3) vecU0 hM_u0 L
    have hML_u1 : (layerTwoCopyM s2 ^ L).mulVec vecU1 = (a ^ 2) ^ L • vecU1 :=
      heigen_pow (layerTwoCopyM s2) (a ^ 2) vecU1 hM_u1 L
    -- Symmetric vectors v2, s1, s0
    let e22 : BlochPair → ℝ := fun p => if p = (2, 2) then 1 else 0
    let e20 : BlochPair → ℝ := fun p => if p = (2, 0) then 1 else 0
    let e02 : BlochPair → ℝ := fun p => if p = (0, 2) then 1 else 0
    let e21 : BlochPair → ℝ := fun p => if p = (2, 1) then 1 else 0
    let e12 : BlochPair → ℝ := fun p => if p = (1, 2) then 1 else 0
    let v2 : BlochPair → ℝ := fun p => e22 p - (1 / 3 : ℝ) * vecW0 p
    let s1 : BlochPair → ℝ := fun p => (1 / 2 : ℝ) * (e20 p + e02 p)
    let s0 : BlochPair → ℝ := fun p => (1 / 2 : ℝ) * (e12 p + e21 p)
    -- Symmetry helper: dot x (ML *ᵥ y) = dot y (ML *ᵥ x)
    have hdot_sym : ∀ x y : BlochPair → ℝ,
        dotProduct x ((layerTwoCopyM s2 ^ L).mulVec y) =
          dotProduct y ((layerTwoCopyM s2 ^ L).mulVec x) := by
      intro x y
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hML_sym]
    -- Entry extraction: ML (i,j) (k,l) = dot e_{ij} (ML *ᵥ e_{kl})
    have hentry : ∀ (p q : BlochPair),
        (layerTwoCopyM s2 ^ L) p q =
          dotProduct (fun r => if r = p then (1 : ℝ) else 0)
            ((layerTwoCopyM s2 ^ L).mulVec (fun r => if r = q then (1 : ℝ) else 0)) := by
      intro p q
      simp [dotProduct, Matrix.mulVec]
    -- Term j = 2: ML (2,2) (2,2) = 1/3 + dot v2 (ML *ᵥ v2)
    have ht2 : (layerTwoCopyM s2 ^ L) (2, 2) (2, 2) =
        (1 / 3 : ℝ) + dotProduct v2 ((layerTwoCopyM s2 ^ L).mulVec v2) := by
      have hv2_orth : dotProduct v2 vecW0 = 0 := by
        simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, v2, e22, vecW0]; ring
      have hw0_norm : dotProduct vecW0 vecW0 = 3 := by
        simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, vecW0]; ring
      have he22_eq : e22 = v2 + (1 / 3 : ℝ) • vecW0 := by
        ext p; simp [v2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hentry (2, 2) (2, 2)]
      change dotProduct e22 ((layerTwoCopyM s2 ^ L).mulVec e22) = _
      rw [he22_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hML_w0,
        add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, hdot_sym vecW0 v2, hML_w0, hv2_orth, hw0_norm]
      simp only [smul_eq_mul]
      ring
    -- Term j = 0: ML (2,0) (0,2) = dot s1 (ML *ᵥ s1) - (1/2) (a²)^L
    have ht0 : (layerTwoCopyM s2 ^ L) (2, 0) (0, 2) =
        dotProduct s1 ((layerTwoCopyM s2 ^ L).mulVec s1) - (1 / 2 : ℝ) * (a ^ 2) ^ L := by
      have hs1_orth : dotProduct s1 vecU1 = 0 := by
        simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, s1, e20, e02, vecU1]
      have hu1_norm : dotProduct vecU1 vecU1 = 2 := by
        simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, vecU1]; ring
      have he20_eq : e20 = s1 + (1 / 2 : ℝ) • vecU1 := by
        ext ⟨i1, i2⟩
        fin_cases i1 <;> fin_cases i2 <;> (simp [s1, e20, e02, vecU1]; try norm_num)
      have he02_eq : e02 = s1 + (-(1 / 2 : ℝ)) • vecU1 := by
        ext ⟨i1, i2⟩
        fin_cases i1 <;> fin_cases i2 <;> (simp [s1, e20, e02, vecU1]; try norm_num)
      rw [hentry (2, 0) (0, 2)]
      change dotProduct e20 ((layerTwoCopyM s2 ^ L).mulVec e02) = _
      rw [he20_eq, he02_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hML_u1,
        add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        hdot_sym vecU1 s1, hML_u1, dotProduct_smul, hs1_orth, hu1_norm]
      simp only [smul_eq_mul]
      ring
    -- Term j = 1: ML (2,1) (1,2) = dot s0 (ML *ᵥ s0) - (1/2) (a³)^L
    have ht1 : (layerTwoCopyM s2 ^ L) (2, 1) (1, 2) =
        dotProduct s0 ((layerTwoCopyM s2 ^ L).mulVec s0) - (1 / 2 : ℝ) * (a ^ 3) ^ L := by
      have hs0_orth : dotProduct s0 vecU0 = 0 := by
        simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, s0, e12, e21, vecU0]
      have hu0_norm : dotProduct vecU0 vecU0 = 2 := by
        simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three, vecU0]; ring
      have he21_eq : e21 = s0 + (-(1 / 2 : ℝ)) • vecU0 := by
        ext ⟨i1, i2⟩
        fin_cases i1 <;> fin_cases i2 <;> (simp [s0, e12, e21, vecU0]; try norm_num)
      have he12_eq : e12 = s0 + (1 / 2 : ℝ) • vecU0 := by
        ext ⟨i1, i2⟩
        fin_cases i1 <;> fin_cases i2 <;> (simp [s0, e12, e21, vecU0]; try norm_num)
      rw [hentry (2, 1) (1, 2)]
      change dotProduct e21 ((layerTwoCopyM s2 ^ L).mulVec e12) = _
      rw [he21_eq, he12_eq, Matrix.mulVec_add, Matrix.mulVec_smul, hML_u0,
        add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
        hdot_sym vecU0 s0, hML_u0, dotProduct_smul, hs0_orth, hu0_norm]
      simp only [smul_eq_mul]
      ring
    have ha2L : (a ^ 2) ^ L = Real.exp (-((L : ℝ) * s2)) := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    have ha3L : (a ^ 3) ^ L = Real.exp (-((3 / 2 : ℝ) * ((L : ℝ) * s2))) := by
      rw [← pow_mul, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    unfold repeatedTwoExpectedZ
    rw [Fin.sum_univ_three, ht0, ht1, ht2, ha2L, ha3L]
    linarith [hML_psd v2, hML_psd s1, hML_psd s0]
  refine ⟨?_, ?_, hbound, ?_⟩
  · intro φ₁ φ₂
    have hsin : |Real.sin ((φ₁ - φ₂) / 2)| ≤ |(φ₁ - φ₂) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
    linarith
  · intro P L N q δ hδ hle
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)).mpr hle
  · intro ε s2 L hε hε_le hs2 hL
    have hexp1 : Real.exp (-((L : ℝ) * s2)) ≤ ε ^ 2 / 8 := by
      have h1 : Real.exp (-((L : ℝ) * s2)) ≤
          Real.exp (-((3 : ℝ) * Real.log 2 + 2 * Real.log (1 / ε))) :=
        Real.exp_le_exp.mpr (by linarith)
      have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
      have harg : -((3 : ℝ) * Real.log 2 + 2 * Real.log (1 / ε)) = Real.log (ε ^ 2 / 8) := by
        rw [hlog_inv]
        conv_rhs =>
          rw [Real.log_div (by positivity) (by norm_num),
            show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
        push_cast; ring
      rw [harg, Real.exp_log (by positivity)] at h1
      exact h1
    have hLs2_nn : 0 ≤ (L : ℝ) * s2 := mul_nonneg (Nat.cast_nonneg L) hs2.le
    have hexp2 : Real.exp (-((3 / 2 : ℝ) * ((L : ℝ) * s2))) ≤ Real.exp (-((L : ℝ) * s2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlb := hbound s2 L hs2
    have hpos_val : ε < repeatedTwoExpectedZ s2 L := by nlinarith
    rw [sub_zero]
    exact lt_of_lt_of_le hpos_val (le_abs_self _)

/-! ## Section 4: Prediction-Error Bounds (Sec. 3.3 Prop. 3.3 & App. E Props. E.1–E.2) -/

/-- **Theorem 4 (Binary Classification & Regression Prediction-Error Bounds, Prop. 3.3 / Apps. E.1–E.2)**:
For any finite probability distribution `w : Fin M → ℝ` (`w_m ≥ 0`, `∑ w_m = 1`):
(i) **Proposition E.1 (Classification)**: For hypothesis `h : Fin M → ℝ` with `∀ m, h m ∈ [0, 1]`,
    defining `R_C = ∑ w_m |1 - h_m|` and `Eh = ∑ w_m h_m`, if `|Eh - 1/2| ≤ ε` then
    `|R_C - 1/2| ≤ ε`.
(ii) **Proposition E.2 (Regression)**: For target `f : Fin M → ℝ` and hypothesis `h : Fin M → ℝ`,
     defining `R_L = ∑ w_m |f_m - h_m|`, `Ef = ∑ w_m f_m`, and `Eh = ∑ w_m h_m`,
     if `|Eh| ≤ ε` then `|Ef| - ε ≤ R_L` (and hence `Ef - ε ≤ R_L`). -/
theorem prediction_error_bounds_prop33 :
    (∀ {M : ℕ} (w h : Fin M → ℝ) (ε : ℝ),
      (∀ m, 0 ≤ w m) → (∑ m : Fin M, w m) = 1 →
      (∀ m, 0 ≤ h m ∧ h m ≤ 1) →
      |(∑ m : Fin M, w m * h m) - 1 / 2| ≤ ε →
      |(∑ m : Fin M, w m * |1 - h m|) - 1 / 2| ≤ ε) ∧
    (∀ {M : ℕ} (w f h : Fin M → ℝ) (ε : ℝ),
      (∀ m, 0 ≤ w m) →
      |∑ m : Fin M, w m * h m| ≤ ε →
      |∑ m : Fin M, w m * f m| - ε ≤ ∑ m : Fin M, w m * |f m - h m| ∧
      (∑ m : Fin M, w m * f m) - ε ≤ ∑ m : Fin M, w m * |f m - h m|) := by
  refine ⟨?_, ?_⟩
  · intro M w h ε _hw hsum hh hclose
    have hRC : (∑ m : Fin M, w m * |1 - h m|) = 1 - ∑ m : Fin M, w m * h m := by
      have hterm : ∀ m : Fin M, w m * |1 - h m| = w m - w m * h m := by
        intro m
        rw [abs_of_nonneg (by linarith [(hh m).2])]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, hsum]
    rw [hRC]
    have hsym : 1 - (∑ m : Fin M, w m * h m) - 1 / 2 = -((∑ m : Fin M, w m * h m) - 1 / 2) := by ring
    rw [hsym, abs_neg]
    exact hclose
  · intro M w f h ε hw hEh
    have htri : |∑ m : Fin M, w m * f m| - |∑ m : Fin M, w m * h m| ≤
        |∑ m : Fin M, w m * (f m - h m)| := by
      have hsplit : (∑ m : Fin M, w m * f m) - (∑ m : Fin M, w m * h m) =
          ∑ m : Fin M, w m * (f m - h m) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [← hsplit]
      exact abs_sub_abs_le_abs_sub _ _
    have hjensen : |∑ m : Fin M, w m * (f m - h m)| ≤ ∑ m : Fin M, w m * |f m - h m| := by
      calc
        |∑ m : Fin M, w m * (f m - h m)|
          ≤ ∑ m : Fin M, |w m * (f m - h m)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ m : Fin M, w m * |f m - h m| := by
            refine Finset.sum_congr rfl fun m _ => by rw [abs_mul, abs_of_nonneg (hw m)]
    have hmain : |∑ m : Fin M, w m * f m| - ε ≤ ∑ m : Fin M, w m * |f m - h m| := by linarith
    exact ⟨hmain, by linarith [le_abs_self (∑ m : Fin M, w m * f m)]⟩

end QatlibQuantumMachineLearning.Papers.DeepReup25
