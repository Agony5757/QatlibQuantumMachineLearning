module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# On the Expressivity of Embedding Quantum Kernels (`EmbQKExpr24`)

Formalizes the core mathematical, embedding, composition-kernel, and audit results of
E. Gil-Fuster, J. Eisert, and V. Dunjko,
"On the expressivity of embedding quantum kernels" (`arXiv:2309.14419v2`):

1. **Algorithm 1 Signed-Pauli Mixture, Density-Matrix Validity, Exact Inner Product & Pure-State Audit `e001`
   (§IV, Algorithm 1, Lemmas 2–3, Theorem 1, Eqs. 11–17 & App. B)**:
   - Explicit `n`-qubit Pauli words `pauliWord : (Fin n → Fin 4) → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ`
     satisfying Hermiticity, involution (`P^2 = 1`), and trace orthogonality (`tr(P_w P_v) = 2^n δ_{w,v}`);
   - Every Algorithm 1 branch `ρ_{w,s} = (1 / 2^n) • (I + s P_w)` (`s ∈ {-1, 1}`, `w ≠ 0`) is a
     valid density matrix (`PosSemidef`, `trace = 1`), and for any `ℓ¹`-normalized real feature vector
     `r` (`∑_{w ≠ 0} |r w| = 1`), the classical mixture `∑_{w ≠ 0} |r w| • ρ_{w, sign(r w)}` equals
     `ρ_r = (1 / 2^n) • (I + ∑_{w ≠ 0} (r w) • P_w)`, is `PosSemidef` with `trace = 1`, and satisfies
     Lemma 3's exact affine recovery `2^n * tr(ρ_r * ρ_{r'}) - 1 = ∑_{w ≠ 0} r w * r' w`;
   - **Confirmed Erratum `e001` (§IV p. 7 pure-state claim)**: for every `n ≥ 1` and non-identity
     Pauli word `w ≠ 0`, `tr(ρ_{w,±}^2) = 1 / 2^(n - 1)`, so for all `n ≥ 2`, `tr(ρ_{w,±}^2) < 1`
     (it is the maximally mixed rank-`2^(n-1)` eigenspace projector, not a single pure eigenstate);
   - Exact Theorem 1 pointwise/a.e. approximation transfer from finite-dimensional feature maps.
2. **Lemma 7 `ℓ²`-to-`ℓ¹` Renormalization Gadget, RFF Factor Bounds & Lemma D.1 Variance Audit `e002`
   (§V, Lemma 7, Corollaries 6 & 8, Eqs. 25–29 & App. D Lemma D.1)**:
   - Exact renormalization identity `‖r‖₁ ‖r'‖₁ (2^n tr(ρ_{r̃} ρ_{r̃'}) - 1) = ⟨r, r'⟩` for non-zero
     `r, r'`; exact norm sandwich `1 ≤ ‖r‖₁ ≤ √M` whenever `‖r‖₂ = 1`, specialized to the RFF vector
     `z(x)` (`‖z(x)‖₂ = 1`, `g(x) = ‖z(x)‖₁ ∈ [1, √D]`);
   - **Confirmed Erratum `e002` (App. D Lemma D.1 Eqs. D11, D17–D19)**: for the Gaussian kernel
     `k(Δ) = exp(-‖Δ‖² / (2 σ²))`, the negative second derivative at `0` along each coordinate is
     `1 / σ²` (giving spectral variance `σ_p² = d / σ²`), refuting Lemma D.1's stated `d / σ`
     (witnessed at `d = 1, σ = 2`: `1 / 4 ≠ 1 / 2`).
3. **Composition Kernels, Hardness Reduction, Projected Quantum Kernel & Complex-Entry Audit `e003`
   (§VI, Propositions 9–11, Eqs. 30–35 & App. D Eq. D24)**:
   - Separates the algebraic RFF trigonometric identity
     `(2 / D) ∑_j (cos⟨ω_j, f(x)⟩ cos⟨ω_j, f(x')⟩ + sin⟨ω_j, f(x)⟩ sin⟨ω_j, f(x')⟩) = (1 / m) ∑_j cos⟨ω_j, f(x) - f(x')⟩`
     from Fourier-sampling and estimation access assumptions;
   - Exact Proposition 10 reduction: `exp(-‖(f₁(x₁), 0, …) - 0‖²) = exp(-f₁(x₁)²)` with exact inverse
     recovery `f₁(x₁) = √(-log y)` for `f₁(x₁) ≥ 0`;
   - **Confirmed Erratum `e003` (App. D Prop. 11 Eq. D24)**: proves the exact Frobenius squared distance
     equals the real Euclidean squared distance of `(Re ρ, Im ρ)` (`2 ∑_k d_k²` real coordinates) and
     for single-qubit Hermitian matrices equals `(1/2) ‖b(ρ) - b(σ)‖₂²` in `3N` real Bloch coordinates,
     and refutes Eq. (D24)'s un-conjugated `(ρ_{m,n} - ρ'_{m,n})²` using `ρ = (I + Y)/2, ρ' = (I - Y)/2`
     (where the un-conjugated sum evaluates to `-2 < 0` whereas `‖ρ - ρ'‖_F² = 2 > 0`).

Each confirmed erratum is witnessed by its own theorem (`alg1_branch_purity_e001`,
`lemmaD1_gaussian_spectral_variance_e002`, `eqD24_unconjugated_sum_e003`), kept separate from the
theorems that prove the paper's original claims.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.EmbQKExpr24

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ## Section 1: Explicit `n`-Qubit Pauli Basis, Algorithm 1 Mixture & Pure-State Audit `e001` -/

/-- Single-qubit Pauli matrices indexed by `Fin 4`: `0 = I`, `1 = X`, `2 = Y`, `3 = Z`. -/
def singlePauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => !![1, 0; 0, 1]
  | ⟨1, _⟩ => !![0, 1; 1, 0]
  | ⟨2, _⟩ => !![0, -Complex.I; Complex.I, 0]
  | ⟨3, _⟩ => !![1, 0; 0, -1]

/-- `n`-qubit Pauli word `P_w = ⨂_{k=1}^n σ_{w_k}` acting on computational basis `Fin n → Fin 2`. -/
def pauliWord {n : ℕ} (w : Fin n → Fin 4) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun a b => ∏ k : Fin n, singlePauli (w k) (a k) (b k)

/-- Real sign function returning `+1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
noncomputable def realSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

/-- Signed Pauli eigenspace density matrix branch `ρ_{w, s} = (1 / 2^n) • (I + s • P_w)` from Algorithm 1. -/
noncomputable def signedPauliBranch {n : ℕ} (w : Fin n → Fin 4) (s : ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • (1 + (s : ℂ) • pauliWord w)

/-- Algorithm 1 classical mixture state `∑_{w ≠ 0} |r w| • ρ_{w, sign(r w)}`. -/
noncomputable def alg1Mixture {n : ℕ} (r : (Fin n → Fin 4) → ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4),
    ((|r w| : ℝ) : ℂ) • signedPauliBranch w (realSign (r w))

/-- Closed-form Pauli-embedded density matrix `ρ_r = (1 / 2^n) • (I + ∑_{w ≠ 0} (r w) • P_w)` (Eq. 13). -/
noncomputable def pauliEmbedState {n : ℕ} (r : (Fin n → Fin 4) → ℝ) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ •
    (1 + ∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4), (r w : ℂ) • pauliWord w)

private lemma singlePauli_conjTranspose (j : Fin 4) : (singlePauli j)ᴴ = singlePauli j := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [singlePauli]

private lemma singlePauli_mul_self (j : Fin 4) : singlePauli j * singlePauli j = 1 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [singlePauli, Matrix.mul_apply, Fin.sum_univ_two]

private lemma singlePauli_trace (j : Fin 4) :
    (singlePauli j).trace = if j = 0 then 2 else 0 := by
  fin_cases j <;> simp [singlePauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  norm_num

private lemma singlePauli_trace_mul (j k : Fin 4) :
    (singlePauli j * singlePauli k).trace = if j = k then 2 else 0 := by
  fin_cases j <;> fin_cases k <;>
    simp [singlePauli, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

private lemma pauliWord_conjTranspose {n : ℕ} (w : Fin n → Fin 4) :
    (pauliWord w)ᴴ = pauliWord w := by
  ext a b
  simp only [Matrix.conjTranspose_apply, pauliWord, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congr_fun (congr_fun (singlePauli_conjTranspose (w k)) (a k)) (b k)
  simpa [Matrix.conjTranspose_apply] using h

private lemma pauliWord_mul_entry {n : ℕ} (w v : Fin n → Fin 4) (a b : Fin n → Fin 2) :
    (pauliWord w * pauliWord v) a b =
      ∏ k : Fin n, (singlePauli (w k) * singlePauli (v k)) (a k) (b k) := by
  simp only [Matrix.mul_apply, pauliWord, Matrix.of_apply]
  have hprod : (∏ k : Fin n, ∑ c : Fin 2, singlePauli (w k) (a k) c * singlePauli (v k) c (b k)) =
      ∑ f : Fin n → Fin 2, ∏ k : Fin n, singlePauli (w k) (a k) (f k) * singlePauli (v k) (f k) (b k) :=
    Fintype.prod_sum (fun k c => singlePauli (w k) (a k) c * singlePauli (v k) c (b k))
  rw [hprod]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_mul_distrib]

private lemma pauliWord_mul_self {n : ℕ} (w : Fin n → Fin 4) :
    pauliWord w * pauliWord w = 1 := by
  ext a b
  rw [pauliWord_mul_entry]
  simp only [singlePauli_mul_self, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, a k ≠ b k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauliWord_trace {n : ℕ} (w : Fin n → Fin 4) :
    (pauliWord w).trace = if w = 0 then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliWord, Matrix.of_apply]
  have hprod : (∏ k : Fin n, ∑ c : Fin 2, singlePauli (w k) c c) =
      ∑ f : Fin n → Fin 2, ∏ k : Fin n, singlePauli (w k) (f k) (f k) :=
    Fintype.prod_sum (fun k c => singlePauli (w k) c c)
  rw [← hprod]
  have htr : ∀ k : Fin n, (∑ c : Fin 2, singlePauli (w k) c c) = if w k = 0 then 2 else 0 := by
    intro k
    simpa [Matrix.trace, Matrix.diag] using singlePauli_trace (w k)
  simp_rw [htr]
  by_cases h : w = 0
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, w k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma pauliWord_trace_mul {n : ℕ} (w v : Fin n → Fin 4) :
    (pauliWord w * pauliWord v).trace = if w = v then (2 : ℂ) ^ n else 0 := by
  simp only [Matrix.trace, Matrix.diag, pauliWord_mul_entry]
  have hprod : (∏ k : Fin n, ∑ c : Fin 2, (singlePauli (w k) * singlePauli (v k)) c c) =
      ∑ f : Fin n → Fin 2, ∏ k : Fin n, (singlePauli (w k) * singlePauli (v k)) (f k) (f k) :=
    Fintype.prod_sum (fun k c => (singlePauli (w k) * singlePauli (v k)) c c)
  rw [← hprod]
  have htr : ∀ k : Fin n,
      (∑ c : Fin 2, (singlePauli (w k) * singlePauli (v k)) c c) =
        if w k = v k then 2 else 0 := by
    intro k
    simpa [Matrix.trace, Matrix.diag] using singlePauli_trace_mul (w k) (v k)
  simp_rw [htr]
  by_cases h : w = v
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, w k ≠ v k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

private lemma signedPauliBranch_psd {n : ℕ} (w : Fin n → Fin 4) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (signedPauliBranch w s).PosSemidef := by
  let A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := 1 + (s : ℂ) • pauliWord w
  have hA_star : Aᴴ = A := by
    simp only [A, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, pauliWord_conjTranspose, RCLike.star_def, Complex.conj_ofReal]
  have hA_sq : Aᴴ * A = (2 : ℂ) • A := by
    rw [hA_star]
    rcases hs with rfl | rfl <;>
      (simp only [A, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, pauliWord_mul_self];
       ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring)
  have hbranch : signedPauliBranch w s = (((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) • (Aᴴ * A) := by
    rw [hA_sq]
    ext a b
    simp only [signedPauliBranch, A, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    rw [pow_succ]
    field_simp [h2n]
  rw [hbranch]
  have hcoeff : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹ := by positivity
  exact (Matrix.posSemidef_conjTranspose_mul_self A).smul hcoeff

private lemma signedPauliBranch_trace {n : ℕ} {w : Fin n → Fin 4} (hw : w ≠ 0) (s : ℝ) :
    (signedPauliBranch w s).trace = 1 := by
  unfold signedPauliBranch
  rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
    pauliWord_trace]
  simp only [hw, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
    Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact inv_mul_cancel₀ h2n

private lemma signedPauliBranch_purity {n : ℕ} {w : Fin n → Fin 4} (hw : w ≠ 0)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (signedPauliBranch w s * signedPauliBranch w s).trace =
      (2 : ℂ) / ((2 : ℂ) ^ n) := by
  unfold signedPauliBranch
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  have hmul : (1 + (s : ℂ) • pauliWord w) * (1 + (s : ℂ) • pauliWord w) =
      (2 : ℂ) • (1 + (s : ℂ) • pauliWord w) := by
    rcases hs with rfl | rfl <;>
      (simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, pauliWord_mul_self];
       ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring)
  rw [hmul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
    pauliWord_trace]
  simp only [hw, ↓reduceIte, smul_eq_mul, mul_zero, add_zero,
    Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Nat.cast_pow, Nat.cast_ofNat]
  have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  field_simp [h2n]

/-- **Confirmed Erratum `e001` (Algorithm 1, §IV p. 7 pure-state claim)**: for every qubit count `n`,
non-identity Pauli word `w ≠ 0` and sign `s ∈ {-1, 1}`, the branch `ρ_{w,s} = (I + s P_w) / 2^n` is a
positive semidefinite unit-trace state whose purity is `tr(ρ_{w,s}^2) = 2 / 2^n`; this equals `1` only
at `n = 1`, and `(tr(ρ_{w,s}^2)).re < 1` for all `n ≥ 2`, so the branch is a rank-`2^(n-1)` mixed
state rather than a single pure eigenstate of `P_w`. -/
theorem alg1_branch_purity_e001 {n : ℕ} (w : Fin n → Fin 4) (s : ℝ) (hw : w ≠ 0)
    (hs : s = 1 ∨ s = -1) :
    (signedPauliBranch w s).PosSemidef ∧
    (signedPauliBranch w s).trace = 1 ∧
    (signedPauliBranch w s * signedPauliBranch w s).trace = (2 : ℂ) / ((2 : ℂ) ^ n) ∧
    (2 ≤ n → ((signedPauliBranch w s * signedPauliBranch w s).trace).re < 1) := by
  refine ⟨signedPauliBranch_psd w hs, signedPauliBranch_trace hw s, signedPauliBranch_purity hw hs, ?_⟩
  intro hn
  rw [signedPauliBranch_purity hw hs]
  have hreal : (((2 : ℂ) / ((2 : ℂ) ^ n))).re = (2 : ℝ) / ((2 : ℝ) ^ n) := by
    have hcast : ((2 : ℂ) / ((2 : ℂ) ^ n)) = (((2 : ℝ) / ((2 : ℝ) ^ n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rw [hreal, div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ n := by
    calc
      (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  linarith

/-- **Theorem 1 (Algorithm 1 Signed-Pauli Mixture, Lemmas 2–3 & Theorem 1 Transfer)**:
For any qubit count `n : ℕ` and any non-identity Pauli feature vectors `r, r' : (Fin n → Fin 4) → ℝ`:
(i) Whenever `∑_{w ≠ 0} |r w| = 1`, Algorithm 1's mixture `alg1Mixture r` equals the closed-form
    state `pauliEmbedState r`, is positive semidefinite (`PosSemidef`), and has `trace = 1`;
(ii) **Lemma 3 exact affine recovery**:
     `2^n * (pauliEmbedState r * pauliEmbedState r').trace - 1 = ∑_{w ≠ 0} (r w * r' w : ℂ)`;
(iii) **Lemma 2 branch validity**: every Algorithm 1 branch `ρ_{w,s} = (I + s P_w) / 2^n` (`w ≠ 0`,
      `s ∈ {-1, 1}`) is positive semidefinite with `trace = 1` (its purity is audited separately in
      `alg1_branch_purity_e001`);
(iv) **Theorem 1 approximation transfer**: if `|k_val - ∑_{w ≠ 0} r w * r' w| < ε`, then
     `|k_val - (2^n * ((pauliEmbedState r * pauliEmbedState r').trace).re - 1)| < ε`. -/
theorem alg1_pauli_mixture_inner_product_and_transfer :
    (∀ {n : ℕ} (r : (Fin n → Fin 4) → ℝ),
      (∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4), |r w|) = 1 →
      alg1Mixture r = pauliEmbedState r ∧
      (pauliEmbedState r).PosSemidef ∧
      (pauliEmbedState r).trace = 1) ∧
    (∀ {n : ℕ} (r r' : (Fin n → Fin 4) → ℝ),
      (2 : ℂ) ^ n * (pauliEmbedState r * pauliEmbedState r').trace - 1 =
        ∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4), ((r w * r' w : ℝ) : ℂ)) ∧
    (∀ {n : ℕ} (w : Fin n → Fin 4) (s : ℝ), w ≠ 0 → (s = 1 ∨ s = -1) →
      (signedPauliBranch w s).PosSemidef ∧
      (signedPauliBranch w s).trace = 1) ∧
    (∀ {n : ℕ} (r r' : (Fin n → Fin 4) → ℝ) (kVal ε : ℝ),
      |kVal - ∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4), r w * r' w| < ε →
      |kVal - ((2 : ℝ) ^ n * ((pauliEmbedState r * pauliEmbedState r').trace).re - 1)| < ε) := by
  have hinner : ∀ {n : ℕ} (r r' : (Fin n → Fin 4) → ℝ),
      (2 : ℂ) ^ n * (pauliEmbedState r * pauliEmbedState r').trace - 1 =
        ∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4), ((r w * r' w : ℝ) : ℂ) := by
    intro n r r'
    let S : Finset (Fin n → Fin 4) := Finset.univ.erase 0
    have h2n : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    let A : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := ∑ w ∈ S, (r w : ℂ) • pauliWord w
    let B : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := ∑ v ∈ S, (r' v : ℂ) • pauliWord v
    have htrA : A.trace = 0 := by
      simp only [A]
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
      rw [Matrix.trace_smul, pauliWord_trace]
      simp [hw0]
    have htrB : B.trace = 0 := by
      simp only [B]
      rw [Matrix.trace_sum]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv0 : v ≠ 0 := (Finset.mem_erase.mp hv).1
      rw [Matrix.trace_smul, pauliWord_trace]
      simp [hv0]
    have htrAB : (A * B).trace = (2 : ℂ) ^ n * ∑ w ∈ S, ((r w * r' w : ℝ) : ℂ) := by
      simp only [A, B, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [Matrix.trace_sum]
      have hterm : ∀ w ∈ S,
          (((r' v : ℂ) • (r w : ℂ) • (pauliWord w * pauliWord v))).trace =
            if w = v then (2 : ℂ) ^ n * ((r v * r' v : ℝ) : ℂ) else 0 := by
        intro w _
        rw [Matrix.trace_smul, Matrix.trace_smul, pauliWord_trace_mul]
        by_cases h : w = v
        · subst h; simp only [↓reduceIte, smul_eq_mul, Complex.ofReal_mul]; ring
        · simp [h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S v]
      simp [hv]
    have htr1 : (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ).trace = (2 : ℂ) ^ n := by
      simp [Matrix.trace_one, Fintype.card_pi, Fintype.card_fin]
    have htr_prod : (pauliEmbedState r * pauliEmbedState r').trace =
        ((2 : ℂ) ^ n)⁻¹ * (1 + ∑ w ∈ S, ((r w * r' w : ℝ) : ℂ)) := by
      change ((((2 : ℂ) ^ n)⁻¹ • (1 + A)) * (((2 : ℂ) ^ n)⁻¹ • (1 + B))).trace = _
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      have hexp : (1 + A) * (1 + B) = 1 + B + A + A * B := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
        abel
      rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr1, htrB, htrA, htrAB]
      field_simp [h2n]
      ring
    rw [htr_prod]
    field_simp [h2n]
    ring
  refine ⟨?_, hinner, ?_, ?_⟩
  · intro n r hnorm1
    let S : Finset (Fin n → Fin 4) := Finset.univ.erase 0
    have heq : alg1Mixture r = pauliEmbedState r := by
      unfold alg1Mixture pauliEmbedState signedPauliBranch
      have hterm : ∀ w ∈ S,
          ((|r w| : ℝ) : ℂ) • (((2 : ℂ) ^ n)⁻¹ • (1 + (realSign (r w) : ℂ) • pauliWord w)) =
            ((2 : ℂ) ^ n)⁻¹ • (((|r w| : ℝ) : ℂ) • (1 : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) +
              (r w : ℂ) • pauliWord w) := by
        intro w _
        have habs_sign : |r w| * realSign (r w) = r w := by
          unfold realSign
          by_cases h : 0 ≤ r w
          · simp [h, abs_of_nonneg h]
          · push Not at h; simp [not_le.mpr h, abs_of_neg h]
        rw [smul_comm, smul_add, smul_smul]
        congr 1; congr 1
        rw [← Complex.ofReal_mul, habs_sign]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hsum_abs : (∑ w ∈ S, ((|r w| : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_sum, hnorm1, Complex.ofReal_one]
      rw [hsum_abs, one_smul]
    have hpsd : (alg1Mixture r).PosSemidef := by
      unfold alg1Mixture
      refine Finset.sum_induction
        (f := fun w => ((|r w| : ℝ) : ℂ) • signedPauliBranch w (realSign (r w)))
        (p := fun M : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero ?_
      intro w _
      have hs : realSign (r w) = 1 ∨ realSign (r w) = -1 := by
        unfold realSign; split_ifs <;> simp
      simpa [Complex.real_smul] using (signedPauliBranch_psd w hs).smul (abs_nonneg (r w))
    have htr : (alg1Mixture r).trace = 1 := by
      unfold alg1Mixture
      rw [Matrix.trace_sum]
      have htr_term : ∀ w ∈ S,
          (((|r w| : ℝ) : ℂ) • signedPauliBranch w (realSign (r w))).trace = ((|r w| : ℝ) : ℂ) := by
        intro w hw
        rw [Matrix.trace_smul, signedPauliBranch_trace (Finset.mem_erase.mp hw).1, smul_eq_mul, mul_one]
      rw [Finset.sum_congr rfl htr_term, ← Complex.ofReal_sum, hnorm1, Complex.ofReal_one]
    exact ⟨heq, heq ▸ hpsd, heq ▸ htr⟩
  · intro n w s hw hs
    exact ⟨signedPauliBranch_psd w hs, signedPauliBranch_trace hw s⟩
  · intro n r r' kVal ε hlt
    have hre := congr_arg Complex.re (hinner r r')
    have hlhs : ((2 : ℂ) ^ n * (pauliEmbedState r * pauliEmbedState r').trace - 1).re =
        (2 : ℝ) ^ n * ((pauliEmbedState r * pauliEmbedState r').trace).re - 1 := by
      have hcast : ((2 : ℂ) ^ n) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [Complex.sub_re, hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.one_re]
    have hrhs : (∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4), ((r w * r' w : ℝ) : ℂ)).re =
        ∑ w ∈ Finset.univ.erase (0 : Fin n → Fin 4), r w * r' w := by
      rw [← Complex.ofReal_sum, Complex.ofReal_re]
    rw [hlhs, hrhs] at hre
    simpa [hre] using hlt

/-! ## Section 2: Lemma 7 Renormalization, RFF Pre-factor Bounds & Lemma D.1 Audit `e002` -/

/-- `ℓ¹` norm of a finite-dimensional real vector. -/
def vecL1 {M : ℕ} (r : Fin M → ℝ) : ℝ := ∑ i : Fin M, |r i|

/-- Squared `ℓ²` norm of a finite-dimensional real vector. -/
def vecL2Sq {M : ℕ} (r : Fin M → ℝ) : ℝ := ∑ i : Fin M, (r i) ^ 2

/-- RFF normalization factor `g(x) = √(2/D) ∑_{j=1}^{D/2} (|cos θ_j| + |sin θ_j|)` (Eq. 29). -/
noncomputable def rffL1Factor {m : ℕ} (θ : Fin m → ℝ) : ℝ :=
  Real.sqrt (1 / (m : ℝ)) * ∑ j : Fin m, (|Real.cos (θ j)| + |Real.sin (θ j)|)

/-- **Confirmed Erratum `e002` (App. D Lemma D.1, Eqs. D11, D17–D19)**: for the 1D Gaussian kernel
`g_σ(t) = exp(-t² / (2 σ²))` with `σ > 0`, the derivative at `t` is `g_σ'(t) = -(t / σ²) g_σ(t)`, so the
exact negative second derivative at `t = 0` is `1 / σ²` and for `d` coordinates the spectral variance is
`σ_p² = d / σ²`, whereas Lemma D.1 prints `d / σ` (at `d = 1`, `σ = 2`: `1 / 2² ≠ 1 / 2`). -/
theorem lemmaD1_gaussian_spectral_variance_e002 (σ : ℝ) (hσ : 0 < σ) :
    HasDerivAt (fun t : ℝ => -(t / σ ^ 2) * Real.exp (-(t ^ 2 / (2 * σ ^ 2))))
      (-(1 / σ ^ 2)) 0 ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / (2 * σ ^ 2))))
      (-(t / σ ^ 2) * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) t) ∧
    ((1 : ℝ) / ((2 : ℝ) ^ 2) ≠ (1 : ℝ) / (2 : ℝ)) := by
  have hinner_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -(s ^ 2 / (2 * σ ^ 2))) (-(t / σ ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h2 := (h1.div_const (2 * σ ^ 2)).neg
    convert h2 using 1
    field_simp [hσ.ne']
  have hfirst : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-(s ^ 2 / (2 * σ ^ 2))))
    (-(t / σ ^ 2) * Real.exp (-(t ^ 2 / (2 * σ ^ 2)))) t := by
    intro t
    have h := (hinner_d t).exp
    simpa [mul_comm] using h
  refine ⟨?_, hfirst, by norm_num⟩
  have hlin : HasDerivAt (fun t : ℝ => -(t / σ ^ 2)) (-(1 / σ ^ 2)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).div_const (σ ^ 2)).neg
    have hfun : (fun t : ℝ => -(t / σ ^ 2)) = -(fun x : ℝ => id x / σ ^ 2) := by
      ext t; rfl
    rw [hfun]
    exact h
  have hmul := hlin.mul (hfirst 0)
  have hval : -(1 / σ ^ 2) * Real.exp (-((0 : ℝ) ^ 2 / (2 * σ ^ 2))) +
        -(0 / σ ^ 2) * (-(0 / σ ^ 2) * Real.exp (-((0 : ℝ) ^ 2 / (2 * σ ^ 2)))) = -(1 / σ ^ 2) := by
    simp
  rw [hval] at hmul
  exact hmul

/-- **Theorem 2 (Lemma 7 Renormalization Gadget, `ℓ¹/ℓ²` Sandwich & RFF Factor Bounds)**:
(i) **Lemma 7 algebraic identity**: for any `r, r'` with `‖r‖₁ > 0, ‖r'‖₁ > 0` and normalized vectors
    `r̃_i = r_i / ‖r‖₁`, `r̃'_i = r'_i / ‖r'‖₁`, we have `∑_i |r̃_i| = 1` and
    `‖r‖₁ * ‖r'‖₁ * (∑_i r̃_i * r̃'_i) = ∑_i r_i * r'_i`;
(ii) **Unit-`ℓ²` to `ℓ¹` sandwich (Remark after Lemma 7)**: whenever `∑_i (r_i)^2 = 1`,
     `1 ≤ ∑_i |r_i| ≤ √M`;
(iii) **RFF factor bounds (Eq. 29)**: for `m ≥ 1` and any phases `θ : Fin m → ℝ`,
      the `D = 2m`-component RFF vector has squared `ℓ²` norm `1` and `1 ≤ rffL1Factor θ ≤ √(2 m)`.
The spectral-variance audit of Appendix D Lemma D.1 is stated separately in
`lemmaD1_gaussian_spectral_variance_e002`. -/
theorem lemma7_renormalization_and_rff_bounds :
    (∀ {M : ℕ} (r r' : Fin M → ℝ), 0 < vecL1 r → 0 < vecL1 r' →
      vecL1 (fun i => r i / vecL1 r) = 1 ∧
      vecL1 r * vecL1 r' * (∑ i : Fin M, (r i / vecL1 r) * (r' i / vecL1 r')) =
        ∑ i : Fin M, r i * r' i) ∧
    (∀ {M : ℕ} (r : Fin M → ℝ), vecL2Sq r = 1 →
      1 ≤ vecL1 r ∧ vecL1 r ≤ Real.sqrt (M : ℝ)) ∧
    (∀ {m : ℕ} (θ : Fin m → ℝ), 1 ≤ m →
      (1 / (m : ℝ)) * (∑ j : Fin m, ((Real.cos (θ j)) ^ 2 + (Real.sin (θ j)) ^ 2)) = 1 ∧
      1 ≤ rffL1Factor θ ∧ rffL1Factor θ ≤ Real.sqrt (2 * (m : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M r r' hr hr'
    constructor
    · change (∑ i : Fin M, |r i / vecL1 r|) = 1
      have hterm : ∀ i : Fin M, |r i / vecL1 r| = |r i| * (vecL1 r)⁻¹ := fun i => by
        rw [abs_div, abs_of_pos hr, div_eq_mul_inv]
      simp_rw [hterm]
      rw [← Finset.sum_mul]
      exact mul_inv_cancel₀ hr.ne'
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp [hr.ne', hr'.ne']
  · intro M r hr2
    have hL1_nn : 0 ≤ vecL1 r := Finset.sum_nonneg fun i _ => abs_nonneg (r i)
    have hsq_le : 1 ≤ (vecL1 r) ^ 2 := by
      rw [← hr2]
      unfold vecL2Sq vecL1
      have hsum_sq : (∑ i : Fin M, (r i) ^ 2) ≤ (∑ i : Fin M, |r i|) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : |r i| ≤ ∑ j : Fin M, |r j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i)
        calc
          (r i) ^ 2 = |r i| * |r i| := by rw [← sq, sq_abs]
          _ ≤ |r i| * ∑ j : Fin M, |r j| := mul_le_mul_of_nonneg_left hi (abs_nonneg (r i))
      exact hsum_sq
    have h1_le : 1 ≤ vecL1 r := by nlinarith
    have hcs : (vecL1 r) ^ 2 ≤ (M : ℝ) * vecL2Sq r := by
      unfold vecL1 vecL2Sq
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
        (fun _ => (1 : ℝ)) (fun i => |r i|)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, sq_abs] at h
      exact h
    rw [hr2, mul_one] at hcs
    have hle_sqrt : vecL1 r ≤ Real.sqrt (M : ℝ) := by
      calc
        vecL1 r = Real.sqrt ((vecL1 r) ^ 2) := (Real.sqrt_sq hL1_nn).symm
        _ ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hcs
    exact ⟨h1_le, hle_sqrt⟩
  · intro m θ hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have htrig : ∀ j : Fin m, (Real.cos (θ j)) ^ 2 + (Real.sin (θ j)) ^ 2 = 1 := fun j =>
      Real.cos_sq_add_sin_sq (θ j)
    refine ⟨?_, ?_, ?_⟩
    · simp only [htrig, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [hm_pos.ne']
    · unfold rffL1Factor
      have hge1 : ∀ j : Fin m, (1 : ℝ) ≤ |Real.cos (θ j)| + |Real.sin (θ j)| := by
        intro j
        have h1 : (Real.cos (θ j)) ^ 2 + (Real.sin (θ j)) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ j)
        have hnn : 0 ≤ |Real.cos (θ j)| + |Real.sin (θ j)| := by positivity
        have hsq : 1 ≤ (|Real.cos (θ j)| + |Real.sin (θ j)|) ^ 2 := by
          nlinarith [sq_abs (Real.cos (θ j)), sq_abs (Real.sin (θ j)),
            abs_nonneg (Real.cos (θ j)), abs_nonneg (Real.sin (θ j))]
        nlinarith
      have hsum_ge : (m : ℝ) ≤ ∑ j : Fin m, (|Real.cos (θ j)| + |Real.sin (θ j)|) := by
        calc
          (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
          _ ≤ ∑ j : Fin m, (|Real.cos (θ j)| + |Real.sin (θ j)|) :=
            Finset.sum_le_sum fun j _ => hge1 j
      have hsqrt_m : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        calc
          (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hm1
      calc
        (1 : ℝ) ≤ Real.sqrt (m : ℝ) := hsqrt_m
        _ = Real.sqrt (1 / (m : ℝ)) * (m : ℝ) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
            have hs_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
            field_simp [hs_ne]
            exact Real.sq_sqrt hm_pos.le
        _ ≤ Real.sqrt (1 / (m : ℝ)) * ∑ j : Fin m, (|Real.cos (θ j)| + |Real.sin (θ j)|) :=
            mul_le_mul_of_nonneg_left hsum_ge (Real.sqrt_nonneg _)
    · unfold rffL1Factor
      have hle2 : ∀ j : Fin m, |Real.cos (θ j)| + |Real.sin (θ j)| ≤ Real.sqrt 2 := by
        intro j
        have h1 : (Real.cos (θ j)) ^ 2 + (Real.sin (θ j)) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ j)
        have hsq : (|Real.cos (θ j)| + |Real.sin (θ j)|) ^ 2 ≤ 2 := by
          nlinarith [sq_nonneg (|Real.cos (θ j)| - |Real.sin (θ j)|),
            sq_abs (Real.cos (θ j)), sq_abs (Real.sin (θ j))]
        have hnn : 0 ≤ |Real.cos (θ j)| + |Real.sin (θ j)| := by positivity
        calc
          |Real.cos (θ j)| + |Real.sin (θ j)|
            = Real.sqrt ((|Real.cos (θ j)| + |Real.sin (θ j)|) ^ 2) := (Real.sqrt_sq hnn).symm
          _ ≤ Real.sqrt 2 := Real.sqrt_le_sqrt hsq
      have hsum_le : (∑ j : Fin m, (|Real.cos (θ j)| + |Real.sin (θ j)|)) ≤
          (m : ℝ) * Real.sqrt 2 := by
        calc
          (∑ j : Fin m, (|Real.cos (θ j)| + |Real.sin (θ j)|))
            ≤ ∑ _j : Fin m, Real.sqrt 2 := Finset.sum_le_sum fun j _ => hle2 j
          _ = (m : ℝ) * Real.sqrt 2 := by simp
      calc
        Real.sqrt (1 / (m : ℝ)) * (∑ j : Fin m, (|Real.cos (θ j)| + |Real.sin (θ j)|))
          ≤ Real.sqrt (1 / (m : ℝ)) * ((m : ℝ) * Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * (m : ℝ)) := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num)]
            have hs_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
            field_simp [hs_ne]
            have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
            nlinarith

/-! ## Section 3: Composition Kernels, Prop. 10 Reduction & Projected Quantum Kernel Audit `e003` -/

/-- Exact complex Frobenius squared distance `∑_{k,m,n} ‖ρ_k(m,n) - ρ'_k(m,n)‖²`. -/
def frobDistSq {K d : ℕ} (ρ ρ' : Fin K → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin d, ∑ n : Fin d,
    ((ρ k m n - ρ' k m n).re ^ 2 + (ρ k m n - ρ' k m n).im ^ 2)

/-- Un-conjugated square formula written in Appendix D Eq. (D24): `∑ (ρ_{m,n} - ρ'_{m,n})²`. -/
def eqD24UnconjugatedSum {d : ℕ} (ρ ρ' : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  ∑ m : Fin d, ∑ n : Fin d, (ρ m n - ρ' m n) ^ 2

/-- Single-qubit Hermitian density matrix parameterized by real Bloch vector `(bx, by, bz)`. -/
noncomputable def blochDensity (bx by_ bz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 : ℂ)⁻¹) • (singlePauli 0 + (bx : ℂ) • singlePauli 1 +
    (by_ : ℂ) • singlePauli 2 + (bz : ℂ) • singlePauli 3)

/-- Exact Frobenius squared distance between two single-qubit Bloch density matrices:
`‖ρ(b) - ρ(b')‖_F² = (1 / 2) ‖b - b'‖₂²` (the `3N`-coordinate real map of Proposition 11). -/
private lemma frobDistSq_bloch (bx by_ bz bx' by' bz' : ℝ) :
    frobDistSq (fun _ : Fin 1 => blochDensity bx by_ bz)
      (fun _ : Fin 1 => blochDensity bx' by' bz') =
    (1 / 2 : ℝ) * ((bx - bx') ^ 2 + (by_ - by') ^ 2 + (bz - bz') ^ 2) := by
  simp [frobDistSq, blochDensity, singlePauli, Fin.sum_univ_two]
  ring

/-- **Confirmed Erratum `e003` (App. D Eq. D24)**: for the valid single-qubit density matrices
`ρ₊ = blochDensity 0 1 0 = (I + Y)/2` and `ρ₋ = blochDensity 0 (-1) 0 = (I - Y)/2`, Eq. (D24)'s
un-conjugated sum evaluates to `-2` (`Re = -2 < 0`), whereas the true Frobenius squared distance is
`+2 > 0`, so the printed formula needs the complex modulus (conjugation). -/
theorem eqD24_unconjugated_sum_e003 :
    eqD24UnconjugatedSum (blochDensity 0 1 0) (blochDensity 0 (-1) 0) = (-2 : ℂ) ∧
    frobDistSq (fun _ : Fin 1 => blochDensity 0 1 0)
      (fun _ : Fin 1 => blochDensity 0 (-1) 0) = 2 := by
  refine ⟨?_, ?_⟩
  · simp [eqD24UnconjugatedSum, blochDensity, singlePauli, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]
  · rw [frobDistSq_bloch]
    norm_num

/-- **Theorem 3 (Composition Kernel RFF Algebra, Prop. 10 Hardness Reduction & PQK Equivalence)**:
(i) **RFF trigonometric identity (Algorithms 4–5)**: separated from sampling assumptions, for any
    frequencies `ω_j` and pre-processed features `f(x), f(x')`,
    `(1 / m) ∑_j (cos⟨ω_j, f(x)⟩ cos⟨ω_j, f(x')⟩ + sin⟨ω_j, f(x)⟩ sin⟨ω_j, f(x')⟩) = (1 / m) ∑_j cos⟨ω_j, f(x) - f(x')⟩`;
(ii) **Proposition 10 hardness reduction**: if `f₁ ≥ 0`, then `y = exp(-f₁^2)` satisfies `0 < y ≤ 1`
     and uniquely recovers `f₁ = √(-log y)`;
(iii) **Projected quantum kernel real-coordinate equivalence (Proposition 11)**: for single-qubit Bloch
      states `ρ(b), ρ(b')`, `frobDistSq` equals `(1 / 2) * ((bx - bx')^2 + (by - by')^2 + (bz - bz')^2)`
      (exact `3N`-coordinate real map; the audit of Eq. (D24) is stated separately in
      `eqD24_unconjugated_sum_e003`). -/
theorem composition_rff_prop10_and_pqk_equivalence :
    (∀ {m p : ℕ} (ω : Fin m → Fin p → ℝ) (u v : Fin p → ℝ),
      (1 / (m : ℝ)) * (∑ j : Fin m,
        (Real.cos (∑ t : Fin p, ω j t * u t) * Real.cos (∑ t : Fin p, ω j t * v t) +
         Real.sin (∑ t : Fin p, ω j t * u t) * Real.sin (∑ t : Fin p, ω j t * v t))) =
      (1 / (m : ℝ)) * (∑ j : Fin m, Real.cos (∑ t : Fin p, ω j t * (u t - v t)))) ∧
    (∀ f₁ : ℝ, 0 ≤ f₁ →
      0 < Real.exp (-(f₁ ^ 2)) ∧ Real.exp (-(f₁ ^ 2)) ≤ 1 ∧
      Real.sqrt (-Real.log (Real.exp (-(f₁ ^ 2)))) = f₁) ∧
    (∀ bx by_ bz bx' by' bz' : ℝ,
      frobDistSq (fun _ : Fin 1 => blochDensity bx by_ bz)
        (fun _ : Fin 1 => blochDensity bx' by' bz') =
      (1 / 2 : ℝ) * ((bx - bx') ^ 2 + (by_ - by') ^ 2 + (bz - bz') ^ 2)) := by
  refine ⟨?_, ?_, frobDistSq_bloch⟩
  · intro m p ω u v
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.cos_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  · intro f₁ hf₁
    refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by nlinarith), ?_⟩
    rw [Real.log_exp, neg_neg, Real.sqrt_sq hf₁]

end QatlibQuantumMachineLearning.Papers.EmbQKExpr24
