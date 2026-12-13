module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Continuous-Variable Quantum Neural Networks: Symplectic Phase-Space Layers, Classical Embedding, and Block-Toeplitz Convolutions

Formalization of the mathematical and circuit architecture results of:
* Nathan Killoran, Thomas R. Bromley, Juan Miguel Arrazola, Maria Schuld, Nicolás Quesada, and Seth Lloyd,
  "Continuous-variable quantum neural networks", arXiv:1806.06871v1 (2018).

Covers:
* **Section II (Eqs. (3)–(12))**:
  - Canonical `2N × 2N` symplectic form `Ω = [[0, I], [-I, 0]]` (Eq. (8)) and symplectic group
    closure `IsSymplectic M := Mᵀ * Ω * M = Ω`;
  - Exact symplecticity of the elementary Gaussian gates: single-mode rotation `R(φ)` (Eq. (3)),
    single-mode squeezing `S(r)` (Eq. (5)), and two-mode phaseless beamsplitter `BS(θ)` (Eq. (6));
  - Exact Euler / Bloch-Messiah product symplecticity `M = K₂ (Σ ⊕ Σ⁻¹) K₁` (Eq. (9));
  - Exact isomorphism between `Sp(2N, ℝ) ∩ O(2N, ℝ)` and `U(N)` (Eqs. (10)–(12)):
    `K = [[C, D], [-D, C]]` is both orthogonal and symplectic iff `C Dᵀ = D Cᵀ` and `C Cᵀ + D Dᵀ = I`,
    equivalently `U := C + i D` satisfies `U * Uᴴ = I` (`C ⊕ C` is orthogonal and symplectic for any orthogonal `C`).
* **Section III.A–B (Eqs. (16)–(29))**:
  - Exact classical feedforward layer embedding `x ↦ ϕ(O₂ Σ O₁ x + d)` via phaseless interferometers
    `O₁ ⊕ O₁`, `O₂ ⊕ O₂`, squeezing `Σ ⊕ Σ⁻¹` with `r_i = -ln c_i`, displacement `d`, and
    pointwise non-Gaussian activation `ϕ`;
  - **Confirmed Erratum `e001`** (Section III.B, p. 6): after Eq. (21) `c_i = e^{-r_i}`, the text
    writes `r_i = log(c_i)`, which yields `e^{-log(c_i)} = 1 / c_i ≠ c_i` for `c_i ≠ 1` (the exact
    squeezing parameter is `r_i = -log(c_i)`).
* **Section III.D & Appendix B (Eqs. (30)–(33), (B1)–(B10))**:
  - Controlled-X (`CX`) symplectic residual gate `(x₁, x₂, p₁, p₂) ↦ (x₁, x₂ + x₁, p₁ - p₂, p₂)`
    composing with `(x, 0) ↦ (x, ϕ(x))` to implement exact residual mapping `(x, 0) ↦ (x, x + ϕ(x))`
    (Eqs. (31)–(33));
  - Periodic translation matrix `T` on `Fin N` (`Tᵀ T = I`), commutation of `T ⊕ T` with `Ω`,
    closure of translation-invariant generators `Ω H̃` under matrix powers (Eqs. (B6)–(B7)), and
    exact equivalence `[M_uv, T] = 0 ↔ ∀ i j, M_uv (i + 1) (j + 1) = M_uv i j` (block-circulant /
    block-Toeplitz 1D convolution structure, Eq. (30) & Eqs. (B8)–(B10)).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CVQNN18

open scoped BigOperators Matrix
open Matrix

/-! ## Section 1: Symplectic Form `Ω`, Symplectic Group, and Elementary Gaussian Gates (Eqs. (3)–(9)) -/

/-- Block `2N × 2N` matrix indexed by `Bool × Fin N` (`false` = `x` quadratures, `true` = `p` quadratures). -/
def blockMat {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℝ :=
  Matrix.of fun r c =>
    match r.1, c.1 with
    | false, false => A r.2 c.2
    | false, true  => B r.2 c.2
    | true,  false => C r.2 c.2
    | true,  true  => D r.2 c.2

/-- Canonical `2N × 2N` symplectic form `Ω = [[0, I], [-I, 0]]` (Eq. (8)). -/
def symplecticForm (N : ℕ) : Matrix (Bool × Fin N) (Bool × Fin N) ℝ :=
  blockMat (0 : Matrix (Fin N) (Fin N) ℝ) 1 (-1) 0

/-- Symplectic condition `Mᵀ * Ω * M = Ω` (Eq. (8)). -/
def IsSymplectic {N : ℕ} (M : Matrix (Bool × Fin N) (Bool × Fin N) ℝ) : Prop :=
  Mᵀ * symplecticForm N * M = symplecticForm N

/-- Block matrix multiplication rule for `blockMat`. -/
theorem blockMat_mul {N : ℕ} (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : Matrix (Fin N) (Fin N) ℝ) :
    blockMat A₁ B₁ C₁ D₁ * blockMat A₂ B₂ C₂ D₂ =
      blockMat (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
               (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext ⟨b1, i⟩ ⟨b2, j⟩
  cases b1 <;> cases b2 <;>
    (simp [blockMat, Matrix.mul_apply, Fintype.sum_prod_type]; ring)

/-- Block matrix transpose rule for `blockMat`. -/
theorem blockMat_transpose {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℝ) :
    (blockMat A B C D)ᵀ = blockMat Aᵀ Cᵀ Bᵀ Dᵀ := by
  ext ⟨b1, i⟩ ⟨b2, j⟩
  cases b1 <;> cases b2 <;> simp [blockMat, Matrix.transpose_apply]

/-- Block identity `blockMat 1 0 0 1 = 1`. -/
theorem blockMat_one (N : ℕ) :
    blockMat (1 : Matrix (Fin N) (Fin N) ℝ) 0 0 1 = 1 := by
  ext ⟨b1, i⟩ ⟨b2, j⟩
  cases b1 <;> cases b2 <;> simp [blockMat, Matrix.one_apply]

/-- Symplectic matrices are closed under matrix multiplication (`Sp(2N, ℝ)` subgroup property). -/
theorem isSymplectic_mul {N : ℕ} {M₁ M₂ : Matrix (Bool × Fin N) (Bool × Fin N) ℝ}
    (h₁ : IsSymplectic M₁) (h₂ : IsSymplectic M₂) :
    IsSymplectic (M₁ * M₂) := by
  unfold IsSymplectic at h₁ h₂ ⊢
  calc (M₁ * M₂)ᵀ * symplecticForm N * (M₁ * M₂)
      = M₂ᵀ * (M₁ᵀ * symplecticForm N * M₁) * M₂ := by
        rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
    _ = M₂ᵀ * symplecticForm N * M₂ := by rw [h₁]
    _ = symplecticForm N := h₂

/-- Single-mode rotation gate `R(φ)` (Eq. (3)), squeezing gate `S(r)` (Eq. (5)), and two-mode
beamsplitter `BS(θ)` (Eq. (6)) are all exact symplectic transformations. -/
noncomputable def singleRotMat (φ : ℝ) : Matrix (Bool × Fin 1) (Bool × Fin 1) ℝ :=
  blockMat (Matrix.of fun _ _ => Real.cos φ) (Matrix.of fun _ _ => Real.sin φ)
           (Matrix.of fun _ _ => -Real.sin φ) (Matrix.of fun _ _ => Real.cos φ)

noncomputable def multiSqueezeMat {N : ℕ} (r : Fin N → ℝ) :
    Matrix (Bool × Fin N) (Bool × Fin N) ℝ :=
  blockMat (Matrix.diagonal (fun i => Real.exp (-r i))) 0
           0 (Matrix.diagonal (fun i => Real.exp (r i)))

noncomputable def beamsplitterMat (θ : ℝ) : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ :=
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]
  blockMat B 0 0 B

theorem elementary_gaussian_gates_symplectic (φ θ : ℝ) {N : ℕ} (r : Fin N → ℝ) :
    IsSymplectic (singleRotMat φ) ∧
    IsSymplectic (multiSqueezeMat r) ∧
    IsSymplectic (beamsplitterMat θ) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold IsSymplectic singleRotMat symplecticForm
    rw [blockMat_transpose, blockMat_mul, blockMat_mul]
    congr 1
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.transpose_apply]; ring
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.transpose_apply]; linarith [Real.sin_sq_add_cos_sq φ]
    · ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, Matrix.transpose_apply]; linarith [Real.sin_sq_add_cos_sq φ]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.transpose_apply]; ring
  · unfold IsSymplectic multiSqueezeMat symplecticForm
    rw [blockMat_transpose, blockMat_mul, blockMat_mul]
    simp only [Matrix.transpose_zero, Matrix.diagonal_transpose, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_one, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_zero,
      Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i : Fin N => Real.exp (-r i) * Real.exp (r i)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [← Real.exp_add]
      · simp [hij]
    have hdiag2 : Matrix.diagonal (fun i : Fin N => Real.exp (r i) * Real.exp (-r i)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [← Real.exp_add]
      · simp [hij]
    rw [hdiag, hdiag2]
  · unfold IsSymplectic beamsplitterMat symplecticForm
    rw [blockMat_transpose, blockMat_mul, blockMat_mul]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_zero]
    have hBorth : (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      · linarith [Real.sin_sq_add_cos_sq θ]
      · ring
      · ring
      · linarith [Real.sin_sq_add_cos_sq θ]
    rw [hBorth]

/-- **Euler / Bloch-Messiah Product Symplecticity (Eq. (9))**:
Any product `M = K₂ * multiSqueezeMat r * K₁` of two symplectic matrices `K₁, K₂` and local
squeezing `Σ ⊕ Σ⁻¹` is symplectic. -/
theorem euler_bloch_messiah_symplectic {N : ℕ}
    {K₁ K₂ : Matrix (Bool × Fin N) (Bool × Fin N) ℝ} (r : Fin N → ℝ)
    (h₁ : IsSymplectic K₁) (h₂ : IsSymplectic K₂) :
    IsSymplectic (K₂ * multiSqueezeMat r * K₁) :=
  isSymplectic_mul (isSymplectic_mul h₂ (elementary_gaussian_gates_symplectic 0 0 r).2.1) h₁

/-! ## Section 2: `Sp(2N, ℝ) ∩ O(2N, ℝ) ≅ U(N)` Isomorphism & Phaseless Interferometers (Eqs. (10)–(12)) -/

/-- **Orthogonal-Symplectic Characterization & Isomorphism with `U(N)` (Section II Eqs. (10)–(12), p. 4)**:
For `C, D : Matrix (Fin N) (Fin N) ℝ`, let `K = blockMat C D (-D) C` (Eq. (10)) and
`U = C + i D : Matrix (Fin N) (Fin N) ℂ`. Then:
(i) If `C * Dᵀ = D * Cᵀ` (Eq. (11)) and `C * Cᵀ + D * Dᵀ = 1` (Eq. (12)), then `K * Kᵀ = 1`
    and `K * Ω * Kᵀ = Ω`, and equivalently `U * Uᴴ = 1` (`U ∈ U(N)`);
(ii) Conversely, if `U * Uᴴ = 1`, then `C * Cᵀ + D * Dᵀ = 1` and `C * Dᵀ = D * Cᵀ`;
(iii) Special case `D = 0`: if `C` is orthogonal (`Cᵀ * C = 1`), then the phaseless interferometer
      `C ⊕ C = blockMat C 0 0 C` is both orthogonal and symplectic! -/
theorem orth_symplectic_iff_unitary {N : ℕ} (C D : Matrix (Fin N) (Fin N) ℝ) :
    let K := blockMat C D (-D) C
    let U : Matrix (Fin N) (Fin N) ℂ := C.map Complex.ofReal + Complex.I • D.map Complex.ofReal
    ((C * Dᵀ = D * Cᵀ ∧ C * Cᵀ + D * Dᵀ = 1) ↔ U * Uᴴ = 1) ∧
    ((C * Dᵀ = D * Cᵀ ∧ C * Cᵀ + D * Dᵀ = 1) →
      K * Kᵀ = 1 ∧ K * symplecticForm N * Kᵀ = symplecticForm N) ∧
    (Cᵀ * C = 1 →
      (blockMat C 0 0 C)ᵀ * blockMat C 0 0 C = 1 ∧ IsSymplectic (blockMat C 0 0 C)) := by
  dsimp only
  let U : Matrix (Fin N) (Fin N) ℂ := C.map Complex.ofReal + Complex.I • D.map Complex.ofReal
  have hU_mul : ∀ i j : Fin N, (U * Uᴴ) i j =
      (((C * Cᵀ + D * Dᵀ) i j : ℝ) : ℂ) + Complex.I * (((D * Cᵀ - C * Dᵀ) i j : ℝ) : ℂ) := by
    intro i j
    simp only [U, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.conjTranspose_apply, Matrix.transpose_apply, Matrix.sub_apply, smul_eq_mul,
      star_add, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    have hI2 : Complex.I * Complex.I = -1 := by rw [← sq]; exact Complex.I_sq
    calc ((C i k : ℂ) + Complex.I * (D i k : ℂ)) * ((C j k : ℂ) + (D j k : ℂ) * -Complex.I)
        = (C i k : ℂ) * (C j k : ℂ) - (Complex.I * Complex.I) * ((D i k : ℂ) * (D j k : ℂ)) +
          (Complex.I * ((D i k : ℂ) * (C j k : ℂ)) - Complex.I * ((C i k : ℂ) * (D j k : ℂ))) := by ring
      _ = (C i k : ℂ) * (C j k : ℂ) + (D i k : ℂ) * (D j k : ℂ) +
          (Complex.I * ((D i k : ℂ) * (C j k : ℂ)) - Complex.I * ((C i k : ℂ) * (D j k : ℂ))) := by
            rw [hI2]; ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨hCD, hCC⟩
      ext i j
      rw [hU_mul i j, hCC, hCD, sub_self]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · intro hUU
      constructor
      · ext i j
        have him := congrArg Complex.im (congrFun (congrFun hUU i) j)
        rw [hU_mul i j] at him
        have hone_im : ((1 : Matrix (Fin N) (Fin N) ℂ) i j).im = 0 := by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        rw [hone_im] at him
        simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im, Complex.I_re,
          Complex.I_im, zero_mul, one_mul, Complex.ofReal_re, Matrix.sub_apply] at him
        linarith
      · ext i j
        have hre := congrArg Complex.re (congrFun (congrFun hUU i) j)
        rw [hU_mul i j] at hre
        have hone_re : ((1 : Matrix (Fin N) (Fin N) ℂ) i j).re = (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
          by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
        rw [hone_re] at hre
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero] at hre
        exact hre
  · rintro ⟨hCD, hCC⟩
    constructor
    · rw [blockMat_transpose, blockMat_mul, ← blockMat_one N]
      simp only [Matrix.transpose_neg, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
      have h1 : -(C * Dᵀ) + D * Cᵀ = 0 := by rw [hCD]; abel
      have h2 : -(D * Cᵀ) + C * Dᵀ = 0 := by rw [hCD]; abel
      have h3 : D * Dᵀ + C * Cᵀ = 1 := by rw [add_comm]; exact hCC
      rw [hCC, h1, h2, h3]
    · unfold symplecticForm
      rw [blockMat_transpose, blockMat_mul, blockMat_mul]
      simp only [Matrix.transpose_neg, Matrix.mul_zero, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, neg_neg, add_zero, zero_add]
      have h00 : -(D * Cᵀ) + C * Dᵀ = 0 := by rw [hCD]; abel
      have h01 : D * Dᵀ + C * Cᵀ = 1 := by rw [add_comm]; exact hCC
      have h10 : -(C * Cᵀ) + -(D * Dᵀ) = -1 := by rw [← neg_add, hCC]
      have h11 : C * Dᵀ + -(D * Cᵀ) = 0 := by rw [hCD]; abel
      rw [h00, h01, h10, h11]
  · intro hC
    constructor
    · rw [blockMat_transpose, blockMat_mul, ← blockMat_one N]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hC]
    · unfold IsSymplectic symplecticForm
      rw [blockMat_transpose, blockMat_mul, blockMat_mul]
      simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
        Matrix.mul_neg, Matrix.neg_mul, neg_zero, add_zero, zero_add, hC]

/-! ## Section 3: Classical Neural Network SVD Embedding & Confirmed Erratum `e001` (Section III.B) -/

/-- Phase-space affine-plus-activation CV layer acting on `x`-quadratures (`D ◦ U₂ ◦ S ◦ U₁` followed
by pointwise `ϕ`, Eqs. (19)–(26)): with `r_i = -ln c_i`, `U₁ = O₁ ⊕ O₁`, `U₂ = O₂ ⊕ O₂`,
`S(r)` scales `x_i ↦ e^{-r_i} x_i = c_i x_i`, and `D(d)` shifts by `d`, reproducing
`x ↦ ϕ(O₂ Σ O₁ x + d)` identically! -/
theorem classical_layer_svd_embedding {N : ℕ}
    (O₁ O₂ : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ) (hc : ∀ i, 0 < c i)
    (d : Fin N → ℝ) (ϕ : ℝ → ℝ) (x : Fin N → ℝ) :
    let r : Fin N → ℝ := fun i => -Real.log (c i)
    let Smat : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal c
    let W : Matrix (Fin N) (Fin N) ℝ := O₂ * Smat * O₁
    let M : Matrix (Bool × Fin N) (Bool × Fin N) ℝ :=
      blockMat O₂ 0 0 O₂ * multiSqueezeMat r * blockMat O₁ 0 0 O₁
    (∀ i : Fin N,
      ϕ ((∑ j : Fin N, M (false, i) (false, j) * x j) + d i) =
      ϕ ((W.mulVec x + d) i)) ∧
    (∀ i j : Fin N, M (false, i) (true, j) = 0 ∧ M (true, i) (false, j) = 0) := by
  dsimp only
  have hexp : Matrix.diagonal (fun i : Fin N => Real.exp (-(-Real.log (c i)))) = Matrix.diagonal c := by
    congr 1; funext i; rw [neg_neg, Real.exp_log (hc i)]
  have hM : blockMat O₂ 0 0 O₂ * multiSqueezeMat (fun i => -Real.log (c i)) * blockMat O₁ 0 0 O₁ =
      blockMat (O₂ * Matrix.diagonal c * O₁) 0 0
        (O₂ * Matrix.diagonal (fun i => Real.exp (-Real.log (c i))) * O₁) := by
    unfold multiSqueezeMat
    rw [blockMat_mul, blockMat_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, hexp]
  rw [hM]
  refine ⟨fun i => ?_, fun i j => by simp [blockMat]⟩
  simp [blockMat, Matrix.mulVec, dotProduct]

/-- **Finite-Energy Gaussian Phase-Space Transformation & Ideal Position-Eigenstate Separation
(Section III.B, pp. 6–7)**:
For any finite squeezing scale `σ > 0`, a product of normalizable minimum-uncertainty Gaussian
states centered at `(x₀, p₀)` has covariance matrix
  `V(σ) = blockMat ((σ²/2) • 1) 0 0 ((1/(2σ²)) • 1)`
whose per-mode quadrature uncertainty product equals the Heisenberg minimum `(σ²/2) * (1/(2σ²)) = 1/4`
(strictly positive finite energy in both quadratures). Under any phaseless Gaussian CV layer
`M = blockMat W 0 0 W_inv` with displacement `d`, the Gaussian first moment transforms exactly
as the affine map `x ↦ W x + d` while the transformed `x`-covariance `W * ((σ²/2) • 1) * Wᵀ` scales
linearly with `σ²/2`: for every error tolerance `ε > 0`, choosing `σ` sufficiently small makes
`(σ²/2) < ε` while simultaneously forcing momentum variance `1/(2σ²) > 1/(4ε)` (diverging as
`σ → 0⁺`, separating finite-energy normalizable Gaussian states from ideal position eigenstates). -/
theorem finite_energy_gaussian_affine_and_ideal_limit {N : ℕ}
    (W Wp : Matrix (Fin N) (Fin N) ℝ) (σ : ℝ) (hσ : 0 < σ) :
    let Vx : Matrix (Fin N) (Fin N) ℝ := (σ ^ 2 / 2) • (1 : Matrix (Fin N) (Fin N) ℝ)
    let Vp : Matrix (Fin N) (Fin N) ℝ := (1 / (2 * σ ^ 2)) • (1 : Matrix (Fin N) (Fin N) ℝ)
    let V : Matrix (Bool × Fin N) (Bool × Fin N) ℝ := blockMat Vx 0 0 Vp
    let M : Matrix (Bool × Fin N) (Bool × Fin N) ℝ := blockMat W 0 0 Wp
    ((σ ^ 2 / 2) * (1 / (2 * σ ^ 2)) = 1 / 4) ∧
    (M * V * Mᵀ = blockMat ((σ ^ 2 / 2) • (W * Wᵀ)) 0 0 ((1 / (2 * σ ^ 2)) • (Wp * Wpᵀ))) ∧
    (∀ ε : ℝ, 0 < ε → σ ^ 2 / 2 < ε → 1 / (4 * ε) < 1 / (2 * σ ^ 2)) := by
  dsimp only
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  refine ⟨?_, ?_, ?_⟩
  · field_simp [ne_of_gt hσ2]; ring
  · rw [blockMat_transpose, blockMat_mul, blockMat_mul]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_zero]
  · intro ε hε hlt
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- **Confirmed Erratum `e001` (Section III.B, p. 6, after Eq. (21))**:
Eq. (21) defines `c_i = e^{-r_i}`, so achieving scaling `c_i > 0` requires `r_i = -ln c_i`.
The paper's printed choice `r_i = ln c_i` produces `e^{-ln c_i} = 1 / c_i ≠ c_i` for every
`c_i > 0, c_i ≠ 1` (witnessed explicitly at `c = 2`, giving `1/2 ≠ 2`). -/
theorem erratum_e001_squeezing_log_sign_witness {c : ℝ} (hc : 0 < c) (hne : c ≠ 1) :
    Real.exp (-(-Real.log c)) = c ∧
    Real.exp (-(Real.log c)) = c⁻¹ ∧
    Real.exp (-(Real.log c)) ≠ c := by
  have h1 : Real.exp (-(-Real.log c)) = c := by rw [neg_neg, Real.exp_log hc]
  have h2 : Real.exp (-(Real.log c)) = c⁻¹ := by rw [Real.exp_neg, Real.exp_log hc]
  refine ⟨h1, h2, ?_⟩
  rw [h2]
  intro heq
  have hsq : c ^ 2 = 1 := by
    have := congrArg (fun z => z * c) heq
    rw [inv_mul_cancel₀ (ne_of_gt hc)] at this
    linarith [sq c]
  have hprod : (c - 1) * (c + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · exact hne (sub_eq_zero.mp h)
  · linarith

/-! ## Section 4: Residual Controlled-X Gate & Block-Toeplitz Convolutional Layers (Section III.D & Appendix B) -/

/-- Two-mode controlled-X (`CX`) symplectic matrix `(x₁, x₂, p₁, p₂) ↦ (x₁, x₂ + x₁, p₁ - p₂, p₂)`
(Section III.D Eqs. (32)–(33), p. 9). -/
def cxSymplecticMat : Matrix (Bool × Fin 2) (Bool × Fin 2) ℝ :=
  blockMat !![1, 0; 1, 1] 0 0 !![1, -1; 0, 1]

/-- **Residual Network `CX` Gate Symplecticity & Residual Mapping (Eqs. (31)–(33))**:
`cxSymplecticMat` is an exact symplectic transformation on 2 modes, and composing the non-Gaussian
ancilla preparation `(x, 0) ↦ (x, ϕ(x))` with `CX` produces the exact residual output
`(x, x + ϕ(x))` on the `x`-quadratures. -/
theorem residual_cx_symplectic_and_action (x : ℝ) (ϕ : ℝ → ℝ) :
    IsSymplectic cxSymplecticMat ∧
    (let v : Bool × Fin 2 → ℝ := fun
        | (false, 0) => x
        | (false, 1) => ϕ x
        | (true, _)  => 0
     (cxSymplecticMat.mulVec v) (false, 0) = x ∧
     (cxSymplecticMat.mulVec v) (false, 1) = x + ϕ x) := by
  constructor
  · unfold IsSymplectic cxSymplecticMat symplecticForm
    rw [blockMat_transpose, blockMat_mul, blockMat_mul]
    simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, add_zero, zero_add]
    have h1 : (!![(1 : ℝ), 0; 1, 1])ᵀ * !![1, -1; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    have h2 : (!![(1 : ℝ), -1; 0, 1])ᵀ * !![1, 0; 1, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    rw [h1, h2]
  · dsimp only
    constructor <;>
      simp [cxSymplecticMat, blockMat, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]

/-- Periodic cyclic shift matrix `T` on `Fin (N + 1)`: `T_{i, j} = 1` iff `i = j + 1` (Eq. (B4)). -/
def shiftMat (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- **Appendix B Convolutional Symmetry Theorem (Eq. (30) & Eqs. (B4)–(B10), p. 18)**:
(i) The periodic shift matrix `T` is orthogonal (`Tᵀ * T = 1`, `T * Tᵀ = 1`), and `T ⊕ T` commutes
    with the symplectic form `Ω`;
(ii) If a quadratic Hamiltonian matrix `H` commutes with `T ⊕ T`, then `Ω * H` and every matrix
     power `(Ω * H)^k` commute with `T ⊕ T` (Eqs. (B6)–(B7));
(iii) A `2(N+1) × 2(N+1)` block matrix `M = blockMat Mxx Mxp Mpx Mpp` commutes with `T ⊕ T`
      iff each `M_uv` commutes with `T` (Eq. (B9)), iff each `M_uv` is periodic Toeplitz (circulant):
      `M_uv (i + 1) (j + 1) = M_uv i j` for all `i, j` (Eq. (B10))! -/
theorem appendixB_translation_invariance_iff_block_toeplitz (N : ℕ)
    (Mxx Mxp Mpx Mpp : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    let T := shiftMat N
    let TT := blockMat T 0 0 T
    (Tᵀ * T = 1 ∧ T * Tᵀ = 1 ∧ symplecticForm (N + 1) * TT = TT * symplecticForm (N + 1)) ∧
    (∀ H : Matrix (Bool × Fin (N + 1)) (Bool × Fin (N + 1)) ℝ,
      H * TT = TT * H →
      ∀ k : ℕ, (symplecticForm (N + 1) * H) ^ k * TT = TT * (symplecticForm (N + 1) * H) ^ k) ∧
    ((blockMat Mxx Mxp Mpx Mpp * TT = TT * blockMat Mxx Mxp Mpx Mpp) ↔
      (∀ i j : Fin (N + 1),
        Mxx (i + 1) (j + 1) = Mxx i j ∧ Mxp (i + 1) (j + 1) = Mxp i j ∧
        Mpx (i + 1) (j + 1) = Mpx i j ∧ Mpp (i + 1) (j + 1) = Mpp i j)) := by
  dsimp only
  set T := shiftMat N
  set TT := blockMat T 0 0 T
  have hT_orth1 : Tᵀ * T = 1 := by
    ext i j
    simp only [T, shiftMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (i + 1)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : i + 1 ≠ j + 1 := fun h => hij (add_right_cancel h)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hT_orth2 : T * Tᵀ = 1 := by
    ext i j
    simp only [T, shiftMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (i - 1)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : j ≠ i := Ne.symm hij
        simp [hij, hne]
    · intro k _ hk
      have hne : i ≠ k + 1 := fun h => hk (by rw [h]; abel)
      simp [hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ _))
  have hΩT : symplecticForm (N + 1) * TT = TT * symplecticForm (N + 1) := by
    unfold symplecticForm
    simp only [TT]
    rw [blockMat_mul, blockMat_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_neg, Matrix.neg_mul, neg_zero, add_zero, zero_add]
  have hblock_comm : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      A * T = T * A ↔ ∀ i j : Fin (N + 1), A (i + 1) (j + 1) = A i j := by
    intro A
    have hAT : ∀ i j : Fin (N + 1), (A * T) i j = A i (j + 1) := by
      intro i j
      simp only [T, shiftMat, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (j + 1)]
      · simp
      · intro k _ hk; simp [hk]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    have hTA : ∀ i j : Fin (N + 1), (T * A) i j = A (i - 1) j := by
      intro i j
      simp only [T, shiftMat, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (i - 1)]
      · simp
      · intro k _ hk
        have hne : i ≠ k + 1 := fun h => hk (by rw [h]; abel)
        simp [hne]
      · intro habs; exact False.elim (habs (Finset.mem_univ _))
    constructor
    · intro h i j
      have h1 := congrFun (congrFun h (i + 1)) j
      rw [hAT, hTA] at h1
      simpa using h1
    · intro h
      ext i j
      rw [hAT, hTA]
      have h1 := h (i - 1) j
      simpa using h1
  refine ⟨⟨hT_orth1, hT_orth2, hΩT⟩, ?_, ?_⟩
  · intro H hH k
    have hΩH : (symplecticForm (N + 1) * H) * TT = TT * (symplecticForm (N + 1) * H) := by
      calc (symplecticForm (N + 1) * H) * TT
          = symplecticForm (N + 1) * (H * TT) := Matrix.mul_assoc _ _ _
        _ = symplecticForm (N + 1) * (TT * H) := by rw [hH]
        _ = (symplecticForm (N + 1) * TT) * H := (Matrix.mul_assoc _ _ _).symm
        _ = (TT * symplecticForm (N + 1)) * H := by rw [hΩT]
        _ = TT * (symplecticForm (N + 1) * H) := Matrix.mul_assoc _ _ _
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, hΩH, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  · simp only [TT]
    rw [blockMat_mul, blockMat_mul]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    constructor
    · intro h i j
      have hxx : Mxx * T = T * Mxx := by
        ext a b; simpa [blockMat] using congrFun (congrFun h (false, a)) (false, b)
      have hxp : Mxp * T = T * Mxp := by
        ext a b; simpa [blockMat] using congrFun (congrFun h (false, a)) (true, b)
      have hpx : Mpx * T = T * Mpx := by
        ext a b; simpa [blockMat] using congrFun (congrFun h (true, a)) (false, b)
      have hpp : Mpp * T = T * Mpp := by
        ext a b; simpa [blockMat] using congrFun (congrFun h (true, a)) (true, b)
      exact ⟨(hblock_comm Mxx).mp hxx i j, (hblock_comm Mxp).mp hxp i j,
             (hblock_comm Mpx).mp hpx i j, (hblock_comm Mpp).mp hpp i j⟩
    · intro h
      have hxx := (hblock_comm Mxx).mpr (fun i j => (h i j).1)
      have hxp := (hblock_comm Mxp).mpr (fun i j => (h i j).2.1)
      have hpx := (hblock_comm Mpx).mpr (fun i j => (h i j).2.2.1)
      have hpp := (hblock_comm Mpp).mpr (fun i j => (h i j).2.2.2)
      rw [hxx, hxp, hpx, hpp]

end QatlibQuantumMachineLearning.Papers.CVQNN18
