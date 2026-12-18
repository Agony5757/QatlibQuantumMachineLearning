module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Quantum Operator-Valued Kernels, Complete Positivity, and Vector-Valued RKHS (`OpValQKernel25`)

Formalization of Section 3 (Definition 3.1 Eq. (1), Remarks 3.2–3.3), Appendix A (Definitions A.1–A.2,
Theorem A.3), and Appendix B.1 (bit-flip and dephasing channels) of:
Hachem Kadri, Joachim Tomasi, Yuka Hashimoto, and Sandrine Anthoine,
*Position: Quantum Kernel Machines Should Move Beyond Scalar-Valued Kernels to Realize Their Potential*,
ICML 2026 (PMLR 306) / arXiv:2506.03779v2.

## Main Results
- **Repaired Definition 3.1 Complete Positivity (`qovkMap_preserves_block_posSemidef`)**:
  For any PSD output density matrix `ρ_Y`, any interaction matrix `U_{YX}`, and any block-PSD
  input feature family `[σ_X^{x_i, x_j}]`, the induced QOVK
  `K(x_i, x_j) = Tr_X[U_{YX} (ρ_Y ⊗ σ_X^{x_i, x_j}) U_{YX}†]` is a valid PSD operator-valued kernel
  (Definition A.1), proved via an explicit Kraus decomposition over the eigenbasis of `ρ_Y`.
- **Factorized feature sufficiency (`qovk_valid_from_factorized_features`)**:
  Whenever `σ_X^{x,z} = Φ(x)† Φ(z)`, `[σ_X^{x_i,x_j}]` is automatically block-PSD, ensuring a valid
  QOVK.
- **Finite-dimensional vector-valued RKHS bijection (`ovk_rkhs_bijection_finite`, Theorem A.3)**:
  A kernel `K : Fin n → Fin n → Matrix (Fin p) (Fin p) ℂ` admits a finite-dimensional reproducing
  kernel Hilbert space (`z ↦ K(z, x) y ∈ H`, `⟨f, K(·, x) y⟩_H = ⟨f(x), y⟩_Y`) if and only if `K`
  is a PSD operator-valued kernel (Definition A.1), constructed explicitly via the PSD Hermitian
  square root of the `np × np` block Gram matrix.
- **Separable and scalar fidelity specializations (Remarks 3.2–3.3)**:
  `U_{YX} = I ⊗ B_X` (unitary `B_X`) yields `K(x, z) = Tr(σ_X^{x,z}) ρ_Y`; for `p = 1`, `ρ_Y = 1`,
  and `σ_X^{x,z} = |φ(x)⟩⟨φ(x)| |φ(z)⟩⟨φ(z)|`, this recovers the exact fidelity kernel
  `|⟨φ(z)|φ(x)⟩|²`.
- **Appendix B.1 bit-flip & dephasing channels (`appendixB_bitflip_dephasing_cptp`)**:
  Both channels are trace-preserving and completely positive (block-PSD preserving) for `a ∈ [0, 1]`.
-/

namespace QatlibQuantumMachineLearning.Papers.OpValQKernel25

open scoped Matrix ComplexOrder

public section

/-! ## Section 1: Partial Trace, QOVK Channel, and Block-PSD Kernels (Def. 3.1 & Def. A.1) -/

/-- Partial trace over the `m`-dimensional input register `X` of a bipartite matrix on
`Fin p × Fin m`. -/
@[expose] def partialTraceX {p m : ℕ} (M : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  Matrix.of fun a b => ∑ k : Fin m, M (a, k) (b, k)

/-- Quantum operator-valued kernel map (Definition 3.1, Eq. (1)):
`A ↦ Tr_X[U_{YX} (ρ_Y ⊗ A) U_{YX}†]`. -/
@[expose] def qovkMap {p m : ℕ} (ρY : Matrix (Fin p) (Fin p) ℂ)
    (U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin p) (Fin p) ℂ :=
  partialTraceX (U * Matrix.kroneckerMap (· * ·) ρY A * Uᴴ)

/-- Assemble an `n × n` family of `d × d` matrices into a single `nd × nd` block matrix. -/
@[expose] def blockMatrix {n d : ℕ} (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℂ :=
  Matrix.of fun p q => B p.1 q.1 p.2 q.2

/-- **Definition A.1 (PSD Operator-Valued Kernel)** on a finite input set `Fin n` with output
space `ℂ^d`:
(i) `K(i, j)† = K(j, i)` for all `i, j`;
(ii) `∑_{i, j} ⟨y_i, K(i, j) y_j⟩ ≥ 0` (real and nonnegative) for all `y : Fin n → Fin d → ℂ`. -/
@[expose] def IsPsdOVK {n d : ℕ} (K : Fin n → Fin n → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i j : Fin n, (K i j)ᴴ = K j i) ∧
  ∀ y : Fin n → Fin d → ℂ,
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (K i j *ᵥ y j))

/-- Equivalence between Definition A.1 (`IsPsdOVK K`) and positive semidefiniteness of the
assembled `nd × nd` block Gram matrix `blockMatrix K`. -/
theorem isPsdOVK_iff_blockMatrix_posSemidef {n d : ℕ}
    (K : Fin n → Fin n → Matrix (Fin d) (Fin d) ℂ) :
    IsPsdOVK K ↔ (blockMatrix K).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hherm, hquad⟩
    refine ⟨?_, ?_⟩
    · ext ⟨i, a⟩ ⟨j, b⟩
      have h := congrFun (congrFun (hherm j i) a) b
      simpa [blockMatrix, Matrix.conjTranspose_apply] using h
    · intro v
      let y : Fin n → Fin d → ℂ := fun i a => v (i, a)
      have heq : star v ⬝ᵥ (blockMatrix K) *ᵥ v =
          ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (K i j *ᵥ y j) := by
        simp only [dotProduct, Matrix.mulVec, blockMatrix, Matrix.of_apply, y, Pi.star_apply,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [heq]
      exact hquad y
  · rintro ⟨hherm, hquad⟩
    refine ⟨?_, ?_⟩
    · intro i j
      ext a b
      have h := congrFun (congrFun hherm.eq (j, a)) (i, b)
      simpa [blockMatrix, Matrix.conjTranspose_apply] using h
    · intro y
      let v : Fin n × Fin d → ℂ := fun p => y p.1 p.2
      have heq : ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (K i j *ᵥ y j) =
          star v ⬝ᵥ (blockMatrix K) *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, blockMatrix, Matrix.of_apply, v, Pi.star_apply,
          Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
      rw [heq]
      exact hquad v

/-- Adjoint equivariance of `qovkMap` (Def. A.1(i)): when `ρ_Y` is Hermitian,
`qovkMap ρ_Y U (A†) = (qovkMap ρ_Y U A)†`. -/
theorem qovkMap_conjTranspose {p m : ℕ} {ρY : Matrix (Fin p) (Fin p) ℂ}
    (hρY : ρY.IsHermitian) (U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    qovkMap ρY U Aᴴ = (qovkMap ρY U A)ᴴ := by
  have hkron : (Matrix.kroneckerMap (· * ·) ρY A)ᴴ =
      Matrix.kroneckerMap (· * ·) ρY Aᴴ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    have hρ : star (ρY c a) = ρY a c := by
      have h := congrFun (congrFun hρY.eq a) c
      simpa [Matrix.conjTranspose_apply] using h
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul', hρ]
  have hconj : (U * Matrix.kroneckerMap (· * ·) ρY A * Uᴴ)ᴴ =
      U * Matrix.kroneckerMap (· * ·) ρY Aᴴ * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hkron, Matrix.mul_assoc]
  ext a b
  simp only [qovkMap, partialTraceX, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrFun (congrFun hconj (a, k)) (b, k)
  simpa [Matrix.conjTranspose_apply] using h.symm

/-! ## Section 2: Kraus Decomposition & Complete Positivity (Repaired Def. 3.1 Eq. (1)) -/

/-- Kraus operator `E_{r, k} : ℂ^m → ℂ^p` extracted from `U_{YX}` and the `r`-th eigenvector
column `U_Y(·, r)` of `ρ_Y`. -/
def qovkKrausOp {p m : ℕ} (U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)
    (UY : Matrix (Fin p) (Fin p) ℂ) (r : Fin p) (k : Fin m) : Matrix (Fin p) (Fin m) ℂ :=
  Matrix.of fun a b => ∑ c : Fin p, U (a, k) (c, b) * UY c r

private theorem dotProduct_mulVec_conj {p m : ℕ} (E : Matrix (Fin p) (Fin m) ℂ)
    (u : Fin p → ℂ) (w : Fin m → ℂ) :
    star u ⬝ᵥ (E *ᵥ w) = star (Eᴴ *ᵥ u) ⬝ᵥ w := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private theorem star_mulVec_dotProduct_mul {p m : ℕ}
    (E : Matrix (Fin p) (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ)
    (u v : Fin p → ℂ) :
    star u ⬝ᵥ ((E * A * Eᴴ) *ᵥ v) = star (Eᴴ *ᵥ u) ⬝ᵥ (A *ᵥ (Eᴴ *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec_conj]

/-- Exact Kraus decomposition of `qovkMap ρ_Y U A` over the eigenbasis of a Hermitian `ρ_Y`:
`qovkMap ρ_Y U A = ∑_{r, k} λ_r • (E_{r, k} * A * E_{r, k}†)`. -/
theorem qovkMap_kraus_decomp {p m : ℕ} {ρY : Matrix (Fin p) (Fin p) ℂ}
    (hρY : ρY.IsHermitian) (U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    let UY : Matrix (Fin p) (Fin p) ℂ := hρY.eigenvectorUnitary
    qovkMap ρY U A =
      ∑ r : Fin p, ∑ k : Fin m,
        ((hρY.eigenvalues r : ℝ) : ℂ) • (qovkKrausOp U UY r k * A * (qovkKrausOp U UY r k)ᴴ) := by
  intro UY
  have hspec : ∀ c c' : Fin p,
      ρY c c' = ∑ r : Fin p, ((hρY.eigenvalues r : ℝ) : ℂ) * UY c r * star (UY c' r) := by
    intro c c'
    have h := congrFun (congrFun hρY.spectral_theorem c) c'
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply] at h
    rw [h]
    refine Finset.sum_congr rfl fun r _ => by
      change (UY c r * ((hρY.eigenvalues r : ℝ) : ℂ)) * star (UY c' r) = _
      ring
  ext a a'
  simp only [qovkMap, partialTraceX, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Express both sides as sums over (r, (c, b), (c', b'))
  have hL :
      ∑ c' : Fin p, ∑ b' : Fin m,
        (∑ c : Fin p, ∑ b : Fin m, U (a, k) (c, b) * (ρY c c' * A b b')) * star (U (a', k) (c', b')) =
      ∑ r : Fin p, ∑ p1 : Fin p × Fin m, ∑ p2 : Fin p × Fin m,
        ((hρY.eigenvalues r : ℝ) : ℂ) * U (a, k) p1 * UY p1.1 r * A p1.2 p2.2 *
          star (UY p2.1 r) * star (U (a', k) p2) := by
    have h1 :
        ∑ c' : Fin p, ∑ b' : Fin m,
          (∑ c : Fin p, ∑ b : Fin m, U (a, k) (c, b) * (ρY c c' * A b b')) * star (U (a', k) (c', b')) =
        ∑ p2 : Fin p × Fin m, ∑ p1 : Fin p × Fin m, ∑ r : Fin p,
          ((hρY.eigenvalues r : ℝ) : ℂ) * U (a, k) p1 * UY p1.1 r * A p1.2 p2.2 *
            star (UY p2.1 r) * star (U (a', k) p2) := by
      simp only [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hspec c c', Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [h1]
    trans (∑ q : (Fin p × Fin m) × (Fin p × Fin m), ∑ r : Fin p,
      ((hρY.eigenvalues r : ℝ) : ℂ) * U (a, k) q.2 * UY q.2.1 r * A q.2.2 q.1.2 *
        star (UY q.1.1 r) * star (U (a', k) q.1))
    · simp only [Fintype.sum_prod_type]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
  have hR :
      ∑ r : Fin p, ((hρY.eigenvalues r : ℝ) : ℂ) *
        ∑ b' : Fin m,
          (∑ b : Fin m, qovkKrausOp U UY r k a b * A b b') * star (qovkKrausOp U UY r k a' b') =
      ∑ r : Fin p, ∑ p1 : Fin p × Fin m, ∑ p2 : Fin p × Fin m,
        ((hρY.eigenvalues r : ℝ) : ℂ) * U (a, k) p1 * UY p1.1 r * A p1.2 p2.2 *
          star (UY p2.1 r) * star (U (a', k) p2) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [qovkKrausOp, Matrix.of_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    have hR1 :
        ∑ b' : Fin m, ∑ c' : Fin p, ∑ b : Fin m, ∑ c : Fin p,
          ((hρY.eigenvalues r : ℝ) : ℂ) *
            (U (a, k) (c, b) * UY c r * A b b' * (star (U (a', k) (c', b')) * star (UY c' r))) =
        ∑ c' : Fin p, ∑ b' : Fin m, ∑ c : Fin p, ∑ b : Fin m,
          ((hρY.eigenvalues r : ℝ) : ℂ) * U (a, k) (c, b) * UY c r * A b b' *
            star (UY c' r) * star (U (a', k) (c', b')) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hR1]
    trans (∑ p2 : Fin p × Fin m, ∑ p1 : Fin p × Fin m,
      ((hρY.eigenvalues r : ℝ) : ℂ) * U (a, k) p1 * UY p1.1 r * A p1.2 p2.2 *
        star (UY p2.1 r) * star (U (a', k) p2))
    · simp only [Fintype.sum_prod_type]
    · exact Finset.sum_comm
  exact hL.trans hR.symm

/-- **Repaired Definition 3.1 Eq. (1) (Complete Positivity / Block-Gram Preservation)**:
For any PSD output density matrix `ρ_Y`, any interaction matrix `U_{YX}`, and any finite family of
feature matrices `σ : Fin n → Fin n → Matrix (Fin m) (Fin m) ℂ` that is block-PSD (`IsPsdOVK σ`),
the quantum operator-valued kernel `K(i, j) = Tr_X[U_{YX} (ρ_Y ⊗ σ(i, j)) U_{YX}†]` is a valid PSD
operator-valued kernel (`IsPsdOVK K`). -/
theorem qovkMap_preserves_block_posSemidef {n p m : ℕ}
    {ρY : Matrix (Fin p) (Fin p) ℂ} (hρY : ρY.PosSemidef)
    (U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)
    {σ : Fin n → Fin n → Matrix (Fin m) (Fin m) ℂ} (hσ : IsPsdOVK σ) :
    IsPsdOVK (fun i j => qovkMap ρY U (σ i j)) := by
  refine ⟨fun i j => ?_, fun y => ?_⟩
  · rw [← qovkMap_conjTranspose hρY.isHermitian U (σ i j), hσ.1 i j]
  · let UY : Matrix (Fin p) (Fin p) ℂ := hρY.isHermitian.eigenvectorUnitary
    have hswap4 : ∀ F : Fin n → Fin n → Fin p → Fin m → ℂ,
        (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin p, ∑ k : Fin m, F i j r k) =
        (∑ r : Fin p, ∑ k : Fin m, ∑ i : Fin n, ∑ j : Fin n, F i j r k) := by
      intro F
      trans (∑ q1 : Fin n × Fin n, ∑ q2 : Fin p × Fin m, F q1.1 q1.2 q2.1 q2.2)
      · simp only [Fintype.sum_prod_type]
      · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
    have hexpand :
        ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (qovkMap ρY U (σ i j) *ᵥ y j) =
        ∑ r : Fin p, ∑ k : Fin m, ((hρY.isHermitian.eigenvalues r : ℝ) : ℂ) *
          (∑ i : Fin n, ∑ j : Fin n,
            star ((qovkKrausOp U UY r k)ᴴ *ᵥ y i) ⬝ᵥ
              (σ i j *ᵥ ((qovkKrausOp U UY r k)ᴴ *ᵥ y j))) := by
      have hterm : ∀ i j : Fin n,
          star (y i) ⬝ᵥ (qovkMap ρY U (σ i j) *ᵥ y j) =
          ∑ r : Fin p, ∑ k : Fin m, ((hρY.isHermitian.eigenvalues r : ℝ) : ℂ) *
            (star ((qovkKrausOp U UY r k)ᴴ *ᵥ y i) ⬝ᵥ
              (σ i j *ᵥ ((qovkKrausOp U UY r k)ᴴ *ᵥ y j))) := by
        intro i j
        rw [qovkMap_kraus_decomp hρY.isHermitian U (σ i j)]
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
        rw [star_mulVec_dotProduct_mul]
      simp_rw [hterm]
      rw [hswap4]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
      simp_rw [← Finset.mul_sum]
    rw [hexpand]
    refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun k _ => ?_
    have hlam : (0 : ℂ) ≤ ((hρY.isHermitian.eigenvalues r : ℝ) : ℂ) := by
      exact_mod_cast hρY.eigenvalues_nonneg r
    exact mul_nonneg hlam (hσ.2 (fun i => (qovkKrausOp U UY r k)ᴴ *ᵥ y i))

/-- **Sufficient Feature-Factorization Condition for Valid QOVKs**:
Whenever the input feature matrix factors as `σ_X^{x_i, x_j} = Φ(x_i)† Φ(x_j)` for any operator
feature map `Φ : Fin n → Matrix (Fin r) (Fin m) ℂ`, `[σ_X^{x_i, x_j}]` is automatically block-PSD,
so `K(i, j) = qovkMap ρ_Y U (Φ(i)† Φ(j))` is a valid PSD operator-valued kernel. -/
theorem qovk_valid_from_factorized_features {n p m r : ℕ}
    {ρY : Matrix (Fin p) (Fin p) ℂ} (hρY : ρY.PosSemidef)
    (U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ)
    (Φ : Fin n → Matrix (Fin r) (Fin m) ℂ) :
    IsPsdOVK (fun i j => (Φ i)ᴴ * Φ j) ∧
    IsPsdOVK (fun i j => qovkMap ρY U ((Φ i)ᴴ * Φ j)) := by
  have hσ : IsPsdOVK (fun i j => (Φ i)ᴴ * Φ j) := by
    refine ⟨fun i j => by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose], ?_⟩
    intro y
    let w : Fin r → ℂ := fun c => ∑ j : Fin n, (Φ j *ᵥ y j) c
    have hquad : ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (((Φ i)ᴴ * Φ j) *ᵥ y j) =
        ∑ c : Fin r, star (w c) * w c := by
      have hterm : ∀ i j : Fin n,
          star (y i) ⬝ᵥ (((Φ i)ᴴ * Φ j) *ᵥ y j) =
            star (Φ i *ᵥ y i) ⬝ᵥ (Φ j *ᵥ y j) := by
        intro i j
        rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_conj, Matrix.conjTranspose_conjTranspose]
      simp_rw [hterm]
      simp only [dotProduct, Pi.star_apply, w, star_sum, Finset.sum_mul, Finset.mul_sum]
      trans (∑ q : Fin n × Fin n, ∑ c : Fin r, star ((Φ q.1 *ᵥ y q.1) c) * (Φ q.2 *ᵥ y q.2) c)
      · simp only [Fintype.sum_prod_type]
      · rw [Finset.sum_comm]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
    rw [hquad]
    refine Finset.sum_nonneg fun c _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    exact_mod_cast sq_nonneg ‖w c‖
  exact ⟨hσ, qovkMap_preserves_block_posSemidef hρY U hσ⟩

/-! ## Section 3: Finite-Dimensional Vector-Valued RKHS Bijection (Def. A.2 & Thm. A.3) -/

/-- **Definition A.2 (Finite-Dimensional Vector-Valued RKHS)** for an operator-valued kernel
`K : Fin n → Fin n → Matrix (Fin p) (Fin p) ℂ`:
a finite-dimensional inner-product space of functions `f : Fin n → Fin p → ℂ` (represented by a
subspace `H ⊆ ℂ^d` with an injective evaluation map `eval : H → (Fin n → Fin p → ℂ)` and Hermitian
inner product `⟨u, v⟩_H = star v ⬝ᵥ u`) such that:
(i) for every `x : Fin n` and `y : Fin p → ℂ`, the reproducing function `z ↦ K(z, x) y` lies in `H`
    (`rep x y ∈ H`);
(ii) reproducing property `⟨f, rep x y⟩_H = ⟨eval f x, y⟩_Y` for all `f ∈ H`, `x`, `y`.
(Note: the standard argument order `z ↦ K(z, x) y` avoids partial transposition of the block Gram
matrix; reversing to `z ↦ K(x, z) y` violates positivity on entangled rank-1 PSD kernels.) -/
structure FiniteVectorRKHS {n p : ℕ} (K : Fin n → Fin n → Matrix (Fin p) (Fin p) ℂ) where
  ambDim : ℕ
  memH : (Fin ambDim → ℂ) → Prop
  eval : (Fin ambDim → ℂ) → (Fin n → Fin p → ℂ)
  eval_inj : ∀ u v, memH u → memH v → eval u = eval v → u = v
  rep : Fin n → (Fin p → ℂ) → (Fin ambDim → ℂ)
  rep_mem : ∀ x y, memH (rep x y)
  rep_eval : ∀ x z y, eval (rep x y) z = K z x *ᵥ y
  reproducing : ∀ f, memH f → ∀ x y, star (rep x y) ⬝ᵥ f = star y ⬝ᵥ (eval f x)

private theorem vec_eq_zero_of_star_dotProduct_eq_zero {d : ℕ} (v : Fin d → ℂ)
    (hv : star v ⬝ᵥ v = 0) : v = 0 := by
  have hre0 : ∑ r : Fin d, ‖v r‖ ^ 2 = 0 := by
    have hre := congrArg Complex.re hv
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    convert hre using 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  ext r
  have hle : ‖v r‖ ^ 2 ≤ 0 := by
    rw [← hre0]
    exact Finset.single_le_sum (f := fun k : Fin d => ‖v k‖ ^ 2)
      (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ r)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

/-- **Appendix A, Theorem A.3 (Bijection between Vector-Valued RKHS and PSD OVK, finite `X`)**:
An operator-valued kernel `K : Fin n → Fin n → Matrix (Fin p) (Fin p) ℂ` is the reproducing kernel
of a finite-dimensional vector-valued RKHS (`Nonempty (FiniteVectorRKHS K)`) if and only if `K`
is a PSD operator-valued kernel (`IsPsdOVK K`, Definition A.1). -/
theorem ovk_rkhs_bijection_finite {n p : ℕ}
    (K : Fin n → Fin n → Matrix (Fin p) (Fin p) ℂ) :
    Nonempty (FiniteVectorRKHS K) ↔ IsPsdOVK K := by
  constructor
  · rintro ⟨H⟩
    have hinner_rep : ∀ i j : Fin n, ∀ yi yj : Fin p → ℂ,
        star (H.rep i yi) ⬝ᵥ H.rep j yj = star yi ⬝ᵥ (K i j *ᵥ yj) := by
      intro i j yi yj
      rw [H.reproducing (H.rep j yj) (H.rep_mem j yj) i yi, H.rep_eval]
    refine ⟨?_, ?_⟩
    · intro i j
      ext a b
      let ea : Fin p → ℂ := fun c => if c = a then 1 else 0
      let eb : Fin p → ℂ := fun c => if c = b then 1 else 0
      have h1 := hinner_rep j i ea eb
      have h2 := hinner_rep i j eb ea
      have hconj : star (star (H.rep i eb) ⬝ᵥ H.rep j ea) = star (H.rep j ea) ⬝ᵥ H.rep i eb := by
        simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
        refine Finset.sum_congr rfl fun c _ => mul_comm _ _
      rw [h1, h2] at hconj
      have hval1 : star ea ⬝ᵥ (K j i *ᵥ eb) = K j i a b := by
        simp [dotProduct, Matrix.mulVec, ea, eb]
      have hval2 : star eb ⬝ᵥ (K i j *ᵥ ea) = K i j b a := by
        simp [dotProduct, Matrix.mulVec, ea, eb]
      rw [hval1, hval2] at hconj
      simpa [Matrix.conjTranspose_apply] using hconj
    · intro y
      let w : Fin H.ambDim → ℂ := fun c => ∑ j : Fin n, H.rep j (y j) c
      have hsum : ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (K i j *ᵥ y j) =
          ∑ c : Fin H.ambDim, star (w c) * w c := by
        have hswap : ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (K i j *ᵥ y j) =
            ∑ i : Fin n, ∑ j : Fin n, star (H.rep i (y i)) ⬝ᵥ H.rep j (y j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            (hinner_rep i j (y i) (y j)).symm
        rw [hswap]
        simp only [dotProduct, Pi.star_apply, w, star_sum, Finset.sum_mul, Finset.mul_sum]
        trans (∑ q : Fin n × Fin n, ∑ c : Fin H.ambDim,
          star (H.rep q.1 (y q.1) c) * H.rep q.2 (y q.2) c)
        · simp only [Fintype.sum_prod_type]
        · rw [Finset.sum_comm]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
      rw [hsum]
      refine Finset.sum_nonneg fun c _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
      exact_mod_cast sq_nonneg ‖w c‖
  · intro hK
    have hG_psd : (blockMatrix K).PosSemidef :=
      (isPsdOVK_iff_blockMatrix_posSemidef K).mp hK
    let e := finProdFinEquiv (m := n) (n := p)
    let G : Matrix (Fin (n * p)) (Fin (n * p)) ℂ :=
      Matrix.of fun r s => blockMatrix K (e.symm r) (e.symm s)
    have hG_herm : G.IsHermitian := by
      ext r s
      have h := congrFun (congrFun hG_psd.isHermitian.eq (e.symm r)) (e.symm s)
      simpa [G, Matrix.conjTranspose_apply] using h
    have hG_psd' : G.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hG_herm, fun v => ?_⟩
      let v' : Fin n × Fin p → ℂ := fun q => v (e q)
      have heq : star v ⬝ᵥ G *ᵥ v = star v' ⬝ᵥ (blockMatrix K) *ᵥ v' := by
        simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, v', Pi.star_apply]
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun q1 _ => ?_
        congr 1
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun q2 _ => by simp
      rw [heq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hG_psd).2 v'
    let U : Matrix (Fin (n * p)) (Fin (n * p)) ℂ := hG_herm.eigenvectorUnitary
    let S : Matrix (Fin (n * p)) (Fin (n * p)) ℂ :=
      U * Matrix.diagonal (fun r => (Real.sqrt (hG_herm.eigenvalues r) : ℂ)) * Uᴴ
    have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hG_herm.eigenvectorUnitary.property
    have hS_herm : S.IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      congr 2; ext r s
      by_cases hrs : r = s <;> simp [hrs, Matrix.diagonal]
    have hSS : S * S = G := by
      have h1 : S * S = U * Matrix.diagonal (Complex.ofReal ∘ hG_herm.eigenvalues) * star U := by
        calc
          S * S = U * (Matrix.diagonal (fun r => (Real.sqrt (hG_herm.eigenvalues r) : ℂ)) *
              (Uᴴ * U) * Matrix.diagonal (fun r => (Real.sqrt (hG_herm.eigenvalues r) : ℂ))) * Uᴴ := by
                simp only [S, Matrix.mul_assoc]
          _ = U * (Matrix.diagonal (fun r => (Real.sqrt (hG_herm.eigenvalues r) : ℂ)) *
              Matrix.diagonal (fun r => (Real.sqrt (hG_herm.eigenvalues r) : ℂ))) * Uᴴ := by
                rw [hU2, Matrix.mul_one]
          _ = U * Matrix.diagonal (Complex.ofReal ∘ hG_herm.eigenvalues) * star U := by
                rw [Matrix.diagonal_mul_diagonal, Matrix.star_eq_conjTranspose]
                congr 2; ext r s
                by_cases hrs : r = s
                · subst hrs
                  simp only [Matrix.diagonal_apply_eq, Function.comp_apply]
                  exact_mod_cast Real.mul_self_sqrt (hG_psd'.eigenvalues_nonneg r)
                · simp [hrs]
      rw [h1]
      simpa [U, Unitary.conjStarAlgAut_apply] using hG_herm.spectral_theorem.symm
    have hS_ker : ∀ u : Fin (n * p) → ℂ, S *ᵥ (S *ᵥ u) = 0 → S *ᵥ u = 0 := by
      intro u h0
      refine vec_eq_zero_of_star_dotProduct_eq_zero (S *ᵥ u) ?_
      rw [dotProduct_mulVec_conj, hS_herm.eq, h0, star_zero, zero_dotProduct]
    let emb : Fin n → (Fin p → ℂ) → (Fin (n * p) → ℂ) :=
      fun x y r => if (e.symm r).1 = x then y (e.symm r).2 else 0
    refine ⟨{
      ambDim := n * p
      memH := fun w => ∃ u, w = S *ᵥ u
      eval := fun w z a => (S *ᵥ w) (e (z, a))
      eval_inj := by
        rintro w1 w2 ⟨u1, rfl⟩ ⟨u2, rfl⟩ heval
        have hdiff : S *ᵥ (S *ᵥ (u1 - u2)) = 0 := by
          ext r
          have hz := congrFun (congrFun heval (e.symm r).1) (e.symm r).2
          simp only [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply] at hz ⊢
          have he : e (e.symm r) = r := e.apply_symm_apply r
          rw [show e ((e.symm r).1, (e.symm r).2) = r from he] at hz
          exact sub_eq_zero.mpr hz
        have h0 := hS_ker (u1 - u2) hdiff
        rw [Matrix.mulVec_sub] at h0
        exact sub_eq_zero.mp h0
      rep := fun x y => S *ᵥ emb x y
      rep_mem := fun x y => ⟨emb x y, rfl⟩
      rep_eval := by
        intro x z y
        ext a
        rw [Matrix.mulVec_mulVec (emb x y) S S, hSS]
        simp only [Matrix.mulVec, dotProduct]
        rw [← e.sum_comp]
        simp only [G, blockMatrix, Matrix.of_apply, e.symm_apply_apply, emb]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      reproducing := by
        intro f _ x y
        rw [show S *ᵥ emb x y = Sᴴ *ᵥ emb x y by rw [hS_herm.eq], ← dotProduct_mulVec_conj]
        simp only [dotProduct, Pi.star_apply]
        rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        simp only [emb, e.symm_apply_apply, apply_ite star, star_zero, ite_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    }⟩

/-! ## Section 4: Separable & Scalar Fidelity Specializations (Remarks 3.2–3.3) -/

/-- **Remark 3.2 (Separable Unitary Specialization)**:
When `U_{YX} = A_Y ⊗ B_X` with `B_X` unitary (`B_X† B_X = I`), the operator-valued kernel reduces
to `K(x, z) = Tr(σ_X^{x,z}) • (A_Y ρ_Y A_Y†)`; in particular for `U_{YX} = I ⊗ B_X`,
`K(x, z) = Tr(σ_X^{x,z}) • ρ_Y`. -/
theorem remark32_separable_unitary {p m : ℕ}
    (ρY AY : Matrix (Fin p) (Fin p) ℂ) {BX : Matrix (Fin m) (Fin m) ℂ}
    (hBX : BX ∈ Matrix.unitaryGroup (Fin m) ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    qovkMap ρY (Matrix.kroneckerMap (· * ·) AY BX) A =
      (Matrix.trace A) • (AY * ρY * AYᴴ) ∧
    qovkMap ρY (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin p) (Fin p) ℂ) BX) A =
      (Matrix.trace A) • ρY := by
  have hgen : ∀ (M : Matrix (Fin p) (Fin p) ℂ),
      qovkMap ρY (Matrix.kroneckerMap (· * ·) M BX) A =
        (Matrix.trace A) • (M * ρY * Mᴴ) := by
    intro M
    have hBX_u : BXᴴ * BX = 1 := Matrix.mem_unitaryGroup_iff'.mp hBX
    have htr : Matrix.trace (BX * A * BXᴴ) = Matrix.trace A := by
      rw [Matrix.trace_mul_cycle, hBX_u, Matrix.one_mul]
    have hconj : (Matrix.kroneckerMap (· * ·) M BX)ᴴ =
        Matrix.kroneckerMap (· * ·) Mᴴ BXᴴ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul', mul_comm]
    have hmul :
        Matrix.kroneckerMap (· * ·) M BX * Matrix.kroneckerMap (· * ·) ρY A *
          (Matrix.kroneckerMap (· * ·) M BX)ᴴ =
        Matrix.kroneckerMap (· * ·) (M * ρY * Mᴴ) (BX * A * BXᴴ) := by
      rw [hconj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    unfold qovkMap partialTraceX
    rw [hmul]
    ext a b
    simp only [Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]
    have hdiag : ∑ k : Fin m, (BX * A * BXᴴ) k k = Matrix.trace (BX * A * BXᴴ) := rfl
    rw [hdiag, htr, mul_comm]
  refine ⟨hgen AY, ?_⟩
  simpa using hgen 1

/-- Pure-state rank-1 projector `|ϕ⟩⟨ϕ|`. -/
@[expose] def pureDensity {m : ℕ} (ϕ : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun a b => ϕ a * star (ϕ b)

/-- **Remark 3.3 (Scalar Fidelity Kernel Specialization)**:
When `p = 1`, `ρ_Y = 1`, `U_{YX} = 1 ⊗ B_X` (unitary `B_X`), and `σ_X^{x,z} = ρ_x ρ_z` for pure
states `ρ_x = |φ(x)⟩⟨φ(x)|` and `ρ_z = |φ(z)⟩⟨φ(z)|`, the single matrix entry of `K(x, z)` recovers
the exact quantum fidelity kernel `|⟨φ(z)|φ(x)⟩|²`. -/
theorem remark33_scalar_fidelity {m : ℕ} {BX : Matrix (Fin m) (Fin m) ℂ}
    (hBX : BX ∈ Matrix.unitaryGroup (Fin m) ℂ) (φx φz : Fin m → ℂ) :
    (qovkMap (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin 1) (Fin 1) ℂ) BX)
      (pureDensity φx * pureDensity φz)) 0 0 =
      ((Complex.normSq (star φz ⬝ᵥ φx) : ℝ) : ℂ) := by
  rw [(remark32_separable_unitary (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 hBX _).2]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, pureDensity, Matrix.of_apply]
  have htr : ∑ a : Fin m, ∑ b : Fin m, φx a * star (φx b) * (φz b * star (φz a)) =
      star (star φz ⬝ᵥ φx) * (star φz ⬝ᵥ φx) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [htr, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]

/-! ## Section 5: Appendix B.1 Quantum Channels (Bit-Flip and Dephasing CPTP Properties) -/

/-- 1-qubit Pauli-X matrix. -/
def pauliX2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- Appendix B.1 bit-flip channel `ε_bf(σ) = (1 - a) σ + a X σ X`. -/
def bitFlipChannel (a : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - a : ℝ) : ℂ) • σ + (a : ℂ) • (pauliX2 * σ * pauliX2)

/-- Appendix B.1 dephasing channel `ε_deph(σ) = (1 - a) σ + a diag(σ)`. -/
def dephasingChannel (a : ℝ) (σ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - a : ℝ) : ℂ) • σ + (a : ℂ) • Matrix.diagonal (Matrix.diag σ)

/-- **Appendix B.1 (CPTP Verification for Bit-Flip and Dephasing Channels)**:
For every noise parameter `a ∈ [0, 1]`, both `bitFlipChannel a` and `dephasingChannel a` are
trace-preserving and completely positive (preserving block-PSD / `IsPsdOVK` for every `n`, hence
having PSD Choi matrices). -/
theorem appendixB_bitflip_dephasing_cptp {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∀ σ : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (bitFlipChannel a σ) = Matrix.trace σ) ∧
    (∀ σ : Matrix (Fin 2) (Fin 2) ℂ, Matrix.trace (dephasingChannel a σ) = Matrix.trace σ) ∧
    (∀ {n : ℕ} (B : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ), IsPsdOVK B →
      IsPsdOVK (fun i j => bitFlipChannel a (B i j)) ∧
      IsPsdOVK (fun i j => dephasingChannel a (B i j))) := by
  have hX_herm : pauliX2.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2]
  have hX_sq : pauliX2 * pauliX2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX2, Matrix.mul_apply, Fin.sum_univ_two]
  let Pr : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun r =>
    Matrix.of fun i j => if i = r ∧ j = r then 1 else 0
  have hdiag_kraus : ∀ σ : Matrix (Fin 2) (Fin 2) ℂ,
      Matrix.diagonal (Matrix.diag σ) = ∑ r : Fin 2, Pr r * σ * (Pr r)ᴴ := by
    intro σ
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Pr, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.diagonal]
  have h1a : (0 : ℂ) ≤ ((1 - a : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr ha1
  have ha_c : (0 : ℂ) ≤ (a : ℂ) := by exact_mod_cast ha0
  refine ⟨?_, ?_, ?_⟩
  · intro σ
    unfold bitFlipChannel
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_cycle, hX_sq,
      Matrix.one_mul]
    simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · intro σ
    unfold dephasingChannel
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_diagonal]
    change ((1 - a : ℝ) : ℂ) * Matrix.trace σ + (a : ℂ) * Matrix.trace σ = Matrix.trace σ
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  · intro n B hB
    constructor
    · refine ⟨fun i j => ?_, fun y => ?_⟩
      · unfold bitFlipChannel
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX_herm.eq, hB.1 i j,
          ← Matrix.mul_assoc]
        simp
      · have hXterm : ∀ i j : Fin n,
            star (y i) ⬝ᵥ ((pauliX2 * B i j * pauliX2) *ᵥ y j) =
            star (pauliX2 *ᵥ y i) ⬝ᵥ (B i j *ᵥ (pauliX2 *ᵥ y j)) := by
          intro i j
          have h := star_mulVec_dotProduct_mul pauliX2 (B i j) (y i) (y j)
          rwa [hX_herm.eq] at h
        have hterm : ∀ i j : Fin n,
            star (y i) ⬝ᵥ (bitFlipChannel a (B i j) *ᵥ y j) =
            ((1 - a : ℝ) : ℂ) * (star (y i) ⬝ᵥ (B i j *ᵥ y j)) +
            (a : ℂ) * (star (pauliX2 *ᵥ y i) ⬝ᵥ (B i j *ᵥ (pauliX2 *ᵥ y j))) := by
          intro i j
          unfold bitFlipChannel
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
            dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hXterm]
        have hexp :
            ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (bitFlipChannel a (B i j) *ᵥ y j) =
            ((1 - a : ℝ) : ℂ) * (∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (B i j *ᵥ y j)) +
            (a : ℂ) * (∑ i : Fin n, ∑ j : Fin n,
              star (pauliX2 *ᵥ y i) ⬝ᵥ (B i j *ᵥ (pauliX2 *ᵥ y j))) := by
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp]
        exact add_nonneg (mul_nonneg h1a (hB.2 y))
          (mul_nonneg ha_c (hB.2 (fun i => pauliX2 *ᵥ y i)))
    · refine ⟨fun i j => ?_, fun y => ?_⟩
      · unfold dephasingChannel
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hB.1 i j, Matrix.diagonal_conjTranspose]
        simp only [Complex.star_def, Complex.conj_ofReal]
        congr 2; ext r s
        by_cases hrs : r = s
        · subst hrs
          have h := congrFun (congrFun (hB.1 i j) r) r
          simpa [Matrix.conjTranspose_apply, Matrix.diagonal] using h
        · simp [hrs]
      · have hterm : ∀ i j : Fin n,
            star (y i) ⬝ᵥ (dephasingChannel a (B i j) *ᵥ y j) =
            ((1 - a : ℝ) : ℂ) * (star (y i) ⬝ᵥ (B i j *ᵥ y j)) +
            (a : ℂ) * ∑ r : Fin 2,
              star ((Pr r)ᴴ *ᵥ y i) ⬝ᵥ (B i j *ᵥ ((Pr r)ᴴ *ᵥ y j)) := by
          intro i j
          unfold dephasingChannel
          rw [hdiag_kraus, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
            Matrix.sum_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
            dotProduct_sum, smul_eq_mul, smul_eq_mul]
          congr 2
          refine Finset.sum_congr rfl fun r _ => star_mulVec_dotProduct_mul (Pr r) (B i j) (y i) (y j)
        have hexp :
            ∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (dephasingChannel a (B i j) *ᵥ y j) =
            ((1 - a : ℝ) : ℂ) * (∑ i : Fin n, ∑ j : Fin n, star (y i) ⬝ᵥ (B i j *ᵥ y j)) +
            (a : ℂ) * ∑ r : Fin 2,
              (∑ i : Fin n, ∑ j : Fin n,
                star ((Pr r)ᴴ *ᵥ y i) ⬝ᵥ (B i j *ᵥ ((Pr r)ᴴ *ᵥ y j))) := by
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 2
          trans (∑ q : Fin n × Fin n, ∑ r : Fin 2,
            star ((Pr r)ᴴ *ᵥ y q.1) ⬝ᵥ (B q.1 q.2 *ᵥ ((Pr r)ᴴ *ᵥ y q.2)))
          · simp only [Fintype.sum_prod_type]
          · rw [Finset.sum_comm]; simp only [Fintype.sum_prod_type]
        rw [hexp]
        exact add_nonneg (mul_nonneg h1a (hB.2 y))
          (mul_nonneg ha_c (Finset.sum_nonneg fun r _ => hB.2 (fun i => (Pr r)ᴴ *ᵥ y i)))

end

end QatlibQuantumMachineLearning.Papers.OpValQKernel25
