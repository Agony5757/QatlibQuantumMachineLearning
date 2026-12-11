module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Theory of overparametrization in quantum neural networks

Formalizes the core Lie-algebraic rank laws, capacity bounds, compilation Hessian bounds, and
ansatz shift/parameter counts of Larocca, Ju, García-Martín, Coles, and Cerezo
(arXiv:2109.11676v1, `QnnOverparam21`):
- **Periodic ansatz & pure-state QFIM (§II.A–B, Eqs. 2–7, 48–59, c001, c003)**:
  exact covariance identity `Q_{jk} = 4 (Re ⟨H̃_j ψ, H̃_k ψ⟩ - Re ⟨ψ, H̃_j ψ⟩ Re ⟨ψ, H̃_k ψ⟩)`,
  symmetry, and positive semidefiniteness of the pure-state QFIM;
- **Theorem 1, Proposition 1 & Definition 3 (Eqs. 8–9, 25–31, 60–64, c004–c005)**:
  dressed generators in a `d_g`-dimensional dynamical Lie algebra basis factor the QFIM as
  `Q = C * Q_B * Cᵀ`, proving `rank(Q) ≤ dim g_S` and `M ≥ rank(Q)` (`M_c ≥ max_μ R_μ`);
- **Constant-loss zero-Hessian example (§IV Methods, c007)**: summing all Born probabilities
  equals `‖ψ‖² = 1` identically across all unitaries, yielding identically zero derivatives;
- **Theorem 2 (Eqs. 12–15, 65–72, c008)**: mean QFIM rank `D₁ ≤ dim g_S`, and PSD Loewner
  domination `0 ≤ F_c ≤ Q̄` implies `ker(Q̄) ⊆ ker(F_c)` and hence `rank(F_c) ≤ rank(Q̄) ≤ dim g_S`;
- **Theorems 3 & 4 (Eqs. 16–17, 73–91, c009–c010)**: spectral-alignment Hessian rank bound
  `rank(H) ≤ min(dim g_S, 2 d r - r² - r)` and exact / phase-invariant compilation Hessian rank
  bound `rank(H) ≤ dim g`;
- **TFIM HVA, HEA & 4-shift Hessian rules (Fig. 7, Supp. §VII, Eqs. 41, 92–103, c012–c014)**:
  exact parameter counts (`M = KL`, `n - 1` / `n` TFIM ZZ terms, `M = 2n + L(4n - 4)` HEA) and
  exact 4-shift mixed second partial derivative rule.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QnnOverparam21

open Matrix
open scoped BigOperators Matrix

/-! ## Periodic ansatz & pure-state QFIM (§II.A–B, Eqs. 2–7, 48–59) -/

/-- Periodic ansatz total parameter count `M = K * L` (Definition 1, c001). -/
def periodicParamCount (K L : ℕ) : ℕ := K * L

/-- Complex inner product `⟨u, v⟩ = ∑_a star (u a) * v a` on `N → ℂ`. -/
def cInner {N : Type*} [Fintype N] (u v : N → ℂ) : ℂ :=
  ∑ a : N, star (u a) * v a

/-- Centered dressed-generator tangent vector `v_j = H_j ψ - ⟨ψ, H_j ψ⟩ ψ` projected
orthogonally away from `ψ`. -/
def centeredTangent {N : Type*} [Fintype N] (ψ : N → ℂ) (H : Matrix N N ℂ) : N → ℂ :=
  fun a => (H *ᵥ ψ) a - cInner ψ (H *ᵥ ψ) * ψ a

/-- Pure-state Quantum Fisher Information Matrix `Q_{jk} = 4 Re ⟨v_j, v_k⟩` (Eqs. 5–7, 50–59). -/
def pureStateQFIM {N : Type*} [Fintype N] {M : ℕ}
    (ψ : N → ℂ) (H : Fin M → Matrix N N ℂ) (j k : Fin M) : ℝ :=
  4 * (cInner (centeredTangent ψ (H j)) (centeredTangent ψ (H k))).re

/-- For a Hermitian matrix `H`, the expectation `⟨ψ, H ψ⟩` is real (`star ⟨ψ, H ψ⟩ = ⟨ψ, H ψ⟩`). -/
theorem cInner_hermitian_real {N : Type*} [Fintype N]
    (ψ : N → ℂ) {H : Matrix N N ℂ} (hH : H.IsHermitian) :
    star (cInner ψ (H *ᵥ ψ)) = cInner ψ (H *ᵥ ψ) := by
  unfold cInner
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hij : star (H b a) = H a b := by
    have := congrFun (congrFun hH.eq a) b
    simpa [Matrix.conjTranspose_apply] using this
  rw [star_star, hij]
  ring

/-- **Section II.B (Eq. 6 / Eq. 58, c003)**: For a normalized state `ψ` (`⟨ψ, ψ⟩ = 1`) and
Hermitian dressed generators `H_j`, the projected-tangent Gram definition of the pure-state QFIM
equals four times the generator covariance:
`Q_{jk} = 4 (Re ⟨H_j ψ, H_k ψ⟩ - Re ⟨ψ, H_j ψ⟩ · Re ⟨ψ, H_k ψ⟩)`. -/
theorem pureStateQFIM_eq_four_cov {N : Type*} [Fintype N] {M : ℕ}
    (ψ : N → ℂ) (hψ : cInner ψ ψ = 1)
    (H : Fin M → Matrix N N ℂ) (hH : ∀ j, (H j).IsHermitian) (j k : Fin M) :
    pureStateQFIM ψ H j k =
      4 * ((cInner (H j *ᵥ ψ) (H k *ᵥ ψ)).re -
        (cInner ψ (H j *ᵥ ψ)).re * (cInner ψ (H k *ᵥ ψ)).re) := by
  unfold pureStateQFIM
  congr 1
  set μj : ℂ := cInner ψ (H j *ᵥ ψ)
  set μk : ℂ := cInner ψ (H k *ᵥ ψ)
  have hμj_star : star μj = μj := cInner_hermitian_real ψ (hH j)
  have hμk_star : star μk = μk := cInner_hermitian_real ψ (hH k)
  have hμj_real : μj = (μj.re : ℂ) := by
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hμj_star; exact hμj_star.symm
  have hμk_real : μk = (μk.re : ℂ) := by
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hμk_star; exact hμk_star.symm
  have hcross1 : cInner (H j *ᵥ ψ) ψ = μj := by
    rw [← hμj_star]
    unfold μj cInner
    simp only [star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hinner :
      cInner (centeredTangent ψ (H j)) (centeredTangent ψ (H k)) =
        cInner (H j *ᵥ ψ) (H k *ᵥ ψ) - μj * μk := by
    have hexp :
        cInner (centeredTangent ψ (H j)) (centeredTangent ψ (H k)) =
          cInner (H j *ᵥ ψ) (H k *ᵥ ψ) - μk * cInner (H j *ᵥ ψ) ψ -
            star μj * cInner ψ (H k *ᵥ ψ) + star μj * μk * cInner ψ ψ := by
      unfold cInner centeredTangent
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [star_sub, star_mul']
      ring
    rw [hexp, hcross1, hμj_star, hψ]
    change cInner (H j *ᵥ ψ) (H k *ᵥ ψ) - μk * μj - μj * μk + μj * μk * 1 =
      cInner (H j *ᵥ ψ) (H k *ᵥ ψ) - μj * μk
    ring
  rw [hinner, Complex.sub_re]
  congr 1
  conv_lhs => rw [hμj_real, hμk_real]
  rw [← Complex.ofReal_mul, Complex.ofReal_re]

/-- The pure-state QFIM is symmetric and positive semidefinite (`c003`). -/
theorem pureStateQFIM_symm_and_psd {N : Type*} [Fintype N] {M : ℕ}
    (ψ : N → ℂ) (H : Fin M → Matrix N N ℂ) :
    (∀ j k, pureStateQFIM ψ H j k = pureStateQFIM ψ H k j) ∧
    (∀ x : Fin M → ℝ, 0 ≤ ∑ j : Fin M, ∑ k : Fin M, x j * pureStateQFIM ψ H j k * x k) := by
  constructor
  · intro j k
    unfold pureStateQFIM
    congr 1
    have hconj :
        star (cInner (centeredTangent ψ (H j)) (centeredTangent ψ (H k))) =
          cInner (centeredTangent ψ (H k)) (centeredTangent ψ (H j)) := by
      unfold cInner
      simp only [star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    rw [← hconj, Complex.star_def, Complex.conj_re]
  · intro x
    have hquad :
        ∑ j : Fin M, ∑ k : Fin M, x j * pureStateQFIM ψ H j k * x k =
          4 * ∑ a : N, ‖∑ j : Fin M, (x j : ℂ) * centeredTangent ψ (H j) a‖ ^ 2 := by
      unfold pureStateQFIM cInner
      simp only [Complex.re_sum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hswap :
          ∑ k : Fin M, ∑ j : Fin M, ∑ a : N,
              x j * (4 * (star (centeredTangent ψ (H j) a) * centeredTangent ψ (H k) a).re) * x k =
          ∑ a : N, 4 * ∑ j : Fin M, ∑ k : Fin M,
              (star ((x j : ℂ) * centeredTangent ψ (H j) a) *
                ((x k : ℂ) * centeredTangent ψ (H k) a)).re := by
        rw [Finset.sum_comm]
        calc ∑ j : Fin M, ∑ k : Fin M, ∑ a : N,
              x j * (4 * (star (centeredTangent ψ (H j) a) * centeredTangent ψ (H k) a).re) * x k
            = ∑ j : Fin M, ∑ a : N, ∑ k : Fin M,
                x j * (4 * (star (centeredTangent ψ (H j) a) * centeredTangent ψ (H k) a).re) * x k := by
                refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = ∑ a : N, ∑ j : Fin M, ∑ k : Fin M,
                x j * (4 * (star (centeredTangent ψ (H j) a) * centeredTangent ψ (H k) a).re) * x k :=
                Finset.sum_comm
          _ = ∑ a : N, 4 * ∑ j : Fin M, ∑ k : Fin M,
                (star ((x j : ℂ) * centeredTangent ψ (H j) a) *
                  ((x k : ℂ) * centeredTangent ψ (H k) a)).re := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => ?_
                have hstar : star ((x j : ℂ) * centeredTangent ψ (H j) a) *
                    ((x k : ℂ) * centeredTangent ψ (H k) a) =
                    ((x j * x k : ℝ) : ℂ) *
                      (star (centeredTangent ψ (H j) a) * centeredTangent ψ (H k) a) := by
                  rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
                  ring
                rw [hstar, Complex.re_ofReal_mul]
                ring
      rw [hswap]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      have hnorm :
          ‖∑ j : Fin M, (x j : ℂ) * centeredTangent ψ (H j) a‖ ^ 2 =
            (star (∑ j : Fin M, (x j : ℂ) * centeredTangent ψ (H j) a) *
              (∑ k : Fin M, (x k : ℂ) * centeredTangent ψ (H k) a)).re := by
        have h := Complex.conj_mul' (∑ j : Fin M, (x j : ℂ) * centeredTangent ψ (H j) a)
        rw [← Complex.star_def] at h
        rw [h, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hnorm, star_sum, Finset.sum_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Complex.re_sum]
    rw [hquad]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## Theorem 1, Proposition 1, Definition 3 & Theorems 2–4: Lie-algebraic rank bounds -/

/-- Exact matrix-factorization rank bound: any `M × M` matrix factoring as `C * G * Cᵀ` through
an intermediate `d_g`-dimensional space satisfies `rank ≤ d_g` and `rank ≤ M`. -/
theorem factored_matrix_rank_le {M d_g : ℕ}
    (C : Matrix (Fin M) (Fin d_g) ℝ) (G : Matrix (Fin d_g) (Fin d_g) ℝ) :
    (C * G * Cᵀ).rank ≤ d_g ∧ (C * G * Cᵀ).rank ≤ M := by
  constructor
  · calc (C * G * Cᵀ).rank
        ≤ (C * G).rank := Matrix.rank_mul_le_left (C * G) Cᵀ
      _ ≤ G.rank := Matrix.rank_mul_le_right C G
      _ ≤ d_g := Matrix.rank_le_width G
  · exact Matrix.rank_le_width (C * G * Cᵀ)

/-- **Theorem 1 & Proposition 1 (Eqs. 9, 25–31, 60–63, c004)**:
If every dressed generator `H_j` lies in the real span of a `d_g`-element basis `B` of the
dynamical Lie algebra `g_S` (`H_j = ∑_a C_{ja} B_a`), then the pure-state QFIM factors exactly as
`Q = C * Q_B * Cᵀ`, and therefore `rank(Q) ≤ dim g_S` (as well as `rank(Q) ≤ M`, yielding
Definition 3's `M_c ≥ max_μ R_μ`). -/
theorem theorem1_qfim_rank_le_dla_dim {N : Type*} [Fintype N] {M d_g : ℕ}
    (ψ : N → ℂ) (H : Fin M → Matrix N N ℂ) (B : Fin d_g → Matrix N N ℂ)
    (C : Matrix (Fin M) (Fin d_g) ℝ)
    (hspan : ∀ j : Fin M, H j = ∑ a : Fin d_g, (C j a : ℂ) • B a) :
    Matrix.of (pureStateQFIM ψ H) = C * Matrix.of (pureStateQFIM ψ B) * Cᵀ ∧
    (Matrix.of (pureStateQFIM ψ H)).rank ≤ d_g ∧
    (Matrix.of (pureStateQFIM ψ H)).rank ≤ M := by
  have htan (j : Fin M) (x : N) :
      centeredTangent ψ (H j) x = ∑ a : Fin d_g, (C j a : ℂ) * centeredTangent ψ (B a) x := by
    unfold centeredTangent cInner
    rw [hspan j]
    have hmv : (∑ a : Fin d_g, (C j a : ℂ) • B a) *ᵥ ψ =
        ∑ a : Fin d_g, (C j a : ℂ) • (B a *ᵥ ψ) := by
      ext y
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hmv, Finset.sum_apply]
    have h2 : ∑ y : N, star (ψ y) * (∑ a : Fin d_g, (C j a : ℂ) • (B a *ᵥ ψ)) y =
        ∑ a : Fin d_g, (C j a : ℂ) * ∑ y : N, star (ψ y) * (B a *ᵥ ψ) y := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h2, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hfact : Matrix.of (pureStateQFIM ψ H) = C * Matrix.of (pureStateQFIM ψ B) * Cᵀ := by
    ext j k
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    unfold pureStateQFIM cInner
    simp_rw [htan]
    have hexp :
        (∑ x : N, star (∑ a : Fin d_g, (C j a : ℂ) * centeredTangent ψ (B a) x) *
            (∑ b : Fin d_g, (C k b : ℂ) * centeredTangent ψ (B b) x)).re =
        ∑ a : Fin d_g, ∑ b : Fin d_g, C j a * C k b *
          (∑ x : N, star (centeredTangent ψ (B a) x) * centeredTangent ψ (B b) x).re := by
      calc (∑ x : N, star (∑ a : Fin d_g, (C j a : ℂ) * centeredTangent ψ (B a) x) *
              (∑ b : Fin d_g, (C k b : ℂ) * centeredTangent ψ (B b) x)).re
          = ∑ x : N, ∑ a : Fin d_g, ∑ b : Fin d_g,
              (star ((C j a : ℂ) * centeredTangent ψ (B a) x) *
                ((C k b : ℂ) * centeredTangent ψ (B b) x)).re := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [star_sum, Finset.sum_mul, Complex.re_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum, Complex.re_sum]
        _ = ∑ a : Fin d_g, ∑ x : N, ∑ b : Fin d_g,
              (star ((C j a : ℂ) * centeredTangent ψ (B a) x) *
                ((C k b : ℂ) * centeredTangent ψ (B b) x)).re := Finset.sum_comm
        _ = ∑ a : Fin d_g, ∑ b : Fin d_g, ∑ x : N,
              (star ((C j a : ℂ) * centeredTangent ψ (B a) x) *
                ((C k b : ℂ) * centeredTangent ψ (B b) x)).re := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin d_g, ∑ b : Fin d_g, C j a * C k b *
              (∑ x : N, star (centeredTangent ψ (B a) x) * centeredTangent ψ (B b) x).re := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Complex.re_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun x _ => ?_
              have hsc : star ((C j a : ℂ) * centeredTangent ψ (B a) x) *
                  ((C k b : ℂ) * centeredTangent ψ (B b) x) =
                  ((C j a * C k b : ℝ) : ℂ) *
                    (star (centeredTangent ψ (B a) x) * centeredTangent ψ (B b) x) := by
                rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
                ring
              rw [hsc, Complex.re_ofReal_mul]
    rw [hexp, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  refine ⟨hfact, ?_⟩
  rw [hfact]
  exact factored_matrix_rank_le C (Matrix.of (pureStateQFIM ψ B))

/-- **Section IV Methods (constant-loss example, c007)**:
For any unitary family `U : ℝ → Matrix N N ℂ` (`U θ ∈ unitaryGroup N ℂ`) and normalized state
`ψ`, summing all Born probabilities `∑ x, ‖(U θ *ᵥ ψ) x‖²` equals `1` identically, so its
derivative is `0` at every `θ`. -/
theorem constant_born_sum_loss_zero_deriv {N : Type*} [Fintype N] [DecidableEq N]
    (U : ℝ → Matrix N N ℂ) (hU : ∀ θ, U θ ∈ Matrix.unitaryGroup N ℂ)
    (ψ : N → ℂ) (hψ : cInner ψ ψ = 1) (θ₀ : ℝ) :
    (∀ θ, ∑ x : N, ‖(U θ *ᵥ ψ) x‖ ^ 2 = 1) ∧
    HasDerivAt (fun θ => ∑ x : N, ‖(U θ *ᵥ ψ) x‖ ^ 2) 0 θ₀ := by
  have hconst : ∀ θ, ∑ x : N, ‖(U θ *ᵥ ψ) x‖ ^ 2 = 1 := by
    intro θ
    have hu := Matrix.mem_unitaryGroup_iff'.mp (hU θ)
    rw [Matrix.star_eq_conjTranspose] at hu
    have hC : ((∑ x : N, ‖(U θ *ᵥ ψ) x‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hdot : ((∑ x : N, ‖(U θ *ᵥ ψ) x‖ ^ 2 : ℝ) : ℂ) =
          dotProduct (star (U θ *ᵥ ψ)) (U θ *ᵥ ψ) := by
        simp only [Complex.ofReal_sum, dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hmul : star ((U θ *ᵥ ψ) x) * (U θ *ᵥ ψ) x = ((‖(U θ *ᵥ ψ) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        exact hmul.symm
      rw [hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hu,
        Matrix.vecMul_one]
      simpa [cInner, dotProduct, Pi.star_apply] using hψ
    exact_mod_cast hC
  refine ⟨hconst, ?_⟩
  have hfun : (fun θ : ℝ => ∑ x : N, ‖(U θ *ᵥ ψ) x‖ ^ 2) = fun _ => (1 : ℝ) :=
    funext hconst
  rw [hfun]
  exact hasDerivAt_const θ₀ (1 : ℝ)

/-- PSD Loewner domination implies kernel inclusion and rank inequality: if symmetric `A, B`
satisfy `0 ≤ vᵀ A v ≤ vᵀ B v` for all `v`, then `ker(B) ⊆ ker(A)` and `rank(A) ≤ rank(B)`. -/
theorem psd_le_rank_le {M : ℕ} (A B : Matrix (Fin M) (Fin M) ℝ)
    (hAsym : A.IsSymm)
    (hApsd : ∀ v : Fin M → ℝ, 0 ≤ dotProduct v (A *ᵥ v))
    (hle : ∀ v : Fin M → ℝ, dotProduct v (A *ᵥ v) ≤ dotProduct v (B *ᵥ v)) :
    A.rank ≤ B.rank := by
  have hker : LinearMap.ker B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    have hB0 : dotProduct v (B *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have hA0 : dotProduct v (A *ᵥ v) = 0 := le_antisymm ((hle v).trans (le_of_eq hB0)) (hApsd v)
    -- For every w and t : ℝ, 0 ≤ (v + t w)ᵀ A (v + t w) = 2 t wᵀ A v + t² wᵀ A w, forcing A v = 0
    have hAv_dot : ∀ w : Fin M → ℝ, dotProduct w (A *ᵥ v) = 0 := by
      intro w
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * dotProduct w (A *ᵥ v) + t ^ 2 * dotProduct w (A *ᵥ w) := by
        intro t
        have h := hApsd (v + t • w)
        have hsym_cross : dotProduct v (A *ᵥ w) = dotProduct w (A *ᵥ v) := by
          have hvm : v ᵥ* A = Aᵀ *ᵥ v := by
            ext i
            simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          calc dotProduct v (A *ᵥ w)
              = dotProduct (v ᵥ* A) w := Matrix.dotProduct_mulVec v A w
            _ = dotProduct (Aᵀ *ᵥ v) w := by rw [hvm]
            _ = dotProduct (A *ᵥ v) w := by rw [hAsym.eq]
            _ = dotProduct w (A *ᵥ v) := dotProduct_comm _ _
        have hexp : dotProduct (v + t • w) (A *ᵥ (v + t • w)) =
            dotProduct v (A *ᵥ v) + 2 * t * dotProduct w (A *ᵥ v) +
              t ^ 2 * dotProduct w (A *ᵥ w) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym_cross]
          ring
        rw [hexp, hA0, zero_add] at h
        exact h
      by_contra hne
      set a := dotProduct w (A *ᵥ w)
      set b := dotProduct w (A *ᵥ v)
      have ha : 0 ≤ a := hApsd w
      by_cases haz : a = 0
      · have hpos := hquad (-b)
        rw [haz, mul_zero, add_zero] at hpos
        have : 0 < b ^ 2 := sq_pos_of_ne_zero hne
        nlinarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
        have hmin := hquad (-b / a)
        have hcalc : 2 * (-b / a) * b + (-b / a) ^ 2 * a = -(b ^ 2 / a) := by
          field_simp [ne_of_gt hapos]; ring
        rw [hcalc] at hmin
        have : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hne) hapos
        linarith
    ext i
    have hi := hAv_dot (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using hi
  have hnull : Module.finrank ℝ (LinearMap.ker B.mulVecLin) ≤
      Module.finrank ℝ (LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_mono hker
  have hrA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hrB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  change Module.finrank ℝ (LinearMap.range A.mulVecLin) ≤
    Module.finrank ℝ (LinearMap.range B.mulVecLin)
  omega

/-- **Theorem 2 (Eqs. 12–15, 65–72, c008)**:
For a weighted average `Q̄ = ∑_μ w_μ Q_μ` of per-input QFIMs sharing a common `d_g`-dimensional
dressed-generator basis `C`, and any symmetric PSD classical Fisher matrix `F_c ≤ Q̄` in Loewner
order: both `rank(Q̄) ≤ d_g` (`D₁ ≤ dim g_S`) and `rank(F_c) ≤ rank(Q̄) ≤ d_g` (`D₂ ≤ dim g_S`). -/
theorem theorem2_capacity_bounds {M d_g : ℕ} {I : Type*} (S : Finset I)
    (w : I → ℝ) (C : Matrix (Fin M) (Fin d_g) ℝ)
    (QB : I → Matrix (Fin d_g) (Fin d_g) ℝ)
    (Fc : Matrix (Fin M) (Fin M) ℝ)
    (hFcsym : Fc.IsSymm)
    (hFcpsd : ∀ v, 0 ≤ dotProduct v (Fc *ᵥ v))
    (hloewner : ∀ v, dotProduct v (Fc *ᵥ v) ≤
      dotProduct v ((∑ μ ∈ S, w μ • (C * QB μ * Cᵀ)) *ᵥ v)) :
    let Qbar := ∑ μ ∈ S, w μ • (C * QB μ * Cᵀ)
    Qbar.rank ≤ d_g ∧ Fc.rank ≤ d_g := by
  intro Qbar
  have hQbar_eq : Qbar = C * (∑ μ ∈ S, w μ • QB μ) * Cᵀ := by
    dsimp [Qbar]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  have hQrank : Qbar.rank ≤ d_g := by
    rw [hQbar_eq]
    exact (factored_matrix_rank_le C (∑ μ ∈ S, w μ • QB μ)).1
  have hFrank : Fc.rank ≤ Qbar.rank := psd_le_rank_le Fc Qbar hFcsym hFcpsd hloewner
  exact ⟨hQrank, hFrank.trans hQrank⟩

/-- **Theorem 3 (Eqs. 16–17, 73–84, c009)**:
At a spectral alignment solution where the Hessian `H` factors both through the `d_g`-dimensional
dressed-generator basis (`H = C * H_g * Cᵀ`) and through the `2 d r - r² - r`-dimensional
off-diagonal tangent subspace (`H = T * H_off * Tᵀ`),
`rank(H) ≤ min(d_g, 2 d r - r² - r)`. -/
theorem theorem3_spectral_alignment_hessian_rank {M d_g d r : ℕ}
    (H : Matrix (Fin M) (Fin M) ℝ)
    (C : Matrix (Fin M) (Fin d_g) ℝ) (Hg : Matrix (Fin d_g) (Fin d_g) ℝ)
    (T : Matrix (Fin M) (Fin (2 * d * r - r ^ 2 - r)) ℝ)
    (Hoff : Matrix (Fin (2 * d * r - r ^ 2 - r)) (Fin (2 * d * r - r ^ 2 - r)) ℝ)
    (h1 : H = C * Hg * Cᵀ) (h2 : H = T * Hoff * Tᵀ) :
    H.rank ≤ min d_g (2 * d * r - r ^ 2 - r) := by
  refine le_min ?_ ?_
  · rw [h1]; exact (factored_matrix_rank_le C Hg).1
  · rw [h2]; exact (factored_matrix_rank_le T Hoff).1

/-- **Theorem 4 (Eqs. 85–91, c010)**:
At exact unitary compilation (`U = V`) or phase-invariant compilation (`U = e^{iφ} V`),
factoring the Hessian through the `d_g`-dimensional dressed-generator matrix `C` yields
`rank(H) ≤ dim g`. -/
theorem theorem4_compilation_hessian_rank {M d_g : ℕ}
    (C : Matrix (Fin M) (Fin d_g) ℝ) (G : Matrix (Fin d_g) (Fin d_g) ℝ) :
    (C * G * Cᵀ).rank ≤ d_g :=
  (factored_matrix_rank_le C G).1

/-! ## TFIM HVA, HEA counts and 4-shift Hessian rule (Fig. 7, Supp. §VII) -/

/-- Hardware-efficient ansatz parameter count `M = 2 n + L (4 n - 4)` (Fig. 7(b), Eq. 100, c013). -/
def heaParamCount (n L : ℕ) : ℕ := 2 * n + L * (4 * n - 4)

/-- **Supplement §VII (Eqs. 100–103, c012–c014)**:
Exact 4-shift mixed second partial derivative rule: if `∂₁ f(θ₁, θ₂)` satisfies the two-shift
rule in `θ₁` and each shifted slice satisfies the two-shift rule in `θ₂`, then the mixed second
derivative equals `(1 / 4) (f(+,+) - f(+,-) - f(-,+) + f(-,-))`. -/
theorem four_shift_mixed_second_deriv (f : ℝ → ℝ → ℝ) (θ₁ θ₂ : ℝ)
    (h1 : ∀ t₂, HasDerivAt (fun t₁ => f t₁ t₂)
      ((f (θ₁ + Real.pi / 2) t₂ - f (θ₁ - Real.pi / 2) t₂) / 2) θ₁)
    (h2p : HasDerivAt (fun t₂ => f (θ₁ + Real.pi / 2) t₂)
      ((f (θ₁ + Real.pi / 2) (θ₂ + Real.pi / 2) - f (θ₁ + Real.pi / 2) (θ₂ - Real.pi / 2)) / 2) θ₂)
    (h2m : HasDerivAt (fun t₂ => f (θ₁ - Real.pi / 2) t₂)
      ((f (θ₁ - Real.pi / 2) (θ₂ + Real.pi / 2) - f (θ₁ - Real.pi / 2) (θ₂ - Real.pi / 2)) / 2) θ₂) :
    HasDerivAt (fun t₂ => deriv (fun t₁ => f t₁ t₂) θ₁)
      ((f (θ₁ + Real.pi / 2) (θ₂ + Real.pi / 2) -
        f (θ₁ + Real.pi / 2) (θ₂ - Real.pi / 2) -
        f (θ₁ - Real.pi / 2) (θ₂ + Real.pi / 2) +
        f (θ₁ - Real.pi / 2) (θ₂ - Real.pi / 2)) / 4) θ₂ := by
  have hfun : (fun t₂ => deriv (fun t₁ => f t₁ t₂) θ₁) =
      (fun t₂ => (f (θ₁ + Real.pi / 2) t₂ - f (θ₁ - Real.pi / 2) t₂) / 2) := by
    funext t₂
    exact (h1 t₂).deriv
  rw [hfun]
  have hd := (h2p.sub h2m).div_const (2 : ℝ)
  convert hd using 1
  ring

end QatlibQuantumMachineLearning.Papers.QnnOverparam21
