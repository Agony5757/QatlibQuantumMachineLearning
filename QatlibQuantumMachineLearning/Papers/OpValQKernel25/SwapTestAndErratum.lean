module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import QatlibQuantumMachineLearning.Papers.OpValQKernel25.OperatorValuedKernel

set_option autoImplicit false

/-!
# Swap-Test Circuit Implementation and Confirmed Non-PSD Counterexample (`OpValQKernel25`)

Formalization of Appendix D (Eqs. (2)–(10), Figs. 7–8) and formal refutation of confirmed source
erratum `e001` (Definition 3.1 Eq. (1) & Appendix D Eqs. (8)–(10) non-PSD counterexample, plus
Remark 3.3 / Section 5.1 non-Hermiticity of `ρ_x ρ_z`) for:
Hachem Kadri, Joachim Tomasi, Yuka Hashimoto, and Sandrine Anthoine,
*Position: Quantum Kernel Machines Should Move Beyond Scalar-Valued Kernels to Realize Their Potential*,
ICML 2026 (PMLR 306) / arXiv:2506.03779v2.

## Main Results
- **Appendix D Swap-Test Evolution & Post-Selection (`swapTestPsi3_eq`,
  `swapTest_postselect_prob`, `swapTest_partialTrace_eq_eq8`, `swapTestFeatureMat_isDensity`)**:
  Models the exact 3-register swap-test circuit `|Ψ₀⟩ → |Ψ₁⟩ → |Ψ₂⟩ → |Ψ₃⟩` (Eqs. (2)–(5)),
  proves exact post-selection probability `P(|0⟩_a) = (1 + |⟨ψ_z|ψ_x⟩|²) / 2 ∈ [1/2, 1]`, proves
  that tracing out `Z` from the post-selected `|0⟩_a` state `η₁` equals Eq. (8)'s exact formula
  `swapTestFeatureMat ψ_x ψ_z`, and proves every `swapTestFeatureMat ψ_x ψ_z` is a valid trace-1
  Hermitian PSD density matrix.
- **2-Qubit `SWAP` Unitarity & Non-Separability (`swap2Mat_unitary_and_nonseparable`)**:
  Proves the 2-qubit `SWAP` operator is unitary AND strictly non-separable (`∄ A B, SWAP = A ⊗ B`),
  satisfying Definition 3.1's non-separability requirement.
- **Confirmed Erratum `e001` (`erratum_def31_and_eq8_non_psd_counterexample`)**:
  Proves that Definition 3.1 Eq. (1) omits block-Gram positivity of `[σ_X^{x_i, x_j}]` AND that
  the paper's own Appendix D Eqs. (8)–(10) & Fig. 8 swap-test circuit yields a **strictly non-PSD**
  operator-valued kernel (admitting NO vector-valued RKHS by Theorem A.3): on 1-qubit orthogonal
  states `|0⟩, |1⟩` with `U_{YX} = SWAP` and any trace-1 density `ρ_Y`, Eq. (8)–(10) gives
  `K(0,0) = |0⟩⟨0|`, `K(1,1) = |1⟩⟨1|`, `K(0,1) = K(1,0) = (1/2) I₂`, whose quadratic form on
  `y₀ = 2|1⟩, y₁ = -|1⟩` equals `-1 < 0`.
- **Remark 3.3 / Section 5.1 Non-Hermiticity (`erratum_remark33_rho_product_nonhermitian`)**:
  Exhibits 1-qubit pure states `|0⟩` and `|+⟩` for which `σ_X^{0,+} = ρ_0 ρ_+` is NOT Hermitian,
  so `ρ_x ρ_z` is not a valid density matrix whenever `[ρ_x, ρ_z] ≠ 0`.
-/

namespace QatlibQuantumMachineLearning.Papers.OpValQKernel25

open scoped Matrix ComplexOrder

public section

/-! ## Section 1: Appendix D Swap-Test Circuit Evolution and Reduced Feature Matrix (Eqs. (2)–(8)) -/

/-- Hadamard gate acting on the ancilla register `a : Bool` of a 3-register state on
`Bool × Fin m × Fin m` (`a, Z, X`). -/
noncomputable def hadamardAncilla {m : ℕ} (Ψ : Bool × Fin m × Fin m → ℂ) :
    Bool × Fin m × Fin m → ℂ
  | (false, z, x) => ((Real.sqrt 2 : ℂ)⁻¹) * (Ψ (false, z, x) + Ψ (true, z, x))
  | (true, z, x) => ((Real.sqrt 2 : ℂ)⁻¹) * (Ψ (false, z, x) - Ψ (true, z, x))

/-- Controlled-SWAP gate `CSWAP_{aZX}` acting on `Bool × Fin m × Fin m`: leaves `(z, x)` unchanged
when `a = false` (`|0⟩_a`) and swaps `(z, x)` when `a = true` (`|1⟩_a`). -/
def cswapGate {m : ℕ} (Ψ : Bool × Fin m × Fin m → ℂ) : Bool × Fin m × Fin m → ℂ
  | (false, z, x) => Ψ (false, z, x)
  | (true, z, x) => Ψ (true, x, z)

/-- Initial swap-test state `|Ψ₀⟩ = |0⟩_a |ψ_z⟩_Z |ψ_x⟩_X` (Eq. (2), suppressing tensor factor
`|ϕ⟩_Y`). -/
def swapTestPsi0 {m : ℕ} (ψz ψx : Fin m → ℂ) : Bool × Fin m × Fin m → ℂ
  | (false, z, x) => ψz z * ψx x
  | (true, _, _) => 0

/-- State `|Ψ₁⟩ = (H_a ⊗ I_{ZX}) |Ψ₀⟩` (Eq. (3)). -/
noncomputable def swapTestPsi1 {m : ℕ} (ψz ψx : Fin m → ℂ) : Bool × Fin m × Fin m → ℂ :=
  hadamardAncilla (swapTestPsi0 ψz ψx)

/-- State `|Ψ₂⟩ = CSWAP_{aZX} |Ψ₁⟩` (Eq. (4)). -/
noncomputable def swapTestPsi2 {m : ℕ} (ψz ψx : Fin m → ℂ) : Bool × Fin m × Fin m → ℂ :=
  cswapGate (swapTestPsi1 ψz ψx)

/-- Final pre-measurement state `|Ψ₃⟩ = (H_a ⊗ I_{ZX}) |Ψ₂⟩` (Eq. (5)). -/
noncomputable def swapTestPsi3 {m : ℕ} (ψz ψx : Fin m → ℂ) : Bool × Fin m × Fin m → ℂ :=
  hadamardAncilla (swapTestPsi2 ψz ψx)

/-- **Appendix D Eq. (5) (Exact Swap-Test Final State)**:
`|Ψ₃⟩ = (1/2) [ |0⟩_a (|ψ_z⟩|ψ_x⟩ + |ψ_x⟩|ψ_z⟩) + |1⟩_a (|ψ_z⟩|ψ_x⟩ - |ψ_x⟩|ψ_z⟩) ]`. -/
theorem swapTestPsi3_eq {m : ℕ} (ψz ψx : Fin m → ℂ) (z x : Fin m) :
    swapTestPsi3 ψz ψx (false, z, x) = (1 / 2 : ℂ) * (ψz z * ψx x + ψx z * ψz x) ∧
    swapTestPsi3 ψz ψx (true, z, x) = (1 / 2 : ℂ) * (ψz z * ψx x - ψx z * ψz x) := by
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, hs2_sq, one_div]
  constructor
  · simp only [swapTestPsi3, swapTestPsi2, swapTestPsi1, swapTestPsi0, hadamardAncilla, cswapGate,
      add_zero, sub_zero]
    linear_combination (ψz z * ψx x + ψx z * ψz x) * hinv_sq
  · simp only [swapTestPsi3, swapTestPsi2, swapTestPsi1, swapTestPsi0, hadamardAncilla, cswapGate,
      add_zero, sub_zero]
    linear_combination (ψz z * ψx x - ψx z * ψz x) * hinv_sq

/-- **Figure 7 & Appendix D Eq. (7) (Exact Ancilla `|0⟩_a` Post-Selection Probability)**:
For unit vectors `ψ_z, ψ_x` (`⟨ψ_z|ψ_z⟩ = ⟨ψ_x|ψ_x⟩ = 1`), the probability of measuring the
ancilla qubit in `|0⟩_a` is `(1 + |⟨ψ_z|ψ_x⟩|²) / 2`, which lies in `[1/2, 1]`. -/
theorem swapTest_postselect_prob {m : ℕ} {ψz ψx : Fin m → ℂ}
    (hz : star ψz ⬝ᵥ ψz = 1) (hx : star ψx ⬝ᵥ ψx = 1) :
    (∑ z : Fin m, ∑ x : Fin m, Complex.normSq (swapTestPsi3 ψz ψx (false, z, x))) =
      (1 + Complex.normSq (star ψz ⬝ᵥ ψx)) / 2 ∧
    (1 / 2 : ℝ) ≤ (1 + Complex.normSq (star ψz ⬝ᵥ ψx)) / 2 := by
  have hnorm_sum : ∀ u : Fin m → ℂ, star u ⬝ᵥ u = 1 →
      ∑ a : Fin m, star (u a) * u a = 1 := fun u hu => hu
  have hcomp :
      (((∑ z : Fin m, ∑ x : Fin m,
          Complex.normSq (swapTestPsi3 ψz ψx (false, z, x))) : ℝ) : ℂ) =
      (((1 + Complex.normSq (star ψz ⬝ᵥ ψx)) / 2 : ℝ) : ℂ) := by
    have hnormSq_eq : ∀ w : ℂ, ((Complex.normSq w : ℝ) : ℂ) = star w * w := by
      intro w
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    push_cast
    simp_rw [hnormSq_eq, (swapTestPsi3_eq ψz ψx _ _).1]
    have hstar_half : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
    have hexpand : ∀ z x : Fin m,
        star ((1 / 2 : ℂ) * (ψz z * ψx x + ψx z * ψz x)) *
          ((1 / 2 : ℂ) * (ψz z * ψx x + ψx z * ψz x)) =
        (1 / 4 : ℂ) * (
          (star (ψz z) * ψz z) * (star (ψx x) * ψx x) +
          (star (ψx z) * ψx z) * (star (ψz x) * ψz x) +
          (star (ψz z) * ψx z) * (star (ψx x) * ψz x) +
          (star (ψx z) * ψz z) * (star (ψz x) * ψx x)) := by
      intro z x
      simp only [star_mul', star_add, hstar_half]
      ring
    simp_rw [hexpand, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hprod : ∀ (f g : Fin m → ℂ),
        ∑ z : Fin m, ∑ x : Fin m, f z * g x = (∑ z : Fin m, f z) * (∑ x : Fin m, g x) := by
      intro f g
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum Finset.univ g (f z)).symm
    rw [hprod, hprod, hprod, hprod]
    have h1 : ∑ z : Fin m, star (ψz z) * ψz z = 1 := hz
    have h2 : ∑ x : Fin m, star (ψx x) * ψx x = 1 := hx
    have h3 : ∑ x : Fin m, star (ψx x) * ψz x = star (star ψz ⬝ᵥ ψx) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    have h4 : ∑ z : Fin m, star (ψz z) * ψx z = star ψz ⬝ᵥ ψx := rfl
    rw [h1, h2, h3, h4]
    ring
  exact ⟨Complex.ofReal_injective hcomp, by have := Complex.normSq_nonneg (star ψz ⬝ᵥ ψx); linarith⟩

/-- Appendix D Eq. (8) swap-test reduced feature matrix on register `X`:
`σ_X^{x,z} = (ρ_x + ρ_z + ⟨ψ_x|ψ_z⟩ |ψ_x⟩⟨ψ_z| + ⟨ψ_z|ψ_x⟩ |ψ_z⟩⟨ψ_x|) / (2 (1 + |⟨ψ_z|ψ_x⟩|²))`. -/
noncomputable def swapTestFeatureMat {m : ℕ} (ψx ψz : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  let denom : ℂ := ((2 * (1 + Complex.normSq (star ψz ⬝ᵥ ψx)) : ℝ) : ℂ)
  denom⁻¹ • (
    pureDensity ψx + pureDensity ψz +
    (star ψx ⬝ᵥ ψz) • Matrix.of (fun a b => ψx a * star (ψz b)) +
    (star ψz ⬝ᵥ ψx) • Matrix.of (fun a b => ψz a * star (ψx b)))

/-- **Appendix D Eqs. (7)–(8) (Exact Partial-Trace Derivation of `σ_X^{x,z}`)**:
Normalizing the `|0⟩_a`-projected state of `|Ψ₃⟩` by `P(|0⟩_a)` and taking the partial trace over
register `Z` produces identically Eq. (8)'s `swapTestFeatureMat ψ_x ψ_z`. -/
theorem swapTest_partialTrace_eq_eq8 {m : ℕ} {ψx ψz : Fin m → ℂ}
    (hx : star ψx ⬝ᵥ ψx = 1) (hz : star ψz ⬝ᵥ ψz = 1) :
    let p0 : ℝ := (1 + Complex.normSq (star ψz ⬝ᵥ ψx)) / 2
    Matrix.of (fun a b : Fin m =>
      ((p0 : ℂ)⁻¹) * ∑ z : Fin m,
        swapTestPsi3 ψz ψx (false, z, a) * star (swapTestPsi3 ψz ψx (false, z, b))) =
      swapTestFeatureMat ψx ψz := by
  intro p0
  ext a b
  simp only [swapTestFeatureMat, pureDensity, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul]
  have hp0_ne : (p0 : ℂ) ≠ 0 := by
    have hpos : (0 : ℝ) < p0 := by
      have := Complex.normSq_nonneg (star ψz ⬝ᵥ ψx); dsimp only [p0]; linarith
    exact_mod_cast hpos.ne'
  have hden_eq : (p0 : ℂ)⁻¹ * (1 / 4 : ℂ) =
      (((2 * (1 + Complex.normSq (star ψz ⬝ᵥ ψx)) : ℝ) : ℂ)⁻¹) := by
    have h2 : (((2 * (1 + Complex.normSq (star ψz ⬝ᵥ ψx)) : ℝ) : ℂ)) = 4 * (p0 : ℂ) := by
      dsimp only [p0]; push_cast; ring
    rw [h2, mul_inv]
    ring
  have hstar_half : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  have hterm : ∀ z : Fin m,
      swapTestPsi3 ψz ψx (false, z, a) * star (swapTestPsi3 ψz ψx (false, z, b)) =
      (1 / 4 : ℂ) * (
        (star (ψz z) * ψz z) * (ψx a * star (ψx b)) +
        (star (ψx z) * ψx z) * (ψz a * star (ψz b)) +
        (star (ψx z) * ψz z) * (ψx a * star (ψz b)) +
        (star (ψz z) * ψx z) * (ψz a * star (ψx b))) := by
    intro z
    rw [(swapTestPsi3_eq ψz ψx z a).1, (swapTestPsi3_eq ψz ψx z b).1]
    simp only [star_mul', star_add, hstar_half]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  have h1 : ∑ z : Fin m, star (ψz z) * ψz z = 1 := hz
  have h2 : ∑ z : Fin m, star (ψx z) * ψx z = 1 := hx
  have h3 : ∑ z : Fin m, star (ψx z) * ψz z = star ψx ⬝ᵥ ψz := rfl
  have h4 : ∑ z : Fin m, star (ψz z) * ψx z = star ψz ⬝ᵥ ψx := rfl
  rw [h1, h2, h3, h4, one_mul, one_mul, ← mul_assoc, hden_eq]

/-- **Density-Matrix Validity of Eq. (8)**:
For any unit vectors `ψ_x, ψ_z`, `swapTestFeatureMat ψ_x ψ_z` is a genuine density matrix:
Hermitian, positive semidefinite, and trace `1`. -/
theorem swapTestFeatureMat_isDensity {m : ℕ} {ψx ψz : Fin m → ℂ}
    (hx : star ψx ⬝ᵥ ψx = 1) (hz : star ψz ⬝ᵥ ψz = 1) :
    (swapTestFeatureMat ψx ψz).PosSemidef ∧
    Matrix.trace (swapTestFeatureMat ψx ψz) = 1 := by
  rw [← swapTest_partialTrace_eq_eq8 hx hz]
  set p0 : ℝ := (1 + Complex.normSq (star ψz ⬝ᵥ ψx)) / 2
  have hp0_pos : 0 < p0 := by
    have := Complex.normSq_nonneg (star ψz ⬝ᵥ ψx); dsimp only [p0]; linarith
  have hp0_inv_nn : (0 : ℂ) ≤ ((p0 : ℂ)⁻¹) := by
    rw [← Complex.ofReal_inv]
    exact_mod_cast (inv_pos.mpr hp0_pos).le
  constructor
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_sum, star_star]
      have hstar_p0 : star ((p0 : ℂ)⁻¹) = (p0 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      rw [hstar_p0]
      congr 1
      refine Finset.sum_congr rfl fun z _ => mul_comm _ _
    · intro v
      have hquad :
          star v ⬝ᵥ (Matrix.of (fun a b : Fin m =>
            ((p0 : ℂ)⁻¹) * ∑ z : Fin m,
              swapTestPsi3 ψz ψx (false, z, a) * star (swapTestPsi3 ψz ψx (false, z, b)))) *ᵥ v =
          ((p0 : ℂ)⁻¹) * ∑ z : Fin m,
            star (∑ b : Fin m, swapTestPsi3 ψz ψx (false, z, b) * star (v b)) *
              (∑ a : Fin m, swapTestPsi3 ψz ψx (false, z, a) * star (v a)) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [hquad]
      refine mul_nonneg hp0_inv_nn (Finset.sum_nonneg fun z _ => ?_)
      rw [Complex.star_def, Complex.conj_mul']
      exact_mod_cast sq_nonneg ‖∑ a : Fin m, swapTestPsi3 ψz ψx (false, z, a) * star (v a)‖
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hnormSq : ∀ z a : Fin m,
        swapTestPsi3 ψz ψx (false, z, a) * star (swapTestPsi3 ψz ψx (false, z, a)) =
          ((Complex.normSq (swapTestPsi3 ψz ψx (false, z, a)) : ℝ) : ℂ) := by
      intro z a
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    simp_rw [hnormSq]
    have hsum :
        (∑ z : Fin m, ∑ a : Fin m,
          ((Complex.normSq (swapTestPsi3 ψz ψx (false, z, a)) : ℝ) : ℂ)) = (p0 : ℂ) := by
      have hp := (swapTest_postselect_prob hz hx).1
      exact_mod_cast hp
    rw [hsum]
    exact inv_mul_cancel₀ (by exact_mod_cast hp0_pos.ne')

/-! ## Section 2: 2-Qubit Non-Separable SWAP and Confirmed Erratum `e001` -/

/-- 2-qubit SWAP unitary matrix on `Fin 2 × Fin 2`: `SWAP |a, b⟩ = |b, a⟩`. -/
def swap2Mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- **Unitarity and Strict Non-Separability of 2-Qubit `SWAP`**:
`swap2Mat` is a valid unitary matrix in `U(4)` AND cannot be factored as a Kronecker product
`A ⊗ B` for any `2 × 2` matrices `A, B`, satisfying Definition 3.1's non-separability condition. -/
theorem swap2Mat_unitary_and_nonseparable :
    swap2Mat ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
    ¬ ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ), swap2Mat = Matrix.kroneckerMap (· * ·) A B := by
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    change swap2Mat * swap2Matᴴ = 1
    ext ⟨a, b⟩ ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [swap2Mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  · rintro ⟨A, B, hEq⟩
    have h00 : A 0 0 * B 0 0 = 1 := by
      have h := congrFun (congrFun hEq (0, 0)) (0, 0)
      simpa [swap2Mat, Matrix.kroneckerMap_apply] using h.symm
    have h11 : A 1 1 * B 1 1 = 1 := by
      have h := congrFun (congrFun hEq (1, 1)) (1, 1)
      simpa [swap2Mat, Matrix.kroneckerMap_apply] using h.symm
    have h01 : A 0 0 * B 1 1 = 0 := by
      have h := congrFun (congrFun hEq (0, 1)) (0, 1)
      simpa [swap2Mat, Matrix.kroneckerMap_apply] using h.symm
    have hprod : (A 0 0 * B 0 0) * (A 1 1 * B 1 1) = (A 0 0 * B 1 1) * (A 1 1 * B 0 0) := by ring
    rw [h00, h11, h01, one_mul, zero_mul] at hprod
    exact one_ne_zero hprod

/-- Action of `qovkMap` under `U_{YX} = SWAP`: for any `2 × 2` output matrix `ρ_Y` of trace `1`,
`Tr_X[SWAP (ρ_Y ⊗ A) SWAP†] = A`. -/
theorem qovkMap_swap2_eq {ρY A : Matrix (Fin 2) (Fin 2) ℂ} (htr : Matrix.trace ρY = 1) :
    qovkMap ρY swap2Mat A = A := by
  ext a b
  have htr' : ρY 0 0 + ρY 1 1 = 1 := by
    simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using htr
  fin_cases a <;> fin_cases b <;>
    (simp only [qovkMap, partialTraceX, swap2Mat, Matrix.of_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two];
     simp; linear_combination A _ _ * htr')

/-- **Confirmed Erratum `e001` (Counterexample Refuting Definition 3.1 Eq. (1) & Appendix D
Eqs. (8)–(10) Swap-Test Circuit)**:
Definition 3.1 Eq. (1) omits block-Gram positivity of `[σ_X^{x_i, x_j}]`, and the paper's own
Appendix D Eqs. (8)–(10) & Fig. 8 swap-test construction produces a **strictly non-PSD**
operator-valued kernel even though every `σ_X^{x,z}` is a genuine density matrix and `U_{YX}` is
a non-separable unitary:
- Take 1-qubit orthogonal inputs `ψ₀ = |0⟩`, `ψ₁ = |1⟩`, `ρ_Y = |0⟩⟨0|`, and `U_{YX} = SWAP`.
- Eq. (8) yields density matrices `σ_X^{0,0} = |0⟩⟨0|`, `σ_X^{1,1} = |1⟩⟨1|`, and
  `σ_X^{0,1} = σ_X^{1,0} = (1/2) I₂`.
- Eq. (10) yields `K(i, j) = σ_X^{i,j}`.
- On `y₀ = (0, 2)`, `y₁ = (0, -1)`, `∑_{i,j} ⟨y_i, K(i, j) y_j⟩ = -1 < 0`, strictly refuting
  Definition A.1 (`¬ IsPsdOVK K`) and therefore admitting NO reproducing kernel Hilbert space
  (`¬ Nonempty (FiniteVectorRKHS K)`) by Theorem A.3! -/
theorem erratum_def31_and_eq8_non_psd_counterexample :
    let ψ : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
    let ρY : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
    let K : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun i j => qovkMap ρY swap2Mat (swapTestFeatureMat (ψ i) (ψ j))
    let y : Fin 2 → Fin 2 → ℂ := ![ ![0, 2], ![0, -1] ]
    ρY.PosSemidef ∧ Matrix.trace ρY = 1 ∧
    (∀ i j : Fin 2, (swapTestFeatureMat (ψ i) (ψ j)).PosSemidef ∧
      Matrix.trace (swapTestFeatureMat (ψ i) (ψ j)) = 1) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, star (y i) ⬝ᵥ (K i j *ᵥ y j)) = (-1 : ℂ) ∧
    ¬ IsPsdOVK K ∧
    ¬ Nonempty (FiniteVectorRKHS K) := by
  intro ψ ρY K y
  have hψ0 : star (ψ 0) ⬝ᵥ ψ 0 = 1 := by simp [ψ, dotProduct, Fin.sum_univ_two]
  have hψ1 : star (ψ 1) ⬝ᵥ ψ 1 = 1 := by simp [ψ, dotProduct, Fin.sum_univ_two]
  have hψ_unit : ∀ i : Fin 2, star (ψ i) ⬝ᵥ ψ i = 1 := by
    intro i; fin_cases i; exact hψ0; exact hψ1
  have hρY_psd : ρY.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hρY_tr : Matrix.trace ρY = 1 := by
    simp [ρY, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hdens : ∀ i j : Fin 2, (swapTestFeatureMat (ψ i) (ψ j)).PosSemidef ∧
      Matrix.trace (swapTestFeatureMat (ψ i) (ψ j)) = 1 :=
    fun i j => swapTestFeatureMat_isDensity (hψ_unit i) (hψ_unit j)
  have hK_eq : ∀ i j : Fin 2, K i j = swapTestFeatureMat (ψ i) (ψ j) :=
    fun i j => qovkMap_swap2_eq hρY_tr
  have hdot01 : star (ψ 0) ⬝ᵥ ψ 1 = 0 := by simp [ψ, dotProduct, Fin.sum_univ_two]
  have hdot10 : star (ψ 1) ⬝ᵥ ψ 0 = 0 := by simp [ψ, dotProduct, Fin.sum_univ_two]
  have hK00 : K 0 0 = Matrix.diagonal ![(1 : ℂ), 0] := by
    rw [hK_eq, swapTestFeatureMat, hψ0]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pureDensity, ψ]
    norm_num
  have hK11 : K 1 1 = Matrix.diagonal ![(0 : ℂ), 1] := by
    rw [hK_eq, swapTestFeatureMat, hψ1]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pureDensity, ψ]
    norm_num
  have hK01 : K 0 1 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hK_eq, swapTestFeatureMat, hdot01, hdot10]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pureDensity, ψ]
  have hK10 : K 1 0 = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hK_eq, swapTestFeatureMat, hdot01, hdot10]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pureDensity, ψ]
  have hquad : (∑ i : Fin 2, ∑ j : Fin 2, star (y i) ⬝ᵥ (K i j *ᵥ y j)) = (-1 : ℂ) := by
    simp only [Fin.sum_univ_two, hK00, hK01, hK10, hK11]
    simp [y, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    rw [map_ofNat]
    norm_num
  have hnot_psd : ¬ IsPsdOVK K := by
    intro hpsd
    have hnn := hpsd.2 y
    rw [hquad, Complex.le_def] at hnn
    norm_num at hnn
  have hnot_rkhs : ¬ Nonempty (FiniteVectorRKHS K) := by
    intro h
    exact hnot_psd ((ovk_rkhs_bijection_finite K).mp h)
  exact ⟨hρY_psd, hρY_tr, hdens, hquad, hnot_psd, hnot_rkhs⟩

/-- **Remark 3.3 / Section 5.1 Non-Hermiticity of `σ_X^{x,z} = ρ_x ρ_z`**:
When two pure input density matrices `ρ_x = |φ(x)⟩⟨φ(x)|` and `ρ_z = |φ(z)⟩⟨φ(z)|` do not
commute — witnessed on 1 qubit by `|0⟩` and `|+⟩ = (1/√2)(|0⟩ + |1⟩)` — their matrix product
`ρ_0 ρ_+` is NOT Hermitian (`(ρ_0 ρ_+)† ≠ ρ_0 ρ_+`, with `(0, 1)` entry `1/2 ≠ 0 = (1, 0)` entry).
Thus `σ_X^{x,z} = ρ_x ρ_z` fails to be a density matrix (or even a Hermitian operator), even
though its trace `Tr(ρ_0 ρ_+) = 1/2` happens to be real. -/
theorem erratum_remark33_rho_product_nonhermitian :
    let φ0 : Fin 2 → ℂ := ![1, 0]
    let φp : Fin 2 → ℂ := ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
    let ρ0 : Matrix (Fin 2) (Fin 2) ℂ := pureDensity φ0
    let ρp : Matrix (Fin 2) (Fin 2) ℂ := pureDensity φp
    ρ0.PosSemidef ∧ ρp.PosSemidef ∧
    Matrix.trace ρ0 = 1 ∧ Matrix.trace ρp = 1 ∧
    Matrix.trace (ρ0 * ρp) = (1 / 2 : ℂ) ∧
    ¬ (ρ0 * ρp).IsHermitian := by
  intro φ0 φp ρ0 ρp
  have hs2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs2_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hinv_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← mul_inv, hs2_sq, one_div]
  have hstar_s : star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hpure_psd : ∀ u : Fin 2 → ℂ, (pureDensity u).PosSemidef := by
    intro u
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext a b; simp [pureDensity, Matrix.conjTranspose_apply, mul_comm], fun v => ?_⟩
    have hq : star v ⬝ᵥ (pureDensity u) *ᵥ v = star (star u ⬝ᵥ v) * (star u ⬝ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, pureDensity, Matrix.of_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hq, Complex.star_def, Complex.conj_mul']
    exact_mod_cast sq_nonneg ‖star u ⬝ᵥ v‖
  have htr0 : Matrix.trace ρ0 = 1 := by
    simp [ρ0, pureDensity, φ0, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have htrp : Matrix.trace ρp = 1 := by
    simp only [ρp, pureDensity, φp, Matrix.trace, Matrix.diag_apply, Matrix.of_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hstar_s]
    rw [hinv_sq]; norm_num
  have htr0p : Matrix.trace (ρ0 * ρp) = (1 / 2 : ℂ) := by
    simp only [ρ0, ρp, pureDensity, φ0, φp, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hstar_s, star_one, star_zero]
    ring_nf
    linear_combination hinv_sq
  have hnot_herm : ¬ (ρ0 * ρp).IsHermitian := by
    intro hh
    have h01 := congrFun (congrFun hh.eq 0) 1
    simp only [Matrix.conjTranspose_apply, Matrix.mul_apply, ρ0, ρp, pureDensity, φ0, φp,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      hstar_s, star_zero, star_one, zero_mul, add_zero, one_mul] at h01
    rw [hinv_sq] at h01
    norm_num at h01
  exact ⟨hpure_psd φ0, hpure_psd φp, htr0, htrp, htr0p, hnot_herm⟩

end

end QatlibQuantumMachineLearning.Papers.OpValQKernel25
