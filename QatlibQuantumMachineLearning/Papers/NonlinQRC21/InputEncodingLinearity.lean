module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Nonlinear Input Transformations Are Ubiquitous in Quantum Reservoir Computing:
# Basis Linearity Criterion, Coherent vs Mixed Reset, Channel Mixtures, Finite-Dimensional Lindbladian Analysis, and Confirmed Errata

Formalization of the mathematical results of:
* L. C. G. Govia, G. J. Ribeill, G. E. Rowlands, and T. A. Ohki,
  "Nonlinear input transformations are ubiquitous in quantum reservoir computing",
  Phys. Rev. Research 4, 023007 (2022) / arXiv:2107.00147v1 (2021).

Covers:
* **Section II.A Eqs. (5)–(6) (p. 3)**:
  - Orthogonal-basis linearity criterion: for any Hilbert–Schmidt orthogonal operator basis `{τ_m}`
    (`Tr(τ_mᴴ τ_k) = c_m δ_{mk}` with `c_m ≠ 0`), `Tr(τ_kᴴ ρ(u)) = c_k a_k(u)` for
    `ρ(u) = ∑_m a_m(u) τ_m`, so all basis expectations are affine in `u` iff all basis coefficients
    are affine in `u`, and affine-ness is preserved under any linear basis transformation.
* **Section III.A Eqs. (23)–(24), (27) (p. 5)**:
  - Coherent qubit re-initialization `|σ(u)⟩ = √(1 - u)|0⟩ + √u |1⟩` (Eq. (23)) yields affine
    `⟨Z⟩ = 1 - 2 u` and strictly nonlinear `⟨X⟩ = 2 √(u (1 - u))` (cannot be represented by any
    affine map `a + b u` on `[0, 1]`);
  - **Confirmed Erratum `e001`** (p. 5): the paper prints `⟨X⟩ = √(u_j (1 - u_j))`, missing a
    factor of `2` (at `u = 1/2`, true `⟨X⟩ = 1` whereas `√((1/2)(1/2)) = 1/2 ≠ 1`);
  - Incoherent mixed-state re-initialization `σ(u) = (1 - u)|0⟩⟨0| + u |1⟩⟨1|` (Eq. (24)) and
    general affine channel mixtures `∑_m f_m(u) C_m(ρ)` (Eq. (27)) produce affine expectations
    for every observable `B`.
* **Section II.B Eqs. (17)–(18) & Section III.B Eq. (31) (pp. 4, 6)**:
  - In finite dimensions, every Hamiltonian commutator `i[H, B]` and every normal/unital adjoint
    Lindblad dissipator (`L Lᴴ = Lᴴ L`) is strictly traceless (`Tr = 0`), hence cannot equal a
    nonzero multiple of the identity `c I`;
  - **Confirmed Erratum `e002`** (Section III.B, Eq. (31), p. 6): the paper claims the dissipator
    term of Eq. (31) is always trace-zero for Hermitian `B_k` and therefore finite-dimensional
    systems can never satisfy condition (i) (`∂_t B_n = f_{1,n}(u) I - γ_n B_n`). We prove an
    explicit 1-qubit (`d = 2`) counterexample with balanced jump operators
    `L_+ = √(α + u) σ_+`, `L_- = √(α - u) σ_-` (`|u| ≤ α`): `L†(I) = 0`, `L†(X) = -α X`,
    `L†(Y) = -α Y`, and **`L†(Z) = -2 u I - 2 α Z`** (`Tr(L†(Z)) = -4 u ≠ 0` for `u ≠ 0`),
    realizing an exact linear inhomogeneous ODE Eq. (17) in dimension `d = 2`!
  - Constant-input continuous-time ODE `y'(t) = c - γ y(t)` has exact affine-in-`c` solution
    `y(t) = y₀ e^{-γ(t - t₀)} + (c / γ)(1 - e^{-γ(t - t₀)})`;
  - **Confirmed Erratum `e003`** (Section II.B, Eq. (18), p. 4): integrating Eq. (17) by parts
    produces a minus sign before the derivative integral `- ∫ e^{-γ(t-s)} f'(s) ds`, whereas
    Eq. (18) prints `+ ∫` (witnessed at `γ = 1, f(t) = t, t₀ = 0, y(0) = 0`: true solution
    `t - 1 + e^{-t}` satisfies `y' + y = t`, whereas printed `t + 1 - e^{-t}` gives `t + 2 ≠ t`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NonlinQRC21

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Orthogonal Basis Linearity Criterion & Basis Invariance (Eqs. (5)–(6)) -/

/-- A function `f : V → ℂ` is affine on `ℝ` if `f(u) = c₀ + c₁ * u`. -/
def IsAffineR (f : ℝ → ℂ) : Prop :=
  ∃ c₀ c₁ : ℂ, ∀ u : ℝ, f u = c₀ + c₁ * (u : ℂ)

/-- **Orthogonal-Basis Linearity Criterion & Change-of-Basis Invariance (Eqs. (5)–(6))**:
Let `{τ_m}_{m ∈ ι}` be a finite Hilbert–Schmidt orthogonal family of matrices
(`Tr(τ_mᴴ τ_k) = c_m δ_{m,k}` with `c_m ≠ 0`) and let `ρ(u) = ∑_m a_m(u) • τ_m`:
(i) Exact projection identity: `Tr(τ_kᴴ * ρ(u)) = c_k * a_k(u)` for all `k, u`;
(ii) All basis expectations `u ↦ Tr(τ_kᴴ * ρ(u))` are affine in `u` if and only if all basis
     coefficients `u ↦ a_m(u)` are affine in `u`;
(iii) If `B_l = ∑_k M_{l,k} • τ_k` is any linear change of basis, then affineness of all `τ_k`
      expectations implies affineness of all `B_l` expectations. -/
theorem eq5_eq6_basis_linearity_criterion {α ι κ : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (τ : ι → Matrix α α ℂ) (c : ι → ℂ) (hc : ∀ m, c m ≠ 0)
    (horth : ∀ k m, Matrix.trace ((τ k)ᴴ * τ m) = if k = m then c k else 0)
    (a : ι → ℝ → ℂ) (M : κ → ι → ℂ) :
    let ρ : ℝ → Matrix α α ℂ := fun u => ∑ m : ι, a m u • τ m
    (∀ k u, Matrix.trace ((τ k)ᴴ * ρ u) = c k * a k u) ∧
    ((∀ k, IsAffineR (fun u => Matrix.trace ((τ k)ᴴ * ρ u))) ↔ ∀ m, IsAffineR (a m)) ∧
    ((∀ k, IsAffineR (fun u => Matrix.trace ((τ k)ᴴ * ρ u))) →
      ∀ l, IsAffineR (fun u => Matrix.trace ((∑ k : ι, M l k • (τ k)ᴴ) * ρ u))) := by
  dsimp only
  have hproj : ∀ k u, Matrix.trace ((τ k)ᴴ * ∑ m : ι, a m u • τ m) = c k * a k u := by
    intro k u
    rw [Matrix.mul_sum, Matrix.trace_sum]
    rw [Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, horth k k]; simp [mul_comm]
    · intro m _ hne
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, horth k m]; simp [hne.symm]
    · intro h; exact False.elim (h (Finset.mem_univ k))
  have hiff : (∀ k, IsAffineR (fun u => Matrix.trace ((τ k)ᴴ * ∑ m : ι, a m u • τ m))) ↔
      ∀ m, IsAffineR (a m) := by
    constructor
    · intro hall m
      rcases hall m with ⟨c₀, c₁, h⟩
      refine ⟨c₀ / c m, c₁ / c m, fun u => ?_⟩
      have hu := h u
      dsimp only at hu
      rw [hproj m u] at hu
      have hcm := hc m
      field_simp [hcm]
      linear_combination hu
    · intro hall k
      rcases hall k with ⟨b₀, b₁, h⟩
      refine ⟨c k * b₀, c k * b₁, fun u => ?_⟩
      dsimp only
      rw [hproj k u, h u]; ring
  refine ⟨hproj, hiff, ?_⟩
  intro hall l
  have hcomb : ∀ u, Matrix.trace ((∑ k : ι, M l k • (τ k)ᴴ) * ∑ m : ι, a m u • τ m) =
      ∑ k : ι, M l k * Matrix.trace ((τ k)ᴴ * ∑ m : ι, a m u • τ m) := by
    intro u
    rw [Matrix.sum_mul, Matrix.trace_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hex : ∀ k, ∃ p : ℂ × ℂ, ∀ u,
      Matrix.trace ((τ k)ᴴ * ∑ m : ι, a m u • τ m) = p.1 + p.2 * (u : ℂ) := by
    intro k; rcases hall k with ⟨c₀, c₁, h⟩; exact ⟨(c₀, c₁), h⟩
  choose p hp using hex
  refine ⟨∑ k : ι, M l k * (p k).1, ∑ k : ι, M l k * (p k).2, fun u => ?_⟩
  dsimp only
  rw [hcomb u, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  rw [hp k u]; ring

/-! ## Section 2: Coherent Reset vs Mixed Reset & Channel Mixtures (Eqs. (23)–(24), (27)) -/

/-- Coherent single-qubit reset density matrix `|σ(u)⟩⟨σ(u)|` for
`|σ(u)⟩ = √(1 - u)|0⟩ + √u |1⟩` (Eq. (23)). -/
noncomputable def coherentReset (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - u, Real.sqrt (u * (1 - u)); Real.sqrt (u * (1 - u)), u]

/-- Incoherent mixed-state single-qubit reset `(1 - u)|0⟩⟨0| + u |1⟩⟨1|` (Eq. (24)). -/
def mixedReset (u : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - u, 0; 0, u]

def pauliX2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
def pauliZ2 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- **Coherent vs Incoherent Qubit Reset & Convex Channel Mixture (Eqs. (23)–(24), (27))**:
(i) For coherent reset `ρ_coh(u)` (Eq. (23)) on `u ∈ [0, 1]`:
    `Tr(Z ρ_coh(u)) = 1 - 2 u` (affine), while `Tr(X ρ_coh(u)) = 2 √(u (1 - u))` is strictly
    nonlinear (no constants `a, b ∈ ℝ` satisfy `Tr(X ρ_coh(u)) = a + b u` for all `u ∈ [0, 1]`);
(ii) For incoherent mixed reset `ρ_mix(u)` (Eq. (24)), `Tr(Z ρ_mix(u)) = 1 - 2 u`,
     `Tr(X ρ_mix(u)) = 0`, and for EVERY observable `B : Matrix (Fin 2) (Fin 2) ℝ`,
     `Tr(B ρ_mix(u)) = B 0 0 + (B 1 1 - B 0 0) * u` (affine in `u`);
(iii) For any convex channel mixture `ρ_in(u) = ∑_m f_m(u) • C_m` (Eq. (27)) with affine
      weights `f_m(u) = a_m + b_m u`, `Tr(B ρ_in(u))` is affine in `u` for every observable `B`. -/
theorem eq23_eq24_eq27_coherent_vs_mixed_and_mixture {α ι : Type*} [Fintype α] [Fintype ι]
    (B2 : Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix α α ℂ) (C : ι → Matrix α α ℂ) (a b : ι → ℂ) :
    (∀ u : ℝ, Matrix.trace (pauliZ2 * coherentReset u) = 1 - 2 * u) ∧
    (∀ u : ℝ, Matrix.trace (pauliX2 * coherentReset u) = 2 * Real.sqrt (u * (1 - u))) ∧
    (¬ ∃ c₀ c₁ : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      Matrix.trace (pauliX2 * coherentReset u) = c₀ + c₁ * u) ∧
    (∀ u : ℝ, Matrix.trace (B2 * mixedReset u) = B2 0 0 + (B2 1 1 - B2 0 0) * u) ∧
    IsAffineR (fun u => Matrix.trace (B * ∑ m : ι, (a m + b m * (u : ℂ)) • C m)) := by
  have hZ : ∀ u : ℝ, Matrix.trace (pauliZ2 * coherentReset u) = 1 - 2 * u := by
    intro u; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliZ2, coherentReset,
      Fin.sum_univ_two]; ring
  have hX : ∀ u : ℝ, Matrix.trace (pauliX2 * coherentReset u) = 2 * Real.sqrt (u * (1 - u)) := by
    intro u; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, pauliX2, coherentReset,
      Fin.sum_univ_two]; ring
  have hnonlin : ¬ ∃ c₀ c₁ : ℝ, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      Matrix.trace (pauliX2 * coherentReset u) = c₀ + c₁ * u := by
    rintro ⟨c₀, c₁, h⟩
    have h0 := h 0 (by norm_num) (by norm_num)
    have h1 := h 1 (by norm_num) (by norm_num)
    have hhalf := h (1 / 2) (by norm_num) (by norm_num)
    rw [hX] at h0 h1 hhalf
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      have : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    simp only [zero_mul, sub_self, mul_zero, Real.sqrt_zero, mul_one, hsqrt] at h0 h1 hhalf
    linarith
  have hmix : ∀ u : ℝ, Matrix.trace (B2 * mixedReset u) = B2 0 0 + (B2 1 1 - B2 0 0) * u := by
    intro u; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, mixedReset, Fin.sum_univ_two]; ring
  refine ⟨hZ, hX, hnonlin, hmix, ?_⟩
  refine ⟨∑ m : ι, a m * Matrix.trace (B * C m), ∑ m : ι, b m * Matrix.trace (B * C m), fun u => ?_⟩
  dsimp only
  rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro m _
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

/-- **Confirmed Erratum `e001` (Section III.A.1, p. 5)**:
For Eq. (23) `|σ_j⟩ = √(1 - u_j)|0⟩ + √u_j |1⟩`, the paper prints `⟨X⟩ = √(u_j (1 - u_j))`,
omitting the factor of `2`: at `u = 1/2`, the true expectation `Tr(X ρ_coh(1/2)) = 1`, whereas
the printed expression gives `1/2 ≠ 1`. -/
theorem erratum_e001_eq23_pauli_x_factor_two :
    Matrix.trace (pauliX2 * coherentReset (1 / 2)) = 1 ∧
    Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 ∧
    Matrix.trace (pauliX2 * coherentReset (1 / 2)) ≠ Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) := by
  have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    have : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hX : Matrix.trace (pauliX2 * coherentReset (1 / 2)) = 1 := by
    have h := (eq23_eq24_eq27_coherent_vs_mixed_and_mixture
      (α := Fin 1) (ι := Fin 1) 0 0 (fun _ => 0) (fun _ => 0) (fun _ => 0)).2.1 (1 / 2)
    rw [h, hsqrt]; norm_num
  exact ⟨hX, hsqrt, by rw [hX, hsqrt]; norm_num⟩

/-! ## Section 3: Finite-Dimensional Adjoint Lindbladian & Exact Non-Unital Counterexample (Eq. (31)) -/

/-- Single-jump adjoint Lindblad dissipator `D_L†(B) = Lᴴ B L - (1/2) (Lᴴ L B + B Lᴴ L)` (Eq. (31)). -/
noncomputable def adjDissipator {α : Type*} [Fintype α] (L B : Matrix α α ℂ) : Matrix α α ℂ :=
  Lᴴ * B * L - (1 / 2 : ℂ) • (Lᴴ * L * B + B * Lᴴ * L)

/-- **Hamiltonian & Normal/Unital Dissipators Are Traceless vs Exact Non-Unital Qubit Linear Forcing
(Section III.B, Eq. (31), & Confirmed Erratum `e002`)**:
(i) For every finite-dimensional Hamiltonian `H` and observable `B`, `Tr(i (H B - B H)) = 0`;
(ii) For every finite-dimensional jump operator `L` and observable `B`,
     `Tr(D_L†(B)) = Tr(B * (L * Lᴴ - Lᴴ * L))`; hence `Tr(D_L†(B)) = 0` whenever `L` is normal
     (`L * Lᴴ = Lᴴ * L`, i.e., unital dissipator);
(iii) **Confirmed Erratum `e002`** (refuting Section III.B's claim that Eq. (31)'s dissipator is
      always trace-zero and that no finite-dimensional system can satisfy condition (i)):
      on a single qubit (`d = 2`) with `σ_+ = !![0, 0; 1, 0]`, `σ_- = !![0, 1; 0, 0]` and rates
      `γ_+ = α + u`, `γ_- = α - u` (`|u| ≤ α`), the balanced Lindblad dissipator
      `L†(B) = (α + u) D_{σ_+}†(B) + (α - u) D_{σ_-}†(B)` satisfies:
      * `L†(I) = 0`, `L†(X) = -α X`, `L†(Y) = -α Y`,
      * **`L†(Z) = (-2 u) • I + (-2 α) • Z`** (exact linear inhomogeneous forcing Eq. (17)!)
      with `Tr(L†(Z)) = -4 u` (nonzero whenever `u ≠ 0`). -/
theorem eq31_traceless_unital_and_erratum_e002_nonunital_qubit {α : Type*} [Fintype α]
    (H L B : Matrix α α ℂ) (a u : ℂ) :
    Matrix.trace (Complex.I • (H * B - B * H)) = 0 ∧
    Matrix.trace (adjDissipator L B) = Matrix.trace (B * (L * Lᴴ - Lᴴ * L)) ∧
    (L * Lᴴ = Lᴴ * L → Matrix.trace (adjDissipator L B) = 0) ∧
    (let σp : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
     let σm : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
     let I2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
     let X2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
     let Y2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
     let Z2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
     let Ldag := fun O => (a + u) • adjDissipator σp O + (a - u) • adjDissipator σm O
     Ldag I2 = 0 ∧
     Ldag X2 = (-a) • X2 ∧
     Ldag Y2 = (-a) • Y2 ∧
     Ldag Z2 = (-(2 * u)) • I2 + (-(2 * a)) • Z2 ∧
     Matrix.trace (Ldag Z2) = -(4 * u)) := by
  have hH : Matrix.trace (Complex.I • (H * B - B * H)) = 0 := by
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub, Matrix.trace_mul_comm H B, sub_self, mul_zero]
  have hD : Matrix.trace (adjDissipator L B) = Matrix.trace (B * (L * Lᴴ - Lᴴ * L)) := by
    unfold adjDissipator
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_add]
    have h1 : Matrix.trace (Lᴴ * B * L) = Matrix.trace (B * (L * Lᴴ)) := by
      rw [Matrix.trace_mul_comm (Lᴴ * B) L, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm (L * Lᴴ) B]
    have h2 : Matrix.trace (Lᴴ * L * B) = Matrix.trace (B * (Lᴴ * L)) :=
      Matrix.trace_mul_comm (Lᴴ * L) B
    have h3 : Matrix.trace (B * Lᴴ * L) = Matrix.trace (B * (Lᴴ * L)) := by
      rw [Matrix.mul_assoc]
    rw [h1, h2, h3, Matrix.mul_sub, Matrix.trace_sub]
    ring
  have hnorm : L * Lᴴ = Lᴴ * L → Matrix.trace (adjDissipator L B) = 0 := by
    intro h; rw [hD, h, sub_self, Matrix.mul_zero, Matrix.trace_zero]
  refine ⟨hH, hD, hnorm, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [adjDissipator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      <;> exact Or.inr (by norm_num)
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [adjDissipator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [adjDissipator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [adjDissipator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [adjDissipator, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]; ring

/-! ## Section 4: Continuous-Time Damped ODE & Confirmed Erratum `e003` (Eqs. (17)–(18)) -/

/-- **Continuous-Time Constant-Input Linear Response & Confirmed Erratum `e003` (Eqs. (17)–(18))**:
(i) For constant input `f(t) = c` and decay rate `γ ≠ 0`,
    `y(t) = y₀ e^{-γ(t - t₀)} + (c / γ) (1 - e^{-γ(t - t₀)})` satisfies the damped ODE
    `y'(t) = c - γ y(t)` with `y(t₀) = y₀` and is affine in `c`;
(ii) **Confirmed Erratum `e003`** (Eq. (18), p. 4): for `γ = 1`, `t₀ = 0`, `y(0) = 0`, and
     ramp input `f(t) = t`, integration by parts gives a **minus** sign before the derivative
     integral: `y_true(t) = t - (1 - e^{-t})` satisfies `y_true'(t) = t - y_true(t)` and
     `y_true(0) = 0`, whereas Eq. (18)'s printed `+` sign `y_printed(t) = t + (1 - e^{-t})`
     satisfies `y_printed'(t) + y_printed(t) = t + 2 ≠ t` for all `t`. -/
theorem eq17_eq18_damped_ode_and_erratum_e003 (γ c y₀ t₀ t : ℝ) (hγ : γ ≠ 0) :
    let yConst : ℝ → ℝ := fun s => y₀ * Real.exp (-γ * (s - t₀)) + (c / γ) * (1 - Real.exp (-γ * (s - t₀)))
    let yTrue : ℝ → ℝ := fun s => s - (1 - Real.exp (-s))
    let yPrinted : ℝ → ℝ := fun s => s + (1 - Real.exp (-s))
    yConst t₀ = y₀ ∧
    HasDerivAt yConst (c - γ * yConst t) t ∧
    yTrue 0 = 0 ∧
    HasDerivAt yTrue (t - yTrue t) t ∧
    HasDerivAt yPrinted (t + 2 - yPrinted t) t ∧
    (t + 2 - yPrinted t ≠ t - yPrinted t) := by
  dsimp only
  have hE : HasDerivAt (fun s : ℝ => Real.exp (-γ * (s - t₀))) (-γ * Real.exp (-γ * (t - t₀))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -γ * (s - t₀)) (-γ) t := by
      have h1 : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
      simpa using h1.const_mul (-γ)
    have := hlin.exp
    convert this using 1; ring
  have hyC0 : y₀ * Real.exp (-γ * (t₀ - t₀)) + (c / γ) * (1 - Real.exp (-γ * (t₀ - t₀))) = y₀ := by
    simp
  have hyC : HasDerivAt (fun s : ℝ => y₀ * Real.exp (-γ * (s - t₀)) + (c / γ) * (1 - Real.exp (-γ * (s - t₀))))
      (c - γ * (y₀ * Real.exp (-γ * (t - t₀)) + (c / γ) * (1 - Real.exp (-γ * (t - t₀))))) t := by
    have h1 := hE.const_mul y₀
    have h2 := ((hasDerivAt_const t (1 : ℝ)).sub hE).const_mul (c / γ)
    convert h1.add h2 using 1
    field_simp [hγ]; ring
  have hEn : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id' t).neg
    have := hneg.exp
    convert this using 1; ring
  have hyT : HasDerivAt (fun s : ℝ => s - (1 - Real.exp (-s))) (t - (t - (1 - Real.exp (-t)))) t := by
    have := (hasDerivAt_id' t).sub ((hasDerivAt_const t (1 : ℝ)).sub hEn)
    convert this using 1; ring
  have hyP : HasDerivAt (fun s : ℝ => s + (1 - Real.exp (-s))) (t + 2 - (t + (1 - Real.exp (-t)))) t := by
    have := (hasDerivAt_id' t).add ((hasDerivAt_const t (1 : ℝ)).sub hEn)
    convert this using 1; ring
  refine ⟨hyC0, hyC, by simp, hyT, hyP, by linarith⟩

end QatlibQuantumMachineLearning.Papers.NonlinQRC21
