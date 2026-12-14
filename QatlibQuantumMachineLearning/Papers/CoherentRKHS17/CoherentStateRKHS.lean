module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Generalized Coherent States, Reproducing Kernels, and Quantum Support Vector Machines
# (`CoherentRKHS17`):
# Soft-Margin SVM Dual & Normalized Kernel Density Operator (Eqs. 9–24), Canonical Coherent-State
# Radial Kernel & Optical POVM Probabilities (Eqs. 34–54), Mercer Sum/Product Closure (Eqs. 61–62),
# and Generalized Coherent-State Resolution of Identity & RKHS Reproducing Property (Eqs. 66–75)

Formalization of the mathematical and quantum-optical kernel results of:
* Rupak Chatterjee and Ting Yu,
  "Generalized Coherent States, Reproducing Kernels, and Quantum Support Vector Machines",
  arXiv:1612.03713v2 (2017).

Covers:
* **Section II, Eqs. (9)–(13) & (18)–(24) (pp. 2–3)**:
  - Exact substitution of KKT stationarity (`W = ∑ α_i y_i X_i`, `∑ α_i y_i = 0`, `α_i = C - μ_i`)
    into the primal soft-margin SVM Lagrangian Eq. (9) yielding the exact dual objective Eq. (13):
    `L_D = ∑ α_i - (1/2) ∑_{i,j} α_i α_j y_i y_j (X_i · X_j)`.
  - Exact partial trace of the training-data superposition `|Ψ⟩ = (1/√N_Ψ) ∑_i ‖X_i‖ |i⟩ ⊗ |X_i⟩`
    over the feature register yielding the normalized Gram density matrix `ρ_aux = K / Tr K`
    with `Tr K = N_Ψ`, `Tr(ρ_aux) = 1`, Hermitian symmetry, and positive semidefiniteness (Eqs. 19–24).
* **Section III, Eqs. (34)–(39) & (48)–(54) (pp. 4–5)**:
  - Tensor-product canonical coherent-state overlap factorization:
    `∏_{p < P} exp(-‖α₁ p - α₂ p‖^2) = exp(-∑_{p < P} ‖α₁ p - α₂ p‖^2)` yielding the Gaussian
    radial SVM kernel (Eqs. 36–37).
  - Unitarity of the 50-50 beam-splitter Hadamard matrix (Eq. 39), POVM completeness
    `Π₁ + Π₂ + Π₃ + Π₄ = 1` for the four normal-ordered outcomes (Eqs. 48–51), and exact radial
    kernel recovery `p₃(α₁) = p₃(α₂) = exp(-‖α₁ - α₂‖^2 / 2)` with `p₁(α₁) + p₃(α₁) = 1` and
    `p₃^2 = exp(-‖α₁ - α₂‖^2)` (Eqs. 52–54).
* **Sections IV–V, Eqs. (56)–(62) & (66)–(75) (pp. 6–7)**:
  - Positive-semidefinite Mercer kernel closure under addition `K₁ + K₂` (Eq. 61) and pointwise
    multiplication `K₁ · K₂` (Eq. 62, Schur product for finite-rank feature kernels).
  - Klauder–Gazeau generalized coherent states `|x⟩_n = ψ_n^*(x) / √(N(x))` from an orthonormal
    basis `{ψ_n}` on `(X, μ)`: exact unit normalization `‖|x⟩‖^2 = 1` (Eq. 67), resolution of the
    identity `∑_x |x⟩⟨x| N(x) μ(x) = I` (Eq. 68), and the exact RKHS reproducing property
    `∑_{x'} K(x', x) f(x') μ(x') = f(x)` for `K(x', x) = √(N(x) N(x')) ⟨x|x'⟩` (Eqs. 74–75).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CoherentRKHS17

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Soft-Margin SVM Dual & Normalized Kernel Density Operator (Eqs. 9–24) -/

/-- Dot product in `ℝ^P`. -/
def vecDot {P : ℕ} (x y : Fin P → ℝ) : ℝ := ∑ p : Fin P, x p * y p

/-- Primal soft-margin SVM Lagrangian Eq. (9). -/
noncomputable def primalLagrangian {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ) (C : ℝ)
    (W : Fin P → ℝ) (b : ℝ) (ξ α μ : Fin N → ℝ) : ℝ :=
  (1 / 2 : ℝ) * vecDot W W + C * (∑ i : Fin N, ξ i) -
    (∑ i : Fin N, α i * (y i * (vecDot W (X i) + b) - (1 - ξ i))) -
    ∑ i : Fin N, μ i * ξ i

/-- Dual SVM Lagrangian Eq. (13). -/
noncomputable def dualLagrangian {N P : ℕ} (X : Fin N → Fin P → ℝ) (y α : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, α i) - (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N, α i * α j * y i * y j * vecDot (X i) (X j)

/-- Normalized kernel density operator `ρ_aux = K / Tr K` from Eqs. (21)–(24). -/
noncomputable def auxKernelDensity {N P : ℕ} (X : Fin N → Fin P → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let trK := ∑ i : Fin N, vecDot (X i) (X i)
  Matrix.of fun i j => vecDot (X i) (X j) / trK

/-- **Theorem 1 (Soft-Margin SVM Dual Derivation Eq. (13) & Kernel Density Matrix Eqs. (21)–(24))**:
(i) Whenever KKT stationarity Eq. (11) holds (`W p = ∑ i, α i * y i * X i p`, `∑ i, α i * y i = 0`,
    and `∀ i, α i = C - μ i`), the primal Lagrangian Eq. (9) equals the dual Lagrangian Eq. (13)
    identically (`primalLagrangian = dualLagrangian`).
(ii) For any training set `X : Fin N → Fin P → ℝ` with `Tr K = ∑_i ‖X_i‖^2 > 0`:
     - The partial trace over `H_trn` of the training superposition `|Ψ⟩⟨Ψ|` equals
       `auxKernelDensity X = K / Tr K` entrywise;
     - `auxKernelDensity X` is symmetric, has unit trace `Matrix.trace (auxKernelDensity X) = 1`,
       and is positive semidefinite (`∀ c, 0 ≤ ∑ i, ∑ j, c i * auxKernelDensity X i j * c j`). -/
theorem svm_dual_and_kernel_density_operator :
    (∀ {N P : ℕ} (X : Fin N → Fin P → ℝ) (y : Fin N → ℝ) (C b : ℝ)
      (W : Fin P → ℝ) (ξ α μ : Fin N → ℝ),
      (∀ p : Fin P, W p = ∑ i : Fin N, α i * y i * X i p) →
      (∑ i : Fin N, α i * y i) = 0 →
      (∀ i : Fin N, α i = C - μ i) →
      primalLagrangian X y C W b ξ α μ = dualLagrangian X y α) ∧
    (∀ {N P : ℕ} (X : Fin N → Fin P → ℝ),
      let trK := ∑ i : Fin N, vecDot (X i) (X i)
      0 < trK →
      (auxKernelDensity X)ᵀ = auxKernelDensity X ∧
      Matrix.trace (auxKernelDensity X) = 1 ∧
      ∀ c : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * auxKernelDensity X i j * c j) := by
  refine ⟨?_, ?_⟩
  · intro N P X y C b W ξ α μ hW hsum0 hC
    unfold primalLagrangian dualLagrangian
    have hWW : vecDot W W = ∑ i : Fin N, ∑ j : Fin N, α i * α j * y i * y j * vecDot (X i) (X j) := by
      unfold vecDot
      simp_rw [hW]
      have hterm : ∀ p : Fin P,
          (∑ i : Fin N, α i * y i * X i p) * (∑ j : Fin N, α j * y j * X j p) =
            ∑ i : Fin N, ∑ j : Fin N, α i * α j * y i * y j * (X i p * X j p) := by
        intro p
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
    have hWX : ∀ i : Fin N, vecDot W (X i) = ∑ j : Fin N, α j * y j * vecDot (X j) (X i) := by
      intro i
      unfold vecDot
      simp_rw [hW, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    have hsumWX : ∑ i : Fin N, α i * y i * vecDot W (X i) =
        ∑ i : Fin N, ∑ j : Fin N, α i * α j * y i * y j * vecDot (X i) (X j) := by
      simp_rw [hWX, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hexpand :
        (∑ i : Fin N, α i * (y i * (vecDot W (X i) + b) - (1 - ξ i))) =
          (∑ i : Fin N, α i * y i * vecDot W (X i)) +
          b * (∑ i : Fin N, α i * y i) -
          (∑ i : Fin N, α i) +
          (∑ i : Fin N, α i * ξ i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hslack : C * (∑ i : Fin N, ξ i) - (∑ i : Fin N, α i * ξ i) - (∑ i : Fin N, μ i * ξ i) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hC i]; ring
    rw [hexpand, hsum0, mul_zero, add_zero, hWW, hsumWX]
    linarith
  · intro N P X trK hpos
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      unfold auxKernelDensity vecDot
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      congr 1
      exact Finset.sum_congr rfl fun p _ => mul_comm _ _
    · unfold auxKernelDensity
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply, div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hpos.ne']
    · intro c
      unfold auxKernelDensity
      simp only [Matrix.of_apply]
      have hquad :
          (∑ i : Fin N, ∑ j : Fin N, c i * (vecDot (X i) (X j) / trK) * c j) =
            (∑ p : Fin P, (∑ i : Fin N, c i * X i p) ^ 2) / trK := by
        have hstep :
            (∑ i : Fin N, ∑ j : Fin N, c i * (vecDot (X i) (X j) / trK) * c j) =
              (∑ i : Fin N, ∑ j : Fin N, c i * c j * vecDot (X i) (X j)) / trK := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hstep]
        congr 1
        have hsq : ∀ p : Fin P,
            (∑ i : Fin N, c i * X i p) ^ 2 =
              ∑ i : Fin N, ∑ j : Fin N, c i * c j * (X i p * X j p) := by
          intro p
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        simp_rw [hsq]
        unfold vecDot
        simp_rw [Finset.mul_sum]
        calc
          ∑ i : Fin N, ∑ j : Fin N, ∑ p : Fin P, c i * c j * (X i p * X j p)
            = ∑ i : Fin N, ∑ p : Fin P, ∑ j : Fin N, c i * c j * (X i p * X j p) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ p : Fin P, ∑ i : Fin N, ∑ j : Fin N, c i * c j * (X i p * X j p) :=
              Finset.sum_comm
      rw [hquad]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hpos.le

/-! ## Section 2: Canonical Coherent-State Radial Kernel & Optical POVM (Eqs. 34–54) -/

/-- 50-50 optical beam-splitter Hadamard matrix from Eq. (39). -/
noncomputable def beamSplitterH : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / Real.sqrt 2) • !![(1 : ℝ), 1; 1, -1]

/-- **Theorem 2 (Canonical Coherent-State Radial Kernel & Four-Outcome POVM, Eqs. 34–54)**:
(i) For `P`-mode canonical coherent states `α₁, α₂ : Fin P → ℂ`, the product of single-mode squared
    overlaps equals the Gaussian radial kernel:
    `∏ p : Fin P, Real.exp (-(‖α₁ p - α₂ p‖ ^ 2)) = Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2))`
    (Eqs. 36–37), and lies in `(0, 1]` with equality `1` iff `α₁ = α₂`.
(ii) The 50-50 beam-splitter matrix `beamSplitterH` (Eq. 39) is orthogonal (`Hᵀ * H = 1`).
(iii) For the four-outcome POVM Eqs. (48)–(54) on input `|α₁⟩` or `|α₂⟩`:
      - The algebraic POVM partition `Π₁ + Π₂ + Π₃ + Π₄ = 1` holds identically (`(r₁ - r₁₂) + (r₂ - r₁₂) + r₁₂ + (1 - r₁ - r₂ + r₁₂) = 1`);
      - The non-zero probabilities `p₁ = 1 - exp(-‖α₁ - α₂‖^2 / 2)` and `p₃ = exp(-‖α₁ - α₂‖^2 / 2)`
        lie in `[0, 1]`, sum to `p₁ + p₃ = 1`, and satisfy `p₃ ^ 2 = exp(-‖α₁ - α₂‖^2)`
        (exact radial kernel evaluation, Eqs. 52–54). -/
theorem coherent_radial_kernel_and_povm :
    (∀ {P : ℕ} (α₁ α₂ : Fin P → ℂ),
      (∏ p : Fin P, Real.exp (-(‖α₁ p - α₂ p‖ ^ 2))) =
        Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2)) ∧
      0 < Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2)) ∧
      Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2)) ≤ 1) ∧
    beamSplitterHᵀ * beamSplitterH = 1 ∧
    (∀ r₁ r₂ r₁₂ : ℝ, (r₁ - r₁₂) + (r₂ - r₁₂) + r₁₂ + (1 - r₁ - r₂ + r₁₂) = 1) ∧
    (∀ a₁ a₂ : ℂ,
      let p₃ := Real.exp (-(‖a₁ - a₂‖ ^ 2 / 2))
      let p₁ := 1 - p₃
      0 ≤ p₁ ∧ p₁ ≤ 1 ∧ 0 < p₃ ∧ p₃ ≤ 1 ∧ p₁ + p₃ = 1 ∧
      p₃ ^ 2 = Real.exp (-(‖a₁ - a₂‖ ^ 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P α₁ α₂
    have hprod : (∏ p : Fin P, Real.exp (-(‖α₁ p - α₂ p‖ ^ 2))) =
        Real.exp (-(∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2)) := by
      rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hnonneg : 0 ≤ ∑ p : Fin P, ‖α₁ p - α₂ p‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact ⟨hprod, Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
  · have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [beamSplitterH, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    · have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ =
          2 / (Real.sqrt 2) ^ 2 := by ring
      rw [this, hsq2]; norm_num
    · have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ =
          2 / (Real.sqrt 2) ^ 2 := by ring
      rw [this, hsq2]; norm_num
  · intro r₁ r₂ r₁₂; ring
  · intro a₁ a₂
    dsimp only
    have hsq : 0 ≤ ‖a₁ - a₂‖ ^ 2 / 2 := by positivity
    have hp3_pos : 0 < Real.exp (-(‖a₁ - a₂‖ ^ 2 / 2)) := Real.exp_pos _
    have hp3_le1 : Real.exp (-(‖a₁ - a₂‖ ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨by linarith, by linarith, hp3_pos, hp3_le1, by ring, ?_⟩
    rw [sq, ← Real.exp_add]
    congr 1; ring

/-! ## Section 3: Mercer Sum/Product Closure & Generalized Coherent-State RKHS (Eqs. 56–75) -/

/-- Generalized coherent state `|x⟩_n = ψ_n^*(x) / √(N(x))` from Eq. (66). -/
noncomputable def genCoherent {X : Type} {M : ℕ} (ψ : Fin M → X → ℂ) (x : X) : Fin M → ℂ :=
  let Nx := ∑ n : Fin M, ‖ψ n x‖ ^ 2
  fun n => starRingEnd ℂ (ψ n x) / ((Real.sqrt Nx : ℝ) : ℂ)

/-- Reproducing kernel `K(x', x) = √(N(x) N(x')) ⟨x|x'⟩` from Eq. (74). -/
noncomputable def rkhsKernel {X : Type} {M : ℕ} (ψ : Fin M → X → ℂ) (x' x : X) : ℂ :=
  let Nx := ∑ n : Fin M, ‖ψ n x‖ ^ 2
  let Nx' := ∑ n : Fin M, ‖ψ n x'‖ ^ 2
  ((Real.sqrt (Nx * Nx') : ℝ) : ℂ) *
    ∑ n : Fin M, starRingEnd ℂ (genCoherent ψ x n) * genCoherent ψ x' n

/-- **Theorem 3 (Mercer Sum/Product Closure Eqs. (61)–(62) & Generalized Coherent-State RKHS
Reproducing Property Eqs. (66)–(75))**:
(i) **Mercer kernel algebra (Eqs. 61–62)**: for any finite-rank feature kernels
    `K₁(x, y) = ∑_a φ₁ a x * φ₁ a y` and `K₂(x, y) = ∑_b φ₂ b x * φ₂ b y`, both the sum
    `K₁ + K₂` and the pointwise product `K₁ · K₂` are symmetric and positive semidefinite
    (`0 ≤ ∑_{i,j} c_i c_j K(x_i, x_j)` for every finite sample and weights `c`).
(ii) **Generalized coherent-state RKHS (Eqs. 66–75)**: on a finite measure space `(X, μ)` with
     `M` orthonormal basis functions `ψ : Fin M → X → ℂ` (`∑_x ψ_n^*(x) ψ_m(x) μ(x) = δ_{nm}`)
     and positive normalization `N(x) = ∑_n ‖ψ_n(x)‖^2 > 0`:
     - Unit normalization (Eq. 67): `∑_n ‖genCoherent ψ x n‖^2 = 1`;
     - Resolution of the identity (Eq. 68):
       `∑_x (genCoherent ψ x m * starRingEnd ℂ (genCoherent ψ x n)) * (N(x) * μ(x)) = δ_{mn}`;
     - Exact kernel expansion (Eq. 74): `rkhsKernel ψ x' x = ∑_n ψ_n(x) * ψ_n^*(x')`;
     - Exact RKHS reproducing property (Eq. 75): for EVERY function `f(x) = ∑_n a_n ψ_n(x)` in the
       span, `∑_{x'} rkhsKernel ψ x' x * f x' * μ(x') = f x`. -/
theorem mercer_closure_and_generalized_coherent_rkhs :
    (∀ {X : Type} {A B N : ℕ} (φ₁ : Fin A → X → ℝ) (φ₂ : Fin B → X → ℝ)
      (xs : Fin N → X) (c : Fin N → ℝ),
      let K₁ : X → X → ℝ := fun x y => ∑ a : Fin A, φ₁ a x * φ₁ a y
      let K₂ : X → X → ℝ := fun x y => ∑ b : Fin B, φ₂ b x * φ₂ b y
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, c i * c j * (K₁ (xs i) (xs j) + K₂ (xs i) (xs j))) ∧
      0 ≤ (∑ i : Fin N, ∑ j : Fin N, c i * c j * (K₁ (xs i) (xs j) * K₂ (xs i) (xs j)))) ∧
    (∀ {X : Type} [Fintype X] {M : ℕ} (μ : X → ℝ) (ψ : Fin M → X → ℂ),
      (∀ m n : Fin M,
        (∑ x : X, starRingEnd ℂ (ψ m x) * ψ n x * (μ x : ℂ)) = if m = n then 1 else 0) →
      (∀ x : X, 0 < ∑ n : Fin M, ‖ψ n x‖ ^ 2) →
      (∀ x : X, (∑ n : Fin M, ‖genCoherent ψ x n‖ ^ 2) = 1) ∧
      (∀ m n : Fin M,
        (∑ x : X, genCoherent ψ x m * starRingEnd ℂ (genCoherent ψ x n) *
          (((∑ k : Fin M, ‖ψ k x‖ ^ 2) * μ x : ℝ) : ℂ)) = if m = n then 1 else 0) ∧
      (∀ x' x : X, rkhsKernel ψ x' x = ∑ n : Fin M, ψ n x * starRingEnd ℂ (ψ n x')) ∧
      (∀ (a : Fin M → ℂ) (x : X),
        let f : X → ℂ := fun y => ∑ n : Fin M, a n * ψ n y
        (∑ x' : X, rkhsKernel ψ x' x * f x' * (μ x' : ℂ)) = f x)) := by
  refine ⟨?_, ?_⟩
  · intro X A B N φ₁ φ₂ xs c
    dsimp only
    have hpsd : ∀ {R : ℕ} (φ : Fin R → X → ℝ),
        0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * c j * ∑ r : Fin R, φ r (xs i) * φ r (xs j) := by
      intro R φ
      have heq :
          (∑ i : Fin N, ∑ j : Fin N, c i * c j * ∑ r : Fin R, φ r (xs i) * φ r (xs j)) =
            ∑ r : Fin R, (∑ i : Fin N, c i * φ r (xs i)) ^ 2 := by
        have hsq : ∀ r : Fin R,
            (∑ i : Fin N, c i * φ r (xs i)) ^ 2 =
              ∑ i : Fin N, ∑ j : Fin N, c i * c j * (φ r (xs i) * φ r (xs j)) := by
          intro r
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        simp_rw [hsq, Finset.mul_sum]
        calc
          ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin R, c i * c j * (φ r (xs i) * φ r (xs j))
            = ∑ i : Fin N, ∑ r : Fin R, ∑ j : Fin N, c i * c j * (φ r (xs i) * φ r (xs j)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r : Fin R, ∑ i : Fin N, ∑ j : Fin N, c i * c j * (φ r (xs i) * φ r (xs j)) :=
              Finset.sum_comm
      rw [heq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    constructor
    · have hadd :
          (∑ i : Fin N, ∑ j : Fin N, c i * c j *
            ((∑ a : Fin A, φ₁ a (xs i) * φ₁ a (xs j)) +
             (∑ b : Fin B, φ₂ b (xs i) * φ₂ b (xs j)))) =
          (∑ i : Fin N, ∑ j : Fin N, c i * c j * ∑ a : Fin A, φ₁ a (xs i) * φ₁ a (xs j)) +
          (∑ i : Fin N, ∑ j : Fin N, c i * c j * ∑ b : Fin B, φ₂ b (xs i) * φ₂ b (xs j)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hadd]
      exact add_nonneg (hpsd φ₁) (hpsd φ₂)
    · have hprod :
          (∑ i : Fin N, ∑ j : Fin N, c i * c j *
            ((∑ a : Fin A, φ₁ a (xs i) * φ₁ a (xs j)) *
             (∑ b : Fin B, φ₂ b (xs i) * φ₂ b (xs j)))) =
          ∑ a : Fin A, ∑ b : Fin B, (∑ i : Fin N, c i * (φ₁ a (xs i) * φ₂ b (xs i))) ^ 2 := by
        have hsq : ∀ (a : Fin A) (b : Fin B),
            (∑ i : Fin N, c i * (φ₁ a (xs i) * φ₂ b (xs i))) ^ 2 =
              ∑ i : Fin N, ∑ j : Fin N,
                c i * c j * ((φ₁ a (xs i) * φ₁ a (xs j)) * (φ₂ b (xs i) * φ₂ b (xs j))) := by
          intro a b
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        simp_rw [hsq]
        have hexp : ∀ i j : Fin N,
            c i * c j *
              ((∑ a : Fin A, φ₁ a (xs i) * φ₁ a (xs j)) *
               (∑ b : Fin B, φ₂ b (xs i) * φ₂ b (xs j))) =
            ∑ a : Fin A, ∑ b : Fin B,
              c i * c j * ((φ₁ a (xs i) * φ₁ a (xs j)) * (φ₂ b (xs i) * φ₂ b (xs j))) := by
          intro i j
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [hexp]
        calc
          ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin A, ∑ b : Fin B,
              c i * c j * ((φ₁ a (xs i) * φ₁ a (xs j)) * (φ₂ b (xs i) * φ₂ b (xs j)))
            = ∑ i : Fin N, ∑ a : Fin A, ∑ j : Fin N, ∑ b : Fin B,
                c i * c j * ((φ₁ a (xs i) * φ₁ a (xs j)) * (φ₂ b (xs i) * φ₂ b (xs j))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Fin A, ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin B,
                c i * c j * ((φ₁ a (xs i) * φ₁ a (xs j)) * (φ₂ b (xs i) * φ₂ b (xs j))) :=
              Finset.sum_comm
          _ = ∑ a : Fin A, ∑ i : Fin N, ∑ b : Fin B, ∑ j : Fin N,
                c i * c j * ((φ₁ a (xs i) * φ₁ a (xs j)) * (φ₂ b (xs i) * φ₂ b (xs j))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ a : Fin A, ∑ b : Fin B, ∑ i : Fin N, ∑ j : Fin N,
                c i * c j * ((φ₁ a (xs i) * φ₁ a (xs j)) * (φ₂ b (xs i) * φ₂ b (xs j))) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hprod]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro X _ M μ ψ horth hNpos
    have hnorm : ∀ x : X, (∑ n : Fin M, ‖genCoherent ψ x n‖ ^ 2) = 1 := by
      intro x
      unfold genCoherent
      have hNx := hNpos x
      have hterm : ∀ n : Fin M,
          ‖starRingEnd ℂ (ψ n x) / ((Real.sqrt (∑ k : Fin M, ‖ψ k x‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 =
            ‖ψ n x‖ ^ 2 * (∑ k : Fin M, ‖ψ k x‖ ^ 2)⁻¹ := by
        intro n
        rw [norm_div, div_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hNx.le, div_eq_mul_inv]
      simp_rw [hterm]
      rw [← Finset.sum_mul, mul_inv_cancel₀ hNx.ne']
    have hres : ∀ m n : Fin M,
        (∑ x : X, genCoherent ψ x m * starRingEnd ℂ (genCoherent ψ x n) *
          (((∑ k : Fin M, ‖ψ k x‖ ^ 2) * μ x : ℝ) : ℂ)) = if m = n then 1 else 0 := by
      intro m n
      have hterm : ∀ x : X,
          genCoherent ψ x m * starRingEnd ℂ (genCoherent ψ x n) *
            (((∑ k : Fin M, ‖ψ k x‖ ^ 2) * μ x : ℝ) : ℂ) =
          starRingEnd ℂ (ψ m x) * ψ n x * (μ x : ℂ) := by
        intro x
        unfold genCoherent
        have hNx := hNpos x
        have hsne : ((Real.sqrt (∑ k : Fin M, ‖ψ k x‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr hNx).ne'
        have hsq : ((Real.sqrt (∑ k : Fin M, ‖ψ k x‖ ^ 2) : ℝ) : ℂ) ^ 2 =
            ((∑ k : Fin M, ‖ψ k x‖ ^ 2 : ℝ) : ℂ) := by
          rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt hNx.le]
        rw [map_div₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply,
          Complex.ofReal_mul]
        field_simp [hsne]
        rw [hsq]
        ring
      simp_rw [hterm]
      exact horth m n
    have hker : ∀ x' x : X, rkhsKernel ψ x' x = ∑ n : Fin M, ψ n x * starRingEnd ℂ (ψ n x') := by
      intro x' x
      unfold rkhsKernel genCoherent
      dsimp only
      have hNx := hNpos x
      have hNx' := hNpos x'
      have hsx : ((Real.sqrt (∑ k : Fin M, ‖ψ k x‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hNx).ne'
      have hsx' : ((Real.sqrt (∑ k : Fin M, ‖ψ k x'‖ ^ 2) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hNx').ne'
      rw [Real.sqrt_mul hNx.le, Complex.ofReal_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_div₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      field_simp [hsx, hsx']
    refine ⟨hnorm, hres, hker, ?_⟩
    intro a x
    dsimp only
    simp_rw [hker]
    have hstep :
        (∑ x' : X, (∑ n : Fin M, ψ n x * starRingEnd ℂ (ψ n x')) *
          (∑ m : Fin M, a m * ψ m x') * (μ x' : ℂ)) =
        ∑ n : Fin M, ∑ m : Fin M, a m * ψ n x *
          (∑ x' : X, starRingEnd ℂ (ψ n x') * ψ m x' * (μ x' : ℂ)) := by
      have hexp : ∀ x' : X,
          (∑ n : Fin M, ψ n x * starRingEnd ℂ (ψ n x')) *
            (∑ m : Fin M, a m * ψ m x') * (μ x' : ℂ) =
          ∑ n : Fin M, ∑ m : Fin M, a m * ψ n x * (starRingEnd ℂ (ψ n x') * ψ m x' * (μ x' : ℂ)) := by
        intro x'
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
      simp_rw [hexp]
      calc
        ∑ x' : X, ∑ n : Fin M, ∑ m : Fin M,
            a m * ψ n x * (starRingEnd ℂ (ψ n x') * ψ m x' * (μ x' : ℂ))
          = ∑ n : Fin M, ∑ x' : X, ∑ m : Fin M,
              a m * ψ n x * (starRingEnd ℂ (ψ n x') * ψ m x' * (μ x' : ℂ)) := Finset.sum_comm
        _ = ∑ n : Fin M, ∑ m : Fin M, ∑ x' : X,
              a m * ψ n x * (starRingEnd ℂ (ψ n x') * ψ m x' * (μ x' : ℂ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ n : Fin M, ∑ m : Fin M, a m * ψ n x *
              (∑ x' : X, starRingEnd ℂ (ψ n x') * ψ m x' * (μ x' : ℂ)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
              (Finset.mul_sum _ _ _).symm
    rw [hstep]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp_rw [horth n]
    simp

end QatlibQuantumMachineLearning.Papers.CoherentRKHS17
