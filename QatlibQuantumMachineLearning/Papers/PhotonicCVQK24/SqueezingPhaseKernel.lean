module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Algebra.Order.Field
public import QatlibQuantumMachineLearning.Papers.CVQKernelML24.SegalBargmannAndIntegrals

set_option autoImplicit false

/-!
# Continuous-Variable Quantum Kernel Method on a Programmable Photonic Quantum Processor (`PhotonicCVQK24`)

Formalization of the ideal theoretical model of:
Keitaro Anai, Shion Ikehara, Yoshichika Yano, Daichi Okuno, and Shuntaro Takeda,
*Continuous-variable quantum kernel method on a programmable photonic quantum processor*,
`arXiv:2405.01086v2` (6 Aug 2024).

## Contents

1. **Symplectic Quadrature Matrix & Bloch–Messiah Decomposition (§III Eqs. (4)–(5), App. A Eqs. (A2)–(A5))**:
   - Exact composed quadrature matrix `M = S(-r_g) R(Δ) S(r_g)` with `det M = 1` and symplectic
     invariance `M J Mᵀ = J` (`composedQuadMat_eq_and_symplectic`).
   - Exact eigenvalues `λ_±` of both `M Mᵀ` and `Mᵀ M` matching Eq. (4) & Eq. (A4), exact
     reduced squeezing parameter `r_total = (ln λ_+)/2 ≥ 0`, and hyperbolic identities
     `cosh(2 r_total) = 1 + 2 sinh^2(2 r_g) sin^2 Δ` and
     `cosh(r_total) = √(1 + sinh^2(2 r_g) sin^2 Δ)` (`blochLambda_charpoly_and_identities`).
   - Explicit Bloch–Messiah singular value decomposition
     `M = R(ϕ_1) diag(1/√λ_+, √λ_+) R(ϕ_2) = R(ϕ_1) S(r_total) R(ϕ_2)` (`blochMessiah_svd_decomposition`).
2. **Squeezed-Phase Feature Map, Vacuum-Readout Reduction & Mode Factorization (§II Eq. (3), §III Eq. (6), App. A Eq. (A1))**:
   - Normalized Segal–Bargmann squeezed vacuum state `|r, θ⟩ = Ŝ(r, θ)|0⟩`, phase covariance
     `R̂(-θ/2) Ŝ(r, 0) R̂(θ/2)|0⟩ = |r, θ⟩`, and phase-rotation invariance (`squeezedVacuumStellar_phase_covariant_and_normalized`).
   - Exact closed-form squared vacuum overlap and ideal vacuum-readout identity
     `κ_{r_g}(x_1, x_2) = |⟨r_g, x_1 | r_g, x_2⟩_SB|^2 = |⟨0 | r_total, 0⟩_SB|^2 = 1 / cosh(r_total) = 1 / √(1 + sinh^2(2 r_g) sin^2((x_1 - x_2)/2))`
     (`squeezingPhaseKernel1_closed_form_and_vacuum_readout`), together with symmetry, translation
     invariance, even dependence on `|x_1 - x_2|`, `2π`-periodicity, and sharp bounds
     `[1 / cosh(2 r_g), 1]` (`squeezingPhaseKernel1_properties`).
   - Exact `m`-mode (and 2-mode Eq. (3)) tensor-product factorization and positive semidefiniteness
     of the squeezed-phase Gram matrix (`squeezingPhaseKernelMulti_product_and_posSemidef`).
3. **Measurement-Induced Squeezing Gate, Post-Processing Equivalence & High-Ancilla-Squeezing Limit (§III Eq. (7), App. B Eqs. (B1)–(B9))**:
   - Beam-splitter orthogonality (`beamSplitter_orthogonal_and_symplectic`) and exact feedforward
     cancellation of the antisqueezed ancilla quadrature `p_a` (`feedforward_cancels_antisqueezed_ancilla`).
   - Exact Eq. (7) / Eq. (B8) rotated output quadrature for `T = exp(-2 r_total)` and Eq. (B9)
     numerical post-processing equivalence (`measurementInducedSqueezing_eq7_and_postprocessing`).
   - Convergence of the ancilla noise variance to `0` and of the finite-ancilla Gaussian vacuum
     fidelity to the ideal kernel `1 / cosh(r_total)` as `r_a → +∞`, strictly separated from
     finite-ancilla/optical-loss imperfections and empirical classification performance
     (`ancillaNoiseVariance_tendsto_zero_and_vacuumFidelity`).
-/

namespace QatlibQuantumMachineLearning.Papers.PhotonicCVQK24

open Complex Matrix MeasureTheory Filter Topology
open scoped ComplexOrder
open QatlibQuantumMachineLearning.Papers.CVQKernelML24

@[expose] public section

/-! ### Part 1: Quadrature Matrices, Symplectic Structure & Bloch–Messiah Decomposition -/

/-- Phase-shift quadrature rotation matrix `R(ϕ) = [[cos ϕ, sin ϕ], [-sin ϕ, cos ϕ]]`
(Appendix A Eqs. (A3), (A5); Appendix B Eq. (B5)). -/
noncomputable def rotMat (ϕ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos ϕ, Real.sin ϕ; -Real.sin ϕ, Real.cos ϕ]

/-- Ideal single-mode squeezing quadrature matrix `S(r) = diag(e^{-r}, e^{r})` for `Ŝ(r, 0)`
(Appendix A Eq. (A3); Appendix B Eq. (B7)). -/
noncomputable def squeezeMat (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp (-r), 0; 0, Real.exp r]

/-- Canonical 1-mode symplectic form `J = [[0, 1], [-1, 0]]`. -/
def sympJ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

/-- Composed quadrature transformation matrix `M = S(-r_g) R(Δ) S(r_g)` for
`Ŝ(-r_g, 0) R̂(Δ) Ŝ(r_g, 0)` (Appendix A Eq. (A3)). -/
noncomputable def composedQuadMat (rg Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  squeezeMat (-rg) * rotMat Δ * squeezeMat rg

/-- Half-trace `τ = cos^2 Δ + cosh(4 r_g) sin^2 Δ` appearing in Eq. (4) & Eq. (A4). -/
noncomputable def blochHalfTrace (rg Δ : ℝ) : ℝ :=
  Real.cos Δ ^ 2 + Real.cosh (4 * rg) * Real.sin Δ ^ 2

/-- Discriminant `sinh^2(4 r_g) sin^4 Δ + 4 sinh^2(2 r_g) sin^2 Δ cos^2 Δ` in Eq. (4) & Eq. (A4). -/
noncomputable def blochDisc (rg Δ : ℝ) : ℝ :=
  Real.sinh (4 * rg) ^ 2 * Real.sin Δ ^ 4 +
    4 * Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2 * Real.cos Δ ^ 2

/-- Larger eigenvalue `λ_+` of `M Mᵀ` and `Mᵀ M` (Eq. (4) & Eq. (A4)). -/
noncomputable def blochLambdaPlus (rg Δ : ℝ) : ℝ :=
  blochHalfTrace rg Δ + Real.sqrt (blochDisc rg Δ)

/-- Smaller eigenvalue `λ_-` of `M Mᵀ` and `Mᵀ M` (Eq. (A4)). -/
noncomputable def blochLambdaMinus (rg Δ : ℝ) : ℝ :=
  blochHalfTrace rg Δ - Real.sqrt (blochDisc rg Δ)

/-- Reduced total squeezing parameter `r_total = (ln λ_+)/2` for data pair `(x₁, x₂)`
with `Δ = (x₁ - x₂)/2` (Section III Eqs. (4)–(5), Appendix A p. 7). -/
noncomputable def rTotal (rg x₁ x₂ : ℝ) : ℝ :=
  Real.log (blochLambdaPlus rg ((x₁ - x₂) / 2)) / 2

theorem rotMat_mul_transpose (ϕ : ℝ) : rotMat ϕ * (rotMat ϕ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.cos_sq_add_sin_sq ϕ]
  · ring
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq ϕ]

theorem rotMat_transpose_mul (ϕ : ℝ) : (rotMat ϕ)ᵀ * rotMat ϕ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.cos_sq_add_sin_sq ϕ]
  · ring
  · ring
  · nlinarith [Real.cos_sq_add_sin_sq ϕ]

theorem rotMat_det (ϕ : ℝ) : (rotMat ϕ).det = 1 := by
  simp [rotMat, Matrix.det_fin_two]
  nlinarith [Real.cos_sq_add_sin_sq ϕ]

/-- Any `2 × 2` real special orthogonal matrix (`R Rᵀ = 1` and `det R = 1`) is `rotMat ϕ`
for an explicit angle `ϕ`. -/
theorem exists_rotMat_of_orthogonal_det_one (R : Matrix (Fin 2) (Fin 2) ℝ)
    (horth : R * Rᵀ = 1) (hdet : R.det = 1) :
    ∃ ϕ : ℝ, R = rotMat ϕ := by
  have h00 : R 0 0 ^ 2 + R 0 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun horth 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    nlinarith
  have h01 : R 0 0 * R 1 0 + R 0 1 * R 1 1 = 0 := by
    have h := congr_fun (congr_fun horth 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    exact h
  have hdet' : R 0 0 * R 1 1 - R 0 1 * R 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have h10 : R 1 0 = -R 0 1 := by
    have hmul : R 1 0 * (R 0 0 ^ 2 + R 0 1 ^ 2) = -R 0 1 * (R 0 0 ^ 2 + R 0 1 ^ 2) := by
      calc R 1 0 * (R 0 0 ^ 2 + R 0 1 ^ 2)
          = R 0 0 * (R 0 0 * R 1 0 + R 0 1 * R 1 1) -
              R 0 1 * (R 0 0 * R 1 1 - R 0 1 * R 1 0) := by ring
        _ = R 0 0 * 0 - R 0 1 * 1 := by rw [h01, hdet']
        _ = -R 0 1 * 1 := by ring
        _ = -R 0 1 * (R 0 0 ^ 2 + R 0 1 ^ 2) := by rw [h00]
    rw [h00, mul_one, mul_one] at hmul
    exact hmul
  have h11 : R 1 1 = R 0 0 := by
    have hmul : R 1 1 * (R 0 0 ^ 2 + R 0 1 ^ 2) = R 0 0 * (R 0 0 ^ 2 + R 0 1 ^ 2) := by
      calc R 1 1 * (R 0 0 ^ 2 + R 0 1 ^ 2)
          = R 0 1 * (R 0 0 * R 1 0 + R 0 1 * R 1 1) +
              R 0 0 * (R 0 0 * R 1 1 - R 0 1 * R 1 0) := by ring
        _ = R 0 1 * 0 + R 0 0 * 1 := by rw [h01, hdet']
        _ = R 0 0 * 1 := by ring
        _ = R 0 0 * (R 0 0 ^ 2 + R 0 1 ^ 2) := by rw [h00]
    rw [h00, mul_one, mul_one] at hmul
    exact hmul
  set z : ℂ := (R 0 0 : ℂ) + (R 0 1 : ℂ) * I
  have hnormSq : Complex.normSq z = 1 := by
    simp [z, Complex.normSq_apply]
    nlinarith
  have hnorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hnorm; norm_num at hnorm
  refine ⟨Complex.arg z, ?_⟩
  have hcos : Real.cos (Complex.arg z) = R 0 0 := by
    have h := Complex.cos_arg hz_ne
    rw [hnorm, div_one] at h
    simpa [z] using h
  have hsin : Real.sin (Complex.arg z) = R 0 1 := by
    have h := Complex.sin_arg z
    rw [hnorm, div_one] at h
    simpa [z] using h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, hcos, hsin, h10, h11]

/-- **Appendix A Eq. (A3)**: Exact closed form of the composed quadrature matrix
`M = S(-r_g) R(Δ) S(r_g) = [[cos Δ, e^{2 r_g} sin Δ], [-e^{-2 r_g} sin Δ, cos Δ]]`,
its unit determinant `det M = 1`, and symplectic invariance `M J Mᵀ = J`. -/
theorem composedQuadMat_eq_and_symplectic (rg Δ : ℝ) :
    composedQuadMat rg Δ =
      !![Real.cos Δ, Real.exp (2 * rg) * Real.sin Δ;
         -Real.exp (-2 * rg) * Real.sin Δ, Real.cos Δ] ∧
    (composedQuadMat rg Δ).det = 1 ∧
    composedQuadMat rg Δ * sympJ * (composedQuadMat rg Δ)ᵀ = sympJ := by
  have heq : composedQuadMat rg Δ =
      !![Real.cos Δ, Real.exp (2 * rg) * Real.sin Δ;
         -Real.exp (-2 * rg) * Real.sin Δ, Real.cos Δ] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [composedQuadMat, squeezeMat, rotMat, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [mul_right_comm, ← Real.exp_add]; simp
    · rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    · rw [mul_right_comm, ← Real.exp_add]; congr 2; ring
    · rw [mul_right_comm, ← Real.exp_add]; simp
  have hprod : Real.exp (2 * rg) * Real.exp (-(2 * rg)) = 1 := by
    rw [← Real.exp_add]; simp
  have hneg : Real.exp (-2 * rg) = Real.exp (-(2 * rg)) := by congr 1; ring
  have hcs : Real.cos Δ ^ 2 + Real.sin Δ ^ 2 = 1 := Real.cos_sq_add_sin_sq Δ
  refine ⟨heq, ?_, ?_⟩
  · rw [heq, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hneg]
    linear_combination hcs + Real.sin Δ ^ 2 * hprod
  · rw [heq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sympJ, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination hcs + Real.sin Δ ^ 2 * hprod
    · linear_combination -hcs - Real.sin Δ ^ 2 * hprod
    · ring

private theorem cosh_four_sub_one (rg : ℝ) :
    Real.cosh (4 * rg) - 1 = 2 * Real.sinh (2 * rg) ^ 2 := by
  have h1 : Real.cosh (4 * rg) = Real.cosh (2 * (2 * rg)) := by congr 1; ring
  rw [h1, Real.cosh_two_mul]
  linarith [Real.cosh_sq_sub_sinh_sq (2 * rg)]

/-- **Section III Eq. (4) & Appendix A Eq. (A4)**: Exact algebraic properties of `λ_±` and
`r_total = (ln λ_+)/2`, including:
1. `blochHalfTrace rg Δ ^ 2 - 1 = blochDisc rg Δ ≥ 0`;
2. `1 ≤ λ_+`, `0 < λ_-`, `λ_+ * λ_- = 1`, `λ_+ + λ_- = 2 * blochHalfTrace rg Δ`;
3. `M Mᵀ` and `Mᵀ M` both satisfy the characteristic equation `(X - λ_+ I)(X - λ_- I) = 0`
   with trace `λ_+ + λ_-` and determinant `λ_+ * λ_- = 1`;
4. `r = (ln λ_+)/2 ≥ 0`, `exp(2 r) = λ_+` (exact Eq. (4)),
   `cosh(2 r) = 1 + 2 sinh^2(2 r_g) sin^2 Δ`, and
   `cosh(r) = √(1 + sinh^2(2 r_g) sin^2 Δ)`. -/
theorem blochLambda_charpoly_and_identities (rg Δ : ℝ) :
    let M := composedQuadMat rg Δ
    let τ := blochHalfTrace rg Δ
    let D := blochDisc rg Δ
    let lamP := blochLambdaPlus rg Δ
    let lamM := blochLambdaMinus rg Δ
    let r := Real.log lamP / 2
    0 ≤ D ∧
    τ ^ 2 - 1 = D ∧
    1 ≤ lamP ∧
    0 < lamM ∧
    lamP * lamM = 1 ∧
    lamP + lamM = 2 * τ ∧
    (M * Mᵀ).trace = lamP + lamM ∧
    (M * Mᵀ).det = lamP * lamM ∧
    (Mᵀ * M).trace = lamP + lamM ∧
    (Mᵀ * M).det = lamP * lamM ∧
    (M * Mᵀ - lamP • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (M * Mᵀ - lamM • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
    (Mᵀ * M - lamP • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (Mᵀ * M - lamM • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 ∧
    0 ≤ r ∧
    Real.exp (2 * r) = lamP ∧
    Real.cosh (2 * r) = 1 + 2 * Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2 ∧
    Real.cosh r = Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2) := by
  intro M τ D lamP lamM r
  have hD_nonneg : 0 ≤ D := by
    simp only [D, blochDisc]
    positivity
  have hcs : Real.cos Δ ^ 2 + Real.sin Δ ^ 2 = 1 := Real.cos_sq_add_sin_sq Δ
  have htau_alt : τ = 1 + 2 * Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2 := by
    have h4 := cosh_four_sub_one rg
    simp only [τ, blochHalfTrace]
    linear_combination hcs + Real.sin Δ ^ 2 * h4
  have htau_ge : 1 ≤ τ := by
    rw [htau_alt]
    nlinarith [sq_nonneg (Real.sinh (2 * rg) * Real.sin Δ)]
  have hdisc_eq : τ ^ 2 - 1 = D := by
    have h4 := cosh_four_sub_one rg
    have hsh4 : Real.cosh (4 * rg) ^ 2 - 1 = Real.sinh (4 * rg) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (4 * rg)]
    have h1 : τ ^ 2 - 1 =
        (Real.cos Δ ^ 2 + Real.cosh (4 * rg) * Real.sin Δ ^ 2) ^ 2 -
          (Real.cos Δ ^ 2 + Real.sin Δ ^ 2) ^ 2 := by
      rw [hcs, one_pow]; rfl
    rw [h1]
    simp only [D, blochDisc]
    linear_combination Real.sin Δ ^ 4 * hsh4 + 2 * Real.sin Δ ^ 2 * Real.cos Δ ^ 2 * h4
  have hlamP_ge : 1 ≤ lamP := by
    simp only [lamP, blochLambdaPlus]
    linarith [Real.sqrt_nonneg D]
  have hlamP_pos : 0 < lamP := by linarith
  have hprod : lamP * lamM = 1 := by
    simp only [lamP, lamM, blochLambdaPlus, blochLambdaMinus]
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_nonneg
    nlinarith [hdisc_eq, hsq]
  have hlamM_pos : 0 < lamM := by
    by_contra hle
    push Not at hle
    have : lamP * lamM ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hlamP_pos) hle
    linarith
  have hsum : lamP + lamM = 2 * τ := by
    simp only [lamP, lamM, blochLambdaPlus, blochLambdaMinus]; ring
  have hMeq := (composedQuadMat_eq_and_symplectic rg Δ).1
  have hMdet := (composedQuadMat_eq_and_symplectic rg Δ).2.1
  have hcosh4 : Real.exp (2 * rg) ^ 2 + Real.exp (-2 * rg) ^ 2 = 2 * Real.cosh (4 * rg) := by
    rw [Real.cosh_eq, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h1 : (2 : ℕ) * (2 * rg) = 4 * rg := by push_cast; ring
    have h2 : (2 : ℕ) * (-2 * rg) = -(4 * rg) := by push_cast; ring
    rw [h1, h2]
    ring
  have htr_MMT : (M * Mᵀ).trace = lamP + lamM := by
    rw [hsum]
    simp only [M, hMeq, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, τ, blochHalfTrace]
    linear_combination Real.sin Δ ^ 2 * hcosh4
  have hdet_MMT : (M * Mᵀ).det = lamP * lamM := by
    rw [Matrix.det_mul, Matrix.det_transpose, hMdet, hprod, mul_one]
  have htr_MTM : (Mᵀ * M).trace = lamP + lamM := by
    rw [Matrix.trace_mul_comm, htr_MMT]
  have hdet_MTM : (Mᵀ * M).det = lamP * lamM := by
    rw [Matrix.det_mul, Matrix.det_transpose, hMdet, hprod, mul_one]
  have hCH : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.trace = lamP + lamM → A.det = lamP * lamM →
      (A - lamP • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
        (A - lamM • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
    intro A htr hdet
    have htr' : A 0 0 + A 1 1 = lamP + lamM := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
    have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = lamP * lamM := by
      simpa [Matrix.det_fin_two] using hdet
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination A 0 0 * htr' - hdet'
    · linear_combination A 0 1 * htr'
    · linear_combination A 1 0 * htr'
    · linear_combination A 1 1 * htr' - hdet'
  have hr_nonneg : 0 ≤ r := by
    simp only [r]
    exact div_nonneg (Real.log_nonneg hlamP_ge) (by norm_num)
  have hexp2r : Real.exp (2 * r) = lamP := by
    simp only [r]
    have h2 : 2 * (Real.log lamP / 2) = Real.log lamP := by ring
    rw [h2, Real.exp_log hlamP_pos]
  have hexp_neg2r : Real.exp (-(2 * r)) = lamM := by
    rw [Real.exp_neg, hexp2r]
    field_simp [ne_of_gt hlamP_pos]
    linarith [hprod]
  have hcosh2r : Real.cosh (2 * r) = 1 + 2 * Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2 := by
    rw [Real.cosh_eq, hexp2r, hexp_neg2r, hsum, htau_alt]
    ring
  have hcoshr : Real.cosh r = Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2) := by
    have hpos : 0 ≤ Real.cosh r := le_of_lt (Real.cosh_pos r)
    have hsq : Real.cosh r ^ 2 = 1 + Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2 := by
      have h2 := Real.cosh_two_mul r
      have h3 := Real.cosh_sq_sub_sinh_sq r
      linarith [hcosh2r, h2, h3]
    rw [← hsq, Real.sqrt_sq hpos]
  exact ⟨hD_nonneg, hdisc_eq, hlamP_ge, hlamM_pos, hprod, hsum,
    htr_MMT, hdet_MMT, htr_MTM, hdet_MTM,
    hCH (M * Mᵀ) htr_MMT hdet_MMT, hCH (Mᵀ * M) htr_MTM hdet_MTM,
    hr_nonneg, hexp2r, hcosh2r, hcoshr⟩

/-- Abstract `2 × 2` symmetric spectral diagonalization by `rotMat ϕ₁`. -/
private theorem exists_rotMat_diag_symm_two (A : Matrix (Fin 2) (Fin 2) ℝ) (lamM lamP : ℝ)
    (hA_symm : A 0 1 = A 1 0) (htrA : A.trace = lamP + lamM) (hdetA : A.det = lamP * lamM)
    (hle : lamM ≤ lamP) :
    ∃ ϕ₁ : ℝ, (rotMat ϕ₁)ᵀ * A * rotMat ϕ₁ = !![lamM, 0; 0, lamP] := by
  have htrA' : A 0 0 + A 1 1 = lamP + lamM := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htrA
  have hdetA' : A 0 0 * A 1 1 - A 0 1 ^ 2 = lamP * lamM := by
    have h : A 0 0 * A 1 1 - A 0 1 * A 1 0 = lamP * lamM := by
      simpa [Matrix.det_fin_two] using hdetA
    rwa [← hA_symm, ← sq] at h
  by_cases hgap : lamM = lamP
  · have hsq : (A 0 0 - lamM) ^ 2 + A 0 1 ^ 2 = 0 := by
      subst hgap
      linear_combination A 0 0 * htrA' - hdetA'
    have h00 : A 0 0 = lamM := by nlinarith [sq_nonneg (A 0 0 - lamM), sq_nonneg (A 0 1)]
    have h01 : A 0 1 = 0 := by nlinarith [sq_nonneg (A 0 0 - lamM), sq_nonneg (A 0 1)]
    have h11 : A 1 1 = lamP := by linarith
    refine ⟨0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two, h00, h01, ← hA_symm, h11]
  · have hlt : lamM < lamP := lt_of_le_of_ne hle hgap
    have hker_det : (A 0 0 - lamM) * (A 1 1 - lamM) - A 0 1 ^ 2 = 0 := by
      linear_combination hdetA' - lamM * htrA'
    obtain ⟨v₁, v₂, hv_nz, hv_e1, hv_e2⟩ :
        ∃ v₁ v₂ : ℝ, 0 < v₁ ^ 2 + v₂ ^ 2 ∧
          A 0 0 * v₁ + A 0 1 * v₂ = lamM * v₁ ∧
          A 0 1 * v₁ + A 1 1 * v₂ = lamM * v₂ := by
      by_cases h11 : A 1 1 - lamM ≠ 0
      · refine ⟨A 1 1 - lamM, -A 0 1, ?_, ?_, ?_⟩
        · positivity
        · linear_combination hker_det
        · ring
      · push Not at h11
        have h00_pos : 0 < A 0 0 - lamM := by linarith
        refine ⟨-A 0 1, A 0 0 - lamM, ?_, ?_, ?_⟩
        · positivity
        · ring
        · linear_combination hker_det
    set nrm := Real.sqrt (v₁ ^ 2 + v₂ ^ 2)
    have hnrm_pos : 0 < nrm := Real.sqrt_pos.mpr hv_nz
    have hnrm_ne : nrm ≠ 0 := ne_of_gt hnrm_pos
    set u₁ := v₁ / nrm
    set u₂ := v₂ / nrm
    have hu_unit : u₁ ^ 2 + u₂ ^ 2 = 1 := by
      have hsq : nrm ^ 2 = v₁ ^ 2 + v₂ ^ 2 := Real.sq_sqrt (le_of_lt hv_nz)
      simp only [u₁, u₂]
      field_simp [hnrm_ne]
      linarith
    have hu_e1 : A 0 0 * u₁ + A 0 1 * u₂ = lamM * u₁ := by
      simp only [u₁, u₂]; field_simp [hnrm_ne]; linarith
    have hu_e2 : A 0 1 * u₁ + A 1 1 * u₂ = lamM * u₂ := by
      simp only [u₁, u₂]; field_simp [hnrm_ne]; linarith
    set R₁ : Matrix (Fin 2) (Fin 2) ℝ := !![u₁, -u₂; u₂, u₁]
    have hR1_orth : R₁ * R₁ᵀ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [R₁, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hu_unit]
    have hR1_det : R₁.det = 1 := by
      simp [R₁, Matrix.det_fin_two]; nlinarith [hu_unit]
    obtain ⟨ϕ₁, hϕ₁⟩ := exists_rotMat_of_orthogonal_det_one R₁ hR1_orth hR1_det
    refine ⟨ϕ₁, ?_⟩
    rw [← hϕ₁]
    have hdot1 : u₁ * (A 0 0 * (-u₂) + A 0 1 * u₁) + u₂ * (A 0 1 * (-u₂) + A 1 1 * u₁) = 0 := by
      linear_combination -u₂ * hu_e1 + u₁ * hu_e2
    have hdot2 : (-u₂) * (A 0 0 * (-u₂) + A 0 1 * u₁) + u₁ * (A 0 1 * (-u₂) + A 1 1 * u₁) =
        lamP := by
      have hq : u₁ * (A 0 0 * u₁ + A 0 1 * u₂) + u₂ * (A 0 1 * u₁ + A 1 1 * u₂) = lamM := by
        linear_combination u₁ * hu_e1 + u₂ * hu_e2 + lamM * hu_unit
      linear_combination -hq + (A 0 0 + A 1 1) * hu_unit + htrA'
    have hAu2_1 : A 0 0 * (-u₂) + A 0 1 * u₁ = lamP * (-u₂) := by
      have hrec : (A 0 0 * (-u₂) + A 0 1 * u₁) * (u₁ ^ 2 + u₂ ^ 2) =
          u₁ * (u₁ * (A 0 0 * (-u₂) + A 0 1 * u₁) + u₂ * (A 0 1 * (-u₂) + A 1 1 * u₁)) +
          (-u₂) * ((-u₂) * (A 0 0 * (-u₂) + A 0 1 * u₁) + u₁ * (A 0 1 * (-u₂) + A 1 1 * u₁)) := by
        ring
      rw [hu_unit, mul_one, hdot1, hdot2] at hrec
      linarith
    have hAu2_2 : A 0 1 * (-u₂) + A 1 1 * u₁ = lamP * u₁ := by
      have hrec : (A 0 1 * (-u₂) + A 1 1 * u₁) * (u₁ ^ 2 + u₂ ^ 2) =
          u₂ * (u₁ * (A 0 0 * (-u₂) + A 0 1 * u₁) + u₂ * (A 0 1 * (-u₂) + A 1 1 * u₁)) +
          u₁ * ((-u₂) * (A 0 0 * (-u₂) + A 0 1 * u₁) + u₁ * (A 0 1 * (-u₂) + A 1 1 * u₁)) := by
        ring
      rw [hu_unit, mul_one, hdot1, hdot2] at hrec
      linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R₁, Matrix.mul_apply, Fin.sum_univ_two, ← hA_symm]
    · linear_combination u₁ * hu_e1 + u₂ * hu_e2 + lamM * hu_unit
    · linear_combination u₁ * hAu2_1 + u₂ * hAu2_2
    · linear_combination -u₂ * hu_e1 + u₁ * hu_e2
    · linear_combination -u₂ * hAu2_1 + u₁ * hAu2_2 + lamP * hu_unit

/-- **Appendix A Eq. (A5)**: Explicit Bloch–Messiah singular value decomposition of the composed
quadrature matrix: for every `r_g, Δ ∈ ℝ`, there exist angles `ϕ₁, ϕ₂ ∈ ℝ` such that
`M = R(ϕ₁) diag(1/√λ_+, √λ_+) R(ϕ₂) = R(ϕ₁) S((ln λ_+)/2) R(ϕ₂)`. -/
theorem blochMessiah_svd_decomposition (rg Δ : ℝ) :
    ∃ ϕ₁ ϕ₂ : ℝ,
      composedQuadMat rg Δ =
        rotMat ϕ₁ *
          !![1 / Real.sqrt (blochLambdaPlus rg Δ), 0;
             0, Real.sqrt (blochLambdaPlus rg Δ)] *
          rotMat ϕ₂ ∧
      composedQuadMat rg Δ =
        rotMat ϕ₁ * squeezeMat (Real.log (blochLambdaPlus rg Δ) / 2) * rotMat ϕ₂ := by
  set M := composedQuadMat rg Δ
  set A := M * Mᵀ
  set lamP := blochLambdaPlus rg Δ
  set lamM := blochLambdaMinus rg Δ
  have hprops := blochLambda_charpoly_and_identities rg Δ
  have hlamP_ge : 1 ≤ lamP := hprops.2.2.1
  have hlamP_pos : 0 < lamP := by linarith
  have hprod : lamP * lamM = 1 := hprops.2.2.2.2.1
  have htrA : A.trace = lamP + lamM := hprops.2.2.2.2.2.2.1
  have hdetA : A.det = lamP * lamM := hprops.2.2.2.2.2.2.2.1
  have hMdet : M.det = 1 := (composedQuadMat_eq_and_symplectic rg Δ).2.1
  have hA_symm : A 0 1 = A 1 0 := by
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    ring
  have hle : lamM ≤ lamP := by nlinarith [hprod, hlamP_ge]
  have hsqrt_pos : 0 < Real.sqrt lamP := Real.sqrt_pos.mpr hlamP_pos
  have hsqrt_ne : Real.sqrt lamP ≠ 0 := ne_of_gt hsqrt_pos
  have hD_eq : squeezeMat (Real.log lamP / 2) =
      !![1 / Real.sqrt lamP, 0; 0, Real.sqrt lamP] := by
    have hexp_pos : Real.exp (Real.log lamP / 2) = Real.sqrt lamP := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hlamP_pos]
      congr 1; ring
    have hexp_neg : Real.exp (-(Real.log lamP / 2)) = 1 / Real.sqrt lamP := by
      rw [Real.exp_neg, hexp_pos, one_div]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [squeezeMat, hexp_pos, hexp_neg]
  obtain ⟨ϕ₁, hϕ₁⟩ := exists_rotMat_diag_symm_two A lamM lamP hA_symm htrA hdetA hle
  set Dinv : Matrix (Fin 2) (Fin 2) ℝ := !![Real.sqrt lamP, 0; 0, 1 / Real.sqrt lamP]
  set Dmat : Matrix (Fin 2) (Fin 2) ℝ := !![1 / Real.sqrt lamP, 0; 0, Real.sqrt lamP]
  set R₂ : Matrix (Fin 2) (Fin 2) ℝ := Dinv * (rotMat ϕ₁)ᵀ * M
  have hD_mul : Dmat * Dinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Dmat, Dinv, Matrix.mul_apply, Fin.sum_univ_two, hsqrt_ne]
  have hDinv_det : Dinv.det = 1 := by
    simp [Dinv, Matrix.det_fin_two, hsqrt_ne]
  have hR2_orth : R₂ * R₂ᵀ = 1 := by
    have hR2T : R₂ᵀ = Mᵀ * rotMat ϕ₁ * Dinvᵀ := by
      simp only [R₂, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hDinvT : Dinvᵀ = Dinv := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Dinv]
    calc R₂ * R₂ᵀ
        = Dinv * ((rotMat ϕ₁)ᵀ * (M * Mᵀ) * rotMat ϕ₁) * Dinv := by
            rw [hR2T, hDinvT]
            simp only [R₂, Matrix.mul_assoc]
      _ = Dinv * !![lamM, 0; 0, lamP] * Dinv := by rw [hϕ₁]
      _ = 1 := by
            have hsq : Real.sqrt lamP ^ 2 = lamP := Real.sq_sqrt (le_of_lt hlamP_pos)
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [Dinv, Matrix.mul_apply, Fin.sum_univ_two]
            · calc Real.sqrt lamP * lamM * Real.sqrt lamP
                  = Real.sqrt lamP ^ 2 * lamM := by ring
                _ = lamP * lamM := by rw [hsq]
                _ = 1 := hprod
            · field_simp [hsqrt_ne]
              linarith [hsq]
  have hR2_det : R₂.det = 1 := by
    simp only [R₂, Matrix.det_mul, Matrix.det_transpose, hDinv_det, rotMat_det, hMdet, mul_one]
  obtain ⟨ϕ₂, hϕ₂⟩ := exists_rotMat_of_orthogonal_det_one R₂ hR2_orth hR2_det
  have hM_rec : M = rotMat ϕ₁ * Dmat * R₂ := by
    calc M = 1 * M := by rw [Matrix.one_mul]
      _ = (rotMat ϕ₁ * (rotMat ϕ₁)ᵀ) * M := by rw [rotMat_mul_transpose]
      _ = rotMat ϕ₁ * (1 * ((rotMat ϕ₁)ᵀ * M)) := by simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = rotMat ϕ₁ * ((Dmat * Dinv) * ((rotMat ϕ₁)ᵀ * M)) := by rw [hD_mul]
      _ = rotMat ϕ₁ * Dmat * R₂ := by simp only [R₂, Matrix.mul_assoc]
  exact ⟨ϕ₁, ϕ₂, by rw [hM_rec, hϕ₂], by rw [hM_rec, hϕ₂, hD_eq]⟩

/-! ### Part 2: Segal–Bargmann Squeezed Vacuum States, Squared Overlap & Mode Factorization -/

/-- Normalized single-mode squeezed vacuum state `|r, θ⟩ = Ŝ(r, θ)|0⟩` in the Segal–Bargmann
representation:
`F_{r, θ}(z) = (cosh r)^{-1/2} exp(-(1/2) e^{i θ} tanh(r) z^2)`. -/
noncomputable def squeezedVacuumStellar (r θ : ℝ) : ℂ → ℂ :=
  gaussianStellar1 (Complex.exp (I * (θ : ℂ)) * (Real.tanh r : ℂ)) 0
    (-((Real.log (Real.cosh r) : ℝ) : ℂ) / 2)

/-- Single-mode squeezing-phase quantum kernel `κ_{r_g}(x₁, x₂) = |⟨r_g, x₁ | r_g, x₂⟩_SB|^2`
(Section II Eq. (3), Section III Eq. (6)). -/
noncomputable def squeezingPhaseKernel1 (rg x₁ x₂ : ℝ) : ℝ :=
  sbKernel1 (squeezedVacuumStellar rg x₁) (squeezedVacuumStellar rg x₂)

/-- Multi-mode (`m`-mode) tensor-product squeezing-phase quantum kernel
`K_{r_g}(x, y) = |⟨⊗_k (r_g, x_k) | ⊗_k (r_g, y_k)⟩_SB|^2` (Section II Eq. (3) for `m = 2`). -/
noncomputable def squeezingPhaseKernelMulti (m : ℕ) (rg : ℝ) (x y : Fin m → ℝ) : ℝ :=
  sbKernel m
    (productModeStellar m fun k => squeezedVacuumStellar rg (x k))
    (productModeStellar m fun k => squeezedVacuumStellar rg (y k))

private theorem abs_tanh_lt_one (r : ℝ) : |Real.tanh r| < 1 := by
  rw [abs_lt]
  have hc : 0 < Real.cosh r := Real.cosh_pos r
  have h1 : Real.sinh r < Real.cosh r := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-r)]
  have h2 : -Real.cosh r < Real.sinh r := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos r]
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · rw [lt_div_iff₀ hc]; linarith
  · rw [div_lt_iff₀ hc]; linarith

private theorem norm_squeezeParam_lt_one (r θ : ℝ) :
    ‖Complex.exp (I * (θ : ℂ)) * (Real.tanh r : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_tanh_lt_one r

private theorem norm_cpow_half_sq {w : ℂ} (hw : w ≠ 0) :
    ‖w ^ (1 / 2 : ℂ)‖ ^ 2 = ‖w‖ := by
  have hre : ‖w ^ (1 / 2 : ℂ)‖ = ‖w‖ ^ ((1 / 2 : ℂ).re) := by
    have h := Complex.norm_cpow_of_ne_zero hw (1 / 2 : ℂ)
    simp only [div_ofNat_im, one_im, zero_div, mul_zero, Real.exp_zero, div_one] at h
    exact h
  have hre_val : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
  rw [hre, hre_val, ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg w)]

/-- Exact squared Segal–Bargmann overlap between arbitrary single-mode squeezed vacuum states
`|r₁, θ₁⟩` and `|r₂, θ₂⟩`. -/
theorem squeezedVacuumStellar_sbKernel1 (r₁ θ₁ r₂ θ₂ : ℝ) :
    sbKernel1 (squeezedVacuumStellar r₁ θ₁) (squeezedVacuumStellar r₂ θ₂) =
      1 / (Real.cosh r₁ * Real.cosh r₂ *
        ‖(1 : ℂ) - Complex.exp (I * ((θ₂ - θ₁ : ℝ) : ℂ)) *
          ((Real.tanh r₁ * Real.tanh r₂ : ℝ) : ℂ)‖) := by
  unfold sbKernel1 squeezedVacuumStellar
  set a₁ : ℂ := Complex.exp (I * (θ₁ : ℂ)) * (Real.tanh r₁ : ℂ)
  set a₂ : ℂ := Complex.exp (I * (θ₂ : ℂ)) * (Real.tanh r₂ : ℂ)
  set c₁ : ℂ := -((Real.log (Real.cosh r₁) : ℝ) : ℂ) / 2
  set c₂ : ℂ := -((Real.log (Real.cosh r₂) : ℝ) : ℂ) / 2
  have ha₁ : ‖a₁‖ < 1 := norm_squeezeParam_lt_one r₁ θ₁
  have ha₂ : ‖a₂‖ < 1 := norm_squeezeParam_lt_one r₂ θ₂
  have hrep := sbInner1_gaussianStellar1_repaired ha₁ ha₂ 0 0 c₁ c₂
  obtain ⟨ha01_re, ha12_re, hprod, hinner⟩ := hrep
  have ha01_ne : (1 + starRingEnd ℂ a₁ / 2 + a₂ / 2) ≠ 0 := by
    intro h; rw [h, zero_re] at ha01_re; exact lt_irrefl 0 ha01_re
  have ha12_ne :
      (1 - starRingEnd ℂ a₁ / 2 - a₂ / 2 -
        (I * (starRingEnd ℂ a₁ - a₂)) ^ 2 / (4 * (1 + starRingEnd ℂ a₁ / 2 + a₂ / 2))) ≠ 0 := by
    intro h; rw [h, zero_re] at ha12_re; exact lt_irrefl 0 ha12_re
  rw [hinner]
  have hzero : starRingEnd ℂ (0 : ℂ) + 0 = 0 := by simp
  have hzero2 : -I * (starRingEnd ℂ (0 : ℂ) - 0) = 0 := by simp
  simp only [hzero, hzero2, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, zero_mul]
  rw [norm_div, div_pow, norm_mul, mul_pow, norm_cpow_half_sq ha01_ne, norm_cpow_half_sq ha12_ne,
    ← norm_mul, hprod]
  have hnum : ‖Complex.exp (starRingEnd ℂ c₁ + c₂)‖ ^ 2 = (Real.cosh r₁ * Real.cosh r₂)⁻¹ := by
    have hc1_conj : starRingEnd ℂ c₁ = c₁ := by
      simp only [c₁, map_div₀, map_neg, Complex.conj_ofReal, map_ofNat]
    rw [hc1_conj, Complex.norm_exp]
    have hre : (c₁ + c₂).re = -(Real.log (Real.cosh r₁) + Real.log (Real.cosh r₂)) / 2 := by
      simp only [c₁, c₂, add_re, div_ofNat_re, neg_re, ofReal_re]; ring
    rw [hre, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (-(Real.log (Real.cosh r₁) + Real.log (Real.cosh r₂)) / 2) =
        -(Real.log (Real.cosh r₁) + Real.log (Real.cosh r₂)) := by push_cast; ring
    rw [h2, Real.exp_neg, Real.exp_add, Real.exp_log (Real.cosh_pos r₁),
      Real.exp_log (Real.cosh_pos r₂)]
  have ha12_simp : starRingEnd ℂ a₁ * a₂ =
      Complex.exp (I * ((θ₂ - θ₁ : ℝ) : ℂ)) * ((Real.tanh r₁ * Real.tanh r₂ : ℝ) : ℂ) := by
    have hconj_exp : starRingEnd ℂ (Complex.exp (I * (θ₁ : ℂ))) = Complex.exp (-I * (θ₁ : ℂ)) := by
      rw [← Complex.exp_conj]
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
    simp only [a₁, a₂, map_mul, hconj_exp, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hnum, ha12_simp, div_eq_mul_inv, ← _root_.mul_inv_rev, mul_comm, one_div]

private theorem rotEquiv_measurePreserving (ϕ : ℝ) :
    let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (p.1 * Real.cos ϕ - p.2 * Real.sin ϕ, p.1 * Real.sin ϕ + p.2 * Real.cos ϕ)
        invFun := fun p => (p.1 * Real.cos ϕ + p.2 * Real.sin ϕ, -p.1 * Real.sin ϕ + p.2 * Real.cos ϕ)
        map_add' := fun p q => by ext <;> simp <;> ring
        map_smul' := fun c p => by ext <;> simp <;> ring
        left_inv := fun p => by
          ext <;> simp
          · linear_combination p.1 * Real.cos_sq_add_sin_sq ϕ
          · linear_combination p.2 * Real.cos_sq_add_sin_sq ϕ
        right_inv := fun p => by
          ext <;> simp
          · linear_combination p.1 * Real.cos_sq_add_sin_sq ϕ
          · linear_combination p.2 * Real.cos_sq_add_sin_sq ϕ }
    MeasurePreserving e.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv volume volume := by
  intro e
  let φ : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.finTwoArrow ℝ ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cos ϕ, -Real.sin ϕ; Real.sin ϕ, Real.cos ϕ]
  have hconj : φ.symm.toLinearMap.comp ((e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp φ.toLinearMap) =
      Matrix.toLin' M := by
    ext v i
    fin_cases i <;>
      simp [φ, e, M, LinearEquiv.finTwoArrow, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two] <;> ring
  have hdet : LinearMap.det (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
    have h1 : LinearMap.det (φ.symm.toLinearMap.comp
        ((e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)).comp φ.toLinearMap)) =
        LinearMap.det (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) := by
      have := LinearMap.det_conj (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) φ.symm
      simpa [LinearEquiv.conj_apply] using this
    rw [← h1, hconj, LinearMap.det_toLin', Matrix.det_fin_two]
    simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    nlinarith [Real.cos_sq_add_sin_sq ϕ]
  refine ⟨e.toContinuousLinearEquiv.continuous.measurable, ?_⟩
  have hne : LinearMap.det (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ≠ 0 := by rw [hdet]; norm_num
  change Measure.map (e : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne, hdet]
  simp

/-- **Section III & Appendix A Eq. (A1)**: Every squeezed vacuum state `|r, θ⟩` is a normalized
Segal–Bargmann state (`‖|r, θ⟩‖_SB^2 = 1`), equals the vacuum `|0⟩ = fockStellar 0` at `r = 0`,
satisfies `R̂(-θ/2) Ŝ(r, 0) R̂(θ/2)|0⟩ = |r, θ⟩` via phase covariance
`F_{r, 0}(e^{i θ / 2} z) = F_{r, θ}(z)`, and rotating arguments by `e^{i ϕ}` preserves the
Segal–Bargmann inner product (unitarity of `R̂(ϕ)` and invariance `R̂(ϕ)|0⟩ = |0⟩`). -/
theorem squeezedVacuumStellar_phase_covariant_and_normalized (r θ ϕ : ℝ) :
    squeezedVacuumStellar 0 θ = fockStellar 0 ∧
    (∀ z : ℂ, squeezedVacuumStellar r 0 (Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) * z) =
      squeezedVacuumStellar r θ z) ∧
    sbKernel1 (squeezedVacuumStellar r θ) (squeezedVacuumStellar r θ) = 1 ∧
    (∀ F₁ F₂ : ℂ → ℂ,
      sbInner1 (fun z => F₁ (Complex.exp (I * (ϕ : ℂ)) * z))
               (fun z => F₂ (Complex.exp (I * (ϕ : ℂ)) * z)) = sbInner1 F₁ F₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext z
    simp [squeezedVacuumStellar, gaussianStellar1, fockStellar]
  · intro z
    simp only [squeezedVacuumStellar, gaussianStellar1, zero_mul, add_zero, ofReal_zero,
      mul_zero, Complex.exp_zero, one_mul]
    congr 1
    have hexp : (Complex.exp (I * ((θ / 2 : ℝ) : ℂ))) ^ 2 = Complex.exp (I * (θ : ℂ)) := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    calc -(Real.tanh r : ℂ) / 2 * (Complex.exp (I * ((θ / 2 : ℝ) : ℂ)) * z) ^ 2 +
            -((Real.log (Real.cosh r) : ℝ) : ℂ) / 2
        = -(Real.tanh r : ℂ) / 2 * ((Complex.exp (I * ((θ / 2 : ℝ) : ℂ))) ^ 2 * z ^ 2) +
            -((Real.log (Real.cosh r) : ℝ) : ℂ) / 2 := by ring
      _ = -(Real.tanh r : ℂ) / 2 * (Complex.exp (I * (θ : ℂ)) * z ^ 2) +
            -((Real.log (Real.cosh r) : ℝ) : ℂ) / 2 := by rw [hexp]
      _ = -(Complex.exp (I * (θ : ℂ)) * (Real.tanh r : ℂ)) / 2 * z ^ 2 +
            -((Real.log (Real.cosh r) : ℝ) : ℂ) / 2 := by ring
  · rw [squeezedVacuumStellar_sbKernel1, sub_self, ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul]
    have h1 : (1 : ℂ) - ((Real.tanh r * Real.tanh r : ℝ) : ℂ) =
        ((1 - Real.tanh r ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs]
    have hc : 0 < Real.cosh r := Real.cosh_pos r
    have hc_ne : Real.cosh r ≠ 0 := ne_of_gt hc
    have hsech : 1 - Real.tanh r ^ 2 = (Real.cosh r ^ 2)⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hc_ne]
      linarith [Real.cosh_sq_sub_sinh_sq r]
    rw [hsech, abs_of_pos (inv_pos.mpr (pow_pos hc 2))]
    field_simp [hc_ne]
  · intro F₁ F₂
    unfold sbInner1
    congr 1
    let e : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p => (p.1 * Real.cos ϕ - p.2 * Real.sin ϕ, p.1 * Real.sin ϕ + p.2 * Real.cos ϕ)
        invFun := fun p => (p.1 * Real.cos ϕ + p.2 * Real.sin ϕ, -p.1 * Real.sin ϕ + p.2 * Real.cos ϕ)
        map_add' := fun p q => by ext <;> simp <;> ring
        map_smul' := fun c p => by ext <;> simp <;> ring
        left_inv := fun p => by
          ext <;> simp
          · linear_combination p.1 * Real.cos_sq_add_sin_sq ϕ
          · linear_combination p.2 * Real.cos_sq_add_sin_sq ϕ
        right_inv := fun p => by
          ext <;> simp
          · linear_combination p.1 * Real.cos_sq_add_sin_sq ϕ
          · linear_combination p.2 * Real.cos_sq_add_sin_sq ϕ }
    have hmp := rotEquiv_measurePreserving ϕ
    have hrew : ∀ p : ℝ × ℝ,
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          starRingEnd ℂ (F₁ (Complex.exp (I * (ϕ : ℂ)) * ((p.1 : ℂ) + (p.2 : ℂ) * I))) *
          F₂ (Complex.exp (I * (ϕ : ℂ)) * ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
        Complex.exp (-(((e p).1 : ℂ) ^ 2 + ((e p).2 : ℂ) ^ 2)) *
          starRingEnd ℂ (F₁ (((e p).1 : ℂ) + ((e p).2 : ℂ) * I)) *
          F₂ (((e p).1 : ℂ) + ((e p).2 : ℂ) * I) := by
      intro p
      have hsq : ((e p).1 : ℂ) ^ 2 + ((e p).2 : ℂ) ^ 2 = (p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2 := by
        have hreal : (e p).1 ^ 2 + (e p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
          simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
          linear_combination (p.1 ^ 2 + p.2 ^ 2) * Real.cos_sq_add_sin_sq ϕ
        exact_mod_cast hreal
      have hrot : Complex.exp (I * (ϕ : ℂ)) * ((p.1 : ℂ) + (p.2 : ℂ) * I) =
          ((e p).1 : ℂ) + ((e p).2 : ℂ) * I := by
        rw [mul_comm I (ϕ : ℂ), Complex.exp_mul_I]
        simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        push_cast
        ring_nf
        simp only [I_sq]
        ring
      rw [hsq, hrot]
    simp_rw [hrew]
    exact hmp.integral_comp' (g := fun q : ℝ × ℝ =>
      Complex.exp (-((q.1 : ℂ) ^ 2 + (q.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (F₁ ((q.1 : ℂ) + (q.2 : ℂ) * I)) *
        F₂ ((q.1 : ℂ) + (q.2 : ℂ) * I))

/-- **Section III Eqs. (4)–(6) & Appendix A Eqs. (A1)–(A5)**: Exact closed-form evaluation of the
single-mode squeezing-phase kernel and its exact equality with the reduced-squeezing ideal vacuum
readout:
`κ_{r_g}(x₁, x₂) = |⟨r_g, x₁ | r_g, x₂⟩_SB|^2 = |⟨0 | Ŝ(r_total, 0) |0⟩_SB|^2 = 1 / cosh(r_total) = 1 / √(1 + sinh^2(2 r_g) sin^2((x₁ - x₂)/2))`. -/
theorem squeezingPhaseKernel1_closed_form_and_vacuum_readout (rg x₁ x₂ : ℝ) :
    squeezingPhaseKernel1 rg x₁ x₂ =
      1 / Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin ((x₁ - x₂) / 2) ^ 2) ∧
    squeezingPhaseKernel1 rg x₁ x₂ =
      sbKernel1 (fockStellar 0) (squeezedVacuumStellar (rTotal rg x₁ x₂) 0) ∧
    squeezingPhaseKernel1 rg x₁ x₂ = 1 / Real.cosh (rTotal rg x₁ x₂) := by
  have hcf : squeezingPhaseKernel1 rg x₁ x₂ =
      1 / Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin ((x₁ - x₂) / 2) ^ 2) := by
    unfold squeezingPhaseKernel1
    rw [squeezedVacuumStellar_sbKernel1]
    set Δ := (x₁ - x₂) / 2
    set t := Real.tanh rg
    set c := Real.cosh rg
    have hc_pos : 0 < c := Real.cosh_pos rg
    have hc_ne : c ≠ 0 := ne_of_gt hc_pos
    have hnorm :
        c ^ 2 * ‖(1 : ℂ) - Complex.exp (I * ((x₂ - x₁ : ℝ) : ℂ)) * ((t * t : ℝ) : ℂ)‖ =
          Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin Δ ^ 2) := by
      have hnorm_nonneg : 0 ≤ c ^ 2 *
          ‖(1 : ℂ) - Complex.exp (I * ((x₂ - x₁ : ℝ) : ℂ)) * ((t * t : ℝ) : ℂ)‖ := by positivity
      rw [← Real.sqrt_sq hnorm_nonneg]
      congr 1
      rw [mul_pow, ← Complex.normSq_eq_norm_sq]
      have hexp : Complex.exp (I * ((x₂ - x₁ : ℝ) : ℂ)) =
          (Real.cos (2 * Δ) : ℂ) - (Real.sin (2 * Δ) : ℂ) * I := by
        have harg : (x₂ - x₁ : ℝ) = -(2 * Δ) := by simp [Δ]; ring
        rw [harg, mul_comm I, Complex.exp_mul_I]
        rw [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
          Complex.ofReal_sin]
        ring
      rw [hexp]
      have hre : ((1 : ℂ) - ((Real.cos (2 * Δ) : ℂ) - (Real.sin (2 * Δ) : ℂ) * I) *
          ((t * t : ℝ) : ℂ)).re = 1 - t ^ 2 * Real.cos (2 * Δ) := by
        simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
        ring
      have him : ((1 : ℂ) - ((Real.cos (2 * Δ) : ℂ) - (Real.sin (2 * Δ) : ℂ) * I) *
          ((t * t : ℝ) : ℂ)).im = t ^ 2 * Real.sin (2 * Δ) := by
        simp only [sub_im, one_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
        ring
      rw [Complex.normSq_apply, hre, him]
      have hcs2 : Real.cos (2 * Δ) ^ 2 + Real.sin (2 * Δ) ^ 2 = 1 := Real.cos_sq_add_sin_sq (2 * Δ)
      have hcos2 : Real.cos (2 * Δ) = 1 - 2 * Real.sin Δ ^ 2 := by
        linarith [Real.cos_two_mul' Δ, Real.cos_sq_add_sin_sq Δ]
      have hsh2 : Real.sinh (2 * rg) = 2 * Real.sinh rg * c := Real.sinh_two_mul rg
      have ht_def : t = Real.sinh rg / c := Real.tanh_eq_sinh_div_cosh rg
      have hch_sh : c ^ 2 - Real.sinh rg ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq rg
      have hstep : (1 - t ^ 2 * Real.cos (2 * Δ)) * (1 - t ^ 2 * Real.cos (2 * Δ)) +
          t ^ 2 * Real.sin (2 * Δ) * (t ^ 2 * Real.sin (2 * Δ)) =
          (1 - t ^ 2) ^ 2 + 4 * t ^ 2 * Real.sin Δ ^ 2 := by
        linear_combination t ^ 4 * hcs2 - 2 * t ^ 2 * hcos2
      rw [hstep, ht_def, hsh2]
      field_simp [hc_ne]
      have hsq1 : (c ^ 2 - Real.sinh rg ^ 2) ^ 2 = 1 := by rw [hch_sh, one_pow]
      linear_combination hsq1
    have hden : c * c * ‖(1 : ℂ) - Complex.exp (I * ((x₂ - x₁ : ℝ) : ℂ)) * ((t * t : ℝ) : ℂ)‖ =
        c ^ 2 * ‖(1 : ℂ) - Complex.exp (I * ((x₂ - x₁ : ℝ) : ℂ)) * ((t * t : ℝ) : ℂ)‖ := by ring
    change 1 / (c * c * ‖(1 : ℂ) - Complex.exp (I * ((x₂ - x₁ : ℝ) : ℂ)) * ((t * t : ℝ) : ℂ)‖) = _
    rw [hden, hnorm]
  have hcoshr : Real.cosh (rTotal rg x₁ x₂) =
      Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin ((x₁ - x₂) / 2) ^ 2) :=
    (blochLambda_charpoly_and_identities rg ((x₁ - x₂) / 2)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hvac : sbKernel1 (fockStellar 0) (squeezedVacuumStellar (rTotal rg x₁ x₂) 0) =
      1 / Real.cosh (rTotal rg x₁ x₂) := by
    rw [← (squeezedVacuumStellar_phase_covariant_and_normalized 0 0 0).1,
      squeezedVacuumStellar_sbKernel1]
    simp
  exact ⟨hcf, by rw [hcf, hvac, hcoshr], by rw [hcf, hcoshr]⟩

/-- **Section II p. 2, Section III p. 3 & Section V p. 5**: Symmetry, translation invariance,
even dependence on `|x₁ - x₂|`, `2π`-periodicity, unit diagonal, and sharp range bounds
`1 / cosh(2 r_g) ≤ κ_{r_g}(x₁, x₂) ≤ 1` (attaining the minimum at `|x₁ - x₂| = π`). -/
theorem squeezingPhaseKernel1_properties (rg x₁ x₂ h : ℝ) :
    squeezingPhaseKernel1 rg x₁ x₂ = squeezingPhaseKernel1 rg x₂ x₁ ∧
    squeezingPhaseKernel1 rg (x₁ + h) (x₂ + h) = squeezingPhaseKernel1 rg x₁ x₂ ∧
    squeezingPhaseKernel1 rg x₁ x₂ = squeezingPhaseKernel1 rg |x₁ - x₂| 0 ∧
    squeezingPhaseKernel1 rg (x₁ + 2 * Real.pi) x₂ = squeezingPhaseKernel1 rg x₁ x₂ ∧
    squeezingPhaseKernel1 rg x₁ x₁ = 1 ∧
    1 / Real.cosh (2 * rg) ≤ squeezingPhaseKernel1 rg x₁ x₂ ∧
    squeezingPhaseKernel1 rg x₁ x₂ ≤ 1 ∧
    squeezingPhaseKernel1 rg Real.pi 0 = 1 / Real.cosh (2 * rg) := by
  have hcf := squeezingPhaseKernel1_closed_form_and_vacuum_readout
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hcf rg x₁ x₂).1, (hcf rg x₂ x₁).1]
    have hs : Real.sin ((x₁ - x₂) / 2) ^ 2 = Real.sin ((x₂ - x₁) / 2) ^ 2 := by
      have : (x₁ - x₂) / 2 = -((x₂ - x₁) / 2) := by ring
      rw [this, Real.sin_neg, neg_sq]
    rw [hs]
  · rw [(hcf rg (x₁ + h) (x₂ + h)).1, (hcf rg x₁ x₂).1]
    have : (x₁ + h - (x₂ + h)) / 2 = (x₁ - x₂) / 2 := by ring
    rw [this]
  · rw [(hcf rg x₁ x₂).1, (hcf rg |x₁ - x₂| 0).1]
    have hs : Real.sin ((|x₁ - x₂| - 0) / 2) ^ 2 = Real.sin ((x₁ - x₂) / 2) ^ 2 := by
      rw [sub_zero]
      rcases abs_cases (x₁ - x₂) with ⟨ha, _⟩ | ⟨ha, _⟩
      · rw [ha]
      · rw [ha, neg_div, Real.sin_neg, neg_sq]
    rw [hs]
  · rw [(hcf rg (x₁ + 2 * Real.pi) x₂).1, (hcf rg x₁ x₂).1]
    have hs : Real.sin ((x₁ + 2 * Real.pi - x₂) / 2) ^ 2 = Real.sin ((x₁ - x₂) / 2) ^ 2 := by
      have : (x₁ + 2 * Real.pi - x₂) / 2 = (x₁ - x₂) / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, neg_sq]
    rw [hs]
  · rw [(hcf rg x₁ x₁).1]; simp
  · rw [(hcf rg x₁ x₂).1]
    have hden_pos : 0 < Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin ((x₁ - x₂) / 2) ^ 2) := by
      apply Real.sqrt_pos.mpr; positivity
    have hle : Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin ((x₁ - x₂) / 2) ^ 2) ≤
        Real.cosh (2 * rg) := by
      rw [← Real.sqrt_sq (le_of_lt (Real.cosh_pos (2 * rg)))]
      apply Real.sqrt_le_sqrt
      have hsin_le : Real.sin ((x₁ - x₂) / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hcs : Real.cosh (2 * rg) ^ 2 = 1 + Real.sinh (2 * rg) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (2 * rg)]
      nlinarith [sq_nonneg (Real.sinh (2 * rg))]
    exact one_div_le_one_div_of_le hden_pos hle
  · rw [(hcf rg x₁ x₂).1]
    have hge : 1 ≤ Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin ((x₁ - x₂) / 2) ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + Real.sinh (2 * rg) ^ 2 * Real.sin ((x₁ - x₂) / 2) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Real.sinh (2 * rg) * Real.sin ((x₁ - x₂) / 2))])
    exact div_le_one_of_le₀ hge (Real.sqrt_nonneg _)
  · rw [(hcf rg Real.pi 0).1, sub_zero, Real.sin_pi_div_two, one_pow, mul_one]
    have hcs : 1 + Real.sinh (2 * rg) ^ 2 = Real.cosh (2 * rg) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (2 * rg)]
    rw [hcs, Real.sqrt_sq (le_of_lt (Real.cosh_pos (2 * rg)))]

private theorem integrable_sb_squeezedPair (rg θ₁ θ₂ : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (squeezedVacuumStellar rg θ₁ ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
        squeezedVacuumStellar rg θ₂ ((p.1 : ℂ) + (p.2 : ℂ) * I)) volume := by
  set a₁ : ℂ := Complex.exp (I * (θ₁ : ℂ)) * (Real.tanh rg : ℂ)
  set a₂ : ℂ := Complex.exp (I * (θ₂ : ℂ)) * (Real.tanh rg : ℂ)
  have hint1 := sbGaussianNormSq1_integrable_of_norm_lt_one (norm_squeezeParam_lt_one rg θ₁)
  have hint2 := sbGaussianNormSq1_integrable_of_norm_lt_one (norm_squeezeParam_lt_one rg θ₂)
  set K : ℝ := (Real.cosh rg)⁻¹ / 2
  have hdom : Integrable (fun p : ℝ × ℝ => K * (sbGaussianNormSq1 a₁ p + sbGaussianNormSq1 a₂ p))
      volume := (hint1.add hint2).const_mul K
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
  · apply Continuous.aestronglyMeasurable
    unfold squeezedVacuumStellar gaussianStellar1
    fun_prop
  · have hnorm_exp : ‖Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))‖ =
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := by
      rw [Complex.norm_exp]
      congr 1
      simp only [neg_re, add_re, sq, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    have hnorm_sq : ∀ θ : ℝ,
        ‖squeezedVacuumStellar rg θ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 =
          (Real.cosh rg)⁻¹ *
            ‖Complex.exp (-(Complex.exp (I * (θ : ℂ)) * (Real.tanh rg : ℂ)) / 2 *
              ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)‖ ^ 2 := by
      intro θ
      unfold squeezedVacuumStellar gaussianStellar1
      simp only [zero_mul, add_zero]
      rw [Complex.exp_add, norm_mul, mul_pow]
      have hc : ‖Complex.exp (-((Real.log (Real.cosh rg) : ℝ) : ℂ) / 2)‖ ^ 2 =
          (Real.cosh rg)⁻¹ := by
        rw [Complex.norm_exp]
        have hre : (-((Real.log (Real.cosh rg) : ℝ) : ℂ) / 2).re = -Real.log (Real.cosh rg) / 2 := by
          simp
        rw [hre, ← Real.exp_nat_mul]
        have h2 : (2 : ℕ) * (-Real.log (Real.cosh rg) / 2) = -Real.log (Real.cosh rg) := by
          push_cast; ring
        rw [h2, Real.exp_neg, Real.exp_log (Real.cosh_pos rg)]
      rw [hc, mul_comm]
    rw [norm_mul, norm_mul, Complex.norm_conj, hnorm_exp]
    set u := ‖squeezedVacuumStellar rg θ₁ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
    set v := ‖squeezedVacuumStellar rg θ₂ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
    have hamgm : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
    have hsb1 : Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
        ‖Complex.exp (-a₁ / 2 * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)‖ ^ 2 = sbGaussianNormSq1 a₁ p := by
      unfold sbGaussianNormSq1; ring
    have hsb2 : Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
        ‖Complex.exp (-a₂ / 2 * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ 2)‖ ^ 2 = sbGaussianNormSq1 a₂ p := by
      unfold sbGaussianNormSq1; ring
    calc Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * u * v
        = Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (u * v) := by ring
      _ ≤ Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * ((u ^ 2 + v ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left hamgm (le_of_lt (Real.exp_pos _))
      _ = K * (sbGaussianNormSq1 a₁ p + sbGaussianNormSq1 a₂ p) := by
          rw [hnorm_sq θ₁, hnorm_sq θ₂]
          simp only [K]
          linear_combination ((Real.cosh rg)⁻¹ / 2) * hsb1 + ((Real.cosh rg)⁻¹ / 2) * hsb2

private theorem squeezingPhaseKernel1_gram_posSemidef {N : ℕ} (rg : ℝ) (xs : Fin N → ℝ) :
    (Matrix.of fun i j : Fin N => (squeezingPhaseKernel1 rg (xs i) (xs j) : ℂ)).PosSemidef := by
  set F : Fin N → ℂ → ℂ := fun i => squeezedVacuumStellar rg (xs i)
  set G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => sbInner1 (F i) (F j)
  have hG_herm : G.IsHermitian := by
    ext i j
    simp only [G, Matrix.conjTranspose_apply, Matrix.of_apply, sbInner1, star_def, map_mul,
      map_div₀, map_one, Complex.conj_ofReal]
    congr 1
    dsimp only [F]
    change Complex.conjCLE.toContinuousLinearMap
        (∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (squeezedVacuumStellar rg (xs j) ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
            squeezedVacuumStellar rg (xs i) ((p.1 : ℂ) + (p.2 : ℂ) * I)) = _
    rw [← ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
      (integrable_sb_squeezedPair rg (xs j) (xs i))]
    congr 1; funext p
    simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, Complex.conj_conj]
    have hexp : (starRingEnd ℂ) (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2))) =
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) := by
      rw [← Complex.exp_conj]
      simp [Complex.conj_ofReal]
    rw [hexp]; ring
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hG_herm, fun v => ?_⟩
    have hint : ∀ i j : Fin N, Integrable (fun p : ℝ × ℝ =>
        star (v i) * v j *
          (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (F i ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
            F j ((p.1 : ℂ) + (p.2 : ℂ) * I))) volume := fun i j =>
      (integrable_sb_squeezedPair rg (xs i) (xs j)).const_mul _
    have hquad : star v ⬝ᵥ G.mulVec v =
        (((1 / Real.pi) * ∫ p : ℝ × ℝ,
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : star v ⬝ᵥ G.mulVec v =
          (1 / (Real.pi : ℂ)) *
            ∑ i : Fin N, ∑ j : Fin N,
              ∫ p : ℝ × ℝ,
                star (v i) * v j *
                  (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                    starRingEnd ℂ (F i ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                    F j ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
        simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, sbInner1, Pi.star_apply,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [MeasureTheory.integral_const_mul]
        ring
      rw [h1]
      have hsum_int :
          ∑ i : Fin N, ∑ j : Fin N,
            ∫ p : ℝ × ℝ,
              star (v i) * v j *
                (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                  starRingEnd ℂ (F i ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                  F j ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
          ∫ p : ℝ × ℝ,
            ∑ i : Fin N, ∑ j : Fin N,
              star (v i) * v j *
                (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                  starRingEnd ℂ (F i ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                  F j ((p.1 : ℂ) + (p.2 : ℂ) * I)) := by
        simp_rw [← MeasureTheory.integral_finsetSum _ (fun j _ => hint _ j)]
        rw [← MeasureTheory.integral_finsetSum _ (fun i _ =>
          MeasureTheory.integrable_finsetSum _ (fun j _ => hint i j))]
      rw [hsum_int]
      have hpw : ∀ p : ℝ × ℝ,
          ∑ i : Fin N, ∑ j : Fin N,
            star (v i) * v j *
              (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                starRingEnd ℂ (F i ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                F j ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
          ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
        intro p
        set S : ℂ := ∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)
        have hS : starRingEnd ℂ S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj']
          push_cast; rfl
        have hsum_eq :
            ∑ i : Fin N, ∑ j : Fin N,
              star (v i) * v j *
                (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                  starRingEnd ℂ (F i ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                  F j ((p.1 : ℂ) + (p.2 : ℂ) * I)) =
            Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) * (starRingEnd ℂ S * S) := by
          simp only [S, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, star_def]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hsum_eq, hS]
        have hexp : Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) =
            ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; push_cast; rfl
        rw [hexp, ← Complex.ofReal_mul]
      simp_rw [hpw]
      have hint_real : Integrable (fun p : ℝ × ℝ =>
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) volume := by
        have hint_c : Integrable (fun p : ℝ × ℝ =>
            ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
              ‖∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) volume := by
          have h0 : Integrable (fun p : ℝ × ℝ =>
              ∑ i : Fin N, ∑ j : Fin N,
                star (v i) * v j *
                  (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                    starRingEnd ℂ (F i ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                    F j ((p.1 : ℂ) + (p.2 : ℂ) * I))) volume :=
            MeasureTheory.integrable_finsetSum Finset.univ (fun i _ =>
              MeasureTheory.integrable_finsetSum Finset.univ (fun j _ => hint i j))
          exact h0.congr (Filter.Eventually.of_forall hpw)
        simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
          Complex.reCLM.integrable_comp hint_c
      have hlift : (∫ p : ℝ × ℝ,
          ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) =
          ((∫ p : ℝ × ℝ,
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
              ‖∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
        simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hint_real
      rw [hlift]
      push_cast
      rfl
    rw [hquad]
    have hnonneg : 0 ≤ (1 / Real.pi) * ∫ p : ℝ × ℝ,
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
          ‖∑ j : Fin N, v j * F j ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 :=
      mul_nonneg (one_div_nonneg.mpr (le_of_lt Real.pi_pos))
        (MeasureTheory.integral_nonneg fun p => by positivity)
    exact Complex.le_def.mpr ⟨by simpa using hnonneg, by simp⟩
  have hGconj_psd : (G.map (starRingEnd ℂ)).PosSemidef := by
    have hT : Gᵀ.PosSemidef := hG_psd.transpose
    have heq : G.map (starRingEnd ℂ) = Gᵀ := by
      ext i j
      have h := congr_fun (congr_fun hG_herm j) i
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_def] using h
    rw [heq]; exact hT
  have hK_eq : (Matrix.of fun i j : Fin N => (squeezingPhaseKernel1 rg (xs i) (xs j) : ℂ)) =
      G.hadamard (G.map (starRingEnd ℂ)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.hadamard_apply, Matrix.map_apply, G, squeezingPhaseKernel1,
      sbKernel1]
    rw [Complex.mul_conj']
    push_cast; rfl
  rw [hK_eq]
  exact hG_psd.hadamard hGconj_psd

/-- **Section II Eq. (3) & Section VI**: Multi-mode tensor-product squeezing-phase kernel
factorizes exactly across modes (with explicit 2-mode specialization Eq. (3)) and produces a
positive semidefinite Gram matrix for any finite dataset. -/
theorem squeezingPhaseKernelMulti_product_and_posSemidef
    (m : ℕ) (rg : ℝ) (x y : Fin m → ℝ) :
    squeezingPhaseKernelMulti m rg x y = ∏ k : Fin m, squeezingPhaseKernel1 rg (x k) (y k) ∧
    (∀ (u v : Fin 2 → ℝ),
      squeezingPhaseKernelMulti 2 rg u v =
        squeezingPhaseKernel1 rg (u 0) (v 0) * squeezingPhaseKernel1 rg (u 1) (v 1)) ∧
    (∀ {N : ℕ} (xs : Fin N → Fin m → ℝ),
      (Matrix.of fun i j : Fin N =>
        (squeezingPhaseKernelMulti m rg (xs i) (xs j) : ℂ)).PosSemidef) := by
  have hfac : ∀ (k : ℕ) (a b : Fin k → ℝ),
      squeezingPhaseKernelMulti k rg a b = ∏ l : Fin k, squeezingPhaseKernel1 rg (a l) (b l) := by
    intro k a b
    unfold squeezingPhaseKernelMulti squeezingPhaseKernel1
    exact sbKernel_productMode_eq_prod k _ _
  refine ⟨hfac m x y, ?_, ?_⟩
  · intro u v
    rw [hfac 2 u v, Fin.prod_univ_two]
  · intro N xs
    have hmat : ∀ (S : Finset (Fin m)),
        (Matrix.of fun i j : Fin N =>
          ∏ l ∈ S, (squeezingPhaseKernel1 rg (xs i l) (xs j l) : ℂ)).PosSemidef := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have hones : (Matrix.of fun (_ _ : Fin N) => (1 : ℂ)) =
            Matrix.vecMulVec (fun _ : Fin N => (1 : ℂ)) (star (fun _ : Fin N => (1 : ℂ))) := by
          ext i j; simp [Matrix.vecMulVec_apply]
        simp only [Finset.prod_empty]
        rw [hones]
        exact Matrix.posSemidef_vecMulVec_self_star _
      | insert a s ha ih =>
        have hsplit : (Matrix.of fun i j : Fin N =>
            ∏ l ∈ insert a s, (squeezingPhaseKernel1 rg (xs i l) (xs j l) : ℂ)) =
          (Matrix.of fun i j : Fin N => (squeezingPhaseKernel1 rg (xs i a) (xs j a) : ℂ)).hadamard
            (Matrix.of fun i j : Fin N =>
              ∏ l ∈ s, (squeezingPhaseKernel1 rg (xs i l) (xs j l) : ℂ)) := by
          ext i j
          simp [Matrix.hadamard_apply, Finset.prod_insert ha]
        rw [hsplit]
        exact (squeezingPhaseKernel1_gram_posSemidef rg (fun i => xs i a)).hadamard ih
    have heq : (Matrix.of fun i j : Fin N => (squeezingPhaseKernelMulti m rg (xs i) (xs j) : ℂ)) =
        (Matrix.of fun i j : Fin N =>
          ∏ l ∈ Finset.univ, (squeezingPhaseKernel1 rg (xs i l) (xs j l) : ℂ)) := by
      ext i j
      simp [hfac m (xs i) (xs j)]
    rw [heq]
    exact hmat Finset.univ

/-! ### Part 3: Measurement-Induced Squeezing Gate, Post-Processing & High-Ancilla-Squeezing Limit -/

/-- Variable beam-splitter `2 × 2` mode mixing matrix `B(T) = [[√(1-T), √T], [√T, -√(1-T)]]`
(Appendix B Eqs. (B1)–(B4)). -/
noncomputable def beamSplitterMat (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.sqrt (1 - T), Real.sqrt T; Real.sqrt T, -Real.sqrt (1 - T)]

/-- Beam-splitter output quadratures `(q₁, p₁, q₂, p₂)` (Appendix B Eqs. (B1)–(B4)). -/
noncomputable def bsQ1 (T qin qa : ℝ) : ℝ := Real.sqrt (1 - T) * qin + Real.sqrt T * qa
noncomputable def bsP1 (T pin pa : ℝ) : ℝ := Real.sqrt (1 - T) * pin + Real.sqrt T * pa
noncomputable def bsQ2 (T qin qa : ℝ) : ℝ := Real.sqrt T * qin - Real.sqrt (1 - T) * qa
noncomputable def bsP2 (T pin pa : ℝ) : ℝ := Real.sqrt T * pin - Real.sqrt (1 - T) * pa

/-- Rotated homodyne quadrature `q_{i, ϕ} = q_i cos ϕ + p_i sin ϕ` (Appendix B Eq. (B5)). -/
noncomputable def rotQuadQ (ϕ q p : ℝ) : ℝ := q * Real.cos ϕ + p * Real.sin ϕ

/-- Feedforward gain `g = √((1 - T) / T)` (Section III p. 3, Appendix B p. 8). -/
noncomputable def ffGain (T : ℝ) : ℝ := Real.sqrt ((1 - T) / T)

/-- Gate output quadratures `q_out = q_2`, `p_out = p_2 + g p_1` (Appendix B Eq. (B6)). -/
noncomputable def outQ (T qin qa : ℝ) : ℝ := bsQ2 T qin qa
noncomputable def outP (T pin pa : ℝ) : ℝ := bsP2 T pin pa + ffGain T * bsP1 T pin pa

/-- Rotated gate output quadrature `q_{out, ϕ} = q_out cos ϕ + p_out sin ϕ`
(Section III Eq. (7), Appendix B Eqs. (B8)–(B9)). -/
noncomputable def outQuadPhi (T ϕ qin pin qa pa : ℝ) : ℝ :=
  rotQuadQ ϕ (outQ T qin qa) (outP T pin pa)

/-- Ancilla noise quadrature variance `(1 - e^{-2 r_total}) e^{-2 r_a} cos^2 ϕ` in Eq. (7)
under the paper's vacuum-unit convention `⟨q_a^2⟩ = e^{-2 r_a}` (Section III p. 3). -/
noncomputable def ancillaNoiseVar (rTot ra ϕ : ℝ) : ℝ :=
  (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra) * Real.cos ϕ ^ 2

/-- Vacuum fidelity `2 / √((V_q + 1)(V_p + 1))` of a centered single-mode Gaussian state with
diagonal quadrature variances `(V_q, V_p)` in vacuum-unit normalization `V_0 = (1, 1)`. -/
noncomputable def gaussianDiagVacuumFidelity (Vq Vp : ℝ) : ℝ :=
  2 / Real.sqrt ((Vq + 1) * (Vp + 1))

/-- **Appendix B Eqs. (B1)–(B4)**: For transmissivity `T ∈ [0, 1]`, the variable beam-splitter
matrix `B(T)` is symmetric orthogonal (`B(T)ᵀ = B(T)` and `B(T) B(T)ᵀ = 1`), preserving canonical
commutation relations between modes 1 and 2. -/
theorem beamSplitter_orthogonal_and_symplectic {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) :
    (beamSplitterMat T)ᵀ = beamSplitterMat T ∧
    beamSplitterMat T * (beamSplitterMat T)ᵀ = 1 := by
  have h1T : 0 ≤ 1 - T := by linarith
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [beamSplitterMat]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [beamSplitterMat, Matrix.mul_apply, Fin.sum_univ_two]
    · rw [Real.mul_self_sqrt h1T, Real.mul_self_sqrt hT0]; ring
    · ring
    · ring
    · rw [Real.mul_self_sqrt hT0, Real.mul_self_sqrt h1T]; ring

/-- **Appendix B Eqs. (B6)–(B7)**: For transmissivity `0 < T ≤ 1` and feedforward gain
`g = √((1 - T) / T)`, the measurement-induced squeezing gate identically cancels the antisqueezed
ancilla quadrature `p_a`, yielding `q_out = √T q_in - √(1 - T) q_a` and `p_out = (1 / √T) p_in`. -/
theorem feedforward_cancels_antisqueezed_ancilla
    {T : ℝ} (hT0 : 0 < T) (hT1 : T ≤ 1) (qin pin qa pa : ℝ) :
    outQ T qin qa = Real.sqrt T * qin - Real.sqrt (1 - T) * qa ∧
    outP T pin pa = (1 / Real.sqrt T) * pin := by
  refine ⟨rfl, ?_⟩
  unfold outP bsP2 bsP1 ffGain
  have h1T : 0 ≤ 1 - T := by linarith
  have hsqT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hsqT_ne : Real.sqrt T ≠ 0 := ne_of_gt hsqT_pos
  have hg : Real.sqrt ((1 - T) / T) = Real.sqrt (1 - T) / Real.sqrt T :=
    Real.sqrt_div h1T T
  rw [hg]
  have hsqT : Real.sqrt T ^ 2 = T := Real.sq_sqrt (le_of_lt hT0)
  have hsq1T : Real.sqrt (1 - T) ^ 2 = 1 - T := Real.sq_sqrt h1T
  field_simp [hsqT_ne]
  linear_combination pin * (hsqT + hsq1T)

/-- **Section III Eq. (7) & Appendix B Eqs. (B8)–(B9)**: Setting `T = exp(-2 r_total)` for
`r_total ≥ 0` yields:
1. `0 < T ≤ 1`;
2. Exact rotated output quadrature (Eq. (7) / Eq. (B8)):
   `q_{out, ϕ} = e^{-r_total} q_in cos ϕ + e^{r_total} p_in sin ϕ - √(1 - e^{-2 r_total}) q_a cos ϕ`;
3. Exact numerical post-processing equivalence (Eq. (B9)):
   `q_{out, ϕ} = q_{2, ϕ} + g sin ϕ · p_1`. -/
theorem measurementInducedSqueezing_eq7_and_postprocessing
    {rTot : ℝ} (hr : 0 ≤ rTot) (ϕ qin pin qa pa : ℝ) :
    let T := Real.exp (-2 * rTot)
    0 < T ∧ T ≤ 1 ∧
    outQuadPhi T ϕ qin pin qa pa =
      Real.exp (-rTot) * qin * Real.cos ϕ +
      Real.exp rTot * pin * Real.sin ϕ -
      Real.sqrt (1 - Real.exp (-2 * rTot)) * qa * Real.cos ϕ ∧
    outQuadPhi T ϕ qin pin qa pa =
      rotQuadQ ϕ (bsQ2 T qin qa) (bsP2 T pin pa) + ffGain T * Real.sin ϕ * bsP1 T pin pa := by
  intro T
  have hT0 : 0 < T := Real.exp_pos _
  have hT1 : T ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsqT : Real.sqrt T = Real.exp (-rTot) := by
    have h : T = (Real.exp (-rTot)) ^ 2 := by
      simp only [T, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [h, Real.sqrt_sq (le_of_lt (Real.exp_pos _))]
  have hinv_sqT : 1 / Real.sqrt T = Real.exp rTot := by
    rw [hsqT, Real.exp_neg, one_div, inv_inv]
  have hff := feedforward_cancels_antisqueezed_ancilla hT0 hT1 qin pin qa pa
  refine ⟨hT0, hT1, ?_, ?_⟩
  · unfold outQuadPhi rotQuadQ
    rw [hff.1, hff.2, hinv_sqT, hsqT]
    ring
  · unfold outQuadPhi rotQuadQ outQ outP
    ring

/-- **Section III p. 3 & Appendix B Eq. (B7)**: High-ancilla-squeezing asymptotic limit and
separation from finite-ancilla imperfections:
1. Ancilla noise variance `(1 - e^{-2 r_total}) e^{-2 r_a} cos^2 ϕ` is non-negative and tends to
   `0` as `r_a → +∞`;
2. The ideal Gaussian vacuum fidelity of `Ŝ(r_total, 0)|0⟩` equals `1 / cosh(r_total) = κ_{r_g}(x₁, x₂)`;
3. For any finite ancilla squeezing `r_a ∈ ℝ`, the measurement-induced output state has diagonal
   quadrature variances `(e^{-2 r_total} + (1 - e^{-2 r_total}) e^{-2 r_a}, e^{2 r_total})`, whose
   vacuum fidelity converges to `squeezingPhaseKernel1 rg x₁ x₂` as `r_a → +∞`, while remaining
   strictly below the ideal kernel whenever `r_total > 0` (isolating finite-squeezing imperfections
   from the ideal model). -/
theorem ancillaNoiseVariance_tendsto_zero_and_vacuumFidelity
    (rg x₁ x₂ ϕ : ℝ) :
    let rTot := rTotal rg x₁ x₂
    (∀ ra : ℝ, 0 ≤ ancillaNoiseVar rTot ra ϕ) ∧
    Tendsto (fun ra : ℝ => ancillaNoiseVar rTot ra ϕ) atTop (nhds 0) ∧
    gaussianDiagVacuumFidelity (Real.exp (-2 * rTot)) (Real.exp (2 * rTot)) =
      squeezingPhaseKernel1 rg x₁ x₂ ∧
    Tendsto (fun ra : ℝ =>
        gaussianDiagVacuumFidelity
          (Real.exp (-2 * rTot) + (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra))
          (Real.exp (2 * rTot)))
      atTop (nhds (squeezingPhaseKernel1 rg x₁ x₂)) ∧
    (0 < rTot → ∀ ra : ℝ,
      gaussianDiagVacuumFidelity
        (Real.exp (-2 * rTot) + (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra))
        (Real.exp (2 * rTot)) < squeezingPhaseKernel1 rg x₁ x₂) := by
  intro rTot
  have hr_nonneg : 0 ≤ rTot :=
    (blochLambda_charpoly_and_identities rg ((x₁ - x₂) / 2)).2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1mT_nonneg : 0 ≤ 1 - Real.exp (-2 * rTot) := by
    have : Real.exp (-2 * rTot) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hexp_tendsto : Tendsto (fun ra : ℝ => Real.exp (-2 * ra)) atTop (nhds 0) := by
    have hmul : Tendsto (fun ra : ℝ => (-2 : ℝ) * ra) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul
  have hideal : gaussianDiagVacuumFidelity (Real.exp (-2 * rTot)) (Real.exp (2 * rTot)) =
      squeezingPhaseKernel1 rg x₁ x₂ := by
    rw [(squeezingPhaseKernel1_closed_form_and_vacuum_readout rg x₁ x₂).2.2]
    unfold gaussianDiagVacuumFidelity
    have hprod_eq : (Real.exp (-2 * rTot) + 1) * (Real.exp (2 * rTot) + 1) =
        (2 * Real.cosh rTot) ^ 2 := by
      have h1 : Real.exp (-2 * rTot) * Real.exp (2 * rTot) = 1 := by
        rw [← Real.exp_add]; simp
      have h2 : Real.exp (2 * rTot) = Real.exp rTot ^ 2 := by
        rw [← Real.exp_nat_mul]; simp
      have h3 : Real.exp (-2 * rTot) = Real.exp (-rTot) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h4 : Real.exp rTot * Real.exp (-rTot) = 1 := by
        rw [← Real.exp_add]; simp
      rw [Real.cosh_eq]
      calc (Real.exp (-2 * rTot) + 1) * (Real.exp (2 * rTot) + 1)
          = Real.exp (-2 * rTot) * Real.exp (2 * rTot) +
              Real.exp (-2 * rTot) + Real.exp (2 * rTot) + 1 := by ring
        _ = 1 + Real.exp (-rTot) ^ 2 + Real.exp rTot ^ 2 + 1 := by rw [h1, h2, h3]
        _ = (Real.exp rTot + Real.exp (-rTot)) ^ 2 := by linear_combination -2 * h4
        _ = (2 * ((Real.exp rTot + Real.exp (-rTot)) / 2)) ^ 2 := by ring
    rw [hprod_eq, Real.sqrt_sq (by linarith [Real.cosh_pos rTot])]
    change 2 / (2 * Real.cosh rTot) = 1 / Real.cosh rTot
    field_simp [ne_of_gt (Real.cosh_pos rTot)]
  refine ⟨?_, ?_, hideal, ?_, ?_⟩
  · intro ra
    unfold ancillaNoiseVar
    positivity
  · have h := (hexp_tendsto.const_mul (1 - Real.exp (-2 * rTot))).mul_const (Real.cos ϕ ^ 2)
    simpa [ancillaNoiseVar, mul_zero, zero_mul] using h
  · rw [← hideal]
    unfold gaussianDiagVacuumFidelity
    have harg : Tendsto (fun ra : ℝ =>
        (Real.exp (-2 * rTot) + (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra) + 1) *
          (Real.exp (2 * rTot) + 1))
        atTop (nhds ((Real.exp (-2 * rTot) + 1) * (Real.exp (2 * rTot) + 1))) := by
      have h1 := ((hexp_tendsto.const_mul (1 - Real.exp (-2 * rTot))).const_add
        (Real.exp (-2 * rTot))).add_const 1
      have h2 := h1.mul_const (Real.exp (2 * rTot) + 1)
      simpa using h2
    have hsqrt_t : Tendsto (fun ra : ℝ =>
        Real.sqrt ((Real.exp (-2 * rTot) + (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra) + 1) *
          (Real.exp (2 * rTot) + 1)))
        atTop (nhds (Real.sqrt ((Real.exp (-2 * rTot) + 1) * (Real.exp (2 * rTot) + 1)))) :=
      (Real.continuous_sqrt.tendsto _).comp harg
    have hne : Real.sqrt ((Real.exp (-2 * rTot) + 1) * (Real.exp (2 * rTot) + 1)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by positivity))
    exact tendsto_const_nhds.div hsqrt_t hne
  · intro hr_pos ra
    rw [← hideal]
    unfold gaussianDiagVacuumFidelity
    have h1mT_pos : 0 < 1 - Real.exp (-2 * rTot) := by
      have : Real.exp (-2 * rTot) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hlt_in : (Real.exp (-2 * rTot) + 1) * (Real.exp (2 * rTot) + 1) <
        (Real.exp (-2 * rTot) + (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra) + 1) *
          (Real.exp (2 * rTot) + 1) := by
      apply mul_lt_mul_of_pos_right _ (by positivity)
      have : 0 < (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra) :=
        mul_pos h1mT_pos (Real.exp_pos _)
      linarith
    have hsqrt_lt : Real.sqrt ((Real.exp (-2 * rTot) + 1) * (Real.exp (2 * rTot) + 1)) <
        Real.sqrt ((Real.exp (-2 * rTot) + (1 - Real.exp (-2 * rTot)) * Real.exp (-2 * ra) + 1) *
          (Real.exp (2 * rTot) + 1)) :=
      Real.sqrt_lt_sqrt (by positivity) hlt_in
    exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt

end

end QatlibQuantumMachineLearning.Papers.PhotonicCVQK24
