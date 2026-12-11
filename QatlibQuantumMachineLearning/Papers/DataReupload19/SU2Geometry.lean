module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic

/-!
# Single-qubit SU(2) geometry, Bloch-sphere labels, and single-upload limitation

Formalizes Section 2 and Section 3.2 (Eqs. 7–9, 12–16, 29) of
Pérez-Salinas, Cervera-Lierta, Gil-Fuster, and Latorre (arXiv:1907.02085v3):
- Pauli matrices and single-qubit Euler rotation gates `su2Euler` (Eq. 29) and
  `su2EulerExp` (half-angle exponential product matching Eqs. 13–16);
- Unitarity, determinant 1, and exact single-axis Pauli expansion (Eqs. 13–16);
- Explicit witness of the factor-of-2 discrepancy in Eq. (12) relative to Eqs. (14)–(16);
- Pure-state fidelity, Bloch-vector inner-product identity, 4-class tetrahedral and
  6-class octahedral maximally orthogonal label states (Fig. 3), and cost functionals
  `fidelityCost` (Eq. 7) and `weightedFidelityCost` (Eq. 9);
- Rigorous no-go theorem for single-upload without re-uploading on the Bloch sphere
  (antipodal XOR pairs cannot be separated by any single-qubit unitary and threshold).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.DataReupload19

open scoped Matrix ComplexConjugate

/-! ## Pauli matrices and elementary SU(2) rotations -/

/-- Pauli-X matrix `σ_x`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli-Y matrix `σ_y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli-Z matrix `σ_z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Elementary `X`-rotation `R_x(θ) = exp(-i (θ/2) σ_x) = cos(θ/2) I - i sin(θ/2) σ_x`. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.I * (Real.sin (θ / 2) : ℂ);
     -Complex.I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Elementary `Y`-rotation `R_y(θ) = exp(-i (θ/2) σ_y)`. -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Elementary `Z`-rotation `R_z^+(θ) = exp(i (θ/2) σ_z)` matching Eq. (29). -/
noncomputable def rotZPlus (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)), 0;
     0, Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))]

/-- Elementary `Z`-rotation `R_z(θ) = exp(-i (θ/2) σ_z)`. -/
noncomputable def rotZ (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)), 0;
     0, Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]

/-- General SU(2) Euler-angle gate `U(φ₁, φ₂, φ₃)` as written in Eq. (29) of arXiv:1907.02085v3. -/
noncomputable def su2Euler (φ₁ φ₂ φ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (φ₁ / 2) : ℂ) * Complex.exp (Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ)),
     -(Real.sin (φ₁ / 2) : ℂ) * Complex.exp (-Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ));
     (Real.sin (φ₁ / 2) : ℂ) * Complex.exp (Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ)),
     (Real.cos (φ₁ / 2) : ℂ) * Complex.exp (-Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ))]

/-- Positive-exponent half-angle Euler gate `exp(i (φ₂/2) σ_z) exp(i (φ₁/2) σ_y) exp(i (φ₃/2) σ_z)`
corresponding to Eqs. (13)–(16) of arXiv:1907.02085v3. -/
noncomputable def su2EulerExp (φ₁ φ₂ φ₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotZPlus φ₂ * rotY (-φ₁) * rotZPlus φ₃

private lemma star_exp_i_ofReal (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I]

private lemma star_exp_neg_i_ofReal (t : ℝ) :
    star (Complex.exp (-Complex.I * (t : ℂ))) = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I]

private lemma exp_i_mul_star (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) * star (Complex.exp (Complex.I * (t : ℂ))) = 1 := by
  rw [star_exp_i_ofReal, ← Complex.exp_add]
  simp

private lemma exp_neg_i_mul_star (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) * star (Complex.exp (-Complex.I * (t : ℂ))) = 1 := by
  rw [star_exp_neg_i_ofReal, ← Complex.exp_add]
  simp

/-- `rotX θ` is unitary for every real angle `θ`. -/
theorem rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotX, Matrix.mul_apply,
      Matrix.star_eq_conjTranspose, Fin.sum_univ_two]
  · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- `rotY θ` is unitary for every real angle `θ`. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotY, Matrix.mul_apply,
      Matrix.star_eq_conjTranspose, Fin.sum_univ_two]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-- `rotZ θ` is unitary for every real angle `θ`. -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_div, rotZ, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

/-- `rotZPlus θ` is unitary for every real angle `θ`. -/
theorem rotZPlus_mem_unitaryGroup (θ : ℝ) : rotZPlus θ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_div, rotZPlus, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]

/-- Group homomorphism law `rotX a * rotX b = rotX (a + b)`. -/
theorem rotX_mul (a b : ℝ) : rotX a * rotX b = rotX (a + b) := by
  have hc : (Real.cos ((a + b) / 2) : ℂ) =
      (Real.cos (a / 2) : ℂ) * (Real.cos (b / 2) : ℂ) -
      (Real.sin (a / 2) : ℂ) * (Real.sin (b / 2) : ℂ) := by
    rw [add_div, Real.cos_add]; push_cast; rfl
  have hs : (Real.sin ((a + b) / 2) : ℂ) =
      (Real.sin (a / 2) : ℂ) * (Real.cos (b / 2) : ℂ) +
      (Real.cos (a / 2) : ℂ) * (Real.sin (b / 2) : ℂ) := by
    rw [add_div, Real.sin_add]; push_cast; rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotX, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hc]; linear_combination (Real.sin (a / 2) : ℂ) * (Real.sin (b / 2) : ℂ) * Complex.I_sq
  · rw [hs]; ring
  · rw [hs]; ring
  · rw [hc]; linear_combination (Real.sin (a / 2) : ℂ) * (Real.sin (b / 2) : ℂ) * Complex.I_sq

/-- Group homomorphism law `rotZ a * rotZ b = rotZ (a + b)`. -/
theorem rotZ_mul (a b : ℝ) : rotZ a * rotZ b = rotZ (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · congr 1; ring
  · congr 1; ring

/-- `rotX 0 = 1`. -/
theorem rotX_zero : rotX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX]

/-- `rotZ 0 = 1`. -/
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

/-- Eq. (29) factors as `rotZPlus φ₃ * rotY φ₁ * rotZPlus φ₂`. -/
theorem su2Euler_eq_prod (φ₁ φ₂ φ₃ : ℝ) :
    su2Euler φ₁ φ₂ φ₃ = rotZPlus φ₃ * rotY φ₁ * rotZPlus φ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Euler, rotZPlus, rotY,
      Matrix.mul_apply, Fin.sum_univ_two]
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm (Complex.exp _)]; congr 2; ring
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm (Complex.exp _)]; congr 2; ring
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm (Complex.exp _)]; congr 2; ring
  · rw [mul_right_comm, ← Complex.exp_add, mul_comm (Complex.exp _)]; congr 2; ring

/-- Every `su2Euler φ₁ φ₂ φ₃` is unitary (`∈ U(2)`). -/
theorem su2Euler_mem_unitaryGroup (φ₁ φ₂ φ₃ : ℝ) :
    su2Euler φ₁ φ₂ φ₃ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [su2Euler_eq_prod]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (rotZPlus_mem_unitaryGroup φ₃)
    (rotY_mem_unitaryGroup φ₁)) (rotZPlus_mem_unitaryGroup φ₂)

/-- Every `su2Euler φ₁ φ₂ φ₃` has determinant 1 (`∈ SU(2)`). -/
theorem su2Euler_det_eq_one (φ₁ φ₂ φ₃ : ℝ) :
    (su2Euler φ₁ φ₂ φ₃).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [su2Euler, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : Complex.exp (Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h2 : Complex.exp (-Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have htrig : (Real.cos (φ₁ / 2) : ℂ) ^ 2 + (Real.sin (φ₁ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ₁ / 2)
  calc
    (Real.cos (φ₁ / 2) : ℂ) * Complex.exp (Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ)) *
        ((Real.cos (φ₁ / 2) : ℂ) * Complex.exp (-Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ))) -
      -(Real.sin (φ₁ / 2) : ℂ) * Complex.exp (-Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ)) *
        ((Real.sin (φ₁ / 2) : ℂ) * Complex.exp (Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ)))
      = (Real.cos (φ₁ / 2) : ℂ) ^ 2 * (Complex.exp (Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ))) +
        (Real.sin (φ₁ / 2) : ℂ) ^ 2 * (Complex.exp (-Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ))) := by ring
    _ = 1 := by rw [h1, h2, mul_one, mul_one, htrig]

private lemma exp_i_ofReal_eq (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

private lemma exp_neg_i_ofReal_eq (t : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ)) = (Real.cos t : ℂ) - Complex.I * (Real.sin t : ℂ) := by
  have : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- Equations (13)–(16): exact Pauli expansion of `su2EulerExp φ₁ φ₂ φ₃`, showing
the scalar part `cos((φ₂+φ₃)/2) cos(φ₁/2)` and Pauli coefficients
`sin((φ₂-φ₃)/2) sin(φ₁/2)`, `cos((φ₂-φ₃)/2) sin(φ₁/2)`, `sin((φ₂+φ₃)/2) cos(φ₁/2)`. -/
theorem su2EulerExp_pauli_expansion (φ₁ φ₂ φ₃ : ℝ) :
    su2EulerExp φ₁ φ₂ φ₃ =
      ((Real.cos ((φ₂ + φ₃) / 2) * Real.cos (φ₁ / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      Complex.I • (
        ((Real.sin ((φ₂ - φ₃) / 2) * Real.sin (φ₁ / 2) : ℝ) : ℂ) • pauliX +
        ((Real.cos ((φ₂ - φ₃) / 2) * Real.sin (φ₁ / 2) : ℝ) : ℂ) • pauliY +
        ((Real.sin ((φ₂ + φ₃) / 2) * Real.cos (φ₁ / 2) : ℝ) : ℂ) • pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2EulerExp, rotZPlus, rotY, pauliX, pauliY,
      pauliZ, Matrix.mul_apply, Fin.sum_univ_two, neg_div, Real.cos_neg, Real.sin_neg]
  · rw [mul_right_comm, ← Complex.exp_add]
    have harg : Complex.I * (φ₂ / 2 : ℂ) + Complex.I * (φ₃ / 2 : ℂ) =
        Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, exp_i_ofReal_eq]; ring
  · rw [mul_right_comm, ← Complex.exp_add]
    have harg : Complex.I * (φ₂ / 2 : ℂ) + -(Complex.I * (φ₃ / 2 : ℂ)) =
        Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, exp_i_ofReal_eq]
    linear_combination (Real.cos ((φ₂ - φ₃) / 2) : ℂ) * (Real.sin (φ₁ / 2) : ℂ) * Complex.I_sq
  · rw [mul_right_comm, ← Complex.exp_add]
    have harg : -(Complex.I * (φ₂ / 2 : ℂ)) + Complex.I * (φ₃ / 2 : ℂ) =
        -Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, exp_neg_i_ofReal_eq]
    linear_combination -(Real.cos ((φ₂ - φ₃) / 2) : ℂ) * (Real.sin (φ₁ / 2) : ℂ) * Complex.I_sq
  · rw [mul_right_comm, ← Complex.exp_add]
    have harg : -(Complex.I * (φ₂ / 2 : ℂ)) + -(Complex.I * (φ₃ / 2 : ℂ)) =
        -Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, exp_neg_i_ofReal_eq]; ring

/-- Erratum witness for Eq. (12) of arXiv:1907.02085v3: at `(φ₁, φ₂, φ₃) = (π, 0, 0)`,
the unhalved product `exp(i φ₁ σ_y) = cos(π) I + i sin(π) σ_y = -I` has trace `-2`,
whereas Eqs. (14)–(16) (i.e. `su2EulerExp π 0 0`) have trace `2 cos(π/2) = 0`. -/
theorem eq12_unhalved_discrepancy :
    ((Real.cos Real.pi : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I * (Real.sin Real.pi : ℂ)) • pauliY).trace ≠
    (su2EulerExp Real.pi 0 0).trace := by
  rw [su2EulerExp_pauli_expansion]
  simp [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, pauliX, pauliY, pauliZ,
    Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]

/-! ## Pure-state fidelity, Bloch vectors, label states, and cost functions -/

/-- Pure-state fidelity `F(ψ, φ) = |⟨ψ|φ⟩|²` (Eq. 8). -/
noncomputable def pureFidelity (ψ φ : Fin 2 → ℂ) : ℝ :=
  ‖star ψ ⬝ᵥ φ‖ ^ 2

/-- Bloch vector `(⟨X⟩, ⟨Y⟩, ⟨Z⟩) ∈ ℝ³` of a single-qubit state `ψ`. -/
noncomputable def blochVector (ψ : Fin 2 → ℂ) : Fin 3 → ℝ :=
  ![((star ψ ⬝ᵥ pauliX.mulVec ψ).re),
    ((star ψ ⬝ᵥ pauliY.mulVec ψ).re),
    ((star ψ ⬝ᵥ pauliZ.mulVec ψ).re)]

private lemma norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma unit_vec_re_im {ψ : Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (ψ 0).re ^ 2 + (ψ 0).im ^ 2 + ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) = 1 := by
  have h := congrArg Complex.re hψ
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.add_re, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.one_re] at h
  linarith

private lemma bloch_real_identity (a b c d x y z w : ℝ) :
    (a * x + b * y + c * z + d * w) ^ 2 + (a * y - b * x + c * w - d * z) ^ 2 =
      ((a ^ 2 + b ^ 2 + (c ^ 2 + d ^ 2)) * (x ^ 2 + y ^ 2 + (z ^ 2 + w ^ 2)) +
        ((2 * (a * c + b * d)) * (2 * (x * z + y * w)) +
         (2 * (a * d - b * c)) * (2 * (x * w - y * z)) +
         (a ^ 2 + b ^ 2 - (c ^ 2 + d ^ 2)) * (x ^ 2 + y ^ 2 - (z ^ 2 + w ^ 2)))) / 2 := by
  ring

private lemma blochVector_zero_eq (ψ : Fin 2 → ℂ) :
    blochVector ψ 0 = 2 * ((ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im) := by
  unfold blochVector
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, pauliX]
  ring

private lemma blochVector_one_eq (ψ : Fin 2 → ℂ) :
    blochVector ψ 1 = 2 * ((ψ 0).re * (ψ 1).im - (ψ 0).im * (ψ 1).re) := by
  unfold blochVector
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, pauliY]
  ring

private lemma blochVector_two_eq (ψ : Fin 2 → ℂ) :
    blochVector ψ 2 = (ψ 0).re ^ 2 + (ψ 0).im ^ 2 - ((ψ 1).re ^ 2 + (ψ 1).im ^ 2) := by
  unfold blochVector
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, pauliZ]
  ring

/-- Exact Bloch-sphere fidelity identity: for normalized states `ψ, φ`,
`F(ψ, φ) = (1 + r(ψ) · r(φ)) / 2`. -/
theorem pureFidelity_eq_bloch_dot {ψ φ : Fin 2 → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    pureFidelity ψ φ = (1 + ∑ k : Fin 3, blochVector ψ k * blochVector φ k) / 2 := by
  have hψre := unit_vec_re_im hψ
  have hφre := unit_vec_re_im hφ
  rw [Fin.sum_univ_three, blochVector_zero_eq, blochVector_one_eq, blochVector_two_eq,
    blochVector_zero_eq, blochVector_one_eq, blochVector_two_eq]
  unfold pureFidelity
  rw [norm_sq_re_im]
  have hid := bloch_real_identity (ψ 0).re (ψ 0).im (ψ 1).re (ψ 1).im
    (φ 0).re (φ 0).im (φ 1).re (φ 1).im
  rw [hψre, hφre, one_mul] at hid
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  linarith [hid]

/-- Every normalized single-qubit state has unit-length Bloch vector `‖r(ψ)‖² = 1`. -/
theorem blochVector_norm_sq {ψ : Fin 2 → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    ∑ k : Fin 3, blochVector ψ k ^ 2 = 1 := by
  have hψre := unit_vec_re_im hψ
  rw [Fin.sum_univ_three, blochVector_zero_eq, blochVector_one_eq, blochVector_two_eq]
  have hsq :
      (2 * ((ψ 0).re * (ψ 1).re + (ψ 0).im * (ψ 1).im)) ^ 2 +
      (2 * ((ψ 0).re * (ψ 1).im - (ψ 0).im * (ψ 1).re)) ^ 2 +
      ((ψ 0).re ^ 2 + (ψ 0).im ^ 2 - ((ψ 1).re ^ 2 + (ψ 1).im ^ 2)) ^ 2 =
      ((ψ 0).re ^ 2 + (ψ 0).im ^ 2 + ((ψ 1).re ^ 2 + (ψ 1).im ^ 2)) ^ 2 := by ring
  rw [hsq, hψre, one_pow]

/-- Pure-state fidelity is nonnegative. -/
theorem pureFidelity_nonneg (ψ φ : Fin 2 → ℂ) : 0 ≤ pureFidelity ψ φ :=
  sq_nonneg _

/-- Pure-state fidelity satisfies `1 - F(ψ, φ) = ‖r(ψ) - r(φ)‖² / 4` for normalized states. -/
theorem one_sub_pureFidelity_eq_bloch_dist_sq {ψ φ : Fin 2 → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    1 - pureFidelity ψ φ =
      (∑ k : Fin 3, (blochVector ψ k - blochVector φ k) ^ 2) / 4 := by
  rw [pureFidelity_eq_bloch_dot hψ hφ]
  have h1 := blochVector_norm_sq hψ
  have h2 := blochVector_norm_sq hφ
  simp only [Fin.sum_univ_three] at h1 h2 ⊢
  linarith

/-- Pure-state fidelity of normalized states lies in `[0, 1]`. -/
theorem pureFidelity_le_one {ψ φ : Fin 2 → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    pureFidelity ψ φ ≤ 1 := by
  have h := one_sub_pureFidelity_eq_bloch_dist_sq hψ hφ
  have hnn : 0 ≤ ∑ k : Fin 3, (blochVector ψ k - blochVector φ k) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  linarith

/-- Normalized states have fidelity `1` iff their Bloch vectors coincide. -/
theorem pureFidelity_eq_one_iff_bloch_eq {ψ φ : Fin 2 → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    pureFidelity ψ φ = 1 ↔ blochVector ψ = blochVector φ := by
  rw [show pureFidelity ψ φ = 1 ↔ 1 - pureFidelity ψ φ = 0 by constructor <;> intro h <;> linarith]
  rw [one_sub_pureFidelity_eq_bloch_dist_sq hψ hφ]
  constructor
  · intro h
    have hsum : ∑ k : Fin 3, (blochVector ψ k - blochVector φ k) ^ 2 = 0 := by linarith
    ext k
    have hk : (blochVector ψ k - blochVector φ k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum k (Finset.mem_univ k)
    linarith [sq_eq_zero_iff.mp hk]
  · intro h
    rw [h]
    simp

/-- Normalized states are orthogonal (`F = 0`) iff their Bloch vectors are antipodal. -/
theorem pureFidelity_eq_zero_iff_bloch_neg {ψ φ : Fin 2 → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ : star φ ⬝ᵥ φ = 1) :
    pureFidelity ψ φ = 0 ↔ blochVector φ = -blochVector ψ := by
  have hsum :
      ∑ k : Fin 3, (blochVector ψ k + blochVector φ k) ^ 2 = 4 * pureFidelity ψ φ := by
    rw [pureFidelity_eq_bloch_dot hψ hφ]
    have h1 := blochVector_norm_sq hψ
    have h2 := blochVector_norm_sq hφ
    simp only [Fin.sum_univ_three] at h1 h2 ⊢
    linarith
  constructor
  · intro h
    rw [h, mul_zero] at hsum
    ext k
    have hk : (blochVector ψ k + blochVector φ k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum k (Finset.mem_univ k)
    have h0 := sq_eq_zero_iff.mp hk
    simp only [Pi.neg_apply]
    linarith
  · intro h
    rw [h] at hsum
    simp only [Pi.neg_apply, add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero] at hsum
    linarith

/-- Unitary operators preserve the Euclidean inner product of state vectors. -/
theorem unitary_dotProduct {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ψ φ : Fin 2 → ℂ) :
    star (U.mulVec ψ) ⬝ᵥ U.mulVec φ = star ψ ⬝ᵥ φ := by
  have hUU : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  calc
    star (U.mulVec ψ) ⬝ᵥ U.mulVec φ
      = (star ψ ᵥ* Uᴴ) ⬝ᵥ U.mulVec φ := by rw [Matrix.star_mulVec]
    _ = star ψ ⬝ᵥ (Uᴴ * U).mulVec φ := by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.dotProduct_mulVec]
    _ = star ψ ⬝ᵥ φ := by rw [hUU, Matrix.one_mulVec]

/-- Unitary operators preserve pure-state fidelity. -/
theorem pureFidelity_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (ψ φ : Fin 2 → ℂ) :
    pureFidelity (U.mulVec ψ) (U.mulVec φ) = pureFidelity ψ φ := by
  unfold pureFidelity
  rw [unitary_dotProduct hU]

/-- Completeness on a single qubit: fidelities to any orthonormal pair sum to `1`. -/
theorem pureFidelity_add_orth_eq_one {ψ φ₀ φ₁ : Fin 2 → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (hφ₀ : star φ₀ ⬝ᵥ φ₀ = 1) (hφ₁ : star φ₁ ⬝ᵥ φ₁ = 1)
    (horth : star φ₀ ⬝ᵥ φ₁ = 0) :
    pureFidelity ψ φ₀ + pureFidelity ψ φ₁ = 1 := by
  have hf0 : pureFidelity φ₀ φ₁ = 0 := by
    unfold pureFidelity; rw [horth]; simp
  have hneg := (pureFidelity_eq_zero_iff_bloch_neg hφ₀ hφ₁).mp hf0
  rw [pureFidelity_eq_bloch_dot hψ hφ₀, pureFidelity_eq_bloch_dot hψ hφ₁, hneg]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Computational basis state `|0⟩`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

/-- Computational basis state `|1⟩`. -/
def ket1 : Fin 2 → ℂ := ![0, 1]

/-- Hadamard basis state `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
noncomputable def ketPlus : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℂ), (1 / Real.sqrt 2 : ℂ)]

/-- Hadamard basis state `|-⟩ = (|0⟩ - |1⟩) / √2`. -/
noncomputable def ketMinus : Fin 2 → ℂ := ![(1 / Real.sqrt 2 : ℂ), -(1 / Real.sqrt 2 : ℂ)]

/-- `Y`-eigenstate `|+i⟩ = (|0⟩ + i |1⟩) / √2`. -/
noncomputable def ketPlusI : Fin 2 → ℂ :=
  ![(1 / Real.sqrt 2 : ℂ), Complex.I * (1 / Real.sqrt 2 : ℂ)]

/-- `Y`-eigenstate `|-i⟩ = (|0⟩ - i |1⟩) / √2`. -/
noncomputable def ketMinusI : Fin 2 → ℂ :=
  ![(1 / Real.sqrt 2 : ℂ), -Complex.I * (1 / Real.sqrt 2 : ℂ)]

private lemma inv_sqrt_two_sq_add :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) +
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
  have h : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) +
      (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 := by
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith [hsq]
  exact_mod_cast h

/-- `|0⟩` is normalized. -/
theorem ket0_norm : star ket0 ⬝ᵥ ket0 = 1 := by
  simp [ket0, dotProduct, Fin.sum_univ_two]

/-- `|1⟩` is normalized. -/
theorem ket1_norm : star ket1 ⬝ᵥ ket1 = 1 := by
  simp [ket1, dotProduct, Fin.sum_univ_two]

/-- `|0⟩` and `|1⟩` are orthogonal. -/
theorem ket0_ket1_orth : star ket0 ⬝ᵥ ket1 = 0 := by
  simp [ket0, ket1, dotProduct, Fin.sum_univ_two]

/-- `|+⟩` is normalized. -/
theorem ketPlus_norm : star ketPlus ⬝ᵥ ketPlus = 1 := by
  simp only [ketPlus, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal]
  simpa using inv_sqrt_two_sq_add

/-- `|-⟩` is normalized. -/
theorem ketMinus_norm : star ketMinus ⬝ᵥ ketMinus = 1 := by
  simp only [ketMinus, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_neg, map_div₀, map_one,
    Complex.conj_ofReal, neg_mul_neg]
  simpa using inv_sqrt_two_sq_add

/-- `|+⟩` and `|-⟩` are orthogonal. -/
theorem ketPlus_ketMinus_orth : star ketPlus ⬝ᵥ ketMinus = 0 := by
  simp only [ketPlus, ketMinus, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal]
  ring

/-- `|+i⟩` is normalized. -/
theorem ketPlusI_norm : star ketPlusI ⬝ᵥ ketPlusI = 1 := by
  simp only [ketPlusI, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_mul, map_div₀, map_one,
    Complex.conj_I, Complex.conj_ofReal]
  calc
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
        -Complex.I * (1 / (Real.sqrt 2 : ℂ)) * (Complex.I * (1 / (Real.sqrt 2 : ℂ)))
      = (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) -
        Complex.I ^ 2 * ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
    _ = 1 := by rw [Complex.I_sq]; simpa using inv_sqrt_two_sq_add

/-- `|-i⟩` is normalized. -/
theorem ketMinusI_norm : star ketMinusI ⬝ᵥ ketMinusI = 1 := by
  simp only [ketMinusI, dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def, map_mul, map_neg, map_div₀, map_one,
    Complex.conj_I, Complex.conj_ofReal, neg_neg]
  calc
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) +
        Complex.I * (1 / (Real.sqrt 2 : ℂ)) * (-Complex.I * (1 / (Real.sqrt 2 : ℂ)))
      = (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) -
        Complex.I ^ 2 * ((1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ))) := by ring
    _ = 1 := by rw [Complex.I_sq]; simpa using inv_sqrt_two_sq_add

/-- Section 2.1 no-go theorem (general antipodal XOR): no single-qubit unitary `U ∈ U(2)`,
normalized label state `ψL`, and fidelity threshold `τ` can strictly separate one orthonormal
pair `{a₀, a₁}` above `τ` from another orthonormal pair `{b₀, b₁}` at or below `τ`. -/
theorem single_upload_no_antipodal_xor
    {a₀ a₁ b₀ b₁ ψL : Fin 2 → ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (ha₀ : star a₀ ⬝ᵥ a₀ = 1) (ha₁ : star a₁ ⬝ᵥ a₁ = 1) (ha : star a₀ ⬝ᵥ a₁ = 0)
    (hb₀ : star b₀ ⬝ᵥ b₀ = 1) (hb₁ : star b₁ ⬝ᵥ b₁ = 1) (hb : star b₀ ⬝ᵥ b₁ = 0)
    (hL : star ψL ⬝ᵥ ψL = 1) (τ : ℝ) :
    ¬ (pureFidelity (U.mulVec a₀) ψL > τ ∧ pureFidelity (U.mulVec a₁) ψL > τ ∧
       pureFidelity (U.mulVec b₀) ψL ≤ τ ∧ pureFidelity (U.mulVec b₁) ψL ≤ τ) := by
  rintro ⟨h1, h2, h3, h4⟩
  have hUa₀ : star (U.mulVec a₀) ⬝ᵥ U.mulVec a₀ = 1 := by rw [unitary_dotProduct hU, ha₀]
  have hUa₁ : star (U.mulVec a₁) ⬝ᵥ U.mulVec a₁ = 1 := by rw [unitary_dotProduct hU, ha₁]
  have hUa : star (U.mulVec a₀) ⬝ᵥ U.mulVec a₁ = 0 := by rw [unitary_dotProduct hU, ha]
  have hUb₀ : star (U.mulVec b₀) ⬝ᵥ U.mulVec b₀ = 1 := by rw [unitary_dotProduct hU, hb₀]
  have hUb₁ : star (U.mulVec b₁) ⬝ᵥ U.mulVec b₁ = 1 := by rw [unitary_dotProduct hU, hb₁]
  have hUb : star (U.mulVec b₀) ⬝ᵥ U.mulVec b₁ = 0 := by rw [unitary_dotProduct hU, hb]
  have hsumA := pureFidelity_add_orth_eq_one hL hUa₀ hUa₁ hUa
  have hsumB := pureFidelity_add_orth_eq_one hL hUb₀ hUb₁ hUb
  have hsym : ∀ u v : Fin 2 → ℂ, pureFidelity u v = pureFidelity v u := by
    intro u v
    unfold pureFidelity
    have : star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
      simp [dotProduct, Fin.sum_univ_two, mul_comm]
    rw [this, Complex.star_def, Complex.norm_conj]
  rw [hsym (U.mulVec a₀) ψL] at h1
  rw [hsym (U.mulVec a₁) ψL] at h2
  rw [hsym (U.mulVec b₀) ψL] at h3
  rw [hsym (U.mulVec b₁) ψL] at h4
  linarith

/-- Section 2.1 concrete Bloch-sphere XOR limitation: no single-qubit unitary `U ∈ U(2)`
can separate `{|0⟩, |1⟩}` from `{|+⟩, |-⟩}` via a single fidelity threshold. -/
theorem single_upload_cannot_separate_bloch_xor
    {ψL : Fin 2 → ℂ} {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hL : star ψL ⬝ᵥ ψL = 1) (τ : ℝ) :
    ¬ (pureFidelity (U.mulVec ket0) ψL > τ ∧ pureFidelity (U.mulVec ket1) ψL > τ ∧
       pureFidelity (U.mulVec ketPlus) ψL ≤ τ ∧ pureFidelity (U.mulVec ketMinus) ψL ≤ τ) :=
  single_upload_no_antipodal_xor hU ket0_norm ket1_norm ket0_ket1_orth
    ketPlus_norm ketMinus_norm ketPlus_ketMinus_orth hL τ

/-- Maximally orthogonal 4-class tetrahedral label states on the Bloch sphere (Fig. 3, Sec. 2.3). -/
noncomputable def tetraLabelState : Fin 4 → (Fin 2 → ℂ)
  | ⟨0, _⟩ => ket0
  | ⟨1, _⟩ => ![((1 / Real.sqrt 3 : ℝ) : ℂ), ((Real.sqrt (2 / 3) : ℝ) : ℂ)]
  | ⟨2, _⟩ => ![((1 / Real.sqrt 3 : ℝ) : ℂ),
      ((-(1 / Real.sqrt 6) : ℝ) : ℂ) + Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  | ⟨3, _⟩ => ![((1 / Real.sqrt 3 : ℝ) : ℂ),
      ((-(1 / Real.sqrt 6) : ℝ) : ℂ) - Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Every tetrahedral label state is normalized. -/
theorem tetraLabelState_norm (i : Fin 4) :
    star (tetraLabelState i) ⬝ᵥ tetraLabelState i = 1 := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by
    have : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  have h6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by
    have : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    field_simp; linarith
  have h23 : (Real.sqrt 2 / Real.sqrt 3) * (Real.sqrt 2 / Real.sqrt 3) = 2 / 3 := by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp; nlinarith
  fin_cases i
  · exact ket0_norm
  · apply Complex.ext
    · simp [-Complex.ofReal_div, -Complex.ofReal_inv, tetraLabelState, dotProduct, Fin.sum_univ_two]
      linarith [h3, h23]
    · simp [-Complex.ofReal_div, -Complex.ofReal_inv, tetraLabelState, dotProduct, Fin.sum_univ_two]
  · apply Complex.ext
    · simp [-Complex.ofReal_div, -Complex.ofReal_inv, -Complex.ofReal_neg, tetraLabelState,
        dotProduct, Fin.sum_univ_two]
      linarith [h2, h3, h6]
    · simp [-Complex.ofReal_div, -Complex.ofReal_inv, -Complex.ofReal_neg, tetraLabelState,
        dotProduct, Fin.sum_univ_two]
      ring
  · apply Complex.ext
    · simp [-Complex.ofReal_div, -Complex.ofReal_inv, -Complex.ofReal_neg, tetraLabelState,
        dotProduct, Fin.sum_univ_two]
      linarith [h2, h3, h6]
    · simp [-Complex.ofReal_div, -Complex.ofReal_inv, -Complex.ofReal_neg, tetraLabelState,
        dotProduct, Fin.sum_univ_two]
      ring

/-- Pairwise fidelity of distinct 4-class tetrahedral label states equals `1/3` (Section 2.3, Fig. 3). -/
theorem tetraLabelState_fidelity_ne {i j : Fin 4} (hij : i ≠ j) :
    pureFidelity (tetraLabelState i) (tetraLabelState j) = 1 / 3 := by
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by field_simp; linarith
  have h3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = 1 / 3 := by field_simp; linarith
  have h6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by field_simp; linarith
  have hmul23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hp1 : (Real.sqrt 2 / Real.sqrt 3) * (Real.sqrt 6)⁻¹ = 1 / 3 := by
    have : Real.sqrt 6 ≠ 0 := by positivity
    have : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
    calc
      Real.sqrt 2 * 3 = Real.sqrt 2 * (Real.sqrt 3 * Real.sqrt 3) := by rw [hsq3]
      _ = (Real.sqrt 2 * Real.sqrt 3) * Real.sqrt 3 := by ring
      _ = Real.sqrt 6 * Real.sqrt 3 := by rw [hmul23]
      _ = Real.sqrt 3 * Real.sqrt 6 := by ring
  have hp2 : (Real.sqrt 2 / Real.sqrt 3) * (Real.sqrt 2)⁻¹ = (Real.sqrt 3)⁻¹ := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    have : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  have hp3 : ((Real.sqrt 6)⁻¹ * (Real.sqrt 2)⁻¹) ^ 2 = 1 / 12 := by
    rw [mul_pow, sq, sq, h6, h2]; norm_num
  unfold pureFidelity
  rw [norm_sq_re_im]
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  all_goals
    simp [-Complex.ofReal_div, -Complex.ofReal_inv, -Complex.ofReal_neg, tetraLabelState, ket0,
      dotProduct, Fin.sum_univ_two]
  · rw [h3, hp1, hp2]; ring_nf; rw [sq, h3]
  · rw [h3, hp1, hp2]; ring_nf; rw [sq, h3]
  · rw [h3, mul_comm (Real.sqrt 6)⁻¹, hp1, mul_comm (Real.sqrt 2)⁻¹, hp2]
    ring_nf; rw [sq, h3]
  · rw [h3, h6, h2]; ring_nf at hp3 ⊢; linarith [hp3]
  · rw [h3, mul_comm (Real.sqrt 6)⁻¹, hp1, mul_comm (Real.sqrt 2)⁻¹, hp2]
    ring_nf; rw [sq, h3]
  · rw [h3, h6, h2]; ring_nf at hp3 ⊢; linarith [hp3]

/-- Maximally orthogonal 6-class octahedral label states `{|0⟩, |1⟩, |+⟩, |-⟩, |+i⟩, |-i⟩}`
(Section 2.3, Fig. 3). -/
noncomputable def octaLabelState : Fin 6 → (Fin 2 → ℂ)
  | ⟨0, _⟩ => ket0
  | ⟨1, _⟩ => ket1
  | ⟨2, _⟩ => ketPlus
  | ⟨3, _⟩ => ketMinus
  | ⟨4, _⟩ => ketPlusI
  | ⟨5, _⟩ => ketMinusI

/-- Every octahedral label state is normalized. -/
theorem octaLabelState_norm (i : Fin 6) :
    star (octaLabelState i) ⬝ᵥ octaLabelState i = 1 := by
  fin_cases i
  · exact ket0_norm
  · exact ket1_norm
  · exact ketPlus_norm
  · exact ketMinus_norm
  · exact ketPlusI_norm
  · exact ketMinusI_norm

/-- Unweighted fidelity cost function `χ²_f = (1/2) ∑_i (1 - F(ψ_i, y_i))²` (Eq. 7). -/
noncomputable def fidelityCost {N : ℕ} (ψ label : Fin N → (Fin 2 → ℂ)) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, (1 - pureFidelity (ψ i) (label i)) ^ 2

/-- Eq. (7) fidelity cost is nonnegative. -/
theorem fidelityCost_nonneg {N : ℕ} (ψ label : Fin N → (Fin 2 → ℂ)) :
    0 ≤ fidelityCost ψ label := by
  unfold fidelityCost
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Eq. (7) fidelity cost vanishes iff every sample achieves unit fidelity with its target label. -/
theorem fidelityCost_eq_zero_iff {N : ℕ} (ψ label : Fin N → (Fin 2 → ℂ)) :
    fidelityCost ψ label = 0 ↔ ∀ i : Fin N, pureFidelity (ψ i) (label i) = 1 := by
  unfold fidelityCost
  constructor
  · intro h i
    have hsum : ∑ j : Fin N, (1 - pureFidelity (ψ j) (label j)) ^ 2 = 0 := by linarith
    have hi : (1 - pureFidelity (ψ i) (label i)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    linarith [sq_eq_zero_iff.mp hi]
  · intro h
    simp [h]

/-- Weighted multi-class fidelity cost function
`χ²_wf = (1/2) ∑_i ∑_c (α_c F(ψ_i, φ_c) - δ_{c, y_i})²` (Eq. 9). -/
noncomputable def weightedFidelityCost {N C : ℕ}
    (α : Fin C → ℝ) (ψ : Fin N → (Fin 2 → ℂ)) (label : Fin C → (Fin 2 → ℂ))
    (y : Fin N → Fin C) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ∑ c : Fin C,
    (α c * pureFidelity (ψ i) (label c) - if c = y i then (1 : ℝ) else 0) ^ 2

/-- Eq. (9) weighted fidelity cost is nonnegative. -/
theorem weightedFidelityCost_nonneg {N C : ℕ}
    (α : Fin C → ℝ) (ψ : Fin N → (Fin 2 → ℂ)) (label : Fin C → (Fin 2 → ℂ))
    (y : Fin N → Fin C) :
    0 ≤ weightedFidelityCost α ψ label y := by
  unfold weightedFidelityCost
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Eq. (9) weighted fidelity cost vanishes iff `α_c F(ψ_i, φ_c) = δ_{c, y_i}` for all `i, c`. -/
theorem weightedFidelityCost_eq_zero_iff {N C : ℕ}
    (α : Fin C → ℝ) (ψ : Fin N → (Fin 2 → ℂ)) (label : Fin C → (Fin 2 → ℂ))
    (y : Fin N → Fin C) :
    weightedFidelityCost α ψ label y = 0 ↔
      ∀ (i : Fin N) (c : Fin C),
        α c * pureFidelity (ψ i) (label c) = if c = y i then (1 : ℝ) else 0 := by
  unfold weightedFidelityCost
  constructor
  · intro h i c
    have hsum : ∑ j : Fin N, ∑ k : Fin C,
        (α k * pureFidelity (ψ j) (label k) - if k = y j then (1 : ℝ) else 0) ^ 2 = 0 := by
      linarith
    have hi : ∑ k : Fin C,
        (α k * pureFidelity (ψ i) (label k) - if k = y i then (1 : ℝ) else 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
    have hic : (α c * pureFidelity (ψ i) (label c) - if c = y i then (1 : ℝ) else 0) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi c (Finset.mem_univ c)
    linarith [sq_eq_zero_iff.mp hic]
  · intro h
    simp [h]

end QatlibQuantumMachineLearning.Papers.DataReupload19
