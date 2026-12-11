module

public import QatlibQuantumMachineLearning.Papers.DataReupload19.SU2Geometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Analytical gradients, backpropagation, and parameter-shift rules for data re-uploading

Formalizes Appendix A (Eqs. 24–32) of Pérez-Salinas, Cervera-Lierta, Gil-Fuster, and Latorre
(arXiv:1907.02085v3):
- Multi-layer single-qubit data-reuploading circuits `reuploadCircuit` and exact layer
  factorization `reuploadCircuit_split` (`U = L * U_k * R`);
- Exact matrix-entry derivative identity `∂_{φ_i} U(φ₁, φ₂, φ₃) = (1/2) U(φ + π δ_i)` for all
  three Euler angles (Eq. 32);
- Exact harmonic shift identity `U(φ + δ e_i) = cos(δ/2) U(φ) + sin(δ/2) U(φ + π e_i)`;
- Exact fidelity backpropagation derivative (Eq. 31), exact parameter-shift rule
  `∂_{φ_i} F = (1/2) (F(φ + π/2 e_i) - F(φ - π/2 e_i))`, and Eq. (28) affine parameter
  chain rule for bias and weight parameters `θ_{k,i} + w_{k,i} x_i`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.DataReupload19

open scoped Matrix ComplexConjugate

/-! ## Multi-layer data-reuploading circuits -/

/-- `N`-layer single-qubit data-reuploading circuit `U_N ⋯ U_1` with Euler angles `φ k : Fin 3 → ℝ`. -/
noncomputable def reuploadCircuit : (N : ℕ) → (Fin N → Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | N + 1, φ =>
      su2Euler (φ (Fin.last N) 0) (φ (Fin.last N) 1) (φ (Fin.last N) 2) *
        reuploadCircuit N (fun i => φ i.castSucc)

/-- Every `N`-layer data-reuploading circuit is unitary (`∈ U(2)`). -/
theorem reuploadCircuit_mem_unitaryGroup (N : ℕ) (φ : Fin N → Fin 3 → ℝ) :
    reuploadCircuit N φ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction N with
  | zero =>
      simp only [reuploadCircuit]
      exact Submonoid.one_mem _
  | succ N ih =>
      simp only [reuploadCircuit]
      exact Submonoid.mul_mem _ (su2Euler_mem_unitaryGroup _ _ _) (ih _)

/-- Layer-splitting factorization (Appendix A): isolating any layer `k` of an `N`-layer
re-uploading circuit writes the circuit as `L * U_k * R` with fixed unitaries `L, R ∈ U(2)`. -/
theorem reuploadCircuit_split (N : ℕ) (k : Fin N) (φ : Fin N → Fin 3 → ℝ) :
    ∃ L R : Matrix (Fin 2) (Fin 2) ℂ,
      L ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      R ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      ∀ v : Fin 3 → ℝ,
        reuploadCircuit N (Function.update φ k v) = L * su2Euler (v 0) (v 1) (v 2) * R := by
  induction N with
  | zero => exact Fin.elim0 k
  | succ N ih =>
      refine Fin.lastCases ?_ ?_ k
      · refine ⟨1, reuploadCircuit N (fun i => φ i.castSucc),
          Submonoid.one_mem _, reuploadCircuit_mem_unitaryGroup N _, fun v => ?_⟩
        simp only [reuploadCircuit, Function.update_self, one_mul]
        congr 1
        apply congrArg (reuploadCircuit N)
        ext i c
        exact Function.update_of_ne (Fin.castSucc_ne_last i) v φ ▸ rfl
      · intro j
        obtain ⟨L', R', hL', hR', hsplit⟩ := ih j (fun i => φ i.castSucc)
        refine ⟨su2Euler (φ (Fin.last N) 0) (φ (Fin.last N) 1) (φ (Fin.last N) 2) * L', R',
          Submonoid.mul_mem _ (su2Euler_mem_unitaryGroup _ _ _) hL', hR', fun v => ?_⟩
        simp only [reuploadCircuit]
        have hlast : Function.update φ j.castSucc v (Fin.last N) = φ (Fin.last N) :=
          Function.update_of_ne (Fin.castSucc_ne_last j).symm v φ
        have hcast : (fun i : Fin N => Function.update φ j.castSucc v i.castSucc) =
            Function.update (fun i : Fin N => φ i.castSucc) j v := by
          ext i c
          by_cases hij : i = j
          · subst hij; simp
          · have hne : i.castSucc ≠ j.castSucc := fun h => hij (Fin.castSucc_injective N h)
            simp [Function.update_of_ne hne, Function.update_of_ne hij]
        rw [hlast, hcast, hsplit v]
        simp only [Matrix.mul_assoc]

/-! ## Eq. (32): exact matrix-entry derivatives of `su2Euler` -/

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) (f' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_cos_half (x : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.cos (t / 2) : ℂ))
      ((-(1 / 2 : ℝ) * Real.sin (x / 2) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (2⁻¹ : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (x / 2) * (1 / 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (x / 2)).comp x h1
  convert hasDerivAt_ofReal_comp h2 using 1
  push_cast; ring

private lemma hasDerivAt_sin_half (x : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.sin (t / 2) : ℂ))
      (((1 / 2 : ℝ) * Real.cos (x / 2) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (2⁻¹ : ℝ)
  have h2 : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (x / 2) * (1 / 2)) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (x / 2)).comp x h1
  convert hasDerivAt_ofReal_comp h2 using 1
  push_cast; ring

private lemma hasDerivAt_exp_linear (a b : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (a * (t : ℂ) + b))
      (a * Complex.exp (a * (x : ℂ) + b)) x := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := hasDerivAt_ofReal_comp (hasDerivAt_id x)
  have h1 : HasDerivAt (fun t : ℝ => a * (t : ℂ) + b) a x := by
    simpa using (h0.const_mul a).add_const b
  simpa [mul_comm] using h1.cexp

private lemma exp_i_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_neg_i_pi_div_two :
    Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  have : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

private lemma exp_add_i_pi_div_two (z : ℂ) :
    Complex.exp (z + Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I * Complex.exp z := by
  rw [Complex.exp_add, exp_i_pi_div_two, mul_comm]

private lemma exp_add_neg_i_pi_div_two (z : ℂ) :
    Complex.exp (z + -Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I * Complex.exp z := by
  rw [Complex.exp_add, exp_neg_i_pi_div_two, mul_comm]

/-- Appendix A Eq. (32) for `φ₁`: `∂_{φ₁} U(φ₁, φ₂, φ₃) = (1/2) U(φ₁ + π, φ₂, φ₃)`. -/
theorem hasDerivAt_su2Euler_phi1 (φ₁ φ₂ φ₃ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => su2Euler t φ₂ φ₃ i j)
      ((1 / 2 : ℂ) * su2Euler (φ₁ + Real.pi) φ₂ φ₃ i j) φ₁ := by
  have hcos : Real.cos ((φ₁ + Real.pi) / 2) = -Real.sin (φ₁ / 2) := by
    rw [add_div, Real.cos_add_pi_div_two]
  have hsin : Real.sin ((φ₁ + Real.pi) / 2) = Real.cos (φ₁ / 2) := by
    rw [add_div, Real.sin_add_pi_div_two]
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Euler, hcos, hsin]
  · convert (hasDerivAt_cos_half φ₁).mul_const
      (Complex.exp (Complex.I * ((↑φ₂ + ↑φ₃) / 2))) using 1
    push_cast; ring
  · convert ((hasDerivAt_sin_half φ₁).mul_const
      (Complex.exp (-(Complex.I * ((↑φ₂ - ↑φ₃) / 2))))).neg using 1
    push_cast; ring
  · convert (hasDerivAt_sin_half φ₁).mul_const
      (Complex.exp (Complex.I * ((↑φ₂ - ↑φ₃) / 2))) using 1
    push_cast; ring
  · convert (hasDerivAt_cos_half φ₁).mul_const
      (Complex.exp (-(Complex.I * ((↑φ₂ + ↑φ₃) / 2)))) using 1
    push_cast; ring

/-- Appendix A Eq. (32) for `φ₂`: `∂_{φ₂} U(φ₁, φ₂, φ₃) = (1/2) U(φ₁, φ₂ + π, φ₃)`. -/
theorem hasDerivAt_su2Euler_phi2 (φ₁ φ₂ φ₃ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => su2Euler φ₁ t φ₃ i j)
      ((1 / 2 : ℂ) * su2Euler φ₁ (φ₂ + Real.pi) φ₃ i j) φ₂ := by
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Euler]
  · have hfun : (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp (Complex.I * ((↑t + ↑φ₃) / 2))) =
        (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp ((Complex.I / 2) * (t : ℂ) + Complex.I * ((φ₃ / 2 : ℝ) : ℂ))) := by
      funext t; congr 2; push_cast; ring
    rw [hfun]
    convert (hasDerivAt_exp_linear (Complex.I / 2) (Complex.I * ((φ₃ / 2 : ℝ) : ℂ)) φ₂).const_mul
      (Real.cos (φ₁ / 2) : ℂ) using 1
    have hexp : Complex.exp (Complex.I * ((↑φ₂ + ↑Real.pi + ↑φ₃) / 2)) =
        Complex.I * Complex.exp ((Complex.I / 2) * (φ₂ : ℂ) + Complex.I * ((φ₃ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring
  · have hfun : (fun t : ℝ => -((Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp (-(Complex.I * ((↑t - ↑φ₃) / 2))))) =
        (fun t : ℝ => -((Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp ((-Complex.I / 2) * (t : ℂ) + Complex.I * ((φ₃ / 2 : ℝ) : ℂ)))) := by
      funext t; congr 3; push_cast; ring
    rw [hfun]
    convert ((hasDerivAt_exp_linear (-Complex.I / 2) (Complex.I * ((φ₃ / 2 : ℝ) : ℂ)) φ₂).const_mul
      (Real.sin (φ₁ / 2) : ℂ)).neg using 1
    have hexp : Complex.exp (-(Complex.I * ((↑φ₂ + ↑Real.pi - ↑φ₃) / 2))) =
        -Complex.I * Complex.exp ((-Complex.I / 2) * (φ₂ : ℂ) + Complex.I * ((φ₃ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_neg_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring
  · have hfun : (fun t : ℝ => (Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp (Complex.I * ((↑t - ↑φ₃) / 2))) =
        (fun t : ℝ => (Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp ((Complex.I / 2) * (t : ℂ) + (-Complex.I) * ((φ₃ / 2 : ℝ) : ℂ))) := by
      funext t; congr 2; push_cast; ring
    rw [hfun]
    convert (hasDerivAt_exp_linear (Complex.I / 2) ((-Complex.I) * ((φ₃ / 2 : ℝ) : ℂ)) φ₂).const_mul
      (Real.sin (φ₁ / 2) : ℂ) using 1
    have hexp : Complex.exp (Complex.I * ((↑φ₂ + ↑Real.pi - ↑φ₃) / 2)) =
        Complex.I * Complex.exp ((Complex.I / 2) * (φ₂ : ℂ) + (-Complex.I) * ((φ₃ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring
  · have hfun : (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp (-(Complex.I * ((↑t + ↑φ₃) / 2)))) =
        (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp ((-Complex.I / 2) * (t : ℂ) + (-Complex.I) * ((φ₃ / 2 : ℝ) : ℂ))) := by
      funext t; congr 2; push_cast; ring
    rw [hfun]
    convert (hasDerivAt_exp_linear (-Complex.I / 2) ((-Complex.I) * ((φ₃ / 2 : ℝ) : ℂ)) φ₂).const_mul
      (Real.cos (φ₁ / 2) : ℂ) using 1
    have hexp : Complex.exp (-(Complex.I * ((↑φ₂ + ↑Real.pi + ↑φ₃) / 2))) =
        -Complex.I * Complex.exp ((-Complex.I / 2) * (φ₂ : ℂ) + (-Complex.I) * ((φ₃ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_neg_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring

/-- Appendix A Eq. (32) for `φ₃`: `∂_{φ₃} U(φ₁, φ₂, φ₃) = (1/2) U(φ₁, φ₂, φ₃ + π)`. -/
theorem hasDerivAt_su2Euler_phi3 (φ₁ φ₂ φ₃ : ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => su2Euler φ₁ φ₂ t i j)
      ((1 / 2 : ℂ) * su2Euler φ₁ φ₂ (φ₃ + Real.pi) i j) φ₃ := by
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Euler]
  · have hfun : (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp (Complex.I * ((↑φ₂ + ↑t) / 2))) =
        (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp ((Complex.I / 2) * (t : ℂ) + Complex.I * ((φ₂ / 2 : ℝ) : ℂ))) := by
      funext t; congr 2; push_cast; ring
    rw [hfun]
    convert (hasDerivAt_exp_linear (Complex.I / 2) (Complex.I * ((φ₂ / 2 : ℝ) : ℂ)) φ₃).const_mul
      (Real.cos (φ₁ / 2) : ℂ) using 1
    have hexp : Complex.exp (Complex.I * ((↑φ₂ + (↑φ₃ + ↑Real.pi)) / 2)) =
        Complex.I * Complex.exp ((Complex.I / 2) * (φ₃ : ℂ) + Complex.I * ((φ₂ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring
  · have hfun : (fun t : ℝ => -((Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp (-(Complex.I * ((↑φ₂ - ↑t) / 2))))) =
        (fun t : ℝ => -((Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp ((Complex.I / 2) * (t : ℂ) + (-Complex.I) * ((φ₂ / 2 : ℝ) : ℂ)))) := by
      funext t; congr 3; push_cast; ring
    rw [hfun]
    convert ((hasDerivAt_exp_linear (Complex.I / 2) ((-Complex.I) * ((φ₂ / 2 : ℝ) : ℂ)) φ₃).const_mul
      (Real.sin (φ₁ / 2) : ℂ)).neg using 1
    have hexp : Complex.exp (-(Complex.I * ((↑φ₂ - (↑φ₃ + ↑Real.pi)) / 2))) =
        Complex.I * Complex.exp ((Complex.I / 2) * (φ₃ : ℂ) + (-Complex.I) * ((φ₂ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring
  · have hfun : (fun t : ℝ => (Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp (Complex.I * ((↑φ₂ - ↑t) / 2))) =
        (fun t : ℝ => (Real.sin (φ₁ / 2) : ℂ) *
        Complex.exp ((-Complex.I / 2) * (t : ℂ) + Complex.I * ((φ₂ / 2 : ℝ) : ℂ))) := by
      funext t; congr 2; push_cast; ring
    rw [hfun]
    convert (hasDerivAt_exp_linear (-Complex.I / 2) (Complex.I * ((φ₂ / 2 : ℝ) : ℂ)) φ₃).const_mul
      (Real.sin (φ₁ / 2) : ℂ) using 1
    have hexp : Complex.exp (Complex.I * ((↑φ₂ - (↑φ₃ + ↑Real.pi)) / 2)) =
        -Complex.I * Complex.exp ((-Complex.I / 2) * (φ₃ : ℂ) + Complex.I * ((φ₂ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_neg_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring
  · have hfun : (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp (-(Complex.I * ((↑φ₂ + ↑t) / 2)))) =
        (fun t : ℝ => (Real.cos (φ₁ / 2) : ℂ) *
        Complex.exp ((-Complex.I / 2) * (t : ℂ) + (-Complex.I) * ((φ₂ / 2 : ℝ) : ℂ))) := by
      funext t; congr 2; push_cast; ring
    rw [hfun]
    convert (hasDerivAt_exp_linear (-Complex.I / 2) ((-Complex.I) * ((φ₂ / 2 : ℝ) : ℂ)) φ₃).const_mul
      (Real.cos (φ₁ / 2) : ℂ) using 1
    have hexp : Complex.exp (-(Complex.I * ((↑φ₂ + (↑φ₃ + ↑Real.pi)) / 2))) =
        -Complex.I * Complex.exp ((-Complex.I / 2) * (φ₃ : ℂ) + (-Complex.I) * ((φ₂ / 2 : ℝ) : ℂ)) := by
      rw [← exp_add_neg_i_pi_div_two]; congr 1; push_cast; ring
    rw [hexp]; ring

/-! ## Harmonic shift decomposition and exact parameter-shift rule -/

private lemma exp_i_half_shift (a δ : ℝ) :
    Complex.exp (Complex.I * (((a + δ) / 2 : ℝ) : ℂ)) =
      (Real.cos (δ / 2) : ℂ) * Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ)) +
      (Real.sin (δ / 2) : ℂ) * Complex.exp (Complex.I * (((a + Real.pi) / 2 : ℝ) : ℂ)) := by
  have h1 : Complex.exp (Complex.I * (((a + δ) / 2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * (((a + Real.pi) / 2 : ℝ) : ℂ)) =
      Complex.I * Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ)) := by
    rw [← exp_add_i_pi_div_two]; congr 1; push_cast; ring
  have h3 : Complex.exp (Complex.I * ((δ / 2 : ℝ) : ℂ)) =
      (Real.cos (δ / 2) : ℂ) + Complex.I * (Real.sin (δ / 2) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  rw [h1, h2, h3]; ring

private lemma exp_neg_i_half_shift (a δ : ℝ) :
    Complex.exp (-Complex.I * (((a + δ) / 2 : ℝ) : ℂ)) =
      (Real.cos (δ / 2) : ℂ) * Complex.exp (-Complex.I * ((a / 2 : ℝ) : ℂ)) +
      (Real.sin (δ / 2) : ℂ) * Complex.exp (-Complex.I * (((a + Real.pi) / 2 : ℝ) : ℂ)) := by
  have h1 : Complex.exp (-Complex.I * (((a + δ) / 2 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((a / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * (((a + Real.pi) / 2 : ℝ) : ℂ)) =
      -Complex.I * Complex.exp (-Complex.I * ((a / 2 : ℝ) : ℂ)) := by
    rw [← exp_add_neg_i_pi_div_two]; congr 1; push_cast; ring
  have h3 : Complex.exp (-Complex.I * ((δ / 2 : ℝ) : ℂ)) =
      (Real.cos (δ / 2) : ℂ) - Complex.I * (Real.sin (δ / 2) : ℂ) := by
    have : -Complex.I * ((δ / 2 : ℝ) : ℂ) = ((-(δ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [h1, h2, h3]; ring

/-- Harmonic shift decomposition of `su2Euler` in `φ₁`. -/
theorem su2Euler_shift_phi1 (φ₁ φ₂ φ₃ δ : ℝ) :
    su2Euler (φ₁ + δ) φ₂ φ₃ =
      ((Real.cos (δ / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ φ₃ +
      ((Real.sin (δ / 2) : ℝ) : ℂ) • su2Euler (φ₁ + Real.pi) φ₂ φ₃ := by
  have hc : Real.cos ((φ₁ + δ) / 2) =
      Real.cos (δ / 2) * Real.cos (φ₁ / 2) - Real.sin (δ / 2) * Real.sin (φ₁ / 2) := by
    rw [add_div, Real.cos_add]; ring
  have hs : Real.sin ((φ₁ + δ) / 2) =
      Real.cos (δ / 2) * Real.sin (φ₁ / 2) + Real.sin (δ / 2) * Real.cos (φ₁ / 2) := by
    rw [add_div, Real.sin_add]; ring
  have hcp : Real.cos ((φ₁ + Real.pi) / 2) = -Real.sin (φ₁ / 2) := by
    rw [add_div, Real.cos_add_pi_div_two]
  have hsp : Real.sin ((φ₁ + Real.pi) / 2) = Real.cos (φ₁ / 2) := by
    rw [add_div, Real.sin_add_pi_div_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Euler, hc, hs, hcp, hsp] <;> ring

/-- Harmonic shift decomposition of `su2Euler` in `φ₂`. -/
theorem su2Euler_shift_phi2 (φ₁ φ₂ φ₃ δ : ℝ) :
    su2Euler φ₁ (φ₂ + δ) φ₃ =
      ((Real.cos (δ / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ φ₃ +
      ((Real.sin (δ / 2) : ℝ) : ℂ) • su2Euler φ₁ (φ₂ + Real.pi) φ₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Euler]
  · have h := exp_i_half_shift (φ₂ + φ₃) δ
    have h1 : ((φ₂ : ℂ) + (δ : ℂ) + (φ₃ : ℂ)) / 2 = ((((φ₂ + φ₃) + δ) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : ((φ₂ : ℂ) + (φ₃ : ℂ)) / 2 = (((φ₂ + φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : ((φ₂ : ℂ) + (Real.pi : ℂ) + (φ₃ : ℂ)) / 2 = ((((φ₂ + φ₃) + Real.pi) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, h3, h]; ring
  · have h := exp_neg_i_half_shift (φ₂ - φ₃) δ
    have h1 : -(Complex.I * (((φ₂ : ℂ) + (δ : ℂ) - (φ₃ : ℂ)) / 2)) =
        -Complex.I * ((((φ₂ - φ₃) + δ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : -(Complex.I * (((φ₂ : ℂ) - (φ₃ : ℂ)) / 2)) =
        -Complex.I * (((φ₂ - φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : -(Complex.I * (((φ₂ : ℂ) + (Real.pi : ℂ) - (φ₃ : ℂ)) / 2)) =
        -Complex.I * ((((φ₂ - φ₃) + Real.pi) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h]; ring
  · have h := exp_i_half_shift (φ₂ - φ₃) δ
    have h1 : ((φ₂ : ℂ) + (δ : ℂ) - (φ₃ : ℂ)) / 2 = ((((φ₂ - φ₃) + δ) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : ((φ₂ : ℂ) - (φ₃ : ℂ)) / 2 = (((φ₂ - φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : ((φ₂ : ℂ) + (Real.pi : ℂ) - (φ₃ : ℂ)) / 2 = ((((φ₂ - φ₃) + Real.pi) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [h1, h2, h3, h]; ring
  · have h := exp_neg_i_half_shift (φ₂ + φ₃) δ
    have h1 : -(Complex.I * (((φ₂ : ℂ) + (δ : ℂ) + (φ₃ : ℂ)) / 2)) =
        -Complex.I * ((((φ₂ + φ₃) + δ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : -(Complex.I * (((φ₂ : ℂ) + (φ₃ : ℂ)) / 2)) =
        -Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : -(Complex.I * (((φ₂ : ℂ) + (Real.pi : ℂ) + (φ₃ : ℂ)) / 2)) =
        -Complex.I * ((((φ₂ + φ₃) + Real.pi) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h]; ring

/-- Harmonic shift decomposition of `su2Euler` in `φ₃`. -/
theorem su2Euler_shift_phi3 (φ₁ φ₂ φ₃ δ : ℝ) :
    su2Euler φ₁ φ₂ (φ₃ + δ) =
      ((Real.cos (δ / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ φ₃ +
      ((Real.sin (δ / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ (φ₃ + Real.pi) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, su2Euler]
  · have h := exp_i_half_shift (φ₂ + φ₃) δ
    have h1 : ((φ₂ : ℂ) + ((φ₃ : ℂ) + (δ : ℂ))) / 2 = ((((φ₂ + φ₃) + δ) / 2 : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : ((φ₂ : ℂ) + (φ₃ : ℂ)) / 2 = (((φ₂ + φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : ((φ₂ : ℂ) + ((φ₃ : ℂ) + (Real.pi : ℂ))) / 2 =
        ((((φ₂ + φ₃) + Real.pi) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h]; ring
  · have h := exp_i_half_shift (φ₃ - φ₂) δ
    have h1 : -(Complex.I * (((φ₂ : ℂ) - ((φ₃ : ℂ) + (δ : ℂ))) / 2)) =
        Complex.I * ((((φ₃ - φ₂) + δ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : -(Complex.I * (((φ₂ : ℂ) - (φ₃ : ℂ)) / 2)) =
        Complex.I * (((φ₃ - φ₂) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : -(Complex.I * (((φ₂ : ℂ) - ((φ₃ : ℂ) + (Real.pi : ℂ))) / 2)) =
        Complex.I * ((((φ₃ - φ₂) + Real.pi) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h]; ring
  · have h := exp_neg_i_half_shift (φ₃ - φ₂) δ
    have h1 : Complex.I * (((φ₂ : ℂ) - ((φ₃ : ℂ) + (δ : ℂ))) / 2) =
        -Complex.I * ((((φ₃ - φ₂) + δ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : Complex.I * (((φ₂ : ℂ) - (φ₃ : ℂ)) / 2) =
        -Complex.I * (((φ₃ - φ₂) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : Complex.I * (((φ₂ : ℂ) - ((φ₃ : ℂ) + (Real.pi : ℂ))) / 2) =
        -Complex.I * ((((φ₃ - φ₂) + Real.pi) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h]; ring
  · have h := exp_neg_i_half_shift (φ₂ + φ₃) δ
    have h1 : -(Complex.I * (((φ₂ : ℂ) + ((φ₃ : ℂ) + (δ : ℂ))) / 2)) =
        -Complex.I * ((((φ₂ + φ₃) + δ) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : -(Complex.I * (((φ₂ : ℂ) + (φ₃ : ℂ)) / 2)) =
        -Complex.I * (((φ₂ + φ₃) / 2 : ℝ) : ℂ) := by push_cast; ring
    have h3 : -(Complex.I * (((φ₂ : ℂ) + ((φ₃ : ℂ) + (Real.pi : ℂ))) / 2)) =
        -Complex.I * ((((φ₂ + φ₃) + Real.pi) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, h3, h]; ring

/-- Helper: amplitude `⟨ψL | L U R | ψ₀⟩` as a linear functional of `U`. -/
private def sandwichAmp (L R : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ ψL : Fin 2 → ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  star ψL ⬝ᵥ (L * U * R).mulVec ψ₀

private lemma pureFidelity_eq_sandwichAmp_norm_sq
    (L R : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ ψL : Fin 2 → ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    pureFidelity ((L * U * R).mulVec ψ₀) ψL = ‖sandwichAmp L R ψ₀ ψL U‖ ^ 2 := by
  unfold pureFidelity sandwichAmp
  have hconj : star ((L * U * R).mulVec ψ₀) ⬝ᵥ ψL = star (star ψL ⬝ᵥ (L * U * R).mulVec ψ₀) := by
    simp [dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hconj, Complex.star_def, Complex.norm_conj]

private lemma sandwichAmp_linear_comb (L R : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ ψL : Fin 2 → ℂ)
    (a b : ℂ) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    sandwichAmp L R ψ₀ ψL (a • U + b • V) =
      a * sandwichAmp L R ψ₀ ψL U + b * sandwichAmp L R ψ₀ ψL V := by
  unfold sandwichAmp
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma hasDerivAt_sandwichAmp
    (L R : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ ψL : Fin 2 → ℂ)
    (U : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (U' : Matrix (Fin 2) (Fin 2) ℂ) (t₀ : ℝ)
    (hU : ∀ i j : Fin 2, HasDerivAt (fun t => U t i j) (U' i j) t₀) :
    HasDerivAt (fun t => sandwichAmp L R ψ₀ ψL (U t)) (sandwichAmp L R ψ₀ ψL U') t₀ := by
  have hfun : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      sandwichAmp L R ψ₀ ψL M =
        ∑ i : Fin 2, ∑ j : Fin 2,
          (∑ p : Fin 2, star (ψL p) * L p i) * (∑ q : Fin 2, R j q * ψ₀ q) * M i j := by
    intro M
    unfold sandwichAmp
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, Pi.star_apply]
    ring
  simp_rw [hfun]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  exact (hU i j).const_mul _

private lemma hasDerivAt_norm_sq_complex {z : ℝ → ℂ} {z' : ℂ} {t₀ : ℝ}
    (hz : HasDerivAt z z' t₀) :
    HasDerivAt (fun t => ‖z t‖ ^ 2) (2 * (star (z t₀) * z').re) t₀ := by
  have hre : HasDerivAt (fun t => (z t).re) z'.re t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hz
  have him : HasDerivAt (fun t => (z t).im) z'.im t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hz
  have hsq : HasDerivAt (fun t => (z t).re * (z t).re + (z t).im * (z t).im)
      (2 * (z t₀).re * z'.re + 2 * (z t₀).im * z'.im) t₀ := by
    convert (hre.mul hre).add (him.mul him) using 1
    ring
  have hnorm : (fun t => ‖z t‖ ^ 2) = (fun t => (z t).re * (z t).re + (z t).im * (z t).im) := by
    funext t
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [hnorm]
  convert hsq using 1
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma parameter_shift_algebra (z zπ : ℂ) :
    (star z * zπ).re =
      (1 / 2 : ℝ) * (‖((Real.cos (Real.pi / 4) : ℝ) : ℂ) * z +
                      ((Real.sin (Real.pi / 4) : ℝ) : ℂ) * zπ‖ ^ 2 -
                     ‖((Real.cos (-(Real.pi / 4)) : ℝ) : ℂ) * z +
                      ((Real.sin (-(Real.pi / 4)) : ℝ) : ℂ) * zπ‖ ^ 2) := by
  rw [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 / 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  nlinarith [hsq]

/-- Appendix A Eq. (31) + exact parameter-shift rule for `φ₁` in any sandwiched gate
`L * U(φ₁, φ₂, φ₃) * R`. -/
theorem hasDerivAt_fidelity_parameter_shift_phi1
    (L R : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ ψL : Fin 2 → ℂ) (φ₁ φ₂ φ₃ : ℝ) :
    HasDerivAt
      (fun t => pureFidelity ((L * su2Euler t φ₂ φ₃ * R).mulVec ψ₀) ψL)
      ((1 / 2 : ℝ) *
        (pureFidelity ((L * su2Euler (φ₁ + Real.pi / 2) φ₂ φ₃ * R).mulVec ψ₀) ψL -
         pureFidelity ((L * su2Euler (φ₁ - Real.pi / 2) φ₂ φ₃ * R).mulVec ψ₀) ψL))
      φ₁ := by
  have hz := hasDerivAt_sandwichAmp L R ψ₀ ψL (fun t => su2Euler t φ₂ φ₃)
    ((1 / 2 : ℂ) • su2Euler (φ₁ + Real.pi) φ₂ φ₃) φ₁
    (fun i j => hasDerivAt_su2Euler_phi1 φ₁ φ₂ φ₃ i j)
  have hf := hasDerivAt_norm_sq_complex hz
  have hfun : (fun t => pureFidelity ((L * su2Euler t φ₂ φ₃ * R).mulVec ψ₀) ψL) =
      (fun t => ‖sandwichAmp L R ψ₀ ψL (su2Euler t φ₂ φ₃)‖ ^ 2) := by
    funext t; exact pureFidelity_eq_sandwichAmp_norm_sq L R ψ₀ ψL _
  rw [hfun]
  convert hf using 1
  rw [pureFidelity_eq_sandwichAmp_norm_sq, pureFidelity_eq_sandwichAmp_norm_sq]
  have hplus := su2Euler_shift_phi1 φ₁ φ₂ φ₃ (Real.pi / 2)
  have hminus : su2Euler (φ₁ - Real.pi / 2) φ₂ φ₃ =
      ((Real.cos (-(Real.pi / 2) / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ φ₃ +
      ((Real.sin (-(Real.pi / 2) / 2) : ℝ) : ℂ) • su2Euler (φ₁ + Real.pi) φ₂ φ₃ := by
    simpa [sub_eq_add_neg] using su2Euler_shift_phi1 φ₁ φ₂ φ₃ (-(Real.pi / 2))
  rw [hplus, hminus, sandwichAmp_linear_comb, sandwichAmp_linear_comb]
  have hhalf : sandwichAmp L R ψ₀ ψL ((1 / 2 : ℂ) • su2Euler (φ₁ + Real.pi) φ₂ φ₃) =
      (1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler (φ₁ + Real.pi) φ₂ φ₃) := by
    simpa using sandwichAmp_linear_comb L R ψ₀ ψL (1 / 2 : ℂ) 0 (su2Euler (φ₁ + Real.pi) φ₂ φ₃) 0
  rw [hhalf]
  have hre : 2 * (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
      ((1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler (φ₁ + Real.pi) φ₂ φ₃))).re =
      (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
        sandwichAmp L R ψ₀ ψL (su2Euler (φ₁ + Real.pi) φ₂ φ₃)).re := by
    have hmul : star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
        ((1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler (φ₁ + Real.pi) φ₂ φ₃)) =
        ((1 / 2 : ℝ) : ℂ) * (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
          sandwichAmp L R ψ₀ ψL (su2Euler (φ₁ + Real.pi) φ₂ φ₃)) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]; ring
  rw [hre]
  have hp : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hm : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  rw [hp, hm]
  exact (parameter_shift_algebra _ _).symm

/-- Appendix A Eq. (31) + exact parameter-shift rule for `φ₂`. -/
theorem hasDerivAt_fidelity_parameter_shift_phi2
    (L R : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ ψL : Fin 2 → ℂ) (φ₁ φ₂ φ₃ : ℝ) :
    HasDerivAt
      (fun t => pureFidelity ((L * su2Euler φ₁ t φ₃ * R).mulVec ψ₀) ψL)
      ((1 / 2 : ℝ) *
        (pureFidelity ((L * su2Euler φ₁ (φ₂ + Real.pi / 2) φ₃ * R).mulVec ψ₀) ψL -
         pureFidelity ((L * su2Euler φ₁ (φ₂ - Real.pi / 2) φ₃ * R).mulVec ψ₀) ψL))
      φ₂ := by
  have hz := hasDerivAt_sandwichAmp L R ψ₀ ψL (fun t => su2Euler φ₁ t φ₃)
    ((1 / 2 : ℂ) • su2Euler φ₁ (φ₂ + Real.pi) φ₃) φ₂
    (fun i j => hasDerivAt_su2Euler_phi2 φ₁ φ₂ φ₃ i j)
  have hf := hasDerivAt_norm_sq_complex hz
  have hfun : (fun t => pureFidelity ((L * su2Euler φ₁ t φ₃ * R).mulVec ψ₀) ψL) =
      (fun t => ‖sandwichAmp L R ψ₀ ψL (su2Euler φ₁ t φ₃)‖ ^ 2) := by
    funext t; exact pureFidelity_eq_sandwichAmp_norm_sq L R ψ₀ ψL _
  rw [hfun]
  convert hf using 1
  rw [pureFidelity_eq_sandwichAmp_norm_sq, pureFidelity_eq_sandwichAmp_norm_sq]
  have hplus := su2Euler_shift_phi2 φ₁ φ₂ φ₃ (Real.pi / 2)
  have hminus : su2Euler φ₁ (φ₂ - Real.pi / 2) φ₃ =
      ((Real.cos (-(Real.pi / 2) / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ φ₃ +
      ((Real.sin (-(Real.pi / 2) / 2) : ℝ) : ℂ) • su2Euler φ₁ (φ₂ + Real.pi) φ₃ := by
    simpa [sub_eq_add_neg] using su2Euler_shift_phi2 φ₁ φ₂ φ₃ (-(Real.pi / 2))
  rw [hplus, hminus, sandwichAmp_linear_comb, sandwichAmp_linear_comb]
  have hhalf : sandwichAmp L R ψ₀ ψL ((1 / 2 : ℂ) • su2Euler φ₁ (φ₂ + Real.pi) φ₃) =
      (1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler φ₁ (φ₂ + Real.pi) φ₃) := by
    simpa using sandwichAmp_linear_comb L R ψ₀ ψL (1 / 2 : ℂ) 0 (su2Euler φ₁ (φ₂ + Real.pi) φ₃) 0
  rw [hhalf]
  have hre : 2 * (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
      ((1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler φ₁ (φ₂ + Real.pi) φ₃))).re =
      (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
        sandwichAmp L R ψ₀ ψL (su2Euler φ₁ (φ₂ + Real.pi) φ₃)).re := by
    have hmul : star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
        ((1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler φ₁ (φ₂ + Real.pi) φ₃)) =
        ((1 / 2 : ℝ) : ℂ) * (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
          sandwichAmp L R ψ₀ ψL (su2Euler φ₁ (φ₂ + Real.pi) φ₃)) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]; ring
  rw [hre]
  have hp : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hm : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  rw [hp, hm]
  exact (parameter_shift_algebra _ _).symm

/-- Appendix A Eq. (31) + exact parameter-shift rule for `φ₃`. -/
theorem hasDerivAt_fidelity_parameter_shift_phi3
    (L R : Matrix (Fin 2) (Fin 2) ℂ) (ψ₀ ψL : Fin 2 → ℂ) (φ₁ φ₂ φ₃ : ℝ) :
    HasDerivAt
      (fun t => pureFidelity ((L * su2Euler φ₁ φ₂ t * R).mulVec ψ₀) ψL)
      ((1 / 2 : ℝ) *
        (pureFidelity ((L * su2Euler φ₁ φ₂ (φ₃ + Real.pi / 2) * R).mulVec ψ₀) ψL -
         pureFidelity ((L * su2Euler φ₁ φ₂ (φ₃ - Real.pi / 2) * R).mulVec ψ₀) ψL))
      φ₃ := by
  have hz := hasDerivAt_sandwichAmp L R ψ₀ ψL (fun t => su2Euler φ₁ φ₂ t)
    ((1 / 2 : ℂ) • su2Euler φ₁ φ₂ (φ₃ + Real.pi)) φ₃
    (fun i j => hasDerivAt_su2Euler_phi3 φ₁ φ₂ φ₃ i j)
  have hf := hasDerivAt_norm_sq_complex hz
  have hfun : (fun t => pureFidelity ((L * su2Euler φ₁ φ₂ t * R).mulVec ψ₀) ψL) =
      (fun t => ‖sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ t)‖ ^ 2) := by
    funext t; exact pureFidelity_eq_sandwichAmp_norm_sq L R ψ₀ ψL _
  rw [hfun]
  convert hf using 1
  rw [pureFidelity_eq_sandwichAmp_norm_sq, pureFidelity_eq_sandwichAmp_norm_sq]
  have hplus := su2Euler_shift_phi3 φ₁ φ₂ φ₃ (Real.pi / 2)
  have hminus : su2Euler φ₁ φ₂ (φ₃ - Real.pi / 2) =
      ((Real.cos (-(Real.pi / 2) / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ φ₃ +
      ((Real.sin (-(Real.pi / 2) / 2) : ℝ) : ℂ) • su2Euler φ₁ φ₂ (φ₃ + Real.pi) := by
    simpa [sub_eq_add_neg] using su2Euler_shift_phi3 φ₁ φ₂ φ₃ (-(Real.pi / 2))
  rw [hplus, hminus, sandwichAmp_linear_comb, sandwichAmp_linear_comb]
  have hhalf : sandwichAmp L R ψ₀ ψL ((1 / 2 : ℂ) • su2Euler φ₁ φ₂ (φ₃ + Real.pi)) =
      (1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ (φ₃ + Real.pi)) := by
    simpa using sandwichAmp_linear_comb L R ψ₀ ψL (1 / 2 : ℂ) 0 (su2Euler φ₁ φ₂ (φ₃ + Real.pi)) 0
  rw [hhalf]
  have hre : 2 * (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
      ((1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ (φ₃ + Real.pi)))).re =
      (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
        sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ (φ₃ + Real.pi))).re := by
    have hmul : star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
        ((1 / 2 : ℂ) * sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ (φ₃ + Real.pi))) =
        ((1 / 2 : ℝ) : ℂ) * (star (sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ φ₃)) *
          sandwichAmp L R ψ₀ ψL (su2Euler φ₁ φ₂ (φ₃ + Real.pi))) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]; ring
  rw [hre]
  have hp : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hm : -(Real.pi / 2) / 2 = -(Real.pi / 4) := by ring
  rw [hp, hm]
  exact (parameter_shift_algebra _ _).symm

/-- Multi-layer exact parameter-shift rule (Appendix A Eqs. 31–32): for any layer `k : Fin N`
and coordinate `c : Fin 3`, the partial derivative of output fidelity with respect to angle
`φ k c` equals `(1/2)(F(φ + (π/2) e_{k,c}) - F(φ - (π/2) e_{k,c}))`. -/
theorem reuploadCircuit_fidelity_parameter_shift
    (N : ℕ) (k : Fin N) (c : Fin 3) (φ : Fin N → Fin 3 → ℝ) (ψ₀ ψL : Fin 2 → ℂ) :
    HasDerivAt
      (fun t => pureFidelity ((reuploadCircuit N
        (Function.update φ k (Function.update (φ k) c t))).mulVec ψ₀) ψL)
      ((1 / 2 : ℝ) *
        (pureFidelity ((reuploadCircuit N
          (Function.update φ k (Function.update (φ k) c (φ k c + Real.pi / 2)))).mulVec ψ₀) ψL -
         pureFidelity ((reuploadCircuit N
          (Function.update φ k (Function.update (φ k) c (φ k c - Real.pi / 2)))).mulVec ψ₀) ψL))
      (φ k c) := by
  obtain ⟨L, R, _, _, hsplit⟩ := reuploadCircuit_split N k φ
  have hrewrite : ∀ t : ℝ,
      reuploadCircuit N (Function.update φ k (Function.update (φ k) c t)) =
        L * su2Euler (Function.update (φ k) c t 0)
                     (Function.update (φ k) c t 1)
                     (Function.update (φ k) c t 2) * R :=
    fun t => hsplit (Function.update (φ k) c t)
  simp_rw [hrewrite]
  fin_cases c
  · simpa [Function.update] using
      hasDerivAt_fidelity_parameter_shift_phi1 L R ψ₀ ψL (φ k 0) (φ k 1) (φ k 2)
  · simpa [Function.update] using
      hasDerivAt_fidelity_parameter_shift_phi2 L R ψ₀ ψL (φ k 0) (φ k 1) (φ k 2)
  · simpa [Function.update] using
      hasDerivAt_fidelity_parameter_shift_phi3 L R ψ₀ ψL (φ k 0) (φ k 1) (φ k 2)

/-- Appendix A Eq. (28) affine weight/bias gradient rule: for an affine angle `t ↦ θ + w * x`,
the derivative with respect to the weight `w` equals `x` times the parameter-shift gradient
with respect to the bias `θ`, and the single-sample squared fidelity loss `(1/2)(1 - F)²`
has derivative `-(1 - F) · ∂F`. -/
theorem affine_fidelity_loss_hasDerivAt_weight
    (N : ℕ) (k : Fin N) (c : Fin 3) (φ : Fin N → Fin 3 → ℝ)
    (ψ₀ ψL : Fin 2 → ℂ) (θ w x : ℝ) (hφ : φ k c = θ + w * x) :
    let F : ℝ → ℝ := fun u =>
      pureFidelity ((reuploadCircuit N
        (Function.update φ k (Function.update (φ k) c u))).mulVec ψ₀) ψL
    let dF : ℝ := (1 / 2 : ℝ) * (F (θ + w * x + Real.pi / 2) - F (θ + w * x - Real.pi / 2))
    HasDerivAt (fun w' => (1 / 2 : ℝ) * (1 - F (θ + w' * x)) ^ 2)
      (-(1 - F (θ + w * x)) * (dF * x)) w := by
  intro F dF
  have hF : HasDerivAt F dF (θ + w * x) := by
    simpa [F, dF, hφ] using reuploadCircuit_fidelity_parameter_shift N k c φ ψ₀ ψL
  have hlin : HasDerivAt (fun w' : ℝ => θ + w' * x) x w := by
    simpa using ((hasDerivAt_id w).mul_const x).const_add θ
  have hcomp : HasDerivAt (fun w' => F (θ + w' * x)) (dF * x) w := by
    simpa [Function.comp_def] using hF.comp w hlin
  have hsub : HasDerivAt (fun w' => 1 - F (θ + w' * x)) (-(dF * x)) w := by
    have h := (hasDerivAt_const w (1 : ℝ)).sub hcomp
    convert h using 1
    ring
  have hsq : HasDerivAt (fun w' => (1 - F (θ + w' * x)) ^ 2)
      (2 * (1 - F (θ + w * x)) * (-(dF * x))) w := by
    have hm := hsub.mul hsub
    have hfun : (fun w' => (1 - F (θ + w' * x)) ^ 2) =
        (fun w' => (1 - F (θ + w' * x)) * (1 - F (θ + w' * x))) := by
      funext w'; ring
    rw [hfun]
    convert hm using 1
    ring
  convert hsq.const_mul (1 / 2 : ℝ) using 1
  ring

end QatlibQuantumMachineLearning.Papers.DataReupload19
