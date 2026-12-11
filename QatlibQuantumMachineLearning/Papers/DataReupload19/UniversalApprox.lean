module

public import QatlibQuantumMachineLearning.Papers.DataReupload19.SU2Geometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Rigorous universal approximation theorem for single-qubit data re-uploading

Formalizes Section 3 (Eqs. 10–11, 17–23) of Pérez-Salinas, Cervera-Lierta, Gil-Fuster, and
Latorre (arXiv:1907.02085v3) **without** heuristic BCH approximations:
- Multivariate real cosine polynomials `evalCosPoly` form a point-separating subalgebra of
  `C([0,1]^m, ℝ)`, giving a rigorous Hornik-style trigonometric universal approximation theorem
  via Mathlib's Stone–Weierstrass theorem (`hornik_cosine_uat`);
- Elementary exact single-qubit paired cosine block
  `pairedCosBlock φ t = R_z(φ) R_x(t/2) R_z(-2φ) R_x(t/2) R_z(φ)` whose `σ_y` error vanishes
  identically and whose Frobenius distance to `R_x(t cos φ)` is uniformly bounded by `2 t²`;
- Unitary-invariant Frobenius norm telescoping yielding uniform `O(1/r)` convergence of
  `r`-step single-qubit affine data-reuploading `su2Euler` circuits to `R_x(p(x))` across all
  `x ∈ ℝ^m`;
- Rigorous single-qubit data-reuploading Universal Approximation Theorems:
  1. Unweighted fidelity `F(U(x)|0⟩, |0⟩)` uniformly approximates every continuous
     `f : [0,1]^m → [0,1]` (`single_qubit_reupload_uat_unit_interval`);
  2. Weighted fidelity `α · F(U(x)|0⟩, |0⟩) + β` uniformly approximates every continuous
     `f : [0,1]^m → ℝ` (`single_qubit_reupload_uat_real`).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.DataReupload19

open scoped Matrix ComplexConjugate

/-! ## Elementary trig bounds and exact `su2Euler` realizations of `rotX` and `rotZ` -/

/-- `rotZ φ` is an exact instance of `su2Euler 0 (-φ) 0`. -/
theorem rotZ_eq_su2Euler (φ : ℝ) : rotZ φ = su2Euler 0 (-φ) 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotZ, su2Euler]
  · congr 1; ring
  · congr 1; ring

/-- `rotX θ` is an exact instance of `su2Euler θ (-π/2) (π/2)`. -/
theorem rotX_eq_su2Euler (θ : ℝ) : rotX θ = su2Euler θ (-(Real.pi / 2)) (Real.pi / 2) := by
  have hexpP : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hexpN : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotX, su2Euler]
  · have harg : -(Complex.I * ((-(↑Real.pi / 2) - ↑Real.pi / 2) / 2)) =
        Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, hexpP]; ring
  · have harg : Complex.I * ((-(↑Real.pi / 2) - ↑Real.pi / 2) / 2) =
        -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [harg, hexpN]; ring

/-- Elementary bound `|1 - cos u| ≤ u²` for all real `u`. -/
theorem abs_one_sub_cos_le_sq (u : ℝ) : |1 - Real.cos u| ≤ u ^ 2 := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul (u / 2)
    have htrig := Real.cos_sq_add_sin_sq (u / 2)
    have hmul : 2 * (u / 2) = u := by ring
    rw [hmul] at this
    linarith
  rw [h1, abs_of_nonneg (by positivity)]
  have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  nlinarith

/-- Elementary bound `|sin u - u| ≤ u²` for all real `u`. -/
theorem abs_sin_sub_self_le_sq (u : ℝ) : |Real.sin u - u| ≤ u ^ 2 := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 2 := by
    intro x hx
    have h1 : 0 ≤ x - Real.sin x := by
      have hm : MonotoneOn (fun t => t - Real.sin t) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (continuous_id.sub Real.continuous_sin).continuousOn
        · exact ((differentiable_id.sub Real.differentiable_sin).differentiableOn)
        · intro t _
          have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
            (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
          rw [hd.deriv]
          linarith [Real.cos_le_one t]
      have := hm (Set.mem_Ici.mpr le_rfl) hx hx
      simpa using this
    have h2 : x - Real.sin x ≤ x ^ 2 := by
      have hm1 : MonotoneOn (fun t => 2 * t - 1 + Real.cos t) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (((continuous_const.mul continuous_id).sub continuous_const).add
            Real.continuous_cos).continuousOn
        · exact (((differentiable_const _).mul differentiable_id).sub
            (differentiable_const _)).add Real.differentiable_cos |>.differentiableOn
        · intro t _
          have hd : HasDerivAt (fun s => 2 * s - 1 + Real.cos s) (2 - Real.sin t) t := by
            have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
              simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1
            have hadd : HasDerivAt (fun s => 2 * s - 1 + Real.cos s) (2 + -Real.sin t) t :=
              hlin.add (Real.hasDerivAt_cos t)
            convert hadd using 1
          rw [hd.deriv]
          linarith [Real.sin_le_one t]
      have hm2 : MonotoneOn (fun t => t ^ 2 - (t - Real.sin t)) (Set.Ici 0) := by
        have hdiff_sq : Differentiable ℝ (fun t : ℝ => t ^ 2) := by
          have hfun : (fun t : ℝ => t ^ 2) = (fun t : ℝ => t * t) := by funext t; ring
          rw [hfun]
          exact differentiable_id.mul differentiable_id
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact ((continuous_pow 2).sub (continuous_id.sub Real.continuous_sin)).continuousOn
        · exact (hdiff_sq.sub
            (differentiable_id.sub Real.differentiable_sin)).differentiableOn
        · intro t ht
          have hd : HasDerivAt (fun s => s ^ 2 - (s - Real.sin s)) (2 * t - 1 + Real.cos t) t := by
            have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
              have hm := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
              have hfun : (fun s : ℝ => s ^ 2) = (fun s : ℝ => s * s) := by funext s; ring
              rw [hfun]
              convert hm using 1; ring
            have hlin := (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
            convert hsq.sub hlin using 1; ring
          rw [hd.deriv]
          have ht0 : 0 ≤ t := by
            rw [interior_Ici] at ht
            exact le_of_lt ht
          have := hm1 (Set.mem_Ici.mpr le_rfl) ht0 ht0
          simpa using this
      have := hm2 (Set.mem_Ici.mpr le_rfl) hx hx
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Real.sin_zero,
        sub_zero] at this
      linarith
    exact ⟨h1, h2⟩
  rcases le_total 0 u with hu | hu
  · obtain ⟨h1, h2⟩ := hnonneg u hu
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hnonneg (-u) (neg_nonneg.mpr hu)
    rw [Real.sin_neg] at h1 h2
    rw [abs_le]
    constructor <;> nlinarith

/-! ## Frobenius norm on `2 × 2` complex matrices and unitary telescoping -/

/-- Frobenius (Hilbert–Schmidt) norm `‖A‖_F = √(∑_{i,j} |A_{ij}|²)` on `2 × 2` matrices. -/
noncomputable def frobNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2)

/-- `frobNorm` is nonnegative. -/
theorem frobNorm_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Entrywise bound `‖A i j‖ ≤ frobNorm A`. -/
theorem norm_entry_le_frobNorm (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ‖A i j‖ ≤ frobNorm A := by
  unfold frobNorm
  have hle : ‖A i j‖ ^ 2 ≤ ∑ a : Fin 2, ∑ b : Fin 2, ‖A a b‖ ^ 2 := by
    have hrow : ‖A i j‖ ^ 2 ≤ ∑ b : Fin 2, ‖A i b‖ ^ 2 :=
      Finset.single_le_sum (f := fun b => ‖A i b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact le_trans hrow
      (Finset.single_le_sum (f := fun a => ∑ b : Fin 2, ‖A a b‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  calc
    ‖A i j‖ = Real.sqrt (‖A i j‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (∑ a : Fin 2, ∑ b : Fin 2, ‖A a b‖ ^ 2) := Real.sqrt_le_sqrt hle

/-- If every entry of `A` has norm at most `M ≥ 0`, then `frobNorm A ≤ 2 * M`. -/
theorem frobNorm_le_two_mul_of_entry_le {A : Matrix (Fin 2) (Fin 2) ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j : Fin 2, ‖A i j‖ ≤ M) :
    frobNorm A ≤ 2 * M := by
  unfold frobNorm
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 ≤ (2 * M) ^ 2 := by
    simp only [Fin.sum_univ_two]
    have h00 : ‖A 0 0‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA 0 0) 2
    have h01 : ‖A 0 1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA 0 1) 2
    have h10 : ‖A 1 0‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA 1 0) 2
    have h11 : ‖A 1 1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA 1 1) 2
    nlinarith
  calc
    Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2)
      ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * M := Real.sqrt_sq (by linarith)

/-- Triangle inequality for the `2 × 2` Frobenius norm. -/
theorem frobNorm_add_le (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  unfold frobNorm
  set SA := ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2
  set SB := ∑ i : Fin 2, ∑ j : Fin 2, ‖B i j‖ ^ 2
  set SC := ∑ i : Fin 2, ∑ j : Fin 2, ‖(A + B) i j‖ ^ 2
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hCS : (∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ * ‖B i j‖) ^ 2 ≤ SA * SB := by
    simp only [SA, SB, Fin.sum_univ_two]
    nlinarith [sq_nonneg (‖A 0 0‖ * ‖B 0 1‖ - ‖A 0 1‖ * ‖B 0 0‖),
               sq_nonneg (‖A 0 0‖ * ‖B 1 0‖ - ‖A 1 0‖ * ‖B 0 0‖),
               sq_nonneg (‖A 0 0‖ * ‖B 1 1‖ - ‖A 1 1‖ * ‖B 0 0‖),
               sq_nonneg (‖A 0 1‖ * ‖B 1 0‖ - ‖A 1 0‖ * ‖B 0 1‖),
               sq_nonneg (‖A 0 1‖ * ‖B 1 1‖ - ‖A 1 1‖ * ‖B 0 1‖),
               sq_nonneg (‖A 1 0‖ * ‖B 1 1‖ - ‖A 1 1‖ * ‖B 1 0‖)]
  have hCS' : ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ * ‖B i j‖ ≤ Real.sqrt SA * Real.sqrt SB := by
    rw [← Real.sqrt_mul hSA]
    exact Real.le_sqrt_of_sq_le hCS
  have hSC : SC ≤ (Real.sqrt SA + Real.sqrt SB) ^ 2 := by
    have htri : SC ≤ SA + SB + 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ * ‖B i j‖ := by
      simp only [SC, SA, SB, Fin.sum_univ_two, Matrix.add_apply]
      have h00 : ‖A 0 0 + B 0 0‖ ^ 2 ≤ (‖A 0 0‖ + ‖B 0 0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have h01 : ‖A 0 1 + B 0 1‖ ^ 2 ≤ (‖A 0 1‖ + ‖B 0 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have h10 : ‖A 1 0 + B 1 0‖ ^ 2 ≤ (‖A 1 0‖ + ‖B 1 0‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have h11 : ‖A 1 1 + B 1 1‖ ^ 2 ≤ (‖A 1 1‖ + ‖B 1 1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      linarith
    have hsqA : Real.sqrt SA ^ 2 = SA := Real.sq_sqrt hSA
    have hsqB : Real.sqrt SB ^ 2 = SB := Real.sq_sqrt hSB
    nlinarith
  calc
    Real.sqrt SC ≤ Real.sqrt ((Real.sqrt SA + Real.sqrt SB) ^ 2) := Real.sqrt_le_sqrt hSC
    _ = Real.sqrt SA + Real.sqrt SB :=
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma frobNorm_sq_eq_col_sum (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 =
      ∑ j : Fin 2, (star (fun i => A i j) ⬝ᵥ (fun i => A i j)).re := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Complex.star_def, Complex.add_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-- Left unitary invariance of the Frobenius norm. -/
theorem frobNorm_mul_unitary_left {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNorm (U * A) = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [frobNorm_sq_eq_col_sum, frobNorm_sq_eq_col_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : (fun i => (U * A) i j) = U.mulVec (fun i => A i j) := by
    ext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hcol, unitary_dotProduct hU]

/-- Conjugate-transpose invariance of the Frobenius norm. -/
theorem frobNorm_conjTranspose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNorm Aᴴ = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply]

/-- Right unitary invariance of the Frobenius norm. -/
theorem frobNorm_mul_unitary_right {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    frobNorm (A * U) = frobNorm A := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hU
  calc
    frobNorm (A * U) = frobNorm ((A * U)ᴴ) := (frobNorm_conjTranspose _).symm
    _ = frobNorm (Uᴴ * Aᴴ) := by rw [Matrix.conjTranspose_mul]
    _ = frobNorm Aᴴ := frobNorm_mul_unitary_left hUstar Aᴴ
    _ = frobNorm A := frobNorm_conjTranspose A

/-- Unitary product stability: `‖A₁ A₂ - B₁ B₂‖_F ≤ ‖A₁ - B₁‖_F + ‖A₂ - B₂‖_F`. -/
theorem frobNorm_mul_sub_mul_le {A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hA₁ : A₁ ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB₂ : B₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    frobNorm (A₁ * A₂ - B₁ * B₂) ≤ frobNorm (A₁ - B₁) + frobNorm (A₂ - B₂) := by
  have hdecomp : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * B₂ + A₁ * (A₂ - B₂) := by
    simp [Matrix.sub_mul, Matrix.mul_sub]
  rw [hdecomp]
  calc
    frobNorm ((A₁ - B₁) * B₂ + A₁ * (A₂ - B₂))
      ≤ frobNorm ((A₁ - B₁) * B₂) + frobNorm (A₁ * (A₂ - B₂)) := frobNorm_add_le _ _
    _ = frobNorm (A₁ - B₁) + frobNorm (A₂ - B₂) := by
        rw [frobNorm_mul_unitary_right hB₂, frobNorm_mul_unitary_left hA₁]

/-- Unitary power telescoping: `‖A^r - B^r‖_F ≤ r · ‖A - B‖_F`. -/
theorem frobNorm_pow_sub_pow_le {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ) (r : ℕ) :
    frobNorm (A ^ r - B ^ r) ≤ (r : ℝ) * frobNorm (A - B) := by
  induction r with
  | zero =>
      simp [frobNorm]
  | succ r ih =>
      have hBr : B ^ r ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.pow_mem _ hB r
      rw [pow_succ', pow_succ']
      calc
        frobNorm (A * A ^ r - B * B ^ r)
          ≤ frobNorm (A - B) + frobNorm (A ^ r - B ^ r) := frobNorm_mul_sub_mul_le hA hBr
        _ ≤ frobNorm (A - B) + (r : ℝ) * frobNorm (A - B) := add_le_add le_rfl ih
        _ = ((r + 1 : ℕ) : ℝ) * frobNorm (A - B) := by push_cast; ring

/-- Unitary Frobenius distance controls `|0⟩`-fidelity differences with Lipschitz constant `2`. -/
theorem abs_pureFidelity_ket0_sub_le {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    |pureFidelity (U.mulVec ket0) ket0 - pureFidelity (V.mulVec ket0) ket0| ≤
      2 * frobNorm (U - V) := by
  have hF : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, pureFidelity (M.mulVec ket0) ket0 = ‖M 0 0‖ ^ 2 := by
    intro M
    unfold pureFidelity
    simp [ket0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hbound : ∀ M : Matrix (Fin 2) (Fin 2) ℂ,
      M ∈ Matrix.unitaryGroup (Fin 2) ℂ → ‖M 0 0‖ ≤ 1 := by
    intro M hM
    have hdot : star (M.mulVec ket0) ⬝ᵥ M.mulVec ket0 = 1 := by
      rw [unitary_dotProduct hM, ket0_norm]
    have hre := congrArg Complex.re hdot
    simp only [ket0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero,
      Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at hre
    have hsq : ‖M 0 0‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [sq_nonneg (M 1 0).re, sq_nonneg (M 1 0).im]
    nlinarith [norm_nonneg (M 0 0)]
  rw [hF U, hF V]
  have h1 : ‖U 0 0‖ ≤ 1 := hbound U hU
  have h2 : ‖V 0 0‖ ≤ 1 := hbound V hV
  have hdiff : |‖U 0 0‖ ^ 2 - ‖V 0 0‖ ^ 2| = (‖U 0 0‖ + ‖V 0 0‖) * |‖U 0 0‖ - ‖V 0 0‖| := by
    rw [show ‖U 0 0‖ ^ 2 - ‖V 0 0‖ ^ 2 = (‖U 0 0‖ + ‖V 0 0‖) * (‖U 0 0‖ - ‖V 0 0‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hdiff]
  have hsub : |‖U 0 0‖ - ‖V 0 0‖| ≤ ‖(U - V) 0 0‖ := by
    simpa [Matrix.sub_apply] using abs_norm_sub_norm_le (U 0 0) (V 0 0)
  have hentry : ‖(U - V) 0 0‖ ≤ frobNorm (U - V) := norm_entry_le_frobNorm (U - V) 0 0
  nlinarith [abs_nonneg (‖U 0 0‖ - ‖V 0 0‖), frobNorm_nonneg (U - V)]

/-! ## Paired cosine block and uniform `O(1/r)` Trotter approximation -/

/-- Exact paired cosine gate block `R_z(φ) R_x(t/2) R_z(-2φ) R_x(t/2) R_z(φ)` whose `σ_y` term
cancels identically, approximating `R_x(t cos φ)` to second order `O(t²)`. -/
noncomputable def pairedCosBlock (φ t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  rotZ φ * rotX (t / 2) * rotZ (-2 * φ) * rotX (t / 2) * rotZ φ

/-- `pairedCosBlock φ t` is unitary for all real `φ, t`. -/
theorem pairedCosBlock_mem_unitaryGroup (φ t : ℝ) :
    pairedCosBlock φ t ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  unfold pairedCosBlock
  exact Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _ (rotZ_mem_unitaryGroup φ) (rotX_mem_unitaryGroup (t / 2)))
        (rotZ_mem_unitaryGroup (-2 * φ)))
      (rotX_mem_unitaryGroup (t / 2)))
    (rotZ_mem_unitaryGroup φ)

private lemma pairedCosBlock_entries (φ t : ℝ) :
    pairedCosBlock φ t =
      !![(Real.cos (t / 4) : ℂ) ^ 2 -
           (Real.sin (t / 4) : ℂ) ^ 2 * Complex.exp (-Complex.I * ((2 * φ : ℝ) : ℂ)),
         -Complex.I * ((Real.sin (t / 2) * Real.cos φ : ℝ) : ℂ);
         -Complex.I * ((Real.sin (t / 2) * Real.cos φ : ℝ) : ℂ),
         (Real.cos (t / 4) : ℂ) ^ 2 -
           (Real.sin (t / 4) : ℂ) ^ 2 * Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ))] := by
  have hcos_exp :
      Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-Complex.I * (φ : ℂ)) =
        2 * (Real.cos φ : ℂ) := by
    have h1 : Complex.exp (Complex.I * (φ : ℂ)) =
        (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
    have h2 : Complex.exp (-Complex.I * (φ : ℂ)) =
        (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
      have : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [h1, h2]; ring
  have hsin2 : (Real.sin (t / 2) : ℂ) = 2 * (Real.sin (t / 4) : ℂ) * (Real.cos (t / 4) : ℂ) := by
    have : t / 2 = 2 * (t / 4) := by ring
    rw [this, Real.sin_two_mul]; push_cast; ring
  have hconj :
      pairedCosBlock φ t =
        (rotZ φ * rotX (t / 2) * rotZ (-φ)) * (rotZ (-φ) * rotX (t / 2) * rotZ φ) := by
    unfold pairedCosBlock
    have hsplit : rotZ (-2 * φ) = rotZ (-φ) * rotZ (-φ) := by
      rw [rotZ_mul]; congr 1; ring
    rw [hsplit]
    simp only [Matrix.mul_assoc]
  have hstep : ∀ ψ : ℝ,
      rotZ ψ * rotX (t / 2) * rotZ (-ψ) =
        !![(Real.cos (t / 4) : ℂ),
           -Complex.I * (Real.sin (t / 4) : ℂ) * Complex.exp (-Complex.I * (ψ : ℂ));
           -Complex.I * (Real.sin (t / 4) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ)),
           (Real.cos (t / 4) : ℂ)] := by
    intro ψ
    have hdiv : t / 2 / 2 = t / 4 := by ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotZ, rotX, Matrix.mul_apply,
        Fin.sum_univ_two, hdiv]
    · rw [mul_right_comm, ← Complex.exp_add]
      have : -(Complex.I * (↑ψ / 2)) + -(Complex.I * (-↑ψ / 2)) = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
    · rw [mul_right_comm, ← Complex.exp_add]
      have : -(Complex.I * (↑ψ / 2)) + Complex.I * (-↑ψ / 2) = -(Complex.I * ↑ψ) := by ring
      rw [this]; ring
    · rw [mul_right_comm, ← Complex.exp_add]
      have : Complex.I * (↑ψ / 2) + -(Complex.I * (-↑ψ / 2)) = Complex.I * ↑ψ := by ring
      rw [this]; ring
    · rw [mul_right_comm, ← Complex.exp_add]
      have : Complex.I * (↑ψ / 2) + Complex.I * (-↑ψ / 2) = 0 := by ring
      rw [this, Complex.exp_zero, one_mul]
  have hstepNeg :
      rotZ (-φ) * rotX (t / 2) * rotZ φ =
        !![(Real.cos (t / 4) : ℂ),
           -Complex.I * (Real.sin (t / 4) : ℂ) * Complex.exp (Complex.I * (φ : ℂ));
           -Complex.I * (Real.sin (t / 4) : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)),
           (Real.cos (t / 4) : ℂ)] := by
    simpa [neg_neg] using hstep (-φ)
  rw [hconj, hstep φ, hstepNeg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Matrix.mul_apply, Fin.sum_univ_two]
  · have hexp : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (-(Complex.I * (φ : ℂ))) =
        Complex.exp (-(Complex.I * (2 * (φ : ℂ)))) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination
      (Real.sin (t / 4) : ℂ) ^ 2 * Complex.exp (-(Complex.I * (φ : ℂ))) ^ 2 * Complex.I_sq -
      (Real.sin (t / 4) : ℂ) ^ 2 * hexp
  · have hsum : Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))) =
        2 * (Real.cos φ : ℂ) := by simpa [neg_mul] using hcos_exp
    linear_combination -Complex.I * (Real.sin (t / 4) : ℂ) * (Real.cos (t / 4) : ℂ) * hsum -
      Complex.I * (Real.cos φ : ℂ) * hsin2.symm
  · have hsum : Complex.exp (Complex.I * (φ : ℂ)) + Complex.exp (-(Complex.I * (φ : ℂ))) =
        2 * (Real.cos φ : ℂ) := by simpa [neg_mul] using hcos_exp
    linear_combination -Complex.I * (Real.sin (t / 4) : ℂ) * (Real.cos (t / 4) : ℂ) * hsum -
      Complex.I * (Real.cos φ : ℂ) * hsin2.symm
  · have hexp : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) =
        Complex.exp (Complex.I * (2 * (φ : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; ring
    linear_combination
      (Real.sin (t / 4) : ℂ) ^ 2 * Complex.exp (Complex.I * (φ : ℂ)) ^ 2 * Complex.I_sq -
      (Real.sin (t / 4) : ℂ) ^ 2 * hexp

/-- Uniform second-order Frobenius error bound for the paired cosine block:
`‖pairedCosBlock φ t - R_x(t cos φ)‖_F ≤ 2 t²` for all `φ, t ∈ ℝ`. -/
theorem frobNorm_pairedCosBlock_sub_rotX (φ t : ℝ) :
    frobNorm (pairedCosBlock φ t - rotX (t * Real.cos φ)) ≤ 2 * t ^ 2 := by
  have hcos_le : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
  have hsin_q : Real.sin (t / 4) ^ 2 ≤ (t / 4) ^ 2 := by
    rw [← sq_abs (Real.sin (t / 4)), ← sq_abs (t / 4)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  have hdiag : ∀ s : ℝ,
      ‖((Real.cos (t / 4) : ℂ) ^ 2 -
          (Real.sin (t / 4) : ℂ) ^ 2 * Complex.exp (Complex.I * (s : ℂ))) -
        (Real.cos (t * Real.cos φ / 2) : ℂ)‖ ≤ t ^ 2 := by
    intro s
    have hsplit :
        ((Real.cos (t / 4) : ℂ) ^ 2 -
            (Real.sin (t / 4) : ℂ) ^ 2 * Complex.exp (Complex.I * (s : ℂ))) -
          (Real.cos (t * Real.cos φ / 2) : ℂ) =
        ((1 - Real.cos (t * Real.cos φ / 2) : ℝ) : ℂ) -
        ((Real.sin (t / 4) ^ 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (s : ℂ))) := by
      have htrig : (Real.cos (t / 4) : ℂ) ^ 2 = 1 - (Real.sin (t / 4) : ℂ) ^ 2 := by
        have h : (Real.cos (t / 4) : ℂ) ^ 2 + (Real.sin (t / 4) : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.cos_sq_add_sin_sq (t / 4)
        linear_combination h
      rw [htrig]; push_cast; ring
    rw [hsplit]
    have hexp : ‖Complex.exp (Complex.I * (s : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖((1 - Real.cos (t * Real.cos φ / 2) : ℝ) : ℂ)‖ ≤ (t * Real.cos φ / 2) ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_one_sub_cos_le_sq _
    have h1' : (t * Real.cos φ / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      have hcsq : Real.cos φ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcos_le]
      nlinarith [sq_nonneg t]
    have h2 : ‖((Real.sin (t / 4) ^ 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (s : ℂ)))‖ ≤
        2 * Real.sin (t / 4) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have htri : ‖(1 : ℂ) + Complex.exp (Complex.I * (s : ℂ))‖ ≤ 2 := by
        calc
          ‖(1 : ℂ) + Complex.exp (Complex.I * (s : ℂ))‖
            ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (s : ℂ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_one, hexp]; norm_num
      nlinarith [sq_nonneg (Real.sin (t / 4))]
    calc
      ‖((1 - Real.cos (t * Real.cos φ / 2) : ℝ) : ℂ) -
          ((Real.sin (t / 4) ^ 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (s : ℂ)))‖
        ≤ ‖((1 - Real.cos (t * Real.cos φ / 2) : ℝ) : ℂ)‖ +
          ‖((Real.sin (t / 4) ^ 2 : ℝ) : ℂ) * (1 + Complex.exp (Complex.I * (s : ℂ)))‖ :=
            norm_sub_le _ _
      _ ≤ (t / 2) ^ 2 + 2 * (t / 4) ^ 2 := by linarith
      _ ≤ t ^ 2 := by nlinarith
  have hoff :
      ‖-Complex.I * ((Real.sin (t / 2) * Real.cos φ : ℝ) : ℂ) -
        -Complex.I * (Real.sin (t * Real.cos φ / 2) : ℂ)‖ ≤ t ^ 2 := by
    have hfac :
        -Complex.I * ((Real.sin (t / 2) * Real.cos φ : ℝ) : ℂ) -
          -Complex.I * (Real.sin (t * Real.cos φ / 2) : ℂ) =
        -Complex.I * (((Real.sin (t / 2) * Real.cos φ - Real.sin (t * Real.cos φ / 2) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hfac, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hsplit :
        Real.sin (t / 2) * Real.cos φ - Real.sin (t * Real.cos φ / 2) =
          (Real.sin (t / 2) - t / 2) * Real.cos φ -
          (Real.sin (t * Real.cos φ / 2) - t * Real.cos φ / 2) := by ring
    rw [hsplit]
    have hA : |(Real.sin (t / 2) - t / 2) * Real.cos φ| ≤ (t / 2) ^ 2 := by
      rw [abs_mul]
      calc
        |Real.sin (t / 2) - t / 2| * |Real.cos φ|
          ≤ (t / 2) ^ 2 * 1 := mul_le_mul (abs_sin_sub_self_le_sq _) hcos_le (abs_nonneg _)
              (sq_nonneg _)
        _ = (t / 2) ^ 2 := mul_one _
    have hB : |Real.sin (t * Real.cos φ / 2) - t * Real.cos φ / 2| ≤ (t / 2) ^ 2 := by
      have hcsq : Real.cos φ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcos_le]
      calc
        |Real.sin (t * Real.cos φ / 2) - t * Real.cos φ / 2|
          ≤ (t * Real.cos φ / 2) ^ 2 := abs_sin_sub_self_le_sq _
        _ ≤ (t / 2) ^ 2 := by nlinarith [sq_nonneg t]
    calc
      |(Real.sin (t / 2) - t / 2) * Real.cos φ -
          (Real.sin (t * Real.cos φ / 2) - t * Real.cos φ / 2)|
        ≤ |(Real.sin (t / 2) - t / 2) * Real.cos φ| +
          |Real.sin (t * Real.cos φ / 2) - t * Real.cos φ / 2| := abs_sub _ _
      _ ≤ (t / 2) ^ 2 + (t / 2) ^ 2 := add_le_add hA hB
      _ ≤ t ^ 2 := by nlinarith
  apply frobNorm_le_two_mul_of_entry_le (sq_nonneg t)
  intro i j
  rw [Matrix.sub_apply, pairedCosBlock_entries]
  fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin, rotX]
  · have hneg : -(Complex.I * (2 * ↑φ)) = Complex.I * (((-2 * φ : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hneg]; exact hdiag (-2 * φ)
  · simpa [Complex.ofReal_mul, sub_eq_add_neg, neg_mul] using hoff
  · simpa [Complex.ofReal_mul, sub_eq_add_neg, neg_mul] using hoff
  · have hpos : Complex.I * (2 * ↑φ) = Complex.I * (((2 * φ : ℝ) : ℂ)) := by push_cast; ring
    rw [hpos]; exact hdiag (2 * φ)

/-! ## Affine single-qubit data-reuploading circuits -/

/-- A single `su2Euler` data-reuploading layer whose three Euler angles are affine functions
`bias c + ∑ i, weight c i * x i` of the input vector `x : Fin m → ℝ`. -/
structure AffineReuploadLayer (m : ℕ) where
  /-- Constant angle offsets `(θ₁, θ₂, θ₃)`. -/
  bias : Fin 3 → ℝ
  /-- Input feature weights `W_{c, i}` for each Euler angle `c : Fin 3` and coordinate `i : Fin m`. -/
  weight : Fin 3 → Fin m → ℝ

/-- Evaluate a single affine data-reuploading layer at input `x`. -/
noncomputable def evalAffineLayer {m : ℕ} (L : AffineReuploadLayer m) (x : Fin m → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  su2Euler
    (L.bias 0 + ∑ i : Fin m, L.weight 0 i * x i)
    (L.bias 1 + ∑ i : Fin m, L.weight 1 i * x i)
    (L.bias 2 + ∑ i : Fin m, L.weight 2 i * x i)

/-- Evaluate a multi-layer affine single-qubit data-reuploading circuit at input `x`. -/
noncomputable def evalAffineCircuit {m : ℕ} (layers : List (AffineReuploadLayer m))
    (x : Fin m → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (layers.map (fun L => evalAffineLayer L x)).prod

/-- Every affine single-qubit data-reuploading circuit is unitary (`∈ U(2)`). -/
theorem evalAffineCircuit_mem_unitaryGroup {m : ℕ} (layers : List (AffineReuploadLayer m))
    (x : Fin m → ℝ) :
    evalAffineCircuit layers x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  induction layers with
  | nil =>
      simp only [evalAffineCircuit, List.map_nil, List.prod_nil]
      exact Submonoid.one_mem _
  | cons L rest ih =>
      simp only [evalAffineCircuit, List.map_cons, List.prod_cons]
      exact Submonoid.mul_mem _ (su2Euler_mem_unitaryGroup _ _ _) ih

/-- Single affine layer implementing `rotZ (β + ∑ i, ω i * x i)`. -/
def rotZAffineLayer {m : ℕ} (ω : Fin m → ℝ) (β : ℝ) : AffineReuploadLayer m where
  bias := ![0, -β, 0]
  weight := ![0, fun i => -ω i, 0]

/-- Single constant affine layer implementing `rotX θ`. -/
noncomputable def rotXAffineLayer {m : ℕ} (θ : ℝ) : AffineReuploadLayer m where
  bias := ![θ, -(Real.pi / 2), Real.pi / 2]
  weight := ![0, 0, 0]

private lemma evalAffineLayer_rotZ {m : ℕ} (ω : Fin m → ℝ) (β : ℝ) (x : Fin m → ℝ) :
    evalAffineLayer (rotZAffineLayer ω β) x = rotZ ((∑ i : Fin m, ω i * x i) + β) := by
  rw [rotZ_eq_su2Euler]
  unfold evalAffineLayer rotZAffineLayer
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
    Finset.sum_neg_distrib]
  congr 1; ring

private lemma evalAffineLayer_rotX {m : ℕ} (θ : ℝ) (x : Fin m → ℝ) :
    evalAffineLayer (rotXAffineLayer θ) x = rotX θ := by
  rw [rotX_eq_su2Euler]
  unfold evalAffineLayer rotXAffineLayer
  simp

/-- 5-layer affine data-reuploading circuit implementing `pairedCosBlock ((∑ i, ω i * x i) + β) t`. -/
noncomputable def pairedCosLayers {m : ℕ} (ω : Fin m → ℝ) (β t : ℝ) :
    List (AffineReuploadLayer m) :=
  [rotZAffineLayer ω β,
   rotXAffineLayer (t / 2),
   rotZAffineLayer (fun i => -2 * ω i) (-2 * β),
   rotXAffineLayer (t / 2),
   rotZAffineLayer ω β]

private lemma evalAffineCircuit_pairedCosLayers {m : ℕ} (ω : Fin m → ℝ) (β t : ℝ) (x : Fin m → ℝ) :
    evalAffineCircuit (pairedCosLayers ω β t) x =
      pairedCosBlock ((∑ i : Fin m, ω i * x i) + β) t := by
  unfold evalAffineCircuit pairedCosLayers pairedCosBlock
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    evalAffineLayer_rotZ, evalAffineLayer_rotX, Matrix.mul_assoc]
  have h2 : (∑ i : Fin m, -2 * ω i * x i) + -2 * β = -2 * ((∑ i : Fin m, ω i * x i) + β) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2]

/-- Evaluate a real multivariate cosine polynomial `∑ (c, ω, β) ∈ terms, c cos(ω·x + β)`. -/
noncomputable def evalCosPoly {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (x : Fin m → ℝ) : ℝ :=
  (terms.map fun t => t.1 * Real.cos ((∑ i : Fin m, t.2.1 i * x i) + t.2.2)).sum

/-- One Trotter step of affine data-reuploading layers for cosine polynomial `terms` scaled by `1/r`. -/
noncomputable def trotterStepLayers {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) :
    List (AffineReuploadLayer m) :=
  terms.flatMap fun t => pairedCosLayers t.2.1 t.2.2 (t.1 / (r : ℝ))

/-- Full `r`-step Trotter data-reuploading circuit approximating `R_x(evalCosPoly terms x)`. -/
noncomputable def trotterReuploadCircuit {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) :
    List (AffineReuploadLayer m) :=
  (List.replicate r (trotterStepLayers terms r)).flatten

private lemma evalAffineCircuit_append {m : ℕ} (l₁ l₂ : List (AffineReuploadLayer m))
    (x : Fin m → ℝ) :
    evalAffineCircuit (l₁ ++ l₂) x = evalAffineCircuit l₁ x * evalAffineCircuit l₂ x := by
  unfold evalAffineCircuit
  rw [List.map_append, List.prod_append]

private lemma evalAffineCircuit_trotterStep_sub_rotX {m : ℕ}
    (terms : List (ℝ × (Fin m → ℝ) × ℝ)) (r : ℕ) (x : Fin m → ℝ) :
    frobNorm (evalAffineCircuit (trotterStepLayers terms r) x -
        rotX (evalCosPoly terms x / (r : ℝ))) ≤
      (terms.map fun t => 2 * (t.1 / (r : ℝ)) ^ 2).sum := by
  induction terms with
  | nil =>
      simp [trotterStepLayers, evalAffineCircuit, evalCosPoly, rotX_zero, frobNorm]
  | cons hd tl ih =>
      unfold trotterStepLayers
      rw [List.flatMap_cons, evalAffineCircuit_append, evalAffineCircuit_pairedCosLayers]
      have hpoly : evalCosPoly (hd :: tl) x / (r : ℝ) =
          hd.1 / (r : ℝ) * Real.cos ((∑ i : Fin m, hd.2.1 i * x i) + hd.2.2) +
            evalCosPoly tl x / (r : ℝ) := by
        unfold evalCosPoly
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [hpoly, ← rotX_mul]
      have h2 := frobNorm_pairedCosBlock_sub_rotX
        ((∑ i : Fin m, hd.2.1 i * x i) + hd.2.2) (hd.1 / (r : ℝ))
      simp only [List.map_cons, List.sum_cons]
      exact le_trans
        (frobNorm_mul_sub_mul_le
          (pairedCosBlock_mem_unitaryGroup ((∑ i : Fin m, hd.2.1 i * x i) + hd.2.2) (hd.1 / (r : ℝ)))
          (rotX_mem_unitaryGroup (evalCosPoly tl x / (r : ℝ))))
        (add_le_add h2 ih)

private lemma evalAffineCircuit_replicate_flatten {m : ℕ}
    (step : List (AffineReuploadLayer m)) (r : ℕ) (x : Fin m → ℝ) :
    evalAffineCircuit (List.replicate r step).flatten x = (evalAffineCircuit step x) ^ r := by
  induction r with
  | zero =>
      simp [evalAffineCircuit]
  | succ r ih =>
      rw [List.replicate_succ, List.flatten_cons, evalAffineCircuit_append, ih, pow_succ']

private lemma rotX_pow (θ : ℝ) (r : ℕ) : (rotX θ) ^ r = rotX ((r : ℝ) * θ) := by
  induction r with
  | zero => simp [rotX_zero]
  | succ r ih =>
      rw [pow_succ', ih, rotX_mul]
      congr 1; push_cast; ring

/-- Uniform Trotter error bound: for any cosine polynomial `terms` and step count `r ≥ 1`,
the single-qubit affine data-reuploading circuit `trotterReuploadCircuit terms r` uniformly
approximates `R_x(evalCosPoly terms x)` over all `x : Fin m → ℝ` at rate `O(1 / r)`. -/
theorem frobNorm_trotterReuploadCircuit_sub_rotX {m : ℕ}
    (terms : List (ℝ × (Fin m → ℝ) × ℝ)) {r : ℕ} (hr : 0 < r) (x : Fin m → ℝ) :
    frobNorm (evalAffineCircuit (trotterReuploadCircuit terms r) x -
        rotX (evalCosPoly terms x)) ≤
      (2 * (terms.map fun t => t.1 ^ 2).sum) / (r : ℝ) := by
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hrne : (r : ℝ) ≠ 0 := ne_of_gt hrpos
  unfold trotterReuploadCircuit
  rw [evalAffineCircuit_replicate_flatten]
  have hrot : rotX (evalCosPoly terms x) = (rotX (evalCosPoly terms x / (r : ℝ))) ^ r := by
    rw [rotX_pow]; congr 1; field_simp
  rw [hrot]
  have hpow := frobNorm_pow_sub_pow_le
    (evalAffineCircuit_mem_unitaryGroup (trotterStepLayers terms r) x)
    (rotX_mem_unitaryGroup (evalCosPoly terms x / (r : ℝ))) r
  have hstep := evalAffineCircuit_trotterStep_sub_rotX terms r x
  have hsum_eq : ∀ l : List (ℝ × (Fin m → ℝ) × ℝ),
      (l.map fun t => 2 * (t.1 / (r : ℝ)) ^ 2).sum =
        (2 * (l.map fun t => t.1 ^ 2).sum) / (r : ℝ) ^ 2 := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ihtl =>
        simp only [List.map_cons, List.sum_cons] at ihtl ⊢
        rw [ihtl]; ring
  calc
    frobNorm (evalAffineCircuit (trotterStepLayers terms r) x ^ r -
        rotX (evalCosPoly terms x / (r : ℝ)) ^ r)
      ≤ (r : ℝ) * frobNorm (evalAffineCircuit (trotterStepLayers terms r) x -
          rotX (evalCosPoly terms x / (r : ℝ))) := hpow
    _ ≤ (r : ℝ) * ((2 * (terms.map fun t => t.1 ^ 2).sum) / (r : ℝ) ^ 2) := by
        rw [← hsum_eq terms]
        exact mul_le_mul_of_nonneg_left hstep (le_of_lt hrpos)
    _ = (2 * (terms.map fun t => t.1 ^ 2).sum) / (r : ℝ) := by
        field_simp

/-! ## Stone–Weierstrass density of multivariate cosine polynomials on `[0, 1]^m` -/

/-- The `m`-dimensional unit hypercube `[0, 1]^m`. -/
abbrev UnitCube (m : ℕ) := Fin m → Set.Icc (0 : ℝ) 1

private lemma evalCosPoly_continuous {m : ℕ} (terms : List (ℝ × (Fin m → ℝ) × ℝ)) :
    Continuous (fun x : UnitCube m => evalCosPoly terms (fun i => (x i : ℝ))) := by
  unfold evalCosPoly
  induction terms with
  | nil => simp; exact continuous_const
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Continuous.add ?_ ih
      refine continuous_const.mul (Real.continuous_cos.comp ?_)
      refine Continuous.add ?_ continuous_const
      refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
      exact continuous_subtype_val.comp (continuous_apply i)

private lemma evalCosPoly_append {m : ℕ} (l₁ l₂ : List (ℝ × (Fin m → ℝ) × ℝ)) (x : Fin m → ℝ) :
    evalCosPoly (l₁ ++ l₂) x = evalCosPoly l₁ x + evalCosPoly l₂ x := by
  unfold evalCosPoly
  rw [List.map_append, List.sum_append]

private noncomputable def mulCosPolyTerms {m : ℕ} (l₁ l₂ : List (ℝ × (Fin m → ℝ) × ℝ)) :
    List (ℝ × (Fin m → ℝ) × ℝ) :=
  l₁.flatMap fun t₁ =>
    l₂.flatMap fun t₂ =>
      [(t₁.1 * t₂.1 / 2, fun i => t₁.2.1 i + t₂.2.1 i, t₁.2.2 + t₂.2.2),
       (t₁.1 * t₂.1 / 2, fun i => t₁.2.1 i - t₂.2.1 i, t₁.2.2 - t₂.2.2)]

private lemma evalCosPoly_mulSingleTerm {m : ℕ}
    (t₁ : ℝ × (Fin m → ℝ) × ℝ) (l₂ : List (ℝ × (Fin m → ℝ) × ℝ)) (x : Fin m → ℝ) :
    evalCosPoly (l₂.flatMap fun t₂ =>
      [(t₁.1 * t₂.1 / 2, fun i => t₁.2.1 i + t₂.2.1 i, t₁.2.2 + t₂.2.2),
       (t₁.1 * t₂.1 / 2, fun i => t₁.2.1 i - t₂.2.1 i, t₁.2.2 - t₂.2.2)]) x =
    (t₁.1 * Real.cos ((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2)) * evalCosPoly l₂ x := by
  induction l₂ with
  | nil => simp [evalCosPoly]
  | cons t₂ rest₂ ih₂ =>
      rw [List.flatMap_cons, evalCosPoly_append, ih₂]
      unfold evalCosPoly
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      have hadd :
          (∑ i : Fin m, (t₁.2.1 i + t₂.2.1 i) * x i) + (t₁.2.2 + t₂.2.2) =
            ((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2) +
            ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2) := by
        simp only [add_mul, Finset.sum_add_distrib]; ring
      have hsub :
          (∑ i : Fin m, (t₁.2.1 i - t₂.2.1 i) * x i) + (t₁.2.2 - t₂.2.2) =
            ((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2) -
            ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2) := by
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hadd, hsub]
      have hprod := Real.cos_add ((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2)
        ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2)
      have hprod' := Real.cos_sub ((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2)
        ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2)
      linarith [mul_add (t₁.1 * Real.cos ((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2))
        (t₂.1 * Real.cos ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2))
        (List.sum (List.map (fun t => t.1 * Real.cos ((∑ i : Fin m, t.2.1 i * x i) + t.2.2)) rest₂)),
        show t₁.1 * t₂.1 / 2 * Real.cos (((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2) +
              ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2)) +
            t₁.1 * t₂.1 / 2 * Real.cos (((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2) -
              ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2)) =
            (t₁.1 * Real.cos ((∑ i : Fin m, t₁.2.1 i * x i) + t₁.2.2)) *
              (t₂.1 * Real.cos ((∑ i : Fin m, t₂.2.1 i * x i) + t₂.2.2)) by
          rw [hprod, hprod']; ring]

private lemma evalCosPoly_mulCosPolyTerms {m : ℕ} (l₁ l₂ : List (ℝ × (Fin m → ℝ) × ℝ))
    (x : Fin m → ℝ) :
    evalCosPoly (mulCosPolyTerms l₁ l₂) x = evalCosPoly l₁ x * evalCosPoly l₂ x := by
  induction l₁ with
  | nil => simp [mulCosPolyTerms, evalCosPoly]
  | cons t₁ rest₁ ih₁ =>
      have hsplit : mulCosPolyTerms (t₁ :: rest₁) l₂ =
          (l₂.flatMap fun t₂ =>
            [(t₁.1 * t₂.1 / 2, fun i => t₁.2.1 i + t₂.2.1 i, t₁.2.2 + t₂.2.2),
             (t₁.1 * t₂.1 / 2, fun i => t₁.2.1 i - t₂.2.1 i, t₁.2.2 - t₂.2.2)]) ++
          mulCosPolyTerms rest₁ l₂ := by
        simp [mulCosPolyTerms]
      rw [hsplit, evalCosPoly_append, ih₁, evalCosPoly_mulSingleTerm]
      unfold evalCosPoly
      simp only [List.map_cons, List.sum_cons]
      ring

/-- Subalgebra of multivariate cosine polynomials inside `C([0,1]^m, ℝ)`. -/
noncomputable def cosPolySubalgebra (m : ℕ) : Subalgebra ℝ C(UnitCube m, ℝ) where
  carrier := {g : C(UnitCube m, ℝ) |
    ∃ terms : List (ℝ × (Fin m → ℝ) × ℝ),
      ∀ x : UnitCube m, g x = evalCosPoly terms (fun i => (x i : ℝ))}
  mul_mem' := by
    rintro _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩
    refine ⟨mulCosPolyTerms l₁ l₂, fun x => ?_⟩
    simp only [ContinuousMap.mul_apply, h₁ x, h₂ x, evalCosPoly_mulCosPolyTerms]
  add_mem' := by
    rintro _ _ ⟨l₁, h₁⟩ ⟨l₂, h₂⟩
    refine ⟨l₁ ++ l₂, fun x => ?_⟩
    simp only [ContinuousMap.add_apply, h₁ x, h₂ x, evalCosPoly_append]
  algebraMap_mem' r := by
    refine ⟨[(r, 0, 0)], fun x => ?_⟩
    simp [evalCosPoly]

private lemma cosPolySubalgebra_separatesPoints (m : ℕ) :
    (cosPolySubalgebra m).SeparatesPoints := by
  intro x y hxy
  have hex : ∃ i : Fin m, (x i : ℝ) ≠ (y i : ℝ) := by
    by_contra hall
    push Not at hall
    apply hxy
    ext i
    exact hall i
  obtain ⟨i, hi⟩ := hex
  let ω : Fin m → ℝ := fun j => if j = i then Real.pi else 0
  let g : C(UnitCube m, ℝ) :=
    ⟨fun u => evalCosPoly [(1, ω, 0)] (fun j => (u j : ℝ)), evalCosPoly_continuous [(1, ω, 0)]⟩
  refine ⟨g, ⟨g, ⟨[(1, ω, 0)], fun _ => rfl⟩, rfl⟩, ?_⟩
  have hval : ∀ u : UnitCube m, g u = Real.cos (Real.pi * (u i : ℝ)) := by
    intro u
    simp [g, evalCosPoly, ω]
  rw [hval x, hval y]
  intro hcos
  have hxI : Real.pi * (x i : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg (le_of_lt Real.pi_pos) (x i).2.1,
     by nlinarith [Real.pi_pos, (x i).2.2]⟩
  have hyI : Real.pi * (y i : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨mul_nonneg (le_of_lt Real.pi_pos) (y i).2.1,
     by nlinarith [Real.pi_pos, (y i).2.2]⟩
  have heq := Real.strictAntiOn_cos.injOn hxI hyI hcos
  exact hi (mul_left_cancel₀ Real.pi_ne_zero heq)

/-- Section 3.1 (Eqs. 10–11, Hornik trigonometric UAT): finite cosine sums are uniformly dense
in `C([0, 1]^m, ℝ)`. -/
theorem hornik_cosine_uat (m : ℕ) (f : UnitCube m → ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ terms : List (ℝ × (Fin m → ℝ) × ℝ),
      ∀ x : UnitCube m, |evalCosPoly terms (fun i => (x i : ℝ)) - f x| < ε := by
  obtain ⟨⟨g, ⟨terms, hterms⟩⟩, happrox⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      (cosPolySubalgebra m) (cosPolySubalgebra_separatesPoints m) f hf ε hε
  refine ⟨terms, fun x => ?_⟩
  have hx := happrox x
  rw [Real.norm_eq_abs, hterms x] at hx
  exact hx

/-! ## Main Theorem (Section 3.2): Single-qubit Data-Reuploading Universal Approximation -/

private lemma pureFidelity_rotX_ket0 (θ : ℝ) :
    pureFidelity ((rotX θ).mulVec ket0) ket0 = Real.cos (θ / 2) ^ 2 := by
  unfold pureFidelity
  simp [-Complex.ofReal_cos, rotX, ket0, dotProduct, Fin.sum_univ_two]

private lemma abs_cos_sq_half_sub_le (a b : ℝ) :
    |Real.cos (a / 2) ^ 2 - Real.cos (b / 2) ^ 2| ≤ |a - b| := by
  have htrig : ∀ u : ℝ, Real.cos (u / 2) ^ 2 = (1 + Real.cos u) / 2 := by
    intro u
    have h1 := Real.cos_two_mul (u / 2)
    have h2 : 2 * (u / 2) = u := by ring
    rw [h2] at h1
    linarith
  rw [htrig a, htrig b]
  have hsub : (1 + Real.cos a) / 2 - (1 + Real.cos b) / 2 = (Real.cos a - Real.cos b) / 2 := by ring
  rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlip : |Real.cos a - Real.cos b| ≤ |a - b| := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    have h3 : 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)| ≤
        2 * 1 * (|a - b| / 2) := by
      gcongr
    linarith
  linarith [abs_nonneg (a - b)]

/-- **Section 3.2 Universal Approximation Theorem (unweighted fidelity)**:
For every dimension `m : ℕ`, every continuous function `f : [0, 1]^m → [0, 1]`, and every
`ε > 0`, there exists a finite single-qubit affine data-reuploading circuit `layers` (composed
solely of `su2Euler` gates with affine input angles) such that
`|F(U(x) |0⟩, |0⟩) - f(x)| < ε` uniformly for all `x ∈ [0, 1]^m`. -/
theorem single_qubit_reupload_uat_unit_interval (m : ℕ) (f : UnitCube m → ℝ)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ layers : List (AffineReuploadLayer m),
      ∀ x : UnitCube m,
        |pureFidelity ((evalAffineCircuit layers (fun i => (x i : ℝ))).mulVec ket0) ket0 - f x| <
          ε := by
  let g : UnitCube m → ℝ := fun x => 2 * Real.arccos (Real.sqrt (f x))
  have hg_cont : Continuous g :=
    continuous_const.mul (Real.continuous_arccos.comp (Real.continuous_sqrt.comp hf))
  have hg_exact : ∀ x : UnitCube m, Real.cos (g x / 2) ^ 2 = f x := by
    intro x
    have hdiv : g x / 2 = Real.arccos (Real.sqrt (f x)) := by simp [g]
    rw [hdiv, Real.cos_arccos]
    · exact Real.sq_sqrt (hf0 x)
    · linarith [Real.sqrt_nonneg (f x)]
    · exact Real.sqrt_le_one.mpr (hf1 x)
  obtain ⟨terms, hpoly⟩ := hornik_cosine_uat m g hg_cont (half_pos hε)
  set C : ℝ := 4 * (terms.map fun t => t.1 ^ 2).sum
  have hC_nn : 0 ≤ C := by
    have hsum : ∀ l : List (ℝ × (Fin m → ℝ) × ℝ), 0 ≤ (l.map fun t => t.1 ^ 2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonneg (sq_nonneg _) ih
    have := hsum terms
    linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (C / (ε / 2))
  have hr_pos : 0 < r + 1 := Nat.succ_pos r
  refine ⟨trotterReuploadCircuit terms (r + 1), fun x => ?_⟩
  let xv : Fin m → ℝ := fun i => (x i : ℝ)
  have hF1 :
      |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
        pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0| ≤
      C / ((r + 1 : ℕ) : ℝ) := by
    have hlip := abs_pureFidelity_ket0_sub_le
      (evalAffineCircuit_mem_unitaryGroup (trotterReuploadCircuit terms (r + 1)) xv)
      (rotX_mem_unitaryGroup (evalCosPoly terms xv))
    have htrot := frobNorm_trotterReuploadCircuit_sub_rotX terms hr_pos xv
    have hCeq : 2 * ((2 * (terms.map fun t => t.1 ^ 2).sum) / ((r + 1 : ℕ) : ℝ)) =
        C / ((r + 1 : ℕ) : ℝ) := by simp [C]; ring
    linarith
  have hC_lt : C / ((r + 1 : ℕ) : ℝ) < ε / 2 := by
    have hr1 : C / (ε / 2) < ((r + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hhalf : 0 < ε / 2 := half_pos hε
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hr_pos
    rw [div_lt_iff₀ hr1_pos]
    have hmul := (div_lt_iff₀ hhalf).mp hr1
    linarith
  have hF2 :
      |pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f x| < ε / 2 := by
    rw [pureFidelity_rotX_ket0, ← hg_exact x]
    exact lt_of_le_of_lt (abs_cos_sq_half_sub_le (evalCosPoly terms xv) (g x)) (hpoly x)
  calc
    |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0) ket0 -
        f x|
      = |(pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0)
            ket0 - pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0) +
         (pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f x)| := by ring_nf
    _ ≤ |pureFidelity ((evalAffineCircuit (trotterReuploadCircuit terms (r + 1)) xv).mulVec ket0)
            ket0 - pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0| +
        |pureFidelity ((rotX (evalCosPoly terms xv)).mulVec ket0) ket0 - f x| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt hF1 hC_lt) hF2
    _ = ε := add_halves ε

/-- **Section 3.2 Universal Approximation Theorem (weighted fidelity, real-valued targets)**:
For every dimension `m : ℕ`, every continuous real-valued function `f : [0, 1]^m → ℝ`, and
every `ε > 0`, there exist scalar output weights `α > 0`, `β : ℝ` and a finite single-qubit
affine data-reuploading circuit `layers` such that
`|α · F(U(x) |0⟩, |0⟩) + β - f(x)| < ε` uniformly for all `x ∈ [0, 1]^m`. -/
theorem single_qubit_reupload_uat_real (m : ℕ) (f : UnitCube m → ℝ) (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : ℝ) (β : ℝ) (layers : List (AffineReuploadLayer m)),
      0 < α ∧
      ∀ x : UnitCube m,
        |α * pureFidelity ((evalAffineCircuit layers (fun i => (x i : ℝ))).mulVec ket0) ket0 + β -
          f x| < ε := by
  have hne : (Set.univ : Set (UnitCube m)).Nonempty :=
    ⟨fun _ => ⟨0, by norm_num, by norm_num⟩, Set.mem_univ _⟩
  obtain ⟨x_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hf.continuousOn
  obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hf.continuousOn
  let β : ℝ := f x_min
  let α : ℝ := f x_max - f x_min + 1
  have hα : 0 < α := by
    have : f x_min ≤ f x_max := hmin (Set.mem_univ x_max)
    linarith
  let f₀ : UnitCube m → ℝ := fun x => (f x - β) / α
  have hf₀_cont : Continuous f₀ := (hf.sub continuous_const).div_const α
  have hf₀_0 : ∀ x, 0 ≤ f₀ x := fun x =>
    div_nonneg (sub_nonneg.mpr (hmin (Set.mem_univ x))) (le_of_lt hα)
  have hf₀_1 : ∀ x, f₀ x ≤ 1 := fun x => by
    rw [div_le_one hα]
    have : f x ≤ f x_max := hmax (Set.mem_univ x)
    linarith
  obtain ⟨layers, happrox⟩ :=
    single_qubit_reupload_uat_unit_interval m f₀ hf₀_cont hf₀_0 hf₀_1 (div_pos hε hα)
  refine ⟨α, β, layers, hα, fun x => ?_⟩
  have hx := happrox x
  have hscale :
      α * pureFidelity ((evalAffineCircuit layers (fun i => (x i : ℝ))).mulVec ket0) ket0 + β -
        f x =
      α * (pureFidelity ((evalAffineCircuit layers (fun i => (x i : ℝ))).mulVec ket0) ket0 -
        f₀ x) := by
    simp only [f₀]
    field_simp [ne_of_gt hα]
    ring
  rw [hscale, abs_mul, abs_of_pos hα]
  exact (lt_div_iff₀' hα).mp hx

end QatlibQuantumMachineLearning.Papers.DataReupload19
