module

public import QatlibQuantumMachineLearning.Papers.LocalScram22.CircuitProposition

/-!
# MPS local-cost barren plateau bounds and corollaries (Lemma 1, Theorem 1, Corollaries 1–2, Lemma 2)

Formalizes the unitarily embedded matrix product state (MPS) transfer-matrix
algebra, single-site 1-design mean vanishing (Lemma 1, Appendix A), exact
finite-`n` and asymptotic variance bounds in terms of `Δ(O)` (Theorem 1,
Appendix B Eqs. B.16–B.37), Corollaries 1 and 2, Lemma 2, and the MPS instance
of Theorem 2 for the linear XEB observable `O_χ(V)` of Garcia et al.
(arXiv:2205.06679v3).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.LocalScram22

open MeasureTheory
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
open scoped Matrix

/-! ## Single-site 1-design mean vanishing (Lemma 1, Appendix A Eqs. A.4–A.9) -/

section Lemma1

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Cost functional of a single MPS site unitary `U = U_- U_+` contracted against
an arbitrary environment operator `E` and local input operator `ρ`. -/
noncomputable def mpsSiteCost (ρ E : Matrix M M ℂ)
    (Uminus Uplus : Matrix.unitaryGroup M ℂ) : ℝ :=
  let U : Matrix M M ℂ := (Uminus : Matrix M M ℂ) * (Uplus : Matrix M M ℂ)
  (U * ρ * Uᴴ * E).trace.re

/-- Exact derivative of a single-site MPS cost when inserting `e^{-i G t}` between
`U_-` and `U_+` (Eq. A.4): equals `Re Tr(U_- (-i [G, U_+ ρ U_+†]) U_-† E)`. -/
theorem mps_site_cost_deriv_eq (ρ E G : Matrix M M ℂ) (hG : G.IsHermitian)
    (Uminus : Matrix.unitaryGroup M ℂ) (Uplus : ℝ → Matrix.unitaryGroup M ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix M M ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix M M ℂ)) i j) θ) :
    deriv (fun t => mpsSiteCost ρ E Uminus (Uplus t)) θ =
      ((Uminus : Matrix M M ℂ) *
        ((-Complex.I) • (G * ((Uplus θ : Matrix M M ℂ) * ρ * (Uplus θ : Matrix M M ℂ)ᴴ) -
          ((Uplus θ : Matrix M M ℂ) * ρ * (Uplus θ : Matrix M M ℂ)ᴴ) * G)) *
        (Uminus : Matrix M M ℂ)ᴴ * E).trace.re := by
  let Uval (t : ℝ) : Matrix M M ℂ := (Uplus t : Matrix M M ℂ)
  let V : Matrix M M ℂ := (Uminus : Matrix M M ℂ)
  let K : Matrix M M ℂ := Vᴴ * E * V
  have hcost (t : ℝ) :
      mpsSiteCost ρ E Uminus (Uplus t) =
        (Uval t * ρ * (Uval t)ᴴ * K).trace.re := by
    unfold mpsSiteCost
    change (V * Uval t * ρ * (V * Uval t)ᴴ * E).trace.re = _
    congr 1
    rw [Matrix.conjTranspose_mul]
    calc
      (V * Uval t * ρ * ((Uval t)ᴴ * Vᴴ) * E).trace
          = (V * (Uval t * ρ * (Uval t)ᴴ * (Vᴴ * E))).trace := by
            simp only [Matrix.mul_assoc]
      _ = (Uval t * ρ * (Uval t)ᴴ * (Vᴴ * E) * V).trace := by
            rw [Matrix.trace_mul_comm]
      _ = (Uval t * ρ * (Uval t)ᴴ * K).trace := by
            simp only [K, Matrix.mul_assoc]
  have hUstar (i j : M) :
      HasDerivAt (fun t => ((Uval t)ᴴ) i j)
        (((Uval θ)ᴴ * (Complex.I • G)) i j) θ := by
    have h1 : HasDerivAt (fun t => ((Uval t)ᴴ) i j)
        (Complex.conjCLE (((-Complex.I) • G * Uval θ) j i)) θ := by
      simpa [Uval, Function.comp_def, Matrix.conjTranspose_apply, Complex.conjCLE_apply,
        Complex.star_def] using Complex.conjCLE.hasFDerivAt.comp_hasDerivAt θ (hU j i)
    have heq :
        Complex.conjCLE (((-Complex.I) • G * Uval θ) j i) =
          (((Uval θ)ᴴ * (Complex.I • G)) i j) := by
      have hct := congrFun (congrFun (show ((-Complex.I) • G * Uval θ)ᴴ =
          (Uval θ)ᴴ * (Complex.I • G) by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hG.eq]
        have hI : star (-Complex.I) = Complex.I := by
          rw [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
        rw [hI]) i) j
      simpa [Matrix.conjTranspose_apply, Complex.conjCLE_apply, Complex.star_def] using hct
    rw [heq] at h1
    exact h1
  let Afun (t : ℝ) : Matrix M M ℂ := Uval t * ρ
  let dA : Matrix M M ℂ := ((-Complex.I) • G * Uval θ) * ρ
  have hA (i j : M) : HasDerivAt (fun t => Afun t i j) (dA i j) θ := by
    change HasDerivAt (fun t => ∑ k, Uval t i k * ρ k j)
      (∑ k, ((-Complex.I) • G * Uval θ) i k * ρ k j) θ
    exact HasDerivAt.fun_sum fun k _ => (hU i k).mul_const (ρ k j)
  let Bfun (t : ℝ) : Matrix M M ℂ := Afun t * (Uval t)ᴴ
  let dB : Matrix M M ℂ :=
    dA * (Uval θ)ᴴ + Afun θ * ((Uval θ)ᴴ * (Complex.I • G))
  have hB (i j : M) : HasDerivAt (fun t => Bfun t i j) (dB i j) θ := by
    change HasDerivAt (fun t => ∑ k, Afun t i k * ((Uval t)ᴴ) k j)
      (∑ k, dA i k * ((Uval θ)ᴴ) k j +
        ∑ k, Afun θ i k * (((Uval θ)ᴴ * (Complex.I • G)) k j)) θ
    have hsum := HasDerivAt.fun_sum (u := Finset.univ)
      (fun k _ => (hA i k).mul (hUstar k j))
    simpa [Finset.sum_add_distrib] using hsum
  have hTr : HasDerivAt (fun t => (Bfun t * K).trace) ((dB * K).trace) θ := by
    change HasDerivAt (fun t => ∑ i, ∑ j, Bfun t i j * K j i)
      (∑ i, ∑ j, dB i j * K j i) θ
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hB i j).mul_const (K j i)
  have hRe : HasDerivAt (fun t => (Bfun t * K).trace.re) ((dB * K).trace.re) θ := by
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hTr
    simpa [Function.comp_def] using hcomp
  have hdB :
      dB = (-Complex.I) • (G * (Uval θ * ρ * (Uval θ)ᴴ) - (Uval θ * ρ * (Uval θ)ᴴ) * G) := by
    dsimp only [dB, dA, Afun]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
      smul_sub, sub_eq_add_neg, ← neg_smul, neg_neg]
    simp only [Matrix.mul_assoc]
  have hDeriv : deriv (fun t => mpsSiteCost ρ E Uminus (Uplus t)) θ = (dB * K).trace.re := by
    have hfun : (fun t => mpsSiteCost ρ E Uminus (Uplus t)) =
        fun t => (Bfun t * K).trace.re := funext hcost
    rw [hfun]
    exact hRe.deriv
  rw [hDeriv, hdB]
  congr 1
  set X : Matrix M M ℂ :=
    (-Complex.I) • (G * (Uval θ * ρ * (Uval θ)ᴴ) - (Uval θ * ρ * (Uval θ)ᴴ) * G)
  calc
    (X * (Vᴴ * E * V)).trace
        = ((X * (Vᴴ * E)) * V).trace := by simp only [Matrix.mul_assoc]
    _ = (V * (X * (Vᴴ * E))).trace := by rw [Matrix.trace_mul_comm]
    _ = (V * X * Vᴴ * E).trace := by simp only [Matrix.mul_assoc]

/-- Lemma 1 (left 1-design case, Eq. A.7): if the suffix unitary `U_-` on the
differentiated MPS site forms a 1-design, the mean gradient vanishes. -/
theorem mps_lemma1_mean_zero_left
    [MeasurableSpace (Matrix.unitaryGroup M ℂ)]
    (μ : Measure (Matrix.unitaryGroup M ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μ)
    (ρ E G : Matrix M M ℂ) (hG : G.IsHermitian)
    (Uplus : ℝ → Matrix.unitaryGroup M ℂ) (θ : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => (Uplus t : Matrix M M ℂ) i j)
      (((-Complex.I) • G * (Uplus θ : Matrix M M ℂ)) i j) θ) :
    (∫ Uminus, deriv (fun t => mpsSiteCost ρ E Uminus (Uplus t)) θ ∂μ) = 0 := by
  let C : Matrix M M ℂ :=
    (-Complex.I) • (G * ((Uplus θ : Matrix M M ℂ) * ρ * (Uplus θ : Matrix M M ℂ)ᴴ) -
      ((Uplus θ : Matrix M M ℂ) * ρ * (Uplus θ : Matrix M M ℂ)ᴴ) * G)
  have hCtr : C.trace = 0 := by
    dsimp only [C]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
  have hfun :
      (fun Uminus : Matrix.unitaryGroup M ℂ =>
        deriv (fun t => mpsSiteCost ρ E Uminus (Uplus t)) θ) =
      fun Uminus : Matrix.unitaryGroup M ℂ =>
        ((Uminus : Matrix M M ℂ) * C * (Uminus : Matrix M M ℂ)ᴴ * E).trace.re :=
    funext fun Uminus => mps_site_cost_deriv_eq ρ E G hG Uminus Uplus θ hU
  rw [hfun]
  have hInt (i j : M) :
      Integrable (fun Uminus : Matrix.unitaryGroup M ℂ =>
        ((Uminus : Matrix M M ℂ) * C * (Uminus : Matrix M M ℂ)ᴴ) i j) μ :=
    (hMoment₁ C i j).1
  have htr_expand (Uminus : Matrix.unitaryGroup M ℂ) :
      ((Uminus : Matrix M M ℂ) * C * (Uminus : Matrix M M ℂ)ᴴ * E).trace =
      ∑ i : M, ∑ j : M,
        ((Uminus : Matrix M M ℂ) * C * (Uminus : Matrix M M ℂ)ᴴ) i j * E j i := rfl
  have hIntTr : Integrable (fun Uminus : Matrix.unitaryGroup M ℂ =>
      ((Uminus : Matrix M M ℂ) * C * (Uminus : Matrix M M ℂ)ᴴ * E).trace) μ := by
    simp_rw [htr_expand]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt i j).mul_const _
  change (∫ Uminus, Complex.reCLM (((Uminus : Matrix M M ℂ) * C *
      (Uminus : Matrix M M ℂ)ᴴ * E).trace) ∂μ) = 0
  rw [Complex.reCLM.integral_comp_comm hIntTr]
  have hzero : (∫ Uminus : Matrix.unitaryGroup M ℂ,
      ((Uminus : Matrix M M ℂ) * C * (Uminus : Matrix M M ℂ)ᴴ * E).trace ∂μ) = 0 := by
    simp_rw [htr_expand]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hInt i j).mul_const _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (hInt i j).mul_const _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_mul_const, (hMoment₁ C i j).2, hCtr, zero_div, zero_mul, zero_mul]
  rw [hzero, map_zero]

/-- Lemma 1 (right 1-design case, Eq. A.8): if the prefix unitary `U_+` on the
differentiated MPS site forms a 1-design, the mean gradient vanishes. -/
theorem mps_lemma1_mean_zero_right
    [MeasurableSpace (Matrix.unitaryGroup M ℂ)]
    (μ : Measure (Matrix.unitaryGroup M ℂ))
    (hMoment₁ : MatchesFirstMomentMeasure μ)
    (ρ E G : Matrix M M ℂ) (hG : G.IsHermitian)
    (Uminus : Matrix.unitaryGroup M ℂ) (θ : ℝ)
    (Ucurve : Matrix.unitaryGroup M ℂ → ℝ → Matrix.unitaryGroup M ℂ)
    (hAt : ∀ Uplus, Ucurve Uplus θ = Uplus)
    (hU : ∀ Uplus i j, HasDerivAt (fun t => (Ucurve Uplus t : Matrix M M ℂ) i j)
      (((-Complex.I) • G * (Uplus : Matrix M M ℂ)) i j) θ) :
    (∫ Uplus, deriv (fun t => mpsSiteCost ρ E Uminus (Ucurve Uplus t)) θ ∂μ) = 0 := by
  let E' : Matrix M M ℂ := (Uminus : Matrix M M ℂ)ᴴ * E * (Uminus : Matrix M M ℂ)
  let B : Matrix M M ℂ := (-Complex.I) • (E' * G - G * E')
  have hBtr : B.trace = 0 := by
    dsimp only [B]
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, smul_zero]
  have hfun :
      (fun Uplus : Matrix.unitaryGroup M ℂ =>
        deriv (fun t => mpsSiteCost ρ E Uminus (Ucurve Uplus t)) θ) =
      fun Uplus : Matrix.unitaryGroup M ℂ =>
        ((Uplus : Matrix M M ℂ) * ρ * (Uplus : Matrix M M ℂ)ᴴ * B).trace.re := by
    funext Uplus
    have hderiv := mps_site_cost_deriv_eq ρ E G hG Uminus (Ucurve Uplus) θ
      (fun i j => by rw [hAt Uplus]; exact hU Uplus i j)
    rw [hderiv, hAt Uplus]
    congr 1
    set X : Matrix M M ℂ := (Uplus : Matrix M M ℂ) * ρ * (Uplus : Matrix M M ℂ)ᴴ
    set V : Matrix M M ℂ := (Uminus : Matrix M M ℂ)
    have hstep1 :
        (V * ((-Complex.I) • (G * X - X * G)) * Vᴴ * E).trace =
        ((-Complex.I) • (G * X - X * G) * E').trace := by
      dsimp only [E']
      calc
        (V * ((-Complex.I) • (G * X - X * G)) * Vᴴ * E).trace
            = (V * (((-Complex.I) • (G * X - X * G)) * (Vᴴ * E))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((-Complex.I) • (G * X - X * G)) * (Vᴴ * E) * V).trace := by
              rw [Matrix.trace_mul_comm]
        _ = ((-Complex.I) • (G * X - X * G) * (Vᴴ * E * V)).trace := by
              simp only [Matrix.mul_assoc]
    rw [hstep1]
    dsimp only [B]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    have h1 : (G * X * E').trace = (X * (E' * G)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    have h2 : (X * G * E').trace = (X * (G * E')).trace := by
      rw [Matrix.mul_assoc]
    rw [h1, h2]
  rw [hfun]
  exact integral_traceless_response_eq_zero hMoment₁ ρ B hBtr

end Lemma1

/-! ## MPS Weingarten transfer constants and Theorem 1 / Corollaries 1–2 / Lemma 2 -/

/-- The Weingarten denominator `q = (D d)² - 1` (Eq. B.16). -/
def mpsWeingartenQ (D d : ℝ) : ℝ := (D * d) ^ 2 - 1

/-- The MPS physical-to-virtual transfer constant `ξ = D (d² - 1) / q` (Eq. B.16). -/
noncomputable def mpsXi (D d : ℝ) : ℝ := D * (d ^ 2 - 1) / mpsWeingartenQ D d

/-- The MPS subleading virtual decay rate `η = d (D² - 1) / q` (Eq. B.16). -/
noncomputable def mpsEta (D d : ℝ) : ℝ := d * (D ^ 2 - 1) / mpsWeingartenQ D d

/-- The finite geometric sum `Γ_L = (1 - η^L) / (1 - η)` (Eq. B.16). -/
noncomputable def mpsGamma (D d : ℝ) (L : ℕ) : ℝ :=
  (1 - mpsEta D d ^ L) / (1 - mpsEta D d)

/-- The generator constant `C_4(G) = 2 (D d Tr(G²) - (Tr G)²) = 2 D d Δ(G)` (Eq. B.17). -/
noncomputable def mpsGeneratorC4 {M : Type*} [Fintype M] [DecidableEq M] (G : Matrix M M ℂ) : ℝ :=
  2 * ((Fintype.card M : ℝ) * (G * G).trace.re - (G.trace.re) ^ 2)

/-- `C_4(G) = 2 |M| Δ(G) ≥ 0` for every Hermitian generator `G`. -/
theorem mpsGeneratorC4_eq_two_dim_mul_traceless {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    {G : Matrix M M ℂ} (hG : G.IsHermitian) :
    mpsGeneratorC4 G = 2 * (Fintype.card M : ℝ) * tracelessHSNormSq G := by
  unfold mpsGeneratorC4
  rw [tracelessHSNormSq_eq_trace_sub hG]
  have hM : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hM]

/-- For `D ≥ 1` and `d ≥ 2`, `q = (Dd)² - 1 > 0`. -/
theorem mpsWeingartenQ_pos {D d : ℝ} (hD : 1 ≤ D) (hd : 2 ≤ d) :
    0 < mpsWeingartenQ D d := by
  unfold mpsWeingartenQ
  have hDd : 2 ≤ D * d := by nlinarith
  nlinarith

/-- For `D ≥ 1` and `d ≥ 2`, `0 ≤ η < 1` with `1 - η = (d - 1)(D² d + 1) / q`. -/
theorem mpsEta_bounds {D d : ℝ} (hD : 1 ≤ D) (hd : 2 ≤ d) :
    0 ≤ mpsEta D d ∧ mpsEta D d < 1 ∧
      1 - mpsEta D d = (d - 1) * (D ^ 2 * d + 1) / mpsWeingartenQ D d := by
  have hq : 0 < mpsWeingartenQ D d := mpsWeingartenQ_pos hD hd
  have h1 : 1 - mpsEta D d = (d - 1) * (D ^ 2 * d + 1) / mpsWeingartenQ D d := by
    unfold mpsEta mpsWeingartenQ
    have hq' : (D * d) ^ 2 - 1 ≠ 0 := hq.ne'
    rw [eq_div_iff hq', sub_mul, one_mul, div_mul_cancel₀ _ hq']
    ring
  have hnonneg : 0 ≤ mpsEta D d := by
    unfold mpsEta
    have hD2 : 0 ≤ D ^ 2 - 1 := by nlinarith
    have hd0 : 0 ≤ d := by linarith
    exact div_nonneg (mul_nonneg hd0 hD2) hq.le
  have hpos : 0 < 1 - mpsEta D d := by
    rw [h1]
    have hD0 : 0 < D := by linarith
    have hd0 : 0 < d := by linarith
    have hd1 : 0 < d - 1 := by linarith
    have hden : 0 < D ^ 2 * d + 1 := by positivity
    exact div_pos (mul_pos hd1 hden) hq
  exact ⟨hnonneg, by linarith, h1⟩

/-- Exact simplification of the large-`n` MPS variance factor in Eqs. (B.21), (B.27), (B.36):
`-1 / d + D ξ / (1 - η) = q / (d (D² d + 1)) > 0`. -/
theorem mps_asymptotic_factor_eq {D d : ℝ} (hD : 1 ≤ D) (hd : 2 ≤ d) :
    -(1 / d) + D * mpsXi D d / (1 - mpsEta D d) =
      mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)) := by
  have hq : 0 < mpsWeingartenQ D d := mpsWeingartenQ_pos hD hd
  have hη := (mpsEta_bounds hD hd).2.2
  have hD0 : 0 < D := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  have hden : (0 : ℝ) < D ^ 2 * d + 1 := by positivity
  have hDxi : D * mpsXi D d / (1 - mpsEta D d) = D ^ 2 * (d + 1) / (D ^ 2 * d + 1) := by
    rw [hη]
    unfold mpsXi
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hq.ne',
      div_eq_div_iff (mul_ne_zero hd1.ne' hden.ne') hden.ne']
    ring
  rw [hDxi, eq_div_iff (mul_ne_zero hd0.ne' hden.ne')]
  unfold mpsWeingartenQ
  field_simp [hd0.ne', hden.ne']
  ring

/-- Exact finite-`L` MPS transfer coefficient of Eqs. (B.19), (B.26), (B.35):
`-1 / d + D ξ Γ_L + D² η^L = q / (d (D² d + 1)) + (D² (D² - 1) d / (D² d + 1)) η^L`. -/
theorem mps_finite_factor_eq {D d : ℝ} (hD : 1 ≤ D) (hd : 2 ≤ d) (L : ℕ) :
    -(1 / d) + D * mpsXi D d * mpsGamma D d L + D ^ 2 * mpsEta D d ^ L =
      mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)) +
        (D ^ 2 * (D ^ 2 - 1) * d / (D ^ 2 * d + 1)) * mpsEta D d ^ L := by
  have hq : 0 < mpsWeingartenQ D d := mpsWeingartenQ_pos hD hd
  have hη := mpsEta_bounds hD hd
  have h1 : 1 - mpsEta D d ≠ 0 := by linarith [hη.2.1]
  have hasymp := mps_asymptotic_factor_eq hD hd
  have hD0 : 0 < D := by linarith
  have hd0 : 0 < d := by linarith
  have hd1 : 0 < d - 1 := by linarith
  have hden : 0 < D ^ 2 * d + 1 := by positivity
  have hDxi : D * mpsXi D d / (1 - mpsEta D d) = D ^ 2 * (d + 1) / (D ^ 2 * d + 1) := by
    rw [hη.2.2]
    unfold mpsXi
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hq.ne',
      div_eq_div_iff (mul_ne_zero hd1.ne' hden.ne') hden.ne']
    ring
  have hrewrite :
      -(1 / d) + D * mpsXi D d * mpsGamma D d L + D ^ 2 * mpsEta D d ^ L =
        (-(1 / d) + D * mpsXi D d / (1 - mpsEta D d)) +
          (D ^ 2 - D * mpsXi D d / (1 - mpsEta D d)) * mpsEta D d ^ L := by
    unfold mpsGamma
    field_simp [h1]
    ring
  rw [hrewrite, hasymp, hDxi]
  congr 1
  congr 1
  rw [eq_div_iff hden.ne', sub_mul, div_mul_cancel₀ _ hden.ne']
  ring

/-- The exact finite-`n` on-site both-2-design MPS variance formula (Eq. B.35):
`(C_4 / q²) * (Δ(O) * (-1/d + D ξ Γ_{n-1} + D² η^{n-1}) + (Tr O)² * ((D² - 1)/d) * η^{n-1})`. -/
noncomputable def mpsOnSiteBothDesignVar (D d : ℝ) (n : ℕ) (C4 deltaO trOSq : ℝ) : ℝ :=
  (C4 / mpsWeingartenQ D d ^ 2) *
    (deltaO * (-(1 / d) + D * mpsXi D d * mpsGamma D d (n - 1) + D ^ 2 * mpsEta D d ^ (n - 1)) +
      trOSq * ((D ^ 2 - 1) / d) * mpsEta D d ^ (n - 1))

/-- Theorem 1 (on-site exact finite-`n` sandwich bound, Eqs. 2.5 and B.35–B.37):
for any traceless local observable (`Tr O = 0`), `D ≥ 1`, `d ≥ 2`, `C_4 ≥ 0`, `Δ(O) ≥ 0`,
the MPS variance lies between two explicit `n`-independent rational functions of `(D, d)`
times `Δ(O)`. -/
theorem mps_theorem1_traceless_sandwich {D d C4 deltaO : ℝ} (hD : 1 ≤ D) (hd : 2 ≤ d)
    (hC4 : 0 ≤ C4) (hDelta : 0 ≤ deltaO) (n : ℕ) :
    deltaO * (C4 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) ≤
      mpsOnSiteBothDesignVar D d n C4 deltaO 0 ∧
    mpsOnSiteBothDesignVar D d n C4 deltaO 0 ≤
      deltaO * (C4 * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) := by
  have hq : 0 < mpsWeingartenQ D d := mpsWeingartenQ_pos hD hd
  have hη := mpsEta_bounds hD hd
  have hη_pow_nonneg : 0 ≤ mpsEta D d ^ (n - 1) := pow_nonneg hη.1 _
  have hη_pow_le_one : mpsEta D d ^ (n - 1) ≤ 1 := pow_le_one₀ hη.1 hη.2.1.le
  unfold mpsOnSiteBothDesignVar
  rw [zero_mul, zero_mul, add_zero, mps_finite_factor_eq hD hd (n - 1)]
  have hD0 : 0 < D := by linarith
  have hd0 : 0 < d := by linarith
  have hden : 0 < D ^ 2 * d + 1 := by positivity
  have hrem_nonneg : 0 ≤ D ^ 2 * (D ^ 2 - 1) * d / (D ^ 2 * d + 1) := by
    have hD2 : 0 ≤ D ^ 2 - 1 := by nlinarith
    have hnum : 0 ≤ D ^ 2 * (D ^ 2 - 1) * d := by positivity
    exact div_nonneg hnum hden.le
  have hlow_eq :
      deltaO * (C4 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) =
        (C4 / mpsWeingartenQ D d ^ 2) * (deltaO * (mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)))) := by
    have hq' : mpsWeingartenQ D d ≠ 0 := hq.ne'
    have hd' : d ≠ 0 := hd0.ne'
    have hden' : D ^ 2 * d + 1 ≠ 0 := hden.ne'
    field_simp [hq', hd', hden']
  have hhi_sum :
      mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)) +
        D ^ 2 * (D ^ 2 - 1) * d / (D ^ 2 * d + 1) = D ^ 2 - 1 / d := by
    unfold mpsWeingartenQ
    have hd' : d ≠ 0 := hd0.ne'
    have hden' : D ^ 2 * d + 1 ≠ 0 := hden.ne'
    field_simp [hd', hden']
    ring
  constructor
  · rw [hlow_eq]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hC4 (sq_nonneg _))
    refine mul_le_mul_of_nonneg_left ?_ hDelta
    linarith [mul_nonneg hrem_nonneg hη_pow_nonneg]
  · have hstep :
        mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)) +
          D ^ 2 * (D ^ 2 - 1) * d / (D ^ 2 * d + 1) * mpsEta D d ^ (n - 1) ≤
        D ^ 2 - 1 / d := by
      rw [← hhi_sum]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hstep hDelta) (div_nonneg hC4 (sq_nonneg (mpsWeingartenQ D d)))
    calc
      (C4 / mpsWeingartenQ D d ^ 2) *
          (deltaO * (mpsWeingartenQ D d / (d * (D ^ 2 * d + 1)) +
            D ^ 2 * (D ^ 2 - 1) * d / (D ^ 2 * d + 1) * mpsEta D d ^ (n - 1)))
          ≤ (C4 / mpsWeingartenQ D d ^ 2) * (deltaO * (D ^ 2 - 1 / d)) := hmul
      _ = deltaO * (C4 * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) := by ring

/-- Corollary 1 & 2 (MPS barren plateau dichotomy): if `Δ(O)` decays as `c * r^n` (with
`Tr O = 0`), then the MPS variance decays as `O(r^n)`; conversely, if `Δ(O) ≥ c / (n+1)^k`
and `C_4 > 0`, then the on-site MPS variance is `Ω(1 / (n+1)^k)`. -/
theorem mps_corollaries_dichotomy {D d C4 : ℝ} (hD : 1 ≤ D) (hd : 2 ≤ d) (hC4 : 0 ≤ C4) :
    (∀ (deltaO : ℕ → ℝ) (c r : ℝ), (∀ n : ℕ, 0 ≤ deltaO n) → (∀ n : ℕ, deltaO n ≤ c * r ^ n) →
      ∀ n : ℕ, mpsOnSiteBothDesignVar D d n C4 (deltaO n) 0 ≤
        (c * (C4 * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2)) * r ^ n) ∧
    (∀ (deltaO : ℕ → ℝ) (c : ℝ) (k : ℕ), (∀ n : ℕ, 0 ≤ deltaO n) →
      (∀ n : ℕ, c / ((n : ℝ) + 1) ^ k ≤ deltaO n) →
      ∀ n : ℕ, (c * (C4 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1)))) / ((n : ℝ) + 1) ^ k ≤
        mpsOnSiteBothDesignVar D d n C4 (deltaO n) 0) := by
  have hq : 0 < mpsWeingartenQ D d := mpsWeingartenQ_pos hD hd
  have hD0 : 0 < D := by linarith
  have hd0 : 0 < d := by linarith
  have hden : 0 < D ^ 2 * d + 1 := by positivity
  have hconst_hi : 0 ≤ C4 * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2 := by
    have hDd : 1 / d ≤ D ^ 2 := by
      have h1 : 1 ≤ D ^ 2 := by nlinarith
      have h2 : 1 ≤ D ^ 2 * d := by nlinarith
      rw [div_le_iff₀ hd0]
      linarith
    exact div_nonneg (mul_nonneg hC4 (sub_nonneg.mpr hDd)) (sq_nonneg _)
  have hconst_lo : 0 ≤ C4 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1)) := by
    have hdenom : 0 < mpsWeingartenQ D d * d * (D ^ 2 * d + 1) := by positivity
    exact div_nonneg hC4 hdenom.le
  refine ⟨fun deltaO c r hnn hle n => ?_, fun deltaO c k hnn hge n => ?_⟩
  · have h := (mps_theorem1_traceless_sandwich hD hd hC4 (hnn n) n).2
    calc
      mpsOnSiteBothDesignVar D d n C4 (deltaO n) 0
          ≤ deltaO n * (C4 * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) := h
      _ ≤ (c * r ^ n) * (C4 * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2) :=
          mul_le_mul_of_nonneg_right (hle n) hconst_hi
      _ = (c * (C4 * (D ^ 2 - 1 / d) / mpsWeingartenQ D d ^ 2)) * r ^ n := by ring
  · have h := (mps_theorem1_traceless_sandwich hD hd hC4 (hnn n) n).1
    calc
      (c * (C4 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1)))) / ((n : ℝ) + 1) ^ k
          = (c / ((n : ℝ) + 1) ^ k) * (C4 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) := by ring
      _ ≤ deltaO n * (C4 / (mpsWeingartenQ D d * d * (D ^ 2 * d + 1))) :=
          mul_le_mul_of_nonneg_right (hge n) hconst_lo
      _ ≤ mpsOnSiteBothDesignVar D d n C4 (deltaO n) 0 := h

/-- Lemma 2 + Theorem 2 (MPS linear XEB no-go theorem): averaging the exact on-site MPS
variance of `O_χ(V)` over an `n`-qubit Haar random unitary `V` is bounded above by
`(2 / (2^n + 1)) * (C_4 (D² - 1/2) / (4 D² - 1)²)` — exponentially small in `n` for fixed
bond dimension `D`. -/
theorem mps_theorem2_linear_xeb_haar_bound (n : ℕ) (hn : 1 ≤ n)
    {D C4 : ℝ} (hD : 1 ≤ D) (hC4 : 0 ≤ C4)
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ)]
    (ψ₀ : Fin 2 × (Fin (n - 1) → Fin 2) → ℂ) (hψ₀ : star ψ₀ ⬝ᵥ ψ₀ = 1) :
    (∫ V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ,
      mpsOnSiteBothDesignVar D 2 n C4 (tracelessHSNormSq (linearXEBObservable V ψ₀)) 0
      ∂normalizedUnitaryHaar) ≤
      (2 / ((2 : ℝ) ^ n + 1)) * (C4 * (D ^ 2 - 1 / 2) / mpsWeingartenQ D 2 ^ 2) := by
  set α : ℝ :=
    (C4 / mpsWeingartenQ D 2 ^ 2) *
      (-(1 / 2) + D * mpsXi D 2 * mpsGamma D 2 (n - 1) + D ^ 2 * mpsEta D 2 ^ (n - 1))
  have hpoint (V : Matrix.unitaryGroup (Fin 2 × (Fin (n - 1) → Fin 2)) ℂ) :
      mpsOnSiteBothDesignVar D 2 n C4 (tracelessHSNormSq (linearXEBObservable V ψ₀)) 0 =
        tracelessHSNormSq (linearXEBObservable V ψ₀) * α := by
    unfold mpsOnSiteBothDesignVar
    dsimp only [α]
    ring
  simp_rw [hpoint, integral_mul_const,
    haar_avg_tracelessHSNormSq_linearXEB_qubits n hn ψ₀ hψ₀]
  have hle_α : α ≤ C4 * (D ^ 2 - 1 / 2) / mpsWeingartenQ D 2 ^ 2 := by
    have h := (mps_theorem1_traceless_sandwich hD (by norm_num : (2 : ℝ) ≤ 2) hC4
      (by norm_num : (0 : ℝ) ≤ 1) n).2
    unfold mpsOnSiteBothDesignVar at h
    dsimp only [α]
    have h1 :
        (C4 / mpsWeingartenQ D 2 ^ 2) *
          (1 * (-(1 / 2) + D * mpsXi D 2 * mpsGamma D 2 (n - 1) + D ^ 2 * mpsEta D 2 ^ (n - 1)) +
            0 * ((D ^ 2 - 1) / 2) * mpsEta D 2 ^ (n - 1)) =
        (C4 / mpsWeingartenQ D 2 ^ 2) *
          (-(1 / 2) + D * mpsXi D 2 * mpsGamma D 2 (n - 1) + D ^ 2 * mpsEta D 2 ^ (n - 1)) := by
      ring
    rw [h1, one_mul] at h
    exact h
  have hpos : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ n + 1) := by positivity
  exact mul_le_mul_of_nonneg_left hle_α hpos

end QatlibQuantumMachineLearning.Papers.LocalScram22
