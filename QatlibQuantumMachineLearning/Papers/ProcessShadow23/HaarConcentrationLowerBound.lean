module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.UnitaryDesignLowerBounds
public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarGaussian
public import Qatlib.Concepts.Query.Oracles.CompressedQuery.CyclicRecord.Action
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Unconditional Haar exponential concentration and diamond-distance query lower
bound for Haar-random unitaries (Section 5.4: Theorem 4, Eqs. (60) and (108)–(117)).

In addition to the 2-Lipschitz bound relative to Hilbert-Schmidt distance
(Eqs. (109)–(115)), this module proves the full two-sided concentration bound
`Pr_{U ∼ μ_H}[|tr(O UρU†) - Tr(O)/d| > τ] ≤ 2 exp(-d τ² / 48)` unconditionally
from elementary Gaussian-Haar moment identities and MGF bounds, discharging
Theorem 4 without any external log-Sobolev hypothesis. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Matrix MeasureTheory Filter WithLp
open Qatlib.Foundations.PureStateMath (Reg ApplyGate)
open Qatlib.Papers.AmpInvReqTang26.Reductions
  (gkkt_complex_gaussian_moment gkkt_radial_gaussian_integrable gkkt_radial_gaussian_moment)
open Qatlib.Concepts.CompressedQuery.CyclicRecord (matrixAction)
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
  (normalizedUnitaryHaar complex_unitary_isCompact)
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign (hsNormSq)
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### Elementary one-dimensional exponential inequalities -/

section ElementaryInequalities

private theorem one_sub_mul_exp_add_sq_ge_one {u : ℝ} (hu : u ≤ 1 / 2) :
    1 ≤ (1 - u) * Real.exp (u + u ^ 2) := by
  let g : ℝ → ℝ := fun x => (1 - x) * Real.exp (x + x ^ 2)
  have hDeriv (x : ℝ) : HasDerivAt g (x * (1 - 2 * x) * Real.exp (x + x ^ 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun t : ℝ => t + t ^ 2) (1 + 2 * x) x := by
      simpa [pow_one] using (hasDerivAt_id x).fun_add (hasDerivAt_pow 2 x)
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (t + t ^ 2))
        (Real.exp (x + x ^ 2) * (1 + 2 * x)) x := h2.exp
    convert h1.mul h3 using 1
    ring
  have hDerivEq (x : ℝ) : deriv g x = x * (1 - 2 * x) * Real.exp (x + x ^ 2) :=
    (hDeriv x).deriv
  have hDiff : Differentiable ℝ g := fun x => (hDeriv x).differentiableAt
  have hAtZero : g 0 = 1 := by simp [g]
  rcases le_total 0 u with hNonneg | hNonpos
  · have hMono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hDiff.continuous.continuousOn
        hDiff.differentiableOn fun x hx => ?_
      rw [interior_Icc] at hx
      rw [hDerivEq]
      have h1 : 0 ≤ x := hx.1.le
      have h2 : 0 ≤ 1 - 2 * x := by linarith [hx.2]
      positivity
    simpa [hAtZero] using hMono ⟨le_rfl, by norm_num⟩ ⟨hNonneg, hu⟩ hNonneg
  · have hAnti : AntitoneOn g (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hDiff.continuous.continuousOn
        hDiff.differentiableOn fun x hx => ?_
      rw [interior_Iic] at hx
      rw [hDerivEq]
      have hExp : 0 < Real.exp (x + x ^ 2) := Real.exp_pos _
      have hxNeg : x < 0 := Set.mem_Iio.mp hx
      have hPoly : x * (1 - 2 * x) ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hPoly hExp.le
    simpa [hAtZero] using hAnti hNonpos (le_rfl : (0 : ℝ) ≤ 0) hNonpos

private theorem exp_sub_self_le_cosh_sqrt_two (x : ℝ) :
    Real.exp x - x ≤ (Real.exp (Real.sqrt 2 * x) + Real.exp (-(Real.sqrt 2 * x))) / 2 := by
  let a : ℝ := Real.sqrt 2
  have haSq : a ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have haGe1 : 1 ≤ a := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    exact h1
  let f : ℝ → ℝ := fun t => (Real.exp (a * t) + Real.exp (-(a * t))) / 2 - (Real.exp t - t)
  let df : ℝ → ℝ := fun t => a * (Real.exp (a * t) - Real.exp (-(a * t))) / 2 - (Real.exp t - 1)
  have hDerivF (t : ℝ) : HasDerivAt f (df t) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(a * s))) (Real.exp (-(a * t)) * (-a)) t := by
      simpa using (((hasDerivAt_id t).const_mul a).neg).exp
    have h3 : HasDerivAt (fun s : ℝ => (Real.exp (a * s) + Real.exp (-(a * s))) / 2)
        ((Real.exp (a * t) * a + Real.exp (-(a * t)) * (-a)) / 2) t :=
      (h1.add h2).div_const 2
    have h4 : HasDerivAt (fun s : ℝ => Real.exp s - s) (Real.exp t - 1) t :=
      (Real.hasDerivAt_exp t).sub (hasDerivAt_id t)
    convert h3.sub h4 using 1
    dsimp [df]
    ring
  have hDerivDF (t : ℝ) :
      HasDerivAt df (Real.exp (a * t) + Real.exp (-(a * t)) - Real.exp t) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (a * s)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(a * s))) (Real.exp (-(a * t)) * (-a)) t := by
      simpa using (((hasDerivAt_id t).const_mul a).neg).exp
    have h3 : HasDerivAt (fun s : ℝ => a * (Real.exp (a * s) - Real.exp (-(a * s))) / 2)
        (a * (Real.exp (a * t) * a - Real.exp (-(a * t)) * (-a)) / 2) t :=
      ((h1.sub h2).const_mul a).div_const 2
    have h4 : HasDerivAt (fun s : ℝ => Real.exp s - 1) (Real.exp t - 0) t :=
      (Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))
    convert h3.sub h4 using 1
    have hMul : a * (Real.exp (a * t) * a - Real.exp (-(a * t)) * -a) / 2 =
        (a ^ 2 / 2) * (Real.exp (a * t) + Real.exp (-(a * t))) := by ring
    rw [hMul, haSq]
    ring
  have hDDFNonneg (t : ℝ) : 0 ≤ Real.exp (a * t) + Real.exp (-(a * t)) - Real.exp t := by
    rcases le_total 0 t with ht | ht
    · have hle : Real.exp t ≤ Real.exp (a * t) := Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_pos (-(a * t))]
    · have hle : Real.exp t ≤ Real.exp (-(a * t)) := Real.exp_le_exp.mpr (by nlinarith)
      linarith [Real.exp_pos (a * t)]
  have hDFMono : Monotone df := by
    refine monotone_of_deriv_nonneg (fun t => (hDerivDF t).differentiableAt) fun t => ?_
    rw [(hDerivDF t).deriv]
    exact hDDFNonneg t
  have hDFZero : df 0 = 0 := by simp [df]
  have hFZero : f 0 = 0 := by simp [f]
  have hDiffF : Differentiable ℝ f := fun t => (hDerivF t).differentiableAt
  have hFNonneg : 0 ≤ f x := by
    rcases le_total 0 x with hx | hx
    · have hMono : MonotoneOn f (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hDiffF.continuous.continuousOn
          hDiffF.differentiableOn fun t ht => ?_
        rw [interior_Ici] at ht
        rw [(hDerivF t).deriv, ← hDFZero]
        exact hDFMono ht.le
      simpa [hFZero] using hMono (le_rfl : (0 : ℝ) ≤ 0) hx hx
    · have hAnti : AntitoneOn f (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hDiffF.continuous.continuousOn
          hDiffF.differentiableOn fun t ht => ?_
        rw [interior_Iic] at ht
        rw [(hDerivF t).deriv, ← hDFZero]
        exact hDFMono ht.le
      simpa [hFZero] using hAnti hx (le_rfl : (0 : ℝ) ≤ 0) hx
  dsimp [f, a] at hFNonneg
  linarith

end ElementaryInequalities

/-! ### 2-Lipschitz bound relative to Hilbert-Schmidt distance (Eqs. (109)–(115)) -/

section Lipschitz

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
private theorem hsNormSq_eq_sum_norm_sq (A : Matrix I I ℂ) :
    hsNormSq A = ∑ i : I, ∑ j : I, ‖A i j‖ ^ 2 := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : star (A i j) * A i j = ((‖A i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [h, Complex.ofReal_re]

private theorem l2_opNorm_le_sqrt_hsNormSq (A : Matrix I I ℂ) :
    ‖A‖ ≤ Real.sqrt (hsNormSq A) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hHSNonneg : 0 ≤ hsNormSq A := by
    rw [hsNormSq_eq_sum_norm_sq]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hSq : ‖Matrix.toEuclideanLin A x‖ ^ 2 ≤ hsNormSq A * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hsNormSq_eq_sum_norm_sq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖∑ j : I, A i j * x j‖ ^ 2 ≤ (∑ j : I, ‖A i j‖ ^ 2) * ∑ j : I, ‖x j‖ ^ 2
    have h1 : ‖∑ j : I, A i j * x j‖ ≤ ∑ j : I, ‖A i j‖ * ‖x j‖ := by
      calc
        ‖∑ j : I, A i j * x j‖ ≤ ∑ j : I, ‖A i j * x j‖ := norm_sum_le _ _
        _ = ∑ j : I, ‖A i j‖ * ‖x j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖A i j‖) (fun j => ‖x j‖)
    have h1Sq : ‖∑ j : I, A i j * x j‖ ^ 2 ≤ (∑ j : I, ‖A i j‖ * ‖x j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact h1Sq.trans h2
  have hRhs : (Real.sqrt (hsNormSq A) * ‖x‖) ^ 2 = hsNormSq A * ‖x‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hHSNonneg]
  rw [← hRhs] at hSq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hSq

private theorem toEuclideanLin_norm_le (M : Matrix I I ℂ) (x : EuclideanSpace ℂ I) :
    ‖Matrix.toEuclideanLin M x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x

private theorem unitary_toEuclideanLin_norm (U : Matrix.unitaryGroup I ℂ)
    (v : EuclideanSpace ℂ I) : ‖Matrix.toEuclideanLin (U : Matrix I I ℂ) v‖ = ‖v‖ := by
  have hU : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp U.2
  have hSq : ‖Matrix.toEuclideanLin (U : Matrix I I ℂ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hDot (w : I → ℂ) : (∑ p, ‖w p‖ ^ 2 : ℝ) = (star w ⬝ᵥ w).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hm : star (w p) * w p = ((‖w p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hm, Complex.ofReal_re]
    change (∑ p, ‖Matrix.mulVec (U : Matrix I I ℂ) v.ofLp p‖ ^ 2 : ℝ) = ∑ p, ‖v.ofLp p‖ ^ 2
    rw [hDot, hDot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
      Matrix.vecMul_one]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (U : Matrix I I ℂ) v), norm_nonneg v]

private theorem trace_unitary_spectral_decomp (O : HermitianMat I ℂ) (ρ : MState I)
    (U : Matrix.unitaryGroup I ℂ) :
    inner ℝ O ((CPTPMap.ofUnitary U) ρ).M =
      ∑ j : I, ρ.M.H.eigenvalues j *
        (inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
          (Matrix.toEuclideanLin O.mat
            (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)))).re := by
  let V := (ρ.M.H.eigenvectorUnitary : Matrix I I ℂ)
  have hSpec : ρ.M.mat = V * Matrix.diagonal (RCLike.ofReal ∘ ρ.M.H.eigenvalues) * Vᴴ := by
    simpa [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using ρ.M.H.spectral_theorem
  have hUV : (U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ =
      ((U : Matrix I I ℂ) * V) * Matrix.diagonal (RCLike.ofReal ∘ ρ.M.H.eigenvalues) *
        ((U : Matrix I I ℂ) * V)ᴴ := by
    conv_lhs => rw [hSpec]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [HermitianMat.inner_eq_re_trace]
  change (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace.re = _
  rw [hUV]
  have hTrCyc :
      (O.mat * (((U : Matrix I I ℂ) * V) * Matrix.diagonal (RCLike.ofReal ∘ ρ.M.H.eigenvalues) *
        ((U : Matrix I I ℂ) * V)ᴴ)).trace =
      ((((U : Matrix I I ℂ) * V)ᴴ * O.mat * ((U : Matrix I I ℂ) * V)) *
        Matrix.diagonal (RCLike.ofReal ∘ ρ.M.H.eigenvalues)).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hTrCyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hCol (i : I) :
      ((U : Matrix I I ℂ) * V) i j =
        Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j) i := by
    change ∑ k : I, (U : Matrix I I ℂ) i k * (ρ.M.H.eigenvectorBasis j) k =
      Matrix.mulVec (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j).ofLp i
    rfl
  have hQuad :
      (((U : Matrix I I ℂ) * V)ᴴ * O.mat * ((U : Matrix I I ℂ) * V)) j j =
        inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
          (Matrix.toEuclideanLin O.mat
            (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change ∑ b : I, (∑ a : I, star (((U : Matrix I I ℂ) * V) a j) * O.mat a b) *
        ((U : Matrix I I ℂ) * V) b j =
      ∑ a : I, star ((Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)) a) *
        ∑ b : I, O.mat a b * (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)) b
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hCol a, hCol b]
    ring
  have hQuadReal :
      (((U : Matrix I I ℂ) * V)ᴴ * O.mat * ((U : Matrix I I ℂ) * V)) j j *
        (ρ.M.H.eigenvalues j : ℂ) =
      (ρ.M.H.eigenvalues j : ℂ) *
        inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
          (Matrix.toEuclideanLin O.mat
            (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))) := by
    rw [hQuad, mul_comm]
  change ((((U : Matrix I I ℂ) * V)ᴴ * O.mat * ((U : Matrix I I ℂ) * V)) j j *
      ((ρ.M.H.eigenvalues j : ℝ) : ℂ)).re = _
  rw [hQuadReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Equations (109)–(115): for every Hermitian observable `O` with `‖O‖_∞ ≤ 1`
and every density state `ρ`, the map `U ↦ tr(O UρU†)` is `2`-Lipschitz with
respect to the Hilbert-Schmidt metric `‖U - V‖₂`. -/
theorem haar_expectation_hs_lipschitz (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I)
    (U V : Matrix.unitaryGroup I ℂ) :
    |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - inner ℝ O ((CPTPMap.ofUnitary V) ρ).M| ≤
      2 * Real.sqrt (hsNormSq ((U : Matrix I I ℂ) - (V : Matrix I I ℂ))) := by
  have hPos := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hSum : ∑ j : I, ρ.M.H.eigenvalues j = 1 := by
    have h := congrArg Complex.re ρ.M.H.sum_eigenvalues_eq_trace
    simpa using h.trans ρ.tr
  have hDiffOp : ‖(U : Matrix I I ℂ) - (V : Matrix I I ℂ)‖ ≤
      Real.sqrt (hsNormSq ((U : Matrix I I ℂ) - (V : Matrix I I ℂ))) :=
    l2_opNorm_le_sqrt_hsNormSq _
  have hPure (ψ : EuclideanSpace ℂ I) (hψ : ‖ψ‖ = 1) :
      |(inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) ψ)
          (Matrix.toEuclideanLin O.mat (Matrix.toEuclideanLin (U : Matrix I I ℂ) ψ))).re -
       (inner ℂ (Matrix.toEuclideanLin (V : Matrix I I ℂ) ψ)
          (Matrix.toEuclideanLin O.mat (Matrix.toEuclideanLin (V : Matrix I I ℂ) ψ))).re| ≤
        2 * ‖(U : Matrix I I ℂ) - (V : Matrix I I ℂ)‖ := by
    let u := Matrix.toEuclideanLin (U : Matrix I I ℂ) ψ
    let v := Matrix.toEuclideanLin (V : Matrix I I ℂ) ψ
    let Ou := Matrix.toEuclideanLin O.mat u
    let Ov := Matrix.toEuclideanLin O.mat v
    have huNorm : ‖u‖ = 1 := (unitary_toEuclideanLin_norm U ψ).trans hψ
    have hvNorm : ‖v‖ = 1 := (unitary_toEuclideanLin_norm V ψ).trans hψ
    have hDiffVec : u - v = Matrix.toEuclideanLin ((U : Matrix I I ℂ) - (V : Matrix I I ℂ)) ψ := by
      ext k
      simp [u, v]
    have hDiffNorm : ‖u - v‖ ≤ ‖(U : Matrix I I ℂ) - (V : Matrix I I ℂ)‖ := by
      rw [hDiffVec]
      exact (toEuclideanLin_norm_le _ ψ).trans_eq (by rw [hψ, mul_one])
    have hOuNorm : ‖Ou‖ ≤ 1 := by
      exact (toEuclideanLin_norm_le O.mat u).trans (by rw [huNorm, mul_one]; exact hO)
    have hOuvNorm : ‖Matrix.toEuclideanLin O.mat (u - v)‖ ≤ ‖u - v‖ := by
      exact (toEuclideanLin_norm_le O.mat (u - v)).trans (by nlinarith [norm_nonneg (u - v)])
    have hSplit : inner ℂ u Ou - inner ℂ v Ov =
        inner ℂ (u - v) Ou + inner ℂ v (Matrix.toEuclideanLin O.mat (u - v)) := by
      rw [inner_sub_left, map_sub, inner_sub_right]
      ring
    calc
      |(inner ℂ u Ou).re - (inner ℂ v Ov).re|
          = |(inner ℂ u Ou - inner ℂ v Ov).re| := by rw [Complex.sub_re]
      _ ≤ ‖inner ℂ u Ou - inner ℂ v Ov‖ := Complex.abs_re_le_norm _
      _ = ‖inner ℂ (u - v) Ou + inner ℂ v (Matrix.toEuclideanLin O.mat (u - v))‖ := by rw [hSplit]
      _ ≤ ‖inner ℂ (u - v) Ou‖ + ‖inner ℂ v (Matrix.toEuclideanLin O.mat (u - v))‖ := norm_add_le _ _
      _ ≤ ‖u - v‖ * ‖Ou‖ + ‖v‖ * ‖Matrix.toEuclideanLin O.mat (u - v)‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ ‖u - v‖ * 1 + 1 * ‖u - v‖ := by
            gcongr
            exact hvNorm.le
      _ = 2 * ‖u - v‖ := by ring
      _ ≤ 2 * ‖(U : Matrix I I ℂ) - (V : Matrix I I ℂ)‖ := by linarith
  rw [trace_unitary_spectral_decomp O ρ U, trace_unitary_spectral_decomp O ρ V,
    ← Finset.sum_sub_distrib]
  calc
    |∑ j : I, (ρ.M.H.eigenvalues j *
        (inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
          (Matrix.toEuclideanLin O.mat
            (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)))).re -
        ρ.M.H.eigenvalues j *
        (inner ℂ (Matrix.toEuclideanLin (V : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
          (Matrix.toEuclideanLin O.mat
            (Matrix.toEuclideanLin (V : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)))).re)|
        ≤ ∑ j : I, |ρ.M.H.eigenvalues j *
            ((inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
                (Matrix.toEuclideanLin O.mat
                  (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)))).re -
              (inner ℂ (Matrix.toEuclideanLin (V : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
                (Matrix.toEuclideanLin O.mat
                  (Matrix.toEuclideanLin (V : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)))).re)| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun j _ => by ring_nf
    _ ≤ ∑ j : I, ρ.M.H.eigenvalues j * (2 * ‖(U : Matrix I I ℂ) - (V : Matrix I I ℂ)‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hPos.eigenvalues_nonneg j)]
          exact mul_le_mul_of_nonneg_left
            (hPure (ρ.M.H.eigenvectorBasis j) (ρ.M.H.eigenvectorBasis.orthonormal.1 j))
            (hPos.eigenvalues_nonneg j)
    _ = 2 * ‖(U : Matrix I I ℂ) - (V : Matrix I I ℂ)‖ := by
          rw [← Finset.sum_mul, hSum, one_mul]
    _ ≤ 2 * Real.sqrt (hsNormSq ((U : Matrix I I ℂ) - (V : Matrix I I ℂ))) := by linarith

end Lipschitz

/-! ### Householder unitary column extension and right Haar invariance -/

section UnitaryHouseholderAndRightInvariance

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem exists_unitary_col_eq (e₀ : I) (y : EuclideanSpace ℂ I) (hy : ‖y‖ = 1) :
    ∃ W : Matrix.unitaryGroup I ℂ, ∀ k : I, (W : Matrix I I ℂ) k e₀ = y k := by
  let θ : ℂ := if y e₀ = 0 then 1 else y e₀ / (‖y e₀‖ : ℂ)
  have hθNorm : ‖θ‖ = 1 := by
    dsimp [θ]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hθConjMul : star θ * θ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hθNorm]
    norm_num
  have hθMulConj : θ * star θ = 1 := by rw [mul_comm, hθConjMul]
  let z : I → ℂ := fun k => star θ * y k
  have hzNormSq : ∑ k : I, star (z k) * z k = 1 := by
    have hySq : (∑ k : I, ‖y k‖ ^ 2 : ℝ) = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hy, one_pow]
    calc
      ∑ k : I, star (z k) * z k
          = ∑ k : I, (star θ * θ) * (star (y k) * y k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            simp only [z, star_mul', star_star]
            ring
      _ = ∑ k : I, ((‖y k‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hθConjMul, one_mul, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      _ = ((∑ k : I, ‖y k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hySq, Complex.ofReal_one]
  have hzE0 : z e₀ = (‖y e₀‖ : ℂ) := by
    dsimp only [z, θ]
    split_ifs with h0
    · simp [h0]
    · rw [Complex.star_def, map_div₀, Complex.conj_ofReal]
      have hMul : starRingEnd ℂ (y e₀) * y e₀ = ((‖y e₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      have hNe : (‖y e₀‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
      calc
        starRingEnd ℂ (y e₀) / (‖y e₀‖ : ℂ) * y e₀
            = (starRingEnd ℂ (y e₀) * y e₀) / (‖y e₀‖ : ℂ) := by ring
        _ = ((‖y e₀‖ ^ 2 : ℝ) : ℂ) / (‖y e₀‖ : ℂ) := by rw [hMul]
        _ = (‖y e₀‖ : ℂ) := by push_cast; field_simp [hNe]
  let e : I → ℂ := fun k => if k = e₀ then 1 else 0
  by_cases hze : z = e
  · refine ⟨⟨θ • (1 : Matrix I I ℂ), ?_⟩, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        hθMulConj, one_smul]
    · intro k
      have hk := congrFun hze k
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have hyk : y k = θ * z k := by
        dsimp only [z]
        rw [← mul_assoc, hθMulConj, one_mul]
      rw [hyk, hk]
      dsimp only [e]
      split_ifs <;> simp
  · let v : I → ℂ := fun k => z k - e k
    have hvSqReal : 0 < ∑ k : I, ‖v k‖ ^ 2 := by
      have hEx : ∃ k : I, v k ≠ 0 := by
        by_contra hAll
        push Not at hAll
        apply hze
        funext k
        exact sub_eq_zero.mp (hAll k)
      rcases hEx with ⟨k, hk⟩
      exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hk))
        (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ k))
    let s : ℂ := ((∑ k : I, ‖v k‖ ^ 2 : ℝ) : ℂ)
    have hsNe : s ≠ 0 := Complex.ofReal_ne_zero.mpr hvSqReal.ne'
    have hsEq : ∑ k : I, star (v k) * v k = s := by
      dsimp only [s]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    have hsReal : star s = s := by
      dsimp only [s]
      rw [Complex.star_def, Complex.conj_ofReal]
    have hsFormula : s = 2 * (1 - (‖y e₀‖ : ℂ)) := by
      rw [← hsEq]
      have h1 : ∑ k : I, star (v k) * v k =
          (∑ k : I, star (z k) * z k) - (∑ k : I, star (z k) * e k) -
          (∑ k : I, star (e k) * z k) + (∑ k : I, star (e k) * e k) := by
        simp only [v, star_sub]
        have hexp (k : I) :
            (star (z k) - star (e k)) * (z k - e k) =
              star (z k) * z k - star (z k) * e k - star (e k) * z k + star (e k) * e k := by ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have he1 : ∑ k : I, star (z k) * e k = (‖y e₀‖ : ℂ) := by
        simp [e, hzE0]
      have he2 : ∑ k : I, star (e k) * z k = (‖y e₀‖ : ℂ) := by
        simp [e, hzE0]
      have he3 : ∑ k : I, star (e k) * e k = 1 := by simp [e]
      rw [h1, hzNormSq, he1, he2, he3]
      ring
    let R : Matrix I I ℂ := (1 : Matrix I I ℂ) - ((2 : ℂ) / s) • Matrix.of (fun i j => v i * star (v j))
    have hRHerm : Rᴴ = R := by
      ext i j
      simp only [R, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, star_sub, star_mul', star_div₀,
        hsReal, star_star]
      have h2 : star (2 : ℂ) = 2 := by simp
      have h1 : star (if j = i then (1 : ℂ) else 0) = if i = j then 1 else 0 := by
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [h2, h1]
      ring
    have hRSq : R * R = 1 := by
      ext i j
      simp only [R, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul]
      have hSumV : ∑ k : I, (2 / s * (v i * star (v k))) * (2 / s * (v k * star (v j))) =
          4 / s * (v i * star (v j)) := by
        calc
          ∑ k : I, (2 / s * (v i * star (v k))) * (2 / s * (v k * star (v j)))
              = (4 / s ^ 2 * (v i * star (v j))) * ∑ k : I, star (v k) * v k := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = (4 / s ^ 2 * (v i * star (v j))) * s := by rw [hsEq]
          _ = 4 / s * (v i * star (v j)) := by field_simp [hsNe]
      have hExpand :
          ∑ k : I, ((if i = k then (1 : ℂ) else 0) - 2 / s * (v i * star (v k))) *
            ((if k = j then (1 : ℂ) else 0) - 2 / s * (v k * star (v j))) =
          (if i = j then (1 : ℂ) else 0) - 2 / s * (v i * star (v j)) -
            2 / s * (v i * star (v j)) +
            ∑ k : I, (2 / s * (v i * star (v k))) * (2 / s * (v k * star (v j))) := by
        have hTerm (k : I) :
            ((if i = k then (1 : ℂ) else 0) - 2 / s * (v i * star (v k))) *
              ((if k = j then (1 : ℂ) else 0) - 2 / s * (v k * star (v j))) =
            (if i = k then (if k = j then (1 : ℂ) else 0) else 0) -
              (if i = k then 2 / s * (v k * star (v j)) else 0) -
              (if k = j then 2 / s * (v i * star (v k)) else 0) +
              (2 / s * (v i * star (v k))) * (2 / s * (v k * star (v j))) := by
          split_ifs <;> ring
        simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp
      rw [hExpand, hSumV]
      ring
    refine ⟨⟨θ • R, ?_⟩, ?_⟩
    · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, hRHerm, hRSq, hθMulConj, one_smul]
    · intro k
      simp only [Matrix.smul_apply, R, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul]
      have hvE0 : star (v e₀) = -(s / 2) := by
        dsimp only [v, e]
        rw [ite_eq_left rfl, hzE0, star_sub, star_one, Complex.star_def, Complex.conj_ofReal, hsFormula]
        ring
      have hRk : (if k = e₀ then (1 : ℂ) else 0) - 2 / s * (v k * star (v e₀)) = z k := by
        rw [hvE0]
        have hCancel : 2 / s * (v k * -(s / 2)) = -v k := by field_simp [hsNe]
        rw [hCancel]
        dsimp only [v, e]
        ring
      rw [hRk]
      dsimp only [z]
      rw [← mul_assoc, hθMulConj, one_mul]

private theorem normalizedUnitaryHaar_map_mul_right
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (W : Matrix.unitaryGroup I ℂ) :
    Measure.map (fun U : Matrix.unitaryGroup I ℂ => U * W) normalizedUnitaryHaar =
      normalizedUnitaryHaar := by
  let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  let H : Measure (Matrix.unitaryGroup I ℂ) := normalizedUnitaryHaar
  let Ht := Measure.map (fun U : Matrix.unitaryGroup I ℂ => U * W) H
  let : Measure.IsHaarMeasure H := by
    unfold H normalizedUnitaryHaar
    infer_instance
  let : Measure.IsMulLeftInvariant Ht := isMulLeftInvariant_map_mul_right W
  let : IsProbabilityMeasure Ht := by
    constructor
    change Measure.map (fun U : Matrix.unitaryGroup I ℂ => U * W) H Set.univ = 1
    rw [Measure.map_apply (measurable_mul_const W) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace Ht H
  have hMass := congrArg (fun μ : Measure (Matrix.unitaryGroup I ℂ) => μ Set.univ) h
  simp only [measure_univ, Measure.smul_apply] at hMass
  change (1 : ℝ≥0∞) = Measure.haarScalarFactor Ht H * 1 at hMass
  rw [mul_one] at hMass
  change Ht = H
  have hc : Measure.haarScalarFactor Ht H = (1 : NNReal) := by exact_mod_cast hMass.symm
  rw [h, hc, one_smul]

private theorem integral_normalizedUnitaryHaar_mul_right
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (W : Matrix.unitaryGroup I ℂ) (f : Matrix.unitaryGroup I ℂ → ℝ) (hf : Continuous f) :
    (∫ U : Matrix.unitaryGroup I ℂ, f (U * W) ∂normalizedUnitaryHaar) =
      ∫ U : Matrix.unitaryGroup I ℂ, f U ∂normalizedUnitaryHaar := by
  have h := integral_map_of_stronglyMeasurable (μ := normalizedUnitaryHaar)
    (measurable_mul_const W) hf.stronglyMeasurable
  rw [normalizedUnitaryHaar_map_mul_right W] at h
  exact h.symm

end UnitaryHouseholderAndRightInvariance

/-! ### Complex Gaussian MGF and exact Haar-Gaussian moment identity -/

section ComplexGaussianAndMoments

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem complex_gaussian_scaled_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) (volume : Measure ℂ) := by
  have hBase : Integrable (fun z : ℂ => Real.exp (-(‖z‖ ^ 2))) (volume : Measure ℂ) := by
    have h0 := gkkt_radial_gaussian_integrable (E := ℂ) (volume : Measure ℂ) 0 0
      (by simp [Complex.finrank_real_complex])
    simpa only [Nat.mul_zero, pow_zero, one_mul] using h0
  let r : ℝ := Real.sqrt a
  have hrPos : 0 < r := Real.sqrt_pos.mpr ha
  have hComp : Integrable (fun z : ℂ => Real.exp (-(‖r • z‖ ^ 2))) (volume : Measure ℂ) :=
    hBase.comp_smul hrPos.ne'
  refine hComp.congr (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrPos, mul_pow, Real.sq_sqrt ha.le]
  ring_nf

private theorem complex_gaussian_scaled_integral {a : ℝ} (ha : 0 < a) :
    (∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2)) = Real.pi / a := by
  let r : ℝ := Real.sqrt a
  have hrPos : 0 < r := Real.sqrt_pos.mpr ha
  have hEq : (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)) =
      fun z : ℂ => Real.exp (-(‖r • z‖ ^ 2)) := by
    funext z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrPos, mul_pow, Real.sq_sqrt ha.le]
    ring_nf
  rw [hEq]
  have hScale := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
    (fun z : ℂ => Real.exp (-(‖z‖ ^ 2))) r (hR := hrPos.le)
  have h0 : (∫ z : ℂ, Real.exp (-(‖z‖ ^ 2))) = Real.pi := by
    simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] using
      gkkt_complex_gaussian_moment 0
  rw [hScale, Complex.finrank_real_complex, smul_eq_mul, h0, Real.sq_sqrt ha.le, inv_mul_eq_div]

omit [DecidableEq I] in
private theorem product_gaussian_mgf_integrable (lam : I → ℝ) (hLam : ∀ k, |lam k| ≤ 2)
    (s : ℝ) (hs : |s| ≤ 1 / 4) :
    Integrable (fun z : I → ℂ =>
      Real.exp (s * ∑ k : I, lam k * ‖z k‖ ^ 2) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))
      (volume : Measure (I → ℂ)) := by
  have hFactor (z : I → ℂ) :
      Real.exp (s * ∑ k : I, lam k * ‖z k‖ ^ 2) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) =
        ∏ k : I, Real.exp (-(1 - s * lam k) * ‖z k‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hFactor]
  change Integrable (fun z : I → ℂ => ∏ k : I, Real.exp (-(1 - s * lam k) * ‖z k‖ ^ 2))
    (Measure.pi fun _ : I => (volume : Measure ℂ))
  refine Integrable.fintype_prod (f := fun k (z : ℂ) => Real.exp (-(1 - s * lam k) * ‖z‖ ^ 2))
    (μ := fun _ : I => (volume : Measure ℂ)) fun k => ?_
  have hProd : |s * lam k| ≤ 1 / 2 := by
    rw [abs_mul]
    calc
      |s| * |lam k| ≤ (1 / 4) * 2 := mul_le_mul hs (hLam k) (abs_nonneg _) (by norm_num)
      _ = 1 / 2 := by norm_num
  have hPos : 0 < 1 - s * lam k := by linarith [(abs_le.mp hProd).2]
  exact complex_gaussian_scaled_integrable hPos

private theorem product_gaussian_mgf_bound (lam : I → ℝ)
    (hSumZero : ∑ k : I, lam k = 0) (hLam : ∀ k, |lam k| ≤ 2)
    (hSqLe : ∑ k : I, (lam k) ^ 2 ≤ (Fintype.card I : ℝ))
    (s : ℝ) (hs : |s| ≤ 1 / 4) :
    (∫ z : I → ℂ,
        Real.exp (s * ∑ k : I, lam k * ‖z k‖ ^ 2) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) ≤
      Real.pi ^ Fintype.card I * Real.exp ((Fintype.card I : ℝ) * s ^ 2) := by
  have hFactor (z : I → ℂ) :
      Real.exp (s * ∑ k : I, lam k * ‖z k‖ ^ 2) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) =
        ∏ k : I, Real.exp (-(1 - s * lam k) * ‖z k‖ ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hFactor]
  rw [integral_fintype_prod_volume_eq_prod (f := fun k (z : ℂ) => Real.exp (-(1 - s * lam k) * ‖z‖ ^ 2))]
  have hPos (k : I) : 0 < 1 - s * lam k := by
    have hProd : |s * lam k| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hs (hLam k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith [(abs_le.mp hProd).2]
  have hULe (k : I) : s * lam k ≤ 1 / 2 := by
    have hProd : |s * lam k| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul hs (hLam k) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    exact (abs_le.mp hProd).2
  have hEval : (∏ k : I, ∫ z : ℂ, Real.exp (-(1 - s * lam k) * ‖z‖ ^ 2)) =
      Real.pi ^ Fintype.card I * ∏ k : I, (1 / (1 - s * lam k)) := by
    calc
      (∏ k : I, ∫ z : ℂ, Real.exp (-(1 - s * lam k) * ‖z‖ ^ 2))
          = ∏ k : I, (Real.pi * (1 / (1 - s * lam k))) :=
            Finset.prod_congr rfl fun k _ => by
              rw [complex_gaussian_scaled_integral (hPos k), div_eq_mul_one_div]
      _ = (∏ _k : I, Real.pi) * ∏ k : I, (1 / (1 - s * lam k)) := Finset.prod_mul_distrib
      _ = Real.pi ^ Fintype.card I * ∏ k : I, (1 / (1 - s * lam k)) := by
            rw [Finset.prod_const, Finset.card_univ]
  rw [hEval]
  have hPiPow : 0 ≤ Real.pi ^ Fintype.card I := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hPiPow
  have hProdBound : (∏ k : I, (1 / (1 - s * lam k))) ≤
      ∏ k : I, Real.exp (s * lam k + (s * lam k) ^ 2) := by
    have hEach (k : I) : 1 / (1 - s * lam k) ≤ Real.exp (s * lam k + (s * lam k) ^ 2) := by
      rw [div_le_iff₀ (hPos k)]
      have h1 := one_sub_mul_exp_add_sq_ge_one (hULe k)
      linarith
    have hFinset : ∀ (S : Finset I), (∏ k ∈ S, (1 / (1 - s * lam k))) ≤
        ∏ k ∈ S, Real.exp (s * lam k + (s * lam k) ^ 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S' ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hEach a) ih (Finset.prod_nonneg fun k _ => div_nonneg zero_le_one (hPos k).le)
          (Real.exp_pos _).le
    exact hFinset Finset.univ
  have hProdExp : (∏ k : I, Real.exp (s * lam k + (s * lam k) ^ 2)) =
      Real.exp (s ^ 2 * ∑ k : I, (lam k) ^ 2) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hSumZero, mul_zero, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  calc
    (∏ k : I, (1 / (1 - s * lam k)))
        ≤ Real.exp (s ^ 2 * ∑ k : I, (lam k) ^ 2) := hProdBound.trans_eq hProdExp
    _ ≤ Real.exp ((Fintype.card I : ℝ) * s ^ 2) := by
          apply Real.exp_le_exp.mpr
          nlinarith [sq_nonneg s]

private noncomputable def unitaryRealIsometry (U : Matrix.unitaryGroup I ℂ) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ I :=
  let A := matrixAction (U : Matrix I I ℂ) (by
    have h : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp U.2
    convert h using 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  ⟨A.toLinearEquiv.restrictScalars ℝ, A.norm_map⟩

private theorem unitaryRealIsometry_apply (U : Matrix.unitaryGroup I ℂ)
    (x : EuclideanSpace ℂ I) (k : I) :
    unitaryRealIsometry U x k = ApplyGate (U : Matrix I I ℂ) (WithLp.ofLp x) k := rfl

private theorem haar_diagonal_moment_eq_gaussian
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (e₀ : I) (lam : I → ℝ) (m : ℕ) :
    (∫ U : Matrix.unitaryGroup I ℂ,
        (∑ k : I, lam k * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2) ^ m ∂normalizedUnitaryHaar) *
      (((Fintype.card I - 1 + m).factorial : ℝ) / ((Fintype.card I - 1).factorial : ℝ)) =
    (∫ z : I → ℂ, (∑ k : I, lam k * ‖z k‖ ^ 2) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) /
      Real.pi ^ Fintype.card I := by
  let : Nonempty I := ⟨e₀⟩
  let d : ℕ := Fintype.card I - 1
  have hDim : Module.finrank ℝ (EuclideanSpace ℂ I) = 2 * (d + 1) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]
    exact congrArg (2 * ·) (Nat.sub_add_cancel Fintype.card_pos).symm
  let Q : EuclideanSpace ℂ I → ℝ := fun x => ∑ k : I, lam k * ‖x k‖ ^ 2
  let h : Matrix.unitaryGroup I ℂ → ℝ := fun U => ∑ k : I, lam k * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2
  let C : ℝ := ∑ k : I, |lam k|
  have hCNonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQBound (x : EuclideanSpace ℂ I) : |Q x| ≤ C * ‖x‖ ^ 2 := by
    calc
      |∑ k : I, lam k * ‖x k‖ ^ 2|
          ≤ ∑ k : I, |lam k * ‖x k‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : I, |lam k| * ‖x‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖x k‖)]
            have hle : ‖x k‖ ≤ ‖x‖ := PiLp.norm_apply_le x k
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (abs_nonneg _)
      _ = C * ‖x‖ ^ 2 := by rw [← Finset.sum_mul]
  let φ (U : Matrix.unitaryGroup I ℂ) (x : EuclideanSpace ℂ I) : ℝ :=
    (Q (unitaryRealIsometry U x)) ^ m * Real.exp (-(‖x‖ ^ 2))
  let g (x : EuclideanSpace ℂ I) : ℝ := ‖x‖ ^ (2 * m) * Real.exp (-(‖x‖ ^ 2))
  have hgInt : Integrable g (volume : Measure (EuclideanSpace ℂ I)) :=
    gkkt_radial_gaussian_integrable volume d m hDim
  have hContUEntry (k j : I) :
      Continuous (fun U : Matrix.unitaryGroup I ℂ => (U : Matrix I I ℂ) k j) :=
    (continuous_apply j).comp ((continuous_apply k).comp continuous_subtype_val)
  have hContH : Continuous h := by
    exact continuous_finsetSum _ fun k _ => continuous_const.mul ((hContUEntry k e₀).norm.pow 2)
  have hContPhi : Continuous (Function.uncurry φ) := by
    have hGate (k : I) : Continuous (fun ux : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I =>
        ApplyGate (ux.1 : Matrix I I ℂ) (WithLp.ofLp ux.2) k) := by
      unfold ApplyGate Matrix.mulVec dotProduct
      exact continuous_finsetSum _ fun j _ =>
        ((hContUEntry k j).comp continuous_fst).mul (by fun_prop)
    have hQCont : Continuous (fun ux : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I =>
        Q (unitaryRealIsometry ux.1 ux.2)) := by
      simp only [Q, unitaryRealIsometry_apply]
      exact continuous_finsetSum _ fun k _ => continuous_const.mul ((hGate k).norm.pow 2)
    have hExp : Continuous (fun ux : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I =>
        Real.exp (-(‖ux.2‖ ^ 2))) := by fun_prop
    exact (hQCont.pow m).mul hExp
  have hPhiInt : Integrable (Function.uncurry φ)
      (normalizedUnitaryHaar.prod (volume : Measure (EuclideanSpace ℂ I))) := by
    have hDom : Integrable (fun ux : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I => C ^ m * g ux.2)
        (normalizedUnitaryHaar.prod (volume : Measure (EuclideanSpace ℂ I))) :=
      (hgInt.const_mul (C ^ m)).comp_snd normalizedUnitaryHaar
    refine hDom.mono hContPhi.aestronglyMeasurable (Filter.Eventually.of_forall fun ux => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [Function.uncurry, φ, g]
    rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : 0 ≤ C ^ m * (‖ux.2‖ ^ (2 * m) * Real.exp (-(‖ux.2‖ ^ 2))))]
    have hQ1 : |Q (unitaryRealIsometry ux.1 ux.2)| ≤ C * ‖ux.2‖ ^ 2 := by
      simpa only [(unitaryRealIsometry ux.1).norm_map] using hQBound (unitaryRealIsometry ux.1 ux.2)
    have hPow : |Q (unitaryRealIsometry ux.1 ux.2)| ^ m ≤ C ^ m * ‖ux.2‖ ^ (2 * m) := by
      calc
        |Q (unitaryRealIsometry ux.1 ux.2)| ^ m
            ≤ (C * ‖ux.2‖ ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg _) hQ1 m
        _ = C ^ m * ‖ux.2‖ ^ (2 * m) := by rw [mul_pow, ← pow_mul]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le
  have hFirst (U : Matrix.unitaryGroup I ℂ) :
      (∫ x : EuclideanSpace ℂ I, φ U x) =
        ∫ x : EuclideanSpace ℂ I, (Q x) ^ m * Real.exp (-(‖x‖ ^ 2)) := by
    let A := unitaryRealIsometry U
    have hComp (x : EuclideanSpace ℂ I) : φ U x = (Q (A x)) ^ m * Real.exp (-(‖A x‖ ^ 2)) := by
      dsimp [φ, A]
      rw [(unitaryRealIsometry U).norm_map]
    simp_rw [hComp]
    exact A.measurePreserving.integral_comp A.toMeasurableEquiv.measurableEmbedding
      (fun x : EuclideanSpace ℂ I => (Q x) ^ m * Real.exp (-(‖x‖ ^ 2)))
  have hSecond (x : EuclideanSpace ℂ I) :
      (∫ U : Matrix.unitaryGroup I ℂ, φ U x ∂normalizedUnitaryHaar) =
        (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) * g x := by
    by_cases hx : x = 0
    · subst hx
      by_cases hm : m = 0
      · subst hm
        simp [φ, g, h]
      · have h2m : 2 * m ≠ 0 := by omega
        have hQZero (U : Matrix.unitaryGroup I ℂ) : Q (unitaryRealIsometry U 0) = 0 := by
          simp [Q, map_zero]
        have hPhiZero (U : Matrix.unitaryGroup I ℂ) : φ U 0 = 0 := by
          dsimp only [φ]
          rw [hQZero U, zero_pow hm, zero_mul]
        simp [hPhiZero, g, zero_pow h2m]
    · have hNormPos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : EuclideanSpace ℂ I := ((‖x‖ : ℂ)⁻¹) • x
      have hyNorm : ‖y‖ = 1 := by
        dsimp [y]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNormPos,
          inv_mul_cancel₀ hNormPos.ne']
      obtain ⟨W, hW⟩ := exists_unitary_col_eq e₀ y hyNorm
      have hScale (U : Matrix.unitaryGroup I ℂ) :
          Q (unitaryRealIsometry U x) = ‖x‖ ^ 2 * h (U * W) := by
        have hCoord (k : I) : unitaryRealIsometry U x k = (‖x‖ : ℂ) * ((U * W : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) k e₀ := by
          rw [unitaryRealIsometry_apply]
          have hxScale : x = ((‖x‖ : ℂ)) • y := by
            have hNe : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hNormPos.ne'
            simp [y, smul_smul, mul_inv_cancel₀ hNe]
          have hMul : ((U * W : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) k e₀ =
              ApplyGate (U : Matrix I I ℂ) (WithLp.ofLp y) k := by
            change ((U : Matrix I I ℂ) * (W : Matrix I I ℂ)) k e₀ =
              ∑ j : I, (U : Matrix I I ℂ) k j * y j
            rw [Matrix.mul_apply]
            exact Finset.sum_congr rfl fun j _ => by rw [hW j]
          rw [hMul]
          conv_lhs => rw [hxScale]
          simp [ApplyGate, Matrix.mulVec_smul]
        dsimp only [Q, h]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hCoord k, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNormPos, mul_pow]
        ring
      have hIntegrand (U : Matrix.unitaryGroup I ℂ) :
          φ U x = (h (U * W)) ^ m * g x := by
        dsimp only [φ, g]
        rw [hScale U, mul_pow, ← pow_mul]
        ring
      simp_rw [hIntegrand]
      rw [integral_mul_const]
      congr 1
      exact integral_normalizedUnitaryHaar_mul_right W (fun U => (h U) ^ m) (hContH.pow m)
  have hSwap :
      (∫ x : EuclideanSpace ℂ I, (Q x) ^ m * Real.exp (-(‖x‖ ^ 2))) =
      (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) *
        (∫ x : EuclideanSpace ℂ I, g x) := by
    calc
      (∫ x : EuclideanSpace ℂ I, (Q x) ^ m * Real.exp (-(‖x‖ ^ 2)))
          = ∫ U : Matrix.unitaryGroup I ℂ, (∫ x : EuclideanSpace ℂ I, φ U x) ∂normalizedUnitaryHaar := by
            simp only [hFirst, integral_const, probReal_univ, one_smul]
      _ = ∫ x : EuclideanSpace ℂ I, (∫ U : Matrix.unitaryGroup I ℂ, φ U x ∂normalizedUnitaryHaar) :=
            integral_integral_swap hPhiInt
      _ = ∫ x : EuclideanSpace ℂ I,
            (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) * g x := by
            simp_rw [hSecond]
      _ = (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) *
            (∫ x : EuclideanSpace ℂ I, g x) := integral_const_mul _ _
  -- Transport EuclideanSpace volume to product Lebesgue measure on `I → ℂ`
  let eEquiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => ℂ)).symm
  let μE : Measure (EuclideanSpace ℂ I) := volume
  let νE : Measure (EuclideanSpace ℂ I) := (volume : Measure (I → ℂ)).map eEquiv
  let : νE.IsAddHaarMeasure := eEquiv.isAddHaarMeasure_map _
  have hAddHaar := Measure.isAddLeftInvariant_eq_smul νE μE
  let αE : ℝ := (Measure.addHaarScalarFactor νE μE : ℝ)
  have hαPos : 0 < αE := NNReal.coe_pos.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure νE μE)
  have hContQm : Continuous (fun x : EuclideanSpace ℂ I => (Q x) ^ m * Real.exp (-(‖x‖ ^ 2))) := by
    have hQc : Continuous Q :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (by fun_prop)
    exact (hQc.pow m).mul (by fun_prop)
  have hTransQm :
      (∫ z : I → ℂ, (∑ k : I, lam k * ‖z k‖ ^ 2) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) =
        αE * ∫ x : EuclideanSpace ℂ I, (Q x) ^ m * Real.exp (-(‖x‖ ^ 2)) := by
    have h1 : (∫ x : EuclideanSpace ℂ I, (Q x) ^ m * Real.exp (-(‖x‖ ^ 2)) ∂νE) =
        ∫ z : I → ℂ, (∑ k : I, lam k * ‖z k‖ ^ 2) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) := by
      change (∫ x, (Q x) ^ m * Real.exp (-(‖x‖ ^ 2)) ∂Measure.map eEquiv volume) = _
      rw [integral_map_of_stronglyMeasurable eEquiv.continuous.measurable
        hContQm.stronglyMeasurable]
      simp only [Q, EuclideanSpace.norm_sq_eq]
      rfl
    rw [← h1, hAddHaar, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hTrans0 :
      Real.pi ^ Fintype.card I = αE * ∫ x : EuclideanSpace ℂ I, Real.exp (-(‖x‖ ^ 2)) := by
    have hCont0 : Continuous (fun x : EuclideanSpace ℂ I => Real.exp (-(‖x‖ ^ 2))) := by fun_prop
    have h1 : (∫ x : EuclideanSpace ℂ I, Real.exp (-(‖x‖ ^ 2)) ∂νE) =
        ∫ z : I → ℂ, Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) := by
      change (∫ x, Real.exp (-(‖x‖ ^ 2)) ∂Measure.map eEquiv volume) = _
      rw [integral_map_of_stronglyMeasurable eEquiv.continuous.measurable
        hCont0.stronglyMeasurable]
      simp only [EuclideanSpace.norm_sq_eq]
      rfl
    have hProd0 : (∫ z : I → ℂ, Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) = Real.pi ^ Fintype.card I := by
      have hFact (z : I → ℂ) : Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) =
          ∏ k : I, Real.exp (-(‖z k‖ ^ 2)) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
      simp_rw [hFact]
      rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : I) (z : ℂ) => Real.exp (-(‖z‖ ^ 2)))]
      have h0 : (∫ z : ℂ, Real.exp (-(‖z‖ ^ 2))) = Real.pi := by
        simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] using
          gkkt_complex_gaussian_moment 0
      simp only [h0, Finset.prod_const, Finset.card_univ]
    rw [← hProd0, ← h1, hAddHaar, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  let cBall : ℝ := (d + 1 : ℝ) * (volume : Measure (EuclideanSpace ℂ I)).real (Metric.ball 0 1)
  have hcBallPos : 0 < cBall := by
    apply mul_pos (by positivity)
    apply ENNReal.toReal_pos
    · exact (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℂ I)) 0 zero_lt_one).ne'
    · exact measure_ball_lt_top.ne
  have hG0 : (∫ x : EuclideanSpace ℂ I, Real.exp (-(‖x‖ ^ 2))) = cBall * d.factorial := by
    simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.add_zero] using
      gkkt_radial_gaussian_moment (volume : Measure (EuclideanSpace ℂ I)) d 0 hDim
  have hGm : (∫ x : EuclideanSpace ℂ I, g x) = cBall * (d + m).factorial :=
    gkkt_radial_gaussian_moment (volume : Measure (EuclideanSpace ℂ I)) d m hDim
  have hDFactPos : (0 : ℝ) < (d.factorial : ℝ) := by positivity
  change (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) *
      (((d + m).factorial : ℝ) / (d.factorial : ℝ)) = _
  rw [hTransQm, hTrans0, hSwap, hGm, hG0]
  field_simp [hαPos.ne', hcBallPos.ne', hDFactPos.ne']

end ComplexGaussianAndMoments

/-! ### Unconditional Haar MGF and two-sided exponential concentration (Eqs. (116)–(117)) -/

section HaarExponentialConcentration

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem factorial_ratio_ge_pow (N m : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ m ≤ ((N - 1 + m).factorial : ℝ) / ((N - 1).factorial : ℝ) := by
  have hDFactPos : (0 : ℝ) < ((N - 1).factorial : ℝ) := by positivity
  rw [le_div_iff₀ hDFactPos]
  induction m with
  | zero => simp
  | succ k ih =>
    have hStep : (N - 1 + (k + 1)).factorial = (N + k) * (N - 1 + k).factorial := by
      have hEq : N - 1 + (k + 1) = (N - 1 + k) + 1 := by omega
      rw [hEq, Nat.factorial_succ]
      congr 1
      omega
    rw [hStep]
    push_cast
    have hGe : (N : ℝ) ≤ (N : ℝ) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      (N : ℝ) ^ (k + 1) * ((N - 1).factorial : ℝ)
          = (N : ℝ) * ((N : ℝ) ^ k * ((N - 1).factorial : ℝ)) := by ring
      _ ≤ ((N : ℝ) + (k : ℝ)) * ((N - 1 + k).factorial : ℝ) :=
            mul_le_mul hGe ih (by positivity) (by positivity)

private theorem haar_diagonal_mgf_le
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (e₀ : I) (lam : I → ℝ)
    (hSumZero : ∑ k : I, lam k = 0) (hLam : ∀ k, |lam k| ≤ 2)
    (hSqLe : ∑ k : I, (lam k) ^ 2 ≤ (Fintype.card I : ℝ))
    (t : ℝ) (ht : |t| ≤ (Fintype.card I : ℝ) / (4 * Real.sqrt 2)) :
    (∫ U : Matrix.unitaryGroup I ℂ,
        Real.exp (t * ∑ k : I, lam k * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2) ∂normalizedUnitaryHaar) ≤
      Real.exp (2 * t ^ 2 / (Fintype.card I : ℝ)) := by
  let : Nonempty I := ⟨e₀⟩
  let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  let N : ℝ := (Fintype.card I : ℝ)
  have hNPos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let h : Matrix.unitaryGroup I ℂ → ℝ := fun U => ∑ k : I, lam k * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2
  have hContEntry (k : I) : Continuous (fun U : Matrix.unitaryGroup I ℂ => (U : Matrix I I ℂ) k e₀) :=
    (continuous_apply e₀).comp ((continuous_apply k).comp continuous_subtype_val)
  have hContH : Continuous h :=
    continuous_finsetSum _ fun k _ => continuous_const.mul ((hContEntry k).norm.pow 2)
  have hHBound (U : Matrix.unitaryGroup I ℂ) : |h U| ≤ 2 := by
    have hColNorm : ∑ k : I, ‖(U : Matrix I I ℂ) k e₀‖ ^ 2 = 1 := by
      have hU : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp U.2
      have hEntry := congrFun (congrFun hU e₀) e₀
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hEntry
      apply Complex.ofReal_injective
      push_cast
      rw [← hEntry]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    calc
      |∑ k : I, lam k * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2|
          ≤ ∑ k : I, |lam k * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : I, 2 * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(U : Matrix I I ℂ) k e₀‖)]
            exact mul_le_mul_of_nonneg_right (hLam k) (sq_nonneg _)
      _ = 2 := by rw [← Finset.mul_sum, hColNorm, mul_one]
  -- Dominated convergence of partial sums of `exp (t * h U)`
  let S : ℕ → Matrix.unitaryGroup I ℂ → ℝ := fun K U =>
    ∑ m ∈ Finset.range K, (t * h U) ^ m / (m.factorial : ℝ)
  have hTendsto (U : Matrix.unitaryGroup I ℂ) :
      Tendsto (fun K => S K U) atTop (nhds (Real.exp (t * h U))) := by
    have hs := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (t * h U)).tendsto_sum_nat
    simpa only [← Real.exp_eq_exp_ℝ] using hs
  have hDom (K : ℕ) (U : Matrix.unitaryGroup I ℂ) : ‖S K U‖ ≤ Real.exp (2 * |t|) := by
    rw [Real.norm_eq_abs]
    calc
      |∑ m ∈ Finset.range K, (t * h U) ^ m / (m.factorial : ℝ)|
          ≤ ∑ m ∈ Finset.range K, |(t * h U) ^ m / (m.factorial : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.range K, (2 * |t|) ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [abs_div, abs_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]
            have hle : |t| * |h U| ≤ 2 * |t| := by nlinarith [hHBound U, abs_nonneg t]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle m) (by positivity)
      _ ≤ Real.exp (2 * |t|) := Real.sum_le_exp_of_nonneg (by positivity) K
  have hIntLim : Tendsto (fun K => ∫ U : Matrix.unitaryGroup I ℂ, S K U ∂normalizedUnitaryHaar)
      atTop (nhds (∫ U : Matrix.unitaryGroup I ℂ, Real.exp (t * h U) ∂normalizedUnitaryHaar)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp (2 * |t|))
      (fun K => ?_) (integrable_const _) (fun K => Filter.Eventually.of_forall (hDom K))
      (Filter.Eventually.of_forall hTendsto)
    have hContS : Continuous (S K) :=
      continuous_finsetSum _ fun m _ => ((continuous_const.mul hContH).pow m).div_const _
    exact hContS.aestronglyMeasurable
  -- Show each partial sum integral is bounded by `exp (2 t² / N)` for `K ≥ 2`
  have hMeanZero : (∫ U : Matrix.unitaryGroup I ℂ, h U ∂normalizedUnitaryHaar) = 0 := by
    have hM1 := haar_diagonal_moment_eq_gaussian e₀ lam 1
    simp only [pow_one] at hM1
    have hGauss1 :
        (∫ z : I → ℂ, (∑ k : I, lam k * ‖z k‖ ^ 2) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) = 0 := by
      have hTermInt (k : I) :
          Integrable (fun z : I → ℂ => lam k * (‖z k‖ ^ 2 * Real.exp (-(∑ j : I, ‖z j‖ ^ 2))))
            (volume : Measure (I → ℂ)) := by
        have hFactor (z : I → ℂ) :
            ‖z k‖ ^ 2 * Real.exp (-(∑ j : I, ‖z j‖ ^ 2)) =
              ∏ j : I, (if j = k then ‖z j‖ ^ 2 else 1) * Real.exp (-(‖z j‖ ^ 2)) := by
          simp only [Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum,
            Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hFactor]
        change Integrable (fun z : I → ℂ => lam k * ∏ j : I, (if j = k then ‖z j‖ ^ 2 else 1) *
          Real.exp (-(‖z j‖ ^ 2))) (Measure.pi fun _ : I => (volume : Measure ℂ))
        refine (Integrable.fintype_prod
          (f := fun j (z : ℂ) => (if j = k then ‖z‖ ^ 2 else 1) * Real.exp (-(‖z‖ ^ 2)))
          (μ := fun _ : I => (volume : Measure ℂ)) fun j => ?_).const_mul (lam k)
        by_cases hj : j = k
        · simp only [ite_eq_left hj]
          have h1 := gkkt_radial_gaussian_integrable (E := ℂ) (volume : Measure ℂ) 0 1
            (by simp [Complex.finrank_real_complex])
          simpa using h1
        · simp only [ite_eq_right hj, one_mul]
          simpa using complex_gaussian_scaled_integrable (a := 1) zero_lt_one
      have hSplit :
          (fun z : I → ℂ => (∑ k : I, lam k * ‖z k‖ ^ 2) * Real.exp (-(∑ j : I, ‖z j‖ ^ 2))) =
          fun z : I → ℂ => ∑ k : I, lam k * (‖z k‖ ^ 2 * Real.exp (-(∑ j : I, ‖z j‖ ^ 2))) := by
        funext z
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hSplit, integral_finsetSum _ fun k _ => hTermInt k]
      have hEach (k : I) :
          (∫ z : I → ℂ, lam k * (‖z k‖ ^ 2 * Real.exp (-(∑ j : I, ‖z j‖ ^ 2)))) =
            lam k * Real.pi ^ Fintype.card I := by
        rw [integral_const_mul]
        congr 1
        have hFactor (z : I → ℂ) :
            ‖z k‖ ^ 2 * Real.exp (-(∑ j : I, ‖z j‖ ^ 2)) =
              ∏ j : I, (if j = k then ‖z j‖ ^ 2 else 1) * Real.exp (-(‖z j‖ ^ 2)) := by
          simp only [Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum,
            Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hFactor]
        rw [integral_fintype_prod_volume_eq_prod
          (f := fun j (z : ℂ) => (if j = k then ‖z‖ ^ 2 else 1) * Real.exp (-(‖z‖ ^ 2)))]
        have hCoord (j : I) :
            (∫ z : ℂ, (if j = k then ‖z‖ ^ 2 else 1) * Real.exp (-(‖z‖ ^ 2))) = Real.pi := by
          by_cases hj : j = k
          · simp only [ite_eq_left hj]
            simpa using gkkt_complex_gaussian_moment 1
          · simp only [ite_eq_right hj, one_mul]
            simpa using gkkt_complex_gaussian_moment 0
        simp only [hCoord, Finset.prod_const, Finset.card_univ]
      simp_rw [hEach]
      rw [← Finset.sum_mul, hSumZero, zero_mul]
    rw [hGauss1, zero_div] at hM1
    have hPos : (0 : ℝ) < ((Fintype.card I - 1 + 1).factorial : ℝ) / ((Fintype.card I - 1).factorial : ℝ) := by
      positivity
    exact (mul_eq_zero.mp hM1).resolve_right hPos.ne'
  -- Bound the Gaussian MGFs at `s = ± √2 |t| / N`
  let s : ℝ := Real.sqrt 2 * |t| / N
  have hsLe : |s| ≤ 1 / 4 := by
    have hsNonneg : 0 ≤ s := by dsimp [s]; positivity
    rw [abs_of_nonneg hsNonneg]
    dsimp [s]
    rw [div_le_iff₀ hNPos]
    have hSqrtPos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 := (le_div_iff₀ (by positivity : 0 < 4 * Real.sqrt 2)).mp ht
    linarith
  have hNegSLe : |-s| ≤ 1 / 4 := by rwa [abs_neg]
  have hIntPos := product_gaussian_mgf_integrable lam hLam s hsLe
  have hIntNeg := product_gaussian_mgf_integrable lam hLam (-s) hNegSLe
  have hBoundPos := product_gaussian_mgf_bound lam hSumZero hLam hSqLe s hsLe
  have hBoundNeg := product_gaussian_mgf_bound lam hSumZero hLam hSqLe (-s) hNegSLe
  have hNsSq : (Fintype.card I : ℝ) * s ^ 2 = 2 * t ^ 2 / N := by
    dsimp [s, N]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    field_simp [hNPos.ne']
  have hPartialBound (K : ℕ) (hK : 2 ≤ K) :
      (∫ U : Matrix.unitaryGroup I ℂ, S K U ∂normalizedUnitaryHaar) ≤
        Real.exp (2 * t ^ 2 / N) := by
    have hSwapSum :
        (∫ U : Matrix.unitaryGroup I ℂ, S K U ∂normalizedUnitaryHaar) =
          ∑ m ∈ Finset.range K, (t ^ m / (m.factorial : ℝ)) *
            ∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar := by
      dsimp only [S]
      have hTermInt (m : ℕ) :
          Integrable (fun U : Matrix.unitaryGroup I ℂ => (t * h U) ^ m / (m.factorial : ℝ))
            normalizedUnitaryHaar :=
        (((continuous_const.mul hContH).pow m).div_const _).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ fun m _ => hTermInt m]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hEq : (fun U => (t * h U) ^ m / (m.factorial : ℝ)) =
          fun U => (t ^ m / (m.factorial : ℝ)) * (h U) ^ m := by
        funext U
        rw [mul_pow]
        ring
      rw [hEq, integral_const_mul]
    rw [hSwapSum]
    let Y : (I → ℂ) → ℝ := fun z => ∑ k : I, lam k * ‖z k‖ ^ 2
    have hYInt (m : ℕ) :
        Integrable (fun z : I → ℂ => |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))
          (volume : Measure (I → ℂ)) := by
      have hContY : Continuous (fun z : I → ℂ => |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) := by
        have hYc : Continuous Y :=
          continuous_finsetSum _ fun k _ => continuous_const.mul (by fun_prop)
        have hEc : Continuous (fun z : I → ℂ => Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) :=
          Real.continuous_exp.comp (continuous_finsetSum _ fun k _ => by fun_prop).neg
        exact (hYc.abs.pow m).mul hEc
      have hNormInt : Integrable (fun z : I → ℂ =>
          (∑ k : I, 2 * ‖z k‖ ^ 2) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))
          (volume : Measure (I → ℂ)) := by
        have hBound : ∀ z : I → ℂ, (∑ k : I, 2 * ‖z k‖ ^ 2) ^ m ≤
            ((2 * (Fintype.card I : ℝ)) ^ m) * ∑ k : I, ‖z k‖ ^ (2 * m) := by
          intro z
          obtain ⟨kMax, _, hkMax⟩ := Finset.exists_max_image Finset.univ (fun k : I => ‖z k‖ ^ 2)
            ⟨e₀, Finset.mem_univ e₀⟩
          have hSumLe : ∑ k : I, 2 * ‖z k‖ ^ 2 ≤ (2 * (Fintype.card I : ℝ)) * ‖z kMax‖ ^ 2 := by
            calc
              ∑ k : I, 2 * ‖z k‖ ^ 2
                  ≤ ∑ _k : I, 2 * ‖z kMax‖ ^ 2 :=
                    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hkMax k hk) (by norm_num)
              _ = (2 * (Fintype.card I : ℝ)) * ‖z kMax‖ ^ 2 := by
                    simp [Finset.sum_const, nsmul_eq_mul]; ring
          calc
            (∑ k : I, 2 * ‖z k‖ ^ 2) ^ m
                ≤ ((2 * (Fintype.card I : ℝ)) * ‖z kMax‖ ^ 2) ^ m :=
                  pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hSumLe m
            _ = (2 * (Fintype.card I : ℝ)) ^ m * ‖z kMax‖ ^ (2 * m) := by rw [mul_pow, ← pow_mul]
            _ ≤ (2 * (Fintype.card I : ℝ)) ^ m * ∑ k : I, ‖z k‖ ^ (2 * m) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  exact Finset.single_le_sum (f := fun k : I => ‖z k‖ ^ (2 * m))
                    (fun _ _ => by positivity) (Finset.mem_univ kMax)
        have hCoordInt (k : I) :
            Integrable (fun z : I → ℂ => ‖z k‖ ^ (2 * m) * Real.exp (-(∑ j : I, ‖z j‖ ^ 2)))
              (volume : Measure (I → ℂ)) := by
          have hFactor (z : I → ℂ) :
              ‖z k‖ ^ (2 * m) * Real.exp (-(∑ j : I, ‖z j‖ ^ 2)) =
                ∏ j : I, (if j = k then ‖z j‖ ^ (2 * m) else 1) * Real.exp (-(‖z j‖ ^ 2)) := by
            simp only [Finset.prod_mul_distrib, ← Finset.sum_neg_distrib, Real.exp_sum,
              Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp_rw [hFactor]
          change Integrable (fun z : I → ℂ => ∏ j : I, (if j = k then ‖z j‖ ^ (2 * m) else 1) *
            Real.exp (-(‖z j‖ ^ 2))) (Measure.pi fun _ : I => (volume : Measure ℂ))
          refine Integrable.fintype_prod
            (f := fun j (z : ℂ) => (if j = k then ‖z‖ ^ (2 * m) else 1) * Real.exp (-(‖z‖ ^ 2)))
            (μ := fun _ : I => (volume : Measure ℂ)) fun j => ?_
          by_cases hj : j = k
          · simp only [ite_eq_left hj]
            exact gkkt_radial_gaussian_integrable (E := ℂ) (volume : Measure ℂ) 0 m
              (by simp [Complex.finrank_real_complex])
          · simp only [ite_eq_right hj, one_mul]
            simpa using complex_gaussian_scaled_integrable (a := 1) zero_lt_one
        have hMajor : Integrable (fun z : I → ℂ =>
            (2 * (Fintype.card I : ℝ)) ^ m *
              ∑ k : I, (‖z k‖ ^ (2 * m) * Real.exp (-(∑ j : I, ‖z j‖ ^ 2))))
            (volume : Measure (I → ℂ)) :=
          (integrable_finsetSum _ fun k _ => hCoordInt k).const_mul _
        have hContMaj : Continuous (fun z : I → ℂ =>
            (∑ k : I, 2 * ‖z k‖ ^ 2) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) := by
          have h1 : Continuous (fun z : I → ℂ => ∑ k : I, 2 * ‖z k‖ ^ 2) :=
            continuous_finsetSum _ fun k _ => continuous_const.mul (by fun_prop)
          have h2 : Continuous (fun z : I → ℂ => Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) :=
            Real.continuous_exp.comp (continuous_finsetSum _ fun k _ => by fun_prop).neg
          exact (h1.pow m).mul h2
        refine hMajor.mono hContMaj.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (Real.exp_pos _).le),
          abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))]
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hBound z) (Real.exp_pos _).le
      refine hNormInt.mono hContY.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity),
        abs_of_nonneg (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (Real.exp_pos _).le)]
      have hYLe : |Y z| ≤ ∑ k : I, 2 * ‖z k‖ ^ 2 := by
        calc
          |∑ k : I, lam k * ‖z k‖ ^ 2|
              ≤ ∑ k : I, |lam k * ‖z k‖ ^ 2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : I, 2 * ‖z k‖ ^ 2 := Finset.sum_le_sum fun k _ => by
                rw [abs_mul, abs_of_nonneg (sq_nonneg ‖z k‖)]
                exact mul_le_mul_of_nonneg_right (hLam k) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hYLe m) (Real.exp_pos _).le
    have hTermLe (m : ℕ) :
        (t ^ m / (m.factorial : ℝ)) * (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) ≤
          ((|t| / N) ^ m / (m.factorial : ℝ)) *
            (∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) /
            Real.pi ^ Fintype.card I := by
      have hMom := haar_diagonal_moment_eq_gaussian e₀ lam m
      have hRatioGe := factorial_ratio_ge_pow (Fintype.card I) m Fintype.card_pos
      have hRatioPos : (0 : ℝ) <
          ((Fintype.card I - 1 + m).factorial : ℝ) / ((Fintype.card I - 1).factorial : ℝ) := by
        positivity
      have hHaarAbs :
          |∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar| ≤
            (∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) /
              (N ^ m * Real.pi ^ Fintype.card I) := by
        have hEq : (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) =
            ((∫ z : I → ℂ, (Y z) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) /
              Real.pi ^ Fintype.card I) /
            (((Fintype.card I - 1 + m).factorial : ℝ) / ((Fintype.card I - 1).factorial : ℝ)) := by
          exact eq_div_of_mul_eq hRatioPos.ne' hMom
        rw [hEq, abs_div, abs_div, abs_of_pos hRatioPos, abs_of_pos (by positivity : (0 : ℝ) < Real.pi ^ Fintype.card I)]
        have hAbsInt : |∫ z : I → ℂ, (Y z) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))| ≤
            ∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) := by
          calc
            |∫ z : I → ℂ, (Y z) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))|
                ≤ ∫ z : I → ℂ, |(Y z) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))| :=
                  abs_integral_le_integral_abs
            _ = ∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
                  dsimp only
                  rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        have hNumLe :
            |∫ z : I → ℂ, (Y z) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))| / Real.pi ^ Fintype.card I ≤
            (∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I :=
          div_le_div_of_nonneg_right hAbsInt (by positivity)
        have hDenLe :
            ((∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I) /
              (((Fintype.card I - 1 + m).factorial : ℝ) / ((Fintype.card I - 1).factorial : ℝ)) ≤
            ((∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I) /
              N ^ m := by
          have hIntNonneg : 0 ≤ ∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) :=
            integral_nonneg fun _ => by positivity
          exact div_le_div_of_nonneg_left (div_nonneg hIntNonneg (by positivity))
            (by positivity) hRatioGe
        calc
          (|∫ z : I → ℂ, (Y z) ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))| / Real.pi ^ Fintype.card I) /
              (((Fintype.card I - 1 + m).factorial : ℝ) / ((Fintype.card I - 1).factorial : ℝ))
              ≤ ((∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I) /
                (((Fintype.card I - 1 + m).factorial : ℝ) / ((Fintype.card I - 1).factorial : ℝ)) :=
                  div_le_div_of_nonneg_right hNumLe hRatioPos.le
          _ ≤ ((∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I) /
                N ^ m := hDenLe
          _ = (∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) /
                (N ^ m * Real.pi ^ Fintype.card I) := by rw [div_div, mul_comm]
      calc
        (t ^ m / (m.factorial : ℝ)) * (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar)
            ≤ |(t ^ m / (m.factorial : ℝ)) * (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar)| :=
              le_abs_self _
        _ = (|t| ^ m / (m.factorial : ℝ)) * |∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar| := by
              rw [abs_mul, abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m.factorial)]
        _ ≤ (|t| ^ m / (m.factorial : ℝ)) *
              ((∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) /
                (N ^ m * Real.pi ^ Fintype.card I)) :=
              mul_le_mul_of_nonneg_left hHaarAbs (by positivity)
        _ = ((|t| / N) ^ m / (m.factorial : ℝ)) *
              (∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) /
              Real.pi ^ Fintype.card I := by
              rw [div_pow]
              ring
    -- Split `range K = {0, 1} ∪ Ico 2 K` so `m = 1` contributes `0`
    have hSplitRange : Finset.range K = {0} ∪ ({1} ∪ Finset.Ico 2 K) := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hDisj0 : Disjoint ({0} : Finset ℕ) ({1} ∪ Finset.Ico 2 K) := by simp
    have hDisj1 : Disjoint ({1} : Finset ℕ) (Finset.Ico 2 K) := by simp
    rw [hSplitRange, Finset.sum_union hDisj0, Finset.sum_union hDisj1,
      Finset.sum_singleton, Finset.sum_singleton]
    have hTerm0 : (t ^ 0 / ((0 : ℕ).factorial : ℝ)) *
        (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ 0 ∂normalizedUnitaryHaar) = 1 := by
      simp
    have hTerm1 : (t ^ 1 / ((1 : ℕ).factorial : ℝ)) *
        (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ 1 ∂normalizedUnitaryHaar) = 0 := by
      simp [hMeanZero]
    rw [hTerm0, hTerm1, zero_add]
    have hPiPos : (0 : ℝ) < Real.pi ^ Fintype.card I := by positivity
    have hOneAsGauss :
        (1 : ℝ) = (∫ z : I → ℂ, Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I := by
      have hProd0 : (∫ z : I → ℂ, Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) = Real.pi ^ Fintype.card I := by
        have hFact (z : I → ℂ) : Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) =
            ∏ k : I, Real.exp (-(‖z k‖ ^ 2)) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
        simp_rw [hFact]
        rw [integral_fintype_prod_volume_eq_prod (f := fun (_ : I) (z : ℂ) => Real.exp (-(‖z‖ ^ 2)))]
        have h0 : (∫ z : ℂ, Real.exp (-(‖z‖ ^ 2))) = Real.pi := by
          simpa only [Nat.mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] using
            gkkt_complex_gaussian_moment 0
        simp only [h0, Finset.prod_const, Finset.card_univ]
      rw [hProd0, div_self hPiPos.ne']
    have hSumLe :
        1 + ∑ m ∈ Finset.Ico 2 K, (t ^ m / (m.factorial : ℝ)) *
            (∫ U : Matrix.unitaryGroup I ℂ, (h U) ^ m ∂normalizedUnitaryHaar) ≤
          (∫ z : I → ℂ,
            (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
              Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I := by
      have hIntGauss0 : Integrable (fun z : I → ℂ => Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))
          (volume : Measure (I → ℂ)) := by
        simpa using hYInt 0
      have hTermScaledInt (m : ℕ) :
          Integrable (fun z : I → ℂ =>
            (((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))
            (volume : Measure (I → ℂ)) := by
        have hEq : (fun z : I → ℂ =>
            (((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) =
            fun z => ((|t| / N) ^ m / (m.factorial : ℝ)) * (|Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) := by
          funext z
          rw [mul_pow]
          ring
        rw [hEq]
        exact (hYInt m).const_mul _
      have hIntRewrite :
          (∫ z : I → ℂ,
            (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
              Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) =
          (∫ z : I → ℂ, Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) +
          ∑ m ∈ Finset.Ico 2 K, ((|t| / N) ^ m / (m.factorial : ℝ)) *
            (∫ z : I → ℂ, |Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) := by
        have hEq : (fun z : I → ℂ =>
            (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
              Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) =
            fun z => Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) +
              ∑ m ∈ Finset.Ico 2 K, (((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
                Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) := by
          funext z
          rw [add_mul, one_mul, Finset.sum_mul]
        rw [hEq, integral_add hIntGauss0 (integrable_finsetSum _ fun m _ => hTermScaledInt m),
          integral_finsetSum _ fun m _ => hTermScaledInt m]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        have hEq2 : (fun z : I → ℂ =>
            (((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) =
            fun z => ((|t| / N) ^ m / (m.factorial : ℝ)) * (|Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) := by
          funext z
          rw [mul_pow]
          ring
        rw [hEq2, integral_const_mul]
      rw [hIntRewrite, add_div, ← hOneAsGauss, Finset.sum_div]
      gcongr with m _
      exact hTermLe m
    have hPointwise (z : I → ℂ) :
        (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
          Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) ≤
        ((Real.exp (s * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) +
          (Real.exp ((-s) * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))) / 2 := by
      let u : ℝ := (|t| / N) * |Y z|
      have huNonneg : 0 ≤ u := by dsimp [u]; positivity
      have hPartialExp : 1 + ∑ m ∈ Finset.Ico 2 K, u ^ m / (m.factorial : ℝ) ≤ Real.exp u - u := by
        have hAll := Real.sum_le_exp_of_nonneg huNonneg K
        have hSplit : Finset.range K = {0} ∪ ({1} ∪ Finset.Ico 2 K) := hSplitRange
        rw [hSplit, Finset.sum_union hDisj0, Finset.sum_union hDisj1,
          Finset.sum_singleton, Finset.sum_singleton] at hAll
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
          Nat.factorial_one] at hAll
        linarith
      have hCosh := exp_sub_self_le_cosh_sqrt_two u
      have hSymm :
          Real.exp (Real.sqrt 2 * u) + Real.exp (-(Real.sqrt 2 * u)) =
            Real.exp (s * Y z) + Real.exp ((-s) * Y z) := by
        have hEqAbs : Real.sqrt 2 * u = |s * Y z| := by
          have hsNonneg : 0 ≤ s := by dsimp [s]; positivity
          rw [abs_mul, abs_of_nonneg hsNonneg]
          dsimp [s, u]
          ring
        rw [hEqAbs]
        rcases le_total 0 (s * Y z) with hPos | hNeg
        · rw [abs_of_nonneg hPos]
          simp [neg_mul]
        · rw [abs_of_nonpos hNeg, neg_neg, add_comm]
          simp [neg_mul]
      have hBoundU : 1 + ∑ m ∈ Finset.Ico 2 K, u ^ m / (m.factorial : ℝ) ≤
          (Real.exp (s * Y z) + Real.exp ((-s) * Y z)) / 2 := by
        calc
          1 + ∑ m ∈ Finset.Ico 2 K, u ^ m / (m.factorial : ℝ)
              ≤ Real.exp u - u := hPartialExp
          _ ≤ (Real.exp (Real.sqrt 2 * u) + Real.exp (-(Real.sqrt 2 * u))) / 2 := hCosh
          _ = (Real.exp (s * Y z) + Real.exp ((-s) * Y z)) / 2 := by rw [hSymm]
      have hMul := mul_le_mul_of_nonneg_right hBoundU (Real.exp_pos (-(∑ k : I, ‖z k‖ ^ 2))).le
      linarith
    have hLeftInt :
        Integrable (fun z : I → ℂ =>
          (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
            Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))
          (volume : Measure (I → ℂ)) := by
      have hEq : (fun z : I → ℂ =>
          (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
            Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) =
          fun z => Real.exp (-(∑ k : I, ‖z k‖ ^ 2)) +
            ∑ m ∈ Finset.Ico 2 K, ((|t| / N) ^ m / (m.factorial : ℝ)) *
              (|Y z| ^ m * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) := by
        funext z
        rw [add_mul, one_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_pow]
        ring
      rw [hEq]
      exact (by simpa using hYInt 0 : Integrable _ _).add
        (integrable_finsetSum _ fun m _ => (hYInt m).const_mul _)
    have hRightInt :
        Integrable (fun z : I → ℂ =>
          ((Real.exp (s * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) +
            (Real.exp ((-s) * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))) / 2)
          (volume : Measure (I → ℂ)) :=
      (hIntPos.add hIntNeg).div_const 2
    have hGaussDom :
        (∫ z : I → ℂ,
          (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
            Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I ≤
        Real.exp (2 * t ^ 2 / N) := by
      have hIntMono := integral_mono hLeftInt hRightInt hPointwise
      have hRightEval :
          (∫ z : I → ℂ,
            ((Real.exp (s * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) +
              (Real.exp ((-s) * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2)))) / 2) ≤
          Real.pi ^ Fintype.card I * Real.exp (2 * t ^ 2 / N) := by
        rw [integral_div, integral_add hIntPos hIntNeg]
        have h1 : (∫ z : I → ℂ, Real.exp (s * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) ≤
            Real.pi ^ Fintype.card I * Real.exp (2 * t ^ 2 / N) := by
          rw [← hNsSq]
          exact hBoundPos
        have h2 : (∫ z : I → ℂ, Real.exp ((-s) * Y z) * Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) ≤
            Real.pi ^ Fintype.card I * Real.exp (2 * t ^ 2 / N) := by
          rw [← hNsSq, ← neg_sq s]
          exact hBoundNeg
        linarith
      calc
        (∫ z : I → ℂ,
            (1 + ∑ m ∈ Finset.Ico 2 K, ((|t| / N) * |Y z|) ^ m / (m.factorial : ℝ)) *
              Real.exp (-(∑ k : I, ‖z k‖ ^ 2))) / Real.pi ^ Fintype.card I
            ≤ (Real.pi ^ Fintype.card I * Real.exp (2 * t ^ 2 / N)) / Real.pi ^ Fintype.card I :=
              div_le_div_of_nonneg_right (hIntMono.trans hRightEval) hPiPos.le
        _ = Real.exp (2 * t ^ 2 / N) := mul_div_cancel_left₀ _ hPiPos.ne'
    exact hSumLe.trans hGaussDom
  exact le_of_tendsto hIntLim (Filter.eventually_atTop.mpr ⟨2, hPartialBound⟩)

/-- Unconditional sub-Gaussian MGF bound for `tr(O UρU†) - Tr(O)/d` over Haar-random
unitaries `U ∼ μ_H` for every density state `ρ`, every Hermitian observable `O` with
`‖O‖_∞ ≤ 1`, and `|t| ≤ d / (4 √2)`. -/
theorem haar_expectation_mgf_le [Nonempty I]
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I)
    (t : ℝ) (ht : |t| ≤ (Fintype.card I : ℝ) / (4 * Real.sqrt 2)) :
    (∫ U : Matrix.unitaryGroup I ℂ,
        Real.exp (t * (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
          O.mat.trace.re / (Fintype.card I : ℝ))) ∂normalizedUnitaryHaar) ≤
      Real.exp (2 * t ^ 2 / (Fintype.card I : ℝ)) := by
  obtain ⟨e₀⟩ := ‹Nonempty I›
  let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  let N : ℝ := (Fintype.card I : ℝ)
  have hNPos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let μ : ℝ := O.mat.trace.re / N
  have hTrO : ∑ k : I, O.H.eigenvalues k = O.mat.trace.re := by
    have h := congrArg Complex.re O.H.sum_eigenvalues_eq_trace
    simpa using h
  let lam : I → ℝ := fun k => O.H.eigenvalues k - μ
  have hSumZero : ∑ k : I, lam k = 0 := by
    simp only [lam, Finset.sum_sub_distrib, hTrO, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      μ]
    field_simp [hNPos.ne']
    ring
  have hEigLe (k : I) : |O.H.eigenvalues k| ≤ 1 := hermitian_eigenvalue_abs_le_one O hO k
  have hμLe : |μ| ≤ 1 := by
    dsimp [μ]
    rw [abs_div, abs_of_pos hNPos, div_le_one hNPos, ← hTrO]
    calc
      |∑ k : I, O.H.eigenvalues k| ≤ ∑ k : I, |O.H.eigenvalues k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : I, (1 : ℝ) := Finset.sum_le_sum fun k _ => hEigLe k
      _ = N := by simp [N]
  have hLamLe (k : I) : |lam k| ≤ 2 := by
    calc
      |O.H.eigenvalues k - μ| ≤ |O.H.eigenvalues k| + |μ| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hEigLe k) hμLe
      _ = 2 := by norm_num
  have hSqLe : ∑ k : I, (lam k) ^ 2 ≤ N := by
    have hExpand : ∑ k : I, (lam k) ^ 2 = (∑ k : I, (O.H.eigenvalues k) ^ 2) - N * μ ^ 2 := by
      have hEq (k : I) : (lam k) ^ 2 = (O.H.eigenvalues k) ^ 2 - 2 * μ * O.H.eigenvalues k + μ ^ 2 := by
        dsimp [lam]; ring
      simp_rw [hEq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hTrO,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hTrEq : O.mat.trace.re = N * μ := by dsimp [μ]; field_simp [hNPos.ne']
      rw [hTrEq]
      ring
    have hEigSq : ∑ k : I, (O.H.eigenvalues k) ^ 2 ≤ N := by
      calc
        ∑ k : I, (O.H.eigenvalues k) ^ 2
            ≤ ∑ _k : I, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hEigLe k)
        _ = N := by simp [N]
    rw [hExpand]
    nlinarith [sq_nonneg μ]
  -- Reduce mixed state `ρ` to convex combination of its eigenstates via Jensen's inequality
  have hPos := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hSumP : ∑ j : I, ρ.M.H.eigenvalues j = 1 := by
    have h := congrArg Complex.re ρ.M.H.sum_eigenvalues_eq_trace
    simpa using h.trans ρ.tr
  let Xj : I → Matrix.unitaryGroup I ℂ → ℝ := fun j U =>
    (inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
      (Matrix.toEuclideanLin O.mat
        (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)))).re - μ
  have hConvex (U : Matrix.unitaryGroup I ℂ) :
      Real.exp (t * (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ)) ≤
        ∑ j : I, ρ.M.H.eigenvalues j * Real.exp (t * Xj j U) := by
    have hDecomp :
        t * (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ) =
          ∑ j : I, ρ.M.H.eigenvalues j * (t * Xj j U) := by
      rw [trace_unitary_spectral_decomp O ρ U]
      have hSub :
          (∑ j : I, ρ.M.H.eigenvalues j *
            (inner ℂ (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j))
              (Matrix.toEuclideanLin O.mat
                (Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)))).re) - μ =
          ∑ j : I, ρ.M.H.eigenvalues j * Xj j U := by
        have hμSum : μ = ∑ j : I, ρ.M.H.eigenvalues j * μ := by
          rw [← Finset.sum_mul, hSumP, one_mul]
        conv_lhs => rw [hμSum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by dsimp [Xj]; ring
      rw [hSub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hDecomp]
    simpa [smul_eq_mul] using convexOn_exp.map_sum_le
      (fun j _ => hPos.eigenvalues_nonneg j) hSumP (fun _ _ => Set.mem_univ _)
  -- Relate each eigenstate MGF to the diagonal Haar MGF via left & right invariance
  have hContUEntry (a b : I) :
      Continuous (fun U : Matrix.unitaryGroup I ℂ => (U : Matrix I I ℂ) a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  have hContDiag : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      Real.exp (t * ∑ k : I, lam k * ‖(U : Matrix I I ℂ) k e₀‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul
      (continuous_finsetSum _ fun k _ => continuous_const.mul ((hContUEntry k e₀).norm.pow 2)))
  have hContExpF : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      Real.exp (t * (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ))) :=
    Real.continuous_exp.comp (continuous_const.mul ((continuous_expectation_obs O ρ).sub continuous_const))
  let VO : Matrix.unitaryGroup I ℂ := O.H.eigenvectorUnitary
  have hEachJ (j : I) :
      Continuous (fun U : Matrix.unitaryGroup I ℂ => Real.exp (t * Xj j U)) ∧
      (∫ U : Matrix.unitaryGroup I ℂ, Real.exp (t * Xj j U) ∂normalizedUnitaryHaar) ≤
        Real.exp (2 * t ^ 2 / N) := by
    obtain ⟨Wj, hWj⟩ := exists_unitary_col_eq e₀ (ρ.M.H.eigenvectorBasis j)
      (ρ.M.H.eigenvectorBasis.orthonormal.1 j)
    have hId (U : Matrix.unitaryGroup I ℂ) :
        Xj j U = ∑ k : I, lam k * ‖((VO⁻¹ * U * Wj : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) k e₀‖ ^ 2 := by
      let u := Matrix.toEuclideanLin (U : Matrix I I ℂ) (ρ.M.H.eigenvectorBasis j)
      let w : I → ℂ := fun k => ((VO⁻¹ * U * Wj : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) k e₀
      have hSpecO : O.mat = (VO : Matrix I I ℂ) * Matrix.diagonal (RCLike.ofReal ∘ O.H.eigenvalues) *
          (VO : Matrix I I ℂ)ᴴ := by
        simpa [VO, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using O.H.spectral_theorem
      have hVOInv : ((VO⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = (VO : Matrix I I ℂ)ᴴ := by
        change (star (VO : Matrix I I ℂ)) = _
        exact Matrix.star_eq_conjTranspose _
      have hwEq : w = Matrix.mulVec (VO : Matrix I I ℂ)ᴴ u.ofLp := by
        funext k
        change (((VO⁻¹ : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) *
          (U : Matrix I I ℂ) * (Wj : Matrix I I ℂ)) k e₀ = _
        rw [hVOInv, Matrix.mul_assoc, Matrix.mul_apply]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [Matrix.mul_apply]
        change ∑ b : I, (U : Matrix I I ℂ) a b * (Wj : Matrix I I ℂ) b e₀ =
          ∑ b : I, (U : Matrix I I ℂ) a b * (ρ.M.H.eigenvectorBasis j) b
        exact Finset.sum_congr rfl fun b _ => by rw [hWj b]
      have hQuad :
          (inner ℂ u (Matrix.toEuclideanLin O.mat u)).re = ∑ k : I, O.H.eigenvalues k * ‖w k‖ ^ 2 := by
        have hC : inner ℂ u (Matrix.toEuclideanLin O.mat u) =
            ∑ k : I, (O.H.eigenvalues k : ℂ) * ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
          change star u.ofLp ⬝ᵥ Matrix.mulVec O.mat u.ofLp = _
          conv_lhs => rw [hSpecO]
          have hStarW : Matrix.vecMul (star u.ofLp) (VO : Matrix I I ℂ) = star w := by
            rw [hwEq, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hwEq,
            Matrix.dotProduct_mulVec, hStarW]
          simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Function.comp_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hm : star (w k) * w k = ((‖w k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          calc
            star (w k) * ((O.H.eigenvalues k : ℂ) * w k)
                = (O.H.eigenvalues k : ℂ) * (star (w k) * w k) := by ring
            _ = (O.H.eigenvalues k : ℂ) * ((‖w k‖ ^ 2 : ℝ) : ℂ) := by rw [hm]
        rw [hC, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
      have hwNorm : ∑ k : I, ‖w k‖ ^ 2 = 1 := by
        have hM : ((VO⁻¹ * U * Wj : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ)ᴴ *
            ((VO⁻¹ * U * Wj : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) = 1 := by
          rw [← Matrix.star_eq_conjTranspose]
          exact Matrix.mem_unitaryGroup_iff'.mp (VO⁻¹ * U * Wj).2
        have hEntry := congrFun (congrFun hM e₀) e₀
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hEntry
        apply Complex.ofReal_injective
        push_cast
        rw [← hEntry]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp only [w]
        rw [Complex.star_def, Complex.conj_mul']
      dsimp only [Xj, lam]
      rw [hQuad]
      have hμSum : μ = ∑ k : I, μ * ‖w k‖ ^ 2 := by
        rw [← Finset.mul_sum, hwNorm, mul_one]
      conv_lhs => rw [hμSum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp [w]; ring
    have hEqFun : (fun U : Matrix.unitaryGroup I ℂ => Real.exp (t * Xj j U)) =
        fun U : Matrix.unitaryGroup I ℂ =>
          (fun V : Matrix.unitaryGroup I ℂ =>
            Real.exp (t * ∑ k : I, lam k * ‖(V : Matrix I I ℂ) k e₀‖ ^ 2)) (VO⁻¹ * (U * Wj)) := by
      funext U
      rw [hId U, mul_assoc]
    rw [hEqFun]
    refine ⟨hContDiag.comp ((continuous_const.mul (continuous_id.mul continuous_const))), ?_⟩
    have hShift1 := integral_normalizedUnitaryHaar_mul_right Wj
      (fun U => Real.exp (t * ∑ k : I, lam k * ‖((VO⁻¹ * U : Matrix.unitaryGroup I ℂ) : Matrix I I ℂ) k e₀‖ ^ 2))
      (hContDiag.comp (continuous_const.mul continuous_id))
    have hShift2 := MeasureTheory.integral_mul_left_eq_self (μ := normalizedUnitaryHaar)
      (fun V : Matrix.unitaryGroup I ℂ =>
        Real.exp (t * ∑ k : I, lam k * ‖(V : Matrix I I ℂ) k e₀‖ ^ 2)) VO⁻¹
    rw [hShift1, hShift2]
    exact haar_diagonal_mgf_le e₀ lam hSumZero hLamLe hSqLe t ht
  have hIntLeft : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      Real.exp (t * (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ))) normalizedUnitaryHaar :=
    hContExpF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntEach (j : I) : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      ρ.M.H.eigenvalues j * Real.exp (t * Xj j U)) normalizedUnitaryHaar :=
    ((hEachJ j).1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  calc
    (∫ U : Matrix.unitaryGroup I ℂ,
        Real.exp (t * (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ)) ∂normalizedUnitaryHaar)
        ≤ ∫ U : Matrix.unitaryGroup I ℂ,
            ∑ j : I, ρ.M.H.eigenvalues j * Real.exp (t * Xj j U) ∂normalizedUnitaryHaar :=
          integral_mono hIntLeft (integrable_finsetSum _ fun j _ => hIntEach j) hConvex
    _ = ∑ j : I, ρ.M.H.eigenvalues j *
          (∫ U : Matrix.unitaryGroup I ℂ, Real.exp (t * Xj j U) ∂normalizedUnitaryHaar) := by
          rw [integral_finsetSum _ fun j _ => hIntEach j]
          refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    _ ≤ ∑ j : I, ρ.M.H.eigenvalues j * Real.exp (2 * t ^ 2 / N) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hEachJ j).2 (hPos.eigenvalues_nonneg j)
    _ = Real.exp (2 * t ^ 2 / N) := by rw [← Finset.sum_mul, hSumP, one_mul]

private theorem haar_expectation_one_sided_tail_le [Nonempty I]
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I)
    (τ : ℝ) (hτ : 0 < τ) :
    normalizedUnitaryHaar.real
      {U : Matrix.unitaryGroup I ℂ |
        τ < inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - O.mat.trace.re / (Fintype.card I : ℝ)} ≤
      Real.exp (-((Fintype.card I : ℝ) * τ ^ 2 / 48)) := by
  let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  let N : ℝ := (Fintype.card I : ℝ)
  have hNPos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let μ : ℝ := O.mat.trace.re / N
  let X : Matrix.unitaryGroup I ℂ → ℝ := fun U => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ
  by_cases hBig : 2 < τ
  · have hEmpty : {U : Matrix.unitaryGroup I ℂ | τ < X U} = ∅ := by
      ext U
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hFLe : |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M| ≤ 1 :=
        hermitian_expectation_abs_le_one O ((CPTPMap.ofUnitary U) ρ) hO
      have hμLe : |μ| ≤ 1 := by
        have hTrO : ∑ k : I, O.H.eigenvalues k = O.mat.trace.re := by
          have h := congrArg Complex.re O.H.sum_eigenvalues_eq_trace; simpa using h
        dsimp [μ]
        rw [abs_div, abs_of_pos hNPos, div_le_one hNPos, ← hTrO]
        calc
          |∑ k : I, O.H.eigenvalues k| ≤ ∑ k : I, |O.H.eigenvalues k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : I, (1 : ℝ) := Finset.sum_le_sum fun k _ => hermitian_eigenvalue_abs_le_one O hO k
          _ = N := by simp [N]
      have hXLe : X U ≤ 2 := by
        dsimp [X]
        linarith [(abs_le.mp hFLe).2, (abs_le.mp hμLe).1]
      linarith
    change normalizedUnitaryHaar.real {U : Matrix.unitaryGroup I ℂ | τ < X U} ≤ _
    rw [hEmpty, measureReal_empty]
    exact (Real.exp_pos _).le
  push Not at hBig
  let t : ℝ := N * τ / 12
  have htPos : 0 < t := by dsimp [t]; positivity
  have htLe : |t| ≤ N / (4 * Real.sqrt 2) := by
    rw [abs_of_pos htPos]
    dsimp [t]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hSqrt : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hProd : τ * (4 * Real.sqrt 2) ≤ 12 := by nlinarith
    calc
      N * τ * (4 * Real.sqrt 2) = N * (τ * (4 * Real.sqrt 2)) := by ring
      _ ≤ N * 12 := mul_le_mul_of_nonneg_left hProd hNPos.le
  have hMGF := haar_expectation_mgf_le O hO ρ t htLe
  let s : Set (Matrix.unitaryGroup I ℂ) := {U | τ < X U}
  have hContX : Continuous X := (continuous_expectation_obs O ρ).sub continuous_const
  have hsMeas : MeasurableSet s := measurableSet_Ioi.preimage hContX.measurable
  have hIntExp : Integrable (fun U : Matrix.unitaryGroup I ℂ => Real.exp (t * X U))
      normalizedUnitaryHaar :=
    (Real.continuous_exp.comp (continuous_const.mul hContX)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMarkov : normalizedUnitaryHaar.real s * Real.exp (t * τ) ≤
      ∫ U : Matrix.unitaryGroup I ℂ, Real.exp (t * X U) ∂normalizedUnitaryHaar := calc
    normalizedUnitaryHaar.real s * Real.exp (t * τ)
        = ∫ _ in s, Real.exp (t * τ) ∂normalizedUnitaryHaar := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ U in s, Real.exp (t * X U) ∂normalizedUnitaryHaar := by
          refine setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hIntExp.integrableOn
            hsMeas fun U hU => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hU) htPos.le)
    _ ≤ ∫ U, Real.exp (t * X U) ∂normalizedUnitaryHaar :=
          setIntegral_le_integral hIntExp (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hDiv : normalizedUnitaryHaar.real s ≤ Real.exp (2 * t ^ 2 / N - t * τ) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact hMarkov.trans hMGF
  have hExpLe : 2 * t ^ 2 / N - t * τ ≤ -(N * τ ^ 2 / 48) := by
    have hVal : 2 * t ^ 2 / N - t * τ = -(5 / 72 : ℝ) * (N * τ ^ 2) := by
      dsimp [t]
      field_simp [hNPos.ne']
      ring
    rw [hVal]
    nlinarith [sq_nonneg τ]
  exact hDiv.trans (Real.exp_le_exp.mpr hExpLe)

/-- Equation (117) (unconditional Haar exponential concentration): for every
nonempty Hilbert space `I`, every Hermitian observable `O` with `‖O‖_∞ ≤ 1`,
every density state `ρ`, and every `τ > 0`,
`Pr_{U ∼ μ_H}[|tr(O UρU†) - Tr(O)/|I|| > τ] ≤ 2 exp(-|I| τ² / 48)`. -/
theorem haar_expectation_two_sided_tail_le [Nonempty I]
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I)
    (τ : ℝ) (hτ : 0 < τ) :
    normalizedUnitaryHaar.real
      {U : Matrix.unitaryGroup I ℂ |
        τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - O.mat.trace.re / (Fintype.card I : ℝ)|} ≤
      2 * Real.exp (-((Fintype.card I : ℝ) * τ ^ 2 / 48)) := by
  let μ : ℝ := O.mat.trace.re / (Fintype.card I : ℝ)
  let sPos : Set (Matrix.unitaryGroup I ℂ) :=
    {U | τ < inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ}
  let sNeg : Set (Matrix.unitaryGroup I ℂ) :=
    {U | τ < inner ℝ (-O) ((CPTPMap.ofUnitary U) ρ).M - (-O).mat.trace.re / (Fintype.card I : ℝ)}
  have hSub :
      {U : Matrix.unitaryGroup I ℂ | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ|} ⊆
        sPos ∪ sNeg := by
    intro U hU
    change τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ| at hU
    rcases lt_or_ge 0 (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ) with hSign | hSign
    · left
      change τ < inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ
      rwa [abs_of_pos hSign] at hU
    · right
      change τ < inner ℝ (-O) ((CPTPMap.ofUnitary U) ρ).M - (-O).mat.trace.re / (Fintype.card I : ℝ)
      rw [inner_neg_left]
      have hNegTr : (-O).mat.trace.re = -O.mat.trace.re := by
        change (-O.mat).trace.re = -O.mat.trace.re
        rw [Matrix.trace_neg, Complex.neg_re]
      rw [abs_of_nonpos hSign] at hU
      rw [hNegTr, neg_div]
      dsimp [μ] at hU
      linarith
  have hNegNorm : ‖(-O).mat‖ ≤ 1 := by
    change ‖-O.mat‖ ≤ 1
    rwa [norm_neg]
  have hPos := haar_expectation_one_sided_tail_le O hO ρ τ hτ
  have hNeg := haar_expectation_one_sided_tail_le (-O) hNegNorm ρ τ hτ
  calc
    normalizedUnitaryHaar.real
        {U : Matrix.unitaryGroup I ℂ | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M - μ|}
        ≤ normalizedUnitaryHaar.real (sPos ∪ sNeg) :=
          measureReal_mono hSub (measure_ne_top _ _)
    _ ≤ normalizedUnitaryHaar.real sPos + normalizedUnitaryHaar.real sNeg :=
          measureReal_union_le sPos sNeg
    _ ≤ Real.exp (-((Fintype.card I : ℝ) * τ ^ 2 / 48)) +
          Real.exp (-((Fintype.card I : ℝ) * τ ^ 2 / 48)) := add_le_add hPos hNeg
    _ = 2 * Real.exp (-((Fintype.card I : ℝ) * τ ^ 2 / 48)) := by ring

/-- Theorem 4 (Lower bound for learning Haar-random unitaries, Eq. (60), p. 17):
under `0 < τ ≤ ε`, `ε + 2τ < 1 - 1/2ⁿ`, any `q`-query adaptive learner of
tolerance `τ` succeeding with probability `α` over its seed and `β` over
`U ∼ μ_H` satisfies unconditionally
`(α - 1/2) β exp(2ⁿ τ² / 48) ≤ q + 1`. -/
theorem haar_unitary_learning_lower_bound {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [MeasurableSpace S]
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β : ℝ) (hτ : 0 < τ) (hτε : τ ≤ ε) (hβ : 0 ≤ β)
    (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (learner : AdaptiveUnitaryLearner n q S)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ)
    (C' : Set (Matrix.unitaryGroup (Reg n) ℂ)) (hC'Meas : MeasurableSet C')
    (hC'Prob : β ≤ normalizedUnitaryHaar.real C')
    (hLearn : ∀ U ∈ C', ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ qry : ProcessQuery (Reg n), qry.accepts (CPTPMap.ofUnitary U) (oracle qry)) →
      α ≤ seedMeasure.real {s | ∃ Φ, learner.output s (learner.transcript s oracle) = some Φ ∧
        diamondDistance (CPTPMap.ofUnitary U) Φ ≤ ENNReal.ofReal ε})
    (hDistMeas : MeasurableSet
      {p : Matrix.unitaryGroup (Reg n) ℂ × S | ∃ i : Fin (q + 1),
        let dist := learner.toDistinguisher ε τ hτ.le
        let qry := dist.query p.2 i fun j =>
          dist.transcript p.2 (exactOracle (depolarizingChannel n)) ⟨j.val, j.isLt.trans i.isLt⟩
        τ < |inner ℝ qry.observable ((CPTPMap.ofUnitary p.1) qry.input).M -
          inner ℝ qry.observable ((depolarizingChannel n) qry.input).M|}) :
    (α - 1 / 2) * β * Real.exp ((2 : ℝ) ^ n * τ ^ 2 / 48) ≤ (q : ℝ) + 1 := by
  have hCard : (Fintype.card (Reg n) : ℝ) = (2 : ℝ) ^ n := by simp [Reg]
  let B : ℝ := 2 * Real.exp (-((2 : ℝ) ^ n * τ ^ 2 / 48))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hTail : ∀ (ρ : MState (Reg n)) (O : HermitianMat (Reg n) ℂ), ‖O.mat‖ ≤ 1 →
      normalizedUnitaryHaar.real
        {U : Matrix.unitaryGroup (Reg n) ℂ |
          τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
            inner ℝ O ((depolarizingChannel n) ρ).M|} ≤ B := by
    intro ρ O hO
    have hDep : inner ℝ O ((depolarizingChannel n) ρ).M =
        O.mat.trace.re / (Fintype.card (Reg n) : ℝ) := by
      rw [depolarizingChannel, CPTPMap.replacement_apply, HermitianMat.inner_eq_re_trace, hCard]
      change (O.mat * (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ))).trace.re = _
      have hCast : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((1 / (2 : ℝ) ^ n : ℝ) : ℂ)) := by
        push_cast; simp [one_div]
      rw [hCast, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [hDep]
    simpa only [B, hCard] using haar_expectation_two_sided_tail_le O hO ρ τ hτ
  have hL6 := average_case_unitary_learning_lower_bound normalizedUnitaryHaar seedMeasure ε τ α β B
    (hτ.le.trans hτε) hτ.le hβ hB hGap learner hTolerance C' hC'Meas hC'Prob hLearn hDistMeas hTail
  have hExpPos : 0 < Real.exp ((2 : ℝ) ^ n * τ ^ 2 / 48) := Real.exp_pos _
  have hMul := mul_le_mul_of_nonneg_right hL6 (div_nonneg hExpPos.le (by norm_num : (0 : ℝ) ≤ 2))
  calc
    (α - 1 / 2) * β * Real.exp ((2 : ℝ) ^ n * τ ^ 2 / 48)
        = (2 * α - 1) * β * (Real.exp ((2 : ℝ) ^ n * τ ^ 2 / 48) / 2) := by ring
    _ ≤ (((q : ℝ) + 1) * B) * (Real.exp ((2 : ℝ) ^ n * τ ^ 2 / 48) / 2) := hMul
    _ = ((q : ℝ) + 1) * (Real.exp (-((2 : ℝ) ^ n * τ ^ 2 / 48)) *
          Real.exp ((2 : ℝ) ^ n * τ ^ 2 / 48)) := by dsimp [B]; ring
    _ = (q : ℝ) + 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end HaarExponentialConcentration

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
