module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.PureVariance
public import QuantumInfo.ForMathlib.Matrix
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Bounds for density tangents when Haar is applied to only the system. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open WithLp

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {S D : Type*} [Fintype S] [Fintype D]

private def splitVector (x : S × D → ℂ) : Matrix S D ℂ := Matrix.of fun s d => x (s, d)

private theorem splitVector_norm (x : S × D → ℂ) :
    ‖splitVector x‖ = ‖toLp 2 x‖ := by
  rw [Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow, Fintype.sum_prod_type]
  simp only [Real.rpow_two, splitVector, Matrix.of_apply]

omit [Fintype S] in
private theorem traceRight_outer_product (x y : S × D → ℂ) :
    (Matrix.vecMulVec x (star y)).traceRight = splitVector x * (splitVector y).conjTranspose := by
  ext s t
  simp [Matrix.traceRight, Matrix.mul_apply, Matrix.vecMulVec, splitVector, Matrix.conjTranspose_apply]

/-- The Hilbert–Schmidt norm of a reduced rank-one cross term is bounded
by the Euclidean norms of its two vectors, independently of ancilla dimension. -/
theorem reduced_outer_product_norm_le (x y : S × D → ℂ) :
    ‖(Matrix.vecMulVec x (star y)).traceRight‖ ≤ ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  rw [traceRight_outer_product]
  calc
    _ ≤ ‖splitVector x‖ * ‖(splitVector y).conjTranspose‖ := Matrix.frobenius_norm_mul _ _
    _ = _ := by rw [Matrix.frobenius_norm_conjTranspose, splitVector_norm, splitVector_norm]

/-- The reduced tangent of a pure state has Hilbert–Schmidt norm at most
twice the speed of its state vector times the norm of the state vector. -/
theorem reduced_density_tangent_norm_le (G : Matrix (S × D) (S × D) ℂ)
    (hG : G.IsHermitian) (χ : S × D → ℂ) :
    ‖(densityTangent G (pureDensity χ)).traceRight‖ ≤
      2 * ‖toLp 2 (G.mulVec χ)‖ * ‖toLp 2 χ‖ := by
  have hAdj : (star χ) ᵥ* G = star (G.mulVec χ) := by
    rw [Matrix.star_mulVec, hG.eq]
  rw [densityTangent, pureDensity, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hAdj,
    Matrix.traceRight_smul, Matrix.traceRight_sub, norm_smul, norm_neg, Complex.norm_I, one_mul]
  have h1 := reduced_outer_product_norm_le (G.mulVec χ) χ
  have h2 := reduced_outer_product_norm_le χ (G.mulVec χ)
  exact (norm_sub_le _ _).trans (by linarith)

variable [DecidableEq (S × D)]

/-- The reduced tangent of a normalized vector has Hilbert–Schmidt norm
at most twice the generator's operator norm, with no dilation factor. -/
theorem reduced_density_tangent_opNorm_le (G : Matrix (S × D) (S × D) ℂ)
    (hG : G.IsHermitian) (χ : S × D → ℂ) (hχ : ‖toLp 2 χ‖ = 1) :
    ‖(densityTangent G (pureDensity χ)).traceRight‖ ≤ 2 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ := by
  have hspeed := (Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G).le_opNorm (toLp 2 χ)
  rw [Matrix.toEuclideanCLM_toLp, hχ, mul_one] at hspeed
  refine (reduced_density_tangent_norm_le G hG χ).trans ?_
  rw [hχ, mul_one]
  gcongr

private theorem trace_mul_norm_le (B C : Matrix S S ℂ) :
    ‖(B * C).trace‖ ≤ ‖B‖ * ‖C‖ := by
  let b : S × S → ℂ := fun ij => B ij.1 ij.2
  let c : S × S → ℂ := fun ij => C.conjTranspose ij.1 ij.2
  have hb : B = splitVector b := rfl
  have hc : C.conjTranspose = splitVector c := rfl
  have hTrace : (B * C).trace = inner ℂ (toLp 2 c) (toLp 2 b) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, PiLp.inner_apply, Fintype.sum_prod_type,
      RCLike.inner_apply, b, c, Matrix.conjTranspose_apply]
  rw [hTrace, hb, ← Matrix.frobenius_norm_conjTranspose C, hc, splitVector_norm, splitVector_norm]
  simpa only [mul_comm] using norm_inner_le_norm (𝕜 := ℂ) (toLp 2 c) (toLp 2 b)

/-- Pairing two reduced pure-state tangents for the same generator costs
at most four times its squared operator norm, independently of dilation. -/
theorem reduced_tangent_product_trace_norm_le (G : Matrix (S × D) (S × D) ℂ)
    (hG : G.IsHermitian) (χ ψ : S × D → ℂ) (hχ : ‖toLp 2 χ‖ = 1) (hψ : ‖toLp 2 ψ‖ = 1) :
    ‖((densityTangent G (pureDensity χ)).traceRight *
      (densityTangent G (pureDensity ψ)).traceRight).trace‖ ≤ 4 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖ ^ 2 := by
  refine (trace_mul_norm_le _ _).trans ?_
  calc
    _ ≤ (2 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖) * (2 * ‖Matrix.toEuclideanCLM (n := S × D) (𝕜 := ℂ) G‖) :=
      mul_le_mul (reduced_density_tangent_opNorm_le G hG χ hχ)
        (reduced_density_tangent_opNorm_le G hG ψ hψ) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
