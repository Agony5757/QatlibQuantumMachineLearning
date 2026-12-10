module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.SecondMoment
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Control of the exact finite-design gradient variance by the generator norm. -/

public section

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {N : Type*} [Fintype N]

private theorem trace_pure_mul (χ : N → ℂ) (A : Matrix N N ℂ) :
    (pureDensity χ * A).trace = star χ ⬝ᵥ A.mulVec χ := by
  rw [pureDensity, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec]

private theorem euclidean_unit (χ : N → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    ‖(WithLp.toLp 2 χ : EuclideanSpace ℂ N)‖ = 1 := by
  let x : EuclideanSpace ℂ N := WithLp.toLp 2 χ
  have h : ‖x‖ ^ 2 = 1 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct]
    change (χ ⬝ᵥ star χ).re = 1
    rw [dotProduct_comm, hχ, Complex.one_re]
  nlinarith [norm_nonneg x]

variable [DecidableEq N]

/-- The pure-state generator variance is at most the squared-generator operator norm. -/
theorem generator_variance_le (G : Matrix N N ℂ) (χ : N → ℂ)
    (hχ : star χ ⬝ᵥ χ = 1) :
    generatorVariance G χ ≤ ‖G ^ 2‖ := by
  let x : EuclideanSpace ℂ N := WithLp.toLp 2 χ
  let y : EuclideanSpace ℂ N := WithLp.toLp 2 ((G ^ 2).mulVec χ)
  have hunit : ‖x‖ = 1 := euclidean_unit χ hχ
  have hy : ‖y‖ ≤ ‖G ^ 2‖ := by
    have h := Matrix.l2_opNorm_mulVec (G ^ 2) x
    change ‖y‖ ≤ ‖G ^ 2‖ * ‖x‖ at h
    simpa [hunit] using h
  have h := re_inner_le_norm (𝕜 := ℂ) x y
  rw [EuclideanSpace.inner_eq_star_dotProduct, hunit, one_mul] at h
  change (((G ^ 2).mulVec χ) ⬝ᵥ star χ).re ≤ ‖y‖ at h
  rw [dotProduct_comm, ← trace_pure_mul] at h
  unfold generatorVariance
  exact (sub_le_self _ (sq_nonneg _)).trans (h.trans hy)

private theorem trace_pure_sq (G : Matrix N N ℂ) (χ : N → ℂ) (hG : G.IsHermitian) :
    (pureDensity χ * G ^ 2).trace =
      star (G.mulVec χ) ⬝ᵥ G.mulVec χ := by
  rw [trace_pure_mul, Matrix.star_mulVec, hG.eq, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, pow_two]

/-- The variance of a Hermitian generator in a normalized pure state is nonnegative. -/
theorem generator_variance_nonneg (G : Matrix N N ℂ) (hG : G.IsHermitian)
    (χ : N → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    0 ≤ generatorVariance G χ := by
  let x : EuclideanSpace ℂ N := WithLp.toLp 2 χ
  let y : EuclideanSpace ℂ N := WithLp.toLp 2 (G.mulVec χ)
  have hunit : ‖x‖ = 1 := euclidean_unit χ hχ
  have h := (Complex.abs_re_le_norm ⟪x, y⟫_ℂ).trans (norm_inner_le_norm x y)
  rw [EuclideanSpace.inner_eq_star_dotProduct, hunit, one_mul] at h
  change |(G.mulVec χ ⬝ᵥ star χ).re| ≤ ‖y‖ at h
  rw [dotProduct_comm, ← trace_pure_mul] at h
  have hsq : (pureDensity χ * G ^ 2).trace.re = ‖y‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
      trace_pure_sq G χ hG]
    change (star (G.mulVec χ) ⬝ᵥ G.mulVec χ).re = (G.mulVec χ ⬝ᵥ star (G.mulVec χ)).re
    rw [dotProduct_comm]
  rw [generatorVariance, hsq]
  have hpow := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg y)).mpr h
  rw [sq_abs] at hpow
  exact sub_nonneg.mpr hpow

private theorem trace_sq_nonneg (H : Matrix N N ℂ) (hH : H.IsHermitian) :
    0 ≤ (H ^ 2).trace.re := by
  have h := (Matrix.posSemidef_conjTranspose_mul_self H).trace_nonneg
  rw [hH.eq, ← pow_two] at h
  exact (Complex.nonneg_iff.mp h).1

/-- The exact variance coefficient of Eq. (9) is bounded by four times the
observable square trace and generator square norm divided by the dimension squared. -/
theorem variance_formula_le (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (χ : N → ℂ) (hχ : star χ ⬝ᵥ χ = 1) (hd : 2 ≤ Fintype.card N) :
    2 * traceCoefficient H * generatorVariance G χ ≤
      4 * (H ^ 2).trace.re * ‖G ^ 2‖ / (Fintype.card N : ℝ) ^ 2 := by
  let d : ℝ := Fintype.card N
  have hd' : 2 ≤ d := by
    change (2 : ℝ) ≤ (Fintype.card N : ℝ)
    exact_mod_cast hd
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) hd'
  have hhalf : d ^ 2 / 2 ≤ d ^ 2 - 1 := by nlinarith
  have hdpos : 0 < d ^ 2 / 2 := by positivity
  have hdenom : 0 < d ^ 2 - 1 := hdpos.trans_le hhalf
  let t := (H ^ 2).trace.re
  have ht : 0 ≤ t := trace_sq_nonneg H hH
  have hcoeff : traceCoefficient H ≤ t / (d ^ 2 - 1) := by
    unfold traceCoefficient
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hdenom.le
  have hbound := generator_variance_le G χ hχ
  have hvar := generator_variance_nonneg G hG χ hχ
  have hfrac : t / (d ^ 2 - 1) ≤ t / (d ^ 2 / 2) :=
    div_le_div_of_nonneg_left ht hdpos hhalf
  calc
    2 * traceCoefficient H * generatorVariance G χ
        ≤ 2 * (t / (d ^ 2 - 1)) * ‖G ^ 2‖ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by norm_num)) hbound hvar
            (by positivity)
    _ ≤ 2 * (t / (d ^ 2 / 2)) * ‖G ^ 2‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac (by norm_num))
        (norm_nonneg _)
    _ = 4 * t * ‖G ^ 2‖ / d ^ 2 := by ring


/-- The squared operator norm of a local generator is invariant under the
unitary conjugation defining its effective generator. -/
theorem conjugate_generator_sq_norm (V : Matrix.unitaryGroup N ℂ) (G : Matrix N N ℂ) :
    ‖((V : Matrix N N ℂ) * G * (V : Matrix N N ℂ).conjTranspose) ^ 2‖ = ‖G ^ 2‖ := by
  let W : Matrix N N ℂ := V
  have hu : star W * W = 1 := Unitary.star_mul_self_of_mem V.property
  have h : (W * G * star W) ^ 2 = W * G ^ 2 * star W := by
    calc
      (W * G * star W)^2 = W * G * (star W * W) * G * star W := by
        simp only [pow_two, mul_assoc]
      _ = W * G^2 * star W := by rw [hu]; simp only [mul_one, pow_two, mul_assoc]
  rw [← Matrix.star_eq_conjTranspose]
  change ‖(W * G * star W) ^ 2‖ = ‖G ^ 2‖
  rw [h]
  change ‖(V : Matrix N N ℂ) * G ^ 2 * ((star V : Matrix.unitaryGroup N ℂ) :
    Matrix N N ℂ)‖ = ‖G ^ 2‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

variable {J : Type*} [Fintype J]

/-- A finite exact design has bounded centered gradient variance when the observable
square trace is at most dimension times A and the generator square norm is at most B. -/
theorem finite_gradient_variance_le (weight : J → ℝ)
    (target : J → Matrix.unitaryGroup N ℂ)
    (hm₁ : MatchesFirstMoment weight target) (hm₂ : MatchesSecondMoment weight target)
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (hd : 2 ≤ Fintype.card N) (A B : ℝ)
    (htrace : (H ^ 2).trace.re ≤ A * (Fintype.card N : ℝ)) (hnorm : ‖G ^ 2‖ ≤ B) :
    let g := fun s => deriv (fun t => learningCost H (pureDensity ψ) (U t) (target s)) θ
    (∑ s, weight s * (g s)^2) - (∑ s, weight s * g s)^2 ≤
      4 * A * B / (Fintype.card N : ℝ) := by
  dsimp only
  rw [finite_design_gradient_variance weight target hm₁ hm₂ H G hH hG U θ ψ hψ hU]
  let V := (U θ : Matrix N N ℂ)
  have hunit : V.conjTranspose * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (U θ).property
  have hχ : star (V.mulVec ψ) ⬝ᵥ V.mulVec ψ = 1 := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
      Matrix.vecMul_one, hψ]
  have hd0 : 0 < (Fintype.card N : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : (0 : ℕ) < 2) hd)
  have hB : 0 ≤ B := (norm_nonneg _).trans hnorm
  apply (variance_formula_le H G hH hG (V.mulVec ψ) hχ hd).trans
  calc
    4 * (H ^ 2).trace.re * ‖G ^ 2‖ / (Fintype.card N : ℝ) ^ 2
        ≤ 4 * (A * (Fintype.card N : ℝ)) * B / (Fintype.card N : ℝ) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul (mul_le_mul_of_nonneg_left htrace (by norm_num)) hnorm
            (norm_nonneg _) (mul_nonneg (by norm_num) ((trace_sq_nonneg H hH).trans htrace))
    _ = 4 * A * B / (Fintype.card N : ℝ) := by
      field_simp

private theorem weighted_variance_nonneg (weight g : J → ℝ)
    (hw : ∀ j, 0 ≤ weight j) (hs : ∑ j, weight j = 1) :
    0 ≤ (∑ j, weight j * (g j)^2) - (∑ j, weight j * g j)^2 := by
  let m := ∑ j, weight j * g j
  have hexpand : (∑ j, weight j * (g j - m)^2) =
      (∑ j, weight j * (g j)^2) - m^2 := by
    calc
      _ = ∑ j, (weight j * (g j)^2 - (weight j * g j) * (2 * m) + weight j * m^2) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          ← Finset.sum_mul, hs, one_mul]
        change (∑ j, weight j * (g j)^2) - m * (2 * m) + m^2 =
          (∑ j, weight j * (g j)^2) - m^2
        ring
  rw [← hexpand]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)

/-- Corollary 3 for finite exact designs. With square trace bounded linearly in
the dimension and bounded local generator norm, the actual gradient variance is O(2⁻ⁿ). -/
theorem finite_gradient_variance_bigO
    {I K : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)] [∀ n, Fintype (K n)]
    (hdim : ∀ n, Fintype.card (I n) = 2 ^ n)
    (weight : ∀ n, K n → ℝ) (target : ∀ n, K n → Matrix.unitaryGroup (I n) ℂ)
    (hw : ∀ n j, 0 ≤ weight n j) (hs : ∀ n, ∑ j, weight n j = 1)
    (hm₁ : ∀ n, MatchesFirstMoment (weight n) (target n))
    (hm₂ : ∀ n, MatchesSecondMoment (weight n) (target n))
    (H G : ∀ n, Matrix (I n) (I n) ℂ)
    (hH : ∀ n, (H n).IsHermitian) (hG : ∀ n, (G n).IsHermitian)
    (U : ∀ n, ℝ → Matrix.unitaryGroup (I n) ℂ) (θ : ℕ → ℝ)
    (ψ : ∀ n, I n → ℂ) (hψ : ∀ n, star (ψ n) ⬝ᵥ ψ n = 1)
    (hU : ∀ n i j, HasDerivAt (fun t => (U n t : Matrix (I n) (I n) ℂ) i j)
      (((-Complex.I) • G n * (U n (θ n) : Matrix (I n) (I n) ℂ)) i j) (θ n))
    (V : ∀ n, Matrix.unitaryGroup (I n) ℂ) (localGen : ∀ n, Matrix (I n) (I n) ℂ)
    (heffective : ∀ n, G n = (V n : Matrix (I n) (I n) ℂ) * localGen n *
      (V n : Matrix (I n) (I n) ℂ).conjTranspose)
    (A B : ℝ) (hscale : ∀ᶠ n in Filter.atTop,
      ((H n)^2).trace.re ≤ A * (2 : ℝ)^n ∧ ‖(localGen n)^2‖ ≤ B) :
    let g := fun n s => deriv (fun t =>
      learningCost (H n) (pureDensity (ψ n)) (U n t) (target n s)) (θ n)
    (fun n => (∑ s, weight n s * (g n s)^2) - (∑ s, weight n s * g n s)^2)
      =O[Filter.atTop] (fun n : ℕ => ((2 : ℝ)^n)⁻¹) := by
  let g := fun n s => deriv (fun t =>
    learningCost (H n) (pureDensity (ψ n)) (U n t) (target n s)) (θ n)
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨4 * A * B, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), hscale] with n hn hscale
  have hd : 2 ≤ Fintype.card (I n) := by
    rw [hdim]
    simpa using Nat.pow_le_pow_right (n := 2) (by decide) hn
  have htrace : ((H n)^2).trace.re ≤ A * (Fintype.card (I n) : ℝ) := by
    simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using hscale.1
  have hgNorm : ‖(G n)^2‖ ≤ B := by
    rw [heffective n, conjugate_generator_sq_norm]
    exact hscale.2
  have h := finite_gradient_variance_le (weight n) (target n) (hm₁ n) (hm₂ n)
    (H n) (G n) (hH n) (hG n) (U n) (θ n) (ψ n) (hψ n) (hU n) hd A B htrace hgNorm
  have hnonneg := weighted_variance_nonneg (weight n) (g n) (hw n) (hs n)
  change ‖(∑ s, weight n s * (g n s)^2) - (∑ s, weight n s * g n s)^2‖ ≤
    4 * A * B * ‖((2 : ℝ)^n)⁻¹‖
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← div_eq_mul_inv]
  simpa only [hdim, Nat.cast_pow, Nat.cast_ofNat] using h

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
