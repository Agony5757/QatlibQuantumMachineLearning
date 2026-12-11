module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.MeanGradient
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.PureVariance
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

public section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {J N : Type*} [Fintype J] [Fintype N] [DecidableEq N]

/-- The swap of the two copies, written as its matrix. -/
@[expose] def copySwap : Matrix (N × N) (N × N) ℂ :=
  Matrix.of fun i j => if i = j.swap then 1 else 0

/-- The direct and crossed coefficients of the two-copy entry moment in Eq. (A1). -/
@[expose] noncomputable def haarSecondEntry (i j a b : N × N) : ℂ :=
  ((1 : Matrix (N × N) (N × N) ℂ) i j * (1 : Matrix (N × N) (N × N) ℂ) a b +
    (copySwap : Matrix (N × N) (N × N) ℂ) i j * (copySwap : Matrix (N × N) (N × N) ℂ) a b) /
    ((Fintype.card N : ℂ)^2 - 1) -
  ((1 : Matrix (N × N) (N × N) ℂ) i j * (copySwap : Matrix (N × N) (N × N) ℂ) a b +
    (copySwap : Matrix (N × N) (N × N) ℂ) i j * (1 : Matrix (N × N) (N × N) ℂ) a b) /
    ((Fintype.card N : ℂ) * ((Fintype.card N : ℂ)^2 - 1))

/-- A finite weighted ensemble matches the raw two-copy Haar moment when each
entry moment equals the identity-and-swap coefficient of Eq. (A1). -/
@[expose] def MatchesSecondMoment (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ) : Prop :=
  1 < Fintype.card N ∧
  ∀ i j a b : N × N,
    (∑ s, let V := (target s : Matrix N N ℂ) ⊗ₖ (target s : Matrix N N ℂ);
           (weight s : ℂ) * V i a * star (V j b)) = haarSecondEntry i j a b

/-- The finite weighted conjugation average on the two-copy space. -/
noncomputable def twoCopyTwirl (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ)
    (K : Matrix (N × N) (N × N) ℂ) : Matrix (N × N) (N × N) ℂ :=
  ∑ s, let V := (target s : Matrix N N ℂ) ⊗ₖ (target s : Matrix N N ℂ)
       (weight s : ℂ) • (V * K * V.conjTranspose)

private theorem twirl_apply_sum (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ)
    (K : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    twoCopyTwirl weight target K i j = ∑ a, ∑ b, K a b *
      (∑ s, let V := (target s : Matrix N N ℂ) ⊗ₖ (target s : Matrix N N ℂ);
             (weight s : ℂ) * V i a * star (V j b)) := by
  let V (s : J) := (target s : Matrix N N ℂ) ⊗ₖ (target s : Matrix N N ℂ)
  change (∑ s, (weight s : ℂ) • (V s * K * (V s).conjTranspose)) i j = _
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro s _
  change (weight s : ℂ) * ((V s i a * K a b) * star (V s j b)) =
    K a b * ((weight s : ℂ) * V s i a * star (V s j b))
  ring

private theorem swap_contract (K : Matrix (N × N) (N × N) ℂ) :
    (∑ a, ∑ b, K a b * (copySwap : Matrix (N × N) (N × N) ℂ) a b) =
      ∑ a : N × N, K a a.swap := by
  apply Finset.sum_congr rfl
  intro a _
  have hs (b : N × N) : a = b.swap ↔ b = a.swap := by
    constructor <;> intro h <;> simpa using (congrArg Prod.swap h).symm
  simp [copySwap, hs]

private theorem direct_contract (K : Matrix (N × N) (N × N) ℂ) :
    (∑ a, ∑ b, K a b * (1 : Matrix (N × N) (N × N) ℂ) a b) = K.trace := by
  simp [Matrix.one_apply, Matrix.trace, Matrix.diag]

/-- Contracting the raw two-copy moments gives the common twirl formula from
the trace and the swap trace. The formula is independent of the averaging model. -/
theorem contract_haar_second_entries (K : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    (∑ a, ∑ b, K a b * haarSecondEntry i j a b) =
      ((K.trace - (∑ a : N × N, K a a.swap) / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) * (1 : Matrix (N × N) (N × N) ℂ) i j +
      (((∑ a : N × N, K a a.swap) - K.trace / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) * (copySwap : Matrix (N × N) (N × N) ℂ) i j := by
  unfold haarSecondEntry
  let D := (1 : Matrix (N × N) (N × N) ℂ)
  let S := (copySwap : Matrix (N × N) (N × N) ℂ)
  let d := (Fintype.card N : ℂ)
  let α := (d^2 - 1)⁻¹
  let β := (d * (d^2 - 1))⁻¹
  have step (a b : N × N) : K a b *
      ((D i j * D a b + S i j * S a b) * α - (D i j * S a b + S i j * D a b) * β) =
      (K a b * D a b) * (α * D i j - β * S i j) +
      (K a b * S a b) * (α * S i j - β * D i j) := by ring
  simp_rw [div_eq_mul_inv]
  change ∑ a, ∑ b, K a b *
      ((D i j * D a b + S i j * S a b) * α - (D i j * S a b + S i j * D a b) * β) = _
  simp_rw [step, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [direct_contract, swap_contract]
  dsimp only [α, β, d, D, S]
  rw [mul_inv_rev]
  ring


private theorem twirl_formula (weight : J → ℝ) (target : J → Matrix.unitaryGroup N ℂ)
    (hm : MatchesSecondMoment weight target) (K : Matrix (N × N) (N × N) ℂ) (i j : N × N) :
    twoCopyTwirl weight target K i j =
      ((K.trace - (∑ a : N × N, K a a.swap) / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) * (1 : Matrix (N × N) (N × N) ℂ) i j +
      (((∑ a : N × N, K a a.swap) - K.trace / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) * (copySwap : Matrix (N × N) (N × N) ℂ) i j := by
  rw [twirl_apply_sum]
  simp_rw [hm.2]
  exact contract_haar_second_entries K i j


/-- Contracting the two-copy tensor against swapped indices gives the
trace of the square. -/
theorem exchange_trace (H : Matrix N N ℂ) :
    (∑ a : N × N, (H ⊗ₖ H) a a.swap) = (H ^ 2).trace := by
  simp [Matrix.trace, Matrix.diag, pow_two, Matrix.mul_apply, Fintype.sum_prod_type]

/-- The trace of the swap times the two-copy tensor equals the trace of the
one-copy square. -/
theorem trace_swap_mul (B : Matrix N N ℂ) :
    ((copySwap : Matrix (N × N) (N × N) ℂ) * (B ⊗ₖ B)).trace = (B ^ 2).trace := by
  rw [← exchange_trace]
  simp only [Matrix.trace, Matrix.diag]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_apply]
  have hs (b : N × N) : a = b.swap ↔ b = a.swap := by
    constructor <;> intro h <;> simpa using (congrArg Prod.swap h).symm
  simp [copySwap, hs, mul_comm]

omit [Fintype N] [DecidableEq N] in
private theorem conjugate_kronecker (M : Matrix N N ℂ) :
    (M ⊗ₖ M).conjTranspose = M.conjTranspose ⊗ₖ M.conjTranspose := by
  ext i j
  change star (M j.1 i.1 * M j.2 i.2) = star (M j.1 i.1) * star (M j.2 i.2)
  rw [star_mul, mul_comm]

omit [DecidableEq N] in
/-- The squared trace response is the trace obtained by duplicating each
matrix factor, including the target's conjugation. -/
theorem square_trace_response (V H B : Matrix N N ℂ) :
    (V * H * V.conjTranspose * B).trace ^ 2 =
      ((V ⊗ₖ V) * (H ⊗ₖ H) * (V ⊗ₖ V).conjTranspose * (B ⊗ₖ B)).trace := by
  rw [conjugate_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, pow_two]

/-- The exact two-copy contraction of Eq. (A1). If the tested matrix is
traceless, only the crossed coefficient survives in the mean square. -/
theorem traceless_trace_second_moment (weight : J → ℝ)
    (target : J → Matrix.unitaryGroup N ℂ) (hm : MatchesSecondMoment weight target)
    (H B : Matrix N N ℂ) (hB : B.trace = 0) :
    (∑ s, let V := (target s : Matrix N N ℂ);
           (weight s : ℂ) * (V * H * V.conjTranspose * B).trace ^ 2) =
      (((H ^ 2).trace - H.trace ^ 2 / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) * (B ^ 2).trace := by
  let K := H ⊗ₖ H
  let A (s : J) := (target s : Matrix N N ℂ) * H * (target s : Matrix N N ℂ).conjTranspose
  let d := (Fintype.card N : ℂ)
  let α := (H.trace ^ 2 - (H ^ 2).trace / d) / (d^2 - 1)
  let β := ((H ^ 2).trace - H.trace ^ 2 / d) / (d^2 - 1)
  have he : twoCopyTwirl weight target K = α • 1 + β • (copySwap : Matrix (N × N) (N × N) ℂ) := by
    ext i j
    rw [twirl_formula weight target hm]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, K, exchange_trace,
      Matrix.trace_kronecker, α, β, d, pow_two]
  calc
    _ = (twoCopyTwirl weight target K * (B ⊗ₖ B)).trace := by
      rw [twoCopyTwirl, Finset.sum_mul, Matrix.trace_sum]
      apply Finset.sum_congr rfl
      intro s _
      let V := (target s : Matrix N N ℂ)
      change (weight s : ℂ) * (A s * B).trace ^ 2 =
        (((weight s : ℂ) • ((V ⊗ₖ V) * K * (V ⊗ₖ V).conjTranspose)) * (B ⊗ₖ B)).trace
      dsimp only [K]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, square_trace_response]
    _ = _ := by
      rw [he, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, one_mul, Matrix.trace_kronecker, hB, zero_mul, smul_zero, zero_add,
        smul_eq_mul, trace_swap_mul]


omit [DecidableEq N] in
private theorem real_trace_product (A B : Matrix N N ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  apply Complex.ext
  · rfl
  change 0 = (A * B).trace.im
  symm
  apply Complex.conj_eq_iff_im.mp
  change star ((A * B).trace) = (A * B).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]

omit [Fintype N] [DecidableEq N] in
private theorem pure_hermitian (χ : N → ℂ) : (pureDensity χ).IsHermitian := by
  rw [pureDensity, Matrix.IsHermitian, Matrix.conjTranspose_vecMulVec, star_star]

omit [DecidableEq N] in
private theorem tangent_hermitian (G P : Matrix N N ℂ) (hG : G.IsHermitian) (hP : P.IsHermitian) :
    (densityTangent G P).IsHermitian := by
  rw [Matrix.IsHermitian, densityTangent, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hG.eq, hP.eq]
  change star (-Complex.I) • (P * G - G * P) = (-Complex.I) • (G * P - P * G)
  rw [show star (-Complex.I) = Complex.I from Complex.conj_neg_I,
    ← neg_sub, smul_neg, neg_smul]

/-- The centered dimension-dependent trace coefficient of Eq. (9). -/
@[expose] noncomputable def traceCoefficient (H : Matrix N N ℂ) : ℝ :=
  ((H ^ 2).trace.re - H.trace.re ^ 2 / (Fintype.card N : ℝ)) /
    ((Fintype.card N : ℝ) ^ 2 - 1)

/-- The real pure-state variance of the parameter generator. -/
@[expose] noncomputable def generatorVariance (G : Matrix N N ℂ) (χ : N → ℂ) : ℝ :=
  (pureDensity χ * G ^ 2).trace.re - (pureDensity χ * G).trace.re ^ 2

private theorem cast_trace_coefficient (H : Matrix N N ℂ) (hH : H.IsHermitian) :
    (traceCoefficient H : ℂ) =
      (((H ^ 2).trace - H.trace ^ 2 / Fintype.card N) /
        ((Fintype.card N : ℂ)^2 - 1)) := by
  have ht : (↑H.trace.re : ℂ) = H.trace := by
    simpa only [Matrix.mul_one] using real_trace_product H 1 hH Matrix.isHermitian_one
  have ht₂ : (↑(H ^ 2).trace.re : ℂ) = (H ^ 2).trace := by
    rw [pow_two]
    exact real_trace_product H H hH hH
  unfold traceCoefficient
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_one, ht, ht₂]

private theorem cast_generator_variance (G : Matrix N N ℂ) (hG : G.IsHermitian) (χ : N → ℂ) :
    (generatorVariance G χ : ℂ) =
      (pureDensity χ * G ^ 2).trace - (pureDensity χ * G).trace ^ 2 := by
  unfold generatorVariance
  simp only [Complex.ofReal_sub, Complex.ofReal_pow,
    real_trace_product (pureDensity χ) G (pure_hermitian χ) hG,
    real_trace_product (pureDensity χ) (G ^ 2) (pure_hermitian χ) (hG.pow 2)]

/-- The target-side second moment of the actual Born response to a
pure-state generator, using its conjugation-moment definition. -/
theorem target_response_second_moment (weight : J → ℝ)
    (target : J → Matrix.unitaryGroup N ℂ) (hm : MatchesSecondMoment weight target)
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (χ : N → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    (∑ s, let V := (target s : Matrix N N ℂ);
      weight s * (V * H * V.conjTranspose * densityTangent G (pureDensity χ)).trace.re ^ 2) =
      2 * traceCoefficient H * generatorVariance G χ := by
  let B := densityTangent G (pureDensity χ)
  have hB := tangent_hermitian G _ hG (pure_hermitian χ)
  have hc := traceless_trace_second_moment weight target hm H B (trace_tangent_zero _ _)
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
  change (∑ s, let V := (target s : Matrix N N ℂ);
      (weight s : ℂ) * (↑(V * H * V.conjTranspose * B).trace.re : ℂ) ^ 2) = _
  have hs (s : J) :
      (↑((target s : Matrix N N ℂ) * H * (target s : Matrix N N ℂ).conjTranspose * B).trace.re : ℂ) =
      ((target s : Matrix N N ℂ) * H * (target s : Matrix N N ℂ).conjTranspose * B).trace :=
    real_trace_product _ _ (Matrix.isHermitian_mul_mul_conjTranspose _ hH) hB
  simp_rw [hs]
  rw [hc, cast_trace_coefficient H hH, cast_generator_variance G hG]
  rw [show (B^2).trace = 2 * ((pureDensity χ * G ^ 2).trace - (pureDensity χ * G).trace ^ 2) from
    trace_tangent_square G χ hχ]
  ring

omit [DecidableEq N] in
private theorem trace_response_deriv (A : Matrix N N ℂ) (P : ℝ → Matrix N N ℂ)
    (B : Matrix N N ℂ) (θ : ℝ)
    (hP : ∀ i j, HasDerivAt (fun t => P t i j) (B i j) θ) :
    HasDerivAt (fun t => (A * P t).trace.re) ((A * B).trace.re) θ := by
  have h : HasDerivAt (fun t => (A * P t).trace) ((A * B).trace) θ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (hP j i).const_smul (A i j)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ h

private theorem variance_from_state_tangent (weight : J → ℝ)
    (target : J → Matrix.unitaryGroup N ℂ)
    (hm₁ : MatchesFirstMoment weight target) (hm₂ : MatchesSecondMoment weight target)
    (H G ρ : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian) (hρ : ρ.trace = 1)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (χ : N → ℂ) (hχ : star χ ⬝ᵥ χ = 1)
    (hP : ∀ i j, HasDerivAt
      (fun t => ((U t : Matrix N N ℂ) * ρ * (U t : Matrix N N ℂ).conjTranspose) i j)
      (densityTangent G (pureDensity χ) i j) θ) :
    let g := fun s => deriv (fun t => learningCost H ρ (U t) (target s)) θ
    (∑ s, weight s * (g s)^2) - (∑ s, weight s * g s)^2 =
      2 * traceCoefficient H * generatorVariance G χ := by
  let g := fun s => deriv (fun t => learningCost H ρ (U t) (target s)) θ
  have hgrad (s : J) : HasDerivAt (fun t => learningCost H ρ (U t) (target s))
      (((target s : Matrix N N ℂ) * H * (target s : Matrix N N ℂ).conjTranspose *
        densityTangent G (pureDensity χ)).trace.re) θ := trace_response_deriv _ _ _ _ hP
  have hr (s : J) : g s =
      ((target s : Matrix N N ℂ) * H * (target s : Matrix N N ℂ).conjTranspose *
        densityTangent G (pureDensity χ)).trace.re := (hgrad s).deriv
  have hm : ∑ s, weight s * g s = 0 :=
    mean_cost_deriv_zero weight target hm₁ H ρ hρ U θ g (fun s => hr s ▸ hgrad s)
  change (∑ s, weight s * (g s)^2) - (∑ s, weight s * g s)^2 = _
  rw [hm, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  simpa only [hr] using target_response_second_moment weight target hm₂ H G hH hG χ hχ


omit [DecidableEq N] in
private theorem matrix_product_deriv (A B : ℝ → Matrix N N ℂ) (DA DB : Matrix N N ℂ)
    (θ : ℝ) (hA : ∀ i j, HasDerivAt (fun t => A t i j) (DA i j) θ)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (DB i j) θ) (i j : N) :
    HasDerivAt (fun t => (A t * B t) i j) ((DA * B θ + A θ * DB) i j) θ := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro k _
  exact (hA i k).mul (hB k j)

omit [DecidableEq N] in
private theorem evolved_pure_density (V : Matrix N N ℂ) (ψ : N → ℂ) :
    V * pureDensity ψ * V.conjTranspose = pureDensity (V.mulVec ψ) := by
  rw [pureDensity, pureDensity, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

private theorem evolved_pure_density_hasDerivAt (G : Matrix N N ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (i j : N) :
    HasDerivAt (fun t => ((U t : Matrix N N ℂ) * pureDensity ψ *
      (U t : Matrix N N ℂ).conjTranspose) i j)
      (densityTangent G (pureDensity ((U θ : Matrix N N ℂ).mulVec ψ)) i j) θ := by
  let V (t : ℝ) := (U t : Matrix N N ℂ)
  let χ := (V θ).mulVec ψ
  let ρ := pureDensity ψ
  let D := (-Complex.I) • G * V θ
  have hUAdj (i j : N) : HasDerivAt (fun t => (V t).conjTranspose i j) (D.conjTranspose i j) θ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt θ (hU j i)
  have hVρ (i j : N) : HasDerivAt (fun t => (V t * ρ) i j) ((D * ρ) i j) θ := by
    have h := matrix_product_deriv V (fun _ => ρ) D 0 θ hU
      (fun i j => by simpa only [Matrix.zero_apply] using hasDerivAt_const θ (ρ i j)) i j
    simpa only [Matrix.mul_zero, add_zero] using h
  have hT (i j : N) := matrix_product_deriv (fun t => V t * ρ) (fun t => (V t).conjTranspose)
    (D * ρ) D.conjTranspose θ hVρ hUAdj i j
  have hDAdj : D.conjTranspose = (V θ).conjTranspose * (Complex.I • G) := by
    dsimp only [D]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hG.eq,
      show star (-Complex.I) = Complex.I from Complex.conj_neg_I]
  have hmat : D * ρ * (V θ).conjTranspose + V θ * ρ * D.conjTranspose =
      densityTangent G (pureDensity χ) := by
    rw [hDAdj, densityTangent, ← evolved_pure_density (V θ) ψ]
    change ((-Complex.I) • G * V θ) * ρ * (V θ).conjTranspose +
      V θ * ρ * ((V θ).conjTranspose * (Complex.I • G)) =
        (-Complex.I) • (G * (V θ * ρ * (V θ).conjTranspose) -
          (V θ * ρ * (V θ).conjTranspose) * G)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_sub, neg_smul, neg_mul, sub_neg_eq_add, mul_assoc]
  simpa only [hmat] using hT i j

/-- The derivative of the actual learning cost at one fixed target. This
identifies the scalar response before any averaging over targets. -/
theorem learning_cost_hasDerivAt (H G : Matrix N N ℂ) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ)
    (V : Matrix.unitaryGroup N ℂ) :
    HasDerivAt (fun t => learningCost H (pureDensity ψ) (U t) V)
      (((V : Matrix N N ℂ) * H * (V : Matrix N N ℂ).conjTranspose *
        densityTangent G (pureDensity ((U θ : Matrix N N ℂ).mulVec ψ))).trace.re) θ := by
  exact trace_response_deriv _ _ _ _ (evolved_pure_density_hasDerivAt G hG U θ ψ hU)

/-- The trace response to a Hermitian generator on a pure state is real. -/
theorem generator_trace_response_is_real (H G : Matrix N N ℂ) (hH : H.IsHermitian)
    (hG : G.IsHermitian) (χ : N → ℂ) (V : Matrix.unitaryGroup N ℂ) :
    (↑((V : Matrix N N ℂ) * H * (V : Matrix N N ℂ).conjTranspose *
      densityTangent G (pureDensity χ)).trace.re : ℂ) =
      ((V : Matrix N N ℂ) * H * (V : Matrix N N ℂ).conjTranspose *
        densityTangent G (pureDensity χ)).trace := by
  exact real_trace_product _ _ (Matrix.isHermitian_mul_mul_conjTranspose _ hH)
    (tangent_hermitian G _ hG (pure_hermitian χ))

/-- The trace factorization in Eq. (9) is independent of how the target
ensemble is averaged. -/
theorem tangent_trace_factor_eq_variance (H G : Matrix N N ℂ) (hH : H.IsHermitian)
    (hG : G.IsHermitian) (χ : N → ℂ) (hχ : star χ ⬝ᵥ χ = 1) :
    (((H ^ 2).trace - H.trace ^ 2 / Fintype.card N) /
      ((Fintype.card N : ℂ)^2 - 1)) * (densityTangent G (pureDensity χ) ^ 2).trace =
      ((2 * traceCoefficient H * generatorVariance G χ : ℝ) : ℂ) := by
  push_cast
  rw [cast_trace_coefficient H hH, cast_generator_variance G hG, trace_tangent_square G χ hχ]
  ring

/-- Theorem 2, Eq. (9), for a finite unitary design. The parameter
derivative is supplied on the unitary ansatz itself as the usual
Hermitian-generator equation. Both the evolved state and the
centered variance of the exact cost derivatives are computed. -/
theorem finite_design_gradient_variance (weight : J → ℝ)
    (target : J → Matrix.unitaryGroup N ℂ)
    (hm₁ : MatchesFirstMoment weight target) (hm₂ : MatchesSecondMoment weight target)
    (H G : Matrix N N ℂ) (hH : H.IsHermitian) (hG : G.IsHermitian)
    (U : ℝ → Matrix.unitaryGroup N ℂ) (θ : ℝ) (ψ : N → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix N N ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix N N ℂ)) i j) θ) :
    let g := fun s => deriv (fun t => learningCost H (pureDensity ψ) (U t) (target s)) θ
    (∑ s, weight s * (g s)^2) - (∑ s, weight s * g s)^2 =
      2 * traceCoefficient H * generatorVariance G ((U θ : Matrix N N ℂ).mulVec ψ) := by
  let V (t : ℝ) := (U t : Matrix N N ℂ)
  let χ := (V θ).mulVec ψ
  let ρ := pureDensity ψ
  have hunit : (V θ).conjTranspose * V θ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp (U θ).property
  have hχ : star χ ⬝ᵥ χ = 1 := by
    dsimp only [χ]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
      Matrix.vecMul_one, hψ]
  have hρ : ρ.trace = 1 := by
    dsimp only [ρ, pureDensity]
    rw [Matrix.trace_vecMulVec, dotProduct_comm, hψ]
  exact variance_from_state_tangent weight target hm₁ hm₂ H G ρ hH hG hρ U θ χ hχ
    (evolved_pure_density_hasDerivAt G hG U θ ψ hU)

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
