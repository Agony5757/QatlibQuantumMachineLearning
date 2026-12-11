module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.CircuitNormalization
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum

/-! Expansion of the diagonal reference measurement in (C10)–(C12). -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Kronecker Matrix Matrix.Norms.L2Operator
open MeasureTheory

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {N R : Type*} [Fintype N] [Fintype R] [DecidableEq R]

/-- The joint pure-state expectation of a diagonal reference observable
is a weighted sum of the expectations on the unnormalized vector slices. -/
theorem diagonal_reference_pure_expectation (A : Matrix N N ℂ) (w : R → ℂ)
    (ψ : N × R → ℂ) :
    ((A ⊗ₖ Matrix.diagonal w) * pureDensity ψ).trace =
      ∑ r, w r * (A * pureDensity (fun i => ψ (i,r))).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureDensity, Matrix.vecMulVec,
    Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
    Pi.star_apply]
  simp only [mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single r]
  · rw [ite_eq_left_of_eq_true _ _ (eq_self r)]
    ring
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

omit [DecidableEq R] in
/-- The squared norms of the vector slices are the probabilities of the
orthogonal reference outcomes, before selecting any nonzero normalization. -/
theorem reference_slice_norm_sq_sum (ψ : N × R → ℂ) :
    ∑ r, ‖(WithLp.toLp 2 (fun i => ψ (i,r)) : EuclideanSpace ℂ N)‖ ^ 2 =
      ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (N × R))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [EuclideanSpace.norm_sq_eq]

omit [DecidableEq R] in
private theorem pureDensity_mulVec (U : Matrix (N × R) (N × R) ℂ) (ψ : N × R → ℂ) :
    pureDensity (U.mulVec ψ) = U * pureDensity ψ * U.conjTranspose := by
  simp only [pureDensity, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

variable [DecidableEq N]

/-- A Hermitian reference observable can be expanded in its orthogonal
eigenbasis. Cross terms from distinct reference eigenvectors disappear
without requiring the conditional system vectors to be orthogonal. -/
theorem spectral_reference_pure_expectation (A : Matrix N N ℂ)
    (H : Matrix R R ℂ) (hH : H.IsHermitian) (ψ : N × R → ℂ) :
    let E := (hH.eigenvectorUnitary : Matrix R R ℂ)
    let χ := ((1 : Matrix N N ℂ) ⊗ₖ E.conjTranspose).mulVec ψ
    ((A ⊗ₖ H) * pureDensity ψ).trace =
      ∑ r, (hH.eigenvalues r : ℂ) * (A * pureDensity (fun i => χ (i,r))).trace := by
  intro E χ
  let Y := (1 : Matrix N N ℂ) ⊗ₖ E
  let W : Matrix R R ℂ := Matrix.diagonal (fun r => (hH.eigenvalues r : ℂ))
  have hy : Y.conjTranspose = (1 : Matrix N N ℂ) ⊗ₖ E.conjTranspose := by
    simp only [Y, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hSpectral : H = E * W * E.conjTranspose := by
    simpa only [E, W, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hH.spectral_theorem
  have hLift : A ⊗ₖ H = Y * (A ⊗ₖ W) * Y.conjTranspose := by
    rw [hy]
    dsimp only [Y]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, ← hSpectral]
  have hχ : Y.conjTranspose.mulVec ψ = χ := by rw [hy]
  calc
    _ = ((A ⊗ₖ W) * pureDensity χ).trace := by
      rw [hLift, ← hχ, pureDensity_mulVec, Matrix.conjTranspose_conjTranspose]
      calc
        _ = (Y * ((A ⊗ₖ W) * Y.conjTranspose * pureDensity ψ)).trace := by
          simp only [mul_assoc]
        _ = (((A ⊗ₖ W) * Y.conjTranspose * pureDensity ψ) * Y).trace :=
          Matrix.trace_mul_comm _ _
        _ = _ := by simp only [mul_assoc]
    _ = _ := diagonal_reference_pure_expectation A _ χ

omit [Fintype N] [DecidableEq R] [DecidableEq N] in
private theorem pureDensity_smul_ofReal (r : ℝ) (x : N → ℂ) :
    pureDensity ((r : ℂ) • x) = (r ^ 2 : ℝ) • pureDensity x := by
  ext a b
  have hr : star (r : ℂ) = r := by simp
  simp only [pureDensity, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, star_mul, hr, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_pow]
  ring

omit [DecidableEq R] in
/-- Replace every unnormalized vector slice by a unit vector and its
probability. A zero slice uses any fixed unit vector of the system. -/
theorem normalized_reference_slices [Nonempty N] (ψ : N × R → ℂ)
    (hψ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (N × R))‖ = 1) :
    ∃ (p : R → ℝ) (φ : R → N → ℂ),
      (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      (∀ r, ‖(WithLp.toLp 2 (φ r) : EuclideanSpace ℂ N)‖ = 1) ∧
      (∀ r, pureDensity (fun i => ψ (i,r)) = p r • pureDensity (φ r)) := by
  classical
  let x (r : R) : N → ℂ := fun i => ψ (i,r)
  let u (r : R) := ‖(WithLp.toLp 2 (x r) : EuclideanSpace ℂ N)‖
  let i₀ : N := Classical.choice (inferInstance : Nonempty N)
  let e : N → ℂ := Pi.single i₀ 1
  have he : ‖(WithLp.toLp 2 e : EuclideanSpace ℂ N)‖ = 1 := by
    simp [e, PiLp.toLp_single]
  let φ (r : R) : N → ℂ := if u r = 0 then e else ((u r)⁻¹ : ℝ) • x r
  refine ⟨fun r => u r ^ 2, φ, fun r => sq_nonneg _, ?_, ?_, ?_⟩
  · simpa only [u, x, hψ, one_pow] using (reference_slice_norm_sq_sum ψ)
  · intro r
    by_cases h : u r = 0
    · simpa only [φ, h, ite_true] using he
    · rw [show φ r = (u r)⁻¹ • x r by simp [φ, h], WithLp.toLp_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (u r)⁻¹), inv_mul_cancel₀ h]
  · intro r
    by_cases h : u r = 0
    · have hx : x r = 0 := by
        have hLp : (WithLp.toLp 2 (x r) : EuclideanSpace ℂ N) = 0 := norm_eq_zero.mp h
        exact WithLp.toLp_injective _ (hLp.trans (WithLp.toLp_zero _).symm)
      change pureDensity (x r) = (u r ^ 2) • pureDensity (φ r)
      simp [hx, h, pureDensity]
    · have hx : x r = u r • φ r := by
        rw [show φ r = (u r)⁻¹ • x r by simp [φ, h], smul_smul, mul_inv_cancel₀ h, one_smul]
      change pureDensity (x r) = (u r ^ 2) • pureDensity (φ r)
      rw [hx]
      exact pureDensity_smul_ofReal (u r) (φ r)

/-- The normalized version of the reference eigenbasis expansion.
The probability and conditional state of each reference outcome are fixed
before selecting the system observable. -/
theorem spectral_reference_normalized_expectation [Nonempty N]
    (H : Matrix R R ℂ) (hH : H.IsHermitian) (ψ : N × R → ℂ)
    (hψ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ (N × R))‖ = 1) :
    ∃ (p : R → ℝ) (φ : R → N → ℂ),
      (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      (∀ r, ‖(WithLp.toLp 2 (φ r) : EuclideanSpace ℂ N)‖ = 1) ∧
      ∀ A : Matrix N N ℂ,
        ((A ⊗ₖ H) * pureDensity ψ).trace =
          ∑ r, (p r : ℂ) * (hH.eigenvalues r : ℂ) * (A * pureDensity (φ r)).trace := by
  let E := (hH.eigenvectorUnitary : Matrix R R ℂ)
  let J := (1 : Matrix N N ℂ) ⊗ₖ E.conjTranspose
  let χ := J.mulVec ψ
  have hE : E * E.conjTranspose = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.property
  have hJ : J.conjTranspose * J = 1 := by
    simp only [J, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hE,
      Matrix.one_kronecker_one]
  let x : EuclideanSpace ℂ (N × R) := WithLp.toLp 2 χ
  let y : EuclideanSpace ℂ (N × R) := WithLp.toLp 2 ψ
  have hxy : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), EuclideanSpace.inner_eq_star_dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    change (χ ⬝ᵥ star χ).re = (ψ ⬝ᵥ star ψ).re
    rw [dotProduct_comm χ, dotProduct_comm ψ]
    dsimp only [χ]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hJ, Matrix.vecMul_one]
  have hx : ‖x‖ = 1 := by
    change ‖y‖ = 1 at hψ
    rw [hψ] at hxy
    nlinarith [norm_nonneg x]
  obtain ⟨p, φ, hnonneg, hmass, hnorm, hslices⟩ := normalized_reference_slices χ hx
  refine ⟨p, φ, hnonneg, hmass, hnorm, fun A => ?_⟩
  calc
    _ = ∑ r, (hH.eigenvalues r : ℂ) * (A * pureDensity (fun i => χ (i,r))).trace :=
      spectral_reference_pure_expectation A H hH ψ
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [hslices r, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
      ring

section Circuit

variable {S D : Type*} [Fintype S] [DecidableEq S] [Fintype D] [DecidableEq D]

/-- A product measurement in Eq. (C3) has the same actual cost as its
normalized finite expansion in Eq. (C12), uniformly in the target
and the dilated unitary ansatz. -/
theorem product_reference_cost_expansion [Nonempty (S × D)]
    (H : Matrix S S ℂ) (K : Matrix R R ℂ) (hK : K.IsHermitian)
    (ψ : (S × D) × R → ℂ)
    (hψ : ‖(WithLp.toLp 2 ψ : EuclideanSpace ℂ ((S × D) × R))‖ = 1) :
    ∃ (p : R → ℝ) (φ : R → S × D → ℂ),
      (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧
      (∀ r, ‖(WithLp.toLp 2 (φ r) : EuclideanSpace ℂ (S × D))‖ = 1) ∧
      ∀ (u : Matrix.unitaryGroup (S × D) ℂ) (v : Matrix.unitaryGroup S ℂ),
        let U := (u : Matrix (S × D) (S × D) ℂ)
        let V := (v : Matrix S S ℂ)
        (((U.conjTranspose * ((V * H * V.conjTranspose) ⊗ₖ (1 : Matrix D D ℂ)) * U)
          ⊗ₖ K) * pureDensity ψ).trace.re =
          ∑ r, p r * hK.eigenvalues r * dilatedLearningCost H (φ r) u v := by
  obtain ⟨p, φ, hp, hmass, hnorm, hExp⟩ := spectral_reference_normalized_expectation K hK ψ hψ
  refine ⟨p, φ, hp, hmass, hnorm, fun u v => ?_⟩
  intro U V
  let X := (V * H * V.conjTranspose) ⊗ₖ (1 : Matrix D D ℂ)
  let A := U.conjTranspose * X * U
  change (((A ⊗ₖ K) * pureDensity ψ).trace).re = _
  have hCost (r : R) : (A * pureDensity (φ r)).trace.re =
      dilatedLearningCost H (φ r) u v := by
    have hcyc : (A * pureDensity (φ r)).trace =
        (X * (U * pureDensity (φ r) * U.conjTranspose)).trace := by
      dsimp only [A]
      simp only [mul_assoc]
      rw [Matrix.trace_mul_comm U.conjTranspose _]
      simp only [mul_assoc]
    rw [hcyc]
    simp only [dilatedLearningCost, learningCost, dilatedTargetUnitary,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul]
    rfl
  rw [hExp A]
  change Complex.reLm (∑ r, (p r : ℂ) * (hK.eigenvalues r : ℂ) *
    (A * pureDensity (φ r)).trace) = _
  rw [map_sum]
  change (∑ r, ((p r : ℂ) * (hK.eigenvalues r : ℂ) * (A * pureDensity (φ r)).trace).re) = _
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, add_zero, hCost]

omit [DecidableEq S] [DecidableEq D] in
private theorem dot_self_eq_one_of_unit_norm
    (x : S × D → ℂ) (hx : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (S × D))‖ = 1) :
    star x ⬝ᵥ x = 1 := by
  have hsq := (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℂ (S × D))).symm
  rw [hx, one_pow] at hsq
  have hc := congrArg Complex.ofReal hsq
  have hs (z : ℂ) : star z * z = (‖z‖ : ℂ) ^ 2 := by
    change starRingEnd ℂ z * z = _
    exact Complex.conj_mul' z
  simpa only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow,
    Complex.ofReal_one, hs] using hc

/-- The real cost for a finite ensemble of system and reference product
measurements in Eq. (C3), before reference eigenbasis expansion. -/
def productReferenceEnsembleCost {I : Type*} [Fintype I] (p : I → ℝ)
    (H : I → Matrix S S ℂ) (K : I → Matrix R R ℂ)
    (ψ : I → (S × D) × R → ℂ) (u : Matrix.unitaryGroup (S × D) ℂ)
    (v : Matrix.unitaryGroup S ℂ) : ℝ :=
  let U := (u : Matrix (S × D) (S × D) ℂ)
  let V := (v : Matrix S S ℂ)
  ∑ i, p i * (((U.conjTranspose * ((V * H i * V.conjTranspose) ⊗ₖ
    (1 : Matrix D D ℂ)) * U) ⊗ₖ K i) * pureDensity (ψ i)).trace.re

/-- An ensemble of product reference observables expands into a single
normalized ensemble indexed by the original term and its reference
eigenvector. This cost equality holds for every ansatz and target unitary. -/
theorem finite_reference_cost_expansion {I : Type*} [Fintype I] [Nonempty (S × D)]
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (H : I → Matrix S S ℂ) (K : I → Matrix R R ℂ) (hK : ∀ i, (K i).IsHermitian)
    (ψ : I → (S × D) × R → ℂ)
    (hψ : ∀ i, ‖(WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ ((S × D) × R))‖ = 1) :
    ∃ (q : I × R → ℝ) (φ : I × R → S × D → ℂ),
      (∀ ir, 0 ≤ q ir) ∧ (∑ ir, q ir) = 1 ∧ (∀ ir, star (φ ir) ⬝ᵥ φ ir = 1) ∧
      ∀ (u : Matrix.unitaryGroup (S × D) ℂ) (v : Matrix.unitaryGroup S ℂ),
        productReferenceEnsembleCost p H K ψ u v =
          dilatedEnsembleCost (fun ir => q ir * (hK ir.1).eigenvalues ir.2)
            (fun ir => H ir.1) φ u v := by
  choose pᵣ φ hpᵣ hmass hNorm hCost using
    fun i => product_reference_cost_expansion (H i) (K i) (hK i) (ψ i) (hψ i)
  refine ⟨fun ir => p ir.1 * pᵣ ir.1 ir.2, fun ir => φ ir.1 ir.2,
    fun ir => mul_nonneg (hp ir.1) (hpᵣ ir.1 ir.2), ?_,
    fun ir => dot_self_eq_one_of_unit_norm _ (hNorm ir.1 ir.2), ?_⟩
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hmass, mul_one]
    exact hp'
  · intro u v
    unfold productReferenceEnsembleCost
    dsimp only
    let U := (u : Matrix (S × D) (S × D) ℂ)
    let V := (v : Matrix S S ℂ)
    change (∑ i, p i * (((U.conjTranspose * ((V * H i * V.conjTranspose) ⊗ₖ
      (1 : Matrix D D ℂ)) * U) ⊗ₖ K i) * pureDensity (ψ i)).trace.re) = _
    simp_rw [show ∀ i,
      (((U.conjTranspose * ((V * H i * V.conjTranspose) ⊗ₖ (1 : Matrix D D ℂ)) * U)
        ⊗ₖ K i) * pureDensity (ψ i)).trace.re =
        ∑ r, pᵣ i r * (hK i).eigenvalues r * dilatedLearningCost (H i) (φ i r) u v
      from fun i => hCost i u v]
    rw [dilatedEnsembleCost, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, mul_assoc]

/-- The actual bound in the product-reference case of Eq. (C3) holds
under a finite target distribution matching the raw second Haar moment. -/
theorem measure_product_reference_variance_dim_le {I : Type*} [Fintype I] [Nonempty (S × D)]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (μ : Measure (Matrix.unitaryGroup S ℂ))
    [IsFiniteMeasure μ] (hMoment : MatchesSecondMomentMeasure μ) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (H : I → Matrix S S ℂ) (hH : ∀ i, (H i).IsHermitian)
    (K : I → Matrix R R ℂ) (hK : ∀ i, (K i).IsHermitian)
    (G₀ G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (V₀ : Matrix.unitaryGroup (S × D) ℂ)
    (heffective : G = (V₀ : Matrix (S × D) (S × D) ℂ) * G₀ *
      (V₀ : Matrix (S × D) (S × D) ℂ).conjTranspose)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → (S × D) × R → ℂ)
    (hψ : ∀ i, ‖(WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ ((S × D) × R))‖ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hEigen : ∀ i r, |(hK i).eigenvalues r| ≤ W)
    (hGenerator : ‖G₀ ^ 2‖ ≤ L) :
    let g := fun v => deriv (fun t => productReferenceEnsembleCost p H K ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂μ) - (∫ v, g v ∂μ)^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S := by
  obtain ⟨q, φ, hq, hmass, hUnit, hCost⟩ := finite_reference_cost_expansion p hp hp' H K hK ψ hψ
  dsimp only
  simp_rw [hCost]
  exact measure_normalized_ensemble_variance_dim_le μ hMoment q
    (fun ir => (hK ir.1).eigenvalues ir.2) (fun ir => H ir.1) (fun ir => hH ir.1)
    G₀ G hG V₀ heffective U θ φ hUnit hU A T W L hT (fun ir => hTrace ir.1)
    (fun ir jr => hPair ir.1 jr.1) hq hmass (fun ir => hEigen ir.1 ir.2) hGenerator

/-- The actual product-reference cost in Eq. (C3) satisfies the
dimension-dependent Haar gradient variance bound via its finite
eigenbasis expansion. -/
theorem haar_product_reference_variance_dim_le {I : Type*} [Fintype I] [Nonempty (S × D)]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (hDim : 1 < Fintype.card S) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (H : I → Matrix S S ℂ) (hH : ∀ i, (H i).IsHermitian)
    (K : I → Matrix R R ℂ) (hK : ∀ i, (K i).IsHermitian)
    (G₀ G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (V₀ : Matrix.unitaryGroup (S × D) ℂ)
    (heffective : G = (V₀ : Matrix (S × D) (S × D) ℂ) * G₀ *
      (V₀ : Matrix (S × D) (S × D) ℂ).conjTranspose)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → (S × D) × R → ℂ)
    (hψ : ∀ i, ‖(WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ ((S × D) × R))‖ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hEigen : ∀ i r, |(hK i).eigenvalues r| ≤ W)
    (hGenerator : ‖G₀ ^ 2‖ ≤ L) :
    let g := fun v => deriv (fun t => productReferenceEnsembleCost p H K ψ (U t) v) θ
    (∫ v, g v ^ 2 ∂normalizedUnitaryHaar) - (∫ v, g v ∂normalizedUnitaryHaar)^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S :=
  measure_product_reference_variance_dim_le normalizedUnitaryHaar (normalized_haar_matches_second_moment hDim) p hp hp' H hH K hK G₀ G hG V₀ heffective U θ ψ hψ hU A T W L hT
    hTrace hPair hEigen hGenerator

/-- The product-reference case of Theorem 5 for a finite weighted exact
target 2-design, in the original discrete variance form. -/
theorem finite_product_reference_variance_dim_le {I J : Type*}
    [Fintype I] [Fintype J] [Nonempty (S × D)]
    [MeasurableSpace (Matrix.unitaryGroup S ℂ)] [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (weight : J → ℝ) (target : J → Matrix.unitaryGroup S ℂ)
    (hw : ∀ j, 0 ≤ weight j) (hw' : ∑ j, weight j = 1)
    (hm : MatchesSecondMoment weight target) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hp' : ∑ i, p i = 1)
    (H : I → Matrix S S ℂ) (hH : ∀ i, (H i).IsHermitian)
    (K : I → Matrix R R ℂ) (hK : ∀ i, (K i).IsHermitian)
    (G₀ G : Matrix (S × D) (S × D) ℂ) (hG : G.IsHermitian)
    (V₀ : Matrix.unitaryGroup (S × D) ℂ)
    (heffective : G = (V₀ : Matrix (S × D) (S × D) ℂ) * G₀ *
      (V₀ : Matrix (S × D) (S × D) ℂ).conjTranspose)
    (U : ℝ → Matrix.unitaryGroup (S × D) ℂ) (θ : ℝ) (ψ : I → (S × D) × R → ℂ)
    (hψ : ∀ i, ‖(WithLp.toLp 2 (ψ i) : EuclideanSpace ℂ ((S × D) × R))‖ = 1)
    (hU : ∀ i j, HasDerivAt (fun t => (U t : Matrix (S × D) (S × D) ℂ) i j)
      (((-Complex.I) • G * (U θ : Matrix (S × D) (S × D) ℂ)) i j) θ)
    (A T W L : ℝ) (hT : 0 ≤ T)
    (hTrace : ∀ i, ‖(H i).trace‖ ≤ A * Fintype.card S)
    (hPair : ∀ i j, ‖(H i * H j).trace‖ ≤ T * Fintype.card S)
    (hEigen : ∀ i r, |(hK i).eigenvalues r| ≤ W)
    (hGenerator : ‖G₀ ^ 2‖ ≤ L) :
    let g := fun v => deriv (fun t => productReferenceEnsembleCost p H K ψ (U t) v) θ
    (∑ j, weight j * (g (target j)) ^ 2) - (∑ j, weight j * g (target j))^2 ≤
      (8 * W^2 * (T + A^2) * L) / Fintype.card S := by
  let : IsProbabilityMeasure (finiteUnitaryTargetMeasure weight target) :=
    finite_unitary_target_probability weight target hw hw'
  have res := measure_product_reference_variance_dim_le (finiteUnitaryTargetMeasure weight target)
    (finite_unitary_targets_match_second_measure weight target hw hm) p hp hp' H hH K hK
    G₀ G hG V₀ heffective U θ ψ hψ hU A T W L hT hTrace hPair hEigen hGenerator
  simpa only [finite_unitary_target_integral weight target hw, smul_eq_mul] using res

end Circuit

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
