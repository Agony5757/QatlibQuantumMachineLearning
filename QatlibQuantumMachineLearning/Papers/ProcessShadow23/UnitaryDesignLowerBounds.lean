module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.DiamondDistinguishing
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarSecondMoment
public import QatlibQuantumMachineLearning.Concepts.UnitaryDesign.TracelessNorm

/-! Exact and additive approximate unitary 2-design variance bounds and
diamond-distance query lower bounds (Section 5.3: Lemma 1, Lemmas 7–8,
Theorems 2–3, and Remark 3; Eqs. (14)–(22), (58)–(59), (82)–(107)). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ScramblerGrad
  (normalizedUnitaryHaar complex_unitary_isCompact twoCopyTwirlMeasure
   normalized_haar_matches_first_moment normalized_haar_matches_second_moment
   haar_traceless_cross_moment)
open QatlibQuantumMachineLearning.Concepts.UnitaryDesign
  (tracelessPart tracelessPart_trace tracelessPart_isHermitian
   tracelessHSNormSq tracelessHSNormSq_eq_trace_sub tracelessHSNormSq_le_trace_sq
   hsNormSq)
open scoped ENNReal Kronecker RealInnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### Moment superoperators and unitary t-designs (Definition 10, Eqs. (14)–(16)) -/

section Helpers

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem continuous_unitary_entry (a b : I) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => (U : Matrix I I ℂ) a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)

theorem hermitian_eigenvalue_abs_le_one (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1)
    (i : I) : |O.H.eigenvalues i| ≤ 1 := by
  let v : EuclideanSpace ℂ I := O.H.eigenvectorBasis i
  have hvNorm : ‖v‖ = 1 := O.H.eigenvectorBasis.orthonormal.1 i
  have hvEig : Matrix.toEuclideanLin O.mat v = ((O.H.eigenvalues i : ℝ) : ℂ) • v := by
    ext k
    change Matrix.mulVec O.mat (O.H.eigenvectorBasis i) k =
      ((O.H.eigenvalues i : ℝ) : ℂ) * (O.H.eigenvectorBasis i) k
    have h := congrFun (O.H.mulVec_eigenvectorBasis i) k
    simpa [Pi.smul_apply, smul_eq_mul] using h
  have h1 : |O.H.eigenvalues i| = ‖Matrix.toEuclideanLin O.mat v‖ := by
    rw [hvEig, norm_smul, Complex.norm_real, Real.norm_eq_abs, hvNorm, mul_one]
  have h2 : ‖Matrix.toEuclideanLin O.mat v‖ ≤ ‖O.mat‖ * ‖v‖ := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.le_opNorm (Matrix.toEuclideanLin O.mat).toContinuousLinearMap v
  rw [h1]
  exact h2.trans (by rw [hvNorm, mul_one]; exact hO)

private theorem hermitian_trace_sq_le_card_of_opNorm_le_one (O : HermitianMat I ℂ)
    (hO : ‖O.mat‖ ≤ 1) : (O.mat * O.mat).trace.re ≤ (Fintype.card I : ℝ) := by
  have hEig (i : I) : |O.H.eigenvalues i| ≤ 1 := hermitian_eigenvalue_abs_le_one O hO i
  change RCLike.re (O.mat * O.mat).trace ≤ _
  rw [← HermitianMat.inner_eq_re_trace O O, real_inner_self_eq_norm_sq,
    HermitianMat.norm_eq_sum_eigenvalues_sq]
  calc
    (∑ i : I, (O.H.eigenvalues i) ^ 2)
        ≤ ∑ _i : I, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 (hEig i)
    _ = (Fintype.card I : ℝ) := by simp

private theorem mstate_purity_le_one (ρ : MState I) :
    (ρ.M.mat * ρ.M.mat).trace.re ≤ 1 := by
  have hPos := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hSum : ∑ i, ρ.M.H.eigenvalues i = 1 := by
    have h := congrArg Complex.re ρ.M.H.sum_eigenvalues_eq_trace
    simpa using h.trans ρ.tr
  have hLeOne (i : I) : ρ.M.H.eigenvalues i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hPos.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq hSum
  change RCLike.re (ρ.M.mat * ρ.M.mat).trace ≤ 1
  rw [← HermitianMat.inner_eq_re_trace ρ.M ρ.M, real_inner_self_eq_norm_sq,
    HermitianMat.norm_eq_sum_eigenvalues_sq]
  calc
    (∑ i : I, (ρ.M.H.eigenvalues i) ^ 2)
        ≤ ∑ i : I, ρ.M.H.eigenvalues i := Finset.sum_le_sum fun i _ => by
          nlinarith [hPos.eigenvalues_nonneg i, hLeOne i]
    _ = 1 := hSum

theorem continuous_expectation_obs (O : HermitianMat I ℂ) (ρ : MState I) :
    Continuous (fun U : Matrix.unitaryGroup I ℂ => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M) := by
  have hTrace : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_finsetSum _ fun k _ =>
        (continuous_finsetSum _ fun l _ =>
          (continuous_unitary_entry j l).mul continuous_const).mul
          (continuous_unitary_entry i k).star)
  have hEq : (fun U : Matrix.unitaryGroup I ℂ => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M) =
      fun U : Matrix.unitaryGroup I ℂ =>
        (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace.re := by
    funext U
    rw [HermitianMat.inner_eq_re_trace]
    rfl
  rw [hEq]
  exact Complex.continuous_re.comp hTrace

theorem hermitian_expectation_abs_le_one (O : HermitianMat I ℂ) (ρ : MState I)
    (hO : ‖O.mat‖ ≤ 1) : |inner ℝ O ρ.M| ≤ 1 := by
  rw [HermitianMat.inner_eq_re_trace]
  calc
    |(O.mat * ρ.M.mat).trace.re|
        ≤ ‖(O.mat * ρ.M.mat).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (O.mat * ρ.M.mat).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖O.mat‖ * ρ.M.mat.traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * 1 := mul_le_mul hO (mstate_traceNorm_eq_one ρ).le (Matrix.traceNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem hermitian_kronecker_opNorm_le_one (A B : HermitianMat I ℂ)
    (hA : ‖A.mat‖ ≤ 1) (hB : ‖B.mat‖ ≤ 1) : ‖A.mat ⊗ₖ B.mat‖ ≤ 1 := by
  have hEigA (i : I) : |A.H.eigenvalues i| ≤ 1 := hermitian_eigenvalue_abs_le_one A hA i
  have hEigB (j : I) : |B.H.eigenvalues j| ≤ 1 := hermitian_eigenvalue_abs_le_one B hB j
  let UA := (A.H.eigenvectorUnitary : Matrix I I ℂ)
  let UB := (B.H.eigenvectorUnitary : Matrix I I ℂ)
  let U : Matrix (I × I) (I × I) ℂ := UA ⊗ₖ UB
  let D : Matrix (I × I) (I × I) ℂ :=
    Matrix.diagonal (fun p : I × I => ((A.H.eigenvalues p.1 * B.H.eigenvalues p.2 : ℝ) : ℂ))
  have hUConj : Uᴴ * U = 1 := by
    dsimp only [U, UA, UB]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp A.H.eigenvectorUnitary.2,
      Matrix.mem_unitaryGroup_iff'.mp B.H.eigenvectorUnitary.2, Matrix.one_kronecker_one]
  have hUConj' : U * Uᴴ = 1 := by
    dsimp only [U, UA, UB]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp A.H.eigenvectorUnitary.2,
      Matrix.mem_unitaryGroup_iff.mp B.H.eigenvectorUnitary.2, Matrix.one_kronecker_one]
  have hDecomp : A.mat ⊗ₖ B.mat = U * D * Uᴴ := by
    have hSpecA : A.mat = UA * Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) * UAᴴ := by
      simpa [UA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using A.H.spectral_theorem
    have hSpecB : B.mat = UB * Matrix.diagonal (RCLike.ofReal ∘ B.H.eigenvalues) * UBᴴ := by
      simpa [UB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using B.H.spectral_theorem
    have hDiag :
        Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) ⊗ₖ
          Matrix.diagonal (RCLike.ofReal ∘ B.H.eigenvalues) = D := by
      ext p q
      simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, D, Function.comp_apply]
      by_cases hpq : p = q
      · subst hpq
        simp
      · rcases p with ⟨p₁, p₂⟩
        rcases q with ⟨q₁, q₂⟩
        by_cases h1 : p₁ = q₁
        · have h2 : p₂ ≠ q₂ := fun h2 => hpq (Prod.ext h1 h2)
          simp [h1, h2]
        · simp [hpq, h1]
    calc
      A.mat ⊗ₖ B.mat
          = (UA * Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) * UAᴴ) ⊗ₖ
              (UB * Matrix.diagonal (RCLike.ofReal ∘ B.H.eigenvalues) * UBᴴ) := by
            conv_lhs => rw [hSpecA, hSpecB]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ A.H.eigenvalues) ⊗ₖ
              Matrix.diagonal (RCLike.ofReal ∘ B.H.eigenvalues)) * Uᴴ := by
            dsimp only [U]
            rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
              ← Matrix.mul_kronecker_mul]
      _ = U * D * Uᴴ := by rw [hDiag]
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hNormIso : ∀ (V : Matrix (I × I) (I × I) ℂ), Vᴴ * V = 1 →
      ∀ v : EuclideanSpace ℂ (I × I), ‖Matrix.toEuclideanLin V v‖ ^ 2 = ‖v‖ ^ 2 := by
    intro V hV v
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hDot : (∑ p, ‖Matrix.toEuclideanLin V v p‖ ^ 2 : ℝ) =
        (star (Matrix.mulVec V v.ofLp) ⬝ᵥ Matrix.mulVec V v.ofLp).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hm : star (Matrix.mulVec V v.ofLp p) * Matrix.mulVec V v.ofLp p =
          ((‖Matrix.mulVec V v.ofLp p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hm, Complex.ofReal_re]
      rfl
    have hDotV : (∑ p, ‖v p‖ ^ 2 : ℝ) = (star v.ofLp ⬝ᵥ v.ofLp).re := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hm : star (v.ofLp p) * v.ofLp p = ((‖v.ofLp p‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hm, Complex.ofReal_re]
    rw [hDot, hDotV, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV,
      Matrix.vecMul_one]
  let y : EuclideanSpace ℂ (I × I) := Matrix.toEuclideanLin Uᴴ x
  have hNormY : ‖y‖ ^ 2 = ‖x‖ ^ 2 := hNormIso Uᴴ (by simpa using hUConj') x
  have hApply : Matrix.toEuclideanLin (A.mat ⊗ₖ B.mat) x =
      Matrix.toEuclideanLin U (Matrix.toEuclideanLin D y) := by
    ext p
    have hMV := congrArg (fun M => Matrix.mulVec M x.ofLp) hDecomp
    change (Matrix.mulVec (A.mat ⊗ₖ B.mat) x.ofLp) p = _
    rw [hMV]
    simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hNormEq : ‖Matrix.toEuclideanLin (A.mat ⊗ₖ B.mat) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [hApply, hNormIso U hUConj, EuclideanSpace.norm_sq_eq, ← hNormY, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun p _ => ?_
    change ‖Matrix.mulVec D y.ofLp p‖ ^ 2 ≤ ‖y p‖ ^ 2
    rw [Matrix.mulVec_diagonal]
    dsimp only [D]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have hAbs : |A.H.eigenvalues p.1 * B.H.eigenvalues p.2| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hEigA p.1) (hEigB p.2) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
    have hSq : |A.H.eigenvalues p.1 * B.H.eigenvalues p.2| ^ 2 ≤ 1 := by
      nlinarith [abs_nonneg (A.H.eigenvalues p.1 * B.H.eigenvalues p.2)]
    nlinarith [sq_nonneg ‖y.ofLp p‖]
  change ‖Matrix.toEuclideanLin (A.mat ⊗ₖ B.mat) x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (Matrix.toEuclideanLin (A.mat ⊗ₖ B.mat) x), norm_nonneg x]

private theorem mstate_kronecker_traceNorm_eq_one (ρ : MState I) :
    (ρ.M.mat ⊗ₖ ρ.M.mat).traceNorm = 1 := by
  have hPos : (ρ.M.mat ⊗ₖ ρ.M.mat).PosSemidef :=
    (HermitianMat.zero_le_iff.mp ρ.nonneg).kronecker (HermitianMat.zero_le_iff.mp ρ.nonneg)
  have h := congrArg Complex.re hPos.traceNorm_eq_trace
  have hTr : (ρ.M.mat ⊗ₖ ρ.M.mat).trace = 1 := by
    rw [Matrix.trace_kronecker]
    have hst : star ρ.M.mat.trace = ρ.M.mat.trace := by
      rw [← Matrix.trace_conjTranspose, ρ.M.H.eq]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
    have h1 : ρ.M.mat.trace = 1 := by
      rw [← hst]
      change (ρ.M.trace : ℂ) = 1
      rw [ρ.tr, Complex.ofReal_one]
    rw [h1, mul_one]
  change (ρ.M.mat ⊗ₖ ρ.M.mat).traceNorm = (ρ.M.mat ⊗ₖ ρ.M.mat).trace.re at h
  rw [h, hTr, Complex.one_re]

end Helpers

section Designs

variable {I : Type*} [Fintype I] [DecidableEq I]
variable [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]

private theorem integrable_oneCopy_entry (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] (A : Matrix I I ℂ) (i j : I) :
    Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      ((U : Matrix I I ℂ) * A * (U : Matrix I I ℂ)ᴴ) i j) μ := by
  let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hCont : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      ((U : Matrix I I ℂ) * A * (U : Matrix I I ℂ)ᴴ) i j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun l _ =>
        (continuous_unitary_entry i l).mul continuous_const).mul
        (continuous_unitary_entry j k).star
  exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integrable_twoCopy_entry (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] (A : Matrix (I × I) (I × I) ℂ) (i j : I × I) :
    Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      let W := (U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)
      (W * A * Wᴴ) i j) μ := by
  let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  have hKron (p q : I × I) :
      Continuous (fun U : Matrix.unitaryGroup I ℂ =>
        ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) p q) := by
    simp only [Matrix.kroneckerMap_apply]
    exact (continuous_unitary_entry p.1 q.1).mul (continuous_unitary_entry p.2 q.2)
  have hCont : Continuous (fun U : Matrix.unitaryGroup I ℂ =>
      let W := (U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)
      (W * A * Wᴴ) i j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact continuous_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun l _ => (hKron i l).mul continuous_const).mul (hKron j k).star
  exact hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- First moment superoperator `M_μ^(1)(A) = ∫ U A U† dμ(U)` (Eq. (14), `t = 1`). -/
noncomputable def oneCopyMomentMap (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun A := Matrix.of fun i j =>
    ∫ U : Matrix.unitaryGroup I ℂ, ((U : Matrix I I ℂ) * A * (U : Matrix I I ℂ)ᴴ) i j ∂μ
  map_add' A B := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    exact integral_add (integrable_oneCopy_entry μ A i j) (integrable_oneCopy_entry μ B i j)
  map_smul' c A := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    exact integral_const_mul c _

/-- Second moment superoperator `M_μ^(2)(A) = ∫ U^{⊗2} A (U†)^{⊗2} dμ(U)` (Eq. (14), `t = 2`). -/
noncomputable def twoCopyMomentMap (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] : Matrix (I × I) (I × I) ℂ →ₗ[ℂ] Matrix (I × I) (I × I) ℂ where
  toFun A := twoCopyTwirlMeasure μ A
  map_add' A B := by
    ext i j
    simp only [twoCopyTwirlMeasure, Matrix.of_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul]
    exact integral_add (integrable_twoCopy_entry μ A i j) (integrable_twoCopy_entry μ B i j)
  map_smul' c A := by
    ext i j
    simp only [twoCopyTwirlMeasure, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply,
      smul_eq_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact integral_const_mul c _

/-- Definition 10 (Eq. (15), `t = 1`): exact unitary 1-design. -/
def IsExactUnitary1Design (μ : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure μ] : Prop :=
  oneCopyMomentMap μ = oneCopyMomentMap normalizedUnitaryHaar

/-- Definition 10 (Eq. (15), `t = 2`): exact unitary 2-design. -/
def IsExactUnitary2Design (μ : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure μ] : Prop :=
  twoCopyMomentMap μ = twoCopyMomentMap normalizedUnitaryHaar

/-- Definition 10 (Eq. (16), `t = 1`): additive `δ`-approximate unitary 1-design. -/
def IsApproxUnitary1Design (μ : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure μ]
    (δ : ℝ) : Prop :=
  diamondNorm (oneCopyMomentMap μ - oneCopyMomentMap normalizedUnitaryHaar) ≤ ENNReal.ofReal δ

/-- Definition 10 (Eq. (16), `t = 2`): additive `δ`-approximate unitary 2-design. -/
def IsApproxUnitary2Design (μ : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure μ]
    (δ : ℝ) : Prop :=
  diamondNorm (twoCopyMomentMap μ - twoCopyMomentMap normalizedUnitaryHaar) ≤ ENNReal.ofReal δ

/-- Every exact unitary 2-design on a nonempty Hilbert space is an exact unitary 1-design. -/
theorem exact_two_design_is_one_design [Nonempty I]
    (μ : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure μ]
    (h2 : IsExactUnitary2Design μ) : IsExactUnitary1Design μ := by
  obtain ⟨k₀⟩ := ‹Nonempty I›
  apply LinearMap.ext
  intro A
  ext i j
  have hEntry := congrFun (congrFun (congrArg (fun T => T (A ⊗ₖ (1 : Matrix I I ℂ))) h2)
    (i, k₀)) (j, k₀)
  have hPoint (ν : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure ν] :
      twoCopyMomentMap ν (A ⊗ₖ (1 : Matrix I I ℂ)) (i, k₀) (j, k₀) =
        oneCopyMomentMap ν A i j := by
    change (∫ U : Matrix.unitaryGroup I ℂ,
      let W := (U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)
      (W * (A ⊗ₖ (1 : Matrix I I ℂ)) * Wᴴ) (i, k₀) (j, k₀) ∂ν) =
      ∫ U : Matrix.unitaryGroup I ℂ, ((U : Matrix I I ℂ) * A * (U : Matrix I I ℂ)ᴴ) i j ∂ν
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hUU : (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have hKron :
        ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) * (A ⊗ₖ (1 : Matrix I I ℂ)) *
          ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ))ᴴ =
          ((U : Matrix I I ℂ) * A * (U : Matrix I I ℂ)ᴴ) ⊗ₖ (1 : Matrix I I ℂ) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, hUU]
    simp only [hKron, Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  rw [← hPoint μ, ← hPoint normalizedUnitaryHaar]
  exact hEntry

/-- Lemma 1 (Eq. (20)): the first Haar moment superoperator is the maximally
depolarizing map `A ↦ (Tr A / d) I`. -/
theorem haar_oneCopyMomentMap_eq (A : Matrix I I ℂ) :
    oneCopyMomentMap (I := I) normalizedUnitaryHaar A =
      (A.trace / (Fintype.card I : ℂ)) • (1 : Matrix I I ℂ) := by
  ext i j
  exact (normalized_haar_matches_first_moment A i j).2

/-- Expectation of `tr(O UρU†)` equals `Re Tr(O M_μ^(1)(ρ))`. -/
theorem expectation_trace_eq_oneCopyMoment (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] (O : HermitianMat I ℂ) (ρ : MState I) :
    (∫ U : Matrix.unitaryGroup I ℂ, inner ℝ O ((CPTPMap.ofUnitary U) ρ).M ∂μ) =
      (O.mat * oneCopyMomentMap μ ρ.M.mat).trace.re := by
  have hInt (i j : I) : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ) i j) μ :=
    integrable_oneCopy_entry μ ρ.M.mat i j
  have hTraceInt : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace) μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt j i).const_mul (O.mat i j)
  have hInner (U : Matrix.unitaryGroup I ℂ) :
      inner ℝ O ((CPTPMap.ofUnitary U) ρ).M =
        Complex.reCLM ((O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace) := by
    rw [HermitianMat.inner_eq_re_trace]
    rfl
  simp_rw [hInner]
  rw [Complex.reCLM.integral_comp_comm hTraceInt]
  apply congrArg Complex.re
  change (∫ U : Matrix.unitaryGroup I ℂ,
      ∑ i : I, ∑ j : I, O.mat i j * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ) j i ∂μ) =
    ∑ i : I, ∑ j : I, O.mat i j * (oneCopyMomentMap μ ρ.M.mat) j i
  rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt j i).const_mul (O.mat i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hInt j i).const_mul (O.mat i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl

/-- Second moment `∫ (tr(O UρU†))² dμ(U)` equals `Re Tr(O^{⊗2} M_μ^(2)(ρ^{⊗2}))`. -/
theorem second_moment_trace_eq_twoCopyMoment (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] (O : HermitianMat I ℂ) (ρ : MState I) :
    (∫ U : Matrix.unitaryGroup I ℂ, (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M) ^ 2 ∂μ) =
      ((O.mat ⊗ₖ O.mat) * twoCopyMomentMap μ (ρ.M.mat ⊗ₖ ρ.M.mat)).trace.re := by
  have hInt (i j : I × I) : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      let W := (U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)
      (W * (ρ.M.mat ⊗ₖ ρ.M.mat) * Wᴴ) i j) μ :=
    integrable_twoCopy_entry μ (ρ.M.mat ⊗ₖ ρ.M.mat) i j
  have hTraceInt : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      ((O.mat ⊗ₖ O.mat) *
        (((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) * (ρ.M.mat ⊗ₖ ρ.M.mat) *
          ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ))ᴴ)).trace) μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt j i).const_mul ((O.mat ⊗ₖ O.mat) i j)
  have hSq (U : Matrix.unitaryGroup I ℂ) :
      (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M) ^ 2 =
        Complex.reCLM (((O.mat ⊗ₖ O.mat) *
          (((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) * (ρ.M.mat ⊗ₖ ρ.M.mat) *
            ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ))ᴴ)).trace) := by
    have hReal : (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace =
        ((inner ℝ O ((CPTPMap.ofUnitary U) ρ).M : ℝ) : ℂ) := by
      have hHermU : ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)ᴴ =
          (U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          ρ.M.H.eq, Matrix.mul_assoc]
      have hst : star (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace =
          (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, O.H.eq, hHermU,
          Matrix.trace_mul_comm]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
      rw [HermitianMat.inner_eq_re_trace]
      exact hst.symm
    have hKron :
        (O.mat ⊗ₖ O.mat) *
          (((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) * (ρ.M.mat ⊗ₖ ρ.M.mat) *
            ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ))ᴴ) =
        (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)) ⊗ₖ
          (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul]
    change _ = (((O.mat ⊗ₖ O.mat) * _).trace).re
    rw [hKron, Matrix.trace_kronecker, hReal, ← pow_two, ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hSq]
  rw [Complex.reCLM.integral_comp_comm hTraceInt]
  apply congrArg Complex.re
  change (∫ U : Matrix.unitaryGroup I ℂ,
      ∑ i : I × I, ∑ j : I × I, (O.mat ⊗ₖ O.mat) i j *
        (let W := (U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)
         (W * (ρ.M.mat ⊗ₖ ρ.M.mat) * Wᴴ) j i) ∂μ) =
    ∑ i : I × I, ∑ j : I × I, (O.mat ⊗ₖ O.mat) i j *
      (twoCopyMomentMap μ (ρ.M.mat ⊗ₖ ρ.M.mat)) j i
  rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt j i).const_mul ((O.mat ⊗ₖ O.mat) i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hInt j i).const_mul ((O.mat ⊗ₖ O.mat) i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl

/-- First moment expressed via `twoCopyMomentMap`: `∫ tr(O UρU†) dμ = Re Tr((O ⊗ I) M_μ^(2)(ρ ⊗ ρ))`. -/
theorem first_moment_trace_eq_twoCopyMoment (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] (O : HermitianMat I ℂ) (ρ : MState I) :
    (∫ U : Matrix.unitaryGroup I ℂ, inner ℝ O ((CPTPMap.ofUnitary U) ρ).M ∂μ) =
      ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) * twoCopyMomentMap μ (ρ.M.mat ⊗ₖ ρ.M.mat)).trace.re := by
  have hInt (i j : I × I) : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      let W := (U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)
      (W * (ρ.M.mat ⊗ₖ ρ.M.mat) * Wᴴ) i j) μ :=
    integrable_twoCopy_entry μ (ρ.M.mat ⊗ₖ ρ.M.mat) i j
  have hTraceInt : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
      ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) *
        (((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) * (ρ.M.mat ⊗ₖ ρ.M.mat) *
          ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ))ᴴ)).trace) μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt j i).const_mul ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) i j)
  have hPoint (U : Matrix.unitaryGroup I ℂ) :
      inner ℝ O ((CPTPMap.ofUnitary U) ρ).M =
        Complex.reCLM (((O.mat ⊗ₖ (1 : Matrix I I ℂ)) *
          (((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) * (ρ.M.mat ⊗ₖ ρ.M.mat) *
            ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ))ᴴ)).trace) := by
    have hKron :
        (O.mat ⊗ₖ (1 : Matrix I I ℂ)) *
          (((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)) * (ρ.M.mat ⊗ₖ ρ.M.mat) *
            ((U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ))ᴴ) =
        (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)) ⊗ₖ
          ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ) := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    have hTrU : ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ).trace = 1 := by
      have hU : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      have hst : star ρ.M.mat.trace = ρ.M.mat.trace := by
        rw [← Matrix.trace_conjTranspose, ρ.M.H.eq]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
      rw [← hst]
      change (ρ.M.trace : ℂ) = 1
      rw [ρ.tr, Complex.ofReal_one]
    change inner ℝ O ((CPTPMap.ofUnitary U) ρ).M = (((O.mat ⊗ₖ (1 : Matrix I I ℂ)) * _).trace).re
    rw [hKron, Matrix.trace_kronecker, hTrU, mul_one, HermitianMat.inner_eq_re_trace]
    rfl
  simp_rw [hPoint]
  rw [Complex.reCLM.integral_comp_comm hTraceInt]
  apply congrArg Complex.re
  change (∫ U : Matrix.unitaryGroup I ℂ,
      ∑ i : I × I, ∑ j : I × I, (O.mat ⊗ₖ (1 : Matrix I I ℂ)) i j *
        (let W := (U : Matrix I I ℂ) ⊗ₖ (U : Matrix I I ℂ)
         (W * (ρ.M.mat ⊗ₖ ρ.M.mat) * Wᴴ) j i) ∂μ) =
    ∑ i : I × I, ∑ j : I × I, (O.mat ⊗ₖ (1 : Matrix I I ℂ)) i j *
      (twoCopyMomentMap μ (ρ.M.mat ⊗ₖ ρ.M.mat)) j i
  rw [integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hInt j i).const_mul ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hInt j i).const_mul ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl

/-! ### Lemma 7: Variance over Haar and exact unitary 2-designs (Eqs. (82)–(99)) -/

private theorem variance_eq_second_sub_sq (μ : Measure (Matrix.unitaryGroup I ℂ))
    [IsProbabilityMeasure μ] (O : HermitianMat I ℂ) (ρ : MState I) :
    let f : Matrix.unitaryGroup I ℂ → ℝ := fun U => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M
    (∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) = (∫ U, (f U) ^ 2 ∂μ) - (∫ U, f U ∂μ) ^ 2 := by
  let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  intro f
  set m := ∫ V, f V ∂μ
  have hCont : Continuous f := continuous_expectation_obs O ρ
  have h1 : Integrable f μ :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun U => (f U) ^ 2) μ :=
    (hCont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : Integrable (fun U => (f U) ^ 2 - (2 * m) * f U) μ :=
    h2.sub (h1.const_mul (2 * m))
  calc
    (∫ U, (f U - m) ^ 2 ∂μ)
        = ∫ U, (f U) ^ 2 - (2 * m) * f U + m ^ 2 ∂μ :=
          integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    _ = (∫ U, (f U) ^ 2 ∂μ) - 2 * m * m + m ^ 2 := by
          rw [integral_add hsub (integrable_const (m ^ 2)),
            integral_sub h2 (h1.const_mul (2 * m)), integral_const_mul]
          simp only [integral_const, probReal_univ, one_smul]
          ring
    _ = (∫ U, (f U) ^ 2 ∂μ) - m ^ 2 := by ring

/-- Lemma 7 for Haar measure (Eqs. (82)–(99)): for `|I| ≥ 2`, every density
state `ρ`, and every Hermitian observable `O` with `‖O‖_∞ ≤ 1`,
`E_{U ∼ μ_H}[tr(O UρU†)] = Tr(O) / |I|` and
`Var_{U ∼ μ_H}(tr(O UρU†)) ≤ 1 / (|I| + 1)`. -/
theorem haar_expectation_mean_and_variance_le (hDim : 1 < Fintype.card I)
    (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I) :
    let f : Matrix.unitaryGroup I ℂ → ℝ := fun U => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M
    (∫ U, f U ∂normalizedUnitaryHaar) = O.mat.trace.re / (Fintype.card I : ℝ) ∧
    (∫ U, (f U - ∫ V, f V ∂normalizedUnitaryHaar) ^ 2 ∂normalizedUnitaryHaar) ≤
      1 / ((Fintype.card I : ℝ) + 1) := by
  have hNonempty : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hNPos : (0 : ℝ) < Fintype.card I := by exact_mod_cast (by omega : 0 < Fintype.card I)
  have hN2 : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast (show 2 ≤ Fintype.card I by omega)
  intro f
  have hTrρ : ρ.M.mat.trace = 1 := by
    have hst : star ρ.M.mat.trace = ρ.M.mat.trace := by
      rw [← Matrix.trace_conjTranspose, ρ.M.H.eq]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
    rw [← hst]
    change (ρ.M.trace : ℂ) = 1
    rw [ρ.tr, Complex.ofReal_one]
  have hMean : (∫ U, f U ∂normalizedUnitaryHaar) = O.mat.trace.re / (Fintype.card I : ℝ) := by
    rw [expectation_trace_eq_oneCopyMoment, haar_oneCopyMomentMap_eq, hTrρ,
      Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hDiv : (1 / (Fintype.card I : ℂ)) = (((1 / (Fintype.card I : ℝ) : ℝ) : ℂ)) := by
      push_cast; simp
    rw [hDiv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  refine ⟨hMean, ?_⟩
  let O₀ : Matrix I I ℂ := tracelessPart O.mat
  have hO₀Tr : O₀.trace = 0 := tracelessPart_trace O.mat
  have hO₀Herm : O₀.IsHermitian := tracelessPart_isHermitian O.H
  have hPointDiff (U : Matrix.unitaryGroup I ℂ) :
      ((f U - O.mat.trace.re / (Fintype.card I : ℝ) : ℝ) : ℂ) =
        ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ * O₀).trace := by
    have hTrU : ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ).trace = 1 := by
      have hU : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, hTrρ]
    have hRealF : ((f U : ℝ) : ℂ) =
        ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ * O.mat).trace := by
      have hHermU : ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)ᴴ =
          (U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          ρ.M.H.eq, Matrix.mul_assoc]
      have hst : star (((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ) * O.mat).trace =
          (((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ) * O.mat).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, O.H.eq, hHermU,
          Matrix.trace_mul_comm]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
      dsimp only [f]
      rw [HermitianMat.inner_eq_re_trace]
      have hComm : (O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace =
          (((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ) * O.mat).trace :=
        Matrix.trace_mul_comm _ _
      change (((O.mat * ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ)).trace.re : ℝ) : ℂ) = _
      rw [hComm]
      exact hst
    have hTrOReal : O.mat.trace = (O.mat.trace.re : ℂ) := by
      have hst : star O.mat.trace = O.mat.trace := by rw [← Matrix.trace_conjTranspose, O.H.eq]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
      exact hst.symm
    dsimp only [O₀, tracelessPart]
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      hTrU, smul_eq_mul, mul_one, ← hRealF, hTrOReal]
    push_cast
    rfl
  have hCross := haar_traceless_cross_moment hDim ρ.M.mat ρ.M.mat O₀ O₀ hO₀Tr
  have hVarC :
      (((∫ U, (f U - O.mat.trace.re / (Fintype.card I : ℝ)) ^ 2 ∂normalizedUnitaryHaar : ℝ) : ℂ)) =
        (((ρ.M.mat * ρ.M.mat).trace - ρ.M.mat.trace * ρ.M.mat.trace / (Fintype.card I : ℂ)) /
          ((Fintype.card I : ℂ) ^ 2 - 1)) * (O₀ * O₀).trace := by
    let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
      isCompact_iff_compactSpace.mp complex_unitary_isCompact
    have hInt : Integrable (fun U : Matrix.unitaryGroup I ℂ =>
        (f U - O.mat.trace.re / (Fintype.card I : ℝ)) ^ 2) normalizedUnitaryHaar :=
      (((continuous_expectation_obs O ρ).sub continuous_const).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← hCross]
    have hEq : (fun U : Matrix.unitaryGroup I ℂ =>
          (((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ * O₀).trace *
            ((U : Matrix I I ℂ) * ρ.M.mat * (U : Matrix I I ℂ)ᴴ * O₀).trace)) =
        fun U => Complex.ofRealCLM ((f U - O.mat.trace.re / (Fintype.card I : ℝ)) ^ 2) := by
      funext U
      rw [← hPointDiff U]
      change _ = (((f U - O.mat.trace.re / (Fintype.card I : ℝ)) ^ 2 : ℝ) : ℂ)
      push_cast
      ring
    rw [hEq, Complex.ofRealCLM.integral_comp_comm hInt]
    rfl
  have hRe := congrArg Complex.re hVarC
  rw [Complex.ofReal_re, hTrρ, mul_one] at hRe
  have hRho2Real : (ρ.M.mat * ρ.M.mat).trace = ((ρ.M.mat * ρ.M.mat).trace.re : ℂ) := by
    have hst : star (ρ.M.mat * ρ.M.mat).trace = (ρ.M.mat * ρ.M.mat).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ρ.M.H.eq]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
    exact hst.symm
  have hO₀2Real : (O₀ * O₀).trace = ((O₀ * O₀).trace.re : ℂ) := by
    have hst : star (O₀ * O₀).trace = (O₀ * O₀).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hO₀Herm.eq]
    rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
    exact hst.symm
  have hReVal :
      (∫ U, (f U - O.mat.trace.re / (Fintype.card I : ℝ)) ^ 2 ∂normalizedUnitaryHaar) =
        (((ρ.M.mat * ρ.M.mat).trace.re - 1 / (Fintype.card I : ℝ)) /
          ((Fintype.card I : ℝ) ^ 2 - 1)) * (O₀ * O₀).trace.re := by
    have hCast :
        (((ρ.M.mat * ρ.M.mat).trace - 1 / (Fintype.card I : ℂ)) /
          ((Fintype.card I : ℂ) ^ 2 - 1)) * (O₀ * O₀).trace =
        (((((ρ.M.mat * ρ.M.mat).trace.re - 1 / (Fintype.card I : ℝ)) /
          ((Fintype.card I : ℝ) ^ 2 - 1)) * (O₀ * O₀).trace.re : ℝ) : ℂ) := by
      rw [hRho2Real, hO₀2Real]
      push_cast
      rfl
    rw [hRe, hCast, Complex.ofReal_re]
  rw [hMean, hReVal]
  have hO₀Sq : (O₀ * O₀).trace.re = tracelessHSNormSq O.mat := by
    unfold tracelessHSNormSq hsNormSq
    change (O₀ * O₀).trace.re = (O₀ᴴ * O₀).trace.re
    rw [hO₀Herm.eq]
  have hO₀Nonneg : 0 ≤ (O₀ * O₀).trace.re := by
    rw [hO₀Sq]
    exact QatlibQuantumMachineLearning.Concepts.UnitaryDesign.tracelessHSNormSq_nonneg O.mat
  have hO₀Le : (O₀ * O₀).trace.re ≤ (Fintype.card I : ℝ) := by
    rw [hO₀Sq]
    exact (tracelessHSNormSq_le_trace_sq O.H).trans (hermitian_trace_sq_le_card_of_opNorm_le_one O hO)
  have hDenPos : 0 < (Fintype.card I : ℝ) ^ 2 - 1 := by nlinarith
  have hCoeffLe :
      ((ρ.M.mat * ρ.M.mat).trace.re - 1 / (Fintype.card I : ℝ)) /
        ((Fintype.card I : ℝ) ^ 2 - 1) ≤
      1 / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1)) := by
    have hP := mstate_purity_le_one ρ
    have hEq : (1 - 1 / (Fintype.card I : ℝ)) / ((Fintype.card I : ℝ) ^ 2 - 1) =
        1 / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1)) := by
      have hSub : (Fintype.card I : ℝ) - 1 ≠ 0 := by linarith
      have hAdd : (Fintype.card I : ℝ) + 1 ≠ 0 := by linarith
      have hSq : (Fintype.card I : ℝ) ^ 2 - 1 =
          ((Fintype.card I : ℝ) - 1) * ((Fintype.card I : ℝ) + 1) := by ring
      rw [hSq]
      field_simp [hNPos.ne', hSub, hAdd]
    rw [← hEq]
    exact div_le_div_of_nonneg_right (by linarith) hDenPos.le
  calc
    (((ρ.M.mat * ρ.M.mat).trace.re - 1 / (Fintype.card I : ℝ)) /
        ((Fintype.card I : ℝ) ^ 2 - 1)) * (O₀ * O₀).trace.re
        ≤ (1 / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1))) * (O₀ * O₀).trace.re :=
          mul_le_mul_of_nonneg_right hCoeffLe hO₀Nonneg
    _ ≤ (1 / ((Fintype.card I : ℝ) * ((Fintype.card I : ℝ) + 1))) * (Fintype.card I : ℝ) :=
          mul_le_mul_of_nonneg_left hO₀Le (by positivity)
    _ = 1 / ((Fintype.card I : ℝ) + 1) := by field_simp [hNPos.ne']

/-- Lemma 7 (Eq. (82)): for every exact unitary 2-design `μ` on `U(I)` (`|I| ≥ 2`),
`E_{U ∼ μ}[tr(O UρU†)] = Tr(O) / |I|` and `Var_{U ∼ μ}(tr(O UρU†)) ≤ 1 / (|I| + 1)`. -/
theorem exact_two_design_expectation_variance_le (hDim : 1 < Fintype.card I)
    (μ : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure μ]
    (h2 : IsExactUnitary2Design μ)
    (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I) :
    let f : Matrix.unitaryGroup I ℂ → ℝ := fun U => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M
    (∫ U, f U ∂μ) = O.mat.trace.re / (Fintype.card I : ℝ) ∧
    (∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) ≤ 1 / ((Fintype.card I : ℝ) + 1) := by
  have hNonempty : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have h1 : IsExactUnitary1Design μ := exact_two_design_is_one_design μ h2
  obtain ⟨hMeanH, hVarH⟩ := haar_expectation_mean_and_variance_le hDim O hO ρ
  have hMeanEq : (∫ U : Matrix.unitaryGroup I ℂ, inner ℝ O ((CPTPMap.ofUnitary U) ρ).M ∂μ) =
      ∫ U : Matrix.unitaryGroup I ℂ, inner ℝ O ((CPTPMap.ofUnitary U) ρ).M ∂normalizedUnitaryHaar := by
    rw [expectation_trace_eq_oneCopyMoment, expectation_trace_eq_oneCopyMoment, h1]
  have hSqEq : (∫ U : Matrix.unitaryGroup I ℂ, (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M) ^ 2 ∂μ) =
      ∫ U : Matrix.unitaryGroup I ℂ, (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M) ^ 2 ∂normalizedUnitaryHaar := by
    rw [second_moment_trace_eq_twoCopyMoment, second_moment_trace_eq_twoCopyMoment, h2]
  refine ⟨hMeanEq.trans hMeanH, ?_⟩
  rw [variance_eq_second_sub_sq μ O ρ, hSqEq, hMeanEq,
    ← variance_eq_second_sub_sq normalizedUnitaryHaar O ρ]
  exact hVarH

/-! ### Lemma 8: Variance over additive approximate unitary 2-designs (Eqs. (101)–(106)) -/

/-- Lemma 8 (Eqs. (101)–(106)): for any additive `δ`-approximate unitary
2-design `ν` on `U(I)` (`|I| ≥ 2`, `δ ≥ 0`), `|E_ν[f] - E_{μ_H}[f]| ≤ δ` and
`Var_ν(tr(O UρU†)) ≤ 1 / (|I| + 1) + 3δ`. -/
theorem approx_two_design_expectation_variance_le (hDim : 1 < Fintype.card I)
    (ν : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure ν]
    (δ : ℝ) (hδ : 0 ≤ δ) (hApprox : IsApproxUnitary2Design ν δ)
    (O : HermitianMat I ℂ) (hO : ‖O.mat‖ ≤ 1) (ρ : MState I) :
    let f : Matrix.unitaryGroup I ℂ → ℝ := fun U => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M
    |(∫ U, f U ∂ν) - O.mat.trace.re / (Fintype.card I : ℝ)| ≤ δ ∧
    (∫ U, (f U - ∫ V, f V ∂ν) ^ 2 ∂ν) ≤ 1 / ((Fintype.card I : ℝ) + 1) + 3 * δ := by
  intro f
  obtain ⟨hMeanH, hVarH⟩ := haar_expectation_mean_and_variance_le hDim O hO ρ
  have hOO : ‖O.mat ⊗ₖ O.mat‖ ≤ 1 := hermitian_kronecker_opNorm_le_one O O hO hO
  have hO1 : ‖O.mat ⊗ₖ (1 : Matrix I I ℂ)‖ ≤ 1 := by
    have hOneNorm : ‖(1 : HermitianMat I ℂ).mat‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    exact hermitian_kronecker_opNorm_le_one O (1 : HermitianMat I ℂ) hO hOneNorm
  have hTN : (ρ.M.mat ⊗ₖ ρ.M.mat).traceNorm ≤ 1 := (mstate_kronecker_traceNorm_eq_one ρ).le
  -- Eq. (103): difference of second moments ≤ δ
  have hDiff2 : |(∫ U, (f U) ^ 2 ∂ν) - (∫ U, (f U) ^ 2 ∂normalizedUnitaryHaar)| ≤ δ := by
    rw [second_moment_trace_eq_twoCopyMoment ν O ρ,
      second_moment_trace_eq_twoCopyMoment normalizedUnitaryHaar O ρ]
    have hSub :
        ((O.mat ⊗ₖ O.mat) * twoCopyMomentMap ν (ρ.M.mat ⊗ₖ ρ.M.mat)).trace.re -
          ((O.mat ⊗ₖ O.mat) * twoCopyMomentMap normalizedUnitaryHaar (ρ.M.mat ⊗ₖ ρ.M.mat)).trace.re =
        ((O.mat ⊗ₖ O.mat) * (twoCopyMomentMap ν (ρ.M.mat ⊗ₖ ρ.M.mat) -
          twoCopyMomentMap normalizedUnitaryHaar (ρ.M.mat ⊗ₖ ρ.M.mat))).trace.re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hSub]
    exact abs_trace_obs_diff_le_diamondNorm (twoCopyMomentMap ν)
      (twoCopyMomentMap normalizedUnitaryHaar) δ hδ hApprox (O.mat ⊗ₖ O.mat) hOO
      (ρ.M.mat ⊗ₖ ρ.M.mat) hTN
  -- Eq. (105)-(106): difference of first moments ≤ δ
  have hDiff1 : |(∫ U, f U ∂ν) - (∫ U, f U ∂normalizedUnitaryHaar)| ≤ δ := by
    rw [first_moment_trace_eq_twoCopyMoment ν O ρ,
      first_moment_trace_eq_twoCopyMoment normalizedUnitaryHaar O ρ]
    have hSub :
        ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) * twoCopyMomentMap ν (ρ.M.mat ⊗ₖ ρ.M.mat)).trace.re -
          ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) *
            twoCopyMomentMap normalizedUnitaryHaar (ρ.M.mat ⊗ₖ ρ.M.mat)).trace.re =
        ((O.mat ⊗ₖ (1 : Matrix I I ℂ)) * (twoCopyMomentMap ν (ρ.M.mat ⊗ₖ ρ.M.mat) -
          twoCopyMomentMap normalizedUnitaryHaar (ρ.M.mat ⊗ₖ ρ.M.mat))).trace.re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    rw [hSub]
    exact abs_trace_obs_diff_le_diamondNorm (twoCopyMomentMap ν)
      (twoCopyMomentMap normalizedUnitaryHaar) δ hδ hApprox (O.mat ⊗ₖ (1 : Matrix I I ℂ)) hO1
      (ρ.M.mat ⊗ₖ ρ.M.mat) hTN
  refine ⟨by rwa [← hMeanH], ?_⟩
  have hMeanLe (μ' : Measure (Matrix.unitaryGroup I ℂ)) [IsProbabilityMeasure μ'] :
      |∫ U, f U ∂μ'| ≤ 1 := by
    let : CompactSpace (Matrix.unitaryGroup I ℂ) :=
      isCompact_iff_compactSpace.mp complex_unitary_isCompact
    have hInt : Integrable f μ' :=
      (continuous_expectation_obs O ρ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc
      |∫ U, f U ∂μ'| ≤ ∫ U, |f U| ∂μ' := abs_integral_le_integral_abs
      _ ≤ ∫ _U : Matrix.unitaryGroup I ℂ, (1 : ℝ) ∂μ' :=
        integral_mono hInt.abs (integrable_const 1) fun U =>
          hermitian_expectation_abs_le_one O ((CPTPMap.ofUnitary U) ρ) hO
      _ = 1 := by simp [probReal_univ]
  have hSqMeanDiff : |(∫ U, f U ∂ν) ^ 2 - (∫ U, f U ∂normalizedUnitaryHaar) ^ 2| ≤ 2 * δ := by
    have hFac : (∫ U, f U ∂ν) ^ 2 - (∫ U, f U ∂normalizedUnitaryHaar) ^ 2 =
        ((∫ U, f U ∂ν) + (∫ U, f U ∂normalizedUnitaryHaar)) *
          ((∫ U, f U ∂ν) - (∫ U, f U ∂normalizedUnitaryHaar)) := by ring
    rw [hFac, abs_mul]
    have hSumLe : |(∫ U, f U ∂ν) + (∫ U, f U ∂normalizedUnitaryHaar)| ≤ 2 := by
      calc
        |(∫ U, f U ∂ν) + (∫ U, f U ∂normalizedUnitaryHaar)|
            ≤ |∫ U, f U ∂ν| + |∫ U, f U ∂normalizedUnitaryHaar| := abs_add_le _ _
        _ ≤ 1 + 1 := add_le_add (hMeanLe ν) (hMeanLe normalizedUnitaryHaar)
        _ = 2 := by norm_num
    exact mul_le_mul hSumLe hDiff1 (abs_nonneg _) (by norm_num)
  rw [variance_eq_second_sub_sq ν O ρ]
  rw [variance_eq_second_sub_sq normalizedUnitaryHaar O ρ] at hVarH
  have h1 := (abs_le.mp hDiff2).2
  have h2 := (abs_le.mp hSqMeanDiff).1
  linarith

end Designs

/-! ### Chebyshev concentration and Theorems 2–3 (Eqs. (58)–(59), (100), (107)) -/

section Theorems2And3

private theorem chebyshev_tail_gt {n : ℕ}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)] [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    (μ : Measure (Matrix.unitaryGroup (Reg n) ℂ)) [IsProbabilityMeasure μ]
    (O : HermitianMat (Reg n) ℂ) (ρ : MState (Reg n)) (t : ℝ) (ht : 0 < t) :
    let f : Matrix.unitaryGroup (Reg n) ℂ → ℝ := fun U => inner ℝ O ((CPTPMap.ofUnitary U) ρ).M
    μ.real {U | t < |f U - ∫ V, f V ∂μ|} ≤
      (∫ U, (f U - ∫ V, f V ∂μ) ^ 2 ∂μ) / t ^ 2 := by
  let : CompactSpace (Matrix.unitaryGroup (Reg n) ℂ) :=
    isCompact_iff_compactSpace.mp complex_unitary_isCompact
  intro f
  set m := ∫ V, f V ∂μ
  let s : Set (Matrix.unitaryGroup (Reg n) ℂ) := {U | t < |f U - m|}
  have hs : MeasurableSet s :=
    measurableSet_Ioi.preimage ((continuous_expectation_obs O ρ).sub continuous_const).abs.measurable
  have hInt : Integrable (fun U => (f U - m) ^ 2) μ :=
    (((continuous_expectation_obs O ρ).sub continuous_const).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hConst : IntegrableOn (fun _ : Matrix.unitaryGroup (Reg n) ℂ => t ^ 2) s μ :=
    integrableOn_const (measure_ne_top μ s)
  have hBound : μ.real s * t ^ 2 ≤ ∫ U, (f U - m) ^ 2 ∂μ := calc
    μ.real s * t ^ 2 = ∫ _ in s, t ^ 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ U in s, (f U - m) ^ 2 ∂μ := by
      refine setIntegral_mono_on hConst hInt.integrableOn hs fun U hU => ?_
      have hsq : t ^ 2 ≤ |f U - m| ^ 2 := pow_le_pow_left₀ ht.le (le_of_lt hU) 2
      simpa only [sq_abs] using hsq
    _ ≤ ∫ U, (f U - m) ^ 2 ∂μ :=
      setIntegral_le_integral hInt (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos ht)).2 hBound

private theorem depolarizing_expectation_eq {n : ℕ}
    (O : HermitianMat (Reg n) ℂ) (ρ : MState (Reg n)) :
    inner ℝ O ((depolarizingChannel n) ρ).M = O.mat.trace.re / (2 : ℝ) ^ n := by
  rw [depolarizingChannel, CPTPMap.replacement_apply, HermitianMat.inner_eq_re_trace]
  change (O.mat * (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ))).trace.re = _
  have hCast : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((1 / (2 : ℝ) ^ n : ℝ) : ℂ)) := by
    push_cast; simp [one_div]
  rw [hCast, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem reg_card_gt_one_of_gap {n : ℕ} {ε τ : ℝ}
    (hτ : 0 < τ) (hε : τ ≤ ε) (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n) :
    1 < Fintype.card (Reg n) := by
  have hPos : (0 : ℝ) < 1 - 1 / (2 : ℝ) ^ n := by linarith
  have hPow : (1 : ℝ) < (2 : ℝ) ^ n := by
    have h1 : 1 / (2 : ℝ) ^ n < 1 := by linarith
    rwa [div_lt_one (by positivity)] at h1
  have hNat : 1 < 2 ^ n := by exact_mod_cast hPow
  simpa [Reg] using hNat

/-- Theorem 2 (Lower bound for learning exact unitary 2-designs, Eq. (58), p. 16):
under `0 < τ ≤ ε`, `ε + 2τ < 1 - 1/2ⁿ`, for any exact unitary 2-design `μ` over
`n` qubits, any `q`-query adaptive learner of tolerance `τ` succeeding with
probability `α` over its seed and `β` over `U ∼ μ` satisfies
`q + 1 ≥ (2α - 1) β τ² (2ⁿ + 1)`. -/
theorem exact_two_design_learning_lower_bound {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [MeasurableSpace S]
    (μ : Measure (Matrix.unitaryGroup (Reg n) ℂ)) [IsProbabilityMeasure μ]
    (hDesign : IsExactUnitary2Design μ)
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β : ℝ) (hτ : 0 < τ) (hτε : τ ≤ ε) (hβ : 0 ≤ β)
    (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (learner : AdaptiveUnitaryLearner n q S)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ)
    (C' : Set (Matrix.unitaryGroup (Reg n) ℂ)) (hC'Meas : MeasurableSet C')
    (hC'Prob : β ≤ μ.real C')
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
    (2 * α - 1) * β * τ ^ 2 * ((2 : ℝ) ^ n + 1) ≤ (q : ℝ) + 1 := by
  have hDim : 1 < Fintype.card (Reg n) := reg_card_gt_one_of_gap hτ hτε hGap
  have hCard : (Fintype.card (Reg n) : ℝ) = (2 : ℝ) ^ n := by simp [Reg]
  let B : ℝ := 1 / (τ ^ 2 * ((2 : ℝ) ^ n + 1))
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hTail : ∀ (ρ : MState (Reg n)) (O : HermitianMat (Reg n) ℂ), ‖O.mat‖ ≤ 1 →
      μ.real {U | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
        inner ℝ O ((depolarizingChannel n) ρ).M|} ≤ B := by
    intro ρ O hO
    obtain ⟨hMean, hVar⟩ := exact_two_design_expectation_variance_le hDim μ hDesign O hO ρ
    have hDep : inner ℝ O ((depolarizingChannel n) ρ).M =
        ∫ V, inner ℝ O ((CPTPMap.ofUnitary V) ρ).M ∂μ := by
      rw [depolarizing_expectation_eq, hMean, hCard]
    rw [hDep]
    calc
      μ.real {U | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
            ∫ V, inner ℝ O ((CPTPMap.ofUnitary V) ρ).M ∂μ|}
          ≤ (∫ U, (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
              ∫ V, inner ℝ O ((CPTPMap.ofUnitary V) ρ).M ∂μ) ^ 2 ∂μ) / τ ^ 2 :=
            chebyshev_tail_gt μ O ρ τ hτ
      _ ≤ (1 / ((2 : ℝ) ^ n + 1)) / τ ^ 2 := by
            rw [hCard] at hVar
            exact div_le_div_of_nonneg_right hVar (sq_nonneg τ)
      _ = B := by dsimp [B]; rw [div_div, mul_comm]
  have hL6 := average_case_unitary_learning_lower_bound μ seedMeasure ε τ α β B
    (hτ.le.trans hτε) hτ.le hβ hB hGap learner hTolerance C' hC'Meas hC'Prob hLearn hDistMeas hTail
  have hDenPos : 0 < τ ^ 2 * ((2 : ℝ) ^ n + 1) := by positivity
  calc
    (2 * α - 1) * β * τ ^ 2 * ((2 : ℝ) ^ n + 1)
        = (2 * α - 1) * β * (τ ^ 2 * ((2 : ℝ) ^ n + 1)) := by ring
    _ ≤ (((q : ℝ) + 1) * B) * (τ ^ 2 * ((2 : ℝ) ^ n + 1)) :=
        mul_le_mul_of_nonneg_right hL6 hDenPos.le
    _ = (q : ℝ) + 1 := by
        dsimp [B]
        field_simp [hDenPos.ne']

/-- Theorem 3 (Lower bound for learning additive approximate unitary 2-designs,
Eq. (59), p. 17): for an exact unitary 1-design and additive `δ`-approximate
unitary 2-design `ν` (`δ ≥ 0`), any `q`-query adaptive learner of tolerance `τ`
satisfies both the exact bound
`(2α - 1) β τ² / (1 / (2ⁿ + 1) + 3δ) ≤ q + 1`
and, for `δ > 0`, the explicit `Ω(min{2ⁿ, 1/δ})` bound
`(1/4) (2α - 1) β τ² min(2ⁿ, 1/δ) ≤ q + 1`. -/
theorem approx_two_design_learning_lower_bound {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [MeasurableSpace S]
    (ν : Measure (Matrix.unitaryGroup (Reg n) ℂ)) [IsProbabilityMeasure ν]
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hDesign1 : IsExactUnitary1Design ν) (hDesign2 : IsApproxUnitary2Design ν δ)
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β : ℝ) (hτ : 0 < τ) (hτε : τ ≤ ε) (hβ : 0 ≤ β)
    (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (learner : AdaptiveUnitaryLearner n q S)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ)
    (C' : Set (Matrix.unitaryGroup (Reg n) ℂ)) (hC'Meas : MeasurableSet C')
    (hC'Prob : β ≤ ν.real C')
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
    (2 * α - 1) * β * τ ^ 2 / (1 / ((2 : ℝ) ^ n + 1) + 3 * δ) ≤ (q : ℝ) + 1 ∧
    (0 < δ → (1 / 4 : ℝ) * (2 * α - 1) * β * τ ^ 2 * min ((2 : ℝ) ^ n) (1 / δ) ≤
      (q : ℝ) + 1) := by
  have hDim : 1 < Fintype.card (Reg n) := reg_card_gt_one_of_gap hτ hτε hGap
  have hCard : (Fintype.card (Reg n) : ℝ) = (2 : ℝ) ^ n := by simp [Reg]
  let V : ℝ := 1 / ((2 : ℝ) ^ n + 1) + 3 * δ
  have hVPos : 0 < V := by dsimp [V]; positivity
  let B : ℝ := V / τ ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hTail : ∀ (ρ : MState (Reg n)) (O : HermitianMat (Reg n) ℂ), ‖O.mat‖ ≤ 1 →
      ν.real {U | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
        inner ℝ O ((depolarizingChannel n) ρ).M|} ≤ B := by
    intro ρ O hO
    have hMeanEq : (∫ U, inner ℝ O ((CPTPMap.ofUnitary U) ρ).M ∂ν) =
        inner ℝ O ((depolarizingChannel n) ρ).M := by
      rw [expectation_trace_eq_oneCopyMoment, hDesign1, ← expectation_trace_eq_oneCopyMoment,
        (haar_expectation_mean_and_variance_le hDim O hO ρ).1, hCard, depolarizing_expectation_eq]
    have hVar := (approx_two_design_expectation_variance_le hDim ν δ hδ hDesign2 O hO ρ).2
    rw [hCard] at hVar
    rw [← hMeanEq]
    exact (chebyshev_tail_gt ν O ρ τ hτ).trans (div_le_div_of_nonneg_right hVar (sq_nonneg τ))
  have hL6 := average_case_unitary_learning_lower_bound ν seedMeasure ε τ α β B
    (hτ.le.trans hτε) hτ.le hβ hB hGap learner hTolerance C' hC'Meas hC'Prob hLearn hDistMeas hTail
  have hExact : (2 * α - 1) * β * τ ^ 2 / V ≤ (q : ℝ) + 1 := by
    have hMul := mul_le_mul_of_nonneg_right hL6 (div_nonneg (sq_nonneg τ) hVPos.le)
    calc
      (2 * α - 1) * β * τ ^ 2 / V = (2 * α - 1) * β * (τ ^ 2 / V) := by ring
      _ ≤ (((q : ℝ) + 1) * B) * (τ ^ 2 / V) := hMul
      _ = (q : ℝ) + 1 := by
          dsimp [B]
          field_simp [hVPos.ne', hτ.ne']
  refine ⟨hExact, fun hδPos => ?_⟩
  by_cases hαNeg : 2 * α - 1 ≤ 0
  · have hMinPos : 0 ≤ min ((2 : ℝ) ^ n) (1 / δ) := le_min (by positivity) (by positivity)
    have hNonpos : (1 / 4 : ℝ) * (2 * α - 1) * β * τ ^ 2 * min ((2 : ℝ) ^ n) (1 / δ) ≤ 0 := by
      have h1 : (2 * α - 1) * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hαNeg hβ
      have h2 : (1 / 4 : ℝ) * (2 * α - 1) * β * τ ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg τ]
      exact mul_nonpos_of_nonpos_of_nonneg h2 hMinPos
    exact hNonpos.trans (by positivity)
  push Not at hαNeg
  have hVLe : V ≤ 4 / min ((2 : ℝ) ^ n) (1 / δ) := by
    have hMinPos : 0 < min ((2 : ℝ) ^ n) (1 / δ) := lt_min (by positivity) (by positivity)
    have h1 : 1 / ((2 : ℝ) ^ n + 1) ≤ 1 / min ((2 : ℝ) ^ n) (1 / δ) :=
      one_div_le_one_div_of_le hMinPos ((min_le_left _ _).trans (by linarith))
    have h2 : δ ≤ 1 / min ((2 : ℝ) ^ n) (1 / δ) := by
      have hInv : δ = 1 / (1 / δ) := by field_simp [hδPos.ne']
      conv_lhs => rw [hInv]
      exact one_div_le_one_div_of_le hMinPos (min_le_right _ _)
    have hFour : 4 / min ((2 : ℝ) ^ n) (1 / δ) =
        1 / min ((2 : ℝ) ^ n) (1 / δ) + 3 * (1 / min ((2 : ℝ) ^ n) (1 / δ)) := by ring
    dsimp [V]
    linarith
  have hFactor : (1 / 4 : ℝ) * min ((2 : ℝ) ^ n) (1 / δ) ≤ 1 / V := by
    have hMinPos : 0 < min ((2 : ℝ) ^ n) (1 / δ) := lt_min (by positivity) (by positivity)
    rw [le_div_iff₀ hVPos]
    have hProd := mul_le_mul_of_nonneg_left hVLe (by positivity : 0 ≤ (1 / 4 : ℝ) * min ((2 : ℝ) ^ n) (1 / δ))
    calc
      (1 / 4 : ℝ) * min ((2 : ℝ) ^ n) (1 / δ) * V
          ≤ (1 / 4 : ℝ) * min ((2 : ℝ) ^ n) (1 / δ) * (4 / min ((2 : ℝ) ^ n) (1 / δ)) := hProd
      _ = 1 := by field_simp [hMinPos.ne']
  have hCoeffNonneg : 0 ≤ (2 * α - 1) * β * τ ^ 2 := by positivity
  calc
    (1 / 4 : ℝ) * (2 * α - 1) * β * τ ^ 2 * min ((2 : ℝ) ^ n) (1 / δ)
        = ((2 * α - 1) * β * τ ^ 2) * ((1 / 4 : ℝ) * min ((2 : ℝ) ^ n) (1 / δ)) := by ring
    _ ≤ ((2 * α - 1) * β * τ ^ 2) * (1 / V) := mul_le_mul_of_nonneg_left hFactor hCoeffNonneg
    _ = (2 * α - 1) * β * τ ^ 2 / V := by ring
    _ ≤ (q : ℝ) + 1 := hExact

/-- Remark 3 (p. 17): lifting the exact 1-design assumption of Theorem 3 to an
additive `δ'`-approximate 1-design (`0 ≤ δ' < τ`) preserves the same variance
bound with tolerance reduced from `τ` to `τ - δ'`. -/
theorem approx_one_and_two_design_learning_lower_bound {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [BorelSpace (Matrix.unitaryGroup (Reg n) ℂ)]
    [MeasurableSpace S]
    (ν : Measure (Matrix.unitaryGroup (Reg n) ℂ)) [IsProbabilityMeasure ν]
    (δ δ' : ℝ) (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    (hDesign1 : IsApproxUnitary1Design ν δ') (hDesign2 : IsApproxUnitary2Design ν δ)
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β : ℝ) (hτ : 0 < τ) (hShift : δ' < τ) (hτε : τ ≤ ε) (hβ : 0 ≤ β)
    (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (learner : AdaptiveUnitaryLearner n q S)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ)
    (C' : Set (Matrix.unitaryGroup (Reg n) ℂ)) (hC'Meas : MeasurableSet C')
    (hC'Prob : β ≤ ν.real C')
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
    (2 * α - 1) * β * (τ - δ') ^ 2 / (1 / ((2 : ℝ) ^ n + 1) + 3 * δ) ≤ (q : ℝ) + 1 := by
  have hDim : 1 < Fintype.card (Reg n) := reg_card_gt_one_of_gap hτ hτε hGap
  have hCard : (Fintype.card (Reg n) : ℝ) = (2 : ℝ) ^ n := by simp [Reg]
  let V : ℝ := 1 / ((2 : ℝ) ^ n + 1) + 3 * δ
  have hVPos : 0 < V := by dsimp [V]; positivity
  have hShiftPos : 0 < τ - δ' := sub_pos.mpr hShift
  let B : ℝ := V / (τ - δ') ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hTail : ∀ (ρ : MState (Reg n)) (O : HermitianMat (Reg n) ℂ), ‖O.mat‖ ≤ 1 →
      ν.real {U | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
        inner ℝ O ((depolarizingChannel n) ρ).M|} ≤ B := by
    intro ρ O hO
    have hMeanDiff :
        |(∫ U : Matrix.unitaryGroup (Reg n) ℂ, inner ℝ O ((CPTPMap.ofUnitary U) ρ).M ∂ν) -
          inner ℝ O ((depolarizingChannel n) ρ).M| ≤ δ' := by
      have hDep : inner ℝ O ((depolarizingChannel n) ρ).M =
          ∫ U : Matrix.unitaryGroup (Reg n) ℂ,
            inner ℝ O ((CPTPMap.ofUnitary U) ρ).M ∂normalizedUnitaryHaar := by
        rw [(haar_expectation_mean_and_variance_le hDim O hO ρ).1, hCard, depolarizing_expectation_eq]
      rw [hDep, expectation_trace_eq_oneCopyMoment ν O ρ,
        expectation_trace_eq_oneCopyMoment normalizedUnitaryHaar O ρ]
      have hSub :
          (O.mat * oneCopyMomentMap ν ρ.M.mat).trace.re -
            (O.mat * oneCopyMomentMap normalizedUnitaryHaar ρ.M.mat).trace.re =
          (O.mat * (oneCopyMomentMap ν ρ.M.mat -
            oneCopyMomentMap normalizedUnitaryHaar ρ.M.mat)).trace.re := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      rw [hSub]
      exact abs_trace_obs_diff_le_diamondNorm (oneCopyMomentMap ν)
        (oneCopyMomentMap normalizedUnitaryHaar) δ' hδ' hDesign1 O.mat hO ρ.M.mat
        (mstate_traceNorm_eq_one ρ).le
    have hSubSet :
        {U : Matrix.unitaryGroup (Reg n) ℂ | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
          inner ℝ O ((depolarizingChannel n) ρ).M|} ⊆
        {U : Matrix.unitaryGroup (Reg n) ℂ | τ - δ' < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
          ∫ V : Matrix.unitaryGroup (Reg n) ℂ, inner ℝ O ((CPTPMap.ofUnitary V) ρ).M ∂ν|} := by
      intro U hU
      change τ < _ at hU
      change τ - δ' < _
      have hTri := abs_sub_le (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M)
        (∫ V : Matrix.unitaryGroup (Reg n) ℂ, inner ℝ O ((CPTPMap.ofUnitary V) ρ).M ∂ν)
        (inner ℝ O ((depolarizingChannel n) ρ).M)
      linarith
    have hVar := (approx_two_design_expectation_variance_le hDim ν δ hδ hDesign2 O hO ρ).2
    rw [hCard] at hVar
    calc
      ν.real {U | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
            inner ℝ O ((depolarizingChannel n) ρ).M|}
          ≤ ν.real {U | τ - δ' < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
              ∫ V, inner ℝ O ((CPTPMap.ofUnitary V) ρ).M ∂ν|} :=
            measureReal_mono hSubSet (measure_ne_top ν _)
      _ ≤ (∫ U, (inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
              ∫ V, inner ℝ O ((CPTPMap.ofUnitary V) ρ).M ∂ν) ^ 2 ∂ν) / (τ - δ') ^ 2 :=
            chebyshev_tail_gt ν O ρ (τ - δ') hShiftPos
      _ ≤ B := div_le_div_of_nonneg_right hVar (sq_nonneg _)
  have hL6 := average_case_unitary_learning_lower_bound ν seedMeasure ε τ α β B
    (hτ.le.trans hτε) hτ.le hβ hB hGap learner hTolerance C' hC'Meas hC'Prob hLearn hDistMeas hTail
  have hMul := mul_le_mul_of_nonneg_right hL6 (div_nonneg (sq_nonneg (τ - δ')) hVPos.le)
  calc
    (2 * α - 1) * β * (τ - δ') ^ 2 / V = (2 * α - 1) * β * ((τ - δ') ^ 2 / V) := by ring
    _ ≤ (((q : ℝ) + 1) * B) * ((τ - δ') ^ 2 / V) := hMul
    _ = (q : ℝ) + 1 := by
        dsimp [B]
        field_simp [hVPos.ne', hShiftPos.ne']

end Theorems2And3

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
