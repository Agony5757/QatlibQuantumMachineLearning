module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.AdaptiveQueries
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import Mathlib.MeasureTheory.Measure.Prod

/-! Diamond distance, pure-state trace-distance bound Eq. (9), many-vs-one
distinguishing lower bound (Lemma 4), unitary-learning reduction (Lemma 5),
and average-case unitary-learning lower bound (Lemma 6). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath (Reg)
open scoped ENNReal RealInnerProductSpace Matrix.Norms.L2Operator ComplexOrder

/-! ### Diamond norm, diamond distance, and trace-distance bounds (Definitions 6–7) -/

/-- Amplification `(T ⊗ id_r)(X)` of a linear superoperator on finite matrices. -/
def tensorIdentity {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (r : ℕ)
    (X : Matrix (I × Fin r) (I × Fin r) ℂ) :
    Matrix (I × Fin r) (I × Fin r) ℂ :=
  fun p q => T (fun i j => X (i, p.2) (j, q.2)) p.1 q.1

/-- Diamond norm `‖T‖_⋄ = sup_r sup_{‖X‖₁ ≤ 1} ‖(T ⊗ id_r)(X)‖₁` (Definition 7, Eq. (10)). -/
noncomputable def diamondNorm {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ X : Matrix (I × Fin r) (I × Fin r) ℂ,
    if X.traceNorm ≤ 1 then ENNReal.ofReal (tensorIdentity T r X).traceNorm else 0

/-- Diamond distance `d_⋄(Φ, Ψ) = ½ ‖Φ - Ψ‖_⋄` between two CPTP maps (Eq. (11)). -/
noncomputable def diamondDistance {I : Type*} [Fintype I] [DecidableEq I]
    (Φ Ψ : CPTPMap I I) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * diamondNorm (Φ.toLinearMap - Ψ.toLinearMap)

/-- Relabeling rows and columns by an equivalence preserves the matrix trace norm. -/
theorem traceNorm_reindex_eq {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ≃ B) (X : Matrix A A ℂ) :
    (Matrix.reindex e e X).traceNorm = X.traceNorm := by
  classical
  let u : Matrix B A ℂ := (1 : Matrix A A ℂ).submatrix e.symm id
  have hu : u.Isometry := Matrix.submatrix_one_id_left_isometry e.symm.bijective
  have hConj : u * X * uᴴ = Matrix.reindex e e X := by
    ext a b
    simp [u, Matrix.mul_apply, Matrix.one_apply, Matrix.reindex_apply, ite_mul, apply_ite]
  have hp (a b : A) : (uᴴ * u) a b = if a = b then 1 else 0 := by
    simpa only [Matrix.Isometry, Matrix.one_apply] using congrFun (congrFun hu a) b
  rw [← hConj]
  rw [Matrix.traceNorm_isometry_right (u := u) (by
    ext a b
    by_cases hab : a = b <;> simpa [Matrix.one_apply, hab] using hp a b)]
  rw [Matrix.traceNorm_isometry_left (u := u) (by
    ext a b
    by_cases hab : a = b <;> simpa [Matrix.one_apply, hab] using hp a b)]

/-- Any trace-norm-1 input matrix satisfies `‖T(X)‖₁ ≤ ‖T‖_⋄` (taking trivial ancilla `r = 1`). -/
theorem traceNorm_apply_le_diamondNorm {I : Type*} [Fintype I] [DecidableEq I]
    (T : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (X : Matrix I I ℂ) (hX : X.traceNorm ≤ 1) :
    ENNReal.ofReal (T X).traceNorm ≤ diamondNorm T := by
  let e : I ≃ I × Fin 1 := (Equiv.prodUnique I (Fin 1)).symm
  let X₁ : Matrix (I × Fin 1) (I × Fin 1) ℂ := Matrix.reindex e e X
  have hX₁ : X₁.traceNorm ≤ 1 := by
    rw [traceNorm_reindex_eq]
    exact hX
  have hOut : tensorIdentity T 1 X₁ = Matrix.reindex e e (T X) := by
    ext p q
    have hSlice : (fun i j => X₁ (i, p.2) (j, q.2)) = X := by
      ext i j
      simp [X₁, Matrix.reindex_apply, e]
    change T (fun i j => X₁ (i, p.2) (j, q.2)) p.1 q.1 = T X p.1 q.1
    rw [hSlice]
  have hNorm : (T X).traceNorm = (tensorIdentity T 1 X₁).traceNorm := by
    rw [hOut, traceNorm_reindex_eq]
  rw [hNorm]
  unfold diamondNorm
  exact le_iSup_of_le 1 (le_iSup_of_le X₁ (by simp [hX₁]))

/-- Every physical density state has trace norm equal to one. -/
theorem mstate_traceNorm_eq_one {I : Type*} [Fintype I] [DecidableEq I] (ρ : MState I) :
    ρ.M.mat.traceNorm = 1 := by
  have hPos := HermitianMat.zero_le_iff.mp ρ.nonneg
  have h := congrArg Complex.re hPos.traceNorm_eq_trace
  change ρ.M.mat.traceNorm = ρ.M.trace at h
  exact h.trans ρ.tr

/-- Every physical density state has operator norm at most one. -/
theorem mstate_opNorm_le_one {I : Type*} [Fintype I] [DecidableEq I] (ρ : MState I) :
    ‖ρ.M.mat‖ ≤ 1 := by
  have hHerm := ρ.M.H
  have hPos := HermitianMat.zero_le_iff.mp ρ.nonneg
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hSpec : ∀ i, 0 ≤ hHerm.eigenvalues i ∧ hHerm.eigenvalues i ≤ 1 := by
    intro i
    have hnn := hPos.eigenvalues_nonneg i
    refine ⟨hnn, ?_⟩
    have hSum : ∑ j, hHerm.eigenvalues j = 1 := by
      have hTr : (∑ j, hHerm.eigenvalues j) = ρ.M.mat.trace.re := by
        have h := congrArg Complex.re hHerm.sum_eigenvalues_eq_trace
        simpa using h
      exact hTr.trans ρ.tr
    exact (Finset.single_le_sum (fun j _ => hPos.eigenvalues_nonneg j) (Finset.mem_univ i)).trans_eq
      hSum
  have hNormEq : ‖Matrix.toEuclideanLin ρ.M.mat x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let U := hHerm.eigenvectorUnitary
    let y : EuclideanSpace ℂ I := Matrix.toEuclideanLin (U : Matrix I I ℂ)ᴴ x
    have hUConj : (U : Matrix I I ℂ)ᴴ * (U : Matrix I I ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    have hUConj' : (U : Matrix I I ℂ) * (U : Matrix I I ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    have hNormIso : ∀ (V : Matrix I I ℂ), Vᴴ * V = 1 →
        ∀ v : EuclideanSpace ℂ I, ‖Matrix.toEuclideanLin V v‖ ^ 2 = ‖v‖ ^ 2 := by
      intro V hV v
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hDot : (∑ i, ‖Matrix.toEuclideanLin V v i‖ ^ 2 : ℝ) =
          (star (Matrix.mulVec V v.ofLp) ⬝ᵥ Matrix.mulVec V v.ofLp).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : star (Matrix.mulVec V v.ofLp i) * Matrix.mulVec V v.ofLp i =
            ((‖Matrix.mulVec V v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hm, Complex.ofReal_re]
        rfl
      have hDotV : (∑ i, ‖v i‖ ^ 2 : ℝ) = (star v.ofLp ⬝ᵥ v.ofLp).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hm : star (v.ofLp i) * v.ofLp i = ((‖v.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hm, Complex.ofReal_re]
      rw [hDot, hDotV, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV,
        Matrix.vecMul_one]
    have hNormY : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp only [y]
      exact hNormIso (U : Matrix I I ℂ)ᴴ (by simpa using hUConj') x
    have hApply : Matrix.toEuclideanLin ρ.M.mat x =
        Matrix.toEuclideanLin (U : Matrix I I ℂ)
          (Matrix.toEuclideanLin (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)) y) := by
      ext i
      have hEq : ρ.M.mat =
          (U : Matrix I I ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) *
            (U : Matrix I I ℂ)ᴴ := hHerm.spectral_theorem
      have hMulVec : Matrix.mulVec ρ.M.mat x.ofLp =
          Matrix.mulVec ((U : Matrix I I ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * (U : Matrix I I ℂ)ᴴ) x.ofLp :=
        congrArg (fun M => Matrix.mulVec M x.ofLp) hEq
      change (Matrix.mulVec ρ.M.mat x.ofLp) i = _
      rw [hMulVec]
      simp [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hApply, hNormIso (U : Matrix I I ℂ) hUConj, EuclideanSpace.norm_sq_eq, ← hNormY,
      EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    change ‖Matrix.mulVec (Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues)) y.ofLp i‖ ^ 2 ≤
      ‖y i‖ ^ 2
    rw [Matrix.mulVec_diagonal, Function.comp_apply]
    change ‖((hHerm.eigenvalues i : ℝ) : ℂ) * y.ofLp i‖ ^ 2 ≤ ‖y.ofLp i‖ ^ 2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hSpec i).1, mul_pow]
    have hSq : (hHerm.eigenvalues i) ^ 2 ≤ 1 := by
      nlinarith [(hSpec i).1, (hSpec i).2]
    nlinarith [sq_nonneg ‖y.ofLp i‖]
  change ‖Matrix.toEuclideanLin ρ.M.mat x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (Matrix.toEuclideanLin ρ.M.mat x), norm_nonneg x]

/-- Bound on the output trace distance from the diamond distance (Eqs. (7) and (11)). -/
theorem trace_distance_le_diamondDistance {I : Type*} [Fintype I] [DecidableEq I]
    (Φ Ψ : CPTPMap I I) (ε : ℝ) (hε : 0 ≤ ε)
    (hDiam : diamondDistance Φ Ψ ≤ ENNReal.ofReal ε) (ρ : MState I) :
    (1 / 2 : ℝ) * ((Φ ρ).M.mat - (Ψ ρ).M.mat).traceNorm ≤ ε := by
  have hTwo : ENNReal.ofReal (2 * ε) = 2 * ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hDiam2 : diamondNorm (Φ.toLinearMap - Ψ.toLinearMap) ≤ ENNReal.ofReal (2 * ε) := by
    have hHalf : (2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) = 1 := by
      rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    calc
      diamondNorm (Φ.toLinearMap - Ψ.toLinearMap)
          = (2 : ℝ≥0∞) * diamondDistance Φ Ψ := by
            unfold diamondDistance
            rw [← mul_assoc, hHalf, one_mul]
      _ ≤ 2 * ENNReal.ofReal ε := mul_le_mul_right hDiam 2
      _ = ENNReal.ofReal (2 * ε) := hTwo.symm
  have hApply := (traceNorm_apply_le_diamondNorm (Φ.toLinearMap - Ψ.toLinearMap) ρ.M.mat
    (by rw [mstate_traceNorm_eq_one])).trans hDiam2
  have hReal : ((Φ ρ).M.mat - (Ψ ρ).M.mat).traceNorm ≤ 2 * ε :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hApply
  linarith

/-- Bound on observable expectations from an additive diamond-norm bound between
two linear superoperators (used in Lemma 8, Eqs. (103) and (105)). -/
theorem abs_trace_obs_diff_le_diamondNorm {I : Type*} [Fintype I] [DecidableEq I]
    (T₁ T₂ : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hDiam : diamondNorm (T₁ - T₂) ≤ ENNReal.ofReal δ)
    (O : Matrix I I ℂ) (hO : ‖O‖ ≤ 1) (X : Matrix I I ℂ) (hX : X.traceNorm ≤ 1) :
    |(O * (T₁ X - T₂ X)).trace.re| ≤ δ := by
  have hApply := (traceNorm_apply_le_diamondNorm (T₁ - T₂) X hX).trans hDiam
  have hTN : (T₁ X - T₂ X).traceNorm ≤ δ :=
    (ENNReal.ofReal_le_ofReal_iff hδ).mp hApply
  calc
    |(O * (T₁ X - T₂ X)).trace.re|
        ≤ ‖(O * (T₁ X - T₂ X)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (O * (T₁ X - T₂ X)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖O‖ * (T₁ X - T₂ X).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * δ := mul_le_mul hO hTN (Matrix.traceNorm_nonneg _) zero_le_one
    _ = δ := one_mul δ

private theorem l2_opNorm_one_le_one {I : Type*} [Fintype I] [DecidableEq I] :
    ‖(1 : Matrix I I ℂ)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  simp

/-- Equation (9): for any rank-one projector `P` (`Pᴴ = P`, `P² = P`, `Tr P = 1`)
and any density state `σ`, `1 - Tr(P σ) ≤ ½ ‖P - σ‖₁`. -/
theorem one_sub_pure_fidelity_le_trace_distance {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (hHerm : P.IsHermitian) (hIdem : P * P = P) (hTr : P.trace = 1)
    (σ : MState I) :
    1 - (P * σ.M.mat).trace.re ≤ (1 / 2 : ℝ) * (P - σ.M.mat).traceNorm := by
  let R : Matrix I I ℂ := (2 : ℂ) • P - 1
  have hRUnit : Rᴴ * R = 1 := by
    have hRH : Rᴴ = (2 : ℂ) • P - 1 := by
      dsimp only [R]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hHerm.eq]
      simp
    rw [hRH]
    dsimp only [R]
    calc
      ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1)
          = (2 : ℂ) • P * ((2 : ℂ) • P) - (2 : ℂ) • P * 1 - (1 * ((2 : ℂ) • P) - 1 * 1) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = (4 : ℂ) • (P * P) - (2 : ℂ) • P - ((2 : ℂ) • P - 1) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one, Matrix.one_mul]
            norm_num
      _ = 1 := by
            rw [hIdem]
            ext i j
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
  have hRNorm : ‖R‖ ≤ 1 := by
    have hSq : ‖R‖ * ‖R‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hRUnit]
      exact l2_opNorm_one_le_one
    nlinarith [norm_nonneg R]
  have hTrDiff : (P - σ.M.mat).trace.re = 0 := by
    rw [Matrix.trace_sub, Complex.sub_re, hTr, Complex.one_re]
    change 1 - σ.M.trace = 0
    rw [σ.tr, sub_self]
  have hTrEq : (R * (P - σ.M.mat)).trace.re = 2 * (1 - (P * σ.M.mat).trace.re) := by
    have hMul : R * (P - σ.M.mat) = (2 : ℂ) • (P - P * σ.M.mat) - (P - σ.M.mat) := by
      dsimp only [R]
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub, hIdem]
    rw [hMul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub, hTr,
      Complex.sub_re, hTrDiff, sub_zero, smul_eq_mul, Complex.mul_re]
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.sub_re,
      Complex.one_re]
  have hBound : |(R * (P - σ.M.mat)).trace.re| ≤ (P - σ.M.mat).traceNorm := calc
    |(R * (P - σ.M.mat)).trace.re|
        ≤ ‖(R * (P - σ.M.mat)).trace‖ := Complex.abs_re_le_norm _
    _ ≤ (R * (P - σ.M.mat)).traceNorm := Matrix.abs_trace_le_traceNorm _
    _ ≤ ‖R‖ * (P - σ.M.mat).traceNorm := Matrix.traceNorm_mul_le_opNorm_traceNorm _ _
    _ ≤ 1 * (P - σ.M.mat).traceNorm :=
        mul_le_mul_of_nonneg_right hRNorm (Matrix.traceNorm_nonneg _)
    _ = (P - σ.M.mat).traceNorm := one_mul _
  rw [hTrEq] at hBound
  have hLe := (le_abs_self (2 * (1 - (P * σ.M.mat).trace.re))).trans hBound
  linarith

/-- The all-zero computational basis state `|0^n⟩⟨0^n|`. -/
noncomputable def zeroBasisState (n : ℕ) : MState (Reg n) :=
  stateOfMatrix (Matrix.single (fun _ : Fin n => false) (fun _ : Fin n => false) (1 : ℂ))
    (by
      have hEq : Matrix.single (fun _ : Fin n => false) (fun _ : Fin n => false) (1 : ℂ) =
          Matrix.vecMulVec (fun x : Reg n => if x = fun _ => false then (1 : ℂ) else 0)
            (star (fun x : Reg n => if x = fun _ => false then (1 : ℂ) else 0)) := by
        ext x y
        simp only [Matrix.single, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
        by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false <;>
          simp [hx, hy, Ne.symm]
      rw [hEq]
      exact Matrix.PosSemidef.outer_self_conj _)
    (by simp [Matrix.trace_single_eq_same])

private theorem zeroBasisState_idempotent (n : ℕ) :
    (zeroBasisState n).M.mat * (zeroBasisState n).M.mat = (zeroBasisState n).M.mat := by
  change Matrix.single (fun _ : Fin n => false) (fun _ : Fin n => false) (1 : ℂ) *
      Matrix.single (fun _ : Fin n => false) (fun _ : Fin n => false) (1 : ℂ) =
    Matrix.single (fun _ : Fin n => false) (fun _ : Fin n => false) (1 : ℂ)
  simp [Matrix.single_mul_single_same]

/-- Equations (71)–(74): for any unitary channel `U` and channel `Φ` within
diamond distance `ε`, `1 - Tr(Φ(|0⟩⟨0|) U|0⟩⟨0|U†) ≤ ε`. -/
theorem one_sub_unitary_zero_overlap_le_diamond {n : ℕ}
    (U : Matrix.unitaryGroup (Reg n) ℂ) (Φ : CPTPMap (Reg n) (Reg n))
    (ε : ℝ) (hε : 0 ≤ ε)
    (hDiam : diamondDistance (CPTPMap.ofUnitary U) Φ ≤ ENNReal.ofReal ε) :
    1 - inner ℝ (Φ (zeroBasisState n)).M ((CPTPMap.ofUnitary U) (zeroBasisState n)).M ≤ ε := by
  let P : Matrix (Reg n) (Reg n) ℂ := ((CPTPMap.ofUnitary U) (zeroBasisState n)).M.mat
  have hHerm : P.IsHermitian := ((CPTPMap.ofUnitary U) (zeroBasisState n)).M.H
  have hTr : P.trace = 1 := by
    have hRe : P.trace.re = 1 := ((CPTPMap.ofUnitary U) (zeroBasisState n)).tr
    have hReal : P.trace = (P.trace.re : ℂ) := by
      have hst : star P.trace = P.trace := by rw [← Matrix.trace_conjTranspose, hHerm.eq]
      rw [Complex.star_def, Complex.conj_eq_iff_re] at hst
      exact hst.symm
    rw [hReal, hRe, Complex.ofReal_one]
  have hIdem : P * P = P := by
    have hUConj : (U : Matrix (Reg n) (Reg n) ℂ)ᴴ * (U : Matrix (Reg n) (Reg n) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.2
    change ((U : Matrix (Reg n) (Reg n) ℂ) * (zeroBasisState n).M.mat *
        (U : Matrix (Reg n) (Reg n) ℂ)ᴴ) *
      ((U : Matrix (Reg n) (Reg n) ℂ) * (zeroBasisState n).M.mat *
        (U : Matrix (Reg n) (Reg n) ℂ)ᴴ) =
      (U : Matrix (Reg n) (Reg n) ℂ) * (zeroBasisState n).M.mat *
        (U : Matrix (Reg n) (Reg n) ℂ)ᴴ
    calc
      _ = (U : Matrix (Reg n) (Reg n) ℂ) * (zeroBasisState n).M.mat *
            ((U : Matrix (Reg n) (Reg n) ℂ)ᴴ * (U : Matrix (Reg n) (Reg n) ℂ)) *
            (zeroBasisState n).M.mat * (U : Matrix (Reg n) (Reg n) ℂ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Reg n) (Reg n) ℂ) *
            ((zeroBasisState n).M.mat * (zeroBasisState n).M.mat) *
            (U : Matrix (Reg n) (Reg n) ℂ)ᴴ := by
          rw [hUConj, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [zeroBasisState_idempotent]
  have hComm :
      inner ℝ (Φ (zeroBasisState n)).M ((CPTPMap.ofUnitary U) (zeroBasisState n)).M =
        (P * (Φ (zeroBasisState n)).M.mat).trace.re := by
    rw [HermitianMat.inner_eq_re_trace, Matrix.trace_mul_comm]
    rfl
  rw [hComm]
  exact (one_sub_pure_fidelity_le_trace_distance P hHerm hIdem hTr (Φ (zeroBasisState n))).trans
    (trace_distance_le_diamondDistance (CPTPMap.ofUnitary U) Φ ε hε hDiam (zeroBasisState n))

/-! ### Lemma 4: Many-vs-one distinguishing query complexity (Eqs. (61)–(67)) -/

/-- The maximally depolarizing channel `Φ_dep(ρ) = I / 2ⁿ`. -/
noncomputable def depolarizingChannel (n : ℕ) : CPTPMap (Reg n) (Reg n) :=
  CPTPMap.replacement (depolarizingOutput n)

/-- The exact expectation oracle for a fixed channel `Φ`. -/
noncomputable def exactOracle {n : ℕ} (Φ : CPTPMap (Reg n) (Reg n))
    (q : ProcessQuery (Reg n)) : ℝ :=
  inner ℝ q.observable (Φ q.input).M

/-- The admissible oracle for `E` that mimics `Φ`'s exact reply whenever it is
within the query tolerance `τ`, and otherwise replies with `E`'s exact value. -/
noncomputable def mimicOracle {n : ℕ} (Φ E : CPTPMap (Reg n) (Reg n))
    (q : ProcessQuery (Reg n)) : ℝ :=
  if q.accepts E (exactOracle Φ q) then exactOracle Φ q else exactOracle E q

/-- The mimic oracle always returns an admissible reply for `E`. -/
theorem mimicOracle_admissible {n : ℕ} (Φ E : CPTPMap (Reg n) (Reg n))
    (q : ProcessQuery (Reg n)) : q.accepts E (mimicOracle Φ E q) := by
  unfold mimicOracle
  split_ifs with h
  · exact h
  · simp [ProcessQuery.accepts, exactOracle, q.tolerance_nonneg]

/-- Lemma 4 (Many-vs-one distinguishing query complexity, Eqs. (61)–(67)):
any adaptive randomized `q`-query distinguisher of tolerance `τ` that separates
`E ∈ C` from `E = Φ` with probability at least `α` over its internal seed must
satisfy `2α - 1 ≤ q · B` for every uniform upper bound `B` on the single-query
distinguishing probability `Pr_{E ∼ μ}[|tr(O E(ρ)) - tr(O Φ(ρ))| > τ]`. -/
theorem many_vs_one_distinguishing_query_lower_bound {n q : ℕ} {C S : Type*}
    [MeasurableSpace C] [MeasurableSpace S]
    (μ : Measure C) [IsProbabilityMeasure μ]
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (chan : C → CPTPMap (Reg n) (Reg n)) (Φ : CPTPMap (Reg n) (Reg n))
    (τ α B : ℝ) (hB : 0 ≤ B)
    (test : AdaptiveProcessTest n q S)
    (hTolerance : ∀ s i history, (test.query s i history).tolerance = τ)
    (hRefFail : seedMeasure.real {s | test.decide s (test.transcript s (exactOracle Φ)) = true} ≤
      1 - α)
    (hAltOk : ∀ c : C, ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ qry : ProcessQuery (Reg n), qry.accepts (chan c) (oracle qry)) →
      α ≤ seedMeasure.real {s | test.decide s (test.transcript s oracle) = true})
    (hDistMeas : MeasurableSet
      {p : C × S | ∃ i : Fin q,
        let qry := test.query p.2 i fun j =>
          test.transcript p.2 (exactOracle Φ) ⟨j.val, j.isLt.trans i.isLt⟩
        τ < |inner ℝ qry.observable (chan p.1 qry.input).M -
          inner ℝ qry.observable (Φ qry.input).M|})
    (hTail : ∀ (ρ : MState (Reg n)) (O : HermitianMat (Reg n) ℂ), ‖O.mat‖ ≤ 1 →
      μ.real {c | τ < |inner ℝ O (chan c ρ).M - inner ℝ O (Φ ρ).M|} ≤ B) :
    2 * α - 1 ≤ (q : ℝ) * B := by
  let refQuery (s : S) (i : Fin q) : ProcessQuery (Reg n) :=
    test.query s i fun j => test.transcript s (exactOracle Φ) ⟨j.val, j.isLt.trans i.isLt⟩
  let D : Set (C × S) := {p | ∃ i : Fin q,
    τ < |inner ℝ (refQuery p.2 i).observable (chan p.1 (refQuery p.2 i).input).M -
      inner ℝ (refQuery p.2 i).observable (Φ (refQuery p.2 i).input).M|}
  let refFP : Set S := {s | test.decide s (test.transcript s (exactOracle Φ)) = true}
  have hLower (c : C) : ENNReal.ofReal (2 * α - 1) ≤ seedMeasure (Prod.mk c ⁻¹' D) := by
    have hSubset :
        {s | test.decide s (test.transcript s (mimicOracle Φ (chan c))) = true} ⊆
          (Prod.mk c ⁻¹' D) ∪ refFP := by
      intro s hs
      by_cases hD : (c, s) ∈ D
      · exact Or.inl hD
      · right
        have hSame : test.transcript s (mimicOracle Φ (chan c)) =
            test.transcript s (exactOracle Φ) := by
          funext i
          apply transcript_eq_of_agreement
          intro j
          have hNoDist : ¬ (τ < |inner ℝ (refQuery s j).observable
              (chan c (refQuery s j).input).M -
              inner ℝ (refQuery s j).observable (Φ (refQuery s j).input).M|) :=
            fun hlt => hD ⟨j, hlt⟩
          have hAccept : (refQuery s j).accepts (chan c) (exactOracle Φ (refQuery s j)) := by
            unfold ProcessQuery.accepts exactOracle
            rw [abs_sub_comm, hTolerance s j]
            exact le_of_not_gt hNoDist
          exact ite_eq_left hAccept
        change test.decide s (test.transcript s (exactOracle Φ)) = true
        rw [← hSame]
        exact hs
    have hUnion :
        α ≤ seedMeasure.real (Prod.mk c ⁻¹' D) + seedMeasure.real refFP := by
      calc
        α ≤ seedMeasure.real
              {s | test.decide s (test.transcript s (mimicOracle Φ (chan c))) = true} :=
            hAltOk c (mimicOracle Φ (chan c)) (mimicOracle_admissible Φ (chan c))
        _ ≤ seedMeasure.real ((Prod.mk c ⁻¹' D) ∪ refFP) :=
            measureReal_mono hSubset (measure_ne_top seedMeasure _)
        _ ≤ seedMeasure.real (Prod.mk c ⁻¹' D) + seedMeasure.real refFP :=
            measureReal_union_le _ _
    have hReal : 2 * α - 1 ≤ seedMeasure.real (Prod.mk c ⁻¹' D) := by linarith
    calc
      ENNReal.ofReal (2 * α - 1) ≤ ENNReal.ofReal (seedMeasure.real (Prod.mk c ⁻¹' D)) :=
        ENNReal.ofReal_le_ofReal hReal
      _ = seedMeasure (Prod.mk c ⁻¹' D) :=
        ENNReal.ofReal_toReal (measure_ne_top seedMeasure _)
  have hProdLower : ENNReal.ofReal (2 * α - 1) ≤ (μ.prod seedMeasure) D := by
    rw [Measure.prod_apply hDistMeas]
    calc
      ENNReal.ofReal (2 * α - 1) = ∫⁻ _c : C, ENNReal.ofReal (2 * α - 1) ∂μ := by
        simp [measure_univ]
      _ ≤ ∫⁻ c : C, seedMeasure (Prod.mk c ⁻¹' D) ∂μ := lintegral_mono hLower
  have hSliceUpper (s : S) : μ ((fun c => (c, s)) ⁻¹' D) ≤ ENNReal.ofReal ((q : ℝ) * B) := by
    have hEq : (fun c => (c, s)) ⁻¹' D =
        ⋃ i : Fin q, {c | τ < |inner ℝ (refQuery s i).observable
          (chan c (refQuery s i).input).M -
          inner ℝ (refQuery s i).observable (Φ (refQuery s i).input).M|} := by
      ext c
      simp [D]
    rw [hEq]
    calc
      μ (⋃ i : Fin q, {c | τ < |inner ℝ (refQuery s i).observable
            (chan c (refQuery s i).input).M -
            inner ℝ (refQuery s i).observable (Φ (refQuery s i).input).M|})
          ≤ ∑ i : Fin q, μ {c | τ < |inner ℝ (refQuery s i).observable
              (chan c (refQuery s i).input).M -
              inner ℝ (refQuery s i).observable (Φ (refQuery s i).input).M|} :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : Fin q, ENNReal.ofReal B := by
          apply Finset.sum_le_sum
          intro i _
          have hT := hTail (refQuery s i).input (refQuery s i).observable (refQuery s i).norm_le
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal hT
      _ = (q : ℝ≥0∞) * ENNReal.ofReal B := by simp
      _ = ENNReal.ofReal ((q : ℝ) * B) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg q), ENNReal.ofReal_natCast]
  have hProdUpper : (μ.prod seedMeasure) D ≤ ENNReal.ofReal ((q : ℝ) * B) := by
    rw [Measure.prod_apply_symm hDistMeas]
    calc
      ∫⁻ s : S, μ ((fun c => (c, s)) ⁻¹' D) ∂seedMeasure
          ≤ ∫⁻ _s : S, ENNReal.ofReal ((q : ℝ) * B) ∂seedMeasure := lintegral_mono hSliceUpper
      _ = ENNReal.ofReal ((q : ℝ) * B) := by simp [measure_univ]
  have hFinal := hProdLower.trans hProdUpper
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg q) hB)).mp hFinal

/-! ### Lemma 5: Unitary learning reduces to distinguishing from `Φ_dep` (Eqs. (68)–(77)) -/

/-- A fixed-length adaptive unitary learner that makes `q` process statistical
queries and outputs an optional candidate CPTP channel `Φ`. -/
structure AdaptiveUnitaryLearner (n q : ℕ) (S : Type*) where
  query : S → (i : Fin q) → (Fin i.val → ℝ) → ProcessQuery (Reg n)
  output : S → (Fin q → ℝ) → Option (CPTPMap (Reg n) (Reg n))

/-- The transcript of an adaptive unitary learner against a fixed oracle. -/
noncomputable def AdaptiveUnitaryLearner.transcript {n q : ℕ} {S : Type*}
    (learner : AdaptiveUnitaryLearner n q S) (s : S)
    (oracle : ProcessQuery (Reg n) → ℝ) (i : Fin q) : ℝ :=
  oracle (learner.query s i fun j => learner.transcript s oracle ⟨j.val, j.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

/-- Lemma 5 distinguisher: runs the `q`-query learner and appends one final
verification query `(ρ₀ = |0⟩⟨0|, O = Φ(|0⟩⟨0|), τ)`, accepting iff `Φ` is a
valid CPTP channel and the reply satisfies `v ≥ 1 - ε - τ`. -/
noncomputable def AdaptiveUnitaryLearner.toDistinguisher {n q : ℕ} {S : Type*}
    (learner : AdaptiveUnitaryLearner n q S) (ε τ : ℝ) (hτ : 0 ≤ τ) :
    AdaptiveProcessTest n (q + 1) S where
  query s i history :=
    if hi : i.val < q then
      learner.query s ⟨i.val, hi⟩ history
    else
      match learner.output s (fun j : Fin q => history ⟨j.val, by omega⟩) with
      | some Φ =>
          ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩
      | none =>
          ⟨zeroBasisState n, 0, by simp, τ, hτ⟩
  decide s transcript :=
    decide ((learner.output s (fun i : Fin q => transcript i.castSucc)).isSome ∧
      1 - ε - τ ≤ transcript (Fin.last q))

private theorem toDistinguisher_transcript_prefix {n q : ℕ} {S : Type*}
    (learner : AdaptiveUnitaryLearner n q S) (ε τ : ℝ) (hτ : 0 ≤ τ)
    (s : S) (oracle : ProcessQuery (Reg n) → ℝ) (i : Fin q) :
    (learner.toDistinguisher ε τ hτ).transcript s oracle i.castSucc =
      learner.transcript s oracle i := by
  have hHist :
      (fun j : Fin i.val =>
        (learner.toDistinguisher ε τ hτ).transcript s oracle ⟨j.val, j.isLt.trans i.castSucc.isLt⟩) =
      (fun j : Fin i.val => learner.transcript s oracle ⟨j.val, j.isLt.trans i.isLt⟩) := by
    funext j
    exact toDistinguisher_transcript_prefix learner ε τ hτ s oracle ⟨j.val, j.isLt.trans i.isLt⟩
  rw [AdaptiveProcessTest.transcript, AdaptiveUnitaryLearner.transcript]
  change oracle ((if hi : i.val < q then learner.query s ⟨i.val, hi⟩ _ else _)) = _
  rw [dite_eq_left i.isLt]
  exact congrArg (fun h => oracle (learner.query s i h)) hHist
termination_by i.val
decreasing_by exact j.isLt

/-- Lemma 5 (Eqs. (68)–(77)): under `ε + 2τ < 1 - 1/2ⁿ`, the `(q + 1)`-query
distinguisher built from any `q`-query unitary learner:
1. uses uniform query tolerance `τ`;
2. outputs `true` on `CPTPMap.ofUnitary U` whenever the learner outputs a
   channel `Φ` within diamond distance `ε` of `U` (Eqs. (69)–(74));
3. outputs `false` deterministically on `depolarizingChannel n` against every
   admissible oracle (Eqs. (75)–(77)). -/
theorem unitary_learner_distinguisher_correct {n q : ℕ} {S : Type*}
    (learner : AdaptiveUnitaryLearner n q S) (ε τ : ℝ)
    (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hGap : ε + 2 * τ < 1 - 1 / (2 : ℝ) ^ n)
    (hTolerance : ∀ s i history, (learner.query s i history).tolerance = τ) :
    let dist := learner.toDistinguisher ε τ hτ
    (∀ s i history, (dist.query s i history).tolerance = τ) ∧
    (∀ (U : Matrix.unitaryGroup (Reg n) ℂ) (s : S) (oracle : ProcessQuery (Reg n) → ℝ),
      (∀ qry : ProcessQuery (Reg n), qry.accepts (CPTPMap.ofUnitary U) (oracle qry)) →
      (∃ Φ, learner.output s (learner.transcript s oracle) = some Φ ∧
        diamondDistance (CPTPMap.ofUnitary U) Φ ≤ ENNReal.ofReal ε) →
      dist.decide s (dist.transcript s oracle) = true) ∧
    (∀ (s : S) (oracle : ProcessQuery (Reg n) → ℝ),
      (∀ qry : ProcessQuery (Reg n), qry.accepts (depolarizingChannel n) (oracle qry)) →
      dist.decide s (dist.transcript s oracle) = false) := by
  intro dist
  have hPrefix (s : S) (oracle : ProcessQuery (Reg n) → ℝ) :
      (fun j : Fin q => dist.transcript s oracle j.castSucc) = learner.transcript s oracle :=
    funext fun j => toDistinguisher_transcript_prefix learner ε τ hτ s oracle j
  have hLastQuery (s : S) (oracle : ProcessQuery (Reg n) → ℝ) :
      dist.query s (Fin.last q)
          (fun j => dist.transcript s oracle ⟨j.val, j.isLt.trans (Fin.last q).isLt⟩) =
        match learner.output s (learner.transcript s oracle) with
        | some Φ =>
            ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩
        | none =>
            ⟨zeroBasisState n, 0, by simp, τ, hτ⟩ := by
    have hFun :
        (fun j : Fin q => dist.transcript s oracle ⟨j.val, j.isLt.trans (Fin.last q).isLt⟩) =
          learner.transcript s oracle := hPrefix s oracle
    have hStep :
        dist.query s (Fin.last q)
            (fun j => dist.transcript s oracle ⟨j.val, j.isLt.trans (Fin.last q).isLt⟩) =
          match learner.output s (fun j : Fin q =>
              dist.transcript s oracle ⟨j.val, j.isLt.trans (Fin.last q).isLt⟩) with
          | some Φ =>
              ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩
          | none =>
              ⟨zeroBasisState n, 0, by simp, τ, hτ⟩ := by
      have hNeg : ¬ (Fin.last q).val < q := by simp
      exact dite_eq_right hNeg
    rw [hStep, hFun]
  refine ⟨?_, ?_, ?_⟩
  · intro s i history
    dsimp only [dist, AdaptiveUnitaryLearner.toDistinguisher]
    split_ifs with hi
    · exact hTolerance s ⟨i.val, hi⟩ history
    · cases learner.output s (fun j : Fin q => history ⟨j.val, by omega⟩) <;> rfl
  · rintro U s oracle hOracle ⟨Φ, hOut, hDiam⟩
    change decide ((learner.output s (fun i : Fin q => dist.transcript s oracle i.castSucc)).isSome ∧
      1 - ε - τ ≤ dist.transcript s oracle (Fin.last q)) = true
    rw [hPrefix s oracle, hOut, decide_eq_true_eq]
    refine ⟨rfl, ?_⟩
    have hLastVal : dist.transcript s oracle (Fin.last q) =
        oracle ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩ := by
      rw [AdaptiveProcessTest.transcript, hLastQuery s oracle, hOut]
    rw [hLastVal]
    have hAcc := hOracle
      ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩
    unfold ProcessQuery.accepts at hAcc
    have hLower : inner ℝ (Φ (zeroBasisState n)).M ((CPTPMap.ofUnitary U) (zeroBasisState n)).M - τ ≤
        oracle ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩ := by
      linarith [(abs_le.mp hAcc).1]
    have hOverlap := one_sub_unitary_zero_overlap_le_diamond U Φ ε hε hDiam
    linarith
  · intro s oracle hOracle
    change decide ((learner.output s (fun i : Fin q => dist.transcript s oracle i.castSucc)).isSome ∧
      1 - ε - τ ≤ dist.transcript s oracle (Fin.last q)) = false
    rw [hPrefix s oracle, decide_eq_false_iff_not]
    rintro ⟨hSome, hGe⟩
    rcases Option.isSome_iff_exists.mp hSome with ⟨Φ, hOut⟩
    have hLastVal : dist.transcript s oracle (Fin.last q) =
        oracle ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩ := by
      rw [AdaptiveProcessTest.transcript, hLastQuery s oracle, hOut]
    rw [hLastVal] at hGe
    have hAcc := hOracle
      ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩
    unfold ProcessQuery.accepts at hAcc
    have hDepVal :
        inner ℝ (Φ (zeroBasisState n)).M ((depolarizingChannel n) (zeroBasisState n)).M =
          1 / (2 : ℝ) ^ n := by
      rw [depolarizingChannel, CPTPMap.replacement_apply, HermitianMat.inner_eq_re_trace]
      change ((Φ (zeroBasisState n)).M.mat *
          (((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Reg n) (Reg n) ℂ))).trace.re = _
      have hCast : (((2 : ℂ) ^ n)⁻¹ : ℂ) = (((1 / (2 : ℝ) ^ n : ℝ) : ℂ)) := by
        push_cast
        simp [one_div]
      rw [hCast, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      change (1 / (2 : ℝ) ^ n) * (Φ (zeroBasisState n)).M.trace = _
      rw [(Φ (zeroBasisState n)).tr, mul_one]
    have hUpper :
        oracle ⟨zeroBasisState n, (Φ (zeroBasisState n)).M, mstate_opNorm_le_one _, τ, hτ⟩ ≤
          1 / (2 : ℝ) ^ n + τ := by
      have h1 := (abs_le.mp hAcc).2
      dsimp only at h1
      rw [hDepVal] at h1
      linarith
    linarith

/-! ### Lemma 6: Average-case unitary learning lower bound (Eqs. (78)–(81)) -/

/-- Lemma 6 (Average-case lower bound, Eqs. (78)–(81)):
given any probability measure `μ` over `n`-qubit unitaries, parameters
`0 < τ ≤ ε`, `ε + 2τ < 1 - 1/2ⁿ`, and a `q`-query adaptive learner of tolerance
`τ` that succeeds with probability at least `α` over its internal seed on a
measurable set `C'` of measure `μ(C') ≥ β ≥ 0`, every uniform upper bound
`B ≥ 0` on `Pr_{U ∼ μ}[|tr(O UρU†) - tr(O Φ_dep(ρ))| > τ]` satisfies
`(2α - 1)β ≤ (q + 1) · B`. -/
theorem average_case_unitary_learning_lower_bound {n q : ℕ} {S : Type*}
    [MeasurableSpace (Matrix.unitaryGroup (Reg n) ℂ)] [MeasurableSpace S]
    (μ : Measure (Matrix.unitaryGroup (Reg n) ℂ)) [IsProbabilityMeasure μ]
    (seedMeasure : Measure S) [IsProbabilityMeasure seedMeasure]
    (ε τ α β B : ℝ) (hε : 0 ≤ ε) (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hB : 0 ≤ B)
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
        let dist := learner.toDistinguisher ε τ hτ
        let qry := dist.query p.2 i fun j =>
          dist.transcript p.2 (exactOracle (depolarizingChannel n)) ⟨j.val, j.isLt.trans i.isLt⟩
        τ < |inner ℝ qry.observable ((CPTPMap.ofUnitary p.1) qry.input).M -
          inner ℝ qry.observable ((depolarizingChannel n) qry.input).M|})
    (hTail : ∀ (ρ : MState (Reg n)) (O : HermitianMat (Reg n) ℂ), ‖O.mat‖ ≤ 1 →
      μ.real {U | τ < |inner ℝ O ((CPTPMap.ofUnitary U) ρ).M -
        inner ℝ O ((depolarizingChannel n) ρ).M|} ≤ B) :
    (2 * α - 1) * β ≤ ((q : ℝ) + 1) * B := by
  by_cases hβZero : β = 0
  · subst hβZero
    simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1) hB
  have hβPos : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβZero)
  by_cases hαNeg : 2 * α - 1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hαNeg hβ).trans
      (mul_nonneg (by positivity) hB)
  push Not at hαNeg
  have hC'Nonempty : C'.Nonempty := by
    by_contra hEmpty
    rw [Set.not_nonempty_iff_eq_empty] at hEmpty
    rw [hEmpty, measureReal_empty] at hC'Prob
    linarith
  obtain ⟨U₀, hU₀⟩ := hC'Nonempty
  have hαLeOne : α ≤ 1 := by
    have h1 := hLearn U₀ hU₀ (exactOracle (CPTPMap.ofUnitary U₀)) (fun qry => by
      simp [ProcessQuery.accepts, exactOracle, qry.tolerance_nonneg])
    exact h1.trans (by
      calc
        seedMeasure.real _ ≤ seedMeasure.real Set.univ :=
          measureReal_mono (Set.subset_univ _) (measure_ne_top seedMeasure _)
        _ = 1 := probReal_univ)
  let dist := learner.toDistinguisher ε τ hτ
  obtain ⟨hDistTol, hDistYes, hDistNo⟩ :=
    unitary_learner_distinguisher_correct learner ε τ hε hτ hGap hTolerance
  let refQuery (s : S) (i : Fin (q + 1)) : ProcessQuery (Reg n) :=
    dist.query s i fun j =>
      dist.transcript s (exactOracle (depolarizingChannel n)) ⟨j.val, j.isLt.trans i.isLt⟩
  let D : Set (Matrix.unitaryGroup (Reg n) ℂ × S) := {p | ∃ i : Fin (q + 1),
    τ < |inner ℝ (refQuery p.2 i).observable ((CPTPMap.ofUnitary p.1) (refQuery p.2 i).input).M -
      inner ℝ (refQuery p.2 i).observable ((depolarizingChannel n) (refQuery p.2 i).input).M|}
  have hLowerOn (U : Matrix.unitaryGroup (Reg n) ℂ) (hU : U ∈ C') :
      ENNReal.ofReal α ≤ seedMeasure (Prod.mk U ⁻¹' D) := by
    have hSub :
        {s | ∃ Φ, learner.output s (learner.transcript s
              (mimicOracle (depolarizingChannel n) (CPTPMap.ofUnitary U))) = some Φ ∧
          diamondDistance (CPTPMap.ofUnitary U) Φ ≤ ENNReal.ofReal ε} ⊆
          Prod.mk U ⁻¹' D := by
      intro s hs
      by_contra hNotD
      have hYes : dist.decide s (dist.transcript s
            (mimicOracle (depolarizingChannel n) (CPTPMap.ofUnitary U))) = true :=
        hDistYes U s _ (mimicOracle_admissible _ _) hs
      have hSame :
          dist.transcript s (mimicOracle (depolarizingChannel n) (CPTPMap.ofUnitary U)) =
            dist.transcript s (exactOracle (depolarizingChannel n)) := by
        funext i
        apply transcript_eq_of_agreement
        intro j
        have hNoDist : ¬ (τ < |inner ℝ (refQuery s j).observable
            ((CPTPMap.ofUnitary U) (refQuery s j).input).M -
            inner ℝ (refQuery s j).observable
              ((depolarizingChannel n) (refQuery s j).input).M|) :=
          fun hlt => hNotD ⟨j, hlt⟩
        have hAccept : (refQuery s j).accepts (CPTPMap.ofUnitary U)
            (exactOracle (depolarizingChannel n) (refQuery s j)) := by
          unfold ProcessQuery.accepts exactOracle
          rw [abs_sub_comm, hDistTol s j]
          exact le_of_not_gt hNoDist
        exact ite_eq_left hAccept
      have hNo : dist.decide s (dist.transcript s (exactOracle (depolarizingChannel n))) = false :=
        hDistNo s (exactOracle (depolarizingChannel n)) (fun qry => by
          simp [ProcessQuery.accepts, exactOracle, qry.tolerance_nonneg])
      rw [hSame, hNo] at hYes
      cases hYes
    have hReal : α ≤ seedMeasure.real (Prod.mk U ⁻¹' D) :=
      (hLearn U hU _ (mimicOracle_admissible _ _)).trans
        (measureReal_mono hSub (measure_ne_top seedMeasure _))
    calc
      ENNReal.ofReal α ≤ ENNReal.ofReal (seedMeasure.real (Prod.mk U ⁻¹' D)) :=
        ENNReal.ofReal_le_ofReal hReal
      _ = seedMeasure (Prod.mk U ⁻¹' D) := ENNReal.ofReal_toReal (measure_ne_top seedMeasure _)
  have hProdLower : ENNReal.ofReal (α * β) ≤ (μ.prod seedMeasure) D := by
    rw [Measure.prod_apply hDistMeas]
    calc
      ENNReal.ofReal (α * β) = ENNReal.ofReal α * ENNReal.ofReal β :=
        ENNReal.ofReal_mul (by linarith)
      _ ≤ ENNReal.ofReal α * μ C' := by
        apply mul_le_mul_right
        calc
          ENNReal.ofReal β ≤ ENNReal.ofReal (μ.real C') := ENNReal.ofReal_le_ofReal hC'Prob
          _ = μ C' := ENNReal.ofReal_toReal (measure_ne_top μ _)
      _ = ∫⁻ U, C'.indicator (fun _ => ENNReal.ofReal α) U ∂μ := by
        rw [lintegral_indicator hC'Meas, setLIntegral_const]
      _ ≤ ∫⁻ U, seedMeasure (Prod.mk U ⁻¹' D) ∂μ := by
        refine lintegral_mono fun U => ?_
        by_cases hU : U ∈ C'
        · rw [Set.indicator_of_mem hU]
          exact hLowerOn U hU
        · rw [Set.indicator_of_notMem hU]
          exact bot_le
  have hSliceUpper (s : S) :
      μ ((fun U => (U, s)) ⁻¹' D) ≤ ENNReal.ofReal (((q : ℝ) + 1) * B) := by
    have hEq : (fun U => (U, s)) ⁻¹' D =
        ⋃ i : Fin (q + 1), {U | τ < |inner ℝ (refQuery s i).observable
          ((CPTPMap.ofUnitary U) (refQuery s i).input).M -
          inner ℝ (refQuery s i).observable ((depolarizingChannel n) (refQuery s i).input).M|} := by
      ext U; simp [D]
    rw [hEq]
    calc
      μ (⋃ i : Fin (q + 1), {U | τ < |inner ℝ (refQuery s i).observable
            ((CPTPMap.ofUnitary U) (refQuery s i).input).M -
            inner ℝ (refQuery s i).observable ((depolarizingChannel n) (refQuery s i).input).M|})
          ≤ ∑ i : Fin (q + 1), μ {U | τ < |inner ℝ (refQuery s i).observable
              ((CPTPMap.ofUnitary U) (refQuery s i).input).M -
              inner ℝ (refQuery s i).observable ((depolarizingChannel n) (refQuery s i).input).M|} :=
          measure_iUnion_fintype_le μ _
      _ ≤ ∑ _i : Fin (q + 1), ENNReal.ofReal B := by
          apply Finset.sum_le_sum
          intro i _
          have hT := hTail (refQuery s i).input (refQuery s i).observable (refQuery s i).norm_le
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal hT
      _ = ((q + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal B := by simp
      _ = ENNReal.ofReal (((q : ℝ) + 1) * B) := by
          rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)]
          congr 1
          rw [show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
  have hProdUpper : (μ.prod seedMeasure) D ≤ ENNReal.ofReal (((q : ℝ) + 1) * B) := by
    rw [Measure.prod_apply_symm hDistMeas]
    calc
      ∫⁻ s : S, μ ((fun U => (U, s)) ⁻¹' D) ∂seedMeasure
          ≤ ∫⁻ _s : S, ENNReal.ofReal (((q : ℝ) + 1) * B) ∂seedMeasure :=
        lintegral_mono hSliceUpper
      _ = ENNReal.ofReal (((q : ℝ) + 1) * B) := by simp [measure_univ]
  have hAlphaBeta : α * β ≤ ((q : ℝ) + 1) * B :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hB)).mp
      (hProdLower.trans hProdUpper)
  have hStep : (2 * α - 1) * β ≤ α * β :=
    mul_le_mul_of_nonneg_right (by linarith) hβ
  exact hStep.trans hAlphaBeta

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
