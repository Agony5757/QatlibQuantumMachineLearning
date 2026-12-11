module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Traceless Hilbert-Schmidt norm and partial trace

Reusable matrix-algebraic primitives for barren-plateau and local cost function
analyses: the traceless part of a finite complex matrix, its squared
Hilbert-Schmidt norm `Δ(O) = ‖O - (Tr O / d) I‖_HS²`, tensor-identity scaling,
diagonal formulas, operator-norm comparison, and the right partial trace.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Concepts.UnitaryDesign

open scoped Matrix Kronecker Matrix.Norms.L2Operator

variable {A B : Type*} [Fintype A] [DecidableEq A]

/-- The traceless projection `O - (Tr O / d) I` of a square complex matrix. -/
noncomputable def tracelessPart (O : Matrix A A ℂ) : Matrix A A ℂ :=
  O - (O.trace / (Fintype.card A : ℂ)) • (1 : Matrix A A ℂ)

/-- The squared Hilbert-Schmidt (Frobenius) norm `Re Tr(Mᴴ M)` of a complex matrix. -/
noncomputable def hsNormSq (M : Matrix A A ℂ) : ℝ :=
  (Mᴴ * M).trace.re

/-- The squared Hilbert-Schmidt norm of the traceless part of `O`,
`Δ(O) = ‖O - (Tr O / d) I‖_HS²`. -/
noncomputable def tracelessHSNormSq (O : Matrix A A ℂ) : ℝ :=
  hsNormSq (tracelessPart O)

omit [DecidableEq A] in
/-- The squared Hilbert-Schmidt norm is the sum of squared moduli of all entries. -/
theorem hsNormSq_eq_sum_norm_sq (M : Matrix A A ℂ) :
    hsNormSq M = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  unfold hsNormSq
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (star (M i j) * M i j).re = ‖M i j‖ ^ 2 := by
    have hmul : star (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hmul, Complex.ofReal_re]
  exact h

omit [DecidableEq A] in
/-- Every complex matrix has nonnegative squared Hilbert-Schmidt norm. -/
theorem hsNormSq_nonneg (M : Matrix A A ℂ) : 0 ≤ hsNormSq M := by
  rw [hsNormSq_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The traceless squared Hilbert-Schmidt norm is nonnegative. -/
theorem tracelessHSNormSq_nonneg (O : Matrix A A ℂ) : 0 ≤ tracelessHSNormSq O :=
  hsNormSq_nonneg _

/-- For a nonempty index type, `tracelessPart O` has trace zero. -/
theorem tracelessPart_trace [Nonempty A] (O : Matrix A A ℂ) :
    (tracelessPart O).trace = 0 := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold tracelessPart
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
    div_mul_cancel₀ _ hcard, sub_self]

/-- The traceless part of a Hermitian matrix is Hermitian. -/
theorem tracelessPart_isHermitian {O : Matrix A A ℂ} (hO : O.IsHermitian) :
    (tracelessPart O).IsHermitian := by
  have htr : star O.trace = O.trace := by
    rw [← Matrix.trace_conjTranspose, hO.eq]
  have hcard : star (Fintype.card A : ℂ) = (Fintype.card A : ℂ) := by simp
  change (O - (O.trace / (Fintype.card A : ℂ)) • (1 : Matrix A A ℂ))ᴴ = _
  rw [Matrix.conjTranspose_sub, hO.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    star_div₀, htr, hcard]
  rfl

omit [DecidableEq A] in
/-- For a Hermitian matrix, `Tr(O)` is real, so `(O.trace) = (O.trace.re : ℂ)`. -/
theorem isHermitian_trace_eq_ofReal {O : Matrix A A ℂ} (hO : O.IsHermitian) :
    O.trace = (O.trace.re : ℂ) := by
  have htr : star O.trace = O.trace := by
    rw [← Matrix.trace_conjTranspose, hO.eq]
  rw [Complex.star_def, Complex.conj_eq_iff_re] at htr
  exact htr.symm

/-- For a Hermitian matrix `O` on a nonempty finite index type,
`Δ(O) = Re Tr(O²) - (Re Tr O)² / d`. -/
theorem tracelessHSNormSq_eq_trace_sub [Nonempty A] {O : Matrix A A ℂ} (hO : O.IsHermitian) :
    tracelessHSNormSq O = (O * O).trace.re - (O.trace.re) ^ 2 / (Fintype.card A : ℝ) := by
  have hcardC : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hH := tracelessPart_isHermitian hO
  unfold tracelessHSNormSq hsNormSq
  rw [hH.eq]
  set c : ℂ := O.trace / (Fintype.card A : ℂ)
  have hmul :
      tracelessPart O * tracelessPart O =
        O * O - c • O - c • O + (c * c) • (1 : Matrix A A ℂ) := by
    change (O - c • 1) * (O - c • 1) = _
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, Matrix.mul_one]
    abel
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul]
  have hsimp :
      (O * O).trace - c * O.trace - c * O.trace + c * c * (Fintype.card A : ℂ) =
        (O * O).trace - O.trace * O.trace / (Fintype.card A : ℂ) := by
    dsimp only [c]
    field_simp [hcardC]
    ring
  rw [hsimp, Complex.sub_re]
  congr 1
  have htrR : O.trace = (O.trace.re : ℂ) := isHermitian_trace_eq_ofReal hO
  have hreal :
      (O.trace * O.trace / (Fintype.card A : ℂ)) =
        (((O.trace.re ^ 2 / (Fintype.card A : ℝ)) : ℝ) : ℂ) := by
    conv_lhs => rw [htrR]
    push_cast
    ring
  rw [hreal, Complex.ofReal_re]

/-- For a Hermitian matrix `O`, `Δ(O) ≤ Re Tr(O²)`. -/
theorem tracelessHSNormSq_le_trace_sq [Nonempty A] {O : Matrix A A ℂ} (hO : O.IsHermitian) :
    tracelessHSNormSq O ≤ (O * O).trace.re := by
  rw [tracelessHSNormSq_eq_trace_sub hO]
  have hsub : 0 ≤ (O.trace.re) ^ 2 / (Fintype.card A : ℝ) := by positivity
  linarith

/-- Adding a scalar multiple of the identity leaves `tracelessPart` unchanged. -/
theorem tracelessPart_add_smul_one [Nonempty A] (O : Matrix A A ℂ) (c : ℂ) :
    tracelessPart (O + c • (1 : Matrix A A ℂ)) = tracelessPart O := by
  have hcard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold tracelessPart
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, add_div,
    mul_div_cancel_right₀ _ hcard, add_smul]
  abel

/-- Adding a scalar multiple of the identity leaves `Δ(O)` unchanged. -/
theorem tracelessHSNormSq_add_smul_one [Nonempty A] (O : Matrix A A ℂ) (c : ℂ) :
    tracelessHSNormSq (O + c • (1 : Matrix A A ℂ)) = tracelessHSNormSq O := by
  unfold tracelessHSNormSq
  rw [tracelessPart_add_smul_one]

/-- Tensoring a Hermitian matrix `O` with the identity on `B` scales `Δ` by `|B|`. -/
theorem tracelessHSNormSq_kronecker_one [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
    {O : Matrix A A ℂ} (hO : O.IsHermitian) :
    tracelessHSNormSq (O ⊗ₖ (1 : Matrix B B ℂ)) =
      (Fintype.card B : ℝ) * tracelessHSNormSq O := by
  have hKronHerm : (O ⊗ₖ (1 : Matrix B B ℂ)).IsHermitian := by
    change (O ⊗ₖ (1 : Matrix B B ℂ))ᴴ = O ⊗ₖ (1 : Matrix B B ℂ)
    rw [Matrix.conjTranspose_kronecker, hO.eq, Matrix.conjTranspose_one]
  rw [tracelessHSNormSq_eq_trace_sub hKronHerm, tracelessHSNormSq_eq_trace_sub hO]
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker,
    Matrix.trace_kronecker, Matrix.trace_one]
  have htr1 : ((O * O).trace * (Fintype.card B : ℂ)).re =
      (Fintype.card B : ℝ) * (O * O).trace.re := by
    have h := Complex.mul_re (O * O).trace (Fintype.card B : ℂ)
    simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at h
    rw [h, mul_comm]
  have htr2 : (O.trace * (Fintype.card B : ℂ)).re =
      (Fintype.card B : ℝ) * O.trace.re := by
    have h := Complex.mul_re O.trace (Fintype.card B : ℂ)
    simp only [Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at h
    rw [h, mul_comm]
  rw [htr1, htr2, Fintype.card_prod]
  push_cast
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hA, hB]

/-- Explicit formula for `Δ` on a real diagonal matrix. -/
theorem tracelessHSNormSq_diagonal [Nonempty A] (f : A → ℝ) :
    tracelessHSNormSq (Matrix.diagonal fun x => (f x : ℂ)) =
      (∑ x, f x ^ 2) - (∑ x, f x) ^ 2 / (Fintype.card A : ℝ) := by
  have hHerm : (Matrix.diagonal fun x => (f x : ℂ)).IsHermitian := by
    change (Matrix.diagonal fun x => (f x : ℂ))ᴴ = _
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext x
    simp
  rw [tracelessHSNormSq_eq_trace_sub hHerm, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re, pow_two]

/-- The squared L2 operator norm of a complex matrix is at most its squared
Hilbert-Schmidt norm. -/
theorem l2_opNorm_sq_le_hsNormSq (M : Matrix A A ℂ) :
    ‖M‖ ^ 2 ≤ hsNormSq M := by
  rw [hsNormSq_eq_sum_norm_sq]
  have hle : ‖M‖ ≤ Real.sqrt (∑ i, ∑ j, ‖M i j‖ ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    have hvec : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤
        (∑ i, ∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      change ‖∑ j, M i j * x j‖ ^ 2 ≤ (∑ j, ‖M i j‖ ^ 2) * ∑ j, ‖x j‖ ^ 2
      have htri : ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j‖ * ‖x j‖ := by
        calc
          ‖∑ j, M i j * x j‖ ≤ ∑ j, ‖M i j * x j‖ := norm_sum_le _ _
          _ = ∑ j, ‖M i j‖ * ‖x j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
      have hsq : ‖∑ j, M i j * x j‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖x j‖) ^ 2 :=
        sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr htri
      exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖M i j‖) (fun j => ‖x j‖))
    have hsqrt : ‖Matrix.toEuclideanLin M x‖ ≤
        Real.sqrt ((∑ i, ∑ j, ‖M i j‖ ^ 2) * ‖x‖ ^ 2) :=
      Real.le_sqrt_of_sq_le hvec
    rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sqrt_sq (norm_nonneg x)] at hsqrt
    exact hsqrt
  have hsq := (sq_le_sq₀ (norm_nonneg M) (Real.sqrt_nonneg _)).mpr hle
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq

/-- Right partial trace `Tr_B(Q)` over the second tensor factor `B`. -/
def partialTraceRight [Fintype B] (Q : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  Matrix.of fun i j => ∑ b : B, Q (i, b) (j, b)

omit [DecidableEq A] in
/-- The trace of the right partial trace equals the full trace. -/
theorem trace_partialTraceRight [Fintype B] (Q : Matrix (A × B) (A × B) ℂ) :
    (partialTraceRight Q).trace = Q.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight, Matrix.of_apply,
    Fintype.sum_prod_type]

omit [DecidableEq A] in
/-- Partial-trace duality: `Tr(Q (M ⊗ I_B)) = Tr_A(Tr_B(Q) M)`. -/
theorem trace_mul_kronecker_one [Fintype B] [DecidableEq B]
    (Q : Matrix (A × B) (A × B) ℂ) (M : Matrix A A ℂ) :
    (Q * (M ⊗ₖ (1 : Matrix B B ℂ))).trace = (partialTraceRight Q * M).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    simp [hb']
  · intro hb
    exact absurd (Finset.mem_univ b) hb

omit [Fintype A] [DecidableEq A] in
/-- The right partial trace preserves Hermiticity. -/
theorem partialTraceRight_isHermitian [Fintype B] {Q : Matrix (A × B) (A × B) ℂ}
    (hQ : Q.IsHermitian) :
    (partialTraceRight Q).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, partialTraceRight, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun (congrFun hQ.eq (i, b)) (j, b)
  simpa [Matrix.conjTranspose_apply] using h

end QatlibQuantumMachineLearning.Concepts.UnitaryDesign
