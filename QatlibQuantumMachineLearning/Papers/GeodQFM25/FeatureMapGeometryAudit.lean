/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-!
# Geodesics of quantum feature maps: an audit of the tangent map, the trace metric, the bracket
connection and the geodesic claim

Formalization and theoretical audit of *Geodesics of Quantum Feature Maps on the Space of Quantum
Operators* (`arXiv:2509.02795v6`). The paper studies Hamiltonian feature maps `U(p) = exp L(p)`,
`L(p) = Σ_k f_k(p) L_k` with skew-Hermitian `L_k`, onto an image `U(M) ⊂ SU(2^N)`.

- **The exponential differential (`c001`, §II.B, Eqs. (7)–(10))**: for a diagonal path
  `X(t) = diag(x_i(t))` the curve `exp X(t)` is differentiable entrywise with derivative
  `exp X(t₀) · X'(t₀)`, Eq. (10) for simultaneously diagonal (commuting) generators. The general
  series (7), (9) is Hall's theorem and is not reproved.
- **The tangent identification (`c002`, §II.D, Prop. 14)**: for `f(t) = t³` on `(-1/2, 1/2)` the map
  `t ↦ exp(t³ L)` is smooth and injective (Assumption 4) with commuting generators (Assumption 11),
  yet its derivative at `t = 0` vanishes, so the map `κ` of Eq. (15) is not injective there
  (erratum `e001`).
- **Brackets of tangent vectors (`c003`, §II.E, Eq. (18))**: `[e^L E_i, e^L E_j] = e^{2L} [E_i, E_j]`
  fails in the noncommutative case (erratum `e002`).
- **The trace metric (`c004`, §III, Claim 25, Eq. (27))**: `Re Tr(X†Y)` is a real inner product;
  the complex form `Tr(H†K)` is not symmetric on `⊕_l (e^L)^l su_L` (erratum `e003`).
- **The bracket connection (`c005`, §III.A, Eqs. (34)–(40))**: on a Lie algebra with an invariant
  form the curvature of `∇_X Y = ½[X, Y]` is `¼ ad_[X,Y]` under the sign convention opposite to
  Milnor's; Eq. (36) as printed gives `¾ ad_[X,Y]` (erratum `e004`). Claim 32 holds for
  skew-Hermitian fields and fails for Assumption-22 elements (erratum `e005`). On coordinate vector
  fields `½[X, Y]` is not `C^∞`-linear in `X`, so Eq. (34) is not an affine connection on
  `Γ(T U(M))` (erratum `e006`), and `X g(X, Y) = 0` fails (erratum `e007`).
- **Geodesics (`c006`, §III, Prop. 28)**: in dimension one a curve is a geodesic iff its speed is
  constant; the image of a Euclidean geodesic under `t ↦ exp((t + t³) L)` has speed `1 + 3t²`,
  so geodesics of `M` are not geodesics of `U(M)` (erratum `e008`).
- **Volume (`c007`, §IV.A, Eq. (49))**: the induced length element of `3E_1 + 4E_2` is `5`, while
  Eq. (49) gives `12` (erratum `e009`).
-/

set_option autoImplicit false

@[expose] public section

open scoped Matrix

open Matrix

namespace QatlibQuantumMachineLearning.Papers.GeodQFM25

/-! ## Entrywise derivatives of matrix-valued curves -/

/-- A curve of matrices is differentiable *entrywise* at `t` with derivative matrix `F' t`. -/
def HasMatDerivAt {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (F : ℝ → Matrix m n ℂ) (F' : Matrix m n ℂ) (t : ℝ) : Prop :=
  ∀ a b, HasDerivAt (fun s => F s a b) (F' a b) t

theorem HasMatDerivAt.add {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {F G : ℝ → Matrix m n ℂ} {F' G' : Matrix m n ℂ} {t : ℝ} (hF : HasMatDerivAt F F' t)
    (hG : HasMatDerivAt G G' t) : HasMatDerivAt (fun s => F s + G s) (F' + G') t :=
  fun a b => (hF a b).add (hG a b)

theorem HasMatDerivAt.smul_real {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix m n ℂ} {F' : Matrix m n ℂ} {t : ℝ} (c : ℝ) (hF : HasMatDerivAt F F' t) :
    HasMatDerivAt (fun s => c • F s) (c • F') t :=
  fun a b => by
    show HasDerivAt (fun s => (c : ℝ) • F s a b) ((c : ℝ) • F' a b) t
    exact (hF a b).const_smul c

theorem HasMatDerivAt.mul {n : Type*} [Fintype n] [DecidableEq n]
    {F G : ℝ → Matrix n n ℂ} {F' G' : Matrix n n ℂ} {t : ℝ} (hF : HasMatDerivAt F F' t)
    (hG : HasMatDerivAt G G' t) :
    HasMatDerivAt (fun s => F s * G s) (F' * G t + F t * G') t := by
  intro a b
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (u := Finset.univ) fun j _ => HasDerivAt.mul (hF a j) (hG j b)

/-- The derivative of a diagonal curve is the diagonal curve of the derivatives. -/
theorem hasMatDerivAt_diagonal {n : Type*} [Fintype n] [DecidableEq n] {v v' : n → ℝ → ℂ} {t : ℝ}
    (h : ∀ i, HasDerivAt (v i) (v' i t) t) :
    HasMatDerivAt (fun s => Matrix.diagonal (fun i => v i s)) (Matrix.diagonal (fun i => v' i t)) t := by
  intro a b
  by_cases hab : a = b
  · subst hab
    show HasDerivAt (fun s => if a = a then v a s else 0) (if a = a then v' a t else 0) t
    convert h a using 1 <;> simp
  · show HasDerivAt (fun s => if a = b then v a s else 0) (if a = b then v' a t else 0) t
    simp only [hab]
    exact hasDerivAt_const _ _

/-! ## Section 1: the exponential differential of diagonal paths (Eq. (10)) -/

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The exponential series on `n → ℂ` is evaluated entrywise. -/
theorem exp_apply_pi (v : n → ℂ) (i : n) : NormedSpace.exp v i = Complex.exp (v i) := by
  have hsum : Summable fun k : ℕ => ((Nat.factorial k)⁻¹ : ℂ) • v ^ k :=
    NormedSpace.expSeries_summable_of_mem_ball' v (by
      rw [NormedSpace.expSeries_radius_eq_top]; exact Metric.mem_eball.2 (by simp))
  simp only [NormedSpace.exp_eq_tsum ℂ]
  rw [Pi.tsum_apply hsum, Complex.exp_eq_exp_ℂ]
  simp only [NormedSpace.exp_eq_tsum ℂ, Pi.smul_apply, Pi.pow_apply]

/-- **The matrix exponential of a diagonal matrix** is the diagonal matrix of the exponentials. -/
theorem exp_diagonal (v : n → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i => Complex.exp (v i)) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  exact exp_apply_pi v i

theorem hasDerivAt_coe (s : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
  have h := ((RCLike.ofRealLI (K := ℂ)).toContinuousLinearMap).hasFDerivAt (x := s)
  convert h.hasDerivAt using 1 <;> simp [RCLike.ofRealLI_apply]

/-- **Eq. (10) for diagonal (commuting) generators (`c001`)**: if every entry `x_i` of the diagonal
path `X(t)` is differentiable at `t₀`, then `exp X` is differentiable entrywise at `t₀` with
derivative `exp X(t₀) · X'(t₀)`. -/
theorem exp_diagonal_hasMatDerivAt (x x' : n → ℝ → ℂ) (t₀ : ℝ)
    (h : ∀ i, HasDerivAt (x i) (x' i t₀) t₀) :
    HasMatDerivAt (fun t => NormedSpace.exp (Matrix.diagonal (fun i => x i t)))
      (NormedSpace.exp (Matrix.diagonal (fun i => x i t₀)) * Matrix.diagonal (fun i => x' i t₀)) t₀ := by
  have hexp : ∀ i, HasDerivAt (fun t => Complex.exp (x i t)) (Complex.exp (x i t₀) * x' i t₀) t₀ := by
    intro i
    simpa [Function.comp_def] using HasDerivAt.comp t₀ (Complex.hasDerivAt_exp (x i t₀)) (h i)
  have hdiag := hasMatDerivAt_diagonal (v := fun i t => Complex.exp (x i t))
    (v' := fun i t => Complex.exp (x i t₀) * x' i t) hexp
  intro a b
  simp only [exp_diagonal, Matrix.diagonal_mul_diagonal]
  exact hdiag a b

end Diagonal

/-! ## Section 2: the tangent identification of Prop. 14 with a cubic angle -/

section Cubic

/-- The one-qubit rotation generator `i σ_z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]

theorem pauliZ_apply (i j : Fin 2) :
    pauliZ i j = if i = j then ![Complex.I, -Complex.I] i else 0 := by
  simp [pauliZ, Matrix.diagonal_apply]

/-- The diagonal one-parameter rotation `exp(s L)`, `L = i σ_z`: entries `e^{± i s}`. -/
theorem exp_smul_pauliZ (s : ℝ) :
    NormedSpace.exp (s • pauliZ) =
      Matrix.diagonal ![Complex.exp (s * Complex.I), Complex.exp (-(s * Complex.I))] := by
  have h1 : (s : ℝ) • pauliZ = Matrix.diagonal ![s * Complex.I, -(s * Complex.I)] := by
    rw [pauliZ, ← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [h1, exp_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The cubic-angle feature map `t ↦ exp(t³ L)` with `L = i σ_z`. -/
noncomputable def cubicU (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := NormedSpace.exp ((t ^ 3 : ℝ) • pauliZ)

theorem cubicU_apply (t : ℝ) (a b : Fin 2) :
    cubicU t a b = if a = b then Complex.exp ((t ^ 3 : ℝ) * ![Complex.I, -Complex.I] a) else 0 := by
  simp only [cubicU, exp_smul_pauliZ, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab
    fin_cases a <;> simp
  · simp [hab]

/-- **The velocity of a real-parameter path `s ↦ exp(g(s) L)`, `L = i σ_z`**: entrywise
differentiable with derivative `g'(t) · e^{g(t) L} L` (the commutative chain rule (10)). -/
theorem exp_pauliZ_hasMatDerivAt (g g' : ℝ → ℝ) (t : ℝ) (hg : HasDerivAt g (g' t) t) :
    HasMatDerivAt (fun s => NormedSpace.exp ((g s : ℝ) • pauliZ))
      ((g' t : ℝ) • (NormedSpace.exp ((g t : ℝ) • pauliZ) * pauliZ)) t := by
  have h : ∀ i, HasDerivAt (fun s : ℝ => (g s : ℝ) * (![Complex.I, -Complex.I] : Fin 2 → ℂ) i)
      ((g' t : ℝ) * (![Complex.I, -Complex.I] : Fin 2 → ℂ) i) t := by
    intro i
    have hg' : HasDerivAt (fun s : ℝ => ((g s : ℝ) : ℂ)) ((g' t : ℝ) : ℂ) t := by
      have hcomp := HasFDerivAt.comp (x := t)
        (((RCLike.ofRealLI (K := ℂ)).toContinuousLinearMap).hasFDerivAt (x := g t)) hg.hasFDerivAt
      have h2 := hcomp.hasDerivAt
      simpa [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.comp_apply,
        FunLike.coe_smul, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_one,
        RCLike.ofRealLI_apply] using h2
    exact hg'.mul_const _
  have hmain := exp_diagonal_hasMatDerivAt (x := fun i (s : ℝ) => (g s : ℝ) * (![Complex.I, -Complex.I] : Fin 2 → ℂ) i)
    (x' := fun i (s : ℝ) => (g' s : ℝ) * (![Complex.I, -Complex.I] : Fin 2 → ℂ) i) t h
  have e1 : ∀ s : ℝ, Matrix.diagonal (fun i => (g s : ℝ) * (![Complex.I, -Complex.I] : Fin 2 → ℂ) i)
      = (g s : ℝ) • pauliZ := by
    intro s
    rw [pauliZ, ← Matrix.diagonal_smul]
    rfl
  have e2 : Matrix.diagonal (fun i => (g' t : ℝ) * (![Complex.I, -Complex.I] : Fin 2 → ℂ) i)
      = (g' t : ℝ) • pauliZ := by
    rw [pauliZ, ← Matrix.diagonal_smul]
    rfl
  simp only [e1] at hmain
  rw [e2, mul_smul_comm] at hmain
  exact hmain

/-- The velocity of `cubicU` at `t` is `3t² · e^{t³ L} L`: exactly the vector assigned to the
tangent vector `1 ∈ T_t ℝ` by the map `κ` of Prop. 14. -/
theorem cubicU_hasMatDerivAt (t : ℝ) :
    HasMatDerivAt cubicU ((3 * t ^ 2 : ℝ) • (NormedSpace.exp ((t ^ 3 : ℝ) • pauliZ) * pauliZ)) t := by
  have hg : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
    convert hasDerivAt_pow 3 t using 1
  exact exp_pauliZ_hasMatDerivAt (fun s => s ^ 3) (fun s => 3 * s ^ 2) t hg

/-- **The derivative of the cubic feature map vanishes at the origin (`e001`)**. -/
theorem cubicU_hasMatDerivAt_zero : HasMatDerivAt cubicU 0 0 := by
  convert cubicU_hasMatDerivAt 0 using 1 ; simp

/-- `exp(a L) = exp(b L)` with `|a - b| < 2π` forces `a = b` for `L = i σ_z`. -/
theorem exp_pauliZ_injective {a b : ℝ} (hab : |a - b| < 2 * Real.pi)
    (h : NormedSpace.exp (a • pauliZ) = NormedSpace.exp (b • pauliZ)) : a = b := by
  have h00 : Complex.exp (a * Complex.I) = Complex.exp (b * Complex.I) := by
    have := congrFun (congrFun h 0) 0
    simpa [exp_smul_pauliZ, Matrix.diagonal_apply] using this
  have h1 : Complex.exp ((a - b) * Complex.I) = 1 := by
    rw [sub_mul, Complex.exp_sub, h00, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨k, hk⟩ := h1
  have hk' : a - b = (2 * Real.pi) * k := by
    have hdiv := congrArg (fun z : ℂ => z / Complex.I) hk
    rw [mul_div_cancel_right₀ _ Complex.I_ne_zero, mul_div_assoc,
      mul_div_cancel_right₀ _ Complex.I_ne_zero] at hdiv
    rw [mul_comm] at hdiv
    exact_mod_cast hdiv
  have hk0 : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have habs : (2 * Real.pi : ℝ) * |(k : ℝ)| = |2 * Real.pi * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by linarith [Real.pi_pos])]
    have h2 : (2 * Real.pi : ℝ) ≤ 2 * Real.pi * |(k : ℝ)| := by nlinarith [Real.pi_pos]
    rw [habs, ← hk'] at h2
    linarith
  rw [hk0] at hk'
  push_cast at hk'
  linarith

/-- Smoothness and injectivity (Assumption 4) hold on `(-1/2, 1/2)`: `exp(t³ L) = exp(s³ L)` forces
`t = s` because `t³, s³ ∈ (-1/8, 1/8)` cannot differ by a multiple of `2π`. -/
theorem cubicU_injective {t s : ℝ} (ht : t ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ))
    (hs : s ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) (h : cubicU t = cubicU s) : t = s := by
  have ht' : |t| < 1 / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs' : |s| < 1 / 2 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have ht3 : |t ^ 3| < 1 / 8 := by
    rw [abs_pow]
    have hu := abs_nonneg t
    have h1 := mul_nonneg (sub_pos.2 ht').le hu
    have h2 := mul_nonneg (sub_pos.2 ht').le (mul_nonneg hu hu)
    nlinarith
  have hs3 : |s ^ 3| < 1 / 8 := by
    rw [abs_pow]
    have hu := abs_nonneg s
    have h1 := mul_nonneg (sub_pos.2 hs').le hu
    have h2 := mul_nonneg (sub_pos.2 hs').le (mul_nonneg hu hu)
    nlinarith
  have hbound : |t ^ 3 - s ^ 3| < 2 * Real.pi := by
    calc |t ^ 3 - s ^ 3| ≤ |t ^ 3| + |s ^ 3| := abs_sub _ _
      _ < 1 / 4 := by linarith
      _ < 2 * Real.pi := by
        have := Real.pi_gt_three
        linarith
  have hcub : t ^ 3 = s ^ 3 := exp_pauliZ_injective hbound h
  by_contra hts
  have hfactor : (t - s) * (t * t + t * s + s * s) = 0 := by linear_combination hcub
  rcases mul_eq_zero.1 hfactor with h1 | h2
  · exact hts (sub_eq_zero.1 h1)
  · have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg s, sq_nonneg (t + s)]
    have hs : s = 0 := by nlinarith [sq_nonneg t, sq_nonneg s, sq_nonneg (t + s)]
    exact hts (ht.trans hs.symm)

end Cubic

/-! ## Section 3: brackets of tangent vectors in the noncommutative case (Eq. (18)) -/

section Bracket

variable {n : Type*} [Fintype n]

/-- The commutator `[X, Y] = XY - YX` of Eq. (5). -/
def commutator (X Y : Matrix n n ℂ) : Matrix n n ℂ := X * Y - Y * X

theorem commutator_self (X : Matrix n n ℂ) : commutator X X = 0 := by
  simp [commutator]

theorem commutator_swap (X Y : Matrix n n ℂ) : commutator X Y = -commutator Y X := by
  simp only [commutator, neg_sub]

theorem commutator_add_left (X Y Z : Matrix n n ℂ) :
    commutator (X + Y) Z = commutator X Z + commutator Y Z := by
  simp only [commutator, add_mul, mul_add, sub_add_sub_comm]

theorem commutator_add_right (X Y Z : Matrix n n ℂ) :
    commutator X (Y + Z) = commutator X Y + commutator X Z := by
  simp only [commutator, add_mul, mul_add, sub_add_sub_comm]

theorem commutator_smul_left (c : ℂ) (X Y : Matrix n n ℂ) :
    commutator (c • X) Y = c • commutator X Y := by
  simp only [commutator, smul_mul_assoc, mul_smul_comm, smul_sub]

theorem commutator_smul_right (c : ℂ) (X Y : Matrix n n ℂ) :
    commutator X (c • Y) = c • commutator X Y := by
  simp only [commutator, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The Jacobi identity for the matrix commutator. -/
theorem commutator_jacobi (X Y Z : Matrix n n ℂ) :
    commutator X (commutator Y Z) + commutator Y (commutator Z X) + commutator Z (commutator X Y) = 0 := by
  simp only [commutator]
  noncomm_ring

theorem commutator_skewHermitian {X Y : Matrix n n ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    (commutator X Y)ᴴ = -commutator X Y := by
  simp only [commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX, hY, neg_mul_neg,
    neg_sub]

/-- `i σ_x`. -/
def iSx : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, Complex.I], ![Complex.I, 0]]

/-- `i σ_y`. -/
def iSy : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

theorem exp_halfPi_pauliZ : NormedSpace.exp ((Real.pi / 2 : ℝ) • pauliZ) = pauliZ := by
  rw [exp_smul_pauliZ]
  have h1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]; simp
  have h2 : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (-((Real.pi / 2 : ℝ) : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I]
    simp
  rw [h1, h2]
  rfl

/-- The bracket of the two tangent vectors `e^L iσ_x`, `e^L iσ_y` for `L = (π/2) iσ_z`. -/
theorem eq18_lhs : commutator (pauliZ * iSx) (pauliZ * iSy) = (2 * Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, pauliZ, iSx, iSy,
    Complex.I_mul_I, mul_assoc] <;> ring

/-- The right-hand side of Eq. (18) for the same data. -/
theorem eq18_rhs : pauliZ * pauliZ * commutator iSx iSy = (-(2 * Complex.I)) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutator, pauliZ, iSx, iSy, Complex.I_mul_I, mul_assoc] <;> ring

/-- **Eq. (18) fails in the noncommutative case (`e002`)**: for `L = (π/2) iσ_z` and the two
elements `iσ_x, iσ_y` of the dynamic Lie algebra, the bracket of the tangent vectors `e^L iσ_x` and
`e^L iσ_y` is `2i σ_z^·`-colored, while Eq. (18) asserts `(e^L)² [iσ_x, iσ_y]`. -/
theorem eq18_fails :
    commutator (NormedSpace.exp ((Real.pi / 2 : ℝ) • pauliZ) * iSx)
      (NormedSpace.exp ((Real.pi / 2 : ℝ) • pauliZ) * iSy)
      ≠ NormedSpace.exp ((Real.pi / 2 : ℝ) • pauliZ) * NormedSpace.exp ((Real.pi / 2 : ℝ) • pauliZ)
        * commutator iSx iSy := by
  rw [exp_halfPi_pauliZ, eq18_lhs, eq18_rhs]
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp [pauliZ, Matrix.smul_apply, Complex.I_mul_I, mul_assoc] at h0
  norm_num at h0

end Bracket

/-! ## Section 4: the trace form, the metric (27) and Claim 25 -/

section Trace

variable {n : Type*} [Fintype n]

/-- The numerator of the metric (27): `Re Tr(X† Y)`. -/
def realTrace (X Y : Matrix n n ℂ) : ℝ := (Matrix.trace (Xᴴ * Y)).re

theorem realTrace_symm (X Y : Matrix n n ℂ) : realTrace X Y = realTrace Y X := by
  simp only [realTrace]
  have h : Yᴴ * X = (Xᴴ * Y)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Matrix.trace_conjTranspose, RCLike.star_def, Complex.conj_re]

theorem realTrace_add_left (X Y Z : Matrix n n ℂ) :
    realTrace (X + Y) Z = realTrace X Z + realTrace Y Z := by
  simp [realTrace, Matrix.conjTranspose_add, add_mul, Matrix.trace_add, Complex.add_re]

theorem realTrace_add_right (X Y Z : Matrix n n ℂ) :
    realTrace X (Y + Z) = realTrace X Y + realTrace X Z := by
  simp [realTrace, mul_add, Matrix.trace_add, Complex.add_re]

theorem realTrace_smul_left (c : ℝ) (X Y : Matrix n n ℂ) :
    realTrace (c • X) Y = c * realTrace X Y := by
  simp [realTrace, Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero]

theorem realTrace_smul_right (c : ℝ) (X Y : Matrix n n ℂ) :
    realTrace X (c • Y) = c * realTrace X Y := by
  simp [realTrace, mul_smul_comm, Matrix.trace_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero]

theorem realTrace_term (z : ℂ) : (star z * z).re = (‖z‖ ^ 2 : ℝ) := by
  rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

theorem realTrace_self_nonneg (X : Matrix n n ℂ) : 0 ≤ realTrace X X := by
  simp only [realTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [realTrace_term]
  exact pow_nonneg (norm_nonneg _) 2

theorem realTrace_self_eq_zero_iff {X : Matrix n n ℂ} : realTrace X X = 0 ↔ X = 0 := by
  have hnonneg : ∀ r c : n, 0 ≤ (star (X r c) * X r c).re := by
    intro r c
    rw [realTrace_term]
    exact pow_nonneg (norm_nonneg _) 2
  constructor
  · intro h
    by_contra hX
    obtain ⟨⟨a, b⟩, hab⟩ : ∃ p : n × n, X p.1 p.2 ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hX (Matrix.ext fun i j => hall (i, j))
    simp only [realTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ =>
      Finset.sum_nonneg fun r _ => hnonneg r c)).1 h b (Finset.mem_univ _)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hnonneg r b)).1 hi a (Finset.mem_univ _)
    rw [realTrace_term] at hj
    have hb : X a b = 0 := by
      have := (pow_eq_zero_iff (n := 2) (by norm_num)).1 hj
      exact norm_eq_zero.1 this
    exact hab hb
  · rintro rfl
    simp [realTrace]


/-! ### The Claim 25 witness in `su(4)` -/

/-- The trace form is invariant under the bracket for skew-Hermitian `X`, `Y`:
`⟨[X, Y], Z⟩ = ⟨X, [Y, Z]⟩`. -/
theorem realTrace_invariant_of_skew {X Y Z : Matrix n n ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    realTrace (commutator X Y) Z = realTrace X (commutator Y Z) := by
  have hkey : Matrix.trace (Y * X * Z) = Matrix.trace (X * Z * Y) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  have h1 : realTrace (commutator X Y) Z
      = (Matrix.trace (Y * X * Z)).re - (Matrix.trace (X * Y * Z)).re := by
    simp only [realTrace, commutator, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hX, hY,
      neg_mul_neg, sub_mul, Matrix.trace_sub, Complex.sub_re]
  have h2 : realTrace X (commutator Y Z)
      = -((Matrix.trace (X * Y * Z)).re - (Matrix.trace (X * Z * Y)).re) := by
    simp only [realTrace, commutator, hX, neg_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
      Matrix.trace_neg, Matrix.trace_sub, Complex.neg_re, Complex.sub_re]
  rw [h1, h2, hkey]
  ring

/-- `realTrace` is odd in its first argument. -/
theorem realTrace_neg_left (X Y : Matrix n n ℂ) : realTrace (-X) Y = -realTrace X Y := by
  simp [realTrace, Matrix.conjTranspose_neg, Matrix.trace_neg, Complex.neg_re]

/-- `i (E₀₁ + E₁₀) ∈ su(4)`. -/
def s01 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, Complex.I, 0, 0], ![Complex.I, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

/-- `i · diag(0, 1, -1, 0) ∈ su(4)`, the generator of a diagonal one-parameter subgroup. -/
def l01 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![0, Complex.I, -Complex.I, 0]

theorem exp_halfPi_l01 : NormedSpace.exp ((Real.pi / 2 : ℝ) • l01) =
    Matrix.diagonal ![1, Complex.I, -Complex.I, 1] := by
  have h1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]; simp
  have h2 : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [show -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = (-((Real.pi / 2 : ℝ) : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I]
    simp
  have hsmul : (Real.pi / 2 : ℝ) • l01 =
      Matrix.diagonal ![0, ((Real.pi / 2 : ℝ) : ℂ) * Complex.I, -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I), 0] := by
    rw [l01, ← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hsmul, exp_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      simp [Complex.exp_neg, Complex.exp_mul_I, Complex.inv_I]
  · simp [hij]

theorem exp_pi_l01 : NormedSpace.exp (Real.pi • l01) = Matrix.diagonal ![1, -1, -1, 1] := by
  have hsmul : (Real.pi : ℝ) • l01 =
      Matrix.diagonal ![0, ((Real.pi : ℝ) : ℂ) * Complex.I, -(((Real.pi : ℝ) : ℂ) * Complex.I), 0] := by
    rw [l01, ← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hsmul, exp_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      simp [Complex.exp_neg, Complex.exp_mul_I]
  · simp [hij]

theorem claim25_witness_matrices :
    NormedSpace.exp ((Real.pi / 2 : ℝ) • l01) * s01
        = Matrix.of ![![0, Complex.I, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
      ∧ NormedSpace.exp (Real.pi • l01) * s01
        = Matrix.of ![![0, Complex.I, 0, 0], ![-Complex.I, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
  rw [exp_halfPi_l01, exp_pi_l01]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, s01, Complex.I_mul_I]

/-- **Claim 25's symmetry fails (`e003`)**: for `L = (π/2) i diag(0, 1, -1, 0)` and
`H₁ = i(E₀₁ + E₁₀) ∈ su(4)`, the elements `H = e^L H₁` and `K = e^{2L} H₁` of `⊕_l (e^L)^l su_L`
satisfy `Tr(H† K) = 1 + i` and `Tr(K† H) = 1 - i`, so `g_su(H, K) ≠ g_su(K, H)`. -/
theorem claim25_asymmetric :
    Matrix.trace ((NormedSpace.exp ((Real.pi / 2 : ℝ) • l01) * s01)ᴴ *
        (NormedSpace.exp (Real.pi • l01) * s01)) = 1 + Complex.I
      ∧ Matrix.trace ((NormedSpace.exp (Real.pi • l01) * s01)ᴴ *
        (NormedSpace.exp ((Real.pi / 2 : ℝ) • l01) * s01)) = 1 - Complex.I := by
  obtain ⟨hA, hB⟩ := claim25_witness_matrices
  rw [hA, hB]
  constructor <;> simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_four, Complex.I_mul_I] <;> ring

end Trace

/-! ## Section 5: the bracket connection and its curvature -/

section Connection

variable {n : Type*} [Fintype n]

theorem commutator_smul_right_real (c : ℝ) (X Y : Matrix n n ℂ) :
    commutator X (c • Y) = c • commutator X Y := by
  simp only [commutator, smul_mul_assoc, mul_smul_comm, smul_sub]

/-- The connection of Eq. (34): `∇_X Y = ½ [X, Y]`. -/
noncomputable def nabla (X Y : Matrix n n ℂ) : Matrix n n ℂ := (1 / 2 : ℝ) • commutator X Y

/-- The curvature operator (36) as printed: `R_XY = ∇_[X,Y] - ∇_Y ∘ ∇_X + ∇_X ∘ ∇_Y`. -/
noncomputable def curvaturePrinted (X Y Z : Matrix n n ℂ) : Matrix n n ℂ :=
  nabla (commutator X Y) Z - nabla Y (nabla X Z) + nabla X (nabla Y Z)

/-- Milnor's convention `R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`. -/
noncomputable def curvatureMilnor (X Y Z : Matrix n n ℂ) : Matrix n n ℂ :=
  nabla X (nabla Y Z) - nabla Y (nabla X Z) - nabla (commutator X Y) Z

theorem commutator_double_split (X Y Z : Matrix n n ℂ) :
    commutator X (commutator Y Z) - commutator Y (commutator X Z)
      = commutator (commutator X Y) Z := by
  simp only [commutator]
  noncomm_ring

theorem quarter_split (X Y Z : Matrix n n ℂ) :
    (1 / 4 : ℝ) • commutator (commutator X Y) Z
      = (1 / 4 : ℝ) • commutator X (commutator Y Z) - (1 / 4 : ℝ) • commutator Y (commutator X Z) := by
  rw [← smul_sub]
  exact congrArg _ (commutator_double_split X Y Z).symm

/-- **Eq. (36) as printed yields `¾ ad_[X,Y]` (`e004`)**. -/
theorem curvaturePrinted_eq (X Y Z : Matrix n n ℂ) :
    curvaturePrinted X Y Z = (3 / 4 : ℝ) • commutator (commutator X Y) Z := by
  simp only [curvaturePrinted, nabla, commutator_smul_right_real, smul_smul]
  norm_num only
  calc (1 / 2 : ℝ) • commutator (commutator X Y) Z - (1 / 4 : ℝ) • commutator Y (commutator X Z)
        + (1 / 4 : ℝ) • commutator X (commutator Y Z)
      = (1 / 2 : ℝ) • commutator (commutator X Y) Z
        + ((1 / 4 : ℝ) • commutator X (commutator Y Z) - (1 / 4 : ℝ) • commutator Y (commutator X Z)) := by
        module
    _ = (1 / 2 : ℝ) • commutator (commutator X Y) Z
        + (1 / 4 : ℝ) • commutator (commutator X Y) Z := by rw [quarter_split]
    _ = (3 / 4 : ℝ) • commutator (commutator X Y) Z := by module

/-- **Milnor's convention yields `−¼ ad_[X,Y]`**. -/
theorem curvatureMilnor_eq (X Y Z : Matrix n n ℂ) :
    curvatureMilnor X Y Z = -(1 / 4 : ℝ) • commutator (commutator X Y) Z := by
  simp only [curvatureMilnor, nabla, commutator_smul_right_real, smul_smul]
  norm_num only
  calc (1 / 4 : ℝ) • commutator X (commutator Y Z) - (1 / 4 : ℝ) • commutator Y (commutator X Z)
        - (1 / 2 : ℝ) • commutator (commutator X Y) Z
      = (1 / 4 : ℝ) • commutator (commutator X Y) Z - (1 / 2 : ℝ) • commutator (commutator X Y) Z := by
        rw [← quarter_split]
    _ = -(1 / 4 : ℝ) • commutator (commutator X Y) Z := by module

/-- **Eq. (36) as printed is inconsistent with Eq. (37)**: the printed curvature operator is
`¾ ad_[X,Y]`, whereas (37) asserts `¼ ad_[X,Y]`; the two differ whenever `[[X, Y], Z] ≠ 0`. -/
theorem curvaturePrinted_ne_quarter {X Y Z : Matrix n n ℂ}
    (h : commutator (commutator X Y) Z ≠ 0) :
    curvaturePrinted X Y Z ≠ (1 / 4 : ℝ) • commutator (commutator X Y) Z := by
  rw [curvaturePrinted_eq]
  intro hcon
  rw [← sub_eq_zero, ← sub_smul] at hcon
  norm_num at hcon
  exact h hcon

/-- Under the sign convention opposite to Milnor's the curvature of the bracket connection is
`¼ ad_[X,Y]`, the content of Eq. (37). -/
theorem curvatureOpposite_eq (X Y Z : Matrix n n ℂ) :
    -curvatureMilnor X Y Z = (1 / 4 : ℝ) • commutator (commutator X Y) Z := by
  rw [curvatureMilnor_eq]
  simp

theorem commutator_iSx_iSy : commutator iSx iSy = (2 * Complex.I) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [commutator, pauliZ, iSx, iSy, Complex.I_mul_I, mul_assoc] <;> ring

theorem commutator_double_iSx_ne : commutator (commutator iSx iSy) iSx ≠ 0 := by
  rw [commutator_iSx_iSy, commutator_smul_left]
  intro h
  have h0 := congrFun (congrFun h 0) 1
  simp [commutator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, pauliZ, iSx,
    Complex.I_mul_I, mul_assoc] at h0
  norm_num at h0

/-- **Claim 32 holds for skew-Hermitian fields**: `⟨[X, Y], Z⟩ = -⟨Y, [X, Z]⟩` when `X` and `Y` are
skew-Hermitian, the identity behind the metric compatibility of the bracket connection on the Lie
algebra. -/
theorem claim32_skewHermitian {X Y Z : Matrix n n ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    realTrace (commutator X Y) Z = -realTrace Y (commutator X Z) := by
  have h2 := realTrace_invariant_of_skew hY hX (Z := Z)
  rw [commutator_swap Y X, realTrace_neg_left] at h2
  linarith

theorem metric_compat_skewHermitian {X Y Z : Matrix n n ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    realTrace (nabla X Y) Z + realTrace Y (nabla X Z) = 0 := by
  simp only [nabla, realTrace_smul_left, realTrace_smul_right, claim32_skewHermitian hX hY]
  ring

/-- **Sectional curvature (40) under the opposite sign convention**, for skew-Hermitian fields:
`⟨R(X,Y)X, Y⟩ = ¼ ⟨[X,Y], [X,Y]⟩ ≥ 0`. -/
theorem sectional_opposite {X Y : Matrix n n ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    realTrace (-curvatureMilnor X Y X) Y
      = (1 / 4 : ℝ) * realTrace (commutator X Y) (commutator X Y) := by
  rw [curvatureOpposite_eq, realTrace_smul_left,
    realTrace_invariant_of_skew (commutator_skewHermitian hX hY) hX]

theorem sectional_opposite_nonneg {X Y : Matrix n n ℂ} (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    0 ≤ realTrace (-curvatureMilnor X Y X) Y := by
  rw [sectional_opposite hX hY]
  exact mul_nonneg (by norm_num) (realTrace_self_nonneg _)

/-- **The Assumption-22 witness for Claim 32**: `X = e^L A₀₁`, `Y = e^L S₀₁`, `Z = e^L D₂` with
`L = (π/2) i diag(1, -1, 0, 0)`. -/
def d1 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![Complex.I, -Complex.I, 0, 0]

def a01 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![0, Complex.I, 0, 0], ![-Complex.I, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]

def d2 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal ![Complex.I, Complex.I, -2 * Complex.I, 0]

theorem exp_halfPi_d1 : NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) =
    Matrix.diagonal ![Complex.I, -Complex.I, 1, 1] := by
  have hsmul : (Real.pi / 2 : ℝ) • d1 =
      Matrix.diagonal ![((Real.pi / 2 : ℝ) : ℂ) * Complex.I, -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I), 0, 0] := by
    rw [d1, ← Matrix.diagonal_smul]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hsmul, exp_diagonal]
  ext i j
  rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      simp [Complex.exp_neg, Complex.exp_mul_I, Complex.inv_I]
  · simp [hij]

theorem claim32_witness_matrices :
    NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * a01
        = Matrix.of ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
      ∧ NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * s01
        = Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
      ∧ NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * d2
        = Matrix.diagonal ![-1, 1, -2 * Complex.I, 0] := by
  rw [exp_halfPi_d1]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, a01, s01, d2, Matrix.diagonal_apply, Complex.I_mul_I]

theorem claim32_witness_brackets :
    commutator (Matrix.of ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
        (Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
      = Matrix.of ![![-2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]
      ∧ commutator (Matrix.of ![![0, -1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]])
          (Matrix.diagonal ![-1, 1, -2 * Complex.I, 0])
        = Matrix.of ![![0, -2, 0, 0], ![2, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [commutator, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.diagonal_apply] <;> ring

/-- **Claim 32 fails for Assumption-22 elements (`e005`)**: with `L = (π/2) i diag(1, -1, 0, 0)`,
`X = e^L i(E₀₁ - E₁₀)`, `Y = e^L i(E₀₁ + E₁₀)`, `Z = e^L i diag(1, 1, -2, 0)` one has
`⟨[X, Y], Z⟩ = 2` and `⟨Y, [X, Z]⟩ = 2` for `g = Re Tr(·)/2`, so `⟨[X, Y], Z⟩ ≠ -⟨Y, [X, Z]⟩`. -/
theorem claim32_fails :
    realTrace (commutator (NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * a01)
        (NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * s01)) (NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * d2)
      = 4
      ∧ realTrace (NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * s01)
        (commutator (NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * a01)
          (NormedSpace.exp ((Real.pi / 2 : ℝ) • d1) * d2)) = 4 := by
  obtain ⟨hA, hY, hZ⟩ := claim32_witness_matrices
  obtain ⟨hb1, hb2⟩ := claim32_witness_brackets
  rw [hA, hY, hZ, hb1, hb2]
  constructor <;> simp [realTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fin.sum_univ_four] <;> ring

end Connection
/-! ## Section 5b: the Lie bracket of vector fields and Eq. (34) on `Γ(T U(M))` -/

section VectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lie bracket of vector fields `X, Y : E → E` on a normed space. -/
noncomputable def lieBracket (X Y : E → E) (p : E) : E := fderiv ℝ Y p (X p) - fderiv ℝ X p (Y p)

/-- **For vector fields the bracket is not `C^∞`-linear in the first entry**:
`[fX, Y] = f[X, Y] - (Yf) X`. -/
theorem lieBracket_smul_left {f : E → ℝ} {X Y : E → E} {df : E →L[ℝ] ℝ} {dX dY : E →L[ℝ] E}
    {p : E} (hf : HasFDerivAt f df p) (hX : HasFDerivAt X dX p) (hY : HasFDerivAt Y dY p) :
    lieBracket (fun q => f q • X q) Y p = f p • lieBracket X Y p - df (Y p) • X p := by
  have hFX : HasFDerivAt (fun q => f q • X q) (f p • dX + df.smulRight (X p)) p := hf.smul hX
  simp only [lieBracket, hFX.fderiv, hX.fderiv, hY.fderiv, Pi.smul_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.map_smul, FunLike.coe_smul]
  module

/-- The Leibniz rule in the second entry: `[X, fY] = f[X, Y] + (Xf) Y`. -/
theorem lieBracket_smul_right {f : E → ℝ} {X Y : E → E} {df : E →L[ℝ] ℝ} {dX dY : E →L[ℝ] E}
    {p : E} (hf : HasFDerivAt f df p) (hX : HasFDerivAt X dX p) (hY : HasFDerivAt Y dY p) :
    lieBracket X (fun q => f q • Y q) p = f p • lieBracket X Y p + df (X p) • Y p := by
  have hFY : HasFDerivAt (fun q => f q • Y q) (f p • dY + df.smulRight (Y p)) p := hf.smul hY
  simp only [lieBracket, hFY.fderiv, hX.fderiv, hY.fderiv, Pi.smul_apply, _root_.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.map_smul, FunLike.coe_smul]
  module

/-- **Eq. (34) is not an affine connection (`e006`)**: for the constant fields `X ≡ (1, 0)`,
`Y ≡ (0, 1)` on `ℝ²` and `f = p₂` one has `[fX, Y](0, 1) = -(1, 0)` while `[X, Y](0, 1) = 0`,
so `[fX, Y] ≠ f[X, Y]`: `∇_X Y = ½[X, Y]` is not `C^∞`-linear in `X`. -/
theorem eq34_notTensorial :
    lieBracket (E := ℝ × ℝ) (fun q => q.2 • (1, 0)) (fun _ => (0, 1)) (0, 1) = (-1, 0)
      ∧ lieBracket (E := ℝ × ℝ) (fun _ => (1, 0)) (fun _ => (0, 1)) (0, 1) = (0, 0) := by
  have hX : ∀ p : ℝ × ℝ, HasFDerivAt (fun _ : ℝ × ℝ => ((1, 0) : ℝ × ℝ))
      (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := fun p => hasFDerivAt_const _ _
  have hY : ∀ p : ℝ × ℝ, HasFDerivAt (fun _ : ℝ × ℝ => ((0, 1) : ℝ × ℝ))
      (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := fun p => hasFDerivAt_const _ _
  have hf : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    fun p => hasFDerivAt_snd (p := p)
  have hsnd : ⇑(ContinuousLinearMap.snd ℝ ℝ ℝ) = fun q : ℝ × ℝ => q.2 := rfl
  constructor
  · rw [lieBracket_smul_left (f := fun q : ℝ × ℝ => q.2) (X := fun _ : ℝ × ℝ => ((1, 0) : ℝ × ℝ))
      (Y := fun _ : ℝ × ℝ => ((0, 1) : ℝ × ℝ)) (hf (0, 1)) (hX (0, 1)) (hY (0, 1)), hsnd]
    simp [lieBracket, (hX (0, 1)).fderiv, (hY (0, 1)).fderiv]
  · have h0 : lieBracket (fun _ : ℝ × ℝ => ((1, 0) : ℝ × ℝ)) (fun _ : ℝ × ℝ => ((0, 1) : ℝ × ℝ))
        (0, 1) = 0 := by
      simp [lieBracket, (hX (0, 1)).fderiv, (hY (0, 1)).fderiv]
    exact h0

end VectorFields

/-! ## Section 6: geodesics in dimension one (Prop. 28 and Claim 35) -/

section Geodesic

/-- The geodesic equation of the metric `ρ(x) dx²` on `ℝ`:
`σ'' + (ρ' ∘ σ)/(2ρ ∘ σ) · (σ')² = 0`. -/
def Geodesic1D (ρ ρ' σ σ' σ'' : ℝ → ℝ) : Prop :=
  ∀ t, σ'' t + ρ' (σ t) / (2 * ρ (σ t)) * (σ' t) ^ 2 = 0

/-- **Geodesics have constant speed**: along a geodesic of `ρ(x) dx²` the quantity `ρ(σ) (σ')²`
is constant. -/
theorem geodesic1D_const_speed (ρ ρ' σ σ' σ'' : ℝ → ℝ) (hσ : ∀ t, HasDerivAt σ (σ' t) t)
    (hσ' : ∀ t, HasDerivAt σ' (σ'' t) t) (hρ : ∀ x, HasDerivAt ρ (ρ' x) x)
    (hg : Geodesic1D ρ ρ' σ σ' σ'') (hpos : ∀ t, 0 < ρ (σ t)) (t : ℝ) :
    HasDerivAt (fun s => ρ (σ s) * (σ' s) ^ 2) 0 t := by
  have hcomp : HasDerivAt (fun s => ρ (σ s)) (ρ' (σ t) * σ' t) t := (hρ (σ t)).comp t (hσ t)
  have hpow : HasDerivAt (fun s => (σ' s) ^ 2) (2 * σ' t * σ'' t) t := by
    convert (hσ' t).pow 2 using 1 ; ring
  convert hcomp.mul hpow using 1
  have hg' := hg t
  have hne : ρ (σ t) ≠ 0 := ne_of_gt (hpos t)
  have hne2 : (2 : ℝ) ≠ 0 := by norm_num
  field_simp at hg'
  symm
  linear_combination σ' t * hg'

/-- `pauliZ = i σ_z` is skew-Hermitian. -/
theorem pauliZ_skewHermitian : pauliZᴴ = -pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ_apply, Matrix.conjTranspose_apply]

/-- `exp((s + t) L) = exp(sL) exp(tL)` for the diagonal generator `L = i σ_z`. -/
theorem exp_pauliZ_mul (s t : ℝ) :
    NormedSpace.exp ((s : ℝ) • pauliZ) * NormedSpace.exp (t • pauliZ)
      = NormedSpace.exp ((s + t) • pauliZ) := by
  have h0 : Complex.exp (s * Complex.I) * Complex.exp (t * Complex.I)
      = Complex.exp ((s + t) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have h1 : Complex.exp (-(s * Complex.I)) * Complex.exp (-(t * Complex.I))
      = Complex.exp (-((s + t) * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [exp_smul_pauliZ, exp_smul_pauliZ, exp_smul_pauliZ, Matrix.diagonal_mul_diagonal]
  refine congrArg _ (funext fun i => ?_)
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- `(exp(s L))ᴴ = exp(-sL)` for the skew-Hermitian `L = i σ_z`. -/
theorem exp_pauliZ_conjTranspose (s : ℝ) :
    (NormedSpace.exp (s • pauliZ))ᴴ = NormedSpace.exp ((-s : ℝ) • pauliZ) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, pauliZ_skewHermitian, star_trivial,
    smul_neg, ← neg_smul]

/-- The one-parameter subgroup of a skew-Hermitian generator is unitary: `Eᴴ E = 1`. -/
theorem exp_pauliZ_star_mul (s : ℝ) :
    (NormedSpace.exp (s • pauliZ))ᴴ * NormedSpace.exp (s • pauliZ) = 1 := by
  rw [exp_pauliZ_conjTranspose, exp_pauliZ_mul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- If `Eᴴ E = 1` then `(E A)ᴴ (E A) = Aᴴ A`: the trace form is constant along a unitary
one-parameter subgroup. -/
theorem conjTranspose_mul_self_of_star_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    {A E : Matrix n n ℂ} (hE : Eᴴ * E = 1) : (E * A)ᴴ * (E * A) = Aᴴ * A := by
  calc (E * A)ᴴ * (E * A) = (Aᴴ * Eᴴ) * (E * A) := by rw [Matrix.conjTranspose_mul]
    _ = Aᴴ * ((Eᴴ * E) * A) := by noncomm_ring
    _ = Aᴴ * A := by rw [hE, one_mul]

theorem realTrace_pauliZ : realTrace pauliZ pauliZ = 2 := by
  simp [realTrace, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, pauliZ, Complex.I_mul_I]
  ring

/-- **The trace form is constant along the subgroup** `exp(θ L)`, `L = i σ_z`:
`⟨e^{sL} L, e^{sL} L⟩ = ⟨L, L⟩ = 2`. -/
theorem realTrace_exp_pauliZ_mul (s : ℝ) :
    realTrace (NormedSpace.exp (s • pauliZ) * pauliZ) (NormedSpace.exp (s • pauliZ) * pauliZ)
      = 2 := by
  have h := conjTranspose_mul_self_of_star_mul_self (A := pauliZ) (E := NormedSpace.exp (s • pauliZ))
    (exp_pauliZ_star_mul s)
  have h' : realTrace (NormedSpace.exp (s • pauliZ) * pauliZ) (NormedSpace.exp (s • pauliZ) * pauliZ)
      = realTrace pauliZ pauliZ := by simp only [realTrace, h]
  rw [h', realTrace_pauliZ]

/-- The velocity of the curve `t ↦ exp((t + t³) L)`, `L = i σ_z`: `(1 + 3t²) e^{(t + t³) L} L`. -/
noncomputable def cubicAngleVel (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 + 3 * t ^ 2 : ℝ) • (NormedSpace.exp ((t + t ^ 3 : ℝ) • pauliZ) * pauliZ)

theorem cubicAngleVel_hasMatDerivAt (t : ℝ) :
    HasMatDerivAt (fun s => NormedSpace.exp ((s + s ^ 3 : ℝ) • pauliZ)) (cubicAngleVel t) t := by
  have hg : HasDerivAt (fun s => s + s ^ 3) (1 + 3 * t ^ 2) t :=
    (hasDerivAt_id t).add (hasDerivAt_pow 3 t)
  exact exp_pauliZ_hasMatDerivAt (fun s => s + s ^ 3) (fun s => 1 + 3 * s ^ 2) t hg

/-- **The metric along the cubic-angle curve** (the pullback metric of `U(M) ⊂ SU(2)` up to
the constant `⟨L, L⟩ = 2`): `Re Tr(U'(t), U'(t)) = 2(1 + 3t²)²`, so the speed is not constant. -/
theorem cubicAngle_metric (t : ℝ) :
    realTrace (cubicAngleVel t) (cubicAngleVel t) = 2 * (1 + 3 * t ^ 2) ^ 2 := by
  rw [cubicAngleVel, realTrace_smul_left, realTrace_smul_right, realTrace_exp_pauliZ_mul]
  ring

/-- **Prop. 28 fails (`e008`)**: for the feature map `U(t) = exp((t + t³) L)` (smooth and injective,
Assumption 4) the pullback metric of `U(M)` is `ρ(t) = (1 + 3t²)² dt²` with `ρ'(1/2) = 21/2 ≠ 0`.
The image of the Euclidean geodesic `γ(t) = t` violates the geodesic equation at `t = 1/2`, so
geodesics of `M` need not be geodesics of `U(M)`. -/
theorem prop28_fails :
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 + 3 * s ^ 2) ^ 2) (12 * t * (1 + 3 * t ^ 2)) t)
      ∧ ¬ Geodesic1D (fun s : ℝ => (1 + 3 * s ^ 2) ^ 2) (fun t : ℝ => 12 * t * (1 + 3 * t ^ 2))
            (fun t : ℝ => t) (fun _ : ℝ => 1) (fun _ : ℝ => 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (1 + 3 * s ^ 2) ^ 2) (12 * t * (1 + 3 * t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s => 1 + 3 * s ^ 2) (6 * t) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_pow 2 t).const_mul (3 : ℝ)) using 1 ;
        ring
    convert h1.pow 2 using 1 ; ring
  refine ⟨hderiv, ?_⟩
  intro hgeo
  have h := hgeo (1 / 2 : ℝ)
  norm_num at h

/-- **Claim 35's `X g(X, Y) = 0` fails (`e007`)**: on the one-dimensional `U(M)` of the
cubic-angle map, with `X = U'` the velocity field, `g(X, X)(t) = (1 + 3t²)²` and
`(X g(X, X))(1/2) = 21/2 ≠ 0`. -/
theorem claim35_fails :
    deriv (fun t => realTrace (cubicAngleVel t) (cubicAngleVel t) / 2) (1 / 2) ≠ 0 := by
  have heq : (fun t => realTrace (cubicAngleVel t) (cubicAngleVel t) / 2)
      = fun t => (1 + 3 * t ^ 2) ^ 2 := by
    funext t
    rw [cubicAngle_metric]
    ring
  rw [heq, (prop28_fails.1 (1 / 2 : ℝ)).deriv]
  norm_num

end Geodesic

/-! ## Section 7: the volume element (49) and the energy density (51) -/

section Volume

/-- The frame `iσ_x, iσ_y` of `su(2)` is orthonormal for `g = Re Tr(·,·)/2`. -/
theorem frame_orthonormal :
    realTrace iSx iSx = 2 ∧ realTrace iSy iSy = 2 ∧ realTrace iSx iSy = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [realTrace, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, iSx, iSy,
      Matrix.conjTranspose_apply, Complex.I_mul_I] <;> ring

/-- **Eq. (49) is not the volume element (`e009`)**: for `dU = 3E₁ + 4E₂` with the orthonormal
frame above the induced length element is `√(g(dU, dU)) = 5`, while the product of sums (49)
gives `3 · 4 = 12`. -/
theorem volume49_fails :
    Real.sqrt (realTrace ((3 : ℝ) • iSx + (4 : ℝ) • iSy) ((3 : ℝ) • iSx + (4 : ℝ) • iSy) / 2) = 5
      ∧ (3 * 4 : ℝ) = 12 := by
  obtain ⟨h1, h2, h3⟩ := frame_orthonormal
  have h : realTrace ((3 : ℝ) • iSx + (4 : ℝ) • iSy) ((3 : ℝ) • iSx + (4 : ℝ) • iSy) = 50 := by
    simp only [realTrace_add_left, realTrace_add_right, realTrace_smul_left, realTrace_smul_right,
      h1, h2, h3, realTrace_symm iSy iSx]
    ring
  refine ⟨?_, by norm_num⟩
  rw [h, show (50 : ℝ) / 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The energy density (51) of the cubic-angle map** for the Euclidean metric on `M`:
`e(U)(t) = ½ g(U'(t), U'(t)) = (1 + 3t²)²`, the standard formula; it is not constant. -/
theorem cubicAngle_energy_density (t : ℝ) :
    realTrace (cubicAngleVel t) (cubicAngleVel t) / 2 = (1 + 3 * t ^ 2) ^ 2 := by
  rw [cubicAngle_metric]
  ring

end Volume

end QatlibQuantumMachineLearning.Papers.GeodQFM25
