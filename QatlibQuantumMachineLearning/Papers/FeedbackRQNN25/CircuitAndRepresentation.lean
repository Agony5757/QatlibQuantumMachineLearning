module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Recurrent Quantum Neural Network Circuit, Exact Representation, and Fourier Approximation

Formalizes Sections 3 and 4.1 (Propositions 4.1, 4.2, Corollary 4.3, Proposition 4.4,
Corollary 4.5, and Appendices B.1–B.5) of:
  L. Gonon, R. Martínez-Peña, and J.-P. Ortega,
  "Feedback-driven recurrent quantum neural network universality",
  arXiv:2506.16332v2 (2026).

Also documents and proves two source errata with exact repairs:
- **Erratum `e001`** (p. 5, p. 7): the printed qubit count `⌈log₂(2n)⌉` strictly undercounts
  the `4n`-dimensional block-diagonal register for every `n ≥ 1` (`2^⌈log₂(2n)⌉ < 4n`);
  the exact minimum qubit count is `⌈log₂(4n)⌉ = 2 + ⌈log₂(n)⌉`.
- **Erratum `e002`** (Appendix B.2, Eq. (22), p. 18): the Bernoulli split
  `P(Zᵢ = 1) = ‖Re F̂ⱼ‖₁ / ‖F̂ⱼ‖₁`, `P(Zᵢ = 0) = ‖Im F̂ⱼ‖₁ / ‖F̂ⱼ‖₁` sums strictly above `1`
  whenever both real and imaginary parts have positive mass; replacing it by the
  polar-sign-folded importance sampler `Wᵢ = s(ξ) ‖F̂ⱼ‖₁`, `Bᵢ ∈ [-π/2, π/2]` repairs
  Proposition 4.2, Corollary 4.3, and Proposition 4.4 with the exact stated constants.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.FeedbackRQNN25

open scoped Matrix ComplexConjugate BigOperators

/-! ## Section 1: Single-qubit gates and Section 3 gate-folding identity -/

/-- Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]`. -/
noncomputable def hadamardGate : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- Single-qubit `Z`-rotation `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})`. -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * ((θ : ℂ) / 2)), 0;
     0, Complex.exp (Complex.I * ((θ : ℂ) / 2))]

/-- Single-qubit `X`-rotation `R_x(θ) = [[cos(θ/2), -i sin(θ/2)], [-i sin(θ/2), cos(θ/2)]]`. -/
noncomputable def rxGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -Complex.I * (Real.sin (θ / 2) : ℂ);
     -Complex.I * (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- Single-qubit `Y`-rotation `R_y(θ) = [[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
noncomputable def ryGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ);
     (Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)]

/-- `R_z` is a one-parameter group: `R_z(α) R_z(β) = R_z(α + β)`. -/
theorem rzGate_mul (α β : ℝ) : rzGate α * rzGate β = rzGate (α + β) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rzGate, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · congr 1; ring
  · congr 1; ring

/-- Product of `m` sequential `R_z` rotations folds into a single `R_z` of the summed angles. -/
theorem rzGate_list_prod (angles : List ℝ) :
    (angles.map rzGate).prod = rzGate angles.sum := by
  induction angles with
  | nil =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [rzGate]
  | cons a rest ih =>
    simp [List.prod_cons, ih, rzGate_mul]

/-- Section 3 gate-folding identity: `H R_z(θ) H = R_x(θ)`. -/
theorem hadamard_rz_hadamard_eq_rx (θ : ℝ) :
    hadamardGate * rzGate θ * hadamardGate = rxGate θ := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcos : Complex.cos ((θ : ℂ) / 2) =
      (Complex.exp (Complex.I * ((θ : ℂ) / 2)) + Complex.exp (-(Complex.I * ((θ : ℂ) / 2)))) / 2 := by
    rw [Complex.cos]
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  have hsin : -(Complex.I * Complex.sin ((θ : ℂ) / 2)) =
      (Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) - Complex.exp (Complex.I * ((θ : ℂ) / 2))) / 2 := by
    rw [Complex.sin]
    have h1 : ((θ : ℂ) / 2) * Complex.I = Complex.I * ((θ : ℂ) / 2) := by ring
    have h2 : -((θ : ℂ) / 2) * Complex.I = -(Complex.I * ((θ : ℂ) / 2)) := by ring
    rw [h1, h2]
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      -((Complex.exp (-(Complex.I * ((θ : ℂ) / 2))) - Complex.exp (Complex.I * ((θ : ℂ) / 2))) / 2) * hi
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardGate, rzGate, rxGate, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hcos]; linear_combination
      (Complex.exp (-(Complex.I * (↑θ / 2))) + Complex.exp (Complex.I * (↑θ / 2))) * hsq
  · rw [hsin]; linear_combination
      (Complex.exp (-(Complex.I * (↑θ / 2))) - Complex.exp (Complex.I * (↑θ / 2))) * hsq
  · rw [hsin]; linear_combination
      (Complex.exp (-(Complex.I * (↑θ / 2))) - Complex.exp (Complex.I * (↑θ / 2))) * hsq
  · rw [hcos]; linear_combination
      (Complex.exp (-(Complex.I * (↑θ / 2))) + Complex.exp (Complex.I * (↑θ / 2))) * hsq

/-- `R_x(θ)` is unitary: `R_x(θ) R_x(θ)ᴴ = 1`. -/
theorem rxGate_unitary (θ : ℝ) : rxGate θ * (rxGate θ)ᴴ = 1 := by
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [rxGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.zero_eta,
      Fin.mk_one, Fin.reduceEq, Complex.star_def, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
  · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * hi
  · ring
  · ring
  · linear_combination htrig - (Real.sin (θ / 2) : ℂ) ^ 2 * hi

/-- `R_y(θ)` is unitary: `R_y(θ) R_y(θ)ᴴ = 1`. -/
theorem ryGate_unitary (θ : ℝ) : ryGate θ * (ryGate θ)ᴴ = 1 := by
  have htrig : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ryGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.zero_eta,
      Fin.mk_one, Fin.reduceEq, Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination htrig
  · ring
  · ring
  · linear_combination htrig

/-! ## Section 2: Block-diagonal RQNN circuit, Proposition 4.1, and Erratum `e001` -/

/-- Parameters `(aⁱ, bⁱ, γⁱ)` of one `4 × 4` controlled block `Ū⁽ⁱ⁾ = U₁⁽ⁱ⁾ ⊗ U₂⁽ⁱ⁾`
for an input `(x, z) ∈ ℝᵐ` (where `m = N + d`). -/
structure RQNNBlockParam (m : ℕ) where
  a : Fin m → ℝ
  b : ℝ
  γ : ℝ

/-- Circuit parameters `θʲ = (aⁱʲ, bⁱʲ, γⁱʲ)_{i=1}^n` for one RQNN output component. -/
abbrev RQNNComponentParam (n m : ℕ) := Fin n → RQNNBlockParam m

/-- Affine phase `δⁱ(y) = -(bⁱ + aⁱ · y)` entering `U₁⁽ⁱ⁾(y) = R_x(δⁱ(y))`. -/
def blockPhase {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ) : ℝ :=
  -(p.b + ∑ k : Fin m, p.a k * y k)

/-- Two-qubit `4 × 4` block gate `Ū⁽ⁱ⁾(y) = U₁⁽ⁱ⁾(y) ⊗ U₂⁽ⁱ⁾ = R_x(δⁱ(y)) ⊗ R_y(γⁱ)`. -/
noncomputable def blockGate4 {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.kroneckerMap (· * ·) (rxGate (blockPhase p y)) (ryGate p.γ)

/-- Each `4 × 4` block `Ū⁽ⁱ⁾(y)` is unitary. -/
theorem blockGate4_unitary {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ) :
    blockGate4 p y * (blockGate4 p y)ᴴ = 1 := by
  unfold blockGate4
  have hct : (Matrix.kroneckerMap (· * ·) (rxGate (blockPhase p y)) (ryGate p.γ))ᴴ =
      Matrix.kroneckerMap (· * ·) (rxGate (blockPhase p y))ᴴ (ryGate p.γ)ᴴ := by
    ext ⟨i1, i2⟩ ⟨j1, j2⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [hct, ← Matrix.mul_kronecker_mul, rxGate_unitary, ryGate_unitary, Matrix.one_kronecker_one]

/-- Output amplitude `⟨q | Ū⁽ⁱ⁾(y) | 00⟩` of the `i`-th two-qubit block on outcome
`q ∈ Fin 2 × Fin 2` (`(0,0)=|00⟩`, `(0,1)=|01⟩`, `(1,0)=|10⟩`, `(1,1)=|11⟩`). -/
noncomputable def blockOutcomeAmp {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ)
    (q : Fin 2 × Fin 2) : ℂ :=
  blockGate4 p y q (0, 0)

/-- Eq. (2): measurement probability `P_m^{n,θ}(y) = (1/n) ∑_{i=1}^n |⟨m | U₁⁽ⁱ⁾(y)|0⟩ ⊗ U₂⁽ⁱ⁾|0⟩|²`. -/
noncomputable def circuitProb {n m : ℕ} (θ : RQNNComponentParam n m) (y : Fin m → ℝ)
    (q : Fin 2 × Fin 2) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, ‖blockOutcomeAmp (θ i) y q‖ ^ 2

/-- Eq. (3): `j`-th RQNN component map `F̄_{R,j}^{n,θ}(y) = R - 2R [P₁^{n,θ}(y) + P₂^{n,θ}(y)]`,
where outcome `1` is `(0, 1) = |01⟩` and outcome `2` is `(1, 0) = |10⟩`. -/
noncomputable def rqnnComponent {n m : ℕ} (R : ℝ) (θ : RQNNComponentParam n m)
    (y : Fin m → ℝ) : ℝ :=
  R - 2 * R * (circuitProb θ y (0, 1) + circuitProb θ y (1, 0))

private theorem norm_sq_blockOutcomeAmp_01 {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ) :
    ‖blockOutcomeAmp p y (0, 1)‖ ^ 2 =
      Real.cos ((p.b + ∑ k : Fin m, p.a k * y k) / 2) ^ 2 * Real.sin (p.γ / 2) ^ 2 := by
  have h01 : blockOutcomeAmp p y (0, 1) =
      ((Real.cos (blockPhase p y / 2) * Real.sin (p.γ / 2) : ℝ) : ℂ) := by
    simp [blockOutcomeAmp, blockGate4, rxGate, ryGate, Matrix.kroneckerMap_apply]
  rw [h01, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have hcos : Real.cos (blockPhase p y / 2) =
      Real.cos ((p.b + ∑ k : Fin m, p.a k * y k) / 2) := by
    unfold blockPhase; rw [neg_div, Real.cos_neg]
  rw [hcos]

private theorem norm_sq_blockOutcomeAmp_10 {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ) :
    ‖blockOutcomeAmp p y (1, 0)‖ ^ 2 =
      Real.sin ((p.b + ∑ k : Fin m, p.a k * y k) / 2) ^ 2 * Real.cos (p.γ / 2) ^ 2 := by
  have h10 : blockOutcomeAmp p y (1, 0) =
      -Complex.I * ((Real.sin (blockPhase p y / 2) * Real.cos (p.γ / 2) : ℝ) : ℂ) := by
    simp [blockOutcomeAmp, blockGate4, rxGate, ryGate, Matrix.kroneckerMap_apply]
    ring
  rw [h10, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow]
  have hsin : Real.sin (blockPhase p y / 2) ^ 2 =
      Real.sin ((p.b + ∑ k : Fin m, p.a k * y k) / 2) ^ 2 := by
    unfold blockPhase; rw [neg_div, Real.sin_neg, neg_sq]
  rw [hsin]

private theorem norm_sq_blockOutcomeAmp_00 {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ) :
    ‖blockOutcomeAmp p y (0, 0)‖ ^ 2 =
      Real.cos ((p.b + ∑ k : Fin m, p.a k * y k) / 2) ^ 2 * Real.cos (p.γ / 2) ^ 2 := by
  have h00 : blockOutcomeAmp p y (0, 0) =
      ((Real.cos (blockPhase p y / 2) * Real.cos (p.γ / 2) : ℝ) : ℂ) := by
    simp [blockOutcomeAmp, blockGate4, rxGate, ryGate, Matrix.kroneckerMap_apply]
  rw [h00, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  have hcos : Real.cos (blockPhase p y / 2) =
      Real.cos ((p.b + ∑ k : Fin m, p.a k * y k) / 2) := by
    unfold blockPhase; rw [neg_div, Real.cos_neg]
  rw [hcos]

private theorem norm_sq_blockOutcomeAmp_11 {m : ℕ} (p : RQNNBlockParam m) (y : Fin m → ℝ) :
    ‖blockOutcomeAmp p y (1, 1)‖ ^ 2 =
      Real.sin ((p.b + ∑ k : Fin m, p.a k * y k) / 2) ^ 2 * Real.sin (p.γ / 2) ^ 2 := by
  have h11 : blockOutcomeAmp p y (1, 1) =
      -Complex.I * ((Real.sin (blockPhase p y / 2) * Real.sin (p.γ / 2) : ℝ) : ℂ) := by
    simp [blockOutcomeAmp, blockGate4, rxGate, ryGate, Matrix.kroneckerMap_apply]
    ring
  rw [h11, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow]
  have hsin : Real.sin (blockPhase p y / 2) ^ 2 =
      Real.sin ((p.b + ∑ k : Fin m, p.a k * y k) / 2) ^ 2 := by
    unfold blockPhase; rw [neg_div, Real.sin_neg, neg_sq]
  rw [hsin]

/-- The four measurement probabilities Eq. (2) are nonnegative and sum to `1` for `n > 0`. -/
theorem circuitProb_nonneg {n m : ℕ} (θ : RQNNComponentParam n m) (y : Fin m → ℝ)
    (q : Fin 2 × Fin 2) : 0 ≤ circuitProb θ y q := by
  unfold circuitProb
  positivity

theorem circuitProb_sum_one {n m : ℕ} (hn : 0 < n) (θ : RQNNComponentParam n m)
    (y : Fin m → ℝ) :
    ∑ q : Fin 2 × Fin 2, circuitProb θ y q = 1 := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold circuitProb
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hblk : ∀ i : Fin n, ∑ q : Fin 2 × Fin 2, ‖blockOutcomeAmp (θ i) y q‖ ^ 2 = 1 := by
    intro i
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, norm_sq_blockOutcomeAmp_00, norm_sq_blockOutcomeAmp_01,
      norm_sq_blockOutcomeAmp_10, norm_sq_blockOutcomeAmp_11]
    set α := ((θ i).b + ∑ k : Fin m, (θ i).a k * y k) / 2
    set β := (θ i).γ / 2
    have h1 := Real.cos_sq_add_sin_sq α
    have h2 := Real.cos_sq_add_sin_sq β
    nlinarith
  simp [hblk, hnR]

/-- **Proposition 4.1 (Eq. (7), p. 7 & Appendix B.1)**:
For any `n > 0`, `R : ℝ`, `θ`, and `y ∈ ℝᵐ`, the RQNN component map Eq. (3) has the exact
cosine-average representation
  `F̄_{R,j}^{n,θ}(y) = (1/n) ∑_{i=1}^n R cos(γⁱ) cos(bⁱ + aⁱ · y)`. -/
theorem prop_4_1_rqnn_representation {n m : ℕ} (hn : 0 < n) (R : ℝ)
    (θ : RQNNComponentParam n m) (y : Fin m → ℝ) :
    rqnnComponent R θ y =
      (1 / (n : ℝ)) * ∑ i : Fin n,
        R * Real.cos (θ i).γ * Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  unfold rqnnComponent circuitProb
  have h1 : ∀ i : Fin n,
      1 - 2 * (‖blockOutcomeAmp (θ i) y (0, 1)‖ ^ 2 + ‖blockOutcomeAmp (θ i) y (1, 0)‖ ^ 2) =
        Real.cos (θ i).γ * Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k) := by
    intro i
    rw [norm_sq_blockOutcomeAmp_01, norm_sq_blockOutcomeAmp_10]
    set α := (θ i).b + ∑ k : Fin m, (θ i).a k * y k
    set β := (θ i).γ
    have hca : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
      have := Real.cos_two_mul' (α / 2)
      rwa [show 2 * (α / 2) = α by ring] at this
    have hcb : Real.cos β = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := by
      have := Real.cos_two_mul' (β / 2)
      rwa [show 2 * (β / 2) = β by ring] at this
    have hsa := Real.cos_sq_add_sin_sq (α / 2)
    have hsb := Real.cos_sq_add_sin_sq (β / 2)
    rw [hca, hcb]
    nlinarith
  calc
    R - 2 * R * ((1 / (n : ℝ)) * ∑ i : Fin n, ‖blockOutcomeAmp (θ i) y (0, 1)‖ ^ 2 +
        (1 / (n : ℝ)) * ∑ i : Fin n, ‖blockOutcomeAmp (θ i) y (1, 0)‖ ^ 2)
        = (1 / (n : ℝ)) * ∑ i : Fin n, R *
            (1 - 2 * (‖blockOutcomeAmp (θ i) y (0, 1)‖ ^ 2 +
              ‖blockOutcomeAmp (θ i) y (1, 0)‖ ^ 2)) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          simp only [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          field_simp [hnR]
    _ = (1 / (n : ℝ)) * ∑ i : Fin n,
          R * Real.cos (θ i).γ * Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k) := by
          congr 1; apply Finset.sum_congr rfl; intro i _; rw [h1 i]; ring

/-- Closed-form `k`-th partial derivative of `F̄_R^{n,θ}` (matching Eq. (20)/(25)). -/
noncomputable def rqnnComponentPartial {n m : ℕ} (R : ℝ) (θ : RQNNComponentParam n m)
    (k : Fin m) (y : Fin m → ℝ) : ℝ :=
  -(1 / (n : ℝ)) * ∑ i : Fin n,
    R * Real.cos (θ i).γ * (θ i).a k * Real.sin ((θ i).b + ∑ l : Fin m, (θ i).a l * y l)

/-- Exact coordinate derivative of `rqnnComponent`: differentiating `t ↦ F̄_R^{n,θ}(Function.update y k t)`
at `t = y k` equals `rqnnComponentPartial R θ k y`. -/
theorem rqnnComponent_hasDerivAt_coord {n m : ℕ} (hn : 0 < n) (R : ℝ)
    (θ : RQNNComponentParam n m) (y : Fin m → ℝ) (k : Fin m) :
    HasDerivAt (fun t : ℝ => rqnnComponent R θ (Function.update y k t))
      (rqnnComponentPartial R θ k y) (y k) := by
  have hfun : (fun t : ℝ => rqnnComponent R θ (Function.update y k t)) =
      fun t : ℝ => (1 / (n : ℝ)) * ∑ i : Fin n,
        R * Real.cos (θ i).γ *
          Real.cos ((θ i).b + ∑ l : Fin m, (θ i).a l * Function.update y k t l) := by
    ext t; exact prop_4_1_rqnn_representation hn R θ (Function.update y k t)
  rw [hfun]
  have hterm : ∀ i : Fin n,
      HasDerivAt (fun t : ℝ => R * Real.cos (θ i).γ *
          Real.cos ((θ i).b + ∑ l : Fin m, (θ i).a l * Function.update y k t l))
        (-(R * Real.cos (θ i).γ * (θ i).a k *
          Real.sin ((θ i).b + ∑ l : Fin m, (θ i).a l * y l))) (y k) := by
    intro i
    have hsum : HasDerivAt
        (fun t : ℝ => (θ i).b + ∑ l : Fin m, (θ i).a l * Function.update y k t l)
        ((θ i).a k) (y k) := by
      have hcoord : ∀ l : Fin m,
          HasDerivAt (fun t : ℝ => (θ i).a l * Function.update y k t l)
            (if l = k then (θ i).a k else 0) (y k) := by
        intro l
        by_cases hlk : l = k
        · subst hlk
          simp only [Function.update_self, ↓reduceIte]
          simpa using (hasDerivAt_id (y l)).const_mul ((θ i).a l)
        · simp only [hlk, ↓reduceIte]
          have hconst : (fun t : ℝ => (θ i).a l * Function.update y k t l) =
              fun _ => (θ i).a l * y l := by
            ext t; simp [Function.update_of_ne hlk]
          rw [hconst]
          exact hasDerivAt_const (y k) _
      have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => hcoord l)
      simpa using hs.const_add (θ i).b
    have hval : (θ i).b + ∑ l : Fin m, (θ i).a l * Function.update y k (y k) l =
        (θ i).b + ∑ l : Fin m, (θ i).a l * y l := by
      simp [Function.update_eq_self]
    have hcos := (Real.hasDerivAt_cos _).comp (y k) hsum
    rw [hval] at hcos
    exact (hcos.const_mul (R * Real.cos (θ i).γ)).congr_deriv (by ring)
  have hsum_all := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)
  convert hsum_all.const_mul (1 / (n : ℝ)) using 1
  unfold rqnnComponentPartial
  rw [Finset.sum_neg_distrib]
  ring

/-- Every RQNN component output is uniformly bounded in `[-R, R]` whenever `R ≥ 0` and `n > 0`. -/
theorem rqnnComponent_abs_le {n m : ℕ} (hn : 0 < n) {R : ℝ} (hR : 0 ≤ R)
    (θ : RQNNComponentParam n m) (y : Fin m → ℝ) :
    |rqnnComponent R θ y| ≤ R := by
  rw [prop_4_1_rqnn_representation hn R θ y]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
  have htri : |∑ i : Fin n, R * Real.cos (θ i).γ *
      Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k)| ≤
      ∑ i : Fin n, R := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, abs_mul, abs_of_nonneg hR]
    have hc1 : |Real.cos (θ i).γ| ≤ 1 := Real.abs_cos_le_one _
    have hc2 : |Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k)| ≤ 1 := Real.abs_cos_le_one _
    have hprod : |Real.cos (θ i).γ| * |Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k)| ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hc2 (abs_nonneg _)) (by linarith)
    calc
      R * |Real.cos (θ i).γ| * |Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k)|
        = R * (|Real.cos (θ i).γ| * |Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k)|) := by ring
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left hprod hR
      _ = R := mul_one R
  calc
    (1 / (n : ℝ)) * |∑ i : Fin n, R * Real.cos (θ i).γ *
        Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k)|
      ≤ (1 / (n : ℝ)) * ∑ _i : Fin n, R := by
        exact mul_le_mul_of_nonneg_left htri (by positivity)
    _ = R := by
        simp [Finset.sum_const, nsmul_eq_mul]
        field_simp [ne_of_gt hnpos]

/-- **Amplitude scaling / padding lemma (Appendix C.3, p. 25)**:
Any RQNN component with `(R₀, n₀)` (`0 < R₀`, `0 < n₀ ≤ n`) can be realized verbatim by an
RQNN component with `(R, n)` whenever `R₀ * n ≤ R * n₀` (i.e., `R ≥ (n / n₀) * R₀`), by scaling
`cos(γⁱ)` by `(R₀ * n) / (R * n₀) ≤ 1` on the first `n₀` blocks and setting `γⁱ = π / 2`
(so `cos γⁱ = 0`) on the surplus blocks `i ≥ n₀`. -/
theorem rqnnComponent_align_R_n {n₀ n m : ℕ} (hn₀ : 0 < n₀) (hn : n₀ ≤ n)
    {R₀ R : ℝ} (hR₀ : 0 < R₀) (hR : R₀ * (n : ℝ) ≤ R * (n₀ : ℝ))
    (θ₀ : RQNNComponentParam n₀ m) :
    ∃ θ : RQNNComponentParam n m, ∀ y : Fin m → ℝ,
      rqnnComponent R θ y = rqnnComponent R₀ θ₀ y := by
  have hn_pos : 0 < n := lt_of_lt_of_le hn₀ hn
  have hR_pos : 0 < R := by
    have h1 : (0 : ℝ) < R₀ * (n : ℝ) := by positivity
    have h2 : (0 : ℝ) < R * (n₀ : ℝ) := lt_of_lt_of_le h1 hR
    have hn0_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
    nlinarith
  have hscale_pos : 0 ≤ (R₀ * (n : ℝ)) / (R * (n₀ : ℝ)) := by positivity
  have hscale_le : (R₀ * (n : ℝ)) / (R * (n₀ : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact hR
  let θ : RQNNComponentParam n m := fun i =>
    if h : i.1 < n₀ then
      let p := θ₀ ⟨i.1, h⟩
      { a := p.a
        b := p.b
        γ := Real.arccos (((R₀ * (n : ℝ)) / (R * (n₀ : ℝ))) * Real.cos p.γ) }
    else
      { a := fun _ => 0, b := 0, γ := Real.pi / 2 }
  refine ⟨θ, fun y => ?_⟩
  rw [prop_4_1_rqnn_representation hn_pos R θ y, prop_4_1_rqnn_representation hn₀ R₀ θ₀ y]
  have hRne : R ≠ 0 := ne_of_gt hR_pos
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have hn0ne : (n₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₀)
  have hsplit : ∑ i : Fin n,
      R * Real.cos (θ i).γ * Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k) =
      ∑ j : Fin n₀,
        (R₀ * (n : ℝ) / (n₀ : ℝ)) * Real.cos (θ₀ j).γ *
          Real.cos ((θ₀ j).b + ∑ k : Fin m, (θ₀ j).a k * y k) := by
    let emb : Fin n₀ ↪ Fin n := Fin.castLEEmb hn
    have hcompl : ∀ i : Fin n, i ∉ Finset.univ.map emb →
        R * Real.cos (θ i).γ * Real.cos ((θ i).b + ∑ k : Fin m, (θ i).a k * y k) = 0 := by
      intro i hi
      have hnotlt : ¬ i.1 < n₀ := by
        intro hlt
        apply hi
        rw [Finset.mem_map]
        exact ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      simp [θ, hnotlt, Real.cos_pi_div_two]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      (fun i _ hi => hcompl i hi), Finset.sum_map]
    apply Finset.sum_congr rfl
    intro j _
    have hlt : (emb j).1 < n₀ := j.2
    have hθj : θ (emb j) =
        { a := (θ₀ j).a
          b := (θ₀ j).b
          γ := Real.arccos (((R₀ * (n : ℝ)) / (R * (n₀ : ℝ))) * Real.cos (θ₀ j).γ) } := by
      simp only [θ, hlt, ↓reduceDIte]
      rfl
    rw [hθj]
    have hmem : -1 ≤ ((R₀ * (n : ℝ)) / (R * (n₀ : ℝ))) * Real.cos (θ₀ j).γ ∧
        ((R₀ * (n : ℝ)) / (R * (n₀ : ℝ))) * Real.cos (θ₀ j).γ ≤ 1 := by
      have hc := Real.abs_cos_le_one (θ₀ j).γ
      rw [abs_le] at hc
      constructor <;> nlinarith
    rw [Real.cos_arccos hmem.1 hmem.2]
    field_simp [hRne, hn0ne]
  rw [hsplit]
  calc
    (1 / (n : ℝ)) * ∑ j : Fin n₀,
        (R₀ * (n : ℝ) / (n₀ : ℝ)) * Real.cos (θ₀ j).γ *
          Real.cos ((θ₀ j).b + ∑ k : Fin m, (θ₀ j).a k * y k)
      = (1 / (n : ℝ)) * ∑ j : Fin n₀,
          ((n : ℝ) / (n₀ : ℝ)) * (R₀ * Real.cos (θ₀ j).γ *
            Real.cos ((θ₀ j).b + ∑ k : Fin m, (θ₀ j).a k * y k)) := by
        congr 1; apply Finset.sum_congr rfl; intro j _; ring
    _ = (1 / (n₀ : ℝ)) * ∑ j : Fin n₀,
          R₀ * Real.cos (θ₀ j).γ * Real.cos ((θ₀ j).b + ∑ k : Fin m, (θ₀ j).a k * y k) := by
        rw [← Finset.mul_sum]; field_simp [hnne, hn0ne]

/-- **Erratum `e001` (p. 5 & p. 7)**:
The printed qubit count `n̄ = ⌈log₂(2n)⌉` strictly undercounts the `4n`-dimensional block-diagonal
register for EVERY `n ≥ 1`, because `2 ^ ⌈log₂(2n)⌉ < 4n`. -/
theorem erratum_e001_printed_qubit_count_undercounts (n : ℕ) (hn : 1 ≤ n) :
    2 ^ Nat.clog 2 (2 * n) < 4 * n := by
  have h2n : 2 ≤ 2 * n := by omega
  have hclog_pos : 1 ≤ Nat.clog 2 (2 * n) := by
    have : 0 < Nat.clog 2 (2 * n) := Nat.clog_pos (by norm_num) (by omega)
    omega
  have hlt : 2 ^ (Nat.clog 2 (2 * n) - 1) < 2 * n :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hpow : 2 ^ Nat.clog 2 (2 * n) = 2 * 2 ^ (Nat.clog 2 (2 * n) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hclog_pos, pow_succ, mul_comm]
  omega

/-- Concrete `n = 2` witness for Erratum `e001`: `⌈log₂(2·2)⌉ = 2` gives only `2² = 4 < 8 = 4·2`
dimensions, whereas the true minimum qubit count is `⌈log₂(4·2)⌉ = 3` (`2³ = 8`). -/
theorem erratum_e001_concrete_witness_n2 :
    2 ^ Nat.clog 2 (2 * 2) = 4 ∧ 4 < 4 * 2 ∧ Nat.clog 2 (4 * 2) = 3 ∧ 2 ^ 3 = 4 * 2 := by
  decide

/-- **Repaired qubit count for Section 3**:
The smallest power of `2` at least `4n` has exponent `n̄ = ⌈log₂(4n)⌉ = 2 + ⌈log₂(n)⌉`,
with padding `n₀ = 4κ` where `κ = 2 ^ ⌈log₂(n)⌉ - n`. -/
theorem erratum_e001_true_qubit_count (n : ℕ) (hn : 1 ≤ n) :
    Nat.clog 2 (4 * n) = 2 + Nat.clog 2 n ∧
    4 * n ≤ 2 ^ (2 + Nat.clog 2 n) ∧
    ∃ κ : ℕ, 2 ^ (2 + Nat.clog 2 n) = 4 * n + 4 * κ := by
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have h4le : 4 * n ≤ 2 ^ (2 + Nat.clog 2 n) := by
    rw [pow_add]; norm_num; omega
  have hclog_eq : Nat.clog 2 (4 * n) = 2 + Nat.clog 2 n := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow h4le
    · by_cases hn1 : n = 1
      · subst hn1; decide
      · have hgt : 1 < n := by omega
        have hpos : 1 ≤ Nat.clog 2 n :=
          Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) hgt)
        have hpred : 2 ^ (Nat.clog 2 n - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) hgt
        have hlt4 : 2 ^ (1 + Nat.clog 2 n) < 4 * n := by
          have : 1 + Nat.clog 2 n = 2 + (Nat.clog 2 n - 1) := by omega
          rw [this, pow_add]; norm_num; omega
        by_contra hlt_clog
        have hle_clog : Nat.clog 2 (4 * n) ≤ 1 + Nat.clog 2 n := by omega
        have hpow_le : 4 * n ≤ 2 ^ (1 + Nat.clog 2 n) :=
          le_trans (Nat.le_pow_clog (by norm_num) (4 * n)) (Nat.pow_le_pow_right (by norm_num) hle_clog)
        omega
  refine ⟨hclog_eq, h4le, 2 ^ Nat.clog 2 n - n, ?_⟩
  rw [pow_add]; norm_num; omega

/-! ## Section 3: Erratum `e002` (Eq. (22)) and Polar-Sign-Folded Repair -/

/-- **Erratum `e002` (Appendix B.2, Eq. (22), p. 18)**:
The paper defines `P(Zᵢ = 1) = ‖Re F̂ⱼ‖₁ / ‖F̂ⱼ‖₁` and `P(Zᵢ = 0) = ‖Im F̂ⱼ‖₁ / ‖F̂ⱼ‖₁`.
Whenever both real and imaginary parts are nonzero (witnessed by `z = 1 + i`), the ratio
`(|Re z| + |Im z|) / ‖z‖ = √2 > 1`, so Eq. (22) fails to define a probability distribution. -/
theorem erratum_e002_bernoulli_split_exceeds_one :
    let z : ℂ := 1 + Complex.I
    (|z.re| + |z.im|) / ‖z‖ = Real.sqrt 2 ∧ 1 < (|z.re| + |z.im|) / ‖z‖ := by
  dsimp only
  have hre : (1 + Complex.I).re = 1 := by simp
  have him : (1 + Complex.I).im = 1 := by simp
  have hnorm : ‖(1 + Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply, hre, him]
    norm_num
  rw [hre, him, hnorm]
  have hsq : (|1| + |1|) / Real.sqrt 2 = Real.sqrt 2 := by
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_iff (ne_of_gt hpos)]
    norm_num
  refine ⟨hsq, ?_⟩
  rw [hsq]
  have : (1 : ℝ) < 2 := by norm_num
  simpa using Real.sqrt_lt_sqrt (by norm_num) this

/-- Polar-sign-folded decomposition `(s, β)` of a complex number `z`:
`s ∈ {-1, 1}`, `|β| ≤ π / 2`, and `z = ‖z‖ · s · e^{iβ}`.
This repairs Appendix B.2 Eq. (22) without increasing `|Wᵢ| = ‖F̂ⱼ‖₁ ≤ R` and while keeping
`|Bᵢ| ≤ π / 2` (preserving the exact constant `π⁴` in Appendix B.4 Proposition 4.4!). -/
noncomputable def polarSignFold (z : ℂ) : ℝ × ℝ :=
  if Real.pi / 2 < Complex.arg z then
    (-1, Complex.arg z - Real.pi)
  else if Complex.arg z < -(Real.pi / 2) then
    (-1, Complex.arg z + Real.pi)
  else
    (1, Complex.arg z)

/-- Properties of `polarSignFold z = (s, β)`:
`|s| = 1`, `|β| ≤ π/2`, exact cosine identity `Re(z e^{it}) = ‖z‖ s cos(β + t)`,
and exact sine identity `Re(i z e^{it}) = -‖z‖ s sin(β + t)`. -/
theorem polarSignFold_spec (z : ℂ) :
    |(polarSignFold z).1| = 1 ∧ |(polarSignFold z).2| ≤ Real.pi / 2 ∧
    (∀ t : ℝ, (z * Complex.exp (Complex.I * (t : ℂ))).re =
      ‖z‖ * ((polarSignFold z).1 * Real.cos ((polarSignFold z).2 + t))) ∧
    (∀ t : ℝ, (Complex.I * z * Complex.exp (Complex.I * (t : ℂ))).re =
      -‖z‖ * ((polarSignFold z).1 * Real.sin ((polarSignFold z).2 + t))) := by
  have harg_le : Complex.arg z ≤ Real.pi := Complex.arg_le_pi z
  have harg_gt : -Real.pi < Complex.arg z := Complex.neg_pi_lt_arg z
  have hpolar : ∀ t : ℝ,
      (z * Complex.exp (Complex.I * (t : ℂ))).re = ‖z‖ * Real.cos (Complex.arg z + t) := by
    intro t
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_assoc, ← Complex.exp_add]
    have hexp : (Complex.arg z : ℂ) * Complex.I + Complex.I * (t : ℂ) =
        ((Complex.arg z + t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  have hpolar_i : ∀ t : ℝ,
      (Complex.I * z * Complex.exp (Complex.I * (t : ℂ))).re =
        -‖z‖ * Real.sin (Complex.arg z + t) := by
    intro t
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    have hrew : Complex.I * ((‖z‖ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I)) *
        Complex.exp (Complex.I * (t : ℂ)) =
        (‖z‖ : ℂ) * (Complex.I * Complex.exp (((Complex.arg z + t : ℝ) : ℂ) * Complex.I)) := by
      have : Complex.exp ((Complex.arg z : ℂ) * Complex.I) * Complex.exp (Complex.I * (t : ℂ)) =
          Complex.exp (((Complex.arg z + t : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← this]; ring
    rw [hrew, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, sub_zero, add_zero, zero_sub, mul_one, one_mul, neg_mul]
    ring
  unfold polarSignFold
  split_ifs with h1 h2
  · refine ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro t; rw [hpolar t]
      have : Complex.arg z - Real.pi + t = (Complex.arg z + t) - Real.pi := by ring
      rw [this, Real.cos_sub_pi]; ring
    · intro t; rw [hpolar_i t]
      have : Complex.arg z - Real.pi + t = (Complex.arg z + t) - Real.pi := by ring
      rw [this, Real.sin_sub_pi]; ring
  · refine ⟨by norm_num, abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro t; rw [hpolar t]
      have : Complex.arg z + Real.pi + t = (Complex.arg z + t) + Real.pi := by ring
      rw [this, Real.cos_add_pi]; ring
    · intro t; rw [hpolar_i t]
      have : Complex.arg z + Real.pi + t = (Complex.arg z + t) + Real.pi := by ring
      rw [this, Real.sin_add_pi]; ring
  · push Not at h1 h2
    refine ⟨by norm_num, abs_le.mpr ⟨h2, h1⟩, ?_, ?_⟩
    · intro t; rw [hpolar t]; ring
    · intro t; rw [hpolar_i t]; ring

/-! ## Section 4: Proposition 4.2, Lemma B.1, Corollary 4.3, Proposition 4.4, Corollary 4.5 -/

/-- A finite-support Fourier-represented function `f(y) = ∑_r Re(c_r e^{2π i ξ_r · y})` on `ℝᵐ`,
representing discretized Barron-class target functions `F_j ∈ ℱ_R`. -/
structure FiniteFourierTarget (K m : ℕ) where
  freq : Fin K → Fin m → ℝ
  coeff : Fin K → ℂ

/-- Total Fourier `L¹` mass `‖f̂‖₁ = ∑_r ‖c_r‖`. -/
noncomputable def FiniteFourierTarget.l1Norm {K m : ℕ} (T : FiniteFourierTarget K m) : ℝ :=
  ∑ r : Fin K, ‖T.coeff r‖

/-- Target function `f(y) = ∑_r Re(c_r e^{2π i ξ_r · y})`. -/
noncomputable def FiniteFourierTarget.eval {K m : ℕ} (T : FiniteFourierTarget K m)
    (y : Fin m → ℝ) : ℝ :=
  ∑ r : Fin K,
    (T.coeff r * Complex.exp (Complex.I * ((2 * Real.pi * ∑ l : Fin m, T.freq r l * y l : ℝ) : ℂ))).re

/-- Exact `l`-th partial derivative `∂_l f(y) = -2π ∑_r ξ_{r,l} Im(c_r e^{2π i ξ_r · y})`,
equivalently `2π ∑_r ξ_{r,l} Re(i c_r e^{2π i ξ_r · y})`. -/
noncomputable def FiniteFourierTarget.partialEval {K m : ℕ} (T : FiniteFourierTarget K m)
    (l : Fin m) (y : Fin m → ℝ) : ℝ :=
  2 * Real.pi * ∑ r : Fin K, T.freq r l *
    (Complex.I * T.coeff r *
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ j : Fin m, T.freq r j * y j : ℝ) : ℂ))).re

/-- Polar-sign-folded single-sample RQNN block parameter from frequency index `r : Fin K`. -/
noncomputable def polarSampleBlock {K m : ℕ} (T : FiniteFourierTarget K m) (R : ℝ)
    (r : Fin K) : RQNNBlockParam m :=
  let (s, β) := polarSignFold (T.coeff r)
  { a := fun l => 2 * Real.pi * T.freq r l
    b := β
    γ := Real.arccos (s * T.l1Norm / R) }

/-- Single-sample realization `W(r) cos(B(r) + A(r) · y)` equals
`R cos(γ_r) cos(b_r + a_r · y)` when `0 < R` and `T.l1Norm ≤ R`. -/
theorem polarSampleBlock_cos_eq {K m : ℕ} (T : FiniteFourierTarget K m) {R : ℝ}
    (hR : 0 < R) (hL1 : T.l1Norm ≤ R) (r : Fin K) :
    R * Real.cos (polarSampleBlock T R r).γ = (polarSignFold (T.coeff r)).1 * T.l1Norm := by
  have hs := (polarSignFold_spec (T.coeff r)).1
  have hL1_nn : 0 ≤ T.l1Norm := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hmem : -1 ≤ (polarSignFold (T.coeff r)).1 * T.l1Norm / R ∧
      (polarSignFold (T.coeff r)).1 * T.l1Norm / R ≤ 1 := by
    have habs : |(polarSignFold (T.coeff r)).1 * T.l1Norm / R| ≤ 1 := by
      rw [abs_div, abs_mul, hs, one_mul, abs_of_nonneg hL1_nn, abs_of_pos hR]
      exact (div_le_one hR).mpr hL1
    exact abs_le.mp habs
  simp only [polarSampleBlock]
  rw [Real.cos_arccos hmem.1 hmem.2]
  field_simp [ne_of_gt hR]

/-- **Generic finite-space variance of an i.i.d. empirical average**:
For any probability weights `p : Fin K → ℝ` (`p r ≥ 0`, `∑ p = 1`) and observable `g : Fin K → ℝ`
with mean `μ = ∑ r, p r * g r`, the product expectation over `ω : Fin n → Fin K` satisfies
  `E[( (1/n) ∑_i g(ω i) - μ )²] = (1/n) * (∑ r, p r * (g r - μ)²) ≤ (1/n) * ∑ r, p r * (g r)²`. -/
theorem iid_empirical_mse_le {K n : ℕ} (hn : 0 < n) (p : Fin K → ℝ)
    (_hp_nn : ∀ r, 0 ≤ p r) (hp_sum : ∑ r : Fin K, p r = 1) (g : Fin K → ℝ) :
    let μ := ∑ r : Fin K, p r * g r
    ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
      ((1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - μ) ^ 2 ≤
      (1 / (n : ℝ)) * ∑ r : Fin K, p r * (g r) ^ 2 := by
  dsimp only
  set μ := ∑ r : Fin K, p r * g r
  set h : Fin K → ℝ := fun r => g r - μ
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hmean : ∑ r : Fin K, p r * h r = 0 := by
    simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    ring
  have hdiff : ∀ ω : Fin n → Fin K,
      (1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - μ = (1 / (n : ℝ)) * ∑ i : Fin n, h (ω i) := by
    intro ω
    simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hnR]
  have hexp_prod : ∀ i j : Fin n,
      ∑ ω : Fin n → Fin K, (∏ k : Fin n, p (ω k)) * (h (ω i) * h (ω j)) =
        if i = j then ∑ r : Fin K, p r * (h r) ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      have hfac : ∀ ω : Fin n → Fin K,
          (∏ k : Fin n, p (ω k)) * (h (ω i) * h (ω i)) =
            ∏ k : Fin n, (if k = i then p (ω k) * (h (ω k)) ^ 2 else p (ω k)) := by
        intro ω
        have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
        rw [← Finset.mul_prod_erase Finset.univ
            (fun k => if k = i then p (ω k) * (h (ω k)) ^ 2 else p (ω k)) hi_mem]
        simp only [↓reduceIte]
        have hrest : ∏ k ∈ Finset.univ.erase i,
            (if k = i then p (ω k) * (h (ω k)) ^ 2 else p (ω k)) =
            ∏ k ∈ Finset.univ.erase i, p (ω k) :=
          Finset.prod_congr rfl (fun k hk => by simp [(Finset.mem_erase.mp hk).1])
        rw [hrest, ← Finset.mul_prod_erase Finset.univ (fun k => p (ω k)) hi_mem]
        ring
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun k x => if k = i then p x * (h x) ^ 2 else p x)]
      have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
      rw [← Finset.mul_prod_erase Finset.univ _ hi_mem]
      simp only [↓reduceIte]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          ∑ x : Fin K, (if k = i then p x * h x ^ 2 else p x) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        simp [(Finset.mem_erase.mp hk).1, hp_sum]
      rw [hrest, mul_one]
    · simp only [hij, ↓reduceIte]
      have hfac : ∀ ω : Fin n → Fin K,
          (∏ k : Fin n, p (ω k)) * (h (ω i) * h (ω j)) =
            ∏ k : Fin n, (if k = i then p (ω k) * h (ω k)
              else if k = j then p (ω k) * h (ω k) else p (ω k)) := by
        intro ω
        have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
        have hji : j ≠ i := Ne.symm hij
        conv_rhs =>
          rw [← Finset.mul_prod_erase Finset.univ _ hi_mem,
              ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
        simp only [↓reduceIte, hji]
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j,
            (if k = i then p (ω k) * h (ω k) else if k = j then p (ω k) * h (ω k) else p (ω k)) =
            ∏ k ∈ (Finset.univ.erase i).erase j, p (ω k) := by
          apply Finset.prod_congr rfl
          intro k hk
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [hki, hkj]
        rw [hrest]
        have hfull : ∏ k : Fin n, p (ω k) =
            p (ω i) * (p (ω j) * ∏ k ∈ (Finset.univ.erase i).erase j, p (ω k)) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun k => p (ω k)) hi_mem,
              ← Finset.mul_prod_erase (Finset.univ.erase i) (fun k => p (ω k)) hj_mem]
        rw [hfull]; ring
      simp_rw [hfac]
      rw [← Fintype.prod_sum
        (fun k x => if k = i then p x * h x else if k = j then p x * h x else p x)]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa using hmean
  have hlhs : ∑ ω : Fin n → Fin K, (∏ k : Fin n, p (ω k)) *
      ((1 / (n : ℝ)) * ∑ i : Fin n, g (ω i) - μ) ^ 2 =
      (1 / (n : ℝ)) * ∑ r : Fin K, p r * (h r) ^ 2 := by
    simp_rw [hdiff]
    calc
      ∑ ω : Fin n → Fin K, (∏ k : Fin n, p (ω k)) * ((1 / (n : ℝ)) * ∑ i : Fin n, h (ω i)) ^ 2
        = (1 / (n : ℝ)) ^ 2 * ∑ ω : Fin n → Fin K, (∏ k : Fin n, p (ω k)) *
            (∑ i : Fin n, ∑ j : Fin n, h (ω i) * h (ω j)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω _
          rw [mul_pow, sq (∑ i : Fin n, h (ω i)), Finset.sum_mul_sum]; ring
      _ = (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            ∑ ω : Fin n → Fin K, (∏ k : Fin n, p (ω k)) * (h (ω i) * h (ω j)) := by
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = (1 / (n : ℝ)) ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            (if i = j then ∑ r : Fin K, p r * (h r) ^ 2 else 0) := by
          congr 1; apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          exact hexp_prod i j
      _ = (1 / (n : ℝ)) * ∑ r : Fin K, p r * (h r) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          field_simp [hnR]
  rw [hlhs]
  have hvar_le : ∑ r : Fin K, p r * (h r) ^ 2 ≤ ∑ r : Fin K, p r * (g r) ^ 2 := by
    have hexp : ∑ r : Fin K, p r * (h r) ^ 2 = (∑ r : Fin K, p r * (g r) ^ 2) - μ ^ 2 := by
      have : ∀ r : Fin K, p r * (h r) ^ 2 = p r * (g r) ^ 2 - 2 * μ * (p r * g r) + μ ^ 2 * p r := by
        intro r; simp only [h]; ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum]
      simp only [μ]; ring
    rw [hexp]
    linarith [sq_nonneg μ]
  exact mul_le_mul_of_nonneg_left hvar_le (by positivity)

/-- **Probabilistic existence on a finite probability space**:
If `∑ ω, q ω = 1`, `q ω ≥ 0`, and `∑ ω, q ω * U ω ≤ M`, then there exists `ω` with `U ω ≤ M`. -/
theorem exists_le_of_expectation_le {Ω : Type*} [Fintype Ω] (q : Ω → ℝ)
    (hq_nn : ∀ ω, 0 ≤ q ω) (hq_sum : ∑ ω : Ω, q ω = 1) (U : Ω → ℝ) {M : ℝ}
    (hE : ∑ ω : Ω, q ω * U ω ≤ M) :
    ∃ ω : Ω, U ω ≤ M := by
  by_contra h
  push Not at h
  have hlt : ∑ ω : Ω, q ω * M < ∑ ω : Ω, q ω * U ω := by
    have hne : ∃ ω₀ : Ω, 0 < q ω₀ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ ω : Ω, q ω = 0 := Finset.sum_eq_zero (fun ω _ => le_antisymm (hall ω) (hq_nn ω))
      linarith
    obtain ⟨ω₀, hq0⟩ := hne
    exact Finset.sum_lt_sum (fun ω _ => mul_le_mul_of_nonneg_left (le_of_lt (h ω)) (hq_nn ω))
      ⟨ω₀, Finset.mem_univ ω₀, mul_lt_mul_of_pos_left (h ω₀) hq0⟩
  rw [← Finset.sum_mul, hq_sum, one_mul] at hlt
  linarith

/-- **Proposition 4.2 (repaired via polar-sign-folding, p. 7 & Appendix B.2)**:
For any finite-support Fourier target `T` with `0 < ‖T̂‖₁ ≤ R`, any discrete probability measure
`μ` on `Fin S → (Fin m → ℝ)`, and any `n > 0`, there exist RQNN circuit parameters `θ` such that
the simultaneous `L²(μ)` value + gradient approximation error satisfies
  `‖F̄_R^{n,θ} - f‖²_{L²(μ)} + ∑_{l=1}^m ‖∂_l F̄_R^{n,θ} - ∂_l f‖²_{L²(μ)} ≤ C / n`,
where `C = ‖T̂‖₁² + 4π² ‖T̂‖₁ ∑_r (∑_l ξ_{r,l}²) ‖c_r‖` is the EXACT constant of Proposition 4.2. -/
theorem prop_4_2_simultaneous_L2_approx {K S n m : ℕ} (hn : 0 < n)
    (T : FiniteFourierTarget K m) {R : ℝ} (hL1_pos : 0 < T.l1Norm) (hL1_le : T.l1Norm ≤ R)
    (pts : Fin S → Fin m → ℝ) (μ : Fin S → ℝ)
    (hμ_nn : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s : Fin S, μ s = 1) :
    let C : ℝ := T.l1Norm ^ 2 +
      4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖
    ∃ θ : RQNNComponentParam n m,
      (∑ s : Fin S, μ s * (rqnnComponent R θ (pts s) - T.eval (pts s)) ^ 2) +
      ∑ l : Fin m, (∑ s : Fin S, μ s *
        (rqnnComponentPartial R θ l (pts s) - T.partialEval l (pts s)) ^ 2) ≤ C / (n : ℝ) := by
  dsimp only
  have hR_pos : 0 < R := lt_of_lt_of_le hL1_pos hL1_le
  let p : Fin K → ℝ := fun r => ‖T.coeff r‖ / T.l1Norm
  have hp_nn : ∀ r, 0 ≤ p r := fun r => div_nonneg (norm_nonneg _) (le_of_lt hL1_pos)
  have hp_sum : ∑ r : Fin K, p r = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt hL1_pos)
  let q : (Fin n → Fin K) → ℝ := fun ω => ∏ i : Fin n, p (ω i)
  have hq_nn : ∀ ω, 0 ≤ q ω := fun ω => Finset.prod_nonneg (fun i _ => hp_nn (ω i))
  have hq_sum : ∑ ω : Fin n → Fin K, q ω = 1 := by
    simp only [q, ← Fintype.prod_sum, hp_sum, Finset.prod_const_one]
  let θ_of : (Fin n → Fin K) → RQNNComponentParam n m := fun ω i => polarSampleBlock T R (ω i)
  let g0 : (Fin m → ℝ) → Fin K → ℝ := fun y r =>
    (polarSignFold (T.coeff r)).1 * T.l1Norm *
      Real.cos ((polarSignFold (T.coeff r)).2 + ∑ j : Fin m, (2 * Real.pi * T.freq r j) * y j)
  let gl : Fin m → (Fin m → ℝ) → Fin K → ℝ := fun l y r =>
    -((polarSignFold (T.coeff r)).1 * T.l1Norm * (2 * Real.pi * T.freq r l) *
      Real.sin ((polarSignFold (T.coeff r)).2 + ∑ j : Fin m, (2 * Real.pi * T.freq r j) * y j))
  have hg0_mean : ∀ y, ∑ r : Fin K, p r * g0 y r = T.eval y := by
    intro y
    unfold FiniteFourierTarget.eval
    apply Finset.sum_congr rfl; intro r _
    have hsp := (polarSignFold_spec (T.coeff r)).2.2.1 (2 * Real.pi * ∑ j : Fin m, T.freq r j * y j)
    have harg : ∑ j : Fin m, 2 * Real.pi * T.freq r j * y j =
        2 * Real.pi * ∑ j : Fin m, T.freq r j * y j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    simp only [p, g0, harg]
    rw [hsp]
    have hL1ne : T.l1Norm ≠ 0 := ne_of_gt hL1_pos
    field_simp [hL1ne]
  have hgl_mean : ∀ l y, ∑ r : Fin K, p r * gl l y r = T.partialEval l y := by
    intro l y
    unfold FiniteFourierTarget.partialEval
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    have hsp := (polarSignFold_spec (T.coeff r)).2.2.2 (2 * Real.pi * ∑ j : Fin m, T.freq r j * y j)
    have harg : ∑ j : Fin m, 2 * Real.pi * T.freq r j * y j =
        2 * Real.pi * ∑ j : Fin m, T.freq r j * y j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    simp only [p, gl, harg]
    rw [hsp]
    have hL1ne : T.l1Norm ≠ 0 := ne_of_gt hL1_pos
    field_simp [hL1ne]
  have hrqnn_eq : ∀ ω y, rqnnComponent R (θ_of ω) y = (1 / (n : ℝ)) * ∑ i : Fin n, g0 y (ω i) := by
    intro ω y
    rw [prop_4_1_rqnn_representation hn R (θ_of ω) y]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [θ_of, g0]
    rw [polarSampleBlock_cos_eq T hR_pos hL1_le (ω i)]
    rfl
  have hpart_eq : ∀ ω l y, rqnnComponentPartial R (θ_of ω) l y =
      (1 / (n : ℝ)) * ∑ i : Fin n, gl l y (ω i) := by
    intro ω l y
    unfold rqnnComponentPartial
    rw [show -(1 / (n : ℝ)) * ∑ i : Fin n, R * Real.cos (θ_of ω i).γ * (θ_of ω i).a l *
          Real.sin ((θ_of ω i).b + ∑ j : Fin m, (θ_of ω i).a j * y j) =
        (1 / (n : ℝ)) * ∑ i : Fin n, -(R * Real.cos (θ_of ω i).γ * (θ_of ω i).a l *
          Real.sin ((θ_of ω i).b + ∑ j : Fin m, (θ_of ω i).a j * y j)) by
      rw [Finset.sum_neg_distrib]; ring]
    congr 1; apply Finset.sum_congr rfl; intro i _
    simp only [θ_of, gl]
    rw [polarSampleBlock_cos_eq T hR_pos hL1_le (ω i)]
    rfl
  let U : (Fin n → Fin K) → ℝ := fun ω =>
    (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2) +
    ∑ l : Fin m, (∑ s : Fin S, μ s *
      (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2)
  have hE0 : ∑ ω : Fin n → Fin K, q ω *
      (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2) ≤
      T.l1Norm ^ 2 / (n : ℝ) := by
    have hswap : ∑ ω : Fin n → Fin K, q ω *
        (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2) =
        ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, q ω *
          (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro ω _; ring
    rw [hswap]
    calc
      ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, q ω *
          (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2
        ≤ ∑ s : Fin S, μ s * ((1 / (n : ℝ)) * T.l1Norm ^ 2) := by
          apply Finset.sum_le_sum; intro s _
          apply mul_le_mul_of_nonneg_left _ (hμ_nn s)
          have hmse := iid_empirical_mse_le hn p hp_nn hp_sum (g0 (pts s))
          simp only [hg0_mean (pts s)] at hmse
          have heq : ∑ ω : Fin n → Fin K, q ω *
              (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2 =
              ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
                ((1 / (n : ℝ)) * ∑ i : Fin n, g0 (pts s) (ω i) - T.eval (pts s)) ^ 2 := by
            apply Finset.sum_congr rfl; intro ω _; rw [hrqnn_eq]
          rw [heq]
          refine le_trans hmse (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hbd : ∀ r : Fin K, p r * (g0 (pts s) r) ^ 2 ≤ p r * T.l1Norm ^ 2 := by
            intro r
            apply mul_le_mul_of_nonneg_left _ (hp_nn r)
            have hs := (polarSignFold_spec (T.coeff r)).1
            have hc := Real.abs_cos_le_one
              ((polarSignFold (T.coeff r)).2 + ∑ j : Fin m, 2 * Real.pi * T.freq r j * pts s j)
            have h1 : (polarSignFold (T.coeff r)).1 ^ 2 = 1 := by
              rw [← sq_abs, hs]; norm_num
            have h2 : Real.cos ((polarSignFold (T.coeff r)).2 +
                ∑ j : Fin m, 2 * Real.pi * T.freq r j * pts s j) ^ 2 ≤ 1 := by
              rw [← sq_abs]
              exact pow_le_one₀ (abs_nonneg _) hc
            simp only [g0, mul_pow, h1, one_mul]
            nlinarith [sq_nonneg T.l1Norm]
          calc
            ∑ r : Fin K, p r * (g0 (pts s) r) ^ 2
              ≤ ∑ r : Fin K, p r * T.l1Norm ^ 2 := Finset.sum_le_sum (fun r _ => hbd r)
            _ = T.l1Norm ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
      _ = T.l1Norm ^ 2 / (n : ℝ) := by
          rw [← Finset.sum_mul, hμ_sum, one_mul]; ring
  have hEl : ∀ l : Fin m, ∑ ω : Fin n → Fin K, q ω *
      (∑ s : Fin S, μ s *
        (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2) ≤
      (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) := by
    intro l
    have hswap : ∑ ω : Fin n → Fin K, q ω *
        (∑ s : Fin S, μ s *
          (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2) =
        ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, q ω *
          (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2 := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro s _
      apply Finset.sum_congr rfl; intro ω _; ring
    rw [hswap]
    calc
      ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, q ω *
          (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2
        ≤ ∑ s : Fin S, μ s * ((1 / (n : ℝ)) *
            (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖)) := by
          apply Finset.sum_le_sum; intro s _
          apply mul_le_mul_of_nonneg_left _ (hμ_nn s)
          have hmse := iid_empirical_mse_le hn p hp_nn hp_sum (gl l (pts s))
          simp only [hgl_mean l (pts s)] at hmse
          have heq : ∑ ω : Fin n → Fin K, q ω *
              (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2 =
              ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
                ((1 / (n : ℝ)) * ∑ i : Fin n, gl l (pts s) (ω i) - T.partialEval l (pts s)) ^ 2 := by
            apply Finset.sum_congr rfl; intro ω _; rw [hpart_eq]
          rw [heq]
          refine le_trans hmse (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have hbd : ∀ r : Fin K, p r * (gl l (pts s) r) ^ 2 ≤
              4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r l) ^ 2 * ‖T.coeff r‖) := by
            intro r
            have hs := (polarSignFold_spec (T.coeff r)).1
            have h1 : (polarSignFold (T.coeff r)).1 ^ 2 = 1 := by
              rw [← sq_abs, hs]; norm_num
            have h2 : Real.sin ((polarSignFold (T.coeff r)).2 +
                ∑ j : Fin m, 2 * Real.pi * T.freq r j * pts s j) ^ 2 ≤ 1 := by
              rw [← sq_abs]
              exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
            have hrew : p r * (gl l (pts s) r) ^ 2 =
                (4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r l) ^ 2 * ‖T.coeff r‖)) *
                  Real.sin ((polarSignFold (T.coeff r)).2 +
                    ∑ j : Fin m, 2 * Real.pi * T.freq r j * pts s j) ^ 2 := by
              simp only [p, gl, neg_sq, mul_pow, h1]
              have hL1ne : T.l1Norm ≠ 0 := ne_of_gt hL1_pos
              field_simp [hL1ne]; ring
            rw [hrew]
            have hnn : 0 ≤ 4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r l) ^ 2 * ‖T.coeff r‖) := by
              positivity
            nlinarith
          calc
            ∑ r : Fin K, p r * (gl l (pts s) r) ^ 2
              ≤ ∑ r : Fin K, 4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r l) ^ 2 * ‖T.coeff r‖) :=
                Finset.sum_le_sum (fun r _ => hbd r)
            _ = 4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖ := by
                rw [← Finset.mul_sum]
      _ = (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) := by
          rw [← Finset.sum_mul, hμ_sum, one_mul]; ring
  have hEU : ∑ ω : Fin n → Fin K, q ω * U ω ≤
      (T.l1Norm ^ 2 + 4 * Real.pi ^ 2 * T.l1Norm *
        ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖) / (n : ℝ) := by
    have hsplit : ∑ ω : Fin n → Fin K, q ω * U ω =
        (∑ ω : Fin n → Fin K, q ω *
          (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2)) +
        ∑ l : Fin m, ∑ ω : Fin n → Fin K, q ω *
          (∑ s : Fin S, μ s *
            (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2) := by
      simp only [U, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    rw [hsplit]
    have hsum_l : ∑ l : Fin m,
        (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) =
        (4 * Real.pi ^ 2 * T.l1Norm *
          ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖) / (n : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
      congr 2; apply Finset.sum_congr rfl; intro r _
      rw [Finset.sum_mul]
    calc
      (∑ ω : Fin n → Fin K, q ω *
          (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2)) +
        ∑ l : Fin m, ∑ ω : Fin n → Fin K, q ω *
          (∑ s : Fin S, μ s *
            (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2)
        ≤ T.l1Norm ^ 2 / (n : ℝ) +
          ∑ l : Fin m,
            (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) :=
          add_le_add hE0 (Finset.sum_le_sum (fun l _ => hEl l))
      _ = (T.l1Norm ^ 2 + 4 * Real.pi ^ 2 * T.l1Norm *
            ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖) / (n : ℝ) := by
          rw [hsum_l, ← add_div]
  obtain ⟨ω, hω⟩ := exists_le_of_expectation_le q hq_nn hq_sum U hEU
  exact ⟨θ_of ω, hω⟩

/-- **Lemma B.1 (Appendix B.3, p. 20)**:
On a finite product probability space `p^{⊗ n}`, if `U ≥ 0` has `E[U] ≤ M₁` (`M₁ > 0`) and
`Y ≥ 0` has `E[Y^q] ≤ M₂` (`M₂ > 0`, `q > 0`), then the event
`{ω | U(ω) ≤ 3 M₁ ∧ ∀ i, Y(ω i)^q ≤ 3 n M₂}` has probability at least `1/3 > 0`, hence is nonempty. -/
theorem lemma_B_1_simultaneous_markov {K n : ℕ} (hn : 0 < n) (p : Fin K → ℝ)
    (hp_nn : ∀ r, 0 ≤ p r) (hp_sum : ∑ r : Fin K, p r = 1)
    (U : (Fin n → Fin K) → ℝ) (hU_nn : ∀ ω, 0 ≤ U ω)
    (Y : Fin K → ℝ) (hY_nn : ∀ r, 0 ≤ Y r)
    {M₁ M₂ : ℝ} (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hEU : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) * U ω ≤ M₁)
    (hEY : ∑ r : Fin K, p r * Y r ≤ M₂) :
    ∃ ω : Fin n → Fin K, U ω ≤ 3 * M₁ ∧ ∀ i : Fin n, Y (ω i) ≤ 3 * (n : ℝ) * M₂ := by
  let q : (Fin n → Fin K) → ℝ := fun ω => ∏ i : Fin n, p (ω i)
  have hq_nn : ∀ ω, 0 ≤ q ω := fun ω => Finset.prod_nonneg (fun i _ => hp_nn (ω i))
  have hq_sum : ∑ ω : Fin n → Fin K, q ω = 1 := by
    simp only [q, ← Fintype.prod_sum, hp_sum, Finset.prod_const_one]
  classical
  have hmarkov_U : (∑ ω ∈ Finset.univ.filter (fun ω => 3 * M₁ < U ω), q ω) ≤ 1 / 3 := by
    have h1 : (3 * M₁) * ∑ ω ∈ Finset.univ.filter (fun ω => 3 * M₁ < U ω), q ω ≤
        ∑ ω : Fin n → Fin K, q ω * U ω := by
      rw [Finset.mul_sum]
      calc
        ∑ ω ∈ Finset.univ.filter (fun ω => 3 * M₁ < U ω), 3 * M₁ * q ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => 3 * M₁ < U ω), q ω * U ω := by
            apply Finset.sum_le_sum; intro ω hω
            have hlt : 3 * M₁ < U ω := (Finset.mem_filter.mp hω).2
            nlinarith [hq_nn ω]
        _ ≤ ∑ ω : Fin n → Fin K, q ω * U ω :=
            Finset.sum_le_univ_sum_of_nonneg (fun ω => mul_nonneg (hq_nn ω) (hU_nn ω))
    have h2 : (3 * M₁) * ∑ ω ∈ Finset.univ.filter (fun ω => 3 * M₁ < U ω), q ω ≤ M₁ :=
      le_trans h1 hEU
    nlinarith
  have hmarkov_Yi : ∀ i : Fin n,
      (∑ ω ∈ Finset.univ.filter (fun ω => 3 * (n : ℝ) * M₂ < Y (ω i)), q ω) ≤ 1 / (3 * (n : ℝ)) := by
    intro i
    have hmarg : ∑ ω : Fin n → Fin K, q ω * Y (ω i) = ∑ r : Fin K, p r * Y r := by
      have hfac : ∀ ω : Fin n → Fin K,
          q ω * Y (ω i) = ∏ k : Fin n, (if k = i then p (ω k) * Y (ω k) else p (ω k)) := by
        intro ω
        simp only [q]
        have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
        rw [← Finset.mul_prod_erase Finset.univ
            (fun k => if k = i then p (ω k) * Y (ω k) else p (ω k)) hi_mem]
        simp only [↓reduceIte]
        have hrest : ∏ k ∈ Finset.univ.erase i,
            (if k = i then p (ω k) * Y (ω k) else p (ω k)) =
            ∏ k ∈ Finset.univ.erase i, p (ω k) :=
          Finset.prod_congr rfl (fun k hk => by simp [(Finset.mem_erase.mp hk).1])
        rw [hrest, ← Finset.mul_prod_erase Finset.univ (fun k => p (ω k)) hi_mem]
        ring
      simp_rw [hfac]
      rw [← Fintype.prod_sum (fun k x => if k = i then p x * Y x else p x)]
      have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
      rw [← Finset.mul_prod_erase Finset.univ _ hi_mem]
      simp only [↓reduceIte]
      have hrest : ∏ k ∈ Finset.univ.erase i,
          ∑ x : Fin K, (if k = i then p x * Y x else p x) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        simp [(Finset.mem_erase.mp hk).1, hp_sum]
      rw [hrest, mul_one]
    have h1 : (3 * (n : ℝ) * M₂) *
        ∑ ω ∈ Finset.univ.filter (fun ω => 3 * (n : ℝ) * M₂ < Y (ω i)), q ω ≤ M₂ := by
      rw [Finset.mul_sum]
      calc
        ∑ ω ∈ Finset.univ.filter (fun ω => 3 * (n : ℝ) * M₂ < Y (ω i)),
            3 * (n : ℝ) * M₂ * q ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => 3 * (n : ℝ) * M₂ < Y (ω i)), q ω * Y (ω i) := by
            apply Finset.sum_le_sum; intro ω hω
            have hlt : 3 * (n : ℝ) * M₂ < Y (ω i) := (Finset.mem_filter.mp hω).2
            nlinarith [hq_nn ω]
        _ ≤ ∑ ω : Fin n → Fin K, q ω * Y (ω i) :=
            Finset.sum_le_univ_sum_of_nonneg (fun ω => mul_nonneg (hq_nn ω) (hY_nn (ω i)))
        _ = ∑ r : Fin K, p r * Y r := hmarg
        _ ≤ M₂ := hEY
    have hpos : 0 < 3 * (n : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith
  by_contra hnone
  push Not at hnone
  have hcover : ∀ ω : Fin n → Fin K,
      q ω ≤ (if 3 * M₁ < U ω then q ω else 0) +
        ∑ i : Fin n, (if 3 * (n : ℝ) * M₂ < Y (ω i) then q ω else 0) := by
    intro ω
    by_cases hU : 3 * M₁ < U ω
    · simp only [hU, ↓reduceIte]
      have hnn : 0 ≤ ∑ i : Fin n, (if 3 * (n : ℝ) * M₂ < Y (ω i) then q ω else 0) :=
        Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hq_nn ω; exact le_rfl])
      linarith
    · push Not at hU
      obtain ⟨i₀, hi₀⟩ := hnone ω hU
      simp only [not_lt.mpr hU, ↓reduceIte, zero_add]
      calc
        q ω = (if 3 * (n : ℝ) * M₂ < Y (ω i₀) then q ω else 0) := by simp [hi₀]
        _ ≤ ∑ i : Fin n, (if 3 * (n : ℝ) * M₂ < Y (ω i) then q ω else 0) :=
          Finset.single_le_sum
            (f := fun i => if 3 * (n : ℝ) * M₂ < Y (ω i) then q ω else 0)
            (fun i _ => by split_ifs <;> [exact hq_nn ω; exact le_rfl])
            (Finset.mem_univ i₀)
  have hsum_le : ∑ ω : Fin n → Fin K, q ω ≤ 1 / 3 + 1 / 3 := by
    calc
      ∑ ω : Fin n → Fin K, q ω
        ≤ ∑ ω : Fin n → Fin K, ((if 3 * M₁ < U ω then q ω else 0) +
            ∑ i : Fin n, (if 3 * (n : ℝ) * M₂ < Y (ω i) then q ω else 0)) :=
          Finset.sum_le_sum (fun ω _ => hcover ω)
      _ = (∑ ω ∈ Finset.univ.filter (fun ω => 3 * M₁ < U ω), q ω) +
          ∑ i : Fin n, ∑ ω ∈ Finset.univ.filter (fun ω => 3 * (n : ℝ) * M₂ < Y (ω i)), q ω := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp [Finset.sum_filter]
      _ ≤ 1 / 3 + ∑ _i : Fin n, (1 / (3 * (n : ℝ))) :=
          add_le_add hmarkov_U (Finset.sum_le_sum (fun i _ => hmarkov_Yi i))
      _ = 1 / 3 + 1 / 3 := by
          simp [Finset.sum_const, nsmul_eq_mul]
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
          field_simp [hnR]
  linarith

/-- **Corollary 4.3 (p. 8 & Appendix B.3)**:
Under a finite `q`-th Fourier moment (`q ≥ 2`), there exists `θ` achieving `L²(μ)` value+gradient
error `≤ 3 C / n` AND simultaneously satisfying the Eq. (8) parameter norm bound
  `‖aⁱ‖^q ≤ (2π)^q * 3 n ‖T̂‖₁⁻¹ ∑_r ‖ξ_r‖^q ‖c_r‖` for all `i : Fin n`. -/
theorem cor_4_3_bounded_weights_L2_approx {K S n m : ℕ} (hn : 0 < n) (qpow : ℕ)
    (T : FiniteFourierTarget K m) {R : ℝ} (hL1_pos : 0 < T.l1Norm) (hL1_le : T.l1Norm ≤ R)
    (pts : Fin S → Fin m → ℝ) (μ : Fin S → ℝ)
    (hμ_nn : ∀ s, 0 ≤ μ s) (hμ_sum : ∑ s : Fin S, μ s = 1)
    (hIq_pos : 0 < ∑ r : Fin K, (Real.sqrt (∑ l : Fin m, (T.freq r l) ^ 2)) ^ qpow * ‖T.coeff r‖) :
    let C : ℝ := T.l1Norm ^ 2 +
      4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖
    let Iq : ℝ := ∑ r : Fin K, (Real.sqrt (∑ l : Fin m, (T.freq r l) ^ 2)) ^ qpow * ‖T.coeff r‖
    ∃ θ : RQNNComponentParam n m,
      ((∑ s : Fin S, μ s * (rqnnComponent R θ (pts s) - T.eval (pts s)) ^ 2) +
        ∑ l : Fin m, (∑ s : Fin S, μ s *
          (rqnnComponentPartial R θ l (pts s) - T.partialEval l (pts s)) ^ 2) ≤
        (3 * C) / (n : ℝ)) ∧
      (∀ i : Fin n,
        (Real.sqrt (∑ l : Fin m, ((θ i).a l) ^ 2)) ^ qpow ≤
          (2 * Real.pi) ^ qpow * (3 * (n : ℝ) * T.l1Norm⁻¹ * Iq)) := by
  dsimp only
  have hR_pos : 0 < R := lt_of_lt_of_le hL1_pos hL1_le
  let p : Fin K → ℝ := fun r => ‖T.coeff r‖ / T.l1Norm
  have hp_nn : ∀ r, 0 ≤ p r := fun r => div_nonneg (norm_nonneg _) (le_of_lt hL1_pos)
  have hp_sum : ∑ r : Fin K, p r = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt hL1_pos)
  let θ_of : (Fin n → Fin K) → RQNNComponentParam n m := fun ω i => polarSampleBlock T R (ω i)
  let U : (Fin n → Fin K) → ℝ := fun ω =>
    (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2) +
    ∑ l : Fin m, (∑ s : Fin S, μ s *
      (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2)
  have hU_nn : ∀ ω, 0 ≤ U ω := fun ω =>
    add_nonneg
      (Finset.sum_nonneg (fun s _ => mul_nonneg (hμ_nn s) (sq_nonneg _)))
      (Finset.sum_nonneg (fun l _ =>
        Finset.sum_nonneg (fun s _ => mul_nonneg (hμ_nn s) (sq_nonneg _))))
  let Y : Fin K → ℝ := fun r =>
    (Real.sqrt (∑ l : Fin m, (2 * Real.pi * T.freq r l) ^ 2)) ^ qpow
  have hY_nn : ∀ r, 0 ≤ Y r := fun r => pow_nonneg (Real.sqrt_nonneg _) _
  have hY_eq : ∀ r, Y r = (2 * Real.pi) ^ qpow * (Real.sqrt (∑ l : Fin m, (T.freq r l) ^ 2)) ^ qpow := by
    intro r
    simp only [Y]
    have hfac : ∑ l : Fin m, (2 * Real.pi * T.freq r l) ^ 2 =
        (2 * Real.pi) ^ 2 * ∑ l : Fin m, (T.freq r l) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    rw [hfac, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_pow]
  set C : ℝ := T.l1Norm ^ 2 +
    4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖
  set Iq : ℝ := ∑ r : Fin K, (Real.sqrt (∑ l : Fin m, (T.freq r l) ^ 2)) ^ qpow * ‖T.coeff r‖
  have hC_pos : 0 < C := by
    have h1 : 0 < T.l1Norm ^ 2 := sq_pos_of_pos hL1_pos
    have h2 : 0 ≤ 4 * Real.pi ^ 2 * T.l1Norm *
        ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖ := by
      apply mul_nonneg (by positivity)
      exact Finset.sum_nonneg (fun r _ => mul_nonneg (Finset.sum_nonneg (fun l _ => sq_nonneg _))
        (norm_nonneg _))
    linarith
  have hM₁_pos : 0 < C / (n : ℝ) := div_pos hC_pos (Nat.cast_pos.mpr hn)
  have hM₂_pos : 0 < (2 * Real.pi) ^ qpow * (T.l1Norm⁻¹ * Iq) := by positivity
  -- Reuse the exact expectation bound from Proposition 4.2
  have hEU : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) * U ω ≤ C / (n : ℝ) := by
    let g0 : (Fin m → ℝ) → Fin K → ℝ := fun y r =>
      (polarSignFold (T.coeff r)).1 * T.l1Norm *
        Real.cos ((polarSignFold (T.coeff r)).2 + ∑ j : Fin m, (2 * Real.pi * T.freq r j) * y j)
    let gl : Fin m → (Fin m → ℝ) → Fin K → ℝ := fun l y r =>
      -((polarSignFold (T.coeff r)).1 * T.l1Norm * (2 * Real.pi * T.freq r l) *
        Real.sin ((polarSignFold (T.coeff r)).2 + ∑ j : Fin m, (2 * Real.pi * T.freq r j) * y j))
    have hg0_mean : ∀ y, ∑ r : Fin K, p r * g0 y r = T.eval y := by
      intro y; unfold FiniteFourierTarget.eval
      apply Finset.sum_congr rfl; intro r _
      have hsp := (polarSignFold_spec (T.coeff r)).2.2.1 (2 * Real.pi * ∑ j : Fin m, T.freq r j * y j)
      have harg : ∑ j : Fin m, 2 * Real.pi * T.freq r j * y j =
          2 * Real.pi * ∑ j : Fin m, T.freq r j * y j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp only [p, g0, harg]; rw [hsp]; field_simp [ne_of_gt hL1_pos]
    have hgl_mean : ∀ l y, ∑ r : Fin K, p r * gl l y r = T.partialEval l y := by
      intro l y; unfold FiniteFourierTarget.partialEval; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      have hsp := (polarSignFold_spec (T.coeff r)).2.2.2 (2 * Real.pi * ∑ j : Fin m, T.freq r j * y j)
      have harg : ∑ j : Fin m, 2 * Real.pi * T.freq r j * y j =
          2 * Real.pi * ∑ j : Fin m, T.freq r j * y j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      simp only [p, gl, harg]; rw [hsp]; field_simp [ne_of_gt hL1_pos]
    have hrqnn_eq : ∀ ω y, rqnnComponent R (θ_of ω) y = (1 / (n : ℝ)) * ∑ i : Fin n, g0 y (ω i) := by
      intro ω y; rw [prop_4_1_rqnn_representation hn R (θ_of ω) y]
      congr 1; apply Finset.sum_congr rfl; intro i _
      simp only [θ_of, g0]; rw [polarSampleBlock_cos_eq T hR_pos hL1_le (ω i)]; rfl
    have hpart_eq : ∀ ω l y, rqnnComponentPartial R (θ_of ω) l y =
        (1 / (n : ℝ)) * ∑ i : Fin n, gl l y (ω i) := by
      intro ω l y; unfold rqnnComponentPartial
      rw [show -(1 / (n : ℝ)) * ∑ i : Fin n, R * Real.cos (θ_of ω i).γ * (θ_of ω i).a l *
            Real.sin ((θ_of ω i).b + ∑ j : Fin m, (θ_of ω i).a j * y j) =
          (1 / (n : ℝ)) * ∑ i : Fin n, -(R * Real.cos (θ_of ω i).γ * (θ_of ω i).a l *
            Real.sin ((θ_of ω i).b + ∑ j : Fin m, (θ_of ω i).a j * y j)) by
        rw [Finset.sum_neg_distrib]; ring]
      congr 1; apply Finset.sum_congr rfl; intro i _
      simp only [θ_of, gl]; rw [polarSampleBlock_cos_eq T hR_pos hL1_le (ω i)]; rfl
    have hE0 : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
        (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2) ≤
        T.l1Norm ^ 2 / (n : ℝ) := by
      have hswap : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
          (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2) =
          ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
            (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro ω _; ring
      rw [hswap]
      calc
        ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
            (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2
          ≤ ∑ s : Fin S, μ s * ((1 / (n : ℝ)) * T.l1Norm ^ 2) := by
            apply Finset.sum_le_sum; intro s _
            apply mul_le_mul_of_nonneg_left _ (hμ_nn s)
            have hmse := iid_empirical_mse_le hn p hp_nn hp_sum (g0 (pts s))
            simp only [hg0_mean (pts s)] at hmse
            have heq : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
                (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2 =
                ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
                  ((1 / (n : ℝ)) * ∑ i : Fin n, g0 (pts s) (ω i) - T.eval (pts s)) ^ 2 := by
              apply Finset.sum_congr rfl; intro ω _; rw [hrqnn_eq]
            rw [heq]
            refine le_trans hmse (mul_le_mul_of_nonneg_left ?_ (by positivity))
            calc
              ∑ r : Fin K, p r * (g0 (pts s) r) ^ 2
                ≤ ∑ r : Fin K, p r * T.l1Norm ^ 2 := by
                  apply Finset.sum_le_sum; intro r _
                  apply mul_le_mul_of_nonneg_left _ (hp_nn r)
                  have h1 : (polarSignFold (T.coeff r)).1 ^ 2 = 1 := by
                    rw [← sq_abs, (polarSignFold_spec (T.coeff r)).1]; norm_num
                  have h2 : Real.cos ((polarSignFold (T.coeff r)).2 +
                      ∑ j : Fin m, 2 * Real.pi * T.freq r j * pts s j) ^ 2 ≤ 1 := by
                    rw [← sq_abs]
                    exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
                  simp only [g0, mul_pow, h1, one_mul]; nlinarith [sq_nonneg T.l1Norm]
              _ = T.l1Norm ^ 2 := by rw [← Finset.sum_mul, hp_sum, one_mul]
        _ = T.l1Norm ^ 2 / (n : ℝ) := by rw [← Finset.sum_mul, hμ_sum, one_mul]; ring
    have hEl : ∀ l : Fin m, ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
        (∑ s : Fin S, μ s *
          (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2) ≤
        (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) := by
      intro l
      have hswap : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
          (∑ s : Fin S, μ s *
            (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2) =
          ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
            (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro ω _; ring
      rw [hswap]
      calc
        ∑ s : Fin S, μ s * ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
            (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2
          ≤ ∑ s : Fin S, μ s * ((1 / (n : ℝ)) *
              (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖)) := by
            apply Finset.sum_le_sum; intro s _
            apply mul_le_mul_of_nonneg_left _ (hμ_nn s)
            have hmse := iid_empirical_mse_le hn p hp_nn hp_sum (gl l (pts s))
            simp only [hgl_mean l (pts s)] at hmse
            have heq : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
                (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2 =
                ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
                  ((1 / (n : ℝ)) * ∑ i : Fin n, gl l (pts s) (ω i) - T.partialEval l (pts s)) ^ 2 := by
              apply Finset.sum_congr rfl; intro ω _; rw [hpart_eq]
            rw [heq]
            refine le_trans hmse (mul_le_mul_of_nonneg_left ?_ (by positivity))
            calc
              ∑ r : Fin K, p r * (gl l (pts s) r) ^ 2
                ≤ ∑ r : Fin K, 4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r l) ^ 2 * ‖T.coeff r‖) := by
                  apply Finset.sum_le_sum; intro r _
                  have h1 : (polarSignFold (T.coeff r)).1 ^ 2 = 1 := by
                    rw [← sq_abs, (polarSignFold_spec (T.coeff r)).1]; norm_num
                  have h2 : Real.sin ((polarSignFold (T.coeff r)).2 +
                      ∑ j : Fin m, 2 * Real.pi * T.freq r j * pts s j) ^ 2 ≤ 1 := by
                    rw [← sq_abs]
                    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
                  have hrew : p r * (gl l (pts s) r) ^ 2 =
                      (4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r l) ^ 2 * ‖T.coeff r‖)) *
                        Real.sin ((polarSignFold (T.coeff r)).2 +
                          ∑ j : Fin m, 2 * Real.pi * T.freq r j * pts s j) ^ 2 := by
                    simp only [p, gl, neg_sq, mul_pow, h1]; field_simp [ne_of_gt hL1_pos]; ring
                  rw [hrew]; nlinarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * T.l1Norm *
                    ((T.freq r l) ^ 2 * ‖T.coeff r‖) by positivity]
              _ = 4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖ := by
                  rw [← Finset.mul_sum]
        _ = (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) := by
            rw [← Finset.sum_mul, hμ_sum, one_mul]; ring
    have hsplit : ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) * U ω =
        (∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
          (∑ s : Fin S, μ s * (rqnnComponent R (θ_of ω) (pts s) - T.eval (pts s)) ^ 2)) +
        ∑ l : Fin m, ∑ ω : Fin n → Fin K, (∏ i : Fin n, p (ω i)) *
          (∑ s : Fin S, μ s *
            (rqnnComponentPartial R (θ_of ω) l (pts s) - T.partialEval l (pts s)) ^ 2) := by
      simp only [U, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    rw [hsplit]
    have hsum_l : ∑ l : Fin m,
        (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) =
        (4 * Real.pi ^ 2 * T.l1Norm *
          ∑ r : Fin K, (∑ l : Fin m, (T.freq r l) ^ 2) * ‖T.coeff r‖) / (n : ℝ) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_comm]
      congr 2; apply Finset.sum_congr rfl; intro r _; rw [Finset.sum_mul]
    calc
      _ ≤ T.l1Norm ^ 2 / (n : ℝ) + ∑ l : Fin m,
            (4 * Real.pi ^ 2 * T.l1Norm * ∑ r : Fin K, (T.freq r l) ^ 2 * ‖T.coeff r‖) / (n : ℝ) :=
          add_le_add hE0 (Finset.sum_le_sum (fun l _ => hEl l))
      _ = C / (n : ℝ) := by rw [hsum_l, ← add_div]
  have hEY : ∑ r : Fin K, p r * Y r ≤ (2 * Real.pi) ^ qpow * (T.l1Norm⁻¹ * Iq) := by
    have heq : ∑ r : Fin K, p r * Y r = (2 * Real.pi) ^ qpow * (T.l1Norm⁻¹ * Iq) := by
      simp_rw [hY_eq]
      simp only [p, Iq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [div_eq_mul_inv]; ring
    exact le_of_eq heq
  obtain ⟨ω, hωU, hωY⟩ := lemma_B_1_simultaneous_markov hn p hp_nn hp_sum U hU_nn Y hY_nn
    hM₁_pos hM₂_pos hEU hEY
  refine ⟨θ_of ω, ?_, ?_⟩
  · have : 3 * (C / (n : ℝ)) = 3 * C / (n : ℝ) := by ring
    rwa [← this]
  · intro i
    have hi := hωY i
    have heq : (Real.sqrt (∑ l : Fin m, ((θ_of ω i).a l) ^ 2)) ^ qpow = Y (ω i) := rfl
    rw [heq]
    calc
      Y (ω i) ≤ 3 * (n : ℝ) * ((2 * Real.pi) ^ qpow * (T.l1Norm⁻¹ * Iq)) := hi
      _ = (2 * Real.pi) ^ qpow * (3 * (n : ℝ) * T.l1Norm⁻¹ * Iq) := by ring

/-- **Appendix B.4 exact polar-sign-folded moment bounds for Proposition 4.4 (p. 22)**:
Under the repaired polar-sign-folded sampler `(W, B, A)` with `|W| = ‖T̂‖₁` and `|B| ≤ π/2`,
both derivative Rademacher moment bounds of Appendix B.4 hold with the EXACT printed constants:
1. `E[W² A_k² B²] ≤ π⁴ ‖T̂‖₁ ∑_r ξ_{r,k}² ‖c_r‖`,
2. `E[W² A_k² A_l²] = 16 π⁴ ‖T̂‖₁ ∑_r ξ_{r,k}² ξ_{r,l}² ‖c_r‖`. -/
theorem prop_4_4_polar_rademacher_moments {K m : ℕ} (T : FiniteFourierTarget K m)
    (hL1_pos : 0 < T.l1Norm) (k l : Fin m) :
    let p : Fin K → ℝ := fun r => ‖T.coeff r‖ / T.l1Norm
    let W : Fin K → ℝ := fun r => (polarSignFold (T.coeff r)).1 * T.l1Norm
    let B : Fin K → ℝ := fun r => (polarSignFold (T.coeff r)).2
    let A : Fin K → Fin m → ℝ := fun r j => 2 * Real.pi * T.freq r j
    (∑ r : Fin K, p r * ((W r) ^ 2 * (A r k) ^ 2 * (B r) ^ 2) ≤
      Real.pi ^ 4 * T.l1Norm * ∑ r : Fin K, (T.freq r k) ^ 2 * ‖T.coeff r‖) ∧
    (∑ r : Fin K, p r * ((W r) ^ 2 * (A r k) ^ 2 * (A r l) ^ 2) =
      16 * Real.pi ^ 4 * T.l1Norm *
        ∑ r : Fin K, (T.freq r k) ^ 2 * (T.freq r l) ^ 2 * ‖T.coeff r‖) := by
  dsimp only
  have hL1ne : T.l1Norm ≠ 0 := ne_of_gt hL1_pos
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro r _
    have hs := (polarSignFold_spec (T.coeff r)).1
    have hB := (polarSignFold_spec (T.coeff r)).2.1
    have h1 : (polarSignFold (T.coeff r)).1 ^ 2 = 1 := by rw [← sq_abs, hs]; norm_num
    have hBsq : (polarSignFold (T.coeff r)).2 ^ 2 ≤ (Real.pi / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hB 2
    have hrew : (‖T.coeff r‖ / T.l1Norm) *
        (((polarSignFold (T.coeff r)).1 * T.l1Norm) ^ 2 * (2 * Real.pi * T.freq r k) ^ 2 *
          (polarSignFold (T.coeff r)).2 ^ 2) =
        (4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r k) ^ 2 * ‖T.coeff r‖)) *
          (polarSignFold (T.coeff r)).2 ^ 2 := by
      rw [mul_pow, h1]; field_simp [hL1ne]; ring
    rw [hrew]
    have hnn : 0 ≤ 4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r k) ^ 2 * ‖T.coeff r‖) := by positivity
    calc
      (4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r k) ^ 2 * ‖T.coeff r‖)) *
          (polarSignFold (T.coeff r)).2 ^ 2
        ≤ (4 * Real.pi ^ 2 * T.l1Norm * ((T.freq r k) ^ 2 * ‖T.coeff r‖)) * (Real.pi / 2) ^ 2 :=
          mul_le_mul_of_nonneg_left hBsq hnn
      _ = Real.pi ^ 4 * T.l1Norm * ((T.freq r k) ^ 2 * ‖T.coeff r‖) := by ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    have h1 : (polarSignFold (T.coeff r)).1 ^ 2 = 1 := by
      rw [← sq_abs, (polarSignFold_spec (T.coeff r)).1]; norm_num
    rw [mul_pow, h1]; field_simp [hL1ne]; ring

/-- **Proposition 4.4 constant aggregation (Appendix B.4, Eq. (9), p. 8 & p. 22)**:
Combining the function Rademacher constant `C_j^{∞,0}` and the `m = N + d` partial-derivative
constants `C_j^{∞,k}` via Cauchy-Schwarz yields the exact stated constant `C_j^∞` of Eq. (9). -/
theorem prop_4_4_constant_aggregation {m : ℕ} (L1 M I2 I4 : ℝ)
    (_hL1 : 0 ≤ L1) (hM : 0 ≤ M) (_hI2 : 0 ≤ I2) (_hI4 : 0 ≤ I4)
    (J2 J4 : Fin m → ℝ) (hJ2_nn : ∀ k, 0 ≤ J2 k) (hJ4_nn : ∀ k, 0 ≤ J4 k)
    (hJ2_sum : ∑ k : Fin m, J2 k = I2) (hJ4_sum : ∑ k : Fin m, J4 k = I4) :
    (2 * (Real.pi + 1) * L1 + 8 * Real.pi * M * Real.sqrt (m : ℝ) * Real.sqrt L1 * Real.sqrt I2) +
      ∑ k : Fin m, (4 * Real.pi ^ 2 * Real.sqrt L1 * Real.sqrt (J2 k) +
        16 * Real.pi ^ 2 * M * Real.sqrt (m : ℝ) * Real.sqrt L1 * Real.sqrt (J4 k)) ≤
    2 * (Real.pi + 1) * L1 +
      (8 * Real.pi * M + 4 * Real.pi ^ 2) * Real.sqrt (m : ℝ) * Real.sqrt L1 * Real.sqrt I2 +
      16 * M * Real.pi ^ 2 * (m : ℝ) * Real.sqrt L1 * Real.sqrt I4 := by
  have hcs : ∀ (a : Fin m → ℝ), (∀ k, 0 ≤ a k) →
      ∑ k : Fin m, Real.sqrt (a k) ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ k : Fin m, a k) := by
    intro a ha
    have hsq : (∑ k : Fin m, Real.sqrt (a k)) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, a k := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun _ : Fin m => (1 : ℝ)) (g := fun k => Real.sqrt (a k))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h
      have hsq_eq : ∑ k : Fin m, Real.sqrt (a k) ^ 2 = ∑ k : Fin m, a k :=
        Finset.sum_congr rfl (fun k _ => Real.sq_sqrt (ha k))
      rwa [hsq_eq] at h
    have hrhs : (Real.sqrt (m : ℝ) * Real.sqrt (∑ k : Fin m, a k)) ^ 2 =
        (m : ℝ) * ∑ k : Fin m, a k := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sq_sqrt (Finset.sum_nonneg (fun k _ => ha k))]
    have hnn1 : 0 ≤ ∑ k : Fin m, Real.sqrt (a k) :=
      Finset.sum_nonneg (fun k _ => Real.sqrt_nonneg _)
    have hnn2 : 0 ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ k : Fin m, a k) := by positivity
    nlinarith
  have h1 := hcs J2 hJ2_nn
  rw [hJ2_sum] at h1
  have h2 := hcs J4 hJ4_nn
  rw [hJ4_sum] at h2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hmsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hterm1 : 4 * Real.pi ^ 2 * Real.sqrt L1 * ∑ k : Fin m, Real.sqrt (J2 k) ≤
      4 * Real.pi ^ 2 * Real.sqrt L1 * (Real.sqrt (m : ℝ) * Real.sqrt I2) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hterm2 : 16 * Real.pi ^ 2 * M * Real.sqrt (m : ℝ) * Real.sqrt L1 *
      ∑ k : Fin m, Real.sqrt (J4 k) ≤
      16 * Real.pi ^ 2 * M * Real.sqrt (m : ℝ) * Real.sqrt L1 *
        (Real.sqrt (m : ℝ) * Real.sqrt I4) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hterm2_simp : 16 * Real.pi ^ 2 * M * Real.sqrt (m : ℝ) * Real.sqrt L1 *
      (Real.sqrt (m : ℝ) * Real.sqrt I4) =
      16 * M * Real.pi ^ 2 * (m : ℝ) * Real.sqrt L1 * Real.sqrt I4 := by
    calc
      16 * Real.pi ^ 2 * M * Real.sqrt (m : ℝ) * Real.sqrt L1 *
          (Real.sqrt (m : ℝ) * Real.sqrt I4)
        = 16 * M * Real.pi ^ 2 * (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) *
            Real.sqrt L1 * Real.sqrt I4 := by ring
      _ = 16 * M * Real.pi ^ 2 * (m : ℝ) * Real.sqrt L1 * Real.sqrt I4 := by rw [hmsq]
  linarith

/-- **Corollary 4.5 (Appendix B.5, Eq. (10), p. 8 & p. 22)**:
Combining a `C¹` smooth-cutoff approximation `h` of `F_j` within `ε/2` with a Proposition 4.4
RQNN approximation `F̄_R^{n,θ}` of `h` within `ε/2` yields `|F_j - F̄| + ‖∇F_j - ∇F̄‖₂ ≤ ε`
uniformly on any compact set `X` (using `‖v‖₂ ≤ ‖v‖₁`). -/
theorem cor_4_5_C1_triangle_approx {m : ℕ} {ε : ℝ}
    (f h g : ℝ) (df dh dg : Fin m → ℝ)
    (hfh : |f - h| + Real.sqrt (∑ i : Fin m, (df i - dh i) ^ 2) ≤ ε / 2)
    (hhg : |h - g| + ∑ i : Fin m, |dh i - dg i| ≤ ε / 2) :
    |f - g| + Real.sqrt (∑ i : Fin m, (df i - dg i) ^ 2) ≤ ε := by
  have hval : |f - g| ≤ |f - h| + |h - g| := by
    calc
      |f - g| = |(f - h) + (h - g)| := by ring_nf
      _ ≤ |f - h| + |h - g| := abs_add_le _ _
  have hl2_le_l1 : ∀ v : Fin m → ℝ,
      Real.sqrt (∑ i : Fin m, (v i) ^ 2) ≤ ∑ i : Fin m, |v i| := by
    intro v
    have hsq : ∑ i : Fin m, (v i) ^ 2 ≤ (∑ i : Fin m, |v i|) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      calc
        ∑ i : Fin m, (v i) ^ 2 = ∑ i : Fin m, |v i| * |v i| := by
          apply Finset.sum_congr rfl; intro i _; rw [← sq, sq_abs]
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |v i| * |v j| := by
          apply Finset.sum_le_sum; intro i _
          exact Finset.single_le_sum (f := fun j => |v i| * |v j|)
            (fun j _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (Finset.mem_univ i)
    have hnn : 0 ≤ ∑ i : Fin m, |v i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    calc
      Real.sqrt (∑ i : Fin m, (v i) ^ 2)
        ≤ Real.sqrt ((∑ i : Fin m, |v i|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ∑ i : Fin m, |v i| := Real.sqrt_sq hnn
  have hgrad_tri : Real.sqrt (∑ i : Fin m, (df i - dg i) ^ 2) ≤
      Real.sqrt (∑ i : Fin m, (df i - dh i) ^ 2) + Real.sqrt (∑ i : Fin m, (dh i - dg i) ^ 2) := by
    set u : Fin m → ℝ := fun i => df i - dh i
    set v : Fin m → ℝ := fun i => dh i - dg i
    have hsum_eq : ∑ i : Fin m, (df i - dg i) ^ 2 = ∑ i : Fin m, (u i + v i) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _; simp only [u, v]; ring
    rw [hsum_eq]
    have hcs : (∑ i : Fin m, u i * v i) ≤
        Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have hnn : 0 ≤ Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
        positivity
      have hsq_rhs : (Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 =
          (∑ i : Fin m, (u i) ^ 2) * (∑ i : Fin m, (v i) ^ 2) := by
        rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
          Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
      nlinarith
    have hexpand : ∑ i : Fin m, (u i + v i) ^ 2 ≤
        (Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 := by
      have h1 : ∑ i : Fin m, (u i + v i) ^ 2 =
          (∑ i : Fin m, (u i) ^ 2) + 2 * (∑ i : Fin m, u i * v i) + ∑ i : Fin m, (v i) ^ 2 := by
        simp_rw [add_sq, Finset.sum_add_distrib]
        have : ∑ i : Fin m, 2 * u i * v i = 2 * ∑ i : Fin m, u i * v i := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        linarith
      have h2 : (Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2 =
          (∑ i : Fin m, (u i) ^ 2) +
            2 * (Real.sqrt (∑ i : Fin m, (u i) ^ 2) * Real.sqrt (∑ i : Fin m, (v i) ^ 2)) +
          ∑ i : Fin m, (v i) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
          Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        ring
      linarith
    have hnn : 0 ≤ Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2) := by
      positivity
    calc
      Real.sqrt (∑ i : Fin m, (u i + v i) ^ 2)
        ≤ Real.sqrt ((Real.sqrt (∑ i : Fin m, (u i) ^ 2) +
            Real.sqrt (∑ i : Fin m, (v i) ^ 2)) ^ 2) := Real.sqrt_le_sqrt hexpand
      _ = Real.sqrt (∑ i : Fin m, (u i) ^ 2) + Real.sqrt (∑ i : Fin m, (v i) ^ 2) :=
          Real.sqrt_sq hnn
  have hgrad2 := hl2_le_l1 (fun i => dh i - dg i)
  linarith

end QatlibQuantumMachineLearning.Papers.FeedbackRQNN25
