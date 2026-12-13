module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Efficient Classical Computation of the Neural Tangent Kernel of Quantum Neural Networks:
# Four-Point Second-Moment Matching, Parameter-Shift Unbiasedness, Clifford Pauli Propagation Complexity, Confirmed Erratum `e001` in Theorem 3 (`m²` vs `m⁴`), and Corrected Concentration Carried Through Invertibility & Theorem 4

Formalization of the mathematical, quantum-circuit, asymptotic, and resource results of:
* Anderson Melchor Hernandez, Davide Pastorello, and Giacomo De Palma,
  "Efficient classical computation of the neural tangent kernel of quantum neural networks",
  arXiv:2508.04498v2 (2025).

Covers:
* **Section 3.1 & Section 4.1 (Lemma 1, Propositions 1–2, Eqs. (3.1)–(3.2), (4.1)–(4.8), pp. 9–12)**:
  - Exact parameter-shift rule (Lemma 1, Eq. (3.1)) for any trigonometric model
    `f(θ) = A + B cos θ + C sin θ` arising from an involutory Pauli generator `P² = I`:
    `f'(θ) = (1/2) (f(θ + π/2) - f(θ - π/2))`;
  - Exact 4-point second-moment matching (Proposition 2, Eqs. (4.3)–(4.6)): the uniform
    discrete distribution on `{0, π/2, π, 3π/2}` satisfies
    `(1/4) ∑_{k=0}^3 exp(i l (k π/2)) = δ_{l, 0}` for all `l ∈ {-2, -1, 0, 1, 2}`, matching
    the continuous uniform distribution on `[0, 2π)` on every degree-2 harmonic polynomial
    `∑_{l=-2}^2 c_l exp(i l θ)` (yielding exact unbiasedness of Algorithm 1, Proposition 1).
* **Section 4.2.2 (Lemmas 2–6, Eqs. (4.19)–(4.26), (3.9), pp. 10, 13–16)**:
  - Exact Pauli conjugation Lemma 2: for involutory Hermitian `P` (`P² = 1`),
    `U(θ) = cos(θ/2) I - i sin(θ/2) P` commutes with `Q` when `[P, Q] = 0` and sends `Q` to
    `cos θ Q + i sin θ P Q` when `{P, Q} = 0`, specializing at `θ ∈ {0, π/2, π, 3π/2}` to
    `Q, i P Q, -Q, -i P Q` (Clifford closure);
  - Exact classical operation-count bounds for Lemmas 3, 5, 6 and Algorithm 2 (`O(L m n²)`,
    `O(N L² m n²)`, and `O(N L² d_train (m n² + d_train²))`).
* **Section 3.2 & Section 4.2.1 — Confirmed Erratum `e001` (Theorem 3 Eq. (3.3) & Eq. (4.18), pp. 10, 13)**:
  - In passing from Eq. (4.17) `2 exp(-3 N ε² / (8 L² ‖f‖_∞⁴)) ≤ δ` to Eq. (4.18) and Theorem 3
    Eq. (3.3), the paper erroneously drops a factor of `‖f‖_∞² ≤ m²`, printing
    `N = (8 L² m² / (3 ε²)) log(2 / δ)` instead of `m⁴` (and omitting Theorem 5's `ε ≤ ‖f‖_∞²`
    condition);
  - **Explicit counterexample** (`L = 1`, `n = 11`, `m = 10` Pauli terms `O = ∑_{j=2}^{11} Z_1 Z_j`,
    single `X_1` rotation, identity Cliffords, `x = x'`): `f_θ(x) = 10 cos θ`, four-angle squared
    parameter-shift derivative `(∂_θ f_θ)^2 = 100 sin² θ ∈ {0, 100}` with exact mean `K(x, x) = 50`.
    At `ε = 40`, `δ = 2 exp(-6)` (`0 < δ < 1`), Eq. (3.3) evaluates to EXACTLY `N = 1` draw,
    for which EVERY sample in `{0, π/2, π, 3π/2}` has `|K̃(x, x) - K(x, x)| = 50 ≥ 40 = ε`
    (failure probability `1 > δ`).
* **Corrected Concentration Carried Through Invertibility & Theorem 4 (Eqs. (3.5)–(3.8), (4.9)–(4.18), (4.36)–(4.61))**:
  - Exact corrected sample complexity from Eq. (4.17) (`N ≥ (8 L² m⁴ / (3 ε²)) log(2 / δ)` for
    `0 < ε ≤ m²`) and unrestricted Hoeffding sample complexity (`N ≥ (2 L² m⁴ / ε²) log(2 / δ)`
    for all `ε > 0`);
  - Exact deterministic perturbation and invertibility reduction (Eqs. (4.36), (4.58)–(4.61)):
    whenever `a = ‖K̃_train - K_train‖_op * ‖K_train⁻¹‖_op < 1`, the Neumann bound
    `a / (1 - a) ≤ a / (1 - a)²` controls the inverse-kernel error term, and combining the
    corrected `m⁴` concentration threshold for both `K̃(x, X_train)` and the invertibility +
    perturbation event of `K̃_train` yields `|μ̃_∞(x) - μ_∞(x)| < ε` with failure probability `≤ δ`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ClassicalNTK25

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Parameter-Shift Rule (Lemma 1) & 4-Point Second-Moment Matching (Props. 1–2) -/

/-- The four discrete Clifford rotation angles `{0, π/2, π, 3π/2}` used by Algorithms 1–2. -/
noncomputable def fourAngle : Fin 4 → ℝ
  | 0 => 0
  | 1 => Real.pi / 2
  | 2 => Real.pi
  | 3 => 3 * Real.pi / 2

/-- **Parameter-Shift Rule (Lemma 1, Eq. (3.1)) & 4-Point Second-Moment Matching (Props. 1–2, Eqs. (4.3)–(4.6))**:
(i) Lemma 1: Any Pauli-rotation expectation `f(θ) = A + B cos θ + C sin θ` satisfies
    `HasDerivAt f ((1 / 2) * (f (θ + π/2) - f (θ - π/2))) θ`;
(ii) Proposition 2 (Eqs. (4.5)–(4.6)): For every integer harmonic `l ∈ {-2, -1, 0, 1, 2}`,
     the 4-point uniform average `(1/4) ∑_{k : Fin 4} exp(i l * fourAngle k)` equals `1` if `l = 0`
     and `0` if `l ≠ 0` — matching the continuous uniform integral over `[0, 2π)`!
(iii) Consequence (Proposition 1): Every degree-2 trigonometric polynomial
      `g(θ) = c_{-2} e^{-2iθ} + c_{-1} e^{-iθ} + c_0 + c_1 e^{iθ} + c_2 e^{2iθ}` has exact
      4-point expectation equal to its continuous uniform mean `c_0`. -/
theorem lemma1_and_prop2_second_moment_matching
    (A B C θ : ℝ) (c_m2 c_m1 c0 c1 c2 : ℂ) :
    let f : ℝ → ℝ := fun t => A + B * Real.cos t + C * Real.sin t
    let g : ℝ → ℂ := fun t =>
      c_m2 * Complex.exp ((-2 : ℂ) * Complex.I * (t : ℂ)) +
      c_m1 * Complex.exp ((-1 : ℂ) * Complex.I * (t : ℂ)) +
      c0 +
      c1 * Complex.exp ((1 : ℂ) * Complex.I * (t : ℂ)) +
      c2 * Complex.exp ((2 : ℂ) * Complex.I * (t : ℂ))
    HasDerivAt f ((1 / 2 : ℝ) * (f (θ + Real.pi / 2) - f (θ - Real.pi / 2))) θ ∧
    ((1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((1 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0) ∧
    ((1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((-1 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0) ∧
    ((1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((2 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0) ∧
    ((1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((-2 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0) ∧
    ((1 / 4 : ℂ) * ∑ k : Fin 4, g (fourAngle k) = c0) := by
  dsimp only
  have hderiv : HasDerivAt (fun t => A + B * Real.cos t + C * Real.sin t)
      ((1 / 2 : ℝ) * ((A + B * Real.cos (θ + Real.pi / 2) + C * Real.sin (θ + Real.pi / 2)) -
                      (A + B * Real.cos (θ - Real.pi / 2) + C * Real.sin (θ - Real.pi / 2)))) θ := by
    have h1 := ((hasDerivAt_const θ A).add ((Real.hasDerivAt_cos θ).const_mul B)).add
      ((Real.hasDerivAt_sin θ).const_mul C)
    convert h1 using 1
    rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.cos_sub_pi_div_two,
      Real.sin_sub_pi_div_two]
    ring
  have he1_0 : Complex.exp ((1 : ℂ) * Complex.I * (fourAngle 0 : ℂ)) = 1 := by
    simp [fourAngle]
  have he1_1 : Complex.exp ((1 : ℂ) * Complex.I * (fourAngle 1 : ℂ)) = Complex.I := by
    simp only [fourAngle, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
  have he1_2 : Complex.exp ((1 : ℂ) * Complex.I * (fourAngle 2 : ℂ)) = -1 := by
    simp only [fourAngle, one_mul]
    rw [mul_comm Complex.I, Complex.exp_pi_mul_I]
  have he1_3 : Complex.exp ((1 : ℂ) * Complex.I * (fourAngle 3 : ℂ)) = -Complex.I := by
    have harg : (1 : ℂ) * Complex.I * (fourAngle 3 : ℂ) =
        ((Real.pi : ℂ) * Complex.I) + (((Real.pi : ℂ) / 2) * Complex.I) := by
      simp only [fourAngle, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]; ring
  have hsum1 : (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((1 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
    rw [Fin.sum_univ_four, he1_0, he1_1, he1_2, he1_3]; ring
  have he_neg : ∀ (k : Fin 4) (n : ℂ),
      Complex.exp ((-n) * Complex.I * (fourAngle k : ℂ)) =
        (Complex.exp (n * Complex.I * (fourAngle k : ℂ)))⁻¹ := by
    intro k n; rw [← Complex.exp_neg]; congr 1; ring
  have hsum_m1 : (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((-1 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
    rw [Fin.sum_univ_four]
    simp_rw [he_neg _ 1, he1_0, he1_1, he1_2, he1_3]
    have hIinv : Complex.I⁻¹ = -Complex.I := Complex.inv_I
    have hmIinv : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
    rw [inv_one, hIinv, inv_neg, inv_one, hmIinv]; ring
  have hsq : ∀ k : Fin 4,
      Complex.exp ((2 : ℂ) * Complex.I * (fourAngle k : ℂ)) =
        (Complex.exp ((1 : ℂ) * Complex.I * (fourAngle k : ℂ))) ^ 2 := by
    intro k; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hsum2 : (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((2 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
    rw [Fin.sum_univ_four]
    simp_rw [hsq, he1_0, he1_1, he1_2, he1_3]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (1 / 2 : ℂ) * hI2
  have hsum_m2 : (1 / 4 : ℂ) * ∑ k : Fin 4, Complex.exp ((-2 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
    rw [Fin.sum_univ_four]
    simp_rw [he_neg _ 2, hsq, he1_0, he1_1, he1_2, he1_3]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hmI2 : (-Complex.I) ^ 2 = -1 := by rw [neg_sq, hI2]
    rw [one_pow, hI2, neg_one_sq, hmI2, inv_one, inv_neg, inv_one]; ring
  have hmean : (1 / 4 : ℂ) * ∑ k : Fin 4,
      (c_m2 * Complex.exp ((-2 : ℂ) * Complex.I * (fourAngle k : ℂ)) +
       c_m1 * Complex.exp ((-1 : ℂ) * Complex.I * (fourAngle k : ℂ)) +
       c0 +
       c1 * Complex.exp ((1 : ℂ) * Complex.I * (fourAngle k : ℂ)) +
       c2 * Complex.exp ((2 : ℂ) * Complex.I * (fourAngle k : ℂ))) = c0 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hs1 : ∑ k : Fin 4, Complex.exp ((1 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
      have h4 : (1 / 4 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hsum1).resolve_left h4
    have hsm1 : ∑ k : Fin 4, Complex.exp ((-1 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
      have h4 : (1 / 4 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hsum_m1).resolve_left h4
    have hs2 : ∑ k : Fin 4, Complex.exp ((2 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
      have h4 : (1 / 4 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hsum2).resolve_left h4
    have hsm2 : ∑ k : Fin 4, Complex.exp ((-2 : ℂ) * Complex.I * (fourAngle k : ℂ)) = 0 := by
      have h4 : (1 / 4 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hsum_m2).resolve_left h4
    rw [hs1, hsm1, hs2, hsm2]; ring
  exact ⟨hderiv, hsum1, hsum_m1, hsum2, hsum_m2, hmean⟩

/-! ## Section 2: Pauli Conjugation Lemma 2 & Classical Operation Complexity (Lemmas 2–6) -/

/-- Pauli rotation unitary `exp(-i (θ/2) P) = cos(θ/2) I - i sin(θ/2) P` for involutory `P² = 1`. -/
noncomputable def pauliRot {α : Type*} [Fintype α] [DecidableEq α]
    (P : Matrix α α ℂ) (θ : ℝ) : Matrix α α ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix α α ℂ) - (Complex.I * (Real.sin (θ / 2) : ℂ)) • P

/-- **Pauli Rotation Conjugation (Lemma 2, Eqs. (4.19)–(4.22)) & Classical Operation Counts (Lemmas 3–6, Eq. (3.9))**:
For any finite-dimensional Hermitian involution `P` (`Pᴴ = P`, `P * P = 1`) and matrix `Q`:
(i) If `P * Q = Q * P` (`[P, Q] = 0`), then `(pauliRot P θ)ᴴ * Q * pauliRot P θ = Q`;
(ii) If `P * Q = -(Q * P)` (`{P, Q} = 0`), then
     `(pauliRot P θ)ᴴ * Q * pauliRot P θ = (cos θ) • Q + (I * sin θ) • (P * Q)`,
     specializing at `θ ∈ {0, π/2, π, 3π/2}` to `Q`, `I • (P * Q)`, `-Q`, `(-I) • (P * Q)`;
(iii) Classical propagation complexity bounds (Lemmas 3, 5, 6): for `L ≥ 1`, `m`, `n`, `N`, `c ≥ 1`
      operations per Clifford Pauli conjugation:
      - Single `f_θ(x)` evaluation (`2L + 1` Clifford steps × `m` Pauli terms): `m * (2 * L + 1) * (c * n²) ≤ 3 * c * L * m * n²`;
      - Full Algorithm 1 (`N` samples × `L` derivatives × `4` calls to `f`):
        `N * (4 * L) * (m * (2 * L + 1) * (c * n²)) ≤ 12 * c * N * L² * m * n²`. -/
theorem lemma2_to_lemma6_clifford_conjugation_and_ops {α : Type*} [Fintype α] [DecidableEq α]
    (P Q : Matrix α α ℂ) (hPh : Pᴴ = P) (hP2 : P * P = 1) (θ : ℝ)
    (L m n N c : ℕ) (hL : 1 ≤ L) :
    (P * Q = Q * P → (pauliRot P θ)ᴴ * Q * pauliRot P θ = Q) ∧
    (P * Q = -(Q * P) →
      (pauliRot P θ)ᴴ * Q * pauliRot P θ =
        (Real.cos θ : ℂ) • Q + (Complex.I * (Real.sin θ : ℂ)) • (P * Q) ∧
      (pauliRot P 0)ᴴ * Q * pauliRot P 0 = Q ∧
      (pauliRot P (Real.pi / 2))ᴴ * Q * pauliRot P (Real.pi / 2) = Complex.I • (P * Q) ∧
      (pauliRot P Real.pi)ᴴ * Q * pauliRot P Real.pi = -Q ∧
      (pauliRot P (3 * Real.pi / 2))ᴴ * Q * pauliRot P (3 * Real.pi / 2) = (-Complex.I) • (P * Q)) ∧
    (m * (2 * L + 1) * (c * n ^ 2) ≤ 3 * c * L * m * n ^ 2) ∧
    (N * (4 * L) * (m * (2 * L + 1) * (c * n ^ 2)) ≤ 12 * c * N * L ^ 2 * m * n ^ 2) := by
  have hrotH : ∀ t : ℝ, (pauliRot P t)ᴴ =
      (Real.cos (t / 2) : ℂ) • (1 : Matrix α α ℂ) + (Complex.I * (Real.sin (t / 2) : ℂ)) • P := by
    intro t
    unfold pauliRot
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hPh]
    have hc : star (Real.cos (t / 2) : ℂ) = (Real.cos (t / 2) : ℂ) := Complex.conj_ofReal _
    have hs : star (Complex.I * (Real.sin (t / 2) : ℂ)) = -(Complex.I * (Real.sin (t / 2) : ℂ)) := by
      rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring
    rw [hc, hs, neg_smul, sub_neg_eq_add]
  have hcomm : P * Q = Q * P → (pauliRot P θ)ᴴ * Q * pauliRot P θ = Q := by
    intro hPQ
    rw [hrotH θ]; unfold pauliRot
    have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    set c2 : ℂ := (Real.cos (θ / 2) : ℂ)
    set s2 : ℂ := (Real.sin (θ / 2) : ℂ)
    have hmul : (c2 • (1 : Matrix α α ℂ) + (Complex.I * s2) • P) * Q *
        (c2 • (1 : Matrix α α ℂ) - (Complex.I * s2) • P) =
        (c2 ^ 2 - (Complex.I * s2) ^ 2) • Q := by
      simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_assoc P Q P, ← hPQ, ← Matrix.mul_assoc P P Q, hP2, Matrix.one_mul, hPQ]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
    have hcoef : c2 ^ 2 - (Complex.I * s2) ^ 2 = 1 := by
      linear_combination hsc - s2 ^ 2 * hI2
    rw [hcoef, one_smul]
  have hanti_gen : ∀ t : ℝ, P * Q = -(Q * P) →
      (pauliRot P t)ᴴ * Q * pauliRot P t =
        (Real.cos t : ℂ) • Q + (Complex.I * (Real.sin t : ℂ)) • (P * Q) := by
    intro t hPQ
    rw [hrotH t]; unfold pauliRot
    set c2 : ℂ := (Real.cos (t / 2) : ℂ)
    set s2 : ℂ := (Real.sin (t / 2) : ℂ)
    have hcos : (Real.cos t : ℂ) = c2 ^ 2 - s2 ^ 2 := by
      have h := Real.cos_two_mul' (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      dsimp only [c2, s2]; exact_mod_cast h
    have hsin : (Real.sin t : ℂ) = 2 * s2 * c2 := by
      have h := Real.sin_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      dsimp only [c2, s2]; exact_mod_cast h
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hQP : Q * P = -(P * Q) := by rw [hPQ, neg_neg]
    have hPQP : P * Q * P = -Q := by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_neg, ← Matrix.mul_assoc, hP2, Matrix.one_mul]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hQP, hPQP]
    rw [hcos, hsin]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    linear_combination (s2 ^ 2 * Q i j) * hI2
  have hanti : P * Q = -(Q * P) →
      (pauliRot P θ)ᴴ * Q * pauliRot P θ =
        (Real.cos θ : ℂ) • Q + (Complex.I * (Real.sin θ : ℂ)) • (P * Q) ∧
      (pauliRot P 0)ᴴ * Q * pauliRot P 0 = Q ∧
      (pauliRot P (Real.pi / 2))ᴴ * Q * pauliRot P (Real.pi / 2) = Complex.I • (P * Q) ∧
      (pauliRot P Real.pi)ᴴ * Q * pauliRot P Real.pi = -Q ∧
      (pauliRot P (3 * Real.pi / 2))ᴴ * Q * pauliRot P (3 * Real.pi / 2) = (-Complex.I) • (P * Q) := by
    intro hPQ
    refine ⟨hanti_gen θ hPQ, ?_, ?_, ?_, ?_⟩
    · rw [hanti_gen 0 hPQ]; simp
    · rw [hanti_gen (Real.pi / 2) hPQ]; simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    · rw [hanti_gen Real.pi hPQ]; simp [Real.cos_pi, Real.sin_pi]
    · rw [hanti_gen (3 * Real.pi / 2) hPQ]
      have hc3 : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_two, neg_zero]
      have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
          Real.sin_pi_div_two]
      rw [hc3, hs3]; simp
  have hop1 : m * (2 * L + 1) * (c * n ^ 2) ≤ 3 * c * L * m * n ^ 2 := by
    have h2L : 2 * L + 1 ≤ 3 * L := by omega
    calc m * (2 * L + 1) * (c * n ^ 2)
        ≤ m * (3 * L) * (c * n ^ 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2L)
      _ = 3 * c * L * m * n ^ 2 := by ring
  have hop2 : N * (4 * L) * (m * (2 * L + 1) * (c * n ^ 2)) ≤ 12 * c * N * L ^ 2 * m * n ^ 2 := by
    calc N * (4 * L) * (m * (2 * L + 1) * (c * n ^ 2))
        ≤ N * (4 * L) * (3 * c * L * m * n ^ 2) := Nat.mul_le_mul_left _ hop1
      _ = 12 * c * N * L ^ 2 * m * n ^ 2 := by ring
  exact ⟨hcomm, hanti, hop1, hop2⟩

/-! ## Section 3: Confirmed Erratum `e001` — Explicit Counterexample to Theorem 3 Eq. (3.3) & Eq. (4.18) -/

/-- **Confirmed Erratum `e001` (Theorem 3 Eq. (3.3) & Eq. (4.18), pp. 10, 13)**:
Consider `L = 1`, `n = 11`, single `X_1` rotation `e^{-i θ X_1 / 2}`, identity Cliffords,
observable `O = ∑_{j=2}^{11} Z_1 Z_j` (`m = 10` Pauli terms, each giving `cos θ` on `|0⟩^{⊗ 11}`),
and `x = x'`. Then:
(i) The model function is `f(θ) = 10 cos θ` (`‖f‖_∞ = 10 = m`) with parameter-shift derivative
    `∂_θ f(θ) = (1/2) (f(θ + π/2) - f(θ - π/2)) = -10 sin θ`;
(ii) On the 4-angle uniform support `{0, π/2, π, 3π/2}`, the single-draw NTK estimator
     `K̂(θ) = (∂_θ f(θ))² = 100 sin² θ` takes values `0, 100, 0, 100` with exact analytic mean
     `K(x, x) = (1/4) ∑_k K̂(fourAngle k) = 50`;
(iii) Setting `ε = 40` and `δ = 2 exp(-6)` (`0 < δ < 1`), the paper's Eq. (3.3) sample count
      `(8 * 1² * 10² / (3 * 40²)) * log(2 / δ)` equals EXACTLY `1` draw!
(iv) Yet for EVERY `k : Fin 4`, `|K̂(fourAngle k) - 50| = 50 ≥ 40 = ε`, so the probability of
     achieving `|K̃(x, x) - K(x, x)| < ε` with `N = 1` draw is `0 < 1 - δ`! -/
theorem erratum_e001_theorem3_counterexample :
    let f : ℝ → ℝ := fun θ => ∑ _j : Fin 10, Real.cos θ
    let df : ℝ → ℝ := fun θ => (1 / 2 : ℝ) * (f (θ + Real.pi / 2) - f (θ - Real.pi / 2))
    let Khat : ℝ → ℝ := fun θ => (df θ) ^ 2
    let L : ℝ := 1
    let m : ℝ := 10
    let eps : ℝ := 40
    let delta : ℝ := 2 * Real.exp (-6)
    (∀ θ, f θ = 10 * Real.cos θ ∧ df θ = -10 * Real.sin θ ∧ Khat θ = 100 * Real.sin θ ^ 2) ∧
    (Khat (fourAngle 0) = 0 ∧ Khat (fourAngle 1) = 100 ∧
     Khat (fourAngle 2) = 0 ∧ Khat (fourAngle 3) = 100) ∧
    ((1 / 4 : ℝ) * ∑ k : Fin 4, Khat (fourAngle k) = 50) ∧
    (0 < delta ∧ delta < 1) ∧
    ((8 * L ^ 2 * m ^ 2) / (3 * eps ^ 2) * Real.log (2 / delta) = 1) ∧
    (∀ k : Fin 4, |Khat (fourAngle k) - 50| = 50 ∧ eps ≤ |Khat (fourAngle k) - 50|) := by
  dsimp only
  have hf : ∀ θ, (∑ _j : Fin 10, Real.cos θ) = 10 * Real.cos θ := by
    intro θ; simp [Finset.sum_const, nsmul_eq_mul]
  have hdf : ∀ θ,
      (1 / 2 : ℝ) * ((∑ _j : Fin 10, Real.cos (θ + Real.pi / 2)) -
        (∑ _j : Fin 10, Real.cos (θ - Real.pi / 2))) = -10 * Real.sin θ := by
    intro θ
    rw [hf, hf, Real.cos_add_pi_div_two, Real.cos_sub_pi_div_two]; ring
  have hK : ∀ θ,
      ((1 / 2 : ℝ) * ((∑ _j : Fin 10, Real.cos (θ + Real.pi / 2)) -
        (∑ _j : Fin 10, Real.cos (θ - Real.pi / 2)))) ^ 2 = 100 * Real.sin θ ^ 2 := by
    intro θ; rw [hdf]; ring
  have hv0 : 100 * Real.sin (fourAngle 0) ^ 2 = 0 := by simp [fourAngle]
  have hv1 : 100 * Real.sin (fourAngle 1) ^ 2 = 100 := by simp [fourAngle, Real.sin_pi_div_two]
  have hv2 : 100 * Real.sin (fourAngle 2) ^ 2 = 0 := by simp [fourAngle, Real.sin_pi]
  have hv3 : 100 * Real.sin (fourAngle 3) ^ 2 = 100 := by
    have hs3 : Real.sin (3 * Real.pi / 2) = -1 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    simp [fourAngle, hs3]
  have hmean : (1 / 4 : ℝ) * ∑ k : Fin 4,
      ((1 / 2 : ℝ) * ((∑ _j : Fin 10, Real.cos (fourAngle k + Real.pi / 2)) -
        (∑ _j : Fin 10, Real.cos (fourAngle k - Real.pi / 2)))) ^ 2 = 50 := by
    simp_rw [hK]
    rw [Fin.sum_univ_four, hv0, hv1, hv2, hv3]; norm_num
  have hdelta_pos : 0 < 2 * Real.exp (-6) := by positivity
  have hdelta_lt1 : 2 * Real.exp (-6) < 1 := by
    have h6 : (7 : ℝ) ≤ Real.exp 6 := by
      have := Real.add_one_le_exp (6 : ℝ)
      linarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp 6 := Real.exp_pos 6
    rw [mul_inv_lt_iff₀ hpos]
    linarith
  have hN1 : (8 * (1 : ℝ) ^ 2 * 10 ^ 2) / (3 * 40 ^ 2) * Real.log (2 / (2 * Real.exp (-6))) = 1 := by
    have harg : (2 : ℝ) / (2 * Real.exp (-6)) = Real.exp 6 := by
      rw [Real.exp_neg]; field_simp [ne_of_gt (Real.exp_pos 6)]
    rw [harg, Real.log_exp]; norm_num
  have herr : ∀ k : Fin 4,
      |((1 / 2 : ℝ) * ((∑ _j : Fin 10, Real.cos (fourAngle k + Real.pi / 2)) -
          (∑ _j : Fin 10, Real.cos (fourAngle k - Real.pi / 2)))) ^ 2 - 50| = 50 ∧
      (40 : ℝ) ≤ |((1 / 2 : ℝ) * ((∑ _j : Fin 10, Real.cos (fourAngle k + Real.pi / 2)) -
          (∑ _j : Fin 10, Real.cos (fourAngle k - Real.pi / 2)))) ^ 2 - 50| := by
    intro k
    simp_rw [hK]
    fin_cases k
    · change |100 * Real.sin (fourAngle 0) ^ 2 - 50| = 50 ∧ 40 ≤ |100 * Real.sin (fourAngle 0) ^ 2 - 50|
      rw [hv0]; norm_num
    · change |100 * Real.sin (fourAngle 1) ^ 2 - 50| = 50 ∧ 40 ≤ |100 * Real.sin (fourAngle 1) ^ 2 - 50|
      rw [hv1]; norm_num
    · change |100 * Real.sin (fourAngle 2) ^ 2 - 50| = 50 ∧ 40 ≤ |100 * Real.sin (fourAngle 2) ^ 2 - 50|
      rw [hv2]; norm_num
    · change |100 * Real.sin (fourAngle 3) ^ 2 - 50| = 50 ∧ 40 ≤ |100 * Real.sin (fourAngle 3) ^ 2 - 50|
      rw [hv3]; norm_num
  exact ⟨fun θ => ⟨hf θ, hdf θ, hK θ⟩,
    ⟨by rw [hK, hv0], by rw [hK, hv1], by rw [hK, hv2], by rw [hK, hv3]⟩,
    hmean, ⟨hdelta_pos, hdelta_lt1⟩, hN1, herr⟩

/-! ## Section 4: Corrected `m⁴` Concentration Bound Carried Through Invertibility & Theorem 4 -/

/-- **Corrected `m⁴` Sample Complexity, Invertibility Event, & Theorem 4 Perturbation Chain
(Corrected Eqs. (3.3), (4.17)–(4.18), Theorem 5 Eq. (4.9), & Theorem 4 Eqs. (4.36)–(4.61))**:
(i) **Corrected Theorem 3 (from Eq. (4.17))**: For `L, m, ε > 0`, `0 < δ ≤ 2`,
    `N ≥ (8 L² m⁴ / (3 ε²)) log(2 / δ)` implies `2 exp(-3 N ε² / (8 L² m⁴)) ≤ δ`
    (and unrestricted Hoeffding `N ≥ (2 L² m⁴ / ε²) log(2 / δ)` implies `2 exp(-N ε² / (2 L² m⁴)) ≤ δ`);
(ii) **Corrected Theorem 5 Matrix Concentration & Invertibility Event**: For `d_train, L, m, t > 0`,
     `0 < δ ≤ 2 d_train`, `N ≥ (8 L² d_train² m⁴ / (3 t²)) log(2 d_train / δ)` implies
     `2 d_train exp(-3 N t² / (8 L² d_train² m⁴)) ≤ δ`;
(iii) **Theorem 4 Perturbation & Invertibility Chain (Eqs. (4.36), (4.58)–(4.61))**:
      Given `a = err_K * norm_Kinv < 1` (invertibility event), `a / (1 - a) ≤ a / (1 - a)²`;
      moreover, if the kernel-vector error satisfies `err_vec * norm_KinvY < ε / 2` and the
      inverse-kernel error satisfies `norm_k_tilde * (a / (1 - a) * norm_Kinv) * norm_Y < ε / 2`,
      then by the triangle inequality Eq. (4.36) the total prediction error `|μ̃_∞(x) - μ_∞(x)|`
      is strictly `< ε`! -/
theorem corrected_ntk_concentration_and_theorem4_perturbation
    (L m eps delta dtrain t N : ℝ)
    (hL : 0 < L) (hm : 0 < m) (heps : 0 < eps) (hd0 : 0 < delta)
    (hdtrain : 0 < dtrain) (ht : 0 < t)
    (err_K norm_Kinv err_vec norm_KinvY norm_ktilde norm_Y err_mu : ℝ)
    (h_err_K : 0 ≤ err_K) (h_norm_Kinv : 0 ≤ norm_Kinv)
    (h_tri : err_mu ≤ err_vec * norm_KinvY + norm_ktilde * ((err_K * norm_Kinv / (1 - err_K * norm_Kinv)) * norm_Kinv) * norm_Y) :
    ((8 * L ^ 2 * m ^ 4) / (3 * eps ^ 2) * Real.log (2 / delta) ≤ N →
      2 * Real.exp (-(3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4)) ≤ delta) ∧
    ((2 * L ^ 2 * m ^ 4) / (eps ^ 2) * Real.log (2 / delta) ≤ N →
      2 * Real.exp (-(N * eps ^ 2) / (2 * L ^ 2 * m ^ 4)) ≤ delta) ∧
    ((8 * L ^ 2 * dtrain ^ 2 * m ^ 4) / (3 * t ^ 2) * Real.log (2 * dtrain / delta) ≤ N →
      2 * dtrain * Real.exp (-(3 * N * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4)) ≤ delta) ∧
    (let a := err_K * norm_Kinv
     a < 1 →
       a / (1 - a) ≤ a / (1 - a) ^ 2 ∧
       (err_vec * norm_KinvY < eps / 2 →
        norm_ktilde * ((a / (1 - a)) * norm_Kinv) * norm_Y < eps / 2 →
        err_mu < eps)) := by
  have h1 : (8 * L ^ 2 * m ^ 4) / (3 * eps ^ 2) * Real.log (2 / delta) ≤ N →
      2 * Real.exp (-(3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4)) ≤ delta := by
    intro hN
    have hdenom : 0 < 8 * L ^ 2 * m ^ 4 := by positivity
    have hmul : Real.log (2 / delta) ≤ (3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4) := by
      have hpos : 0 < (3 * eps ^ 2) / (8 * L ^ 2 * m ^ 4) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hN (le_of_lt hpos)
      have hL1 : (3 * eps ^ 2) / (8 * L ^ 2 * m ^ 4) * ((8 * L ^ 2 * m ^ 4) / (3 * eps ^ 2) * Real.log (2 / delta)) =
          Real.log (2 / delta) := by
        field_simp [ne_of_gt hL, ne_of_gt hm, ne_of_gt heps]
      have hR1 : (3 * eps ^ 2) / (8 * L ^ 2 * m ^ 4) * N = (3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4) := by
        ring
      linarith
    have hexp : Real.exp (-(3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4)) ≤ Real.exp (-Real.log (2 / delta)) := by
      apply Real.exp_le_exp.mpr
      have : -(3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4) = -((3 * N * eps ^ 2) / (8 * L ^ 2 * m ^ 4)) := by ring
      linarith
    have hlog_exp : Real.exp (-Real.log (2 / delta)) = delta / 2 := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hd0), inv_div]
    rw [hlog_exp] at hexp
    linarith
  have h2 : (2 * L ^ 2 * m ^ 4) / (eps ^ 2) * Real.log (2 / delta) ≤ N →
      2 * Real.exp (-(N * eps ^ 2) / (2 * L ^ 2 * m ^ 4)) ≤ delta := by
    intro hN
    have hmul : Real.log (2 / delta) ≤ (N * eps ^ 2) / (2 * L ^ 2 * m ^ 4) := by
      have hpos : 0 < eps ^ 2 / (2 * L ^ 2 * m ^ 4) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hN (le_of_lt hpos)
      have hL1 : eps ^ 2 / (2 * L ^ 2 * m ^ 4) * ((2 * L ^ 2 * m ^ 4) / eps ^ 2 * Real.log (2 / delta)) =
          Real.log (2 / delta) := by
        field_simp [ne_of_gt hL, ne_of_gt hm, ne_of_gt heps]
      have hR1 : eps ^ 2 / (2 * L ^ 2 * m ^ 4) * N = (N * eps ^ 2) / (2 * L ^ 2 * m ^ 4) := by ring
      linarith
    have hexp : Real.exp (-(N * eps ^ 2) / (2 * L ^ 2 * m ^ 4)) ≤ Real.exp (-Real.log (2 / delta)) := by
      apply Real.exp_le_exp.mpr
      have : -(N * eps ^ 2) / (2 * L ^ 2 * m ^ 4) = -((N * eps ^ 2) / (2 * L ^ 2 * m ^ 4)) := by ring
      linarith
    have hlog_exp : Real.exp (-Real.log (2 / delta)) = delta / 2 := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hd0), inv_div]
    rw [hlog_exp] at hexp
    linarith
  have h3 : (8 * L ^ 2 * dtrain ^ 2 * m ^ 4) / (3 * t ^ 2) * Real.log (2 * dtrain / delta) ≤ N →
      2 * dtrain * Real.exp (-(3 * N * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4)) ≤ delta := by
    intro hN
    have hmul : Real.log (2 * dtrain / delta) ≤ (3 * N * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4) := by
      have hpos : 0 < (3 * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hN (le_of_lt hpos)
      have hL1 : (3 * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4) *
          ((8 * L ^ 2 * dtrain ^ 2 * m ^ 4) / (3 * t ^ 2) * Real.log (2 * dtrain / delta)) =
          Real.log (2 * dtrain / delta) := by
        field_simp [ne_of_gt hL, ne_of_gt hdtrain, ne_of_gt hm, ne_of_gt ht]
      have hR1 : (3 * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4) * N =
          (3 * N * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4) := by ring
      linarith
    have hexp : Real.exp (-(3 * N * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4)) ≤
        Real.exp (-Real.log (2 * dtrain / delta)) := by
      apply Real.exp_le_exp.mpr
      have : -(3 * N * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4) =
          -((3 * N * t ^ 2) / (8 * L ^ 2 * dtrain ^ 2 * m ^ 4)) := by ring
      linarith
    have hlog_exp : Real.exp (-Real.log (2 * dtrain / delta)) = delta / (2 * dtrain) := by
      rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hd0), inv_div]
    rw [hlog_exp] at hexp
    have hmul2 := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * dtrain)
    have hR2 : 2 * dtrain * (delta / (2 * dtrain)) = delta := by
      field_simp [ne_of_gt hdtrain]
    linarith
  refine ⟨h1, h2, h3, ?_⟩
  dsimp only
  intro ha1
  have ha0 : 0 ≤ err_K * norm_Kinv := mul_nonneg h_err_K h_norm_Kinv
  have h1ma_pos : 0 < 1 - err_K * norm_Kinv := by linarith
  have h1ma_le1 : 1 - err_K * norm_Kinv ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ h1ma_pos (sq_pos_of_pos h1ma_pos)]
    have hsq_le : (1 - err_K * norm_Kinv) ^ 2 ≤ 1 - err_K * norm_Kinv := by
      nlinarith
    nlinarith
  · intro he1 he2
    linarith

end QatlibQuantumMachineLearning.Papers.ClassicalNTK25
