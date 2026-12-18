module

public import QatlibQuantumMachineLearning.Papers.LocalGlobQK26.SpikeGeometry
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benign Overfitting, Spiky–Smooth Matrix Perturbation, and Errata `e003`–`e004` (`LocalGlobQK26`, Part 3)

Formalizes Section 3.4 (Theorem 3.2, Eq. (12)), Appendix D (Theorem D.1, Eqs. (19)–(32)), and
Appendix E of Joachim Tomasi, Sandrine Anthoine, and Hachem Kadri,
*Benign Overfitting with Quantum Kernels* (`arXiv:2503.17020v2`), together with verified Lean
counterexamples for errata `e003` and `e004`:

* **Spiky–Smooth Matrix Perturbation & Exact Interpolation (Appendix D, pp. 15–16)**:
  For `K_{ρ,q} = K + ρ K^{⊙ q} = (K + ρ I) + ρ E(q)` with `K ⪰ 0`, unit diagonal, and off-diagonal
  entries bounded by `m`, when `ρ > 0` and `n m^q < 1`, we prove the Rayleigh lower bound
  `vᵀ K_{ρ,q} v ≥ ρ (1 - n m^q) ‖v‖²`, strict positive definiteness `K_{ρ,q}.PosDef`,
  exact training interpolation `K_{ρ,q} K_{ρ,q}⁻¹ Y = Y`, inverse operator-norm bound
  `‖K_{ρ,q}⁻¹‖_op ≤ 1 / (ρ (1 - n m^q))`, and exact resolvent perturbation bound
  `‖K_{ρ,q}⁻¹ - (K + ρ I)⁻¹‖_op ≤ n m^q / (ρ (1 - n m^q))`.
* **Error Decomposition & Asymptotic Consistency (Eqs. (12), (19)–(28), (31), Theorem D.1, Repaired
  Theorem 3.2)**: Proves `E_x[(f̂_{ρ,q} - f^*)²] ≤ A_{0,n} + A_{1,n} + A_{2,n}`, deterministic
  good-event bounds `A_{1,n} ≤ B_{1,n}` (Eq. (21)) and `A_{2,n} ≤ B_{2,n}` (Eq. (22)),
  `B_{0,n}, B_{1,n}, B_{2,n} → 0`, union-bound high-probability consistency in probability, and
  the repaired cosine bandwidth instantiation `q_n ≥ C n^ξ ln n` for any `c ≠ 0`.
* **Erratum `e003` (Theorem 3.2 `c = 0` counterexample)**: At `c = 0`, `k_B ≡ 1` makes `K_{ρ,q}`
  rank-1 and singular for all `n ≥ 2`, preventing interpolation of any non-constant labels.
* **Erratum `e004` (Eq. (29) 1-qubit counterexample & Theorem D.1 proof-step audit)**:
  1. On a 3-point distribution over actual 1-qubit pure states (`m = 1, p ≤ 4, n = 10000,
     ρ = 1/2000, σ = 1, f^* = 0`), the true expected excess risk of the paper's unscaled ridge
     estimator `(K + ρ I_n)⁻¹ Y_n` strictly exceeds Eq. (29) (`(4/n)(1 + 1/(ρ n))`), because
     Bach (2024) Prop. 7.6 was applied with `λ = ρ_n` instead of `λ = ρ_n / n`.
  2. Refutes the multiplicative probability bound `(1 - p_0)(1 - p_1)(1 - p_2)` for dependent
     events and records the extraneous `n²` denominator typo in Eq. (32) relative to Eq. (21).
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ENNReal
open MeasureTheory

namespace QatlibQuantumMachineLearning.Papers.LocalGlobQK26

noncomputable section

/-! ## Section 1: Spiky–Smooth Gram Matrix Perturbation, Positive Definiteness & Exact Interpolation -/

/-- Entrywise (Hadamard) `q`-th power `K^{⊙ q}` of a real matrix `K`. -/
def hadamardPowMat {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (K i j) ^ q

/-- Spiky–smooth Local–Global Gram matrix `K_{ρ,q} = K + ρ K^{⊙ q}` (Appendix B.3). -/
def spikySmoothGram {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  K + ρ • hadamardPowMat K q

/-- Off-diagonal perturbation matrix `E(q)` with `E(q)_{ii} = 0` and `E(q)_{ij} = K_{ij}^q` for
`i ≠ j` (Appendix D, p. 15). -/
def offDiagPow {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (q : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 0 else (K i j) ^ q

private lemma dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

private lemma dotProduct_self_pos_of_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  rcases hex with ⟨i, hi⟩
  have hterm : 0 < v i * v i := mul_self_pos.mpr hi
  have hle : v i * v i ≤ ∑ j : Fin n, v j * v j :=
    Finset.single_le_sum (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  exact lt_of_lt_of_le hterm hle

private lemma cauchy_schwarz_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- **Appendix D (Gershgorin / operator-norm bound on `E(q)`)**: If `∀ i ≠ j, |K_{ij}| ≤ m` with
`0 ≤ m`, then `‖E(q) v‖₂² ≤ (n m^q)² ‖v‖₂²` and `|vᵀ E(q) v| ≤ n m^q ‖v‖₂²`. -/
theorem offDiagPow_quadratic_and_op_bound {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (q : ℕ)
    {m : ℝ} (hm : 0 ≤ m) (hoff : ∀ i j : Fin n, i ≠ j → |K i j| ≤ m) (v : Fin n → ℝ) :
    (offDiagPow K q *ᵥ v) ⬝ᵥ (offDiagPow K q *ᵥ v) ≤ ((n : ℝ) * m ^ q) ^ 2 * (v ⬝ᵥ v) ∧
    |v ⬝ᵥ (offDiagPow K q *ᵥ v)| ≤ (n : ℝ) * m ^ q * (v ⬝ᵥ v) := by
  have hrow : ∀ i : Fin n,
      ((offDiagPow K q *ᵥ v) i) ^ 2 ≤ (n : ℝ) * (m ^ q) ^ 2 * (v ⬝ᵥ v) := by
    intro i
    have hcs := cauchy_schwarz_dotProduct (fun j => offDiagPow K q i j) v
    have hEsq : (fun j => offDiagPow K q i j) ⬝ᵥ (fun j => offDiagPow K q i j) ≤
        (n : ℝ) * (m ^ q) ^ 2 := by
      calc
        ∑ j : Fin n, offDiagPow K q i j * offDiagPow K q i j
          ≤ ∑ _j : Fin n, (m ^ q) ^ 2 := by
              refine Finset.sum_le_sum fun j _ => ?_
              unfold offDiagPow
              simp only [Matrix.of_apply]
              by_cases hij : i = j
              · simp only [hij, ite_true, mul_zero]; positivity
              · simp only [hij, ite_false, ← sq]
                have hpow : |(K i j) ^ q| ≤ m ^ q := by
                  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hoff i j hij) q
                rw [← sq_abs ((K i j) ^ q)]
                exact pow_le_pow_left₀ (abs_nonneg _) hpow 2
        _ = (n : ℝ) * (m ^ q) ^ 2 := by simp
    have hvv : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg v
    exact hcs.trans (mul_le_mul_of_nonneg_right hEsq hvv)
  have hop : (offDiagPow K q *ᵥ v) ⬝ᵥ (offDiagPow K q *ᵥ v) ≤
      ((n : ℝ) * m ^ q) ^ 2 * (v ⬝ᵥ v) := by
    calc
      ∑ i : Fin n, (offDiagPow K q *ᵥ v) i * (offDiagPow K q *ᵥ v) i
        = ∑ i : Fin n, ((offDiagPow K q *ᵥ v) i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => (sq _).symm
      _ ≤ ∑ _i : Fin n, ((n : ℝ) * (m ^ q) ^ 2 * (v ⬝ᵥ v)) :=
            Finset.sum_le_sum fun i _ => hrow i
      _ = ((n : ℝ) * m ^ q) ^ 2 * (v ⬝ᵥ v) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
  refine ⟨hop, ?_⟩
  have hsq : |v ⬝ᵥ (offDiagPow K q *ᵥ v)| ^ 2 ≤ ((n : ℝ) * m ^ q * (v ⬝ᵥ v)) ^ 2 := by
    rw [sq_abs]
    have hcs := cauchy_schwarz_dotProduct v (offDiagPow K q *ᵥ v)
    have hvv : 0 ≤ v ⬝ᵥ v := dotProduct_self_nonneg v
    calc
      (v ⬝ᵥ (offDiagPow K q *ᵥ v)) ^ 2
        ≤ (v ⬝ᵥ v) * ((offDiagPow K q *ᵥ v) ⬝ᵥ (offDiagPow K q *ᵥ v)) := hcs
      _ ≤ (v ⬝ᵥ v) * (((n : ℝ) * m ^ q) ^ 2 * (v ⬝ᵥ v)) :=
            mul_le_mul_of_nonneg_left hop hvv
      _ = ((n : ℝ) * m ^ q * (v ⬝ᵥ v)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ (n : ℝ) * m ^ q * (v ⬝ᵥ v) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hm q)) (dotProduct_self_nonneg v)
  nlinarith [sq_abs (v ⬝ᵥ (offDiagPow K q *ᵥ v)), abs_nonneg (v ⬝ᵥ (offDiagPow K q *ᵥ v))]

private lemma inv_op_bound_of_rayleigh {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c)
    (hB_inv : B * B⁻¹ = 1)
    (hray : ∀ u : Fin n → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (B *ᵥ u)) (v : Fin n → ℝ) :
    (B⁻¹ *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ v) ≤ (1 / c) ^ 2 * (v ⬝ᵥ v) := by
  let u := B⁻¹ *ᵥ v
  have hBu : B *ᵥ u = v := by
    change B *ᵥ (B⁻¹ *ᵥ v) = v
    rw [Matrix.mulVec_mulVec, hB_inv, Matrix.one_mulVec]
  have hlow : c * (u ⬝ᵥ u) ≤ u ⬝ᵥ v := by
    rw [← hBu]
    exact hray u
  have hu0 : 0 ≤ u ⬝ᵥ u := dotProduct_self_nonneg u
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := cauchy_schwarz_dotProduct u v
  have hsq : c ^ 2 * (u ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    have h1 : (c * (u ⬝ᵥ u)) ^ 2 ≤ (u ⬝ᵥ v) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc.le hu0) hlow 2
    linarith [h1, hcs]
  have hmain : c ^ 2 * (u ⬝ᵥ u) ≤ v ⬝ᵥ v := by
    rcases eq_or_lt_of_le hu0 with heq | hpos
    · rw [← heq, mul_zero]; exact dotProduct_self_nonneg v
    · nlinarith
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ hc2]
  linarith

/-- **Appendix D (Weyl lower bound, strict positive definiteness, exact interpolation, and inverse /
resolvent operator-norm bounds)**:
For a PSD Gram matrix `K` with unit diagonal and off-diagonal entries in `[0, m]`, whenever `ρ > 0`
and `n m^q < 1`:
1. `K_{ρ,q} = (K + ρ I) + ρ E(q)`,
2. Rayleigh lower bound `vᵀ K_{ρ,q} v ≥ ρ (1 - n m^q) ‖v‖₂²`,
3. Both `K_{ρ,q}` and `K + ρ I` are strictly positive definite and invertible,
4. Exact training interpolation: `K_{ρ,q} (K_{ρ,q}⁻¹ Y) = Y` for every label vector `Y`,
5. Inverse operator-norm bounds `‖K_{ρ,q}⁻¹‖_op ≤ 1/(ρ(1 - n m^q))` and `‖(K + ρ I)⁻¹‖_op ≤ 1/ρ`,
6. Exact resolvent perturbation bound:
   `‖(K_{ρ,q}⁻¹ - (K + ρ I)⁻¹) v‖₂² ≤ (n m^q / (ρ (1 - n m^q)))² ‖v‖₂²`. -/
theorem spikySmoothGram_posDef_and_interpolation {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK_psd : K.PosSemidef) (hK_diag : ∀ i : Fin n, K i i = 1)
    (hK_nonneg : ∀ i j : Fin n, 0 ≤ K i j)
    {ρ m : ℝ} (hρ : 0 < ρ) (hm : 0 ≤ m) (q : ℕ)
    (hoff : ∀ i j : Fin n, i ≠ j → K i j ≤ m)
    (hgap : (n : ℝ) * m ^ q < 1) :
    let B := spikySmoothGram K ρ q
    let A := K + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)
    B = A + ρ • offDiagPow K q ∧
    (∀ v : Fin n → ℝ, ρ * (1 - (n : ℝ) * m ^ q) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) ∧
    B.PosDef ∧ A.PosDef ∧
    (∀ Y : Fin n → ℝ, B *ᵥ (B⁻¹ *ᵥ Y) = Y) ∧
    (∀ v : Fin n → ℝ, (B⁻¹ *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ v) ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (v ⬝ᵥ v)) ∧
    (∀ v : Fin n → ℝ, (A⁻¹ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ v) ≤ (1 / ρ) ^ 2 * (v ⬝ᵥ v)) ∧
    (∀ v : Fin n → ℝ,
      ((B⁻¹ - A⁻¹) *ᵥ v) ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ v) ≤
        ((n : ℝ) * m ^ q / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (v ⬝ᵥ v)) := by
  intro B A
  have hsplit : B = A + ρ • offDiagPow K q := by
    ext i j
    simp only [B, A, spikySmoothGram, hadamardPowMat, offDiagPow, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp [hK_diag i]
    · simp [hij]
  have hoff_abs : ∀ i j : Fin n, i ≠ j → |K i j| ≤ m := fun i j hij => by
    rw [abs_of_nonneg (hK_nonneg i j)]
    exact hoff i j hij
  have hK_quad : ∀ v : Fin n → ℝ, 0 ≤ v ⬝ᵥ (K *ᵥ v) := fun v => by
    simpa [star_trivial] using hK_psd.dotProduct_mulVec_nonneg v
  have hA_ray : ∀ v : Fin n → ℝ, ρ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
    intro v
    have hmul : A *ᵥ v = K *ᵥ v + ρ • v := by
      simp [A, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hmul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [hK_quad v]
  have hB_ray : ∀ v : Fin n → ℝ, ρ * (1 - (n : ℝ) * m ^ q) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
    intro v
    rw [hsplit]
    have hmul : (A + ρ • offDiagPow K q) *ᵥ v = A *ᵥ v + ρ • (offDiagPow K q *ᵥ v) := by
      simp [Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hmul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hE := (offDiagPow_quadratic_and_op_bound K q hm hoff_abs v).2
    have hE_low : -((n : ℝ) * m ^ q * (v ⬝ᵥ v)) ≤ v ⬝ᵥ (offDiagPow K q *ᵥ v) :=
      (abs_le.mp hE).1
    nlinarith [hA_ray v, hE_low]
  have hK_symm : Kᴴ = K := hK_psd.1
  have hA_herm : A.IsHermitian := by
    show (K + ρ • (1 : Matrix (Fin n) (Fin n) ℝ))ᴴ = K + ρ • 1
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hK_symm, Matrix.conjTranspose_one]
    simp
  have hB_herm : B.IsHermitian := by
    have hpow_herm : (hadamardPowMat K q)ᴴ = hadamardPowMat K q := by
      ext i j
      simp only [Matrix.conjTranspose_apply, hadamardPowMat, Matrix.of_apply, star_trivial]
      have hji : K j i = K i j := by
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hK_symm
        simpa [Matrix.conjTranspose_apply] using this
      rw [hji]
    show (K + ρ • hadamardPowMat K q)ᴴ = K + ρ • hadamardPowMat K q
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hK_symm, hpow_herm]
    simp
  have hgap_pos : 0 < ρ * (1 - (n : ℝ) * m ^ q) := mul_pos hρ (sub_pos.mpr hgap)
  have hA_pd : A.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA_herm, fun v hv => by
    have hpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
    simpa [star_trivial] using lt_of_lt_of_le (mul_pos hρ hpos) (hA_ray v)⟩
  have hB_pd : B.PosDef := Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hB_herm, fun v hv => by
    have hpos : 0 < v ⬝ᵥ v := dotProduct_self_pos_of_ne_zero hv
    simpa [star_trivial] using lt_of_lt_of_le (mul_pos hgap_pos hpos) (hB_ray v)⟩
  have hA_unit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hA_pd.det_pos)
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr (ne_of_gt hB_pd.det_pos)
  have hA_mul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hA_inv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hB_mul_inv : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hB_unit
  have hB_inv_mul : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hB_unit
  have hB_op : ∀ v : Fin n → ℝ,
      (B⁻¹ *ᵥ v) ⬝ᵥ (B⁻¹ *ᵥ v) ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (v ⬝ᵥ v) :=
    inv_op_bound_of_rayleigh hgap_pos hB_mul_inv hB_ray
  have hA_op : ∀ v : Fin n → ℝ,
      (A⁻¹ *ᵥ v) ⬝ᵥ (A⁻¹ *ᵥ v) ≤ (1 / ρ) ^ 2 * (v ⬝ᵥ v) :=
    inv_op_bound_of_rayleigh hρ hA_mul_inv hA_ray
  have hres : B⁻¹ - A⁻¹ = -(B⁻¹ * (ρ • offDiagPow K q) * A⁻¹) := by
    have h1 : B⁻¹ * (B - A) * A⁻¹ = A⁻¹ - B⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hB_inv_mul, Matrix.one_mul,
        Matrix.mul_assoc B⁻¹ A A⁻¹, hA_mul_inv, Matrix.mul_one]
    have hBA : B - A = ρ • offDiagPow K q := by rw [hsplit]; abel
    rw [hBA] at h1
    rw [h1]
    abel
  refine ⟨hsplit, hB_ray, hB_pd, hA_pd, ?_, hB_op, hA_op, ?_⟩
  · intro Y
    rw [Matrix.mulVec_mulVec, hB_mul_inv, Matrix.one_mulVec]
  · intro v
    have hneg_dot : ∀ w : Fin n → ℝ, (-w) ⬝ᵥ (-w) = w ⬝ᵥ w := fun w => by
      simp [dotProduct]
    rw [hres, Matrix.neg_mulVec, hneg_dot]
    let u := A⁻¹ *ᵥ v
    let w := (ρ • offDiagPow K q) *ᵥ u
    have hchain : (B⁻¹ * (ρ • offDiagPow K q) * A⁻¹) *ᵥ v = B⁻¹ *ᵥ w := by
      simp only [w, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hchain]
    have h1 : (B⁻¹ *ᵥ w) ⬝ᵥ (B⁻¹ *ᵥ w) ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (w ⬝ᵥ w) :=
      hB_op w
    have h2 : w ⬝ᵥ w ≤ (ρ * ((n : ℝ) * m ^ q)) ^ 2 * (u ⬝ᵥ u) := by
      have hw : w = ρ • (offDiagPow K q *ᵥ u) := by simp [w, Matrix.smul_mulVec]
      rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hE := (offDiagPow_quadratic_and_op_bound K q hm hoff_abs u).1
      have hρ2 : 0 ≤ ρ * ρ := mul_self_nonneg ρ
      calc
        ρ * (ρ * ((offDiagPow K q *ᵥ u) ⬝ᵥ (offDiagPow K q *ᵥ u)))
          = (ρ * ρ) * ((offDiagPow K q *ᵥ u) ⬝ᵥ (offDiagPow K q *ᵥ u)) := by ring
        _ ≤ (ρ * ρ) * (((n : ℝ) * m ^ q) ^ 2 * (u ⬝ᵥ u)) :=
              mul_le_mul_of_nonneg_left hE hρ2
        _ = (ρ * ((n : ℝ) * m ^ q)) ^ 2 * (u ⬝ᵥ u) := by ring
    have h3 : u ⬝ᵥ u ≤ (1 / ρ) ^ 2 * (v ⬝ᵥ v) := hA_op v
    have hc1 : 0 ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 := sq_nonneg _
    have hc2 : 0 ≤ (ρ * ((n : ℝ) * m ^ q)) ^ 2 := sq_nonneg _
    calc
      (B⁻¹ *ᵥ w) ⬝ᵥ (B⁻¹ *ᵥ w)
        ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (w ⬝ᵥ w) := h1
      _ ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * ((ρ * ((n : ℝ) * m ^ q)) ^ 2 * (u ⬝ᵥ u)) :=
            mul_le_mul_of_nonneg_left h2 hc1
      _ ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 *
            ((ρ * ((n : ℝ) * m ^ q)) ^ 2 * ((1 / ρ) ^ 2 * (v ⬝ᵥ v))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hc2) hc1
      _ = ((n : ℝ) * m ^ q / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (v ⬝ᵥ v) := by
            have hρne : ρ ≠ 0 := hρ.ne'
            have hgne : 1 - (n : ℝ) * m ^ q ≠ 0 := (sub_pos.mpr hgap).ne'
            field_simp [hρne, hgne]

/-! ## Section 2: Error Decomposition Eqs. (12), (21)–(28) & Good-Event Deterministic Bounds -/

/-- Exact Eq. (20) bound `B_{0,n}` for the base ridge component `A_{0,n}`. -/
def B0_bound (σSq dimH fNormSq α₀ : ℝ) (n : ℕ) (ρ : ℝ) : ℝ :=
  2 * σSq * dimH * (n : ℝ) ^ (α₀ - 1) * (1 + 1 / (ρ * n)) +
    2 * fNormSq * ρ * (n : ℝ) ^ α₀ * (1 + 1 / (ρ * n)) ^ 2

/-- Exact Eq. (21) bound `B_{1,n}` for the resolvent-difference component `A_{1,n}`. -/
def B1_bound (Cy α : ℝ) (n : ℕ) (ρ m : ℝ) (q : ℕ) : ℝ :=
  4 * Cy * ((n : ℝ) ^ (4 + α) * m ^ (2 * q)) / (ρ ^ 2 * (1 - (n : ℝ) * m ^ q) ^ 2)

/-- Exact Eq. (22) bound `B_{2,n}` for the spiky-kernel tail component `A_{2,n}`. -/
def B2_bound (Cy Cμ α β : ℝ) (n : ℕ) (δ m : ℝ) (q : ℕ) : ℝ :=
  4 * Cy * ((n : ℝ) ^ (2 + α) * (Cμ * δ ^ β + m ^ (2 * q))) / (1 - (n : ℝ) * m ^ q) ^ 2

/-- **Eqs. (12), (23)–(28), (21), (22) (Pointwise & `L²` Error Decomposition + Deterministic Bounds)**:
For the ridge estimator `f̂_ρ(x) = k(x, X)ᵀ (K + ρ I)⁻¹ Y` and the ridgeless Local–Global estimator
`f̂_{ρ,q}(x) = (k(x, X) + ρ k^{⊙ q}(x, X))ᵀ K_{ρ,q}⁻¹ Y`, under the separation event `K_{ij} ≤ m`
(`n m^q < 1`) and `‖Y‖₂² ≤ C_y n^{1+α}`:
1. Exact pointwise decomposition (Eqs. (23)–(24)):
   `(f̂_{ρ,q}(x) - f^*(x))² ≤ 2 (f̂_ρ(x) - f^*(x))² + 4 ‖k(x, X)‖₂² ‖(K_{ρ,q}⁻¹ - (K + ρ I)⁻¹) Y‖₂² +
     4 ρ² ‖k^{⊙ q}(x, X)‖₂² ‖K_{ρ,q}⁻¹ Y‖₂²`,
2. Exact integrated `L²(μ)` bound: if `∫ (f̂_ρ - f^*)² ∂μ ≤ A_0 / 2`, `∫ ‖k(x, X)‖₂² ∂μ ≤ n`, and
   `∫ ‖k^{⊙ q}(x, X)‖₂² ∂μ ≤ n (C_μ δ^β + m^{2q})`, then
   `∫ (f̂_{ρ,q}(x) - f^*(x))² ∂μ ≤ A_0 + B1_bound Cy α n ρ m q + B2_bound Cy Cμ α β n δ m q`. -/
theorem error_decomposition_and_good_event_bounds {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [IsProbabilityMeasure μ] {n : ℕ}
    (k : E → E → ℝ) (X : Fin n → E) (Y : Fin n → ℝ) (fStar : E → ℝ)
    (ρ m δ Cy Cμ α β : ℝ) (q : ℕ)
    (hK_psd : (Matrix.of fun i j => k (X i) (X j)).PosSemidef)
    (hK_diag : ∀ i : Fin n, k (X i) (X i) = 1)
    (hK_nonneg : ∀ i j : Fin n, 0 ≤ k (X i) (X j))
    (hoff : ∀ i j : Fin n, i ≠ j → k (X i) (X j) ≤ m)
    (hρ : 0 < ρ) (hm : 0 ≤ m) (hgap : (n : ℝ) * m ^ q < 1)
    (_hCy : 0 ≤ Cy) (hCμ : 0 ≤ Cμ) (hδ : 0 ≤ δ) (hY_bd : Y ⬝ᵥ Y ≤ Cy * (n : ℝ) ^ (1 + α))
    (hn1 : 1 ≤ n) :
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => k (X i) (X j)
    let A := K + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)
    let B := spikySmoothGram K ρ q
    let kVec : E → Fin n → ℝ := fun x i => k x (X i)
    let kPowVec : E → Fin n → ℝ := fun x i => (k x (X i)) ^ q
    let fRidge : E → ℝ := fun x => kVec x ⬝ᵥ (A⁻¹ *ᵥ Y)
    let fLG : E → ℝ := fun x => (kVec x + ρ • kPowVec x) ⬝ᵥ (B⁻¹ *ᵥ Y)
    (∀ x, (fLG x - fStar x) ^ 2 ≤
      2 * (fRidge x - fStar x) ^ 2 +
      4 * (kVec x ⬝ᵥ kVec x) * (((B⁻¹ - A⁻¹) *ᵥ Y) ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ Y)) +
      4 * ρ ^ 2 * (kPowVec x ⬝ᵥ kPowVec x) * ((B⁻¹ *ᵥ Y) ⬝ᵥ (B⁻¹ *ᵥ Y))) ∧
    (∀ A0 : ℝ,
      Integrable (fun x => (fLG x - fStar x) ^ 2) μ →
      Integrable (fun x => (fRidge x - fStar x) ^ 2) μ →
      Integrable (fun x => kVec x ⬝ᵥ kVec x) μ →
      Integrable (fun x => kPowVec x ⬝ᵥ kPowVec x) μ →
      2 * (∫ x, (fRidge x - fStar x) ^ 2 ∂μ) ≤ A0 →
      (∫ x, kVec x ⬝ᵥ kVec x ∂μ) ≤ (n : ℝ) →
      (∫ x, kPowVec x ⬝ᵥ kPowVec x ∂μ) ≤ (n : ℝ) * (Cμ * δ ^ β + m ^ (2 * q)) →
      (∫ x, (fLG x - fStar x) ^ 2 ∂μ) ≤
        A0 + B1_bound Cy α n ρ m q + B2_bound Cy Cμ α β n δ m q) := by
  intro K A B kVec kPowVec fRidge fLG
  have hpt : ∀ x, (fLG x - fStar x) ^ 2 ≤
      2 * (fRidge x - fStar x) ^ 2 +
      4 * (kVec x ⬝ᵥ kVec x) * (((B⁻¹ - A⁻¹) *ᵥ Y) ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ Y)) +
      4 * ρ ^ 2 * (kPowVec x ⬝ᵥ kPowVec x) * ((B⁻¹ *ᵥ Y) ⬝ᵥ (B⁻¹ *ᵥ Y)) := by
    intro x
    have hdiff : fLG x - fRidge x =
        kVec x ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ Y) + ρ * (kPowVec x ⬝ᵥ (B⁻¹ *ᵥ Y)) := by
      simp only [fLG, fRidge, add_dotProduct, smul_dotProduct, smul_eq_mul,
        Matrix.sub_mulVec, dotProduct_sub]
      ring
    have hsq1 : (fLG x - fStar x) ^ 2 ≤ 2 * (fRidge x - fStar x) ^ 2 + 2 * (fLG x - fRidge x) ^ 2 := by
      have h := sq_nonneg ((fRidge x - fStar x) - (fLG x - fRidge x))
      have heq : fLG x - fStar x = (fRidge x - fStar x) + (fLG x - fRidge x) := by ring
      rw [heq]
      nlinarith
    have hsq2 : (fLG x - fRidge x) ^ 2 ≤
        2 * (kVec x ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ Y)) ^ 2 + 2 * (ρ * (kPowVec x ⬝ᵥ (B⁻¹ *ᵥ Y))) ^ 2 := by
      rw [hdiff]
      nlinarith [sq_nonneg ((kVec x ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ Y)) - ρ * (kPowVec x ⬝ᵥ (B⁻¹ *ᵥ Y)))]
    have hcs1 := cauchy_schwarz_dotProduct (kVec x) ((B⁻¹ - A⁻¹) *ᵥ Y)
    have hcs2 := cauchy_schwarz_dotProduct (kPowVec x) (B⁻¹ *ᵥ Y)
    have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
    nlinarith [mul_le_mul_of_nonneg_left hcs2 hρ2]
  refine ⟨hpt, ?_⟩
  intro A0 hIntLG hIntR hIntK hIntKP hA0 hEK hEKP
  have hspec := spikySmoothGram_posDef_and_interpolation K hK_psd hK_diag hK_nonneg hρ hm q hoff hgap
  have hBinv_bd := hspec.2.2.2.2.2.1 Y
  have hRes_bd := hspec.2.2.2.2.2.2.2 Y
  let c1 : ℝ := 4 * (((B⁻¹ - A⁻¹) *ᵥ Y) ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ Y))
  let c2 : ℝ := 4 * ρ ^ 2 * ((B⁻¹ *ᵥ Y) ⬝ᵥ (B⁻¹ *ᵥ Y))
  have hc1_nn : 0 ≤ c1 := mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
  have hc2_nn : 0 ≤ c2 := mul_nonneg (by positivity) (dotProduct_self_nonneg _)
  have hint_rhs : Integrable (fun x =>
      2 * (fRidge x - fStar x) ^ 2 + c1 * (kVec x ⬝ᵥ kVec x) + c2 * (kPowVec x ⬝ᵥ kPowVec x)) μ :=
    ((hIntR.const_mul 2).add (hIntK.const_mul c1)).add (hIntKP.const_mul c2)
  have hint_le : (∫ x, (fLG x - fStar x) ^ 2 ∂μ) ≤
      2 * (∫ x, (fRidge x - fStar x) ^ 2 ∂μ) +
      c1 * (∫ x, kVec x ⬝ᵥ kVec x ∂μ) +
      c2 * (∫ x, kPowVec x ⬝ᵥ kPowVec x ∂μ) := by
    have hmono := integral_mono hIntLG hint_rhs (fun x => by
      have hx := hpt x
      simp only [c1, c2]
      linarith)
    rw [integral_add
          (f := fun x => 2 * (fRidge x - fStar x) ^ 2 + c1 * (kVec x ⬝ᵥ kVec x))
          (g := fun x => c2 * (kPowVec x ⬝ᵥ kPowVec x))
          ((hIntR.const_mul 2).add (hIntK.const_mul c1)) (hIntKP.const_mul c2),
        integral_add
          (f := fun x => 2 * (fRidge x - fStar x) ^ 2)
          (g := fun x => c1 * (kVec x ⬝ᵥ kVec x))
          (hIntR.const_mul 2) (hIntK.const_mul c1),
        integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hgap_ne : 1 - (n : ℝ) * m ^ q ≠ 0 := (sub_pos.mpr hgap).ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  have hc1_le : c1 * (∫ x, kVec x ⬝ᵥ kVec x ∂μ) ≤ B1_bound Cy α n ρ m q := by
    have h1 : c1 * (∫ x, kVec x ⬝ᵥ kVec x ∂μ) ≤ c1 * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hEK hc1_nn
    have h2 : c1 ≤ 4 * ((n : ℝ) * m ^ q / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (Cy * (n : ℝ) ^ (1 + α)) := by
      have hsq_nn : 0 ≤ ((n : ℝ) * m ^ q / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 := sq_nonneg _
      have htmp : (((B⁻¹ - A⁻¹) *ᵥ Y) ⬝ᵥ ((B⁻¹ - A⁻¹) *ᵥ Y)) ≤
          ((n : ℝ) * m ^ q / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (Cy * (n : ℝ) ^ (1 + α)) :=
        hRes_bd.trans (mul_le_mul_of_nonneg_left hY_bd hsq_nn)
      simp only [c1]
      linarith
    have h3 : 4 * ((n : ℝ) * m ^ q / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (Cy * (n : ℝ) ^ (1 + α)) * (n : ℝ) =
        B1_bound Cy α n ρ m q := by
      unfold B1_bound
      have hm2q : (m ^ q) ^ 2 = m ^ (2 * q) := by rw [← pow_mul, mul_comm q 2]
      have hn4 : (n : ℝ) ^ (4 + α) = (n : ℝ) ^ 2 * (n : ℝ) ^ (1 + α) * (n : ℝ) := by
        have h1' : (n : ℝ) ^ (4 + α) = (n : ℝ) ^ ((2 : ℝ) + (1 + α) + 1) := by congr 1; ring
        rw [h1', Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_two, Real.rpow_one]
      rw [div_pow, mul_pow, mul_pow, hm2q, hn4]
      field_simp [hρ_ne, hgap_ne]
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 hn_pos.le).trans_eq h3)
  have hc2_le : c2 * (∫ x, kPowVec x ⬝ᵥ kPowVec x ∂μ) ≤ B2_bound Cy Cμ α β n δ m q := by
    have h1 : c2 * (∫ x, kPowVec x ⬝ᵥ kPowVec x ∂μ) ≤
        c2 * ((n : ℝ) * (Cμ * δ ^ β + m ^ (2 * q))) :=
      mul_le_mul_of_nonneg_left hEKP hc2_nn
    have h2 : c2 ≤ 4 * ρ ^ 2 * (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (Cy * (n : ℝ) ^ (1 + α)) := by
      have hsq_nn : 0 ≤ (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 := sq_nonneg _
      have htmp : ((B⁻¹ *ᵥ Y) ⬝ᵥ (B⁻¹ *ᵥ Y)) ≤
          (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (Cy * (n : ℝ) ^ (1 + α)) :=
        hBinv_bd.trans (mul_le_mul_of_nonneg_left hY_bd hsq_nn)
      have h4ρ : 0 ≤ 4 * ρ ^ 2 := by positivity
      simp only [c2]
      have := mul_le_mul_of_nonneg_left htmp h4ρ
      linarith
    have h3 : 4 * ρ ^ 2 * (1 / (ρ * (1 - (n : ℝ) * m ^ q))) ^ 2 * (Cy * (n : ℝ) ^ (1 + α)) *
        ((n : ℝ) * (Cμ * δ ^ β + m ^ (2 * q))) = B2_bound Cy Cμ α β n δ m q := by
      unfold B2_bound
      have hn2 : (n : ℝ) ^ (2 + α) = (n : ℝ) ^ (1 + α) * (n : ℝ) := by
        have h1' : (n : ℝ) ^ (2 + α) = (n : ℝ) ^ ((1 + α) + 1) := by congr 1; ring
        rw [h1', Real.rpow_add hn_pos, Real.rpow_one]
      rw [hn2]
      field_simp [hρ_ne, hgap_ne]
    have htail_nn : 0 ≤ (n : ℝ) * (Cμ * δ ^ β + m ^ (2 * q)) := by
      have hdb : 0 ≤ δ ^ β := Real.rpow_nonneg hδ β
      have hmq : 0 ≤ m ^ (2 * q) := pow_nonneg hm _
      positivity
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 htail_nn).trans_eq h3)
  linarith

/-! ## Section 3: Asymptotics, Union-Bound Theorem D.1 Consistency, and Repaired Theorem 3.2 -/

/-- Logarithmic-to-power conversion used in Theorem D.1: if `0 < m < 1` and
`q ≥ c_α log n / (-log m)` for `n ≥ 2`, then `m^q ≤ n^{-c_α}`. -/
theorem pow_le_rpow_of_log_rate {m cα : ℝ} {n q : ℕ} (hm0 : 0 < m) (hm1 : m < 1) (hn : 2 ≤ n)
    (hq : cα * Real.log n / (-Real.log m) ≤ (q : ℝ)) :
    m ^ q ≤ (n : ℝ) ^ (-cα) := by
  have hlogm_neg : Real.log m < 0 := Real.log_neg hm0 hm1
  have hneg_pos : 0 < -Real.log m := neg_pos.mpr hlogm_neg
  have hmul : cα * Real.log n ≤ (q : ℝ) * (-Real.log m) := (div_le_iff₀ hneg_pos).mp hq
  have hlog_le : (q : ℝ) * Real.log m ≤ -cα * Real.log n := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  calc
    m ^ q = Real.exp ((q : ℝ) * Real.log m) := by
        rw [← Real.rpow_natCast m q, Real.rpow_def_of_pos hm0, mul_comm]
    _ ≤ Real.exp (-cα * Real.log n) := Real.exp_le_exp.mpr hlog_le
    _ = (n : ℝ) ^ (-cα) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]

/-- **Theorem D.1 (Asymptotic limits of `B_{0,n}`, `B_{1,n}`, `B_{2,n}`, and `n m_n^{q_n}`)**:
Under the rate assumptions `α > 0`, `0 < α_0 < 1`, `ρ_n n^{α_0} → 0`, `ρ_n n → ∞`,
`n^{2+α} δ_n^β → 0`, and `m_n^{q_n} ≤ n^{-c_α}` with `c_α > (6 + α)/2`, we have:
1. `n m_n^{q_n} → 0` (so eventually `n m_n^{q_n} < 1`, ensuring strict PD & exact interpolation),
2. `B_{0,n} → 0`,
3. `B_{1,n} → 0`,
4. `B_{2,n} → 0`. -/
theorem theorem_D1_bounds_tendsto_zero {σSq dimH fNormSq Cy Cμ α α₀ β cα : ℝ}
    (_hCy : 0 ≤ Cy) (_hCμ : 0 ≤ Cμ)
    (hα : 0 < α) (hα₀_pos : 0 < α₀) (hα₀_lt : α₀ < 1) (hcα : (6 + α) / 2 < cα)
    (ρ δ m : ℕ → ℝ) (q : ℕ → ℕ)
    (hρ_pos : ∀ n, 0 < ρ n) (_hδ_nn : ∀ n, 0 ≤ δ n) (hm_nn : ∀ n, 0 ≤ m n)
    (hρ_upper : Filter.Tendsto (fun n : ℕ => ρ n * (n : ℝ) ^ α₀) Filter.atTop (nhds 0))
    (hρ_lower : Filter.Tendsto (fun n : ℕ => ρ n * (n : ℝ)) Filter.atTop Filter.atTop)
    (hδ_rate : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 + α) * (δ n) ^ β) Filter.atTop (nhds 0))
    (hm_rate : ∀ n ≥ 2, (m n) ^ (q n) ≤ (n : ℝ) ^ (-cα)) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) * (m n) ^ (q n)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => B0_bound σSq dimH fNormSq α₀ n (ρ n)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => B1_bound Cy α n (ρ n) (m n) (q n)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ => B2_bound Cy Cμ α β n (δ n) (m n) (q n)) Filter.atTop (nhds 0) := by
  have hinv_ρn : Filter.Tendsto (fun n : ℕ => 1 / (ρ n * (n : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hρ_lower
  have hone_plus : Filter.Tendsto (fun n : ℕ => 1 + 1 / (ρ n * (n : ℝ))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hinv_ρn
  -- 1. n * m_n^{q_n} → 0
  have hnmq : Filter.Tendsto (fun n : ℕ => (n : ℝ) * (m n) ^ (q n)) Filter.atTop (nhds 0) := by
    have hexp_pos : 0 < cα - 1 := by linarith
    have hupper : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(cα - 1))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hm_nn n) _))
      (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩) hupper
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    calc
      (n : ℝ) * (m n) ^ (q n) ≤ (n : ℝ) * (n : ℝ) ^ (-cα) :=
          mul_le_mul_of_nonneg_left (hm_rate n hn) hn_pos.le
      _ = (n : ℝ) ^ (-(cα - 1)) := by
          have h1 : (n : ℝ) * (n : ℝ) ^ (-cα) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-cα) := by
            rw [Real.rpow_one]
          rw [h1, ← Real.rpow_add hn_pos]
          congr 1; ring
  have hdenom : Filter.Tendsto (fun n : ℕ => (1 - (n : ℝ) * (m n) ^ (q n)) ^ 2) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n : ℕ => 1 - (n : ℝ) * (m n) ^ (q n)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hnmq
    simpa using h1.pow 2
  -- 2. B0 → 0
  have hB0 : Filter.Tendsto (fun n : ℕ => B0_bound σSq dimH fNormSq α₀ n (ρ n)) Filter.atTop (nhds 0) := by
    have hn_neg : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (α₀ - 1)) Filter.atTop (nhds 0) := by
      have hpos : 0 < 1 - α₀ := sub_pos.mpr hα₀_lt
      have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - α₀))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hpos).comp tendsto_natCast_atTop_atTop
      simpa [neg_sub] using h0
    have ht1 : Filter.Tendsto (fun n : ℕ =>
        2 * σSq * dimH * (n : ℝ) ^ (α₀ - 1) * (1 + 1 / (ρ n * (n : ℝ)))) Filter.atTop (nhds 0) := by
      have h := ((hn_neg.const_mul (2 * σSq * dimH)).mul hone_plus)
      simpa [mul_assoc] using h
    have ht2 : Filter.Tendsto (fun n : ℕ =>
        2 * fNormSq * (ρ n * (n : ℝ) ^ α₀) * (1 + 1 / (ρ n * (n : ℝ))) ^ 2) Filter.atTop (nhds 0) := by
      have h := ((hρ_upper.const_mul (2 * fNormSq)).mul (hone_plus.pow 2))
      simpa [mul_assoc] using h
    have hsum := ht1.add ht2
    simpa [B0_bound, mul_assoc] using hsum
  -- 3. B1 → 0 (using 1/ρ² = n²/(ρn)² and c_α > (6+α)/2)
  have hB1 : Filter.Tendsto (fun n : ℕ => B1_bound Cy α n (ρ n) (m n) (q n)) Filter.atTop (nhds 0) := by
    have hnum_pow : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (6 + α) * (m n) ^ (2 * q n))
        Filter.atTop (nhds 0) := by
      have hexp_pos : 0 < 2 * cα - (6 + α) := by linarith
      have hupper : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 * cα - (6 + α)))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (pow_nonneg (hm_nn n) _))
        (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩) hupper
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hm2q : (m n) ^ (2 * q n) ≤ (n : ℝ) ^ (-(2 * cα)) := by
        rw [mul_comm 2 (q n), pow_mul]
        calc
          ((m n) ^ (q n)) ^ 2 ≤ ((n : ℝ) ^ (-cα)) ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg (hm_nn n) _) (hm_rate n hn) 2
          _ = (n : ℝ) ^ (-(2 * cα)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
              congr 1; push_cast; ring
      calc
        (n : ℝ) ^ (6 + α) * (m n) ^ (2 * q n)
          ≤ (n : ℝ) ^ (6 + α) * (n : ℝ) ^ (-(2 * cα)) :=
              mul_le_mul_of_nonneg_left hm2q (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-(2 * cα - (6 + α))) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hcomb : Filter.Tendsto (fun n : ℕ =>
        4 * Cy * ((n : ℝ) ^ (6 + α) * (m n) ^ (2 * q n)) * (1 / (ρ n * (n : ℝ))) ^ 2 /
          (1 - (n : ℝ) * (m n) ^ (q n)) ^ 2) Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto (fun n : ℕ =>
          4 * Cy * ((n : ℝ) ^ (6 + α) * (m n) ^ (2 * q n)) * (1 / (ρ n * (n : ℝ))) ^ 2)
          Filter.atTop (nhds 0) := by
        have h := (hnum_pow.const_mul (4 * Cy)).mul (hinv_ρn.pow 2)
        simpa [mul_zero] using h
      have hdiv := hnum.div hdenom (by norm_num : (1 : ℝ) ≠ 0)
      rw [zero_div] at hdiv
      exact hdiv.congr fun n => Pi.div_apply _ _ n
    refine Filter.Tendsto.congr' ?_ hcomb
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hρ_ne : ρ n ≠ 0 := (hρ_pos n).ne'
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    unfold B1_bound
    have hn6 : (n : ℝ) ^ (6 + α) = (n : ℝ) ^ (4 + α) * (n : ℝ) ^ 2 := by
      have h1 : (n : ℝ) ^ (6 + α) = (n : ℝ) ^ ((4 + α) + 2) := by congr 1; ring
      rw [h1, Real.rpow_add hn_pos, Real.rpow_two]
    rw [hn6]
    field_simp [hρ_ne, hn_ne]
  -- 4. B2 → 0
  have hB2 : Filter.Tendsto (fun n : ℕ => B2_bound Cy Cμ α β n (δ n) (m n) (q n)) Filter.atTop (nhds 0) := by
    have hm_term : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 + α) * (m n) ^ (2 * q n))
        Filter.atTop (nhds 0) := by
      have hexp_pos : 0 < 2 * cα - (2 + α) := by linarith
      have hupper : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(2 * cα - (2 + α)))) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun n => mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          (pow_nonneg (hm_nn n) _))
        (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩) hupper
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hm2q : (m n) ^ (2 * q n) ≤ (n : ℝ) ^ (-(2 * cα)) := by
        rw [mul_comm 2 (q n), pow_mul]
        calc
          ((m n) ^ (q n)) ^ 2 ≤ ((n : ℝ) ^ (-cα)) ^ 2 :=
              pow_le_pow_left₀ (pow_nonneg (hm_nn n) _) (hm_rate n hn) 2
          _ = (n : ℝ) ^ (-(2 * cα)) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
              congr 1; push_cast; ring
      calc
        (n : ℝ) ^ (2 + α) * (m n) ^ (2 * q n)
          ≤ (n : ℝ) ^ (2 + α) * (n : ℝ) ^ (-(2 * cα)) :=
              mul_le_mul_of_nonneg_left hm2q (Real.rpow_nonneg hn_pos.le _)
        _ = (n : ℝ) ^ (-(2 * cα - (2 + α))) := by
              rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hnum : Filter.Tendsto (fun n : ℕ =>
        4 * Cy * ((n : ℝ) ^ (2 + α) * (Cμ * (δ n) ^ β + (m n) ^ (2 * q n)))) Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto (fun n : ℕ =>
          Cμ * ((n : ℝ) ^ (2 + α) * (δ n) ^ β) + (n : ℝ) ^ (2 + α) * (m n) ^ (2 * q n))
          Filter.atTop (nhds 0) := by
        simpa [mul_zero, add_zero] using (hδ_rate.const_mul Cμ).add hm_term
      have hmul : Filter.Tendsto (fun n : ℕ =>
          4 * Cy * (Cμ * ((n : ℝ) ^ (2 + α) * (δ n) ^ β) + (n : ℝ) ^ (2 + α) * (m n) ^ (2 * q n)))
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hsum.const_mul (4 * Cy)
      refine Filter.Tendsto.congr (fun n => by ring) hmul
    have hdiv := hnum.div hdenom (by norm_num : (1 : ℝ) ≠ 0)
    rw [zero_div] at hdiv
    have hdiv' : Filter.Tendsto (fun n : ℕ =>
        4 * Cy * ((n : ℝ) ^ (2 + α) * (Cμ * (δ n) ^ β + (m n) ^ (2 * q n))) /
          (1 - (n : ℝ) * (m n) ^ (q n)) ^ 2) Filter.atTop (nhds 0) :=
      hdiv.congr fun n => Pi.div_apply _ _ n
    simpa [B2_bound] using hdiv'
  exact ⟨hnmq, hB0, hB1, hB2⟩

/-- **Repaired Theorem D.1 (Union-Bound High-Probability Event & Consistency in Probability)**:
Replacing the unjustified multiplicative bound `(1 - n^{-α_0})(1 - n^{-α})(1 - P_n)` with the
valid union bound `P(E_0 ∩ E_1 ∩ E_2) ≥ 1 - P(E_0^c) - P(E_1^c) - P(E_2^c)`:
if `P_n(E_0^c) ≤ n^{-α_0}`, `P_n(E_1^c) ≤ n^{-α}`, `P_n(E_2^c) ≤ P_sep n → 0`, and on
`E_0 ∩ E_1 ∩ E_2` both exact interpolation `Interp_n` and `Err_n ≤ B_n` hold with `B_n → 0`, then:
1. `P_n(E_0 ∩ E_1 ∩ E_2) → 1` (and hence `P_n(Interp_n) → 1`),
2. Consistency in probability: `∀ ε > 0, P_n({ω | ε < Err_n ω}).toReal → 0`. -/
theorem theorem_D1_consistency_union_bound {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    {α α₀ : ℝ} (hα : 0 < α) (hα₀ : 0 < α₀)
    (E0 E1 E2 Interp : ∀ n, Set (Ω n)) (Err : ∀ n, Ω n → ℝ) (B Psep : ℕ → ℝ)
    (hB_zero : Filter.Tendsto B Filter.atTop (nhds 0))
    (hPsep_zero : Filter.Tendsto Psep Filter.atTop (nhds 0))
    (hE0 : ∀ n : ℕ, n ≥ 1 → (P n (E0 n)ᶜ).toReal ≤ (n : ℝ) ^ (-α₀))
    (hE1 : ∀ n : ℕ, n ≥ 1 → (P n (E1 n)ᶜ).toReal ≤ (n : ℝ) ^ (-α))
    (hE2 : ∀ n : ℕ, (P n (E2 n)ᶜ).toReal ≤ Psep n)
    (hGood_interp : ∀ n : ℕ, E0 n ∩ E1 n ∩ E2 n ⊆ Interp n)
    (hGood_err : ∀ n : ℕ, ∀ ω ∈ E0 n ∩ E1 n ∩ E2 n, Err n ω ≤ B n) :
    (∀ n : ℕ, n ≥ 1 → 1 - (n : ℝ) ^ (-α₀) - (n : ℝ) ^ (-α) - Psep n ≤ (P n (E0 n ∩ E1 n ∩ E2 n)ᶜᶜ).toReal) ∧
    Filter.Tendsto (fun n => (P n (E0 n ∩ E1 n ∩ E2 n)ᶜ).toReal) Filter.atTop (nhds 0) ∧
    (∀ ε > 0, Filter.Tendsto (fun n => (P n {ω | ε < Err n ω}).toReal) Filter.atTop (nhds 0)) := by
  have hunion : ∀ n ≥ 1,
      (P n (E0 n ∩ E1 n ∩ E2 n)ᶜ).toReal ≤ (n : ℝ) ^ (-α₀) + (n : ℝ) ^ (-α) + Psep n := by
    intro n hn
    have hcomp : (E0 n ∩ E1 n ∩ E2 n)ᶜ = (E0 n)ᶜ ∪ (E1 n)ᶜ ∪ (E2 n)ᶜ := by
      ext ω
      by_cases h0 : ω ∈ E0 n <;> by_cases h1 : ω ∈ E1 n <;> by_cases h2 : ω ∈ E2 n <;>
        simp [h0, h1, h2]
    have hle1 : P n (E0 n ∩ E1 n ∩ E2 n)ᶜ ≤ P n (E0 n)ᶜ + P n (E1 n)ᶜ + P n (E2 n)ᶜ := by
      rw [hcomp]
      exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    have htoReal : (P n (E0 n ∩ E1 n ∩ E2 n)ᶜ).toReal ≤
        (P n (E0 n)ᶜ).toReal + (P n (E1 n)ᶜ).toReal + (P n (E2 n)ᶜ).toReal := by
      have hne0 : P n (E0 n)ᶜ ≠ ⊤ := measure_ne_top _ _
      have hne1 : P n (E1 n)ᶜ ≠ ⊤ := measure_ne_top _ _
      have hne2 : P n (E2 n)ᶜ ≠ ⊤ := measure_ne_top _ _
      have hne01 : P n (E0 n)ᶜ + P n (E1 n)ᶜ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hne0, hne1⟩
      have hne012 : P n (E0 n)ᶜ + P n (E1 n)ᶜ + P n (E2 n)ᶜ ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hne01, hne2⟩
      calc
        (P n (E0 n ∩ E1 n ∩ E2 n)ᶜ).toReal
          ≤ (P n (E0 n)ᶜ + P n (E1 n)ᶜ + P n (E2 n)ᶜ).toReal :=
              ENNReal.toReal_mono hne012 hle1
        _ = (P n (E0 n)ᶜ + P n (E1 n)ᶜ).toReal + (P n (E2 n)ᶜ).toReal :=
              ENNReal.toReal_add hne01 hne2
        _ = (P n (E0 n)ᶜ).toReal + (P n (E1 n)ᶜ).toReal + (P n (E2 n)ᶜ).toReal := by
              rw [ENNReal.toReal_add hne0 hne1]
    linarith [hE0 n hn, hE1 n hn, hE2 n]
  have hbad_zero : Filter.Tendsto (fun n => (P n (E0 n ∩ E1 n ∩ E2 n)ᶜ).toReal) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-α₀) + (n : ℝ) ^ (-α) + Psep n)
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-α₀)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hα₀).comp tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-α)) Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
      simpa using (h1.add h2).add hPsep_zero
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Filter.eventually_atTop.mpr ⟨1, hunion⟩) h0
  refine ⟨?_, hbad_zero, ?_⟩
  · intro n hn
    rw [compl_compl]
    have hsub : P n Set.univ ≤ P n (E0 n ∩ E1 n ∩ E2 n) + P n (E0 n ∩ E1 n ∩ E2 n)ᶜ := by
      have hcov : Set.univ ⊆ (E0 n ∩ E1 n ∩ E2 n) ∪ (E0 n ∩ E1 n ∩ E2 n)ᶜ := by
        intro ω _; exact em _
      exact (measure_mono hcov).trans (measure_union_le _ _)
    have h1 : (1 : ℝ) ≤ (P n (E0 n ∩ E1 n ∩ E2 n)).toReal + (P n (E0 n ∩ E1 n ∩ E2 n)ᶜ).toReal := by
      have hne : P n (E0 n ∩ E1 n ∩ E2 n) + P n (E0 n ∩ E1 n ∩ E2 n)ᶜ ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
      have htr := ENNReal.toReal_mono hne hsub
      rw [measure_univ, ENNReal.toReal_one,
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at htr
      exact htr
    have _ := hGood_interp n
    linarith [hunion n hn]
  · intro ε hε
    have hBev : ∀ᶠ n in Filter.atTop, B n ≤ ε := by
      have hlt := (tendsto_order.mp hB_zero).2 ε hε
      exact hlt.mono fun n hn => le_of_lt hn
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hbad_zero
    filter_upwards [hBev] with n hBn
    have hsub : {ω | ε < Err n ω} ⊆ (E0 n ∩ E1 n ∩ E2 n)ᶜ := by
      intro ω hω hgood
      have hω' : ε < Err n ω := hω
      have hle := hGood_err n ω hgood
      linarith
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

/-- **Repaired Theorem 3.2 (Cosine Quantum Kernel Rate Instantiation for any `c ≠ 0`)**:
For any `c ≠ 0`, `α > 0`, `d ≥ 1`, `p > 1`, `β = d (p - 1) / p`, `C > 6 + α`, and
`ξ > 2 (2 + α) p / (d (p - 1))`, setting `δ_n = (π / (2 |c|)) n^{-ξ / 2}` and
`m̃_n = exp(-2 c² δ_n² / π²)` (from repaired Lemma E.1):
1. `n^{2+α} δ_n^β → 0`,
2. `0 < m̃_n < 1` for all `n ≥ 1`,
3. Whenever `q_n ≥ C n^ξ ln n` (the `|c|` factor cancels in `c² δ_n²` once `c ≠ 0`),
   `m̃_n^{q_n} ≤ n^{-(C / 2)}` with `C / 2 > (6 + α) / 2`. -/
theorem theorem_3_2_cosine_rate_repaired {c α p C ξ : ℝ} {d : ℕ}
    (hc : c ≠ 0) (_hα : 0 < α) (hd : 1 ≤ d) (hp : 1 < p)
    (hC : 6 + α < C) (hξ : 2 * (2 + α) * p / ((d : ℝ) * (p - 1)) < ξ)
    (q : ℕ → ℕ)
    (hq : ∀ n : ℕ, n ≥ 2 → C * (n : ℝ) ^ ξ * Real.log n ≤ (q n : ℝ)) :
    let β : ℝ := (d : ℝ) * (p - 1) / p
    let δ : ℕ → ℝ := fun n => (Real.pi / (2 * |c|)) * (n : ℝ) ^ (-ξ / 2)
    let mTilde : ℕ → ℝ := fun n => Real.exp (-2 * c ^ 2 * (δ n) ^ 2 / Real.pi ^ 2)
    (6 + α) / 2 < C / 2 ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (2 + α) * (δ n) ^ β) Filter.atTop (nhds 0) ∧
    (∀ n : ℕ, n ≥ 1 → 0 < mTilde n ∧ mTilde n < 1) ∧
    (∀ n : ℕ, n ≥ 2 → (mTilde n) ^ (q n) ≤ (n : ℝ) ^ (-(C / 2))) := by
  intro β δ mTilde
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := by linarith
  have hβ_pos : 0 < β := div_pos (mul_pos hd_pos hp1_pos) hp_pos
  have hc_abs : 0 < |c| := abs_pos.mpr hc
  have hconst_nn : 0 ≤ Real.pi / (2 * |c|) := by positivity
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · have hexp_pos : 0 < (ξ / 2) * β - (2 + α) := by
      have h1 : 2 * (2 + α) * p < ξ * ((d : ℝ) * (p - 1)) :=
        (div_lt_iff₀ (mul_pos hd_pos hp1_pos)).mp hξ
      have h2 : (ξ / 2) * β = ξ * ((d : ℝ) * (p - 1)) / (2 * p) := by
        simp only [β]; ring
      rw [h2, sub_pos, lt_div_iff₀ (by positivity)]
      linarith
    have h0 : Filter.Tendsto (fun n : ℕ =>
        (Real.pi / (2 * |c|)) ^ β * (n : ℝ) ^ (-((ξ / 2) * β - (2 + α)))) Filter.atTop (nhds 0) := by
      have hr : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-((ξ / 2) * β - (2 + α))))
          Filter.atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hexp_pos).comp tendsto_natCast_atTop_atTop
      simpa [mul_zero] using hr.const_mul ((Real.pi / (2 * |c|)) ^ β)
    refine Filter.Tendsto.congr' ?_ h0
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [δ]
    rw [Real.mul_rpow hconst_nn (Real.rpow_nonneg hn_pos.le _),
      ← Real.rpow_mul hn_pos.le]
    calc
      (Real.pi / (2 * |c|)) ^ β * (n : ℝ) ^ (-((ξ / 2) * β - (2 + α)))
        = (Real.pi / (2 * |c|)) ^ β * ((n : ℝ) ^ (2 + α) * (n : ℝ) ^ (-ξ / 2 * β)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ = (n : ℝ) ^ (2 + α) * ((Real.pi / (2 * |c|)) ^ β * (n : ℝ) ^ (-ξ / 2 * β)) := by ring
  · intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hδ_pos : 0 < δ n := mul_pos (div_pos Real.pi_pos (by positivity)) (Real.rpow_pos_of_pos hn_pos _)
    have hneg : -2 * c ^ 2 * (δ n) ^ 2 / Real.pi ^ 2 < 0 := by
      have hnum : 0 < 2 * c ^ 2 * (δ n) ^ 2 := by positivity
      have hden : 0 < Real.pi ^ 2 := by positivity
      have : -2 * c ^ 2 * (δ n) ^ 2 / Real.pi ^ 2 = -(2 * c ^ 2 * (δ n) ^ 2 / Real.pi ^ 2) := by ring
      rw [this]
      exact neg_lt_zero.mpr (div_pos hnum hden)
    exact ⟨Real.exp_pos _, by simpa [mTilde] using Real.exp_lt_exp.mpr hneg⟩
  · intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have harg : -2 * c ^ 2 * (δ n) ^ 2 / Real.pi ^ 2 = -(1 / 2) * (n : ℝ) ^ (-ξ) := by
      simp only [δ]
      rw [mul_pow, div_pow, mul_pow, sq_abs,
        ← Real.rpow_natCast ((n : ℝ) ^ (-ξ / 2)) 2, ← Real.rpow_mul hn_pos.le]
      have h2 : (-ξ / 2) * (2 : ℕ) = -ξ := by push_cast; ring
      rw [h2]
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hc, hpi]
    have hm_pos : 0 < mTilde n := Real.exp_pos _
    have hm_lt : mTilde n < 1 := by
      simp only [mTilde, harg]
      have hneg : -(1 / 2 : ℝ) * (n : ℝ) ^ (-ξ) < 0 := by
        have : 0 < (n : ℝ) ^ (-ξ) := Real.rpow_pos_of_pos hn_pos _
        linarith
      simpa using Real.exp_lt_exp.mpr hneg
    have hq_req : (C / 2) * Real.log n / (-Real.log (mTilde n)) ≤ (q n : ℝ) := by
      have hlogm : -Real.log (mTilde n) = (1 / 2 : ℝ) * (n : ℝ) ^ (-ξ) := by
        simp only [mTilde, Real.log_exp, harg]; ring
      rw [hlogm]
      have hinv : (C / 2) * Real.log n / ((1 / 2 : ℝ) * (n : ℝ) ^ (-ξ)) =
          C * (n : ℝ) ^ ξ * Real.log n := by
        rw [Real.rpow_neg hn_pos.le]
        have hne : (n : ℝ) ^ ξ ≠ 0 := (Real.rpow_pos_of_pos hn_pos ξ).ne'
        field_simp [hne]
      rw [hinv]
      exact hq n hn
    exact pow_le_rpow_of_log_rate hm_pos hm_lt hn hq_req

/-! ## Section 4: Errata `e003` & `e004` Counterexamples -/

/-- **Erratum `e003` (Theorem 3.2 `c = 0` Counterexample)**:
Theorem 3.2 cites Eq. (11) without requiring `c ≠ 0` or `c`-dependence in `q_n ≥ C n^ξ ln n`.
At `c = 0`, `k_B(x, z) ≡ 1`, so for any `n ≥ 2` and any inputs `X`:
1. The Local–Global Gram matrix `K_{ρ,q}` is the all-`(1 + ρ)` rank-1 matrix and is singular
   (`K_{ρ,q} *ᵥ v = 0` for `v = e_0 - e_1 ≠ 0`),
2. Every kernel predictor `f(x) = ∑_j α_j (k_B(x, x_j) + ρ k_B(x, x_j)^q)` is constant across `x`,
   and thus cannot interpolate any training labels with `Y 0 ≠ Y 1`. -/
theorem erratum_e003_theorem_3_2_c_zero_counterexample {d n : ℕ} (hn : 2 ≤ n)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (q : ℕ) :
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => cosineKernel 0 (X i) (X j)
    let B := spikySmoothGram K ρ q
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let v : Fin n → ℝ := fun j => if j = i0 then 1 else if j = i1 then -1 else 0
    v ≠ 0 ∧ B *ᵥ v = 0 ∧
    (∀ (α : Fin n → ℝ) (Y : Fin n → ℝ), Y i0 ≠ Y i1 →
      ¬ ∀ i : Fin n, (∑ j : Fin n, α j * (cosineKernel 0 (X i) (X j) + ρ * (cosineKernel 0 (X i) (X j)) ^ q)) = Y i) := by
  intro K B i0 i1 v
  have hk1 : ∀ x z : EuclideanSpace ℝ (Fin d), cosineKernel 0 x z = 1 := by
    intro x z
    unfold cosineKernel
    simp
  have hi01 : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    simp [i0, i1] at this
  have hBentry : ∀ i j : Fin n, B i j = 1 + ρ := by
    intro i j
    simp [B, K, spikySmoothGram, hadamardPowMat, hk1]
  refine ⟨?_, ?_, ?_⟩
  · intro hv0
    have h0 := congrFun hv0 i0
    simp [v] at h0
  · ext i
    simp only [Matrix.mulVec, dotProduct, hBentry, Pi.zero_apply]
    have hsum : ∑ j : Fin n, (1 + ρ) * v j = (1 + ρ) * ∑ j : Fin n, v j :=
      (Finset.mul_sum Finset.univ v (1 + ρ)).symm
    rw [hsum]
    have hvsum : ∑ j : Fin n, v j = 0 := by
      have hsplit : ∑ j : Fin n, v j = v i0 + ∑ j ∈ Finset.univ.erase i0, v j :=
        (Finset.add_sum_erase Finset.univ v (Finset.mem_univ i0)).symm
      rw [hsplit]
      have hmem1 : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩
      have hsplit2 : ∑ j ∈ Finset.univ.erase i0, v j =
          v i1 + ∑ j ∈ (Finset.univ.erase i0).erase i1, v j :=
        (Finset.add_sum_erase _ v hmem1).symm
      rw [hsplit2]
      have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, v j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
        have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [v, hj0, hj1]
      rw [hrest]
      simp [v, hi01.symm]
    rw [hvsum, mul_zero]
  · intro α Y hne hinterp
    have h0 := hinterp i0
    have h1 := hinterp i1
    simp only [hk1, one_pow, mul_one] at h0 h1
    exact hne (h0.symm.trans h1)

/-- **Erratum `e004` (Part 1 — Exact 1-Qubit Quantum Fidelity Kernel Counterexample to Eq. (29))**:
Eq. (29) in Appendix D applies Bach (2024) Proposition 7.6 with `λ = ρ_n` to the unscaled kernel
ridge estimator `f̂_{ρ,n}(x) = k(x, X_n)ᵀ (K + ρ I_n)⁻¹ Y_n` (whose actual Bach regularization is
`λ = ρ_n / n`). On three actual 1-qubit pure states (`m = 1, p ≤ 4^1 = 4`):
* `ψ₁ = (1, 0)`,
* `ψ₂ = (2499/2501, 100/2501)`,
* `ψ₃ = (3/5, 4/5)`,
with `n = 10000`, `ρ = 1/2000` (`n ρ = 5`), `f^* = 0`, `σ = 1`, and `μ = (1 - 2/n) δ_{ψ₁} +
(1/n) δ_{ψ₂} + (1/n) δ_{ψ₃}`:
1. All three states are exact unit kets in `ℂ^2` (`‖ψ_i‖² = 1`),
2. On any sample with `n - 1` copies of `ψ₁` and `1` copy of `ψ₂`, the exact vector
   `z = (K + ρ I_n)⁻¹ k(ψ₃, X_n)` satisfies `(K + ρ I_n) *ᵥ z = k(ψ₃, X_n)` and has variance
   `z ⬝ᵥ z > 113`,
3. Even the single-event contribution `(1 - 2/n)^{n-1} * (1/n) * (z ⬝ᵥ z)` STRICTLY EXCEEDS
   Eq. (29)'s printed RHS `(4 / n) * (1 + 1 / (ρ * n))`. -/
theorem erratum_e004_eq29_1qubit_counterexample :
    let ψ₁ : Bool → ℂ := fun b => if b = false then 1 else 0
    let ψ₂ : Bool → ℂ := fun b => if b = false then (2499 / 2501 : ℂ) else (100 / 2501 : ℂ)
    let ψ₃ : Bool → ℂ := fun b => if b = false then (3 / 5 : ℂ) else (4 / 5 : ℂ)
    let k12 : ℝ := ‖star ψ₁ ⬝ᵥ ψ₂‖ ^ 2
    let k13 : ℝ := ‖star ψ₁ ⬝ᵥ ψ₃‖ ^ 2
    let k23 : ℝ := ‖star ψ₂ ⬝ᵥ ψ₃‖ ^ 2
    let n : ℕ := 10000
    let ρ : ℝ := 1 / 2000
    let K : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
      if i.1 + 1 = n then (if j.1 + 1 = n then 1 else k12)
      else (if j.1 + 1 = n then k12 else 1)
    let kVec3 : Fin n → ℝ := fun i => if i.1 + 1 = n then k23 else k13
    (∑ b : Bool, Complex.normSq (ψ₁ b) = 1) ∧
    (∑ b : Bool, Complex.normSq (ψ₂ b) = 1) ∧
    (∑ b : Bool, Complex.normSq (ψ₃ b) = 1) ∧
    ∃ z : Fin n → ℝ,
      (K + ρ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ z = kVec3 ∧
      ((1 - 2 / (n : ℝ)) ^ (n - 1)) * (1 / (n : ℝ)) * (z ⬝ᵥ z) >
        (4 / (n : ℝ)) * (1 + 1 / (ρ * (n : ℝ))) := by
  intro ψ₁ ψ₂ ψ₃ k12 k13 k23 n ρ K kVec3
  have hnorm1 : ∑ b : Bool, Complex.normSq (ψ₁ b) = 1 := by
    simp [ψ₁]
  have hnorm2 : ∑ b : Bool, Complex.normSq (ψ₂ b) = 1 := by
    simp only [Fintype.sum_bool, ψ₂, Bool.true_eq_false, ite_true, ite_false]
    norm_num [Complex.normSq_apply]
  have hnorm3 : ∑ b : Bool, Complex.normSq (ψ₃ b) = 1 := by
    simp only [Fintype.sum_bool, ψ₃, Bool.true_eq_false, ite_true, ite_false]
    norm_num [Complex.normSq_apply]
  have hk12 : k12 = (2499 / 2501 : ℝ) ^ 2 := by
    simp only [k12, dotProduct, Fintype.sum_bool, Pi.star_apply, ψ₁, ψ₂, Bool.true_eq_false,
      ite_true, ite_false]
    have h1 : (star (0 : ℂ) * (100 / 2501 : ℂ) + star (1 : ℂ) * (2499 / 2501 : ℂ)) =
        ((2499 / 2501 : ℝ) : ℂ) := by
      simp only [star_zero, star_one, zero_mul, one_mul, zero_add]
      push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hk13 : k13 = (3 / 5 : ℝ) ^ 2 := by
    simp only [k13, dotProduct, Fintype.sum_bool, Pi.star_apply, ψ₁, ψ₃, Bool.true_eq_false,
      ite_true, ite_false]
    have h1 : (star (0 : ℂ) * (4 / 5 : ℂ) + star (1 : ℂ) * (3 / 5 : ℂ)) =
        ((3 / 5 : ℝ) : ℂ) := by
      simp only [star_zero, star_one, zero_mul, one_mul, zero_add]
      push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hk23 : k23 = (7897 / 12505 : ℝ) ^ 2 := by
    simp only [k23, dotProduct, Fintype.sum_bool, Pi.star_apply, ψ₂, ψ₃, Bool.true_eq_false,
      ite_true, ite_false]
    have h1 : (star (100 / 2501 : ℂ) * (4 / 5 : ℂ) + star (2499 / 2501 : ℂ) * (3 / 5 : ℂ)) =
        ((7897 / 12505 : ℝ) : ℂ) := by
      have hs1 : star (2499 / 2501 : ℂ) = (2499 / 2501 : ℂ) := by simp
      have hs2 : star (100 / 2501 : ℂ) = (100 / 2501 : ℂ) := by simp
      rw [hs1, hs2]
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  refine ⟨hnorm1, hnorm2, hnorm3, ?_⟩
  let A11 : ℝ := (n - 1 : ℕ) + ρ
  let A12 : ℝ := k12
  let A21 : ℝ := (n - 1 : ℕ) * k12
  let A22 : ℝ := 1 + ρ
  let det : ℝ := A11 * A22 - A12 * A21
  let z1 : ℝ := (A22 * k13 - A12 * k23) / det
  let z2 : ℝ := (-A21 * k13 + A11 * k23) / det
  let z : Fin n → ℝ := fun i => if i.1 + 1 = n then z2 else z1
  have hdet_pos : 0 < det := by
    simp only [det, A11, A12, A21, A22, n, ρ, hk12]
    norm_num
  have hsum_nonlast : ∀ (f : Fin n → ℝ) (c1 c2 : ℝ),
      (∀ j : Fin n, f j = if j.1 + 1 = n then c2 else c1) →
      ∑ j : Fin n, f j = (n - 1 : ℕ) * c1 + c2 := by
    intro f c1 c2 hf
    let lastIdx : Fin n := ⟨n - 1, by simp [n]⟩
    have hsplit : ∑ j : Fin n, f j = f lastIdx + ∑ j ∈ Finset.univ.erase lastIdx, f j :=
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ lastIdx)).symm
    rw [hsplit]
    have hlast : f lastIdx = c2 := by simp [hf, lastIdx, n]
    have hrest : ∑ j ∈ Finset.univ.erase lastIdx, f j = (n - 1 : ℕ) * c1 := by
      have hcongr : ∑ j ∈ Finset.univ.erase lastIdx, f j = ∑ _j ∈ Finset.univ.erase lastIdx, c1 := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ lastIdx := (Finset.mem_erase.mp hj).1
        have hne_val : j.1 + 1 ≠ n := by
          intro heq
          apply hne
          ext
          simp only [lastIdx]
          omega
        simp [hf j, hne_val]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ lastIdx),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hlast, hrest]
    ring
  refine ⟨z, ?_, ?_⟩
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    by_cases hi : i.1 + 1 = n
    · have hrow := hsum_nonlast (fun j => K i j * z j) (k12 * z1) (1 * z2) (fun j => by
        by_cases hj : j.1 + 1 = n <;> simp [K, z, hi, hj])
      rw [hrow]
      simp only [z, kVec3, hi, ite_true]
      have hlin : A21 * z1 + A22 * z2 = k23 := by
        simp only [z1, z2]
        have hdne : det ≠ 0 := hdet_pos.ne'
        field_simp [hdne]
        simp only [det]
        ring
      have heq : (n - 1 : ℕ) * (k12 * z1) + 1 * z2 + ρ * z2 = A21 * z1 + A22 * z2 := by
        simp only [A21, A22]; ring
      rw [heq, hlin]
    · have hrow := hsum_nonlast (fun j => K i j * z j) (1 * z1) (k12 * z2) (fun j => by
        by_cases hj : j.1 + 1 = n <;> simp [K, z, hi, hj])
      rw [hrow]
      simp only [z, kVec3, hi, ite_false]
      have hlin : A11 * z1 + A12 * z2 = k13 := by
        simp only [z1, z2]
        have hdne : det ≠ 0 := hdet_pos.ne'
        field_simp [hdne]
        ring
      have heq : (n - 1 : ℕ) * (1 * z1) + k12 * z2 + ρ * z1 = A11 * z1 + A12 * z2 := by
        simp only [A11, A12]; ring
      rw [heq, hlin]
  · have hz_norm : z ⬝ᵥ z = (n - 1 : ℕ) * (z1 * z1) + z2 * z2 :=
      hsum_nonlast (fun j => z j * z j) (z1 * z1) (z2 * z2) (fun j => by
        by_cases hj : j.1 + 1 = n <;> simp [z, hj])
    have hz2_ge : (10 : ℝ) < z2 := by
      simp only [z2, det, A11, A12, A21, A22, n, ρ, hk12, hk13, hk23]
      norm_num
    have hz_ge : (100 : ℝ) < z ⬝ᵥ z := by
      rw [hz_norm]
      have hnn : 0 ≤ ((n - 1 : ℕ) : ℝ) * (z1 * z1) := mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg z1)
      nlinarith
    have hprob : (1 / 16 : ℝ) ≤ (1 - 2 / (n : ℝ)) ^ (n - 1) := by
      have hbase_ge : (0 : ℝ) ≤ 1 - 2 / (n : ℝ) := by simp [n]; norm_num
      have hbase_le : 1 - 2 / (n : ℝ) ≤ 1 := by simp [n]; norm_num
      have hbern : (1 / 2 : ℝ) ≤ (1 - 2 / (n : ℝ)) ^ 2500 := by
        have h := one_add_mul_le_pow (a := -(2 / (n : ℝ))) (by simp [n]; norm_num) 2500
        have hsub : 1 + -(2 / (n : ℝ)) = 1 - 2 / (n : ℝ) := by ring
        rw [hsub] at h
        have hlhs : (1 / 2 : ℝ) = 1 + (2500 : ℕ) * -(2 / (n : ℝ)) := by simp [n]; norm_num
        rw [← hlhs] at h
        exact h
      have hpow4 : (1 / 16 : ℝ) ≤ (1 - 2 / (n : ℝ)) ^ 10000 := by
        have h1 : (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
        have h2 : (1 - 2 / (n : ℝ)) ^ 10000 = ((1 - 2 / (n : ℝ)) ^ 2500) ^ 4 := by
          rw [← pow_mul]
        rw [h1, h2]
        exact pow_le_pow_left₀ (by norm_num) hbern 4
      have hstep : (1 - 2 / (n : ℝ)) ^ 10000 ≤ (1 - 2 / (n : ℝ)) ^ (n - 1) := by
        have h1 : (1 - 2 / (n : ℝ)) ^ 10000 = (1 - 2 / (n : ℝ)) ^ (n - 1) * (1 - 2 / (n : ℝ)) := by
          have hexp : (10000 : ℕ) = (n - 1) + 1 := rfl
          rw [hexp, pow_succ]
        rw [h1]
        exact mul_le_of_le_one_right (pow_nonneg hbase_ge _) hbase_le
      exact hpow4.trans hstep
    have hrhs : (4 / (n : ℝ)) * (1 + 1 / (ρ * (n : ℝ))) = 48 / 100000 := by
      simp [n, ρ]; norm_num
    have hlb : (1 / 16 : ℝ) * (1 / (n : ℝ)) * 100 = 625 / 1000000 := by
      simp [n]; norm_num
    have hpos1 : (0 : ℝ) < 1 / (n : ℝ) := by simp [n]
    have hprod1 : (1 / 16 : ℝ) * (1 / (n : ℝ)) ≤ (1 - 2 / (n : ℝ)) ^ (n - 1) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hprob hpos1.le
    have hprod2 : (1 / 16 : ℝ) * (1 / (n : ℝ)) * 100 <
        (1 / 16 : ℝ) * (1 / (n : ℝ)) * (z ⬝ᵥ z) :=
      mul_lt_mul_of_pos_left hz_ge (by positivity)
    have hprod3 : (1 / 16 : ℝ) * (1 / (n : ℝ)) * (z ⬝ᵥ z) ≤
        ((1 - 2 / (n : ℝ)) ^ (n - 1)) * (1 / (n : ℝ)) * (z ⬝ᵥ z) :=
      mul_le_mul_of_nonneg_right hprod1 ((lt_trans (by norm_num : (0 : ℝ) < 100) hz_ge).le)
    have hcmp : (48 / 100000 : ℝ) < 625 / 1000000 := by norm_num
    rw [hrhs]
    exact lt_of_lt_of_le (hcmp.trans_eq hlb.symm |>.trans hprod2) hprod3

/-- **Erratum `e004` (Part 2 — Dependent-Event Multiplicative Bound Counterexample & Eq. (32) Typo)**:
1. On `Fin 4` with uniform probability measure, explicit events `E_0, E_1, E_2` satisfy
   `P(E_0^c) = 1/2`, `P(E_1^c) = 1/2`, `P(E_2^c) = 0`, yet `P(E_0 ∩ E_1 ∩ E_2) = 0 < (1 - 1/2)(1 - 1/2)(1 - 0) = 1/4`,
   refuting the multiplicative probability bound of Theorem D.1 (while the union bound `0 ≤ 0` holds).
2. In Eq. (32), the simplified expression inserts an extraneous factor `n²` in the denominator
   relative to Eq. (21): at `n = 2, C_y = 1, m = 1/4, q = 1, ρ = 1, α = 1`, the exact Eq. (21)
   product equals `8` whereas the Eq. (32) formula with the extra `n²` equals `2 ≠ 8`. -/
theorem erratum_e004_product_vs_union_and_eq32_audit :
    (let p0 : ℝ := 1 / 2
     let p1 : ℝ := 1 / 2
     let p2 : ℝ := 0
     let E0 : Finset (Fin 4) := {0, 1}
     let E1 : Finset (Fin 4) := {2, 3}
     let E2 : Finset (Fin 4) := Finset.univ
     ((E0ᶜ.card : ℝ) / 4 = p0) ∧ ((E1ᶜ.card : ℝ) / 4 = p1) ∧ ((E2ᶜ.card : ℝ) / 4 = p2) ∧
     (((E0 ∩ E1 ∩ E2).card : ℝ) / 4 < (1 - p0) * (1 - p1) * (1 - p2)) ∧
     (1 - p0 - p1 - p2 ≤ ((E0 ∩ E1 ∩ E2).card : ℝ) / 4)) ∧
    (let n : ℕ := 2
     let Cy : ℝ := 1
     let m : ℝ := 1 / 4
     let q : ℕ := 1
     let ρ : ℝ := 1
     let α : ℝ := 1
     4 * (n : ℝ) * (((n : ℝ) ^ 2 * m ^ (2 * q)) / (ρ ^ 2 * (1 - (n : ℝ) * m ^ q) ^ 2)) *
       (Cy * (n : ℝ) ^ (1 + α)) = B1_bound Cy α n ρ m q ∧
     B1_bound Cy α n ρ m q ≠
       4 * Cy * ((n : ℝ) ^ (4 + α) * m ^ (2 * q)) / ((n : ℝ) ^ 2 * ρ ^ 2 * (1 - (n : ℝ) * m ^ q) ^ 2)) := by
  refine ⟨?_, ?_⟩
  · dsimp only
    have hc0 : (({0, 1} : Finset (Fin 4))ᶜ).card = 2 := by decide
    have hc1 : (({2, 3} : Finset (Fin 4))ᶜ).card = 2 := by decide
    have hc2 : ((Finset.univ : Finset (Fin 4))ᶜ).card = 0 := by decide
    have hci : ({0, 1} ∩ {2, 3} ∩ (Finset.univ : Finset (Fin 4))).card = 0 := by decide
    refine ⟨by rw [hc0]; norm_num, by rw [hc1]; norm_num, by rw [hc2]; norm_num,
      by rw [hci]; norm_num, by rw [hci]; norm_num⟩
  · unfold B1_bound
    constructor <;> norm_num

end

end QatlibQuantumMachineLearning.Papers.LocalGlobQK26
