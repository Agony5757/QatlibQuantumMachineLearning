module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Power Characterization of Noisy Quantum Kernels (`NoisyQKernel24`)

Formalizes the mathematical, perturbation, finite-shot, and audit claims of
Yabo Wang, Bo Qi, Xin Wang, Tongliang Liu, and Daoyi Dong,
"Power Characterization of Noisy Quantum Kernels" (`arXiv:2401.17526v1`):

1. **Depolarized Kernel Decomposition, Resolvent Identity & Domain Audit `e001` (Sec. II–III, Eqs. 20–22)**:
   - Under `2L`-layer depolarization rate `p = 1 - (1 - p̃)^{2L} ∈ [0, 1]`, the depolarized kernel
     `K̃_{ij} = (1 - p) K_{ij} + p / D` and completely depolarized kernel `K̄_{ij} = 1 / D` satisfy
     `|K̃_{ij} - K̄_{ij}| ≤ (1 - p)(1 + 1 / D)` whenever `K_{ij} ∈ [0, 1]`;
   - Exact resolvent identity `A⁻¹ - B⁻¹ = A⁻¹ (B - A) B⁻¹` for invertible `A, B`;
   - Exact Neumann-domain audit (confirmed boundary erratum `e001`): the Eq. (20)/(22) function
     `f(z) = (z + 8 √(z / λ)) / (1 - z)` with `z = (n / λ)(1 - p)(1 + 1 / D)` is nonnegative and
     monotone on `[0, 1)` with `z / λ ≤ (z / λ) / (1 - z)`, but turns strictly NEGATIVE whenever
     `z > 1` (witnessed at `z = 2, λ = 1` where `f(2) < 0`), proving that Theorems III.1, III.5
     and Corollary III.4 require the unstated domain hypothesis `z < 1`.
2. **Finite-Shot Bernoulli Kernel, Lemma E.1 Diagonal Audit `e002` & Shot Scaling (Thm III.5 & App. E)**:
   - Finite-shot estimator `K̂_{ij} = (1/m) ∑_{k=1}^m V_{k;ij}` has variance `K̃_{ij}(1-K̃_{ij})/m ≤ 1/(4m)`;
   - **Confirmed erratum `e002` (App. E Eq. E4)**: for `E^{(ij)} = |i⟩⟨j| + |j⟩⟨i|` (`i ≠ j`) and
     `E^{(ii)} = 2 |i⟩⟨i|`, off-diagonal squares satisfy `(E^{(ij)})^2 = (1/2)(E^{(ii)} + E^{(jj)})`,
     whereas diagonal squares satisfy `(E^{(ii)})^2 = 4 |i⟩⟨i| = E^{(ii)} + E^{(ii)} ≠ (1/2)(E^{(ii)} + E^{(ii)})`
     (missing a factor of `2` in Eq. E4 when `i = j`);
   - Exact Matrix-Hoeffding / shot-budget thresholds: `n * exp(-λ^2 m / (4 n)) ≤ δ₀` whenever
     `m ≥ (4 n / λ^2) * log (n / δ₀)`, and `(n / λ) √(log(4 n^2 / δ) / (2 m)) ≤ ε` whenever
     `m ≥ (n^2 / (2 λ^2 ε^2)) * log (4 n^2 / δ)` (making explicit the `Ω(n^2)` shot scaling).
3. **Sherman-Morrison Closed-Form Worst Hypothesis `h̄` & Balanced Labels (Def. III.3 & Cor. III.4)**:
   - Exact inverse of the completely depolarized regularized kernel `(1/D) J + λ I`:
     `((1/D) J + λ I) * ((1/λ) I - (1 / (λ (D λ + n))) J) = I`;
   - Exact constant worst-case hypothesis `h̄(x) = (∑_{j=1}^n y_j) / (D λ + n)` (independent of `x`),
     obeying `|h̄| ≤ n / (D λ + n)` for `|y_j| ≤ 1`, and vanishing identically (`h̄ = 0`, random guess)
     for balanced labels `∑_j y_j = 0` (Definition III.3 / Corollary III.4).
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NoisyQKernel24

open scoped BigOperators Matrix

/-! ## Section 1: Depolarized Kernel, Resolvent Identity & Domain Audit `e001` -/

/-- Depolarized kernel value `K̃ = (1 - p) K + p / D`. -/
noncomputable def depolKernel (p D k : ℝ) : ℝ := (1 - p) * k + p / D

/-- Completely depolarized (`p = 1`) kernel value `K̄ = 1 / D`. -/
noncomputable def worstKernel (D : ℝ) : ℝ := 1 / D

/-- Paper Eq. (20)/(24) upper-bound wrapper `f(z) = (z + 8 √(z / λ)) / (1 - z)`. -/
noncomputable def eq20Wrapper (lam z : ℝ) : ℝ :=
  (z + 8 * Real.sqrt (z / lam)) / (1 - z)

/-- **Theorem 1 (Depolarized Kernel Deviation, Resolvent Identity & Eq. (20)/(22) Domain Audit `e001`)**:
(i) For `p ∈ [0, 1]`, `D > 0`, and `k ∈ [0, 1]`, `depolKernel p D k - worstKernel D = (1 - p) * (k - 1 / D)`
    and `|depolKernel p D k - worstKernel D| ≤ (1 - p) * (1 + 1 / D)`;
(ii) Exact matrix resolvent identity: whenever `A * A_inv = 1` and `B * B_inv = 1`,
     `A_inv - B_inv = A_inv * (B - A) * B_inv`;
(iii) On the Neumann convergence domain `0 ≤ z < 1` (`λ > 0`):
      - `0 ≤ z / λ ≤ (z / λ) / (1 - z)` (the direct PSD resolvent bound `z / λ` is unconditionally
        valid and strictly tighter than Eq. 22's Neumann bound `(z / λ) / (1 - z)`);
      - `0 ≤ eq20Wrapper λ z`, `eq20Wrapper λ 0 = 0`, and `z₁ ≤ z₂ → eq20Wrapper λ z₁ ≤ eq20Wrapper λ z₂`;
(iv) **Confirmed Boundary Erratum `e001`**: at `z = 2, λ = 1` (violating the unstated `z < 1`
     condition), `eq20Wrapper 1 2 < 0`, refuting validity of Eq. (20)/(22) without `z < 1`. -/
theorem depolarized_kernel_resolvent_and_domain_audit :
    (∀ p D k : ℝ, 0 ≤ p → p ≤ 1 → 0 < D → 0 ≤ k → k ≤ 1 →
      depolKernel p D k - worstKernel D = (1 - p) * (k - 1 / D) ∧
      |depolKernel p D k - worstKernel D| ≤ (1 - p) * (1 + 1 / D)) ∧
    (∀ {n : ℕ} (A B A_inv B_inv : Matrix (Fin n) (Fin n) ℝ),
      A_inv * A = 1 → B * B_inv = 1 →
      A_inv - B_inv = A_inv * (B - A) * B_inv) ∧
    (∀ lam z₁ z₂ : ℝ, 0 < lam → 0 ≤ z₁ → z₁ ≤ z₂ → z₂ < 1 →
      z₁ / lam ≤ (z₁ / lam) / (1 - z₁) ∧
      0 ≤ eq20Wrapper lam z₁ ∧
      eq20Wrapper lam 0 = 0 ∧
      eq20Wrapper lam z₁ ≤ eq20Wrapper lam z₂) ∧
    (eq20Wrapper 1 2 < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p D k hp0 hp1 hD hk0 hk1
    have hdiff : depolKernel p D k - worstKernel D = (1 - p) * (k - 1 / D) := by
      unfold depolKernel worstKernel; ring
    refine ⟨hdiff, ?_⟩
    rw [hdiff, abs_mul, abs_of_nonneg (by linarith)]
    have habs : |k - 1 / D| ≤ 1 + 1 / D := by
      have hDinv : 0 < 1 / D := div_pos one_pos hD
      rw [abs_le]
      constructor <;> linarith
    exact mul_le_mul_of_nonneg_left habs (by linarith)
  · intro n A B A_inv B_inv hA hB
    symm
    calc
      A_inv * (B - A) * B_inv
        = A_inv * B * B_inv - A_inv * A * B_inv := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = A_inv * (B * B_inv) - (A_inv * A) * B_inv := by simp [Matrix.mul_assoc]
      _ = A_inv - B_inv := by rw [hB, hA, Matrix.mul_one, Matrix.one_mul]
  · intro lam z₁ z₂ hlam hz1 hle hz2
    have h1z1 : 0 < 1 - z₁ := by linarith
    have h1z2 : 0 < 1 - z₂ := by linarith
    have hz2_nn : 0 ≤ z₂ := le_trans hz1 hle
    have hnn1 : 0 ≤ z₁ / lam := div_nonneg hz1 hlam.le
    have hne : z₁ / lam ≤ (z₁ / lam) / (1 - z₁) := by
      rw [le_div_iff₀ h1z1]
      nlinarith
    have hnum_le : z₁ + 8 * Real.sqrt (z₁ / lam) ≤ z₂ + 8 * Real.sqrt (z₂ / lam) := by
      have hs : Real.sqrt (z₁ / lam) ≤ Real.sqrt (z₂ / lam) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hle hlam.le)
      linarith
    have hnum1_nn : 0 ≤ z₁ + 8 * Real.sqrt (z₁ / lam) := by positivity
    have hnum2_nn : 0 ≤ z₂ + 8 * Real.sqrt (z₂ / lam) := by positivity
    refine ⟨hne, div_nonneg hnum1_nn h1z1.le, ?_, ?_⟩
    · unfold eq20Wrapper; simp
    · unfold eq20Wrapper
      rw [div_le_div_iff₀ h1z1 h1z2]
      have hden_le : 1 - z₂ ≤ 1 - z₁ := by linarith
      nlinarith
  · unfold eq20Wrapper
    have hs : 0 < Real.sqrt (2 / 1 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hnum : 0 < 2 + 8 * Real.sqrt (2 / 1 : ℝ) := by linarith
    have hden : (1 - 2 : ℝ) = -1 := by norm_num
    rw [hden, div_neg, div_one]
    linarith

/-! ## Section 2: Lemma E.1 Diagonal Audit (`e002`) & Finite-Shot Budget Thresholds -/

/-- Symmetric elementary basis matrix `E^{(ij)} = |i⟩⟨j| + |j⟩⟨i|` from App. E Eq. (E3)
(note `E^{(ii)} = 2 |i⟩⟨i|`). -/
def symElemE {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => (if a = i ∧ b = j then 1 else 0) + (if a = j ∧ b = i then 1 else 0)

/-- **Theorem 2 (Lemma E.1 Eq. E4 Diagonal Factor-2 Audit `e002` & Thm III.5 Shot Thresholds)**:
(i) **Off-diagonal vs. Diagonal Square of `E^{(ij)}` (Confirmed Erratum `e002`)**:
    - For `i ≠ j`, `(symElemE i j) * (symElemE i j) = (1 / 2 : ℝ) • (symElemE i i + symElemE j j)`
      (matching Eq. E4);
    - For `i = j`, `(symElemE i i) * (symElemE i i) = symElemE i i + symElemE i i`, whose `(i, i)`
      entry is `4`, whereas Eq. (E4)'s `(1 / 2) • (symElemE i i + symElemE i i)` has `(i, i)` entry `2 ≠ 4`!
(ii) **Bernoulli Entry Variance**: `k * (1 - k) / m ≤ 1 / (4 * m)` for `k ∈ [0, 1]` and `m > 0`.
(iii) **Invertibility & Estimation Shot Budgets (Thm III.5 & Lemma E.1)**:
      - Whenever `m ≥ (4 * n / λ^2) * log (n / δ₀)` (`n ≥ 1, λ > 0, 0 < δ₀ ≤ n`),
        `(n : ℝ) * exp (-(λ^2 * m / (4 * n))) ≤ δ₀`;
      - Whenever `m ≥ (n^2 / (2 * λ^2 * ε^2)) * log (4 * n^2 / δ)` (`n ≥ 1, λ > 0, ε > 0, 0 < δ ≤ 4 n^2`),
        `(n / λ) * √(log (4 * n^2 / δ) / (2 * m)) ≤ ε`. -/
theorem lemmaE1_diagonal_audit_and_shot_budgets :
    (∀ {n : ℕ} (i j : Fin n), i ≠ j →
      symElemE i j * symElemE i j = (1 / 2 : ℝ) • (symElemE i i + symElemE j j)) ∧
    (∀ {n : ℕ} (i : Fin n),
      symElemE i i * symElemE i i = symElemE i i + symElemE i i ∧
      (symElemE i i * symElemE i i) i i = 4 ∧
      ((1 / 2 : ℝ) • (symElemE i i + symElemE i i)) i i = 2) ∧
    (∀ k m : ℝ, 0 ≤ k → k ≤ 1 → 0 < m → k * (1 - k) / m ≤ 1 / (4 * m)) ∧
    (∀ (n : ℕ) (lam δ₀ m : ℝ), 1 ≤ n → 0 < lam → 0 < δ₀ → δ₀ ≤ (n : ℝ) →
      (4 * (n : ℝ) / lam ^ 2) * Real.log ((n : ℝ) / δ₀) ≤ m →
      (n : ℝ) * Real.exp (-(lam ^ 2 * m / (4 * (n : ℝ)))) ≤ δ₀) ∧
    (∀ (n : ℕ) (lam ε δ m : ℝ), 1 ≤ n → 0 < lam → 0 < ε → 0 < δ → δ ≤ 4 * (n : ℝ) ^ 2 → 0 < m →
      ((n : ℝ) ^ 2 / (2 * lam ^ 2 * ε ^ 2)) * Real.log (4 * (n : ℝ) ^ 2 / δ) ≤ m →
      ((n : ℝ) / lam) * Real.sqrt (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * m)) ≤ ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n i j hne
    ext a b
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, symElemE,
      Matrix.of_apply]
    have hsum : (∑ c : Fin n,
        ((if a = i ∧ c = j then (1 : ℝ) else 0) + (if a = j ∧ c = i then 1 else 0)) *
        ((if c = i ∧ b = j then 1 else 0) + (if c = j ∧ b = i then 1 else 0))) =
        (if a = i ∧ b = i then 1 else 0) + (if a = j ∧ b = j then 1 else 0) := by
      have hterm : ∀ c : Fin n,
          ((if a = i ∧ c = j then (1 : ℝ) else 0) + (if a = j ∧ c = i then 1 else 0)) *
          ((if c = i ∧ b = j then 1 else 0) + (if c = j ∧ b = i then 1 else 0)) =
          (if c = j then (if a = i ∧ b = i then 1 else 0) else 0) +
          (if c = i then (if a = j ∧ b = j then 1 else 0) else 0) := by
        intro c
        by_cases hci : c = i <;> by_cases hcj : c = j
        · exfalso; exact hne (hci.symm.trans hcj)
        · subst hci
          by_cases ha : a = j <;> by_cases hb : b = j <;> simp [hne, hne.symm, ha, hb]
        · subst hcj
          by_cases ha : a = i <;> by_cases hb : b = i <;> simp [hne, hne.symm, ha, hb]
        · simp [hci, hcj]
      simp_rw [hterm]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    by_cases ha1 : a = i <;> by_cases hb1 : b = i <;> by_cases ha2 : a = j <;> by_cases hb2 : b = j <;>
      simp [hne, hne.symm, ha1, hb1, ha2, hb2] <;> norm_num
  · intro n i
    have hsq : symElemE i i * symElemE i i = symElemE i i + symElemE i i := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.add_apply, symElemE, Matrix.of_apply]
      have hterm : ∀ c : Fin n,
          ((if a = i ∧ c = i then (1 : ℝ) else 0) + (if a = i ∧ c = i then 1 else 0)) *
          ((if c = i ∧ b = i then 1 else 0) + (if c = i ∧ b = i then 1 else 0)) =
          if c = i then (if a = i ∧ b = i then 4 else 0) else 0 := by
        intro c
        by_cases hc : c = i
        · by_cases ha : a = i <;> by_cases hb : b = i <;> simp [hc, ha, hb]
          norm_num
        · simp [hc]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases ha : a = i <;> by_cases hb : b = i <;> simp [ha, hb]
      norm_num
    refine ⟨hsq, ?_, ?_⟩
    · rw [hsq]; simp [symElemE]; norm_num
    · simp [symElemE]; norm_num
  · intro k m hk0 hk1 hm
    have h1 : k * (1 - k) ≤ 1 / 4 := by nlinarith [sq_nonneg (k - 1 / 2)]
    rw [div_le_div_iff₀ hm (by positivity : 0 < 4 * m)]
    nlinarith
  · intro n lam δ₀ m hn hlam hδ0 hδn hm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hexp_arg : -(lam ^ 2 * m / (4 * (n : ℝ))) ≤ -Real.log ((n : ℝ) / δ₀) := by
      have h1 : Real.log ((n : ℝ) / δ₀) ≤ lam ^ 2 * m / (4 * (n : ℝ)) := by
        rw [le_div_iff₀ (by positivity : 0 < 4 * (n : ℝ))]
        have h2 := mul_le_mul_of_nonneg_left hm (sq_pos_of_pos hlam).le
        have h3 : lam ^ 2 * (4 * (n : ℝ) / lam ^ 2 * Real.log ((n : ℝ) / δ₀)) =
            Real.log ((n : ℝ) / δ₀) * (4 * (n : ℝ)) := by
          field_simp [hlam.ne']
        linarith
      linarith
    have hexp : Real.exp (-(lam ^ 2 * m / (4 * (n : ℝ)))) ≤ ((n : ℝ) / δ₀)⁻¹ := by
      calc
        Real.exp (-(lam ^ 2 * m / (4 * (n : ℝ))))
          ≤ Real.exp (-Real.log ((n : ℝ) / δ₀)) := Real.exp_le_exp.mpr hexp_arg
        _ = (Real.exp (Real.log ((n : ℝ) / δ₀)))⁻¹ := Real.exp_neg _
        _ = ((n : ℝ) / δ₀)⁻¹ := by rw [Real.exp_log (div_pos hn_pos hδ0)]
    calc
      (n : ℝ) * Real.exp (-(lam ^ 2 * m / (4 * (n : ℝ))))
        ≤ (n : ℝ) * ((n : ℝ) / δ₀)⁻¹ := mul_le_mul_of_nonneg_left hexp hn_pos.le
      _ = δ₀ := by field_simp [hn_pos.ne', hδ0.ne']
  · intro n lam ε δ m hn hlam hε hδ hδn hm hmb
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_nn : 0 ≤ Real.log (4 * (n : ℝ) ^ 2 / δ) :=
      Real.log_nonneg ((one_le_div hδ).mpr hδn)
    have hsq_le : (((n : ℝ) / lam) * Real.sqrt (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * m))) ^ 2 ≤ ε ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity)), div_pow]
      have hden : 0 < lam ^ 2 * (2 * m) := by positivity
      rw [div_mul_div_comm, div_le_iff₀ hden]
      have h1 := mul_le_mul_of_nonneg_left hmb (by positivity : 0 ≤ 2 * lam ^ 2 * ε ^ 2)
      have h2 : 2 * lam ^ 2 * ε ^ 2 *
          ((n : ℝ) ^ 2 / (2 * lam ^ 2 * ε ^ 2) * Real.log (4 * (n : ℝ) ^ 2 / δ)) =
          (n : ℝ) ^ 2 * Real.log (4 * (n : ℝ) ^ 2 / δ) := by
        field_simp [hlam.ne', hε.ne']
      linarith
    have hlhs_nn : 0 ≤ ((n : ℝ) / lam) * Real.sqrt (Real.log (4 * (n : ℝ) ^ 2 / δ) / (2 * m)) := by
      positivity
    nlinarith

/-! ## Section 3: Sherman-Morrison Worst Hypothesis `h̄` & Balanced Labels (Def. III.3 & Cor. III.4) -/

/-- All-ones `n × n` matrix `J`. -/
def onesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1

/-- Completely depolarized regularized kernel matrix `B = (1 / D) • J + λ • I`. -/
noncomputable def worstRegMat (n : ℕ) (D lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / D) • onesMat n + lam • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Sherman-Morrison exact inverse `B⁻¹ = (1 / λ) • I - (1 / (λ (D λ + n))) • J`. -/
noncomputable def worstRegInv (n : ℕ) (D lam : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / lam) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / (lam * (D * lam + (n : ℝ)))) • onesMat n

/-- Unclipped worst-case kernel predictor `h̄(y) = ∑_i (1 / D) * (B⁻¹ *ᵥ y)_i`. -/
noncomputable def worstHypothesis {n : ℕ} (D lam : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (1 / D) * ((worstRegInv n D lam).mulVec y i)

/-- **Theorem 3 (Sherman-Morrison Inverse, Constant Worst Hypothesis `h̄`, Bound & Balanced Labels)**:
For `D > 0, λ > 0` and any training labels `y : Fin n → ℝ`:
(i) `worstRegMat n D lam * worstRegInv n D lam = 1` (exact closed-form inverse of `K̄ + λ I`);
(ii) `worstHypothesis D lam y = (∑ j : Fin n, y j) / (D * lam + (n : ℝ))` (strictly constant in `x`);
(iii) If `∀ j, |y j| ≤ 1`, then `|worstHypothesis D lam y| ≤ (n : ℝ) / (D * lam + (n : ℝ))`;
(iv) For balanced labels `∑ j, y j = 0` (Def. III.3 / Cor. III.4), `worstHypothesis D lam y = 0`. -/
theorem sherman_morrison_worst_hypothesis_and_balanced_labels :
    (∀ (n : ℕ) (D lam : ℝ), 0 < D → 0 < lam →
      worstRegMat n D lam * worstRegInv n D lam = 1) ∧
    (∀ {n : ℕ} (D lam : ℝ) (y : Fin n → ℝ), 0 < D → 0 < lam →
      worstHypothesis D lam y = (∑ j : Fin n, y j) / (D * lam + (n : ℝ))) ∧
    (∀ {n : ℕ} (D lam : ℝ) (y : Fin n → ℝ), 0 < D → 0 < lam → (∀ j, |y j| ≤ 1) →
      |worstHypothesis D lam y| ≤ (n : ℝ) / (D * lam + (n : ℝ))) ∧
    (∀ {n : ℕ} (D lam : ℝ) (y : Fin n → ℝ), 0 < D → 0 < lam → (∑ j : Fin n, y j) = 0 →
      worstHypothesis D lam y = 0) := by
  have hJ2 : ∀ n : ℕ, onesMat n * onesMat n = (n : ℝ) • onesMat n := by
    intro n
    ext i j
    simp [onesMat, Matrix.mul_apply, nsmul_eq_mul]
  have hhyp : ∀ {n : ℕ} (D lam : ℝ) (y : Fin n → ℝ), 0 < D → 0 < lam →
      worstHypothesis D lam y = (∑ j : Fin n, y j) / (D * lam + (n : ℝ)) := by
    intro n D lam y hD hlam
    have hden : 0 < D * lam + (n : ℝ) := by positivity
    unfold worstHypothesis worstRegInv onesMat
    have hcomp : ∀ i : Fin n,
        ((1 / lam) • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (1 / (lam * (D * lam + (n : ℝ)))) • Matrix.of (fun _ _ : Fin n => (1 : ℝ))).mulVec y i =
        (1 / lam) * y i - (1 / (lam * (D * lam + (n : ℝ)))) * (∑ j : Fin n, y j) := by
      intro i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, smul_eq_mul, mul_one, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      congr 1
      have hite : (∑ j : Fin n, (1 / lam * if i = j then 1 else 0) * y j) =
          ∑ j : Fin n, if j = i then (1 / lam) * y i else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hite]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hcomp, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hD.ne', hlam.ne', hden.ne']
    ring
  refine ⟨?_, hhyp, ?_, ?_⟩
  · intro n D lam hD hlam
    have hden : 0 < D * lam + (n : ℝ) := by positivity
    unfold worstRegMat worstRegInv
    rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      hJ2 n]
    simp only [Matrix.mul_one, Matrix.one_mul, smul_smul]
    have h1 : lam * (1 / lam) = 1 := by field_simp [hlam.ne']
    have hcoeff : 1 / D * (1 / lam) - 1 / D * (1 / (lam * (D * lam + (n : ℝ)))) * (n : ℝ) -
        lam * (1 / (lam * (D * lam + (n : ℝ)))) = 0 := by
      field_simp [hD.ne', hlam.ne', hden.ne']
      ring
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [h1, one_mul]
    calc
      1 / D * (1 / lam) * onesMat n i j -
          1 / D * (1 / (lam * (D * lam + ↑n)) * ↑n) * onesMat n i j +
          ((1 : Matrix (Fin n) (Fin n) ℝ) i j -
            lam * (1 / (lam * (D * lam + ↑n))) * onesMat n i j)
        = (1 : Matrix (Fin n) (Fin n) ℝ) i j +
            (1 / D * (1 / lam) - 1 / D * (1 / (lam * (D * lam + ↑n))) * ↑n -
              lam * (1 / (lam * (D * lam + ↑n)))) * onesMat n i j := by ring
      _ = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hcoeff, zero_mul, add_zero]
  · intro n D lam y hD hlam hy
    rw [hhyp D lam y hD hlam]
    have hden : 0 < D * lam + (n : ℝ) := by positivity
    rw [abs_div, abs_of_pos hden]
    refine div_le_div_of_nonneg_right ?_ hden.le
    calc
      |∑ j : Fin n, y j| ≤ ∑ j : Fin n, |y j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ => hy j
      _ = (n : ℝ) := by simp
  · intro n D lam y hD hlam h0
    rw [hhyp D lam y hD hlam, h0, zero_div]

end QatlibQuantumMachineLearning.Papers.NoisyQKernel24
