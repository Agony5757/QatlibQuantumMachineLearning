module

public import QatlibQuantumMachineLearning.Papers.NisqQKernel21.DepolarizationAndPerturbation
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Saturation Bounds, Spectral Calibration, and Erratum `e003` (`NisqQKernel21`, Part 2)

Formalizes Section 3 (Lemma 1, Eqs. (6)–(7)), Appendix D.2 (Theorem 4, Eqs. (49)–(53)), and
Appendix E (Lemmas 7–9, Eqs. (54)–(71)) of Xinbiao Wang, Yuxuan Du, Yong Luo, and Dacheng Tao,
*Towards understanding the power of quantum kernels in the NISQ era*,
*Quantum* 5, 531 (2021) (`arXiv:2103.16774v2`), together with the formal counterexample refuting
Lemma 9 / Lemma 1 for spectrum shifting (`e003`) and the geometry-vs-inverse separation:

* **Ideal RKHS Rademacher Saturation & Appendix D.2 Noisy `n^{1/4}` Saturation**:
  Proves exact dual supremum characterization, Cauchy–Schwarz / Jensen upper bound
  `R̂_D(ℋ_Λ) ≤ Λ √(Tr(W)) / n`, universal lower bound `(1/√3) Λ √(Tr(W)) / n` via exact
  Rademacher 4th-moment `E[U²] ≤ 3 (E[U])²` (plus exact `1/√2` for `n ≤ 2` and exact equality for
  orthonormal feature states), and Appendix D.2 Eqs. (51)–(53) noisy lower bound
  `√‖W⁻¹ - Ŵ⁻¹‖₂ ≥ √(√n ε)` with exact `n^{1/4}` upper/lower separation ratio.
* **Spectral Calibration (Lemmas 7–8, Nearest-PSD Optimality, Flipping Inverse Bound)**:
  Proves `‖W - Ŵ_c‖_F ≤ ‖W - Ŵ‖_F` (Lemma 7), nearest-PSD Frobenius optimality
  `‖Ŵ - Ŵ_c‖_F ≤ ‖Ŵ - P‖_F`, `‖W - Ŵ_f‖_F ≤ ‖W - Ŵ‖_F` (Lemma 8), and Eq. (6) inverse Frobenius
  improvement `‖W⁻¹ - Ŵ_f⁻¹‖_F ≤ ‖W⁻¹ - Ŵ⁻¹‖_F` for nonsingular `Ŵ` and positive-definite `W`.
* **Confirmed Erratum `e003` (Refutation of Lemma 9 Eq. (68) & Lemma 1 Eq. (7) for `Ŵ_s`)**:
  Proves the exact identity `‖W - Ŵ_s‖_F² = ‖W - Ŵ‖_F² + n s²` whenever `Tr(W) = Tr(Ŵ)`, which
  strictly *increases* Frobenius distance whenever `n ≥ 1` and `λ_min(Ŵ) < 0` (confirming the
  opposite sign in their own Eq. (71)), together with an explicit `2 × 2` witness (`9/2 < 5`).
* **Geometry vs. Inverse-Error Separation**:
  Proves both `Ŵ_c` and `Ŵ_s` are singular (`¬ IsUnit`) whenever `Ŵ` has a negative eigenvalue,
  and exhibits PD matrices with `‖W - P‖_F < ‖W - Ŵ‖_F` yet `‖W⁻¹ - P⁻¹‖_F > ‖W⁻¹ - Ŵ⁻¹‖_F`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix

namespace QatlibQuantumMachineLearning.Papers.NisqQKernel21

noncomputable section

/-! ## Section 1: Ideal RKHS Rademacher Saturation & Appendix D.2 Noisy `n^{1/4}` Lower Bound -/

/-- Rademacher sign `±1` associated with a Boolean bit. -/
def radSign (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform average over all `2^n` Rademacher sign vectors `σ ∈ {±1}^n`. -/
def radExpect {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, f σ

/-- Finite-dimensional Gram matrix `W_{ij} = ⟨Φ(x_i), Φ(x_j)⟩` of a feature map `Φ`. -/
def featureGram {n d : ℕ} (Φ : Fin n → Fin d → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ a : Fin d, Φ i a * Φ j a

/-- Empirical Rademacher complexity `R̂_D(ℋ_Λ) = (Λ/n) E_σ[‖∑_i σ_i Φ(x_i)‖₂]` of the RKHS ball
`{x ↦ ⟨w, Φ(x)⟩ : ‖w‖₂ ≤ Λ}` (Eqs. (49)–(50)). -/
def empiricalRademacher {n d : ℕ} (Φ : Fin n → Fin d → ℝ) (Λ : ℝ) : ℝ :=
  (Λ / (n : ℝ)) * radExpect fun σ =>
    Real.sqrt (∑ a : Fin d, (∑ i : Fin n, radSign (σ i) * Φ i a) ^ 2)

/-- Exact dual-norm attainment for fixed signs `σ`:
`sup_{‖w‖₂ ≤ Λ} (1/n) ∑_i σ_i ⟨w, Φ(x_i)⟩ = (Λ/n) ‖∑_i σ_i Φ(x_i)‖₂`. -/
theorem rkhs_dual_norm_attainment {n d : ℕ} (Φ : Fin n → Fin d → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (σ : Fin n → Bool) :
    let v : Fin d → ℝ := fun a => ∑ i : Fin n, radSign (σ i) * Φ i a
    (∀ w : Fin d → ℝ, (∑ a : Fin d, (w a) ^ 2) ≤ Λ ^ 2 →
      ∑ i : Fin n, radSign (σ i) * (∑ a : Fin d, w a * Φ i a) ≤
        Λ * Real.sqrt (∑ a : Fin d, (v a) ^ 2)) ∧
    (∃ w : Fin d → ℝ, (∑ a : Fin d, (w a) ^ 2) ≤ Λ ^ 2 ∧
      ∑ i : Fin n, radSign (σ i) * (∑ a : Fin d, w a * Φ i a) =
        Λ * Real.sqrt (∑ a : Fin d, (v a) ^ 2)) := by
  intro v
  have hlin : ∀ w : Fin d → ℝ,
      ∑ i : Fin n, radSign (σ i) * (∑ a : Fin d, w a * Φ i a) =
        ∑ a : Fin d, w a * v a := by
    intro w
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [hlin]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
    have hv_nn : 0 ≤ ∑ a : Fin d, (v a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : (∑ a : Fin d, w a * v a) ^ 2 ≤ (Λ * Real.sqrt (∑ a : Fin d, (v a) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hv_nn]
      exact hcs.trans (mul_le_mul_of_nonneg_right hw hv_nn)
    nlinarith [mul_nonneg hΛ (Real.sqrt_nonneg (∑ a : Fin d, (v a) ^ 2))]
  · by_cases hv0 : ∑ a : Fin d, (v a) ^ 2 = 0
    · refine ⟨0, by simp [sq_nonneg Λ], ?_⟩
      rw [hlin, hv0, Real.sqrt_zero, mul_zero]
      simp
    · have hv_pos : 0 < ∑ a : Fin d, (v a) ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
      have hnv_pos : 0 < Real.sqrt (∑ a : Fin d, (v a) ^ 2) := Real.sqrt_pos.mpr hv_pos
      let w : Fin d → ℝ := fun a => (Λ / Real.sqrt (∑ b : Fin d, (v b) ^ 2)) * v a
      refine ⟨w, ?_, ?_⟩
      · have hsum : ∑ a : Fin d, (w a) ^ 2 =
            (Λ / Real.sqrt (∑ b : Fin d, (v b) ^ 2)) ^ 2 * ∑ a : Fin d, (v a) ^ 2 := by
          simp only [w, mul_pow, ← Finset.mul_sum]
        rw [hsum, div_pow, Real.sq_sqrt hv_pos.le]
        field_simp [hv_pos.ne']
        exact le_refl _
      · rw [hlin]
        have hsum : ∑ a : Fin d, w a * v a =
            (Λ / Real.sqrt (∑ b : Fin d, (v b) ^ 2)) * ∑ a : Fin d, (v a) ^ 2 := by
          simp only [w]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
        rw [hsum]
        have hdiv : (Λ / Real.sqrt (∑ b : Fin d, (v b) ^ 2)) * (∑ a : Fin d, (v a) ^ 2) =
            Λ * Real.sqrt (∑ a : Fin d, (v a) ^ 2) := by
          rw [div_mul_eq_mul_div, div_eq_iff hnv_pos.ne', mul_assoc, Real.mul_self_sqrt hv_pos.le]
        exact hdiv

private theorem radExpect_sign_mul {n : ℕ} (i j : Fin n) :
    radExpect (fun σ : Fin n → Bool => radSign (σ i) * radSign (σ j)) =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    unfold radExpect
    have h1 : ∀ σ : Fin n → Bool, radSign (σ i) * radSign (σ i) = 1 := by
      intro σ; cases σ i <;> simp [radSign]
    simp_rw [h1]
    simp
  · unfold radExpect
    have hsum0 : ∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j) = 0 := by
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun σ k => if k = i then !(σ i) else σ k
          invFun := fun σ k => if k = i then !(σ i) else σ k
          left_inv := fun σ => by ext k; by_cases hk : k = i <;> simp [hk]
          right_inv := fun σ => by ext k; by_cases hk : k = i <;> simp [hk] }
      have hneg : ∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j) =
          -(∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j)) := by
        calc
          ∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j)
              = ∑ σ : Fin n → Bool, radSign (flip σ i) * radSign (flip σ j) :=
                (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
          _ = ∑ σ : Fin n → Bool, -(radSign (σ i) * radSign (σ j)) := by
                refine Finset.sum_congr rfl fun σ _ => ?_
                have hne : j ≠ i := Ne.symm hij
                simp only [flip, Equiv.coe_fn_mk, ↓reduceIte, hne]
                cases σ i <;> cases σ j <;> simp [radSign]
          _ = -(∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j)) := by
                rw [Finset.sum_neg_distrib]
      linarith
    simp [hij, hsum0]

private theorem radExpect_sign_quad {n : ℕ} (i j k l : Fin n) :
    radExpect (fun σ : Fin n → Bool =>
      radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l)) =
      if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
  by_cases hpair : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
  · simp only [hpair, ↓reduceIte]
    unfold radExpect
    have h1 : ∀ σ : Fin n → Bool,
        radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l) = 1 := by
      intro σ
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · cases σ i <;> cases σ k <;> simp [radSign]
      · cases σ i <;> cases σ j <;> simp [radSign]
      · cases σ i <;> cases σ j <;> simp [radSign]
    simp_rw [h1]; simp
  · simp only [hpair, ↓reduceIte]
    -- There exists an index occurring an odd number of times (in fact once or three times)
    have hodd : ∃ m : Fin n,
        ((if i = m then 1 else 0) + (if j = m then 1 else 0) +
         (if k = m then 1 else 0) + (if l = m then 1 else 0)) % 2 = 1 := by
      by_contra hall
      push Not at hall
      have hi := hall i
      have hj := hall j
      have hk := hall k
      have hl := hall l
      by_cases hij : i = j <;> by_cases hik : i = k <;> by_cases hil : i = l <;>
        by_cases hjk : j = k <;> by_cases hjl : j = l <;> by_cases hkl : k = l <;>
        simp_all [eq_comm]
    rcases hodd with ⟨m, hm⟩
    unfold radExpect
    have hsum0 : ∑ σ : Fin n → Bool,
        radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l) = 0 := by
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun σ r => if r = m then !(σ m) else σ r
          invFun := fun σ r => if r = m then !(σ m) else σ r
          left_inv := fun σ => by ext r; by_cases hr : r = m <;> simp [hr]
          right_inv := fun σ => by ext r; by_cases hr : r = m <;> simp [hr] }
      have hflip_val : ∀ (σ : Fin n → Bool) (r : Fin n),
          radSign (flip σ r) = (if r = m then -1 else 1) * radSign (σ r) := by
        intro σ r
        by_cases hr : r = m
        · subst hr; simp only [flip, Equiv.coe_fn_mk, ↓reduceIte]; cases σ r <;> simp [radSign]
        · simp [flip, hr]
      have hprod_sign :
          (if i = m then (-1 : ℝ) else 1) * (if j = m then -1 else 1) *
          (if k = m then -1 else 1) * (if l = m then -1 else 1) = -1 := by
        by_cases h1 : i = m <;> by_cases h2 : j = m <;>
          by_cases h3 : k = m <;> by_cases h4 : l = m <;>
          simp_all
      have hneg : ∑ σ : Fin n → Bool,
          radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l) =
          -(∑ σ : Fin n → Bool,
            radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l)) := by
        calc
          ∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l)
              = ∑ σ : Fin n → Bool,
                  radSign (flip σ i) * radSign (flip σ j) * radSign (flip σ k) * radSign (flip σ l) :=
                (Fintype.sum_equiv flip _ _ fun _ => rfl).symm
          _ = ∑ σ : Fin n → Bool,
                -(radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l)) := by
                refine Finset.sum_congr rfl fun σ _ => ?_
                rw [hflip_val, hflip_val, hflip_val, hflip_val]
                have hrearr :
                    ((if i = m then (-1 : ℝ) else 1) * radSign (σ i)) *
                    ((if j = m then -1 else 1) * radSign (σ j)) *
                    ((if k = m then -1 else 1) * radSign (σ k)) *
                    ((if l = m then -1 else 1) * radSign (σ l)) =
                    ((if i = m then (-1 : ℝ) else 1) * (if j = m then -1 else 1) *
                     (if k = m then -1 else 1) * (if l = m then -1 else 1)) *
                    (radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l)) := by ring
                rw [hrearr, hprod_sign]; ring
          _ = -(∑ σ : Fin n → Bool,
                radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l)) := by
                rw [Finset.sum_neg_distrib]
      linarith
    simp [hsum0]

private theorem radExpect_normSq_eq_trace {n d : ℕ} (Φ : Fin n → Fin d → ℝ) :
    radExpect (fun σ => ∑ a : Fin d, (∑ i : Fin n, radSign (σ i) * Φ i a) ^ 2) =
      Matrix.trace (featureGram Φ) := by
  have hexp : ∀ σ : Fin n → Bool,
      ∑ a : Fin d, (∑ i : Fin n, radSign (σ i) * Φ i a) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (radSign (σ i) * radSign (σ j)) * (featureGram Φ i j) := by
    intro σ
    simp only [sq, Finset.sum_mul, Finset.mul_sum, featureGram, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  simp_rw [hexp]
  unfold radExpect
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool)))]
  rw [Finset.mul_sum]
  calc
    ∑ i : Fin n, (1 / (2 ^ n : ℝ)) *
        ∑ j : Fin n, ∑ σ : Fin n → Bool, radSign (σ i) * radSign (σ j) * featureGram Φ i j
        = ∑ i : Fin n, ∑ j : Fin n,
            radExpect (fun σ => radSign (σ i) * radSign (σ j)) * featureGram Φ i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          unfold radExpect
          rw [← Finset.sum_mul, mul_assoc]
    _ = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * featureGram Φ i j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [radExpect_sign_mul]
    _ = Matrix.trace (featureGram Φ) := by
          simp [Matrix.trace]

private theorem radExpect_normSq_sq_le_three {n d : ℕ} (Φ : Fin n → Fin d → ℝ) :
    radExpect (fun σ => (∑ a : Fin d, (∑ i : Fin n, radSign (σ i) * Φ i a) ^ 2) ^ 2) ≤
      3 * (Matrix.trace (featureGram Φ)) ^ 2 := by
  let W := featureGram Φ
  have hgram : ∀ σ : Fin n → Bool,
      ∑ a : Fin d, (∑ i : Fin n, radSign (σ i) * Φ i a) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, radSign (σ i) * radSign (σ j) * W i j := by
    intro σ
    simp only [sq, Finset.sum_mul, Finset.mul_sum, W, featureGram, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun a _ => by ring
  have hE4 :
      radExpect (fun σ => (∑ a : Fin d, (∑ i : Fin n, radSign (σ i) * Φ i a) ^ 2) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℝ) else 0) *
            (W i j * W k l) := by
    simp_rw [hgram, sq]
    have hrearr : ∀ σ : Fin n → Bool,
        (∑ i : Fin n, ∑ j : Fin n, radSign (σ i) * radSign (σ j) * W i j) *
        (∑ k : Fin n, ∑ l : Fin n, radSign (σ k) * radSign (σ l) * W k l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          (radSign (σ i) * radSign (σ j) * radSign (σ k) * radSign (σ l)) * (W i j * W k l) := by
      intro σ
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hrearr]
    unfold radExpect
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    have hq := radExpect_sign_quad i j k l
    unfold radExpect at hq
    rw [hq]
  rw [hE4]
  have hcs_gram : ∀ i j : Fin n, (W i j) ^ 2 ≤ W i i * W j j := by
    intro i j
    simpa [W, featureGram, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Φ i) (Φ j)
  have hW_sym : ∀ i j : Fin n, W i j = W j i := by
    intro i j; simp only [W, featureGram, Matrix.of_apply]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hW_diag_nn : ∀ i : Fin n, 0 ≤ W i i := by
    intro i; simp only [W, featureGram, Matrix.of_apply]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hterm_le : ∀ i j k l : Fin n,
      (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℝ) else 0) *
        (W i j * W k l) ≤
      (if i = j ∧ k = l then W i i * W k k else 0) +
      (if i = k ∧ j = l then W i i * W j j else 0) +
      (if i = l ∧ j = k then W i i * W j j else 0) := by
    intro i j k l
    have hite_nn : ∀ {P : Prop} [Decidable P] {x : ℝ}, 0 ≤ x → 0 ≤ (if P then x else 0) := by
      intro P _ x hx; split_ifs <;> [exact hx; exact le_refl 0]
    by_cases hpair : (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k)
    · simp only [hpair, ↓reduceIte, one_mul]
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [and_self, ↓reduceIte]
        have h2 : 0 ≤ (if i = k then W i i * W i i else 0) :=
          hite_nn (mul_nonneg (hW_diag_nn i) (hW_diag_nn i))
        linarith
      · simp only [and_self, ↓reduceIte]
        have h1 : 0 ≤ (if i = j then W i i * W i i else 0) :=
          hite_nn (mul_nonneg (hW_diag_nn i) (hW_diag_nn i))
        have h3 : 0 ≤ (if i = j ∧ j = i then W i i * W j j else 0) :=
          hite_nn (mul_nonneg (hW_diag_nn i) (hW_diag_nn j))
        have hsq := hcs_gram i j
        linarith [show W i j * W i j = (W i j) ^ 2 by ring]
      · simp only [and_self, ↓reduceIte]
        have h1 : 0 ≤ (if i = j ∧ j = i then W i i * W j j else 0) :=
          hite_nn (mul_nonneg (hW_diag_nn i) (hW_diag_nn j))
        have hsq := hcs_gram i j
        rw [hW_sym j i]
        linarith [show W i j * W i j = (W i j) ^ 2 by ring]
    · simp only [hpair, ↓reduceIte, zero_mul]
      have h1 : 0 ≤ (if i = j ∧ k = l then W i i * W k k else 0) :=
        hite_nn (mul_nonneg (hW_diag_nn i) (hW_diag_nn k))
      have h2 : 0 ≤ (if i = k ∧ j = l then W i i * W j j else 0) :=
        hite_nn (mul_nonneg (hW_diag_nn i) (hW_diag_nn j))
      have h3 : 0 ≤ (if i = l ∧ j = k then W i i * W j j else 0) :=
        hite_nn (mul_nonneg (hW_diag_nn i) (hW_diag_nn j))
      linarith
  calc
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (if (i = j ∧ k = l) ∨ (i = k ∧ j = l) ∨ (i = l ∧ j = k) then (1 : ℝ) else 0) *
          (W i j * W k l)
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
            ((if i = j ∧ k = l then W i i * W k k else 0) +
             (if i = k ∧ j = l then W i i * W j j else 0) +
             (if i = l ∧ j = k then W i i * W j j else 0)) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm_le i j k l
    _ = (Matrix.trace W) ^ 2 + (Matrix.trace W) ^ 2 + (Matrix.trace W) ^ 2 := by
          simp only [Finset.sum_add_distrib]
          have hS1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (if i = j ∧ k = l then W i i * W k k else 0) = (Matrix.trace W) ^ 2 := by
            have hinner : ∀ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (if i = j ∧ k = l then W i i * W k k else 0) = W i i * Matrix.trace W := by
              intro i
              have : ∀ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                  (if i = j ∧ k = l then W i i * W k k else 0) =
                  if j = i then W i i * Matrix.trace W else 0 := by
                intro j
                by_cases hji : j = i
                · subst hji
                  simp only [true_and, ↓reduceIte, Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun k _ => by simp
                · have hij : i ≠ j := Ne.symm hji
                  simp [hij, hji]
              simp_rw [this]; simp
            simp_rw [hinner, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply, sq]
          have hS2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (if i = k ∧ j = l then W i i * W j j else 0) = (Matrix.trace W) ^ 2 := by
            have hinner : ∀ i j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (if i = k ∧ j = l then W i i * W j j else 0) = W i i * W j j := by
              intro i j
              have : ∀ k : Fin n, ∑ l : Fin n,
                  (if i = k ∧ j = l then W i i * W j j else 0) =
                  if k = i then W i i * W j j else 0 := by
                intro k
                by_cases hki : k = i
                · subst hki; simp
                · have hik : i ≠ k := Ne.symm hki; simp [hik, hki]
              simp_rw [this]; simp
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply, sq]
          have hS3 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
              (if i = l ∧ j = k then W i i * W j j else 0) = (Matrix.trace W) ^ 2 := by
            have hinner : ∀ i j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
                (if i = l ∧ j = k then W i i * W j j else 0) = W i i * W j j := by
              intro i j
              have : ∀ k : Fin n, ∑ l : Fin n,
                  (if i = l ∧ j = k then W i i * W j j else 0) =
                  if k = j then W i i * W j j else 0 := by
                intro k
                by_cases hkj : k = j
                · subst hkj; simp
                · have hjk : j ≠ k := Ne.symm hkj; simp [hjk, hkj]
              simp_rw [this]; simp
            simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply, sq]
          rw [hS1, hS2, hS3]
    _ = 3 * (Matrix.trace W) ^ 2 := by ring

/-- **Theorem 4 (Eq. (50), Upper & Universal Two-Sided Saturation)**:
For every `n ≥ 1`, `Λ ≥ 0`, and feature map `Φ` with Gram matrix `W = featureGram Φ`,
`(1 / √3) · (Λ √(Tr(W)) / n) ≤ R̂_D(ℋ_Λ) ≤ Λ √(Tr(W)) / n`.
(The upper bound matches Eq. (49)–(50) exactly; the universal lower bound is proved from first
principles via exact Rademacher 4th-moment `E[U²] ≤ 3 (E[U])²`.) -/
theorem rkhs_rademacher_two_sided_saturation {n d : ℕ} (Φ : Fin n → Fin d → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (1 / Real.sqrt 3) * ((Λ / (n : ℝ)) * Real.sqrt (Matrix.trace (featureGram Φ))) ≤
      empiricalRademacher Φ Λ ∧
    empiricalRademacher Φ Λ ≤ (Λ / (n : ℝ)) * Real.sqrt (Matrix.trace (featureGram Φ)) := by
  let U : (Fin n → Bool) → ℝ := fun σ => ∑ a : Fin d, (∑ i : Fin n, radSign (σ i) * Φ i a) ^ 2
  have hU_nn : ∀ σ, 0 ≤ U σ := fun σ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEU : radExpect U = Matrix.trace (featureGram Φ) := radExpect_normSq_eq_trace Φ
  have htr_nn : 0 ≤ Matrix.trace (featureGram Φ) := by
    rw [← hEU]; unfold radExpect
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => hU_nn σ)
  have hupper : radExpect (fun σ => Real.sqrt (U σ)) ≤ Real.sqrt (Matrix.trace (featureGram Φ)) := by
    have hcs : (∑ σ : Fin n → Bool, Real.sqrt (U σ)) ^ 2 ≤
        (2 ^ n : ℝ) * ∑ σ : Fin n → Bool, U σ := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n → Bool => (1 : ℝ))
        (fun σ => Real.sqrt (U σ))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat] at h
      refine h.trans_eq ?_
      congr 1
      refine Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (hU_nn σ)
    have hsq : (radExpect (fun σ => Real.sqrt (U σ))) ^ 2 ≤ Matrix.trace (featureGram Φ) := by
      rw [← hEU]; unfold radExpect
      rw [mul_pow, one_div, inv_pow]
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      calc ((2 ^ n : ℝ) ^ 2)⁻¹ * (∑ σ, Real.sqrt (U σ)) ^ 2
          ≤ ((2 ^ n : ℝ) ^ 2)⁻¹ * ((2 ^ n : ℝ) * ∑ σ, U σ) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (2 ^ n : ℝ)⁻¹ * ∑ σ, U σ := by field_simp [h2pos.ne']
    have hre_nn : 0 ≤ radExpect (fun σ => Real.sqrt (U σ)) := by
      unfold radExpect
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt htr_nn, Real.sqrt_nonneg (Matrix.trace (featureGram Φ))]
  have hlower : (1 / Real.sqrt 3) * Real.sqrt (Matrix.trace (featureGram Φ)) ≤
      radExpect (fun σ => Real.sqrt (U σ)) := by
    by_cases htr0 : Matrix.trace (featureGram Φ) = 0
    · rw [htr0, Real.sqrt_zero, mul_zero]
      unfold radExpect
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    · have htr_pos : 0 < Matrix.trace (featureGram Φ) := lt_of_le_of_ne htr_nn (Ne.symm htr0)
      -- Elementary polynomial lower bound: for all x ≥ 0, √x ≥ (√3 / 2) x - (√3 / 18) x²
      -- Proof: √x - (√3/2) x + (√3/18) x² = (√3/18) √x (√x - √3)² (√x + 2√3) ≥ 0
      have hpoly : ∀ x : ℝ, 0 ≤ x →
          (Real.sqrt 3 / 2) * x - (Real.sqrt 3 / 18) * x ^ 2 ≤ Real.sqrt x := by
        intro x hx
        set t := Real.sqrt x
        have ht : 0 ≤ t := Real.sqrt_nonneg x
        have ht2 : t ^ 2 = x := Real.sq_sqrt hx
        have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hfactor : t - ((Real.sqrt 3 / 2) * t ^ 2 - (Real.sqrt 3 / 18) * (t ^ 2) ^ 2) =
            (Real.sqrt 3 / 18) * t * (t - Real.sqrt 3) ^ 2 * (t + 2 * Real.sqrt 3) := by
          have : (Real.sqrt 3 / 18) * t * (t - Real.sqrt 3) ^ 2 * (t + 2 * Real.sqrt 3) =
              (Real.sqrt 3 / 18) * t ^ 4 - (Real.sqrt 3 / 18) * 3 * (Real.sqrt 3) ^ 2 * t ^ 2 +
              (Real.sqrt 3 / 18) * 2 * (Real.sqrt 3) ^ 3 * t := by ring
          rw [this, show (Real.sqrt 3) ^ 3 = (Real.sqrt 3) ^ 2 * Real.sqrt 3 by ring, h3]
          nlinarith [h3]
        have hnn : 0 ≤ (Real.sqrt 3 / 18) * t * (t - Real.sqrt 3) ^ 2 * (t + 2 * Real.sqrt 3) := by
          have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
          positivity
        rw [← ht2]; linarith
      let A := Matrix.trace (featureGram Φ)
      have hpoint : ∀ σ : Fin n → Bool,
          (Real.sqrt 3 / 2) * (U σ / A) - (Real.sqrt 3 / 18) * (U σ / A) ^ 2 ≤
            Real.sqrt (U σ) / Real.sqrt A := by
        intro σ
        rw [← Real.sqrt_div (hU_nn σ)]
        exact hpoly (U σ / A) (div_nonneg (hU_nn σ) htr_pos.le)
      have havg :
          (Real.sqrt 3 / 2) * (radExpect U / A) -
            (Real.sqrt 3 / 18) * (radExpect (fun σ => (U σ) ^ 2) / A ^ 2) ≤
          radExpect (fun σ => Real.sqrt (U σ)) / Real.sqrt A := by
        unfold radExpect
        have hsum_le :
            ∑ σ : Fin n → Bool,
              ((Real.sqrt 3 / 2) * (U σ / A) - (Real.sqrt 3 / 18) * (U σ / A) ^ 2) ≤
            ∑ σ : Fin n → Bool, Real.sqrt (U σ) / Real.sqrt A :=
          Finset.sum_le_sum fun σ _ => hpoint σ
        have hmul_le := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 1 / (2 ^ n : ℝ) by positivity)
        have hlhs : (1 / (2 ^ n : ℝ)) *
            ∑ σ : Fin n → Bool,
              ((Real.sqrt 3 / 2) * (U σ / A) - (Real.sqrt 3 / 18) * (U σ / A) ^ 2) =
            (Real.sqrt 3 / 2) * (((1 / (2 ^ n : ℝ)) * ∑ σ, U σ) / A) -
              (Real.sqrt 3 / 18) * (((1 / (2 ^ n : ℝ)) * ∑ σ, (U σ) ^ 2) / A ^ 2) := by
          rw [Finset.sum_sub_distrib, mul_sub]
          congr 1
          · simp_rw [← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul]; ring
          · simp_rw [div_pow, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul]; ring
        have hrhs : (1 / (2 ^ n : ℝ)) * ∑ σ : Fin n → Bool, Real.sqrt (U σ) / Real.sqrt A =
            ((1 / (2 ^ n : ℝ)) * ∑ σ, Real.sqrt (U σ)) / Real.sqrt A := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; ring
        rw [← hlhs, ← hrhs]
        exact hmul_le
      have hE4 := radExpect_normSq_sq_le_three Φ
      have hE4_div : radExpect (fun σ => (U σ) ^ 2) / A ^ 2 ≤ 3 := by
        rw [div_le_iff₀ (sq_pos_of_pos htr_pos)]
        exact hE4
      have hEU_div : radExpect U / A = 1 := by
        rw [hEU, div_self htr_pos.ne']
      rw [hEU_div, mul_one] at havg
      have hconst : 1 / Real.sqrt 3 ≤
          Real.sqrt 3 / 2 - (Real.sqrt 3 / 18) * (radExpect (fun σ => (U σ) ^ 2) / A ^ 2) := by
        have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have h3eq : 1 / Real.sqrt 3 = Real.sqrt 3 / 3 := by
          field_simp [hs3_pos.ne']
          exact (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)).symm
        rw [h3eq]
        nlinarith [hs3_pos]
      have hdiv := hconst.trans havg
      rwa [le_div_iff₀ (Real.sqrt_pos.mpr htr_pos)] at hdiv
  have hcoef : 0 ≤ Λ / (n : ℝ) := div_nonneg hΛ (Nat.cast_nonneg n)
  unfold empiricalRademacher
  refine ⟨?_, mul_le_mul_of_nonneg_left hupper hcoef⟩
  calc
    (1 / Real.sqrt 3) * ((Λ / (n : ℝ)) * Real.sqrt (Matrix.trace (featureGram Φ)))
        = (Λ / (n : ℝ)) * ((1 / Real.sqrt 3) * Real.sqrt (Matrix.trace (featureGram Φ))) := by ring
    _ ≤ (Λ / (n : ℝ)) * radExpect (fun σ => Real.sqrt (U σ)) :=
          mul_le_mul_of_nonneg_left hlower hcoef

/-- Exact `1 / √2` Khintchine lower bound for `n = 2` (matching Theorem 4 Eq. (50) with equality
when `Φ(x_0) = Φ(x_1)`). -/
theorem rkhs_rademacher_two_point_sharp {d : ℕ} (Φ : Fin 2 → Fin d → ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (1 / Real.sqrt 2) * ((Λ / (2 : ℝ)) * Real.sqrt (Matrix.trace (featureGram Φ))) ≤
      empiricalRademacher Φ Λ := by
  let a := Real.sqrt (∑ k : Fin d, (Φ 0 k + Φ 1 k) ^ 2)
  let b := Real.sqrt (∑ k : Fin d, (Φ 0 k - Φ 1 k) ^ 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsum_ab :
      radExpect (fun σ : Fin 2 → Bool =>
        Real.sqrt (∑ k : Fin d, (∑ i : Fin 2, radSign (σ i) * Φ i k) ^ 2)) = (a + b) / 2 := by
    unfold radExpect
    have hcard : (∑ σ : Fin 2 → Bool,
        Real.sqrt (∑ k : Fin d, (∑ i : Fin 2, radSign (σ i) * Φ i k) ^ 2)) =
        2 * a + 2 * b := by
      have hsplit : ∀ f : (Fin 2 → Bool) → ℝ,
          ∑ σ : Fin 2 → Bool, f σ =
            f (fun i => if i = 0 then true else true) +
            f (fun i => if i = 0 then true else false) +
            f (fun i => if i = 0 then false else true) +
            f (fun i => if i = 0 then false else false) := by
        intro f
        let e : (Fin 2 → Bool) ≃ Bool × Bool :=
          { toFun := fun σ => (σ 0, σ 1)
            invFun := fun p i => if i = 0 then p.1 else p.2
            left_inv := fun σ => by ext i; fin_cases i <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp [e, add_assoc]
      rw [hsplit]
      have h1 : ∀ k : Fin d,
          (∑ i : Fin 2, radSign (if i = 0 then true else true) * Φ i k) ^ 2 =
            (Φ 0 k + Φ 1 k) ^ 2 := fun k => by
        simp [Fin.sum_univ_two, radSign]
      have h2 : ∀ k : Fin d,
          (∑ i : Fin 2, radSign (if i = 0 then true else false) * Φ i k) ^ 2 =
            (Φ 0 k - Φ 1 k) ^ 2 := fun k => by
        simp [Fin.sum_univ_two, radSign]; ring
      have h3 : ∀ k : Fin d,
          (∑ i : Fin 2, radSign (if i = 0 then false else true) * Φ i k) ^ 2 =
            (Φ 0 k - Φ 1 k) ^ 2 := fun k => by
        simp [Fin.sum_univ_two, radSign]; ring
      have h4 : ∀ k : Fin d,
          (∑ i : Fin 2, radSign (if i = 0 then false else false) * Φ i k) ^ 2 =
            (Φ 0 k + Φ 1 k) ^ 2 := fun k => by
        simp [Fin.sum_univ_two, radSign]; ring
      simp_rw [h1, h2, h3, h4]
      ring
    rw [hcard]; norm_num; ring
  have hpara : (a ^ 2 + b ^ 2) / 2 = Matrix.trace (featureGram Φ) := by
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [← Finset.sum_add_distrib]
    simp only [Matrix.trace, Matrix.diag_apply, featureGram, Matrix.of_apply, Fin.sum_univ_two]
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hineq : (1 / Real.sqrt 2) * Real.sqrt (Matrix.trace (featureGram Φ)) ≤ (a + b) / 2 := by
    have htr_nn : 0 ≤ Matrix.trace (featureGram Φ) := by rw [← hpara]; positivity
    have hsq : ((1 / Real.sqrt 2) * Real.sqrt (Matrix.trace (featureGram Φ))) ^ 2 ≤ ((a + b) / 2) ^ 2 := by
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt htr_nn, ← hpara]
      nlinarith [mul_nonneg ha hb]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity)
      (Real.sqrt_nonneg (Matrix.trace (featureGram Φ)))]
  unfold empiricalRademacher
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, hsum_ab]
  calc
    (1 / Real.sqrt 2) * ((Λ / 2) * Real.sqrt (Matrix.trace (featureGram Φ)))
        = (Λ / 2) * ((1 / Real.sqrt 2) * Real.sqrt (Matrix.trace (featureGram Φ))) := by ring
    _ ≤ (Λ / 2) * ((a + b) / 2) := mul_le_mul_of_nonneg_left hineq (by positivity)

/-- **Appendix D.2 Noisy Saturation Bound & `n^{1/4}` Separation (Eqs. (51)–(53))**:
Whenever every entry of `W⁻¹ - Ŵ⁻¹` has magnitude at least `ε > 0`,
1. `‖W⁻¹ - Ŵ⁻¹‖_F ≥ n ε`,
2. `√‖W⁻¹ - Ŵ⁻¹‖₂ ≥ √(‖W⁻¹ - Ŵ⁻¹‖_F / √n) ≥ √(√n ε)`,
3. The ratio of Theorem 1's upper bound `√(n / (c₂ √m))` to `√(√n / √m)` equals
   `n^{1/4} / √c₂`. -/
theorem appendix_D2_noisy_saturation_bound {n : ℕ} (hn : 1 ≤ n)
    (W What : Matrix (Fin n) (Fin n) ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hEntry : ∀ i j : Fin n, ε ≤ |(W⁻¹ - What⁻¹) i j|) :
    (n : ℝ) * ε ≤ frobNorm (W⁻¹ - What⁻¹) ∧
    Real.sqrt (Real.sqrt (n : ℝ) * ε) ≤
      Real.sqrt (frobNorm (W⁻¹ - What⁻¹) / Real.sqrt (n : ℝ)) ∧
    Real.sqrt (frobNorm (W⁻¹ - What⁻¹) / Real.sqrt (n : ℝ)) ≤
      Real.sqrt (spectralNorm (W⁻¹ - What⁻¹)) ∧
    (∀ {c2 m : ℝ}, 0 < c2 → 0 < m →
      Real.sqrt ((n : ℝ) / (c2 * Real.sqrt m)) /
          Real.sqrt (Real.sqrt (n : ℝ) / Real.sqrt m) =
        (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt c2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hfrob_ge : (n : ℝ) * ε ≤ frobNorm (W⁻¹ - What⁻¹) := by
    have hsq : ((n : ℝ) * ε) ^ 2 ≤ frobNormSq (W⁻¹ - What⁻¹) := by
      unfold frobNormSq
      calc
        ((n : ℝ) * ε) ^ 2 = ∑ _i : Fin n, ∑ _j : Fin n, ε ^ 2 := by simp; ring
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, ((W⁻¹ - What⁻¹) i j) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have hle := hEntry i j
              have := sq_le_sq' (by linarith [abs_nonneg ((W⁻¹ - What⁻¹) i j)]) hle
              simpa [sq_abs] using this
    nlinarith [frobNorm_sq (W⁻¹ - What⁻¹), frobNorm_nonneg (W⁻¹ - What⁻¹),
      mul_nonneg hn_pos.le hε]
  have hstep1 : Real.sqrt (Real.sqrt (n : ℝ) * ε) ≤
      Real.sqrt (frobNorm (W⁻¹ - What⁻¹) / Real.sqrt (n : ℝ)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hsqrtn_pos]
    calc Real.sqrt (n : ℝ) * ε * Real.sqrt (n : ℝ)
        = (Real.sqrt (n : ℝ)) ^ 2 * ε := by ring
      _ = (n : ℝ) * ε := by rw [Real.sq_sqrt hn_pos.le]
      _ ≤ frobNorm (W⁻¹ - What⁻¹) := hfrob_ge
  have hstep2 : Real.sqrt (frobNorm (W⁻¹ - What⁻¹) / Real.sqrt (n : ℝ)) ≤
      Real.sqrt (spectralNorm (W⁻¹ - What⁻¹)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ hsqrtn_pos]
    simpa [mul_comm] using frobNorm_le_sqrt_mul_spectralNorm (W⁻¹ - What⁻¹)
  refine ⟨hfrob_ge, hstep1, hstep2, ?_⟩
  intro c2 m hc2 hm
  have hsqrtm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsqrtc2_pos : 0 < Real.sqrt c2 := Real.sqrt_pos.mpr hc2
  have hdiv_sqrt : Real.sqrt ((n : ℝ) / (c2 * Real.sqrt m)) /
      Real.sqrt (Real.sqrt (n : ℝ) / Real.sqrt m) =
      Real.sqrt (Real.sqrt (n : ℝ) / c2) := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp [hsqrtm_pos.ne', hsqrtn_pos.ne', hc2.ne']
    exact (Real.sq_sqrt hn_pos.le).symm
  rw [hdiv_sqrt, Real.sqrt_div hsqrtn_pos.le]
  congr 1
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
  norm_num

/-! ## Section 2: Spectral Transformations (Clipping, Flipping, Shifting) -/

/-- Apply a scalar function `φ : ℝ → ℝ` to the spectrum of a real symmetric matrix `A`. -/
def spectralApply {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (φ : ℝ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i => φ (hA.eigenvalues i)) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

/-- Spectrum clipping `Ŵ_c` (Eq. (56)): sets all negative eigenvalues to `0`. -/
def spectralClip {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  spectralApply hA (fun x => max x 0)

/-- Spectrum flipping `Ŵ_f` (Eq. (63)): replaces every eigenvalue `λ` by `|λ|`. -/
def spectralFlip {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  spectralApply hA (fun x => |x|)

/-- Minimum-eigenvalue non-negative shift amount `s = |min(λ_min(A), 0)|` (Eq. (67)). -/
def spectralShiftAmount {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ℝ :=
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  max (-(Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues)) 0

/-- Spectrum shifting `Ŵ_s = A + |min(λ_min(A), 0)| I` (Eq. (67)). -/
def spectralShift {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  A + spectralShiftAmount hn hA • (1 : Matrix (Fin n) (Fin n) ℝ)

private theorem spectralApply_id {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    spectralApply hA id = A := by
  unfold spectralApply
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id] using h.symm

private theorem spectralApply_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (φ ψ : ℝ → ℝ) :
    spectralApply hA φ * spectralApply hA ψ = spectralApply hA (fun x => φ x * ψ x) := by
  unfold spectralApply
  have hU : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  calc
    ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i => φ (hA.eigenvalues i)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
    ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i => ψ (hA.eigenvalues i)) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ))
        = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
            Matrix.diagonal (fun i => φ (hA.eigenvalues i)) *
            (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
              (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal (fun i => ψ (hA.eigenvalues i)) *
            star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [Matrix.mul_assoc]
    _ = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          (Matrix.diagonal (fun i => φ (hA.eigenvalues i)) *
            Matrix.diagonal (fun i => ψ (hA.eigenvalues i))) *
          star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.diagonal_mul_diagonal]

private theorem spectralApply_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    spectralApply hA (fun _ => 1) = 1 := by
  unfold spectralApply
  rw [Matrix.diagonal_one, Matrix.mul_one]
  exact Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property

private theorem spectralApply_hermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (φ : ℝ → ℝ) : (spectralApply hA φ).IsHermitian := by
  unfold spectralApply
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc]
  rfl

private theorem spectralApply_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (φ : ℝ → ℝ) (hφ : ∀ i, 0 ≤ φ (hA.eigenvalues i)) :
    (spectralApply hA φ).PosSemidef := by
  unfold spectralApply
  have hdiag : (Matrix.diagonal (fun i => φ (hA.eigenvalues i))).PosSemidef :=
    Matrix.PosSemidef.diagonal hφ
  simpa [Matrix.star_eq_conjTranspose] using
    hdiag.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private theorem spectralApply_trace_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (φ : ℝ → ℝ) :
    Matrix.trace (spectralApply hA φ * spectralApply hA φ) =
      ∑ i : Fin n, (φ (hA.eigenvalues i)) ^ 2 := by
  rw [spectralApply_mul]
  unfold spectralApply
  rw [Matrix.trace_mul_cycle]
  have hU : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
  rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun i _ => by ring

private theorem spectralApply_trace_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (W : Matrix (Fin n) (Fin n) ℝ) (φ : ℝ → ℝ) :
    Matrix.trace (W * spectralApply hA φ) =
      ∑ i : Fin n,
        (star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * W *
          (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) i i * φ (hA.eigenvalues i) := by
  unfold spectralApply
  calc
    Matrix.trace (W * ((hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        Matrix.diagonal (fun i => φ (hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)))
        = Matrix.trace ((star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * W *
            (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)) *
            Matrix.diagonal (fun i => φ (hA.eigenvalues i))) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
          simp only [Matrix.mul_assoc]
    _ = _ := by
          simp [Matrix.trace, Matrix.mul_diagonal]

private theorem frobNormSq_eq_trace_sq_of_herm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : frobNormSq M = Matrix.trace (M * M) := by
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM i) j
    simpa [Matrix.conjTranspose_apply] using this
  unfold frobNormSq
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, sq]
  refine Finset.sum_congr rfl fun j _ => by rw [hsym j i]

private theorem frobNormSq_sub_expand {n : ℕ} {W B : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hB : B.IsHermitian) :
    frobNormSq (W - B) = Matrix.trace (W * W) - 2 * Matrix.trace (W * B) + Matrix.trace (B * B) := by
  rw [frobNormSq_eq_trace_sq_of_herm (hW.sub hB)]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_mul_comm B W]
  ring

private theorem diag_conj_nonneg_of_psd {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (U : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 ≤ (star U * W * U) i i := by
  have hpsd : (star U * W * U).PosSemidef := by
    simpa [Matrix.star_eq_conjTranspose] using hW.conjTranspose_mul_mul_same U
  let e : Fin n → ℝ := fun k => if k = i then 1 else 0
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 e
  have heq : dotProduct (star e) ((star U * W * U) *ᵥ e) = (star U * W * U) i i := by
    simp [dotProduct, Matrix.mulVec, e]
  rwa [heq] at h

/-- **Lemma 7 (Eq. (57) & Lemma 1 for `Ŵ_c`)**:
For any positive semidefinite ideal kernel `W` and real symmetric noisy kernel `A`, spectrum
clipping `Ŵ_c` is PSD and satisfies `‖W - Ŵ_c‖_F ≤ ‖W - A‖_F`. -/
theorem lemma7_spectralClip_frob_le {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (hA : A.IsHermitian) :
    (spectralClip hA).PosSemidef ∧ frobNorm (W - spectralClip hA) ≤ frobNorm (W - A) := by
  have hclip_psd : (spectralClip hA).PosSemidef :=
    spectralApply_posSemidef hA (fun x => max x 0) (fun _ => le_max_right _ _)
  refine ⟨hclip_psd, ?_⟩
  apply Real.sqrt_le_sqrt
  rw [frobNormSq_sub_expand hW.isHermitian hclip_psd.isHermitian,
    frobNormSq_sub_expand hW.isHermitian hA]
  have htr_sq : Matrix.trace (spectralClip hA * spectralClip hA) ≤ Matrix.trace (A * A) := by
    unfold spectralClip
    conv_rhs => rw [← spectralApply_id hA]
    rw [spectralApply_trace_sq, spectralApply_trace_sq]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [id_eq]
    by_cases h : 0 ≤ hA.eigenvalues i
    · rw [max_eq_left h]
    · push Not at h; rw [max_eq_right h.le]; simpa using sq_nonneg (hA.eigenvalues i)
  have htr_cross : Matrix.trace (W * A) ≤ Matrix.trace (W * spectralClip hA) := by
    unfold spectralClip
    conv_lhs => rw [← spectralApply_id hA]
    rw [spectralApply_trace_mul, spectralApply_trace_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left (le_max_left _ _)
      (diag_conj_nonneg_of_psd hW (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i)
  linarith

/-- **Nearest-PSD Frobenius Optimality of Spectrum Clipping (§3)**:
`spectralClip hA` minimizes Frobenius distance to `A` over the entire PSD cone: for every PSD
matrix `P`, `‖A - Ŵ_c‖_F ≤ ‖A - P‖_F`. -/
theorem spectralClip_nearest_psd {n : ℕ} {A P : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hP : P.PosSemidef) :
    frobNorm (A - spectralClip hA) ≤ frobNorm (A - P) := by
  apply Real.sqrt_le_sqrt
  let C := spectralClip hA
  have hC_herm : C.IsHermitian := spectralApply_hermitian hA _
  have hdiff_id : A - P = (A - C) + (C - P) := by abel
  rw [frobNormSq_eq_trace_sq_of_herm (hA.sub hP.isHermitian),
    frobNormSq_eq_trace_sq_of_herm (hA.sub hC_herm)]
  have hexp : Matrix.trace ((A - P) * (A - P)) =
      Matrix.trace ((A - C) * (A - C)) + Matrix.trace ((C - P) * (C - P)) +
        2 * Matrix.trace ((C - P) * (A - C)) := by
    rw [hdiff_id, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (A - C) (C - P)]
    ring
  rw [hexp]
  have hCP_sq : 0 ≤ Matrix.trace ((C - P) * (C - P)) := by
    rw [← frobNormSq_eq_trace_sq_of_herm (hC_herm.sub hP.isHermitian)]
    exact frobNormSq_nonneg _
  have hAC_eq : A - C = spectralApply hA (fun x => min x 0) := by
    conv_lhs => lhs; rw [← spectralApply_id hA]
    unfold C spectralClip spectralApply
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, id_eq]
      by_cases h : 0 ≤ hA.eigenvalues i
      · rw [max_eq_left h, min_eq_right h, sub_self]
      · push Not at h; rw [max_eq_right h.le, min_eq_left h.le, sub_zero]
    · simp [hij]
  have hC_orth : Matrix.trace (C * (A - C)) = 0 := by
    rw [hAC_eq]
    unfold C spectralClip
    rw [spectralApply_mul]
    unfold spectralApply
    rw [Matrix.trace_mul_cycle]
    have hU : star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.property
    rw [hU, Matrix.one_mul, Matrix.trace_diagonal]
    refine Finset.sum_eq_zero fun i _ => ?_
    dsimp only
    by_cases h : 0 ≤ hA.eigenvalues i
    · rw [min_eq_right h, mul_zero]
    · push Not at h; rw [max_eq_right h.le, zero_mul]
  have hP_nonpos : Matrix.trace (P * (A - C)) ≤ 0 := by
    rw [hAC_eq, spectralApply_trace_mul]
    refine Finset.sum_nonpos fun i _ => ?_
    exact mul_nonpos_of_nonneg_of_nonpos
      (diag_conj_nonneg_of_psd hP (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i)
      (min_le_right _ _)
  have hcross_nn : 0 ≤ Matrix.trace ((C - P) * (A - C)) := by
    rw [Matrix.sub_mul, Matrix.trace_sub, hC_orth]; linarith
  linarith

/-- **Lemma 8 (Eq. (64) & Lemma 1 for `Ŵ_f`)**:
For any positive semidefinite ideal kernel `W` and real symmetric noisy kernel `A`, spectrum
flipping `Ŵ_f` is PSD and satisfies `‖W - Ŵ_f‖_F ≤ ‖W - A‖_F`. -/
theorem lemma8_spectralFlip_frob_le {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosSemidef) (hA : A.IsHermitian) :
    (spectralFlip hA).PosSemidef ∧ frobNorm (W - spectralFlip hA) ≤ frobNorm (W - A) := by
  have hflip_psd : (spectralFlip hA).PosSemidef :=
    spectralApply_posSemidef hA (fun x => |x|) (fun _ => abs_nonneg _)
  refine ⟨hflip_psd, ?_⟩
  apply Real.sqrt_le_sqrt
  rw [frobNormSq_sub_expand hW.isHermitian hflip_psd.isHermitian,
    frobNormSq_sub_expand hW.isHermitian hA]
  have htr_sq : Matrix.trace (spectralFlip hA * spectralFlip hA) = Matrix.trace (A * A) := by
    unfold spectralFlip
    conv_rhs => rw [← spectralApply_id hA]
    rw [spectralApply_trace_sq, spectralApply_trace_sq]
    refine Finset.sum_congr rfl fun i _ => by simp [sq_abs]
  have htr_cross : Matrix.trace (W * A) ≤ Matrix.trace (W * spectralFlip hA) := by
    unfold spectralFlip
    conv_lhs => rw [← spectralApply_id hA]
    rw [spectralApply_trace_mul, spectralApply_trace_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_left (le_abs_self _)
      (diag_conj_nonneg_of_psd hW (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i)
  linarith

/-- **Eq. (6) Inverse Frobenius Improvement for Spectrum Flipping `Ŵ_f`**:
Whenever `W` is strictly positive definite (`W.PosDef`) and symmetric `A` is nonsingular
(`IsUnit A`), `Ŵ_f = spectralFlip hA` is also nonsingular AND satisfies Eq. (6):
`‖W⁻¹ - Ŵ_f⁻¹‖_F ≤ ‖W⁻¹ - A⁻¹‖_F`. -/
theorem spectralFlip_inv_frob_le {n : ℕ} {W A : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.PosDef) (hA : A.IsHermitian) (hA_unit : IsUnit A) :
    IsUnit (spectralFlip hA) ∧
      frobNorm (W⁻¹ - (spectralFlip hA)⁻¹) ≤ frobNorm (W⁻¹ - A⁻¹) := by
  have hdet_ne : A.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)
  have heig_ne : ∀ i : Fin n, hA.eigenvalues i ≠ 0 := by
    intro i hi
    have hprod := hA.det_eq_prod_eigenvalues
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])] at hprod
    exact hdet_ne hprod
  have hAinv_eq : A⁻¹ = spectralApply hA (fun x => x⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    conv_lhs => lhs; rw [← spectralApply_id hA]
    rw [spectralApply_mul]
    have hfn : (fun i => id (hA.eigenvalues i) * (hA.eigenvalues i)⁻¹) = fun _ => (1 : ℝ) := by
      ext i; exact mul_inv_cancel₀ (heig_ne i)
    unfold spectralApply
    rw [hfn]
    exact spectralApply_one hA
  have hF_inv_mul : spectralFlip hA * spectralApply hA (fun x => |x|⁻¹) = 1 := by
    unfold spectralFlip
    rw [spectralApply_mul]
    have hfn : (fun i => |hA.eigenvalues i| * |hA.eigenvalues i|⁻¹) = fun _ => (1 : ℝ) := by
      ext i; exact mul_inv_cancel₀ (abs_ne_zero.mpr (heig_ne i))
    unfold spectralApply
    rw [hfn]
    exact spectralApply_one hA
  have hF_unit : IsUnit (spectralFlip hA) :=
    Matrix.isUnit_iff_isUnit_det _ |>.mpr <|
      isUnit_iff_ne_zero.mpr fun h0 => by
        have := congrArg Matrix.det hF_inv_mul
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
        norm_num at this
  have hFinv_eq : (spectralFlip hA)⁻¹ = spectralApply hA (fun x => |x|⁻¹) :=
    Matrix.inv_eq_right_inv hF_inv_mul
  have hWinv_psd : W⁻¹.PosSemidef := hW.inv.posSemidef
  refine ⟨hF_unit, ?_⟩
  apply Real.sqrt_le_sqrt
  rw [hFinv_eq, hAinv_eq,
    frobNormSq_sub_expand hWinv_psd.isHermitian (spectralApply_hermitian hA _),
    frobNormSq_sub_expand hWinv_psd.isHermitian (spectralApply_hermitian hA _)]
  have htr_sq :
      Matrix.trace (spectralApply hA (fun x => |x|⁻¹) * spectralApply hA (fun x => |x|⁻¹)) =
      Matrix.trace (spectralApply hA (fun x => x⁻¹) * spectralApply hA (fun x => x⁻¹)) := by
    rw [spectralApply_trace_sq, spectralApply_trace_sq]
    refine Finset.sum_congr rfl fun i _ => by simp [inv_pow, sq_abs]
  have htr_cross :
      Matrix.trace (W⁻¹ * spectralApply hA (fun x => x⁻¹)) ≤
      Matrix.trace (W⁻¹ * spectralApply hA (fun x => |x|⁻¹)) := by
    rw [spectralApply_trace_mul, spectralApply_trace_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hinv_le : (hA.eigenvalues i)⁻¹ ≤ |hA.eigenvalues i|⁻¹ := by
      by_cases hpos : 0 < hA.eigenvalues i
      · rw [abs_of_pos hpos]
      · push Not at hpos
        have hneg : hA.eigenvalues i < 0 := lt_of_le_of_ne hpos (heig_ne i)
        have h1 : (hA.eigenvalues i)⁻¹ < 0 := inv_lt_zero.mpr hneg
        have h2 : 0 < |hA.eigenvalues i|⁻¹ := inv_pos.mpr (abs_pos.mpr (heig_ne i))
        linarith
    exact mul_le_mul_of_nonneg_left hinv_le
      (diag_conj_nonneg_of_psd hWinv_psd (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) i)
  linarith

/-! ## Section 3: Confirmed Erratum `e003` (Refutation of Lemma 9 & Lemma 1 for `Ŵ_s`) -/

private theorem spectralShift_eq_spectralApply {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    spectralShift hn hA = spectralApply hA (fun x => x + spectralShiftAmount hn hA) := by
  unfold spectralShift
  conv_lhs => lhs; rw [← spectralApply_id hA]
  conv_lhs => rhs; rhs; rw [← spectralApply_one hA]
  unfold spectralApply
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.diagonal]

/-- Spectrum shifting `Ŵ_s = A + |min(λ_min(A), 0)| I` is indeed PSD. -/
theorem spectralShift_posSemidef {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (spectralShift hn hA).PosSemidef := by
  rw [spectralShift_eq_spectralApply hn hA]
  refine spectralApply_posSemidef hA _ fun i => ?_
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hle : Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues ≤ hA.eigenvalues i :=
    Finset.inf'_le hA.eigenvalues (Finset.mem_univ i)
  have hs : -(Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues) ≤ spectralShiftAmount hn hA :=
    le_max_left _ _
  linarith

/-- **Confirmed Erratum `e003` (Refutation of Lemma 9 Eq. (68) & Lemma 1 Eq. (7) for `Ŵ_s`)**:
1. For **every** `n ≥ 1` and **every** pair of real symmetric matrices `W, A` with
   `Tr(W) = Tr(A)` (in particular `Tr(W) = Tr(A) = n` as assumed in Lemma 9), shifting `A` by any
   `s > 0` satisfies the exact identity `‖W - (A + s I)‖_F² = ‖W - A‖_F² + n s²`, hence
   **`‖W - A‖_F < ‖W - (A + s I)‖_F`** — the exact opposite of Eq. (68) and Lemma 1 Eq. (7)
   (matching the opposite sign inadvertently proved by the paper's own Eq. (71)!).
2. Explicit `2 × 2` witness: `W = I₂`, `A = [[1, 3/2], [3/2, 1]]` (`Tr(W) = Tr(A) = 2`,
   eigenvalues `5/2` and `-1/2 < 0`), `A_s = A + (1/2) I₂` (PSD) satisfies
   `‖W - A‖_F² = 9/2 < 5 = ‖W - A_s‖_F²`. -/
theorem erratum_lemma9_spectralShift_strictly_worse :
    (∀ {n : ℕ}, 1 ≤ n → ∀ {W A : Matrix (Fin n) (Fin n) ℝ},
      W.IsHermitian → A.IsHermitian → Matrix.trace W = Matrix.trace A →
      ∀ {s : ℝ}, 0 < s →
      frobNormSq (W - (A + s • (1 : Matrix (Fin n) (Fin n) ℝ))) =
        frobNormSq (W - A) + (n : ℝ) * s ^ 2 ∧
      frobNorm (W - A) < frobNorm (W - (A + s • (1 : Matrix (Fin n) (Fin n) ℝ)))) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := 1
     let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, (3 / 2 : ℝ)], ![(3 / 2 : ℝ), 1]]
     let As : Matrix (Fin 2) (Fin 2) ℝ := A + (1 / 2 : ℝ) • 1
     W.PosSemidef ∧ A.IsHermitian ∧ As.PosSemidef ∧
     Matrix.trace W = 2 ∧ Matrix.trace A = 2 ∧
     frobNormSq (W - A) = 9 / 2 ∧ frobNormSq (W - As) = 5 ∧
     frobNorm (W - A) < frobNorm (W - As)) := by
  refine ⟨?_, ?_⟩
  · intro n hn W A hW hA htr s hs
    have hAs_herm : (A + s • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, star_trivial, hA.eq]
    have hsub_eq : W - (A + s • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (W - A) - s • (1 : Matrix (Fin n) (Fin n) ℝ) := by abel
    have hident :
        frobNormSq (W - (A + s • (1 : Matrix (Fin n) (Fin n) ℝ))) =
          frobNormSq (W - A) + (n : ℝ) * s ^ 2 := by
      rw [frobNormSq_eq_trace_sq_of_herm (hW.sub hAs_herm),
        frobNormSq_eq_trace_sq_of_herm (hW.sub hA), hsub_eq]
      let D : Matrix (Fin n) (Fin n) ℝ := W - A
      have hD_tr : Matrix.trace D = 0 := by simp [D, Matrix.trace_sub, htr]
      have hmul : (D - s • (1 : Matrix (Fin n) (Fin n) ℝ)) *
          (D - s • (1 : Matrix (Fin n) (Fin n) ℝ)) =
          D * D - s • D - s • D + (s * s) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul]
        abel
      rw [show W - A - s • (1 : Matrix (Fin n) (Fin n) ℝ) = D - s • 1 from rfl, hmul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_smul, Matrix.trace_smul,
        hD_tr, Matrix.trace_one, Fintype.card_fin]
      simp [D, smul_eq_mul, sq]
      ring
    refine ⟨hident, ?_⟩
    apply Real.sqrt_lt_sqrt (frobNormSq_nonneg _)
    rw [hident]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : 0 < (n : ℝ) * s ^ 2 := mul_pos hn_pos (sq_pos_of_pos hs)
    linarith
  · intro W A As
    have hW_psd : W.PosSemidef := Matrix.PosSemidef.one
    have hA_val : A 0 0 = 1 ∧ A 0 1 = 3 / 2 ∧ A 1 0 = 3 / 2 ∧ A 1 1 = 1 := ⟨rfl, rfl, rfl, rfl⟩
    have hW_val : W 0 0 = 1 ∧ W 0 1 = 0 ∧ W 1 0 = 0 ∧ W 1 1 = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [W]
    have hAs_val : As 0 0 = 3 / 2 ∧ As 0 1 = 3 / 2 ∧ As 1 0 = 3 / 2 ∧ As 1 1 = 3 / 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · change A 0 0 + (1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 3 / 2
        rw [hA_val.1]; simp; norm_num
      · change A 0 1 + (1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 3 / 2
        rw [hA_val.2.1]; simp
      · change A 1 0 + (1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 3 / 2
        rw [hA_val.2.2.1]; simp
      · change A 1 1 + (1 / 2 : ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 3 / 2
        rw [hA_val.2.2.2]; simp; norm_num
    have hA_herm : A.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hA_val]
    have hAs_herm : As.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hAs_val]
    have hAs_psd : As.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hAs_herm, fun v => ?_⟩
      have hcalc : dotProduct (star v) (As *ᵥ v) = (3 / 2 : ℝ) * (v 0 + v 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, hAs_val]
        ring
      rw [hcalc]; positivity
    have htrW : Matrix.trace W = 2 := by simp [W, Matrix.trace]
    have htrA : Matrix.trace A = 2 := by
      rw [Matrix.trace, Fin.sum_univ_two]
      change A 0 0 + A 1 1 = 2
      rw [hA_val.1, hA_val.2.2.2]; norm_num
    have hf1 : frobNormSq (W - A) = 9 / 2 := by
      simp only [frobNormSq, Fin.sum_univ_two, Matrix.sub_apply, hW_val, hA_val]
      norm_num
    have hf2 : frobNormSq (W - As) = 5 := by
      simp only [frobNormSq, Fin.sum_univ_two, Matrix.sub_apply, hW_val, hAs_val]
      norm_num
    refine ⟨hW_psd, hA_herm, hAs_psd, htrW, htrA, hf1, hf2, ?_⟩
    unfold frobNorm
    rw [hf1, hf2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ## Section 4: Geometry vs. Inverse-Error Separation (Eq. (6) vs. Eq. (7)) -/

/-- **Geometry vs. Inverse-Error Separation (§3 Eqs. (6)–(7))**:
1. Whenever a real symmetric matrix `A` (`n ≥ 1`) has a negative eigenvalue `hA.eigenvalues i₀ < 0`,
   BOTH `spectralClip hA` AND `spectralShift hA` are **singular** (`¬ IsUnit`), so Eq. (6)'s
   inverse error `‖Ŵ_◇⁻¹ - W⁻¹‖_F` does not even exist for clipping or shifting.
2. Even among strictly positive-definite (invertible) matrices, Frobenius closeness
   `‖W - P‖_F < ‖W - A‖_F` does NOT imply inverse Frobenius closeness
   `‖W⁻¹ - P⁻¹‖_F ≤ ‖W⁻¹ - A⁻¹‖_F`: for `W = diag(1, 1/10)`, `A = diag(1, 1/2)`,
   `P = diag(1, 1/100)`, `‖W - P‖_F < ‖W - A‖_F` (`9/100 < 40/100`) while
   `‖W⁻¹ - A⁻¹‖_F < ‖W⁻¹ - P⁻¹‖_F` (`8 < 90`). -/
theorem geometry_vs_inverse_separation :
    (∀ {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
      (i₀ : Fin n), hA.eigenvalues i₀ < 0 →
      ¬ IsUnit (spectralClip hA) ∧ ¬ IsUnit (spectralShift hn hA)) ∧
    (let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 10 : ℝ)]
     let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
     let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 100 : ℝ)]
     W.PosDef ∧ A.PosDef ∧ P.PosDef ∧
     frobNorm (W - P) < frobNorm (W - A) ∧
     frobNorm (W⁻¹ - A⁻¹) < frobNorm (W⁻¹ - P⁻¹)) := by
  refine ⟨?_, ?_⟩
  · intro n hn A hA i₀ hi₀
    have hdet_apply : ∀ φ : ℝ → ℝ, (spectralApply hA φ).det = ∏ i : Fin n, φ (hA.eigenvalues i) := by
      intro φ
      unfold spectralApply
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul]
      have hU : (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
          star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
      rw [hU, Matrix.det_one, one_mul, Matrix.det_diagonal]
    have hclip_sing : ¬ IsUnit (spectralClip hA) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
      unfold spectralClip
      rw [hdet_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (max_eq_right hi₀.le)
    have hshift_sing : ¬ IsUnit (spectralShift hn hA) := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
      have hmin_neg : Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues < 0 :=
        lt_of_le_of_lt (Finset.inf'_le hA.eigenvalues (Finset.mem_univ i₀)) hi₀
      have hshift_eq := spectralShift_eq_spectralApply hn hA
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hshift_eq, hdet_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      unfold spectralShiftAmount
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ -Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues),
        hj]
      ring
    exact ⟨hclip_sing, hshift_sing⟩
  · intro W A P
    have hW_pd : W.PosDef := Matrix.PosDef.diagonal (fun i => by fin_cases i <;> norm_num)
    have hA_pd : A.PosDef := Matrix.PosDef.diagonal (fun i => by fin_cases i <;> norm_num)
    have hP_pd : P.PosDef := Matrix.PosDef.diagonal (fun i => by fin_cases i <;> norm_num)
    have hWinv : W⁻¹ = Matrix.diagonal ![1, (10 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [W]
    have hAinv : A⁻¹ = Matrix.diagonal ![1, (2 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hPinv : P⁻¹ = Matrix.diagonal ![1, (100 : ℝ)] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [P]
    refine ⟨hW_pd, hA_pd, hP_pd, ?_, ?_⟩
    · apply Real.sqrt_lt_sqrt (frobNormSq_nonneg _)
      simp [frobNormSq, Fin.sum_univ_two, W, A, P]; norm_num
    · apply Real.sqrt_lt_sqrt (frobNormSq_nonneg _)
      rw [hWinv, hAinv, hPinv]
      simp [frobNormSq, Fin.sum_univ_two]; norm_num

end

end QatlibQuantumMachineLearning.Papers.NisqQKernel21
