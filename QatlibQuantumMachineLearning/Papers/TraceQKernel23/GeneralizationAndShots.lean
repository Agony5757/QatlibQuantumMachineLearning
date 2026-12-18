module

public import QatlibQuantumMachineLearning.Papers.TraceQKernel23.GroupedSupport
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rademacher Generalization Bounds, Erratum `e002`, and Classical-Shadow Shot/Circuit Scaling (`TraceQKernel23`)

Formalizes the statistical and implementation results of Beng Yee Gan, Daniel Leykam, and
Supanut Thanasilp, *A Unified Framework for Trace-induced Quantum Kernels* (`arXiv:2311.13552v1`):

* **Section III.C, Eqs. (31)–(33), Theorem 1 & Appendix B.4 (Eqs. (B25)–(B27))**:
  - From-first-principles 4th-moment Rademacher quadratic-form bound `E_σ[(σᵀ K σ)²] ≤ 3 (Tr K)²`
    for every real symmetric PSD Gram matrix `K`,
  - Exact Cauchy–Schwarz variational bound for the `ℓ_2`-constrained MKL hypothesis class
    `H_p^2(Λ)` (Eq. (B25)),
  - First-principles proof of Eqs. (31)–(32) and Eq. (B26) with exact constant `η_0 = 23/22`
    (`3^{1/4} < √(2 η_0)` since `363 < 529`), explicit `√Λ` factor, and `O(p^{1/4} / √N)` scaling,
  - `C`-margin loss `Φ_C` (Eqs. (14)–(15)) boundedness, 0-1 dominance, and `(1/C)`-Lipschitzness,
  - Repaired Theorem 1 (Eq. (33)) with explicit `√Λ` and `δ ∈ (0, 1]`, plus asymptotic convergence
    to 0 as `N → ∞`,
  - **Erratum `e002`** counterexample: literal Eq. (29) omits a norm constraint `‖α̃‖₂² ≤ Λ`
    (yielding unbounded Rademacher complexity), Eq. (B26)/(B27) drops `√Λ` from Eq. (B25) (refuted
    at `Λ = 4, p = 1, N = 1, R = 1`), and Theorem 1 allows `δ = 0 ∈ [0, 1]`.
* **Section IV.B & Fig. 3 (Measurement Shot Scaling & Circuit Comparison)**:
  - Concrete `LayeredCircuit n` model comparing the GFQK pairwise inversion circuit `U(x')† U(x)`
    (depth `2 D`, `N(N-1)/2` pairwise circuits, `N` training-data circuits at test time) against
    the `H`-body LPQK randomized Pauli classical-shadow circuit `U_b U(x)` (depth `D + 1`,
    strictly shallower for `D ≥ 2`, separable per-input evaluation),
  - Exact single-qubit Clifford basis-change unitaries mapping `Z` to `X, Y, Z`,
  - Exact unbiasedness `E_{b,z}[shadowEst a b z] = Tr(P_a ρ)` and exact second moment
    `E_{b,z}[(shadowEst a b z)²] = 3^H` for every weight-`H` Pauli word `a`,
  - Finite-shot Chebyshev + median-of-means Chernoff/Hoeffding analysis yielding `O(N 3^H log(N |P_H|/δ)/ε²)`
    shots for `H`-body LPQK vs `O(N²/ε²)` for GFQK, exact crossover `N > 3^H log(|P_H|)`
    (`|P_H| = binom(n, H) 3^H`), and asymptotic shot ratio `→ 0` as `N → ∞`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)

namespace QatlibQuantumMachineLearning.Papers.TraceQKernel23

noncomputable section

/-! ## Section 1: Rademacher Fourth-Moment Bound & `ℓ_2`-MKL Complexity (Eqs. (31)–(32), (B25)–(B26)) -/

/-- Exact constant `η_0 = 23 / 22` from Cortes–Mohri–Rostamizadeh (Eqs. (31)–(33), Eq. (B26)). -/
def mklEta0 : ℝ := 23 / 22

/-- Rademacher sign `σ ∈ {±1}` encoded by `Bool`. -/
def rademacherSign (b : Bool) : ℝ := if b then 1 else -1

/-- Rademacher sign vector in `ℝ^N`. -/
def rademacherVec {N : ℕ} (σ : Fin N → Bool) : Fin N → ℝ :=
  fun i => rademacherSign (σ i)

/-- Uniform Rademacher expectation `E_σ[f(σ)] = 2^{-N} ∑_{σ ∈ {±1}^N} f(σ)`. -/
def rademacherExpectation {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ σ : Fin N → Bool, f σ

private lemma rademacherSign_sq (b : Bool) : (rademacherSign b) ^ 2 = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma rademacherSign_mul_self (b : Bool) : rademacherSign b * rademacherSign b = 1 := by
  cases b <;> norm_num [rademacherSign]

private lemma rademacherSign_not (b : Bool) : rademacherSign (!b) = -rademacherSign b := by
  cases b <;> norm_num [rademacherSign]

private lemma card_rademacher (N : ℕ) : (Fintype.card (Fin N → Bool) : ℝ) = (2 : ℝ) ^ N := by
  simp

private lemma rademacherExpectation_const {N : ℕ} (c : ℝ) :
    rademacherExpectation (N := N) (fun _ => c) = c := by
  unfold rademacherExpectation
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_rademacher]
  have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [hne]

private lemma rademacherExpectation_add {N : ℕ} (f g : (Fin N → Bool) → ℝ) :
    rademacherExpectation (fun σ => f σ + g σ) =
      rademacherExpectation f + rademacherExpectation g := by
  unfold rademacherExpectation
  rw [Finset.sum_add_distrib, mul_add]

private lemma rademacherExpectation_const_mul {N : ℕ} (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    rademacherExpectation (fun σ => c * f σ) = c * rademacherExpectation f := by
  unfold rademacherExpectation
  rw [← Finset.mul_sum]
  ring

private lemma rademacherExpectation_sum {N : ℕ} {κ : Type*} (s : Finset κ)
    (f : κ → (Fin N → Bool) → ℝ) :
    rademacherExpectation (fun σ => ∑ k ∈ s, f k σ) = ∑ k ∈ s, rademacherExpectation (f k) := by
  unfold rademacherExpectation
  rw [Finset.sum_comm, Finset.mul_sum]

private lemma rademacherExpectation_nonneg {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) : 0 ≤ rademacherExpectation f := by
  unfold rademacherExpectation
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun σ _ => hf σ)

private lemma rademacherExpectation_mono {N : ℕ} {f g : (Fin N → Bool) → ℝ}
    (h : ∀ σ, f σ ≤ g σ) : rademacherExpectation f ≤ rademacherExpectation g := by
  unfold rademacherExpectation
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h σ) (by positivity)

private lemma rademacherExpectation_neg_of_flip {N : ℕ} (i : Fin N) (f : (Fin N → Bool) → ℝ)
    (hflip : ∀ σ : Fin N → Bool, f (Function.update σ i (!σ i)) = -f σ) :
    rademacherExpectation f = 0 := by
  unfold rademacherExpectation
  let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
    { toFun := fun σ => Function.update σ i (!σ i)
      invFun := fun σ => Function.update σ i (!σ i)
      left_inv := fun σ => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun σ => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  have hsum : ∑ σ : Fin N → Bool, f σ = ∑ σ : Fin N → Bool, f (e σ) :=
    (Equiv.sum_comp e f).symm
  have hneg : ∑ σ : Fin N → Bool, f (e σ) = -(∑ σ : Fin N → Bool, f σ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => hflip σ
  have hz : ∑ σ : Fin N → Bool, f σ = 0 := by linarith
  rw [hz, mul_zero]

private lemma rademacherExpectation_pair_zero {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    rademacherExpectation (fun σ : Fin N → Bool => rademacherSign (σ i) * rademacherSign (σ j)) = 0 := by
  refine rademacherExpectation_neg_of_flip i _ fun σ => ?_
  simp only [Function.update_self, Function.update_of_ne hij.symm, rademacherSign_not, neg_mul]

private lemma rademacherExpectation_quad {N : ℕ} {i j k l : Fin N} (hij : i ≠ j) (hkl : k ≠ l) :
    rademacherExpectation (fun σ : Fin N → Bool =>
      rademacherSign (σ i) * rademacherSign (σ j) * rademacherSign (σ k) * rademacherSign (σ l)) =
      if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then 1 else 0 := by
  by_cases hmatch : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
  · simp only [hmatch, ite_true]
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hpt : ∀ σ : Fin N → Bool,
          rademacherSign (σ k) * rademacherSign (σ l) * rademacherSign (σ k) * rademacherSign (σ l) = 1 := by
        intro σ
        calc
          _ = (rademacherSign (σ k) * rademacherSign (σ k)) *
              (rademacherSign (σ l) * rademacherSign (σ l)) := by ring
          _ = 1 := by rw [rademacherSign_mul_self, rademacherSign_mul_self, mul_one]
      simp_rw [hpt]
      exact rademacherExpectation_const 1
    · have hpt : ∀ σ : Fin N → Bool,
          rademacherSign (σ l) * rademacherSign (σ k) * rademacherSign (σ k) * rademacherSign (σ l) = 1 := by
        intro σ
        calc
          _ = (rademacherSign (σ k) * rademacherSign (σ k)) *
              (rademacherSign (σ l) * rademacherSign (σ l)) := by ring
          _ = 1 := by rw [rademacherSign_mul_self, rademacherSign_mul_self, mul_one]
      simp_rw [hpt]
      exact rademacherExpectation_const 1
  · simp only [hmatch, ite_false]
    by_cases hki : k = i
    · have hlj : l ≠ j := fun h => hmatch (Or.inl ⟨hki, h⟩)
      have hli : l ≠ i := fun h => hkl (hki.trans h.symm)
      refine rademacherExpectation_neg_of_flip l _ fun σ => ?_
      simp only [Function.update_self, Function.update_of_ne hli.symm,
        Function.update_of_ne hlj.symm, Function.update_of_ne hkl, rademacherSign_not]
      ring
    · by_cases hkj : k = j
      · have hli : l ≠ i := fun h => hmatch (Or.inr ⟨hkj, h⟩)
        have hlj : l ≠ j := fun h => hkl (hkj.trans h.symm)
        refine rademacherExpectation_neg_of_flip l _ fun σ => ?_
        simp only [Function.update_self, Function.update_of_ne hli.symm,
          Function.update_of_ne hlj.symm, Function.update_of_ne hkl, rademacherSign_not]
        ring
      · refine rademacherExpectation_neg_of_flip k _ fun σ => ?_
        simp only [Function.update_self, Function.update_of_ne (Ne.symm hki),
          Function.update_of_ne (Ne.symm hkj), Function.update_of_ne hkl.symm, rademacherSign_not]
        ring

private lemma psd_two_by_two_minor {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) (i j : Fin N) : (K i j) ^ 2 ≤ K i i * K j j := by
  have hsymm : K j i = K i j := by
    have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) hK.1
    simpa [Matrix.conjTranspose_apply] using this
  have hquad : ∀ a b : ℝ, 0 ≤ a ^ 2 * K i i + 2 * a * b * K i j + b ^ 2 * K j j := by
    intro a b
    let v : Fin N → ℝ := fun r => (if r = i then a else 0) + (if r = j then b else 0)
    have hnn : 0 ≤ star v ⬝ᵥ (K *ᵥ v) := hK.dotProduct_mulVec_nonneg v
    have hexp : star v ⬝ᵥ (K *ᵥ v) = a ^ 2 * K i i + 2 * a * b * K i j + b ^ 2 * K j j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, v]
      have hinner : ∀ r : Fin N, ∑ s : Fin N, K r s * ((if s = i then a else 0) + (if s = j then b else 0)) =
          K r i * a + K r j * b := by
        intro r
        simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [hinner, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsymm]
      ring
    linarith
  by_cases hjj : K j j = 0
  · have hzero : K i j = 0 := by
      by_contra hne
      have h1 := hquad 1 (-(K i i + 1) / (2 * K i j))
      rw [hjj, mul_zero, add_zero] at h1
      have h2 : 2 * (1 : ℝ) * (-(K i i + 1) / (2 * K i j)) * K i j = -(K i i + 1) := by
        field_simp [hne]
      linarith
    rw [hzero, hjj]; norm_num
  · have hjj_nn : 0 ≤ K j j := by
      have h := hquad 0 1
      linarith
    have hjj_pos : 0 < K j j := lt_of_le_of_ne hjj_nn (Ne.symm hjj)
    have h := hquad (K j j) (-K i j)
    have hfac : K j j * (K i i * K j j - (K i j) ^ 2) =
        (K j j) ^ 2 * K i i + 2 * K j j * (-K i j) * K i j + (-K i j) ^ 2 * K j j := by ring
    nlinarith

/-- **Fourth-Moment Rademacher Quadratic-Form Identity & Bound**:
For any real symmetric positive-semidefinite matrix `K : Matrix (Fin N) (Fin N) ℝ`:
1. `E_σ[(σᵀ K σ)²] = (Tr K)² + 2 ∑_{i ≠ j} K_{ij}²` (exact identity),
2. `E_σ[(σᵀ K σ)²] ≤ 3 (Tr K)²` (using `K_{ij}² ≤ K_{ii} K_{jj}` from PSD). -/
theorem rademacher_quadForm_sq_le {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ} (hK : K.PosSemidef) :
    rademacherExpectation (fun σ => (rademacherVec σ ⬝ᵥ (K *ᵥ rademacherVec σ)) ^ 2) =
      (K.trace) ^ 2 + 2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (K i j) ^ 2 ∧
    rademacherExpectation (fun σ => (rademacherVec σ ⬝ᵥ (K *ᵥ rademacherVec σ)) ^ 2) ≤
      3 * (K.trace) ^ 2 := by
  have hsymm : ∀ i j : Fin N, K j i = K i j := fun i j => by
    have := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) hK.1
    simpa [Matrix.conjTranspose_apply] using this
  let off : (Fin N → Bool) → ℝ := fun σ =>
    ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, rademacherSign (σ i) * rademacherSign (σ j) * K i j
  have hsplit : ∀ σ : Fin N → Bool,
      rademacherVec σ ⬝ᵥ (K *ᵥ rademacherVec σ) = K.trace + off σ := by
    intro σ
    simp only [dotProduct, Matrix.mulVec, rademacherVec, Matrix.trace, Matrix.diag, off]
    have hrow : ∀ i : Fin N,
        rademacherSign (σ i) * ∑ j : Fin N, K i j * rademacherSign (σ j) =
          K i i + ∑ j ∈ Finset.univ.erase i, rademacherSign (σ i) * rademacherSign (σ j) * K i j := by
      intro i
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · calc
          rademacherSign (σ i) * (K i i * rademacherSign (σ i))
            = (rademacherSign (σ i) * rademacherSign (σ i)) * K i i := by ring
          _ = K i i := by rw [rademacherSign_mul_self, one_mul]
      · refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hrow, Finset.sum_add_distrib]
  have hE_off : rademacherExpectation off = 0 := by
    simp only [off]
    rw [rademacherExpectation_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [rademacherExpectation_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hpt : (fun σ : Fin N → Bool => rademacherSign (σ i) * rademacherSign (σ j) * K i j) =
        fun σ : Fin N → Bool => K i j * (rademacherSign (σ i) * rademacherSign (σ j)) := by funext σ; ring
    rw [hpt, rademacherExpectation_const_mul, rademacherExpectation_pair_zero hij, mul_zero]
  have hE_off_sq : rademacherExpectation (fun σ => (off σ) ^ 2) =
      2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (K i j) ^ 2 := by
    have hpt : ∀ σ : Fin N → Bool, (off σ) ^ 2 =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k,
          (K i j * K k l) * (rademacherSign (σ i) * rademacherSign (σ j) *
            rademacherSign (σ k) * rademacherSign (σ l)) := by
      intro σ
      simp only [off, sq]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hpt]
    rw [rademacherExpectation_sum]
    have hinner : ∀ i : Fin N,
        rademacherExpectation (fun σ => ∑ j ∈ Finset.univ.erase i, ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k,
          (K i j * K k l) * (rademacherSign (σ i) * rademacherSign (σ j) *
            rademacherSign (σ k) * rademacherSign (σ l))) =
          2 * ∑ j ∈ Finset.univ.erase i, (K i j) ^ 2 := by
      intro i
      rw [rademacherExpectation_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [rademacherExpectation_sum]
      have hk_eval : ∀ k : Fin N,
          rademacherExpectation (fun σ => ∑ l ∈ Finset.univ.erase k,
            (K i j * K k l) * (rademacherSign (σ i) * rademacherSign (σ j) *
              rademacherSign (σ k) * rademacherSign (σ l))) =
            (if k = i then (K i j) ^ 2 else 0) + (if k = j then (K i j) ^ 2 else 0) := by
        intro k
        rw [rademacherExpectation_sum]
        have hl_eval : ∀ l ∈ Finset.univ.erase k,
            rademacherExpectation (fun σ => (K i j * K k l) *
              (rademacherSign (σ i) * rademacherSign (σ j) * rademacherSign (σ k) * rademacherSign (σ l))) =
              if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then (K i j) ^ 2 else 0 := by
          intro l hl
          have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
          rw [rademacherExpectation_const_mul, rademacherExpectation_quad hij hkl]
          by_cases hm : (k = i ∧ l = j) ∨ (k = j ∧ l = i)
          · simp only [hm, ite_true, mul_one]
            rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · ring
            · rw [hsymm]; ring
          · simp [hm]
        rw [Finset.sum_congr rfl hl_eval]
        by_cases hki : k = i
        · subst hki
          have hne : k ≠ j := hij
          simp only [ite_true, hne, ite_false, add_zero, false_and, or_false, true_and]
          rw [Finset.sum_ite_eq']
          simp [Finset.mem_erase, hij.symm]
        · by_cases hkj : k = j
          · subst hkj
            simp only [hki, ite_false, ite_true, zero_add, false_and, false_or, true_and]
            rw [Finset.sum_ite_eq']
            simp [Finset.mem_erase, hij]
          · simp only [hki, hkj, ite_false, false_and, or_self, add_zero]
            exact Finset.sum_const_zero
      rw [Finset.sum_congr rfl fun k _ => hk_eval k, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [Finset.sum_congr rfl fun i _ => hinner i, ← Finset.mul_sum]
  have hid : rademacherExpectation (fun σ => (rademacherVec σ ⬝ᵥ (K *ᵥ rademacherVec σ)) ^ 2) =
      (K.trace) ^ 2 + 2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (K i j) ^ 2 := by
    have hpt : ∀ σ : Fin N → Bool, (rademacherVec σ ⬝ᵥ (K *ᵥ rademacherVec σ)) ^ 2 =
        (K.trace) ^ 2 + 2 * K.trace * off σ + (off σ) ^ 2 := fun σ => by rw [hsplit σ]; ring
    simp_rw [hpt]
    rw [rademacherExpectation_add, rademacherExpectation_add, rademacherExpectation_const,
      show (fun σ => 2 * K.trace * off σ) = fun σ => (2 * K.trace) * off σ from rfl,
      rademacherExpectation_const_mul, hE_off, mul_zero, add_zero, hE_off_sq]
  refine ⟨hid, ?_⟩
  rw [hid]
  have hoff_le : ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (K i j) ^ 2 ≤ (K.trace) ^ 2 := by
    have hdiag_nn : ∀ i : Fin N, 0 ≤ K i i := fun i => by
      have hv := hK.dotProduct_mulVec_nonneg (fun r => if r = i then 1 else 0)
      simpa [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial] using hv
    calc
      ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, (K i j) ^ 2
        ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, K i i * K j j :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => psd_two_by_two_minor hK i j
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, K i i * K j j :=
            Finset.sum_le_sum fun i _ =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
                (fun j _ _ => mul_nonneg (hdiag_nn i) (hdiag_nn j))
      _ = (K.trace) ^ 2 := by
            rw [Matrix.trace, sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl
  linarith

private lemma rademacherExpectation_sqrt_le {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf : ∀ σ, 0 ≤ f σ) :
    rademacherExpectation (fun σ => Real.sqrt (f σ)) ≤ Real.sqrt (rademacherExpectation f) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin N → Bool)))
    (fun _ => (1 : ℝ)) (fun σ => Real.sqrt (f σ))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    card_rademacher] at hcs
  have hsq : ∑ σ : Fin N → Bool, (Real.sqrt (f σ)) ^ 2 = ∑ σ : Fin N → Bool, f σ :=
    Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (hf σ)
  rw [hsq] at hcs
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hsq_exp : (rademacherExpectation (fun σ => Real.sqrt (f σ))) ^ 2 ≤ rademacherExpectation f := by
    unfold rademacherExpectation
    rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (pow_pos h2N 2)]
    calc
      (∑ σ : Fin N → Bool, Real.sqrt (f σ)) ^ 2
        ≤ (2 : ℝ) ^ N * ∑ σ : Fin N → Bool, f σ := hcs
      _ = ((2 : ℝ) ^ N)⁻¹ * (∑ σ : Fin N → Bool, f σ) * ((2 : ℝ) ^ N) ^ 2 := by
            field_simp [h2N.ne']
  have hlhs_nn : 0 ≤ rademacherExpectation (fun σ => Real.sqrt (f σ)) :=
    rademacherExpectation_nonneg fun σ => Real.sqrt_nonneg _
  rw [← Real.sqrt_sq hlhs_nn]
  exact Real.sqrt_le_sqrt hsq_exp

/-- Empirical Rademacher complexity upper functional for the `ℓ_2`-constrained MKL hypothesis class
`H_p^2(Λ)` (Eq. (B25)): `(√Λ / N) * E_σ[(∑_k (σᵀ K_k σ)²)^{1/4}]`. -/
def mklRademacherComplexity {p N : ℕ} (Λ : ℝ) (K : Fin p → Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (Real.sqrt Λ / (N : ℝ)) *
    rademacherExpectation (fun σ =>
      Real.sqrt (Real.sqrt (∑ k : Fin p, (rademacherVec σ ⬝ᵥ (K k *ᵥ rademacherVec σ)) ^ 2)))

/-- **Eq. (B25) Variational Justification**:
For any sample of size `N`, any `p` PSD base Gram matrices `K_k`, any nonnegative `ℓ_2`-normalized
weights `w` (`∑_k w_k² ≤ 1`), and any vector of per-kernel RKHS coefficients `α_k` satisfying
`∑_k w_k * (α_kᵀ K_k α_k) ≤ Λ` (representing `f(x_i) = ∑_k w_k (K_k α_k)_i`, or equivalently
`f = ∑_k √w_k f_k` with `∑_k ‖f_k‖²_{H_k} ≤ Λ`), the sample Rademacher correlation is bounded by
`mklRademacherComplexity Λ K`. -/
theorem mkl_hypothesis_rademacher_le {p N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (K : Fin p → Matrix (Fin N) (Fin N) ℝ) (hK : ∀ k, (K k).PosSemidef)
    (w : Fin p → ℝ) (hw_nn : ∀ k, 0 ≤ w k) (hw_l2 : ∑ k : Fin p, (w k) ^ 2 ≤ 1)
    (fVal : Fin p → Fin N → ℝ)
    (hf_rkhs : ∀ (k : Fin p) (σ : Fin N → Bool),
      (rademacherVec σ ⬝ᵥ fVal k) ^ 2 ≤ (rademacherVec σ ⬝ᵥ (K k *ᵥ rademacherVec σ)) * (fVal k ⬝ᵥ fVal k))
    (hf_norm : ∑ k : Fin p, (fVal k ⬝ᵥ fVal k) ≤ Λ) :
    rademacherExpectation (fun σ =>
      ((N : ℝ)⁻¹) * ∑ i : Fin N, rademacherSign (σ i) * (∑ k : Fin p, Real.sqrt (w k) * fVal k i)) ≤
      mklRademacherComplexity Λ K := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpt : ∀ σ : Fin N → Bool,
      ((N : ℝ)⁻¹) * ∑ i : Fin N, rademacherSign (σ i) * (∑ k : Fin p, Real.sqrt (w k) * fVal k i) ≤
        (Real.sqrt Λ / (N : ℝ)) *
          Real.sqrt (Real.sqrt (∑ k : Fin p, (rademacherVec σ ⬝ᵥ (K k *ᵥ rademacherVec σ)) ^ 2)) := by
    intro σ
    let qk : Fin p → ℝ := fun k => rademacherVec σ ⬝ᵥ (K k *ᵥ rademacherVec σ)
    have hqk_nn : ∀ k, 0 ≤ qk k := fun k => by
      simpa [qk, star_trivial] using (hK k).dotProduct_mulVec_nonneg (rademacherVec σ)
    have hsum_eq : ∑ i : Fin N, rademacherSign (σ i) * (∑ k : Fin p, Real.sqrt (w k) * fVal k i) =
        ∑ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [dotProduct, rademacherVec, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hmain : ∑ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k) ≤
        Real.sqrt Λ * Real.sqrt (Real.sqrt (∑ k : Fin p, (qk k) ^ 2)) := by
      by_cases hneg : ∑ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k) ≤ 0
      · exact hneg.trans (by positivity)
      · push Not at hneg
        have hstep1 : (∑ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k)) ^ 2 ≤
            (∑ k : Fin p, w k * qk k) * Λ := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun k : Fin p => Real.sqrt (w k) * Real.sqrt (qk k))
            (fun k : Fin p => Real.sqrt (fVal k ⬝ᵥ fVal k))
          have hterm : ∀ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k) ≤
              (Real.sqrt (w k) * Real.sqrt (qk k)) * Real.sqrt (fVal k ⬝ᵥ fVal k) := by
            intro k
            have hdot_le : rademacherVec σ ⬝ᵥ fVal k ≤
                Real.sqrt (qk k) * Real.sqrt (fVal k ⬝ᵥ fVal k) := by
              have h1 : (rademacherVec σ ⬝ᵥ fVal k) ^ 2 ≤ qk k * (fVal k ⬝ᵥ fVal k) := hf_rkhs k σ
              have h2 : Real.sqrt ((rademacherVec σ ⬝ᵥ fVal k) ^ 2) ≤
                  Real.sqrt (qk k * (fVal k ⬝ᵥ fVal k)) := Real.sqrt_le_sqrt h1
              rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hqk_nn k)] at h2
              exact (le_abs_self _).trans h2
            exact (mul_le_mul_of_nonneg_left hdot_le (Real.sqrt_nonneg (w k))).trans_eq (by ring)
          have hle_sum : ∑ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k) ≤
              ∑ k : Fin p, (Real.sqrt (w k) * Real.sqrt (qk k)) * Real.sqrt (fVal k ⬝ᵥ fVal k) :=
            Finset.sum_le_sum fun k _ => hterm k
          have hsqA : ∑ k : Fin p, (Real.sqrt (w k) * Real.sqrt (qk k)) ^ 2 = ∑ k : Fin p, w k * qk k :=
            Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hw_nn k), Real.sq_sqrt (hqk_nn k)]
          have hsqB : ∑ k : Fin p, (Real.sqrt (fVal k ⬝ᵥ fVal k)) ^ 2 = ∑ k : Fin p, (fVal k ⬝ᵥ fVal k) :=
            Finset.sum_congr rfl fun k _ => Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
          rw [hsqA, hsqB] at hcs
          have hwq_nn : 0 ≤ ∑ k : Fin p, w k * qk k :=
            Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn k) (hqk_nn k)
          have hsq_pos : (∑ k : Fin p, (Real.sqrt (w k) * Real.sqrt (qk k)) * Real.sqrt (fVal k ⬝ᵥ fVal k)) ^ 2 ≤
              (∑ k : Fin p, w k * qk k) * Λ :=
            hcs.trans (mul_le_mul_of_nonneg_left hf_norm hwq_nn)
          exact (pow_le_pow_left₀ hneg.le hle_sum 2).trans hsq_pos
        have hstep2 : ∑ k : Fin p, w k * qk k ≤ Real.sqrt (∑ k : Fin p, (qk k) ^ 2) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w qk
          have hle : (∑ k : Fin p, w k * qk k) ^ 2 ≤ ∑ k : Fin p, (qk k) ^ 2 := by
            have hq2 : 0 ≤ ∑ k : Fin p, (qk k) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
            calc
              (∑ k : Fin p, w k * qk k) ^ 2 ≤ (∑ k : Fin p, (w k) ^ 2) * (∑ k : Fin p, (qk k) ^ 2) := hcs
              _ ≤ 1 * (∑ k : Fin p, (qk k) ^ 2) := mul_le_mul_of_nonneg_right hw_l2 hq2
              _ = ∑ k : Fin p, (qk k) ^ 2 := one_mul _
          have hwq_nn : 0 ≤ ∑ k : Fin p, w k * qk k :=
            Finset.sum_nonneg fun k _ => mul_nonneg (hw_nn k) (hqk_nn k)
          rw [← Real.sqrt_sq hwq_nn]
          exact Real.sqrt_le_sqrt hle
        have hbd : (∑ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k)) ^ 2 ≤
            Λ * Real.sqrt (∑ k : Fin p, (qk k) ^ 2) :=
          hstep1.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hstep2 hΛ)
        have hrt := Real.sqrt_le_sqrt hbd
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hΛ] at hrt
        exact (le_abs_self _).trans hrt
    rw [hsum_eq, div_eq_mul_inv]
    calc
      (N : ℝ)⁻¹ * ∑ k : Fin p, Real.sqrt (w k) * (rademacherVec σ ⬝ᵥ fVal k)
        ≤ (N : ℝ)⁻¹ * (Real.sqrt Λ * Real.sqrt (Real.sqrt (∑ k : Fin p, (qk k) ^ 2))) :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = Real.sqrt Λ * (N : ℝ)⁻¹ * Real.sqrt (Real.sqrt (∑ k : Fin p, (qk k) ^ 2)) := by ring
  calc
    rademacherExpectation (fun σ =>
      ((N : ℝ)⁻¹) * ∑ i : Fin N, rademacherSign (σ i) * (∑ k : Fin p, Real.sqrt (w k) * fVal k i))
      ≤ rademacherExpectation (fun σ =>
          (Real.sqrt Λ / (N : ℝ)) *
            Real.sqrt (Real.sqrt (∑ k : Fin p, (rademacherVec σ ⬝ᵥ (K k *ᵥ rademacherVec σ)) ^ 2))) :=
          rademacherExpectation_mono hpt
    _ = mklRademacherComplexity Λ K := by
          rw [rademacherExpectation_const_mul]; rfl

/-- **Eqs. (31)–(32) & Eq. (B26) (First-Principles MKL Rademacher Complexity Bound)**:
For `N ≥ 1`, `Λ ≥ 0`, `p` PSD Gram matrices `K_k`, `u_k = Tr(K_k)`, `‖u‖_2 = √(∑_k u_k²)`, and
`η_0 = 23/22`:
1. **Eq. (31) / Eq. (B26)** (with explicit `√Λ`):
   `mklRademacherComplexity Λ K ≤ (√Λ / N) * √(2 η_0 ‖u‖_2)`,
2. **Eq. (32)** (whenever `K_k(x_i, x_i) ≤ R²` for all `k, i` with `R ≥ 0`):
   `mklRademacherComplexity Λ K ≤ √Λ * √(2 η_0 √p R² / N)`. -/
theorem mkl_rademacher_bound {p N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (_hΛ : 0 ≤ Λ)
    (K : Fin p → Matrix (Fin N) (Fin N) ℝ) (hK : ∀ k, (K k).PosSemidef) :
    let uNorm2 : ℝ := Real.sqrt (∑ k : Fin p, ((K k).trace) ^ 2)
    mklRademacherComplexity Λ K ≤
      Real.sqrt Λ * Real.sqrt (2 * mklEta0 * uNorm2) / (N : ℝ) ∧
    (∀ {R : ℝ}, 0 ≤ R → (∀ k i, K k i i ≤ R ^ 2) →
      mklRademacherComplexity Λ K ≤
        Real.sqrt Λ * Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ))) := by
  intro uNorm2
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let S : (Fin N → Bool) → ℝ := fun σ =>
    ∑ k : Fin p, (rademacherVec σ ⬝ᵥ (K k *ᵥ rademacherVec σ)) ^ 2
  have hS_nn : ∀ σ, 0 ≤ S σ := fun σ => Finset.sum_nonneg fun k _ => sq_nonneg _
  have hE_S : rademacherExpectation S ≤ 3 * ∑ k : Fin p, ((K k).trace) ^ 2 := by
    simp only [S]
    rw [rademacherExpectation_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => (rademacher_quadForm_sq_le (hK k)).2
  have hjensen1 : rademacherExpectation (fun σ => Real.sqrt (Real.sqrt (S σ))) ≤
      Real.sqrt (rademacherExpectation (fun σ => Real.sqrt (S σ))) :=
    rademacherExpectation_sqrt_le (fun σ => Real.sqrt_nonneg (S σ))
  have hjensen2 : Real.sqrt (rademacherExpectation (fun σ => Real.sqrt (S σ))) ≤
      Real.sqrt (Real.sqrt (rademacherExpectation S)) :=
    Real.sqrt_le_sqrt (rademacherExpectation_sqrt_le hS_nn)
  have hconst : Real.sqrt (Real.sqrt 3) ≤ Real.sqrt (2 * mklEta0) := by
    have h3 : (3 : ℝ) ≤ (2 * mklEta0) ^ 2 := by unfold mklEta0; norm_num
    have hrt : Real.sqrt 3 ≤ 2 * mklEta0 := by
      rw [← Real.sqrt_sq (by unfold mklEta0; positivity : 0 ≤ 2 * mklEta0)]
      exact Real.sqrt_le_sqrt h3
    exact Real.sqrt_le_sqrt hrt
  have hroot_le : rademacherExpectation (fun σ => Real.sqrt (Real.sqrt (S σ))) ≤
      Real.sqrt (2 * mklEta0 * uNorm2) := by
    have hsum_nn : 0 ≤ ∑ k : Fin p, ((K k).trace) ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
    calc
      rademacherExpectation (fun σ => Real.sqrt (Real.sqrt (S σ)))
        ≤ Real.sqrt (Real.sqrt (rademacherExpectation S)) := hjensen1.trans hjensen2
      _ ≤ Real.sqrt (Real.sqrt (3 * ∑ k : Fin p, ((K k).trace) ^ 2)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hE_S)
      _ = Real.sqrt (Real.sqrt 3) * Real.sqrt uNorm2 := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
              Real.sqrt_mul (Real.sqrt_nonneg 3)]
      _ ≤ Real.sqrt (2 * mklEta0) * Real.sqrt uNorm2 :=
            mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * mklEta0 * uNorm2) := by
            have heta_nn : 0 ≤ 2 * mklEta0 := by unfold mklEta0; positivity
            rw [Real.sqrt_mul heta_nn]
  have hEq31 : mklRademacherComplexity Λ K ≤
      Real.sqrt Λ * Real.sqrt (2 * mklEta0 * uNorm2) / (N : ℝ) := by
    unfold mklRademacherComplexity
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hroot_le (Real.sqrt_nonneg Λ)) hN_pos.le
  refine ⟨hEq31, ?_⟩
  intro R hR hdiag
  have htr_le : ∀ k : Fin p, 0 ≤ (K k).trace ∧ (K k).trace ≤ (N : ℝ) * R ^ 2 := by
    intro k
    have hdiag_nn : ∀ i : Fin N, 0 ≤ K k i i := fun i => by
      have hv := (hK k).dotProduct_mulVec_nonneg (fun r => if r = i then 1 else 0)
      simpa [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial] using hv
    refine ⟨Finset.sum_nonneg fun i _ => hdiag_nn i, ?_⟩
    calc
      (K k).trace = ∑ i : Fin N, K k i i := rfl
      _ ≤ ∑ _i : Fin N, R ^ 2 := Finset.sum_le_sum fun i _ => hdiag k i
      _ = (N : ℝ) * R ^ 2 := by simp
  have hu_le : uNorm2 ≤ Real.sqrt (p : ℝ) * ((N : ℝ) * R ^ 2) := by
    have hsq : ∑ k : Fin p, ((K k).trace) ^ 2 ≤ (p : ℝ) * ((N : ℝ) * R ^ 2) ^ 2 := by
      calc
        ∑ k : Fin p, ((K k).trace) ^ 2
          ≤ ∑ _k : Fin p, ((N : ℝ) * R ^ 2) ^ 2 :=
              Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (htr_le k).1 (htr_le k).2 2
        _ = (p : ℝ) * ((N : ℝ) * R ^ 2) ^ 2 := by simp
    have hnr_nn : 0 ≤ (N : ℝ) * R ^ 2 := by positivity
    calc
      uNorm2 ≤ Real.sqrt ((p : ℝ) * ((N : ℝ) * R ^ 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (p : ℝ) * Real.sqrt (((N : ℝ) * R ^ 2) ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg p) _
      _ = Real.sqrt (p : ℝ) * ((N : ℝ) * R ^ 2) := by rw [Real.sqrt_sq hnr_nn]
  have h1 : Real.sqrt (2 * mklEta0 * uNorm2) / (N : ℝ) ≤
      Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)) := by
    have heta_nn : 0 ≤ 2 * mklEta0 := by unfold mklEta0; positivity
    have hnum : Real.sqrt (2 * mklEta0 * uNorm2) ≤
        Real.sqrt (2 * mklEta0 * (Real.sqrt (p : ℝ) * ((N : ℝ) * R ^ 2))) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hu_le heta_nn)
    have hdiv : Real.sqrt (2 * mklEta0 * (Real.sqrt (p : ℝ) * ((N : ℝ) * R ^ 2))) / (N : ℝ) =
        Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)) := by
      have hN2 : (N : ℝ) = Real.sqrt ((N : ℝ) ^ 2) := (Real.sqrt_sq hN_pos.le).symm
      conv_lhs => arg 2; rw [hN2]
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [hN_pos.ne']
    exact (div_le_div_of_nonneg_right hnum hN_pos.le).trans_eq hdiv
  calc
    mklRademacherComplexity Λ K
      ≤ Real.sqrt Λ * (Real.sqrt (2 * mklEta0 * uNorm2) / (N : ℝ)) := by
          rw [← mul_div_assoc]; exact hEq31
    _ ≤ Real.sqrt Λ * Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg Λ)

/-! ## Section 2: `C`-Margin Loss, Repaired Theorem 1, Asymptotics, and Erratum `e002` -/

/-- The `C`-margin loss `Φ_C(z)` from Section II.3, Eq. (15). -/
def marginLoss (C z : ℝ) : ℝ :=
  if z ≤ 0 then 1 else if z ≤ C then 1 - z / C else 0

/-- **Eq. (15) Properties**: For `C > 0`, `Φ_C` takes values in `[0, 1]`, dominates the 0-1
classification error `1_{z ≤ 0}`, and is `(1 / C)`-Lipschitz. -/
theorem marginLoss_props {C : ℝ} (hC : 0 < C) :
    (∀ z : ℝ, 0 ≤ marginLoss C z ∧ marginLoss C z ≤ 1) ∧
    (∀ z : ℝ, (if z ≤ 0 then (1 : ℝ) else 0) ≤ marginLoss C z) ∧
    (∀ z₁ z₂ : ℝ, |marginLoss C z₁ - marginLoss C z₂| ≤ (1 / C) * |z₁ - z₂|) := by
  have hclip : ∀ z : ℝ, marginLoss C z = 1 - max 0 (min C z) / C := by
    intro z
    unfold marginLoss
    by_cases hz0 : z ≤ 0
    · have hmin : min C z = z := min_eq_right (hz0.trans hC.le)
      have hmax : max 0 (min C z) = 0 := by rw [hmin]; exact max_eq_left hz0
      simp only [hz0, ite_true, hmax, zero_div, sub_zero]
    · push Not at hz0
      by_cases hzC : z ≤ C
      · have hmin : min C z = z := min_eq_right hzC
        have hmax : max 0 (min C z) = z := by rw [hmin]; exact max_eq_right hz0.le
        simp only [not_le.mpr hz0, ite_false, hzC, ite_true, hmax]
      · push Not at hzC
        have hmin : min C z = C := min_eq_left hzC.le
        have hmax : max 0 (min C z) = C := by rw [hmin]; exact max_eq_right hC.le
        simp only [not_le.mpr hz0, not_le.mpr hzC, ite_false, hmax, div_self hC.ne', sub_self]
  refine ⟨?_, ?_, ?_⟩
  · intro z
    rw [hclip z]
    have h0 : 0 ≤ max 0 (min C z) := le_max_left 0 _
    have h1 : max 0 (min C z) ≤ C := max_le hC.le (min_le_left C z)
    have hd0 : 0 ≤ max 0 (min C z) / C := div_nonneg h0 hC.le
    have hd1 : max 0 (min C z) / C ≤ 1 := (div_le_one hC).mpr h1
    constructor <;> linarith
  · intro z
    by_cases hz0 : z ≤ 0
    · simp [marginLoss, hz0]
    · simp only [hz0, ite_false]
      rw [hclip z]
      have h1 : max 0 (min C z) ≤ C := max_le hC.le (min_le_left C z)
      have hd1 : max 0 (min C z) / C ≤ 1 := (div_le_one hC).mpr h1
      linarith
  · intro z₁ z₂
    rw [hclip z₁, hclip z₂]
    have heq : (1 - max 0 (min C z₁) / C) - (1 - max 0 (min C z₂) / C) =
        (1 / C) * (max 0 (min C z₂) - max 0 (min C z₁)) := by ring
    rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hC)]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hC).le
    have hclip_lip : ∀ a b : ℝ, max 0 (min C a) - max 0 (min C b) ≤ |a - b| := by
      intro a b
      rcases le_total a 0 with ha0 | ha0
      · have hma : max 0 (min C a) = 0 := max_eq_left ((min_le_right C a).trans ha0)
        rw [hma]; linarith [le_max_left 0 (min C b), abs_nonneg (a - b)]
      · rcases le_total a C with haC | haC
        · have hma : max 0 (min C a) = a := by rw [min_eq_right haC]; exact max_eq_right ha0
          rw [hma]
          rcases le_total b C with hbC | hbC
          · have hmb : b ≤ max 0 (min C b) := by rw [min_eq_right hbC]; exact le_max_right 0 b
            linarith [le_abs_self (a - b)]
          · have hmb : max 0 (min C b) = C := by rw [min_eq_left hbC]; exact max_eq_right hC.le
            rw [hmb]; linarith [abs_nonneg (a - b)]
        · have hma : max 0 (min C a) = C := by rw [min_eq_left haC]; exact max_eq_right hC.le
          rw [hma]
          rcases le_total b C with hbC | hbC
          · have hmb : b ≤ max 0 (min C b) := by rw [min_eq_right hbC]; exact le_max_right 0 b
            linarith [le_abs_self (a - b)]
          · have hmb : max 0 (min C b) = C := by rw [min_eq_left hbC]; exact max_eq_right hC.le
            rw [hmb]; linarith [abs_nonneg (a - b)]
    rw [abs_le]
    exact ⟨by have h := hclip_lip z₁ z₂; linarith, by have h := hclip_lip z₂ z₁; rw [abs_sub_comm] at h; linarith⟩

/-- **Repaired Theorem 1 (Eq. (33), Eq. (B27), and `O(p^{1/4}/√N)` Asymptotics)**:
For `N ≥ 1`, `p ≥ 1`, `C > 0`, `Λ ≥ 0`, `R ≥ 0`, and `δ ∈ (0, 1]`:
1. Combining the Rademacher–McDiarmid generalization event with `mkl_rademacher_bound` yields the
   repaired margin generalization bound (Eq. (33) with explicit `√Λ`):
   `L_true ≤ L_emp + (2 / C) * √Λ * √(2 η_0 √p R² / N) + 3 √(log(2/δ) / (2 N))`,
2. Exact `O(p^{1/4} / √N)` complexity scaling:
   `(2 / C) * √Λ * √(2 η_0 √p R² / N) = (2 √Λ √(2 η_0) R / C) * (p^{1/4} / √N)`,
3. Asymptotic convergence: for fixed `p, C, Λ, R, δ > 0`, the generalization gap tends to `0`
   as `N → ∞`. -/
theorem theorem1_margin_bound_and_asymptotics {p : ℕ} {C Λ R δ : ℝ}
    (hC : 0 < C) (hΛ : 0 ≤ Λ) (hR : 0 ≤ R) (_hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    (∀ {N : ℕ}, 1 ≤ N → ∀ (K : Fin p → Matrix (Fin N) (Fin N) ℝ),
      (∀ k, (K k).PosSemidef) → (∀ k i, K k i i ≤ R ^ 2) →
      ∀ (Ltrue Lemp : ℝ),
        Ltrue ≤ Lemp + (2 / C) * mklRademacherComplexity Λ K +
          3 * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ))) →
        Ltrue ≤ Lemp + (2 / C) * Real.sqrt Λ *
          Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)) +
          3 * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ)))) ∧
    (∀ {N : ℕ}, 1 ≤ N →
      (2 / C) * Real.sqrt Λ * Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)) =
        (2 * Real.sqrt Λ * Real.sqrt (2 * mklEta0) * R / C) *
          (((p : ℝ) ^ (1 / 4 : ℝ)) / Real.sqrt (N : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
      (2 / C) * Real.sqrt Λ * Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)) +
        3 * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ)))) Filter.atTop (nhds 0) := by
  have heta_nn : 0 ≤ 2 * mklEta0 := by unfold mklEta0; positivity
  refine ⟨?_, ?_, ?_⟩
  · intro N hN K hK hdiag Ltrue Lemp hgen
    have hrad := (mkl_rademacher_bound hN hΛ K hK).2 hR hdiag
    have h2C : 0 ≤ 2 / C := by positivity
    have hmul := mul_le_mul_of_nonneg_left hrad h2C
    linarith
  · intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hp14 : Real.sqrt (Real.sqrt (p : ℝ)) = (p : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hp_nn]
      congr 1; norm_num
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul heta_nn, Real.sqrt_sq hR, hp14]
    ring
  · have ht1 : Filter.Tendsto (fun N : ℕ =>
        2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht1_rt : Filter.Tendsto (fun N : ℕ =>
        (2 / C) * Real.sqrt Λ * Real.sqrt (2 * mklEta0 * Real.sqrt (p : ℝ) * R ^ 2 / (N : ℝ)))
        Filter.atTop (nhds 0) := by
      have h := ((Real.continuous_sqrt.tendsto 0).comp ht1).const_mul ((2 / C) * Real.sqrt Λ)
      simpa [Real.sqrt_zero, mul_zero] using h
    have ht2 : Filter.Tendsto (fun N : ℕ =>
        Real.log (2 / δ) / (2 * (N : ℝ))) Filter.atTop (nhds 0) := by
      have h2N : Filter.Tendsto (fun N : ℕ => (2 : ℝ) * (N : ℝ)) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop h2N
    have ht2_rt : Filter.Tendsto (fun N : ℕ =>
        3 * Real.sqrt (Real.log (2 / δ) / (2 * (N : ℝ)))) Filter.atTop (nhds 0) := by
      have h := ((Real.continuous_sqrt.tendsto 0).comp ht2).const_mul 3
      simpa [Real.sqrt_zero, mul_zero] using h
    simpa [add_zero] using ht1_rt.add ht2_rt

/-- **Erratum `e002` (Theorem 1 / Eq. (29) / Eq. (B26) Counterexamples)**:
1. **Unbounded Eq. (29) class**: Without a norm constraint `‖α̃‖_2² ≤ Λ`, whenever at least one
   active basis feature is nonzero on the sample (`c_k > 0, ψ_k(x_i) ≠ 0`), for every `M : ℝ`
   there exists `α̃` in literal Eq. (29)'s `H_G` whose sample Rademacher average exceeds `M`.
2. **Dropped `√Λ` in Eq. (B26)/(B27)**: For `Λ = 4, p = 1, N = 1, R = 1` with `K_0 = [[1]]`,
   `mklRademacherComplexity 4 K = 2 > √(2 η_0 √1 R² / 1) = √(23/11)`, refuting Eq. (B26)/(B27)
   without the `√Λ` factor. -/
theorem erratum_e002_theorem1_unbounded_and_lambda :
    (∀ {p N : ℕ}, 1 ≤ N → ∀ (c : Fin p → ℝ) (ψ : Fin p → Fin N → ℝ)
      (k0 : Fin p) (i0 : Fin N), 0 < c k0 → ψ k0 i0 ≠ 0 →
      ∀ M : ℝ, ∃ α : Fin p → ℝ,
        M < rademacherExpectation (fun σ =>
          ((N : ℝ)⁻¹) * ∑ i : Fin N, rademacherSign (σ i) *
            (if rademacherSign (σ i0) = 1 then
              ∑ k : Fin p, α k * Real.sqrt (c k) * ψ k i
             else
              ∑ k : Fin p, (-α k) * Real.sqrt (c k) * ψ k i))) ∧
    (let K : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ => Matrix.of fun _ _ => (1 : ℝ)
     (∀ k, (K k).PosSemidef) ∧ (∀ k i, K k i i ≤ (1 : ℝ) ^ 2) ∧
     Real.sqrt (2 * mklEta0 * Real.sqrt (1 : ℝ) * (1 : ℝ) ^ 2 / (1 : ℝ)) <
       mklRademacherComplexity 4 K) := by
  constructor
  · intro p N hN c ψ k0 i0 hc0 hψ0 M
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let v0 : ℝ := Real.sqrt (c k0) * ψ k0 i0
    have hv0_ne : v0 ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr hc0).ne' hψ0
    let a : ℝ := ((max M 0 + 1) * (N : ℝ)) / v0
    refine ⟨fun k => if k = k0 then a else 0, ?_⟩
    have hterm : ∀ σ : Fin N → Bool,
        ((N : ℝ)⁻¹) * ∑ i : Fin N, rademacherSign (σ i) *
          (if rademacherSign (σ i0) = 1 then
            ∑ k : Fin p, (if k = k0 then a else 0) * Real.sqrt (c k) * ψ k i
           else
            ∑ k : Fin p, (-(if k = k0 then a else 0)) * Real.sqrt (c k) * ψ k i) =
          (N : ℝ)⁻¹ * (a * v0) +
            ∑ i ∈ Finset.univ.erase i0,
              ((N : ℝ)⁻¹ * (a * Real.sqrt (c k0) * ψ k0 i)) *
                (rademacherSign (σ i0) * rademacherSign (σ i)) := by
      intro σ
      have hsign : ∀ i : Fin N,
          (if rademacherSign (σ i0) = 1 then
            ∑ k : Fin p, (if k = k0 then a else 0) * Real.sqrt (c k) * ψ k i
           else
            ∑ k : Fin p, (-(if k = k0 then a else 0)) * Real.sqrt (c k) * ψ k i) =
            rademacherSign (σ i0) * (a * Real.sqrt (c k0) * ψ k0 i) := by
        intro i
        cases hσ : σ i0
        · simp only [rademacherSign, Bool.false_eq_true, ite_false]
          have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [hne, Finset.sum_ite_eq']
        · simp [rademacherSign, ite_mul, Finset.sum_ite_eq']
      simp_rw [hsign]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), mul_add, Finset.mul_sum]
      congr 1
      · calc
          (N : ℝ)⁻¹ * (rademacherSign (σ i0) * (rademacherSign (σ i0) * (a * Real.sqrt (c k0) * ψ k0 i0)))
            = (N : ℝ)⁻¹ * ((rademacherSign (σ i0) * rademacherSign (σ i0)) * (a * v0)) := by
                simp only [v0]; ring
          _ = (N : ℝ)⁻¹ * (a * v0) := by rw [rademacherSign_mul_self, one_mul]
      · refine Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hterm]
    rw [rademacherExpectation_add, rademacherExpectation_const, rademacherExpectation_sum]
    have hrest : ∑ i ∈ Finset.univ.erase i0,
        rademacherExpectation (fun σ =>
          ((N : ℝ)⁻¹ * (a * Real.sqrt (c k0) * ψ k0 i)) *
            (rademacherSign (σ i0) * rademacherSign (σ i))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i0 ≠ i := (Finset.mem_erase.mp hi).1.symm
      rw [rademacherExpectation_const_mul, rademacherExpectation_pair_zero hne, mul_zero]
    rw [hrest, add_zero]
    have hval : (N : ℝ)⁻¹ * (a * v0) = max M 0 + 1 := by
      simp only [a]
      field_simp [hN_pos.ne', hv0_ne]
    rw [hval]
    linarith [le_max_left M 0]
  · intro K
    refine ⟨?_, ?_, ?_⟩
    · intro k
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
      · ext i j; simp [K]
      · intro v
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fin.sum_univ_one, K,
          Matrix.of_apply, one_mul]
        exact mul_self_nonneg (v 0)
    · intro k i; simp [K]
    · have hval : mklRademacherComplexity 4 K = 2 := by
        unfold mklRademacherComplexity
        have hpt : ∀ σ : Fin 1 → Bool,
            Real.sqrt (Real.sqrt (∑ k : Fin 1, (rademacherVec σ ⬝ᵥ (K k *ᵥ rademacherVec σ)) ^ 2)) = 1 := by
          intro σ
          simp only [Fin.sum_univ_one, dotProduct, Matrix.mulVec, K, Matrix.of_apply, one_mul,
            rademacherVec, rademacherSign_mul_self, one_pow, Real.sqrt_one]
        simp_rw [hpt]
        rw [rademacherExpectation_const, mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hval]
      have hlt : 2 * mklEta0 * Real.sqrt (1 : ℝ) * (1 : ℝ) ^ 2 / (1 : ℝ) < 2 ^ 2 := by
        unfold mklEta0; norm_num
      conv_rhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by unfold mklEta0; positivity) hlt

/-! ## Section 3: Circuit Depth Comparison (Fig. 3(b) vs Fig. 3(c)) & Pauli Shadow Unbiasedness -/

/-- A layered `n`-qubit quantum circuit represented as a list of unitary layers. -/
structure LayeredCircuit (n : ℕ) where
  layers : List (Matrix (Reg n) (Reg n) ℂ)
  unitary_layers : ∀ U ∈ layers, U ∈ 𝐔[Reg n]

/-- Depth (number of gate layers) of a `LayeredCircuit`. -/
def circuitDepth {n : ℕ} (C : LayeredCircuit n) : ℕ := C.layers.length

/-- Total unitary implemented by a `LayeredCircuit` (applied right-to-left: head is applied last). -/
def circuitUnitary {n : ℕ} (C : LayeredCircuit n) : Matrix (Reg n) (Reg n) ℂ :=
  C.layers.foldr (· * ·) 1

/-- The total matrix of a `LayeredCircuit` is unitary. -/
theorem circuitUnitary_mem {n : ℕ} (C : LayeredCircuit n) : circuitUnitary C ∈ 𝐔[Reg n] := by
  rcases C with ⟨ls, hls⟩
  unfold circuitUnitary
  dsimp only
  induction ls with
  | nil => exact Submonoid.one_mem _
  | cons U rest ih =>
      simp only [List.foldr_cons]
      have hU : U ∈ 𝐔[Reg n] := hls U (List.mem_cons_self ..)
      have hR : rest.foldr (· * ·) 1 ∈ 𝐔[Reg n] := ih (fun V hV => hls V (List.mem_cons_of_mem U hV))
      exact Submonoid.mul_mem _ hU hR

/-- Sequential composition `C₂ ∘ C₁` (`C₁` applied first, then `C₂`). -/
def composeCircuit {n : ℕ} (C₂ C₁ : LayeredCircuit n) : LayeredCircuit n where
  layers := C₂.layers ++ C₁.layers
  unitary_layers := fun U hU => by
    rcases List.mem_append.mp hU with h | h
    · exact C₂.unitary_layers U h
    · exact C₁.unitary_layers U h

/-- Adjoint (inverse) circuit `C†`, reversing layer order and taking conjugate transposes. -/
def daggerCircuit {n : ℕ} (C : LayeredCircuit n) : LayeredCircuit n where
  layers := C.layers.reverse.map Matrix.conjTranspose
  unitary_layers := fun U hU => by
    rcases List.mem_map.mp hU with ⟨V, hV, rfl⟩
    have hVm' := Matrix.mem_unitaryGroup_iff'.mp (C.unitary_layers V (List.mem_reverse.mp hV))
    rw [Matrix.mem_unitaryGroup_iff, ← Matrix.star_eq_conjTranspose, star_star]
    exact hVm'

/-- GFQK pairwise inversion circuit implementing `U(x')† U(x)` (Fig. 3(c)). -/
def gfqkInversionCircuit {n : ℕ} (Cx Cx' : LayeredCircuit n) : LayeredCircuit n :=
  composeCircuit (daggerCircuit Cx') Cx

private lemma foldr_mul_append {α : Type*} [Monoid α] (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (· * ·) 1 = l₁.foldr (· * ·) 1 * l₂.foldr (· * ·) 1 := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp [ih, mul_assoc]

private lemma foldr_mul_reverse_conjTranspose {n : ℕ} (ls : List (Matrix (Reg n) (Reg n) ℂ)) :
    (ls.reverse.map Matrix.conjTranspose).foldr (· * ·) 1 = (ls.foldr (· * ·) 1)ᴴ := by
  induction ls with
  | nil => simp
  | cons U rest ih =>
      simp only [List.reverse_cons, List.map_append, List.map_singleton, foldr_mul_append,
        List.foldr_cons, List.foldr_nil, mul_one, Matrix.conjTranspose_mul, ih]

/-- Computational-basis `|0^n⟩` ket on `Reg n`. -/
def zeroKet (n : ℕ) : Ket (Reg n) where
  vec := fun b => if b = (fun _ => false) then 1 else 0
  normalized' := by
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Pure ket `U |0^n⟩` prepared by a layered circuit `C`. -/
def circuitPreparedKet {n : ℕ} (C : LayeredCircuit n) : Ket (Reg n) where
  vec := circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)
  normalized' := by
    have hU : (circuitUnitary C)ᴴ * circuitUnitary C = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (circuitUnitary_mem C)
    have hsum : (∑ x : Reg n, Complex.normSq ((circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x) : ℂ) = 1 := by
      have h1 : ∀ x : Reg n,
          (Complex.normSq ((circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x) : ℂ) =
            star ((circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x) *
              (circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x := fun x => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp_rw [h1]
      have hdot : ∑ x : Reg n, star ((circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x) *
            (circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x =
          star (zeroKet n : Reg n → ℂ) ⬝ᵥ (((circuitUnitary C)ᴴ * circuitUnitary C) *ᵥ (zeroKet n : Reg n → ℂ)) := by
        rw [← Matrix.mulVec_mulVec]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply]
        calc
          ∑ x : Reg n, star (∑ i : Reg n, circuitUnitary C x i * (zeroKet n : Reg n → ℂ) i) *
              (∑ j : Reg n, circuitUnitary C x j * (zeroKet n : Reg n → ℂ) j)
            = ∑ i : Reg n, star ((zeroKet n : Reg n → ℂ) i) *
                ∑ x : Reg n, star (circuitUnitary C x i) *
                  (∑ j : Reg n, circuitUnitary C x j * (zeroKet n : Reg n → ℂ) j) := by
                simp_rw [star_sum, star_mul, Finset.sum_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun x _ => by ring
          _ = _ := rfl
      rw [hdot, hU, Matrix.one_mulVec]
      have hnorm0 : ∑ x : Reg n, star ((zeroKet n : Reg n → ℂ) x) * (zeroKet n : Reg n → ℂ) x = 1 := by
        rw [Finset.sum_eq_single (fun _ : Fin n => false)]
        · change star (if (fun _ : Fin n => false) = (fun _ => false) then (1 : ℂ) else 0) *
              (if (fun _ : Fin n => false) = (fun _ => false) then (1 : ℂ) else 0) = 1
          simp
        · intro b _ hb
          change star (if b = (fun _ => false) then (1 : ℂ) else 0) *
              (if b = (fun _ => false) then (1 : ℂ) else 0) = 0
          simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hnorm0
    have hsumR : ∑ x : Reg n, Complex.normSq ((circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x) = 1 := by
      have hcast : ((∑ x : Reg n, Complex.normSq ((circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) x) : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        exact hsum
      exact_mod_cast hcast
    simpa [Complex.normSq_eq_norm_sq] using hsumR

/-- Pure encoded density matrix `ρ(x) = U(x) |0^n⟩⟨0^n| U(x)†` prepared by circuit `C`. -/
def circuitPreparedState {n : ℕ} (C : LayeredCircuit n) : MState (Reg n) :=
  MState.pure (circuitPreparedKet C)

/-- Single-qubit Clifford basis-change gate mapping the computational `Z` basis to `X` (`c = 0`),
`Y` (`c = 1`), or `Z` (`c = 2`), used for randomized Pauli classical shadows (Fig. 3(b)). -/
def cliffordBasisGate (c : Fin 3) : Matrix Bool Bool ℂ :=
  match c with
  | ⟨0, _⟩ => (1 / (Real.sqrt 2 : ℂ)) • Matrix.of fun a b =>
      if a = false then 1 else if b = false then 1 else -1
  | ⟨1, _⟩ => (1 / (Real.sqrt 2 : ℂ)) • Matrix.of fun a b =>
      if a = false then (if b = false then 1 else -Complex.I)
      else (if b = false then 1 else Complex.I)
  | ⟨2, _⟩ => 1

private lemma cliffordBasisGate_mem (c : Fin 3) : cliffordBasisGate c ∈ 𝐔[Bool] := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  fin_cases c
  · ext a b
    cases a <;> cases b <;>
      simp [cliffordBasisGate, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      (field_simp [hrt]; simp [hsq, one_add_one_eq_two])
  · ext a b
    cases a <;> cases b <;>
      simp [cliffordBasisGate, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      field_simp [hrt] <;> ring_nf <;> simp [hsq] <;> norm_num
  · simp [cliffordBasisGate]

/-- Map a nonidentity Pauli choice `c ∈ Fin 3` (`0 → X, 1 → Y, 2 → Z`) to its `Fin 4` Pauli code. -/
def nonIdToPauli (c : Fin 3) : Fin 4 :=
  match c with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 3

private lemma cliffordBasisGate_conj_Z (c : Fin 3) :
    (cliffordBasisGate c)ᴴ * pauliBool 3 * cliffordBasisGate c = pauliBool (nonIdToPauli c) := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  fin_cases c
  · ext a b
    cases a <;> cases b <;>
      simp [cliffordBasisGate, pauliBool, nonIdToPauli,
        Qatlib.Foundations.PureStateMath.PauliX, Qatlib.Foundations.PureStateMath.PauliZ,
        Qatlib.Foundations.PureStateMath.permMatrix,
        Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      field_simp [hrt] <;> rw [hsq] <;> norm_num
  · ext a b
    cases a <;> cases b <;>
      simp [cliffordBasisGate, pauliBool, nonIdToPauli,
        Qatlib.Concepts.GateVocabulary.GateVocab.pauliYBool,
        Qatlib.Foundations.PureStateMath.PauliZ,
        Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      field_simp [hrt] <;> ring_nf <;> simp [hsq]
  · ext a b
    cases a <;> cases b <;>
      simp [cliffordBasisGate, pauliBool, nonIdToPauli,
        Qatlib.Foundations.PureStateMath.PauliZ,
        Matrix.mul_apply]

/-- Single layer of local single-qubit Clifford basis rotations `⨂_{j=1}^n U_{b_j}` (Fig. 3(b)). -/
def pauliRotationLayer {n : ℕ} (b : Fin n → Fin 3) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.of fun x y => ∏ j : Fin n, cliffordBasisGate (b j) (x j) (y j)

/-- `pauliRotationLayer b` is a unitary layer on `Reg n`. -/
theorem pauliRotationLayer_mem {n : ℕ} (b : Fin n → Fin 3) :
    pauliRotationLayer b ∈ 𝐔[Reg n] := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliRotationLayer, Matrix.of_apply,
    Matrix.one_apply]
  have hprod : ∀ z : Reg n,
      (∏ j : Fin n, cliffordBasisGate (b j) (x j) (z j)) *
        star (∏ j : Fin n, cliffordBasisGate (b j) (y j) (z j)) =
      ∏ j : Fin n, (cliffordBasisGate (b j) (x j) (z j) *
        star (cliffordBasisGate (b j) (y j) (z j))) := by
    intro z
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun j u => cliffordBasisGate (b j) (x j) u *
    star (cliffordBasisGate (b j) (y j) u))]
  have hsite : ∀ j : Fin n,
      ∑ u : Bool, cliffordBasisGate (b j) (x j) u * star (cliffordBasisGate (b j) (y j) u) =
        if x j = y j then 1 else 0 := by
    intro j
    have hu : cliffordBasisGate (b j) * (cliffordBasisGate (b j))ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff.mp (cliffordBasisGate_mem (b j))
    have hent := congrArg (fun M : Matrix Bool Bool ℂ => M (x j) (y j)) hu
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hent
  simp_rw [hsite]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ite_false]
    have hex : ∃ j : Fin n, x j ≠ y j := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    rcases hex with ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- The randomized Pauli classical-shadow circuit `U_b U(x)` for a single input `x` (Fig. 3(b)),
adding only 1 single-qubit rotation layer on top of `C_x`. -/
def pauliShadowCircuit {n : ℕ} (Cx : LayeredCircuit n) (b : Fin n → Fin 3) : LayeredCircuit n :=
  composeCircuit
    ⟨[pauliRotationLayer b], fun U hU => by
      simp only [List.mem_singleton] at hU; rw [hU]; exact pauliRotationLayer_mem b⟩
    Cx

/-- **Fig. 3(b) vs Fig. 3(c) (Circuit Realization & Depth Comparison)**:
1. The GFQK inversion circuit `U(x')† U(x)` has depth `depth(C_x) + depth(C_{x'})` (`= 2 D` for
   equal-depth encodings) and its `|0^n⟩` measurement probability equals the exact GFQK
   `Tr(ρ(x) ρ(x'))`,
2. The `H`-body LPQK randomized Pauli shadow circuit `U_b U(x)` has depth `depth(C_x) + 1`
   (`= D + 1`), saving `D - 1` layers (strictly shallower whenever `D ≥ 2`). -/
theorem circuit_depth_and_gfqk_inversion {n : ℕ} (Cx Cx' : LayeredCircuit n)
    (b : Fin n → Fin 3) :
    circuitDepth (gfqkInversionCircuit Cx Cx') = circuitDepth Cx + circuitDepth Cx' ∧
    circuitDepth (pauliShadowCircuit Cx b) = circuitDepth Cx + 1 ∧
    (circuitDepth Cx = circuitDepth Cx' → 2 ≤ circuitDepth Cx →
      circuitDepth (pauliShadowCircuit Cx b) < circuitDepth (gfqkInversionCircuit Cx Cx')) ∧
    ‖star (zeroKet n : Reg n → ℂ) ⬝ᵥ
      (circuitUnitary (gfqkInversionCircuit Cx Cx') *ᵥ (zeroKet n : Reg n → ℂ))‖ ^ 2 =
      traceFeature (circuitPreparedState Cx).M (circuitPreparedState Cx').M := by
  have hd_inv : circuitDepth (gfqkInversionCircuit Cx Cx') = circuitDepth Cx + circuitDepth Cx' := by
    simp [gfqkInversionCircuit, composeCircuit, daggerCircuit, circuitDepth, Nat.add_comm]
  have hd_sh : circuitDepth (pauliShadowCircuit Cx b) = circuitDepth Cx + 1 := by
    simp [pauliShadowCircuit, composeCircuit, circuitDepth, Nat.add_comm]
  refine ⟨hd_inv, hd_sh, fun heq hd2 => by omega, ?_⟩
  have hU_inv : circuitUnitary (gfqkInversionCircuit Cx Cx') =
      (circuitUnitary Cx')ᴴ * circuitUnitary Cx := by
    simp only [gfqkInversionCircuit, composeCircuit, daggerCircuit, circuitUnitary,
      foldr_mul_append, foldr_mul_reverse_conjTranspose]
  rw [hU_inv]
  let ψx : Reg n → ℂ := circuitUnitary Cx *ᵥ (zeroKet n : Reg n → ℂ)
  let ψx' : Reg n → ℂ := circuitUnitary Cx' *ᵥ (zeroKet n : Reg n → ℂ)
  have hdot : star (zeroKet n : Reg n → ℂ) ⬝ᵥ (((circuitUnitary Cx')ᴴ * circuitUnitary Cx) *ᵥ (zeroKet n : Reg n → ℂ)) =
      star ψx' ⬝ᵥ ψx := by
    rw [← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, ψx, ψx']
    calc
      ∑ i : Reg n, star ((zeroKet n : Reg n → ℂ) i) *
          ∑ j : Reg n, star (circuitUnitary Cx' j i) * (circuitUnitary Cx *ᵥ (zeroKet n : Reg n → ℂ)) j
        = ∑ j : Reg n, (∑ i : Reg n, star ((zeroKet n : Reg n → ℂ) i) * star (circuitUnitary Cx' j i)) *
            (circuitUnitary Cx *ᵥ (zeroKet n : Reg n → ℂ)) j := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ j : Reg n, star (∑ i : Reg n, circuitUnitary Cx' j i * (zeroKet n : Reg n → ℂ) i) *
            (circuitUnitary Cx *ᵥ (zeroKet n : Reg n → ℂ)) j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            rw [star_sum]
            refine Finset.sum_congr rfl fun i _ => by rw [star_mul]
  rw [hdot]
  have hpure : ∀ (C : LayeredCircuit n) (i j : Reg n),
      (circuitPreparedState C).M.mat i j =
        (circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) i *
          star ((circuitUnitary C *ᵥ (zeroKet n : Reg n → ℂ)) j) := by
    intro C i j
    change (circuitPreparedKet C).vec i * star ((circuitPreparedKet C).vec j) = _
    rfl
  have htr : ((circuitPreparedState Cx).M.mat * (circuitPreparedState Cx').M.mat).trace =
      ((‖star ψx' ⬝ᵥ ψx‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hpure]
    calc
      ∑ i : Reg n, ∑ j : Reg n, (ψx i * star (ψx j)) * (ψx' j * star (ψx' i))
        = (∑ i : Reg n, star (ψx' i) * ψx i) * (∑ j : Reg n, star (ψx j) * ψx' j) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (star ψx' ⬝ᵥ ψx) * star (star ψx' ⬝ᵥ ψx) := by
            congr 1
            simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
      _ = ((‖star ψx' ⬝ᵥ ψx‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold traceFeature
  rw [htr, Complex.ofReal_re]

/-! ## Section 4: Exact Pauli Classical Shadow Unbiasedness, `3^H` Second Moment & Shot Crossover -/

/-- Parity sign `(-1)^{∑_{j ∈ S} z_j}` of computational-basis bitstring `z : Reg n` on support `S`. -/
def paritySign {n : ℕ} (S : Finset (Fin n)) (z : Reg n) : ℝ :=
  ∏ j ∈ S, (if z j then (-1 : ℝ) else 1)

/-- Born measurement probability of bitstring `z : Reg n` after applying local Clifford basis
rotation `pauliRotationLayer b` to state `ρ`. -/
def shadowOutcomeProb {n : ℕ} (ρ : MState (Reg n)) (b : Fin n → Fin 3) (z : Reg n) : ℝ :=
  ((pauliRotationLayer b * ρ.M.mat * (pauliRotationLayer b)ᴴ) z z).re

/-- Single-shot randomized Pauli classical-shadow estimator for a Pauli word `a : Fin n → Fin 4`
with support `S = pauliSupport a` of size `H = |S|`: outputs `3^H (-1)^{∑_{j ∈ S} z_j}` if every
site `j ∈ S` matches the measured basis `b j`, and `0` otherwise (Section IV.B). -/
def pauliShadowEstimator {n : ℕ} (a : Fin n → Fin 4) (b : Fin n → Fin 3) (z : Reg n) : ℝ :=
  if ∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j then
    (3 : ℝ) ^ (pauliSupport a).card * paritySign (pauliSupport a) z
  else 0

private lemma paritySign_sq {n : ℕ} (S : Finset (Fin n)) (z : Reg n) :
    (paritySign S z) ^ 2 = 1 := by
  unfold paritySign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun j _ => ?_
  cases z j <;> norm_num

private lemma card_matching_bases {n : ℕ} (a : Fin n → Fin 4) :
    ((Finset.univ.filter fun b : Fin n → Fin 3 =>
      ∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j).card : ℝ) =
      (3 : ℝ) ^ (n - (pauliSupport a).card) := by
  classical
  let S := pauliSupport a
  have huniq : ∀ j ∈ S, ∃! c : Fin 3, nonIdToPauli c = a j := by
    intro j hj
    have hne0 : a j ≠ 0 := (mem_pauliSupport a j).mp hj
    have hval : (a j).1 = 1 ∨ (a j).1 = 2 ∨ (a j).1 = 3 := by omega
    rcases hval with h1 | h2 | h3
    · refine ⟨⟨0, by decide⟩, ?_, ?_⟩
      · ext; simp [nonIdToPauli, h1]
      · intro c hc
        have hcv := congrArg Fin.val hc
        fin_cases c
        · rfl
        · simp [nonIdToPauli] at hcv; omega
        · simp [nonIdToPauli] at hcv; omega
    · refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · ext; simp [nonIdToPauli, h2]
      · intro c hc
        have hcv := congrArg Fin.val hc
        fin_cases c
        · simp [nonIdToPauli] at hcv; omega
        · rfl
        · simp [nonIdToPauli] at hcv; omega
    · refine ⟨⟨2, by decide⟩, ?_, ?_⟩
      · ext; simp [nonIdToPauli, h3]
      · intro c hc
        have hcv := congrArg Fin.val hc
        fin_cases c
        · simp [nonIdToPauli] at hcv; omega
        · simp [nonIdToPauli] at hcv; omega
        · rfl
  let choice : Fin n → Finset (Fin 3) := fun j =>
    Finset.univ.filter fun c : Fin 3 => j ∈ S → nonIdToPauli c = a j
  have hfilter_eq : (Finset.univ.filter fun b : Fin n → Fin 3 =>
      ∀ j ∈ S, nonIdToPauli (b j) = a j) = Fintype.piFinset choice := by
    ext b
    simp [choice, Fintype.mem_piFinset]
  rw [hfilter_eq, Fintype.card_piFinset]
  have hcard_j : ∀ j : Fin n, (choice j).card = if j ∈ S then 1 else 3 := by
    intro j
    by_cases hj : j ∈ S
    · simp only [hj, ite_true]
      rcases huniq j hj with ⟨c0, hc0, huc⟩
      have hset : choice j = {c0} := by
        ext c
        simp only [choice, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => huc c (h hj), fun h => fun _ => h ▸ hc0⟩
      rw [hset, Finset.card_singleton]
    · simp only [hj, ite_false]
      have hset : choice j = Finset.univ := by
        ext c; simp [choice, hj]
      rw [hset, Finset.card_univ, Fintype.card_fin]
  simp_rw [hcard_j]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcomp : (Finset.univ.filter fun x : Fin n => x ∉ S).card = n - S.card := by
    have h1 : (Finset.univ.filter fun x : Fin n => x ∉ S) = Finset.univ \ S := by ext x; simp
    rw [h1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [hcomp]
  norm_cast

private lemma shadow_conj_pauli_eq {n : ℕ} (a : Fin n → Fin 4) (b : Fin n → Fin 3)
    (hmatch : ∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j) :
    (pauliRotationLayer b)ᴴ * (Matrix.diagonal fun z : Reg n => (paritySign (pauliSupport a) z : ℂ)) *
      pauliRotationLayer b = pauliWord a := by
  ext x y
  have hmul : ((pauliRotationLayer b)ᴴ *
      (Matrix.diagonal fun z : Reg n => (paritySign (pauliSupport a) z : ℂ)) *
      pauliRotationLayer b) x y =
      ∑ z : Reg n,
        star (∏ j : Fin n, cliffordBasisGate (b j) (z j) (x j)) *
          (paritySign (pauliSupport a) z : ℂ) *
          (∏ j : Fin n, cliffordBasisGate (b j) (z j) (y j)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply]
    have hinner : ∑ w : Reg n, (pauliRotationLayer b)ᴴ x w *
        (Matrix.diagonal fun z' : Reg n => (paritySign (pauliSupport a) z' : ℂ)) w z =
        (pauliRotationLayer b)ᴴ x z * (paritySign (pauliSupport a) z : ℂ) := by
      simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hinner]
    rfl
  rw [hmul]
  have hterm : ∀ z : Reg n,
      star (∏ j : Fin n, cliffordBasisGate (b j) (z j) (x j)) *
        (paritySign (pauliSupport a) z : ℂ) *
        (∏ j : Fin n, cliffordBasisGate (b j) (z j) (y j)) =
      ∏ j : Fin n, (star (cliffordBasisGate (b j) (z j) (x j)) *
        (if j ∈ pauliSupport a then (if z j then (-1 : ℂ) else 1) else 1) *
        cliffordBasisGate (b j) (z j) (y j)) := by
    intro z
    have hp : (paritySign (pauliSupport a) z : ℂ) =
        ∏ j : Fin n, (if j ∈ pauliSupport a then (if z j then (-1 : ℂ) else 1) else 1) := by
      unfold paritySign
      rw [Complex.ofReal_prod, ← Finset.prod_filter]
      refine Finset.prod_congr (by ext j; simp) fun j _ => ?_
      cases z j <;> simp
    rw [hp, star_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun j u => star (cliffordBasisGate (b j) u (x j)) *
    (if j ∈ pauliSupport a then (if u then (-1 : ℂ) else 1) else 1) *
    cliffordBasisGate (b j) u (y j))]
  unfold pauliWord
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ pauliSupport a
  · simp only [hj, ite_true]
    have hconj := congrArg (fun M : Matrix Bool Bool ℂ => M (x j) (y j))
      (cliffordBasisGate_conj_Z (b j))
    rw [hmatch j hj] at hconj
    rw [← hconj]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliBool,
      Qatlib.Foundations.PureStateMath.PauliZ, Fintype.sum_bool]
    cases x j <;> cases y j <;> simp
  · simp only [hj, ite_false, mul_one]
    have ha0 : a j = 0 := by
      by_contra hne
      exact hj ((mem_pauliSupport a j).mpr hne)
    rw [ha0]
    have hu : (cliffordBasisGate (b j))ᴴ * cliffordBasisGate (b j) = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (cliffordBasisGate_mem (b j))
    have hent := congrArg (fun M : Matrix Bool Bool ℂ => M (x j) (y j)) hu
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_bool] at hent
    rw [Fintype.sum_bool, hent]
    cases x j <;> cases y j <;> simp [pauliBool]

/-- **Section IV.B (Exact Pauli Classical Shadow Unbiasedness and `3^H` Second Moment)**:
For any `n`-qubit state `ρ : MState (Reg n)` and any global Pauli word `a : Fin n → Fin 4` of
Pauli weight `H = (pauliSupport a).card`:
1. **Unbiasedness**: averaging over uniform local bases `b ∈ {X, Y, Z}^n` and Born outcomes
   `z ∈ {0, 1}^n` recovers the exact Pauli trace feature `Tr(P_a ρ)`,
2. **Exact second moment `3^H`**: `E_{b, z}[(pauliShadowEstimator a b z)²] = 3^H`,
3. **Variance bound**: `Var_{b, z}(pauliShadowEstimator a b z) = 3^H - Tr(P_a ρ)² ≤ 3^H`. -/
theorem pauliShadow_unbiased_and_second_moment {n : ℕ} (ρ : MState (Reg n)) (a : Fin n → Fin 4) :
    let H := (pauliSupport a).card
    ((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
        shadowOutcomeProb ρ b z * pauliShadowEstimator a b z =
      traceFeature (pauliObs a) ρ.M ∧
    ((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
        shadowOutcomeProb ρ b z * (pauliShadowEstimator a b z) ^ 2 =
      (3 : ℝ) ^ H ∧
    ((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
        shadowOutcomeProb ρ b z * (pauliShadowEstimator a b z - traceFeature (pauliObs a) ρ.M) ^ 2 ≤
      (3 : ℝ) ^ H := by
  intro H
  have hH_le : H ≤ n := by
    simpa [H] using Finset.card_le_univ (pauliSupport a)
  have h3_pow : ((3 : ℝ) ^ n)⁻¹ * ((3 : ℝ) ^ (n - H) * (3 : ℝ) ^ H) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hH_le]
    have hne : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hne]
  have hprob_sum : ∀ b : Fin n → Fin 3, ∑ z : Reg n, shadowOutcomeProb ρ b z = 1 := by
    intro b
    unfold shadowOutcomeProb
    rw [← Complex.re_sum]
    have htr : ∑ z : Reg n, (pauliRotationLayer b * ρ.M.mat * (pauliRotationLayer b)ᴴ) z z =
        (pauliRotationLayer b * ρ.M.mat * (pauliRotationLayer b)ᴴ).trace := rfl
    have hUb : (pauliRotationLayer b)ᴴ * pauliRotationLayer b = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp (pauliRotationLayer_mem b)
    rw [htr, Matrix.trace_mul_cycle, hUb, Matrix.one_mul]
    have htr1 : ρ.M.trace = (ρ.M.mat.trace).re := HermitianMat.trace_eq_re_trace ρ.M
    rw [← htr1, ρ.tr]
  have hsingle_mean : ∀ b : Fin n → Fin 3,
      (∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j) →
      ∑ z : Reg n, shadowOutcomeProb ρ b z * paritySign (pauliSupport a) z =
        traceFeature (pauliObs a) ρ.M := by
    intro b hmatch
    let D : Matrix (Reg n) (Reg n) ℂ := Matrix.diagonal fun z => (paritySign (pauliSupport a) z : ℂ)
    let M : Matrix (Reg n) (Reg n) ℂ := pauliRotationLayer b * ρ.M.mat * (pauliRotationLayer b)ᴴ
    have hsum : (∑ z : Reg n, shadowOutcomeProb ρ b z * paritySign (pauliSupport a) z) =
        (Matrix.trace (D * M)).re := by
      have hdiag : ∀ z : Reg n, (D * M) z z = (paritySign (pauliSupport a) z : ℂ) * M z z := by
        intro z
        rw [Matrix.mul_apply]
        simp only [D, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [Matrix.trace, Matrix.diag, hdiag, Complex.re_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm]
      rfl
    rw [hsum]
    have hcyc : Matrix.trace (D * M) =
        Matrix.trace (((pauliRotationLayer b)ᴴ * D * pauliRotationLayer b) * ρ.M.mat) := by
      calc
        Matrix.trace (D * (pauliRotationLayer b * ρ.M.mat * (pauliRotationLayer b)ᴴ))
          = Matrix.trace ((pauliRotationLayer b)ᴴ * (D * (pauliRotationLayer b * ρ.M.mat))) := by
              rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        _ = Matrix.trace (((pauliRotationLayer b)ᴴ * D * pauliRotationLayer b) * ρ.M.mat) := by
              simp only [Matrix.mul_assoc]
    rw [hcyc, shadow_conj_pauli_eq a b hmatch]
    rfl
  have hunbiased : ((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
      shadowOutcomeProb ρ b z * pauliShadowEstimator a b z = traceFeature (pauliObs a) ρ.M := by
    have hinner : ∀ b : Fin n → Fin 3,
        ∑ z : Reg n, shadowOutcomeProb ρ b z * pauliShadowEstimator a b z =
          if ∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j then
            (3 : ℝ) ^ H * traceFeature (pauliObs a) ρ.M
          else 0 := by
      intro b
      unfold pauliShadowEstimator
      by_cases hm : ∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j
      · have hmT : (∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j) = True := eq_true hm
        simp only [hmT, ite_true]
        calc
          ∑ z : Reg n, shadowOutcomeProb ρ b z * ((3 : ℝ) ^ (pauliSupport a).card * paritySign (pauliSupport a) z)
            = (3 : ℝ) ^ H * ∑ z : Reg n, shadowOutcomeProb ρ b z * paritySign (pauliSupport a) z := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by simp only [H]; ring
          _ = (3 : ℝ) ^ H * traceFeature (pauliObs a) ρ.M := by rw [hsingle_mean b hm]
      · simp only [hm, ite_false]
        exact Finset.sum_eq_zero fun z _ => mul_zero _
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_matching_bases]
    calc
      ((3 : ℝ) ^ n)⁻¹ * ((3 : ℝ) ^ (n - H) * ((3 : ℝ) ^ H * traceFeature (pauliObs a) ρ.M))
        = (((3 : ℝ) ^ n)⁻¹ * ((3 : ℝ) ^ (n - H) * (3 : ℝ) ^ H)) * traceFeature (pauliObs a) ρ.M := by ring
      _ = traceFeature (pauliObs a) ρ.M := by rw [h3_pow, one_mul]
  have hsecond : ((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
      shadowOutcomeProb ρ b z * (pauliShadowEstimator a b z) ^ 2 = (3 : ℝ) ^ H := by
    have hinner : ∀ b : Fin n → Fin 3,
        ∑ z : Reg n, shadowOutcomeProb ρ b z * (pauliShadowEstimator a b z) ^ 2 =
          if ∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j then
            ((3 : ℝ) ^ H) ^ 2
          else 0 := by
      intro b
      unfold pauliShadowEstimator
      by_cases hm : ∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j
      · have hmT : (∀ j ∈ pauliSupport a, nonIdToPauli (b j) = a j) = True := eq_true hm
        simp only [hmT, ite_true]
        have hsq : ∀ z : Reg n,
            shadowOutcomeProb ρ b z * ((3 : ℝ) ^ (pauliSupport a).card * paritySign (pauliSupport a) z) ^ 2 =
              ((3 : ℝ) ^ H) ^ 2 * shadowOutcomeProb ρ b z := fun z => by
          rw [mul_pow, paritySign_sq, mul_one, mul_comm]
        simp_rw [hsq]
        rw [← Finset.mul_sum, hprob_sum b, mul_one]
      · simp only [hm, ite_false]
        exact Finset.sum_eq_zero fun z _ => by rw [zero_pow (by decide), mul_zero]
    simp_rw [hinner]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_matching_bases]
    calc
      ((3 : ℝ) ^ n)⁻¹ * ((3 : ℝ) ^ (n - H) * ((3 : ℝ) ^ H) ^ 2)
        = (((3 : ℝ) ^ n)⁻¹ * ((3 : ℝ) ^ (n - H) * (3 : ℝ) ^ H)) * (3 : ℝ) ^ H := by ring
      _ = (3 : ℝ) ^ H := by rw [h3_pow, one_mul]
  refine ⟨hunbiased, hsecond, ?_⟩
  have hvar : ((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
      shadowOutcomeProb ρ b z * (pauliShadowEstimator a b z - traceFeature (pauliObs a) ρ.M) ^ 2 =
      (3 : ℝ) ^ H - (traceFeature (pauliObs a) ρ.M) ^ 2 := by
    let μ := traceFeature (pauliObs a) ρ.M
    have hexp : ∀ b z, shadowOutcomeProb ρ b z * (pauliShadowEstimator a b z - traceFeature (pauliObs a) ρ.M) ^ 2 =
        shadowOutcomeProb ρ b z * (pauliShadowEstimator a b z) ^ 2 -
        2 * μ * (shadowOutcomeProb ρ b z * pauliShadowEstimator a b z) +
        μ ^ 2 * shadowOutcomeProb ρ b z := fun b z => by simp only [μ]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1_sum : ((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n, shadowOutcomeProb ρ b z = 1 := by
      simp_rw [hprob_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_one]
      have hne : (3 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hne]
    rw [mul_add, mul_sub]
    have hmid : ((3 : ℝ) ^ n)⁻¹ * (2 * μ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
          shadowOutcomeProb ρ b z * pauliShadowEstimator a b z) = 2 * μ ^ 2 := by
      calc
        _ = 2 * μ * (((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n,
              shadowOutcomeProb ρ b z * pauliShadowEstimator a b z) := by ring
        _ = 2 * μ * μ := by rw [hunbiased]
        _ = 2 * μ ^ 2 := by ring
    have hend : ((3 : ℝ) ^ n)⁻¹ * (μ ^ 2 * ∑ b : Fin n → Fin 3, ∑ z : Reg n, shadowOutcomeProb ρ b z) =
        μ ^ 2 := by
      calc
        _ = μ ^ 2 * (((3 : ℝ) ^ n)⁻¹ * ∑ b : Fin n → Fin 3, ∑ z : Reg n, shadowOutcomeProb ρ b z) := by ring
        _ = μ ^ 2 * 1 := by rw [h1_sum]
        _ = μ ^ 2 := mul_one _
    rw [hsecond, hmid, hend]
    ring
  rw [hvar]
  linarith [sq_nonneg (traceFeature (pauliObs a) ρ.M)]

/-- **Section IV.B (Finite-Shot Scaling, Median-of-Means Classical Shadows, and Crossover)**:
For `n` qubits, body weight `H ≤ n` with Pauli shell cardinality `|P_H| = binom(n, H) 3^H`
(`card_pauliWords_weight`), sample size `N ≥ 1`, accuracy `ε > 0`, and confidence `δ ∈ (0, 1)`:
1. **GFQK pairwise shot budget**: `N(N - 1)/2` pairwise inversion circuits with `m_pair` shots
   each scale as `Θ(N² / ε²)`,
2. **`H`-body LPQK classical-shadow median-of-means shot budget**: with batch size
   `m_batch ≥ 4 * 3^H / ε²` (so Chebyshev yields batch failure prob `≤ 3^H / (m_batch ε²) ≤ 1/4`)
   and `K_batch ≥ 8 * Real.log (2 * N * |P_H| / δ)` batches (so Hoeffding/Chernoff yields
   median failure prob `≤ exp(-K_batch / 8) ≤ δ / (2 N |P_H|)` per `(x_i, P_a)` and total union
   failure prob `≤ δ / 2 < δ`), total shots scale as `M_LPQK = N * K_batch * m_batch =
   O(N * 3^H * log(N |P_H| / δ) / ε²)`,
3. **Exact Section IV.B crossover**: comparing the leading budgets `N * (3^H * log |P_H|) / ε²`
   vs `N² / ε²`, `H`-body LPQK uses strictly fewer shots iff `N > 3^H * log |P_H|`,
4. **Asymptotic advantage**: the shot ratio `(N * 3^H * log |P_H| / ε²) / (N² / ε²)` tends to `0`
   as `N → ∞` for any fixed `n, H, ε > 0`. -/
theorem shot_scaling_and_crossover {n H : ℕ} (hH : H ≤ n) {ε δ : ℝ}
    (hε : 0 < ε) (hδ0 : 0 < δ) (_hδ1 : δ < 1) :
    let cardPH : ℕ := n.choose H * 3 ^ H
    (Finset.univ.filter (fun a : Fin n → Fin 4 => (pauliSupport a).card = H)).card = cardPH ∧
    (∀ (mBatch : ℝ), 4 * (3 : ℝ) ^ H / ε ^ 2 ≤ mBatch →
      (3 : ℝ) ^ H / (mBatch * ε ^ 2) ≤ 1 / 4) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ (KBatch : ℝ),
      8 * Real.log (2 * (N : ℝ) * (cardPH : ℝ) / δ) ≤ KBatch →
      (N : ℝ) * (cardPH : ℝ) * Real.exp (-KBatch / 8) ≤ δ / 2) ∧
    (∀ {N : ℕ}, 1 ≤ N →
      ((N : ℝ) * ((3 : ℝ) ^ H * Real.log (cardPH : ℝ)) / ε ^ 2 < (N : ℝ) ^ 2 / ε ^ 2 ↔
        (3 : ℝ) ^ H * Real.log (cardPH : ℝ) < (N : ℝ))) ∧
    Filter.Tendsto (fun N : ℕ =>
      ((N : ℝ) * ((3 : ℝ) ^ H * Real.log (cardPH : ℝ)) / ε ^ 2) / ((N : ℝ) ^ 2 / ε ^ 2))
      Filter.atTop (nhds 0) := by
  intro cardPH
  have hcard_pos : 0 < cardPH := by
    simp only [cardPH]
    exact Nat.mul_pos (Nat.choose_pos hH) (by positivity)
  have hcardR : (0 : ℝ) < cardPH := Nat.cast_pos.mpr hcard_pos
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  refine ⟨card_pauliWords_weight n H, ?_, ?_, ?_, ?_⟩
  · intro mBatch hm
    have hm_pos : 0 < mBatch := lt_of_lt_of_le (by positivity) hm
    rw [div_le_div_iff₀ (mul_pos hm_pos hε2) (by norm_num : (0 : ℝ) < 4)]
    have hmul : 4 * (3 : ℝ) ^ H ≤ mBatch * ε ^ 2 := (div_le_iff₀ hε2).mp hm
    linarith
  · intro N hN KBatch hK
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have harg_pos : 0 < 2 * (N : ℝ) * (cardPH : ℝ) / δ := by positivity
    have hexp_le : Real.exp (-KBatch / 8) ≤ δ / (2 * (N : ℝ) * (cardPH : ℝ)) := by
      have hneg : -KBatch / 8 ≤ -Real.log (2 * (N : ℝ) * (cardPH : ℝ) / δ) := by linarith
      calc
        Real.exp (-KBatch / 8)
          ≤ Real.exp (-Real.log (2 * (N : ℝ) * (cardPH : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log (2 * (N : ℝ) * (cardPH : ℝ) / δ)))⁻¹ := Real.exp_neg _
        _ = (2 * (N : ℝ) * (cardPH : ℝ) / δ)⁻¹ := by rw [Real.exp_log harg_pos]
        _ = δ / (2 * (N : ℝ) * (cardPH : ℝ)) := by rw [inv_div]
    calc
      (N : ℝ) * (cardPH : ℝ) * Real.exp (-KBatch / 8)
        ≤ (N : ℝ) * (cardPH : ℝ) * (δ / (2 * (N : ℝ) * (cardPH : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ / 2 := by
            have hNc : (N : ℝ) * (cardPH : ℝ) ≠ 0 := by positivity
            field_simp [hN_pos.ne', hcardR.ne']
  · intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_lt_div_iff_of_pos_right hε2, sq]
    exact mul_lt_mul_iff_right₀ hN_pos
  · have hlim : Filter.Tendsto (fun N : ℕ =>
        ((3 : ℝ) ^ H * Real.log (cardPH : ℝ)) / (N : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine Filter.Tendsto.congr' ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp [hN_ne, hε_ne]

end

end QatlibQuantumMachineLearning.Papers.TraceQKernel23
