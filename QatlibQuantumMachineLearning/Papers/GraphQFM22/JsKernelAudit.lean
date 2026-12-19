/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic

/-!
# Quantum evolution kernel for graphs: an audit of the Jensen–Shannon kernel, the size-compensated
padding and the geometric difference

Formalization and theoretical audit of *Quantum Feature Maps for Graph Machine Learning on a Neutral
Atom Quantum Processor* (`arXiv:2211.16337v1`). The paper embeds a graph `G` in the excitation
histogram `P` of `Σ_j n_j` measured after a Rydberg pulse, builds the quantum evolution kernel
`K(G, G') = exp[−JS(P, P')]` from the Jensen–Shannon divergence (Eq. (3)–(4)), compares histograms of
different sizes by padding the smaller graph with a binomial distribution (Eq. (5)–(6)), and compares
kernels through the geometric difference `g₁₂ = ‖√K₂ (K₁)⁻¹ √K₂‖∞` (Eq. (7)).

- **The Jensen–Shannon divergence (`c001`, Eq. (3))**: for histograms `P`, `Q` one has
  `0 ≤ JS(P, Q) ≤ log 2`, `JS(P, P) = 0`, `JS(P, Q) = 0` iff `P = Q`, and `JS(P, Q) = log 2` iff
  `P` and `Q` have disjoint supports.
- **The binomial padding (`c002`, Eq. (5))**: the binomial histogram is a probability distribution,
  padding is a convolution, `Bin(a) ∗ Bin(b) = Bin(a + b)`, so for `ΔN` non-interacting qubits the
  padded histogram is the histogram of the larger graph. The convention for `p` is inconsistent
  (erratum `e001`, `c003`): Eq. (5) counts an excitation with probability `p`, the following
  sentence assigns `p` to `|0⟩`.
- **The kernel of Eq. (4) (`c004`)**: `K(P, P) = 1`, `K ≤ 1` and `K = 1` iff `P = Q`; the claim that
  the kernel matrix is *always positive definite* fails for coincident histograms (erratum `e002`),
  the matrix being positive semidefinite at most. The positive semidefiniteness of `exp(−JS)`
  itself (Bai–Hancock) is not reproved.
- **The size-compensated kernel (`c005`, Eq. (6))**: padding by a binomial need not produce a
  positive semidefinite kernel (erratum `e003`): for three graphs of sizes `1, 1, 2` with histograms
  `(1,0)`, `(0,1)`, `(½,½,0)` and `p = ½` the matrix of Eq. (6) has determinant `−(c − ½)² < 0`.
- **The geometric difference (`c006`, Eq. (7))**: `(K₁)⁻¹` requires positive definiteness; for two
  distinct histograms the `2×2` QEK matrix is invertible, for coincident histograms it is singular
  (erratum `e004`).
- **The size kernel (`c007`, §III.D)**: `K_size(G_i, G_j) = exp[−γ(|G_i| − |G_j|)²]` is positive
  semidefinite for `γ ≥ 0` (proved through the power series of the exponential).
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

open Finset

namespace QatlibQuantumMachineLearning.Papers.GraphQFM22

/-! ## Section 1: histograms and the Jensen–Shannon divergence (Eq. (3)) -/

section Js

variable {n : Type*} [Fintype n] {P Q M : n → ℝ}

/-- A histogram of excitation counts: nonnegative entries summing to one. -/
structure IsDist (P : n → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ P k
  sum : ∑ k, P k = 1

/-- Shannon entropy `H(P) = −Σ_k P k log (P k)` with the convention `0 log 0 = 0`. -/
noncomputable def entropy (P : n → ℝ) : ℝ := -∑ k, P k * Real.log (P k)

/-- The Jensen–Shannon divergence of Eq. (3), `JS(P, Q) = H((P+Q)/2) − (H(P) + H(Q))/2`. -/
noncomputable def jsDivergence (P Q : n → ℝ) : ℝ := entropy ((P + Q) / 2) - (entropy P + entropy Q) / 2

/-- Kullback–Leibler divergence `KL(P ‖ M) = Σ_k P k log (P k / M k)` with `0 log 0 = 0`. -/
noncomputable def klDivergence (P M : n → ℝ) : ℝ := ∑ k, P k * Real.log (P k / M k)

theorem midpoint_nonneg (hP : IsDist P) (hQ : IsDist Q) (k : n) : 0 ≤ ((P + Q) / 2) k :=
  div_nonneg (add_nonneg (hP.nonneg k) (hQ.nonneg k)) (by norm_num)

theorem IsDist.midpoint (hP : IsDist P) (hQ : IsDist Q) : IsDist ((P + Q) / 2) := by
  refine ⟨fun k => midpoint_nonneg hP hQ k, ?_⟩
  show ∑ k, (P k + Q k) / 2 = 1
  rw [← Finset.sum_div, Finset.sum_add_distrib, hP.sum, hQ.sum]
  ring

theorem midpoint_pos_of_left (_hP : IsDist P) (hQ : IsDist Q) (k : n) (hk : 0 < P k) :
    0 < ((P + Q) / 2) k :=
  div_pos (add_pos_of_pos_of_nonneg hk (hQ.nonneg k)) (by norm_num)

theorem midpoint_pos_of_right (hP : IsDist P) (_hQ : IsDist Q) (k : n) (hk : 0 < Q k) :
    0 < ((P + Q) / 2) k :=
  div_pos (add_pos_of_nonneg_of_pos (hP.nonneg k) hk) (by norm_num)

omit [Fintype n] in
theorem two_mul_midpoint (k : n) : 2 * ((P + Q) / 2) k = P k + Q k := by
  show 2 * ((P k + Q k) / 2) = P k + Q k
  ring

omit [Fintype n] in
theorem midpoint_apply (k : n) : ((P + Q) / 2) k = (P k + Q k) / 2 := rfl

theorem midpoint_le_two_left (hQ : IsDist Q) (k : n) : P k ≤ 2 * ((P + Q) / 2) k := by
  rw [two_mul_midpoint]
  exact le_add_of_nonneg_right (hQ.nonneg k)

theorem midpoint_le_two_right (hP : IsDist P) (k : n) : Q k ≤ 2 * ((P + Q) / 2) k := by
  rw [two_mul_midpoint]
  exact le_add_of_nonneg_left (hP.nonneg k)

/-- Gibbs' inequality, pointwise form: for `a ≥ 0` and `b > 0`, `a − b ≤ a log (a / b)`. -/
theorem kl_term_lower (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) : a - b ≤ a * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · rw [ha0]
    simp only [zero_sub, zero_div, Real.log_zero, zero_mul, neg_nonpos]
    exact hb.le
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb ha')
    have h2 : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha'.ne', Real.log_div ha'.ne' hb.ne']
      ring
    rw [h2] at h1
    have h3 : a * (b / a - 1) = b - a := by
      rw [mul_sub, ← mul_div_assoc, mul_div_cancel_left₀ _ ha'.ne', mul_one]
    have h4 := mul_le_mul_of_nonneg_left h1 ha
    rw [mul_neg, h3] at h4
    linarith

theorem mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < a → 0 < b) :
    a * Real.log (a / b) = a * Real.log a - a * Real.log b := by
  by_cases ha0 : a = 0
  · rw [ha0]
    simp
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    rw [Real.log_div ha'.ne' (hb ha').ne', mul_sub]

/-- Gibbs' inequality: `KL(P ‖ M) ≥ 0`. -/
theorem klDivergence_nonneg (hP : IsDist P) (hM : IsDist M) (hpos : ∀ k, 0 < P k → 0 < M k) :
    0 ≤ klDivergence P M := by
  have h1 : ∀ k, P k - M k ≤ P k * Real.log (P k / M k) := by
    intro k
    by_cases hk : P k = 0
    · rw [hk]
      simp only [zero_sub, zero_div, Real.log_zero, zero_mul, neg_nonpos]
      exact hM.nonneg k
    · exact kl_term_lower _ _ (hP.nonneg k) (hpos k (lt_of_le_of_ne (hP.nonneg k) (Ne.symm hk)))
  have h2 : ∑ k, (P k - M k) = 0 := by rw [Finset.sum_sub_distrib, hP.sum, hM.sum, sub_self]
  rw [klDivergence]
  calc 0 = ∑ k, (P k - M k) := h2.symm
    _ ≤ ∑ k, P k * Real.log (P k / M k) := Finset.sum_le_sum fun k _ => h1 k

/-- Pointwise bound `P k log (P k / M k) ≤ P k log 2` when `P k ≤ 2 M k`. -/
theorem kl_term_le_log_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < a → 0 < b) (h : a ≤ 2 * b) :
    a * Real.log (a / b) ≤ a * Real.log 2 := by
  by_cases ha0 : a = 0
  · rw [ha0]
    simp
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb' := hb ha'
    refine mul_le_mul_of_nonneg_left ?_ ha
    refine (Real.log_le_log_iff (div_pos ha' hb') (by norm_num)).2 ?_
    rw [div_le_iff₀ hb']
    nlinarith

/-- The gap `log 2 − KL(P ‖ M)` as a sum of pointwise gaps. -/
theorem klDivergence_sub_log_two (hP : IsDist P) :
    Real.log 2 - klDivergence P M
      = ∑ k, (P k * Real.log 2 - P k * Real.log (P k / M k)) := by
  rw [klDivergence, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum, one_mul]

/-- The gap `log 2 − KL(P ‖ M)` is nonnegative when `P ≤ 2M` pointwise. -/
theorem klDivergence_sub_log_two_nonneg (hP : IsDist P) (_hM : IsDist M) (h2 : ∀ k, P k ≤ 2 * M k) :
    0 ≤ Real.log 2 - klDivergence P M := by
  have hpos : ∀ k, 0 < P k → 0 < M k := by
    intro k hk
    nlinarith [h2 k]
  rw [klDivergence_sub_log_two hP]
  exact Finset.sum_nonneg fun k _ =>
    sub_nonneg.mpr (kl_term_le_log_two (hP.nonneg k) (hpos k) (h2 k))

/-- `KL(P ‖ M) ≤ log 2` when `P ≤ 2M` pointwise. -/
theorem klDivergence_le_log_two (hP : IsDist P) (hM : IsDist M) (h2 : ∀ k, P k ≤ 2 * M k) :
    klDivergence P M ≤ Real.log 2 := by
  have := klDivergence_sub_log_two_nonneg hP hM h2
  linarith

/-- Equality case of Gibbs' inequality: `KL(P ‖ M) = 0` forces `P = M`. -/
theorem eq_of_klDivergence_eq_zero (hP : IsDist P) (hM : IsDist M) (hpos : ∀ k, 0 < P k → 0 < M k)
    (h : klDivergence P M = 0) : P = M := by
  have h1 : ∀ k, 0 ≤ P k * Real.log (P k / M k) - (P k - M k) := by
    intro k
    by_cases hk : P k = 0
    · rw [hk]
      simp only [zero_sub, zero_div, Real.log_zero, zero_mul, neg_neg]
      exact hM.nonneg k
    · exact sub_nonneg.mpr
        (kl_term_lower _ _ (hP.nonneg k) (hpos k (lt_of_le_of_ne (hP.nonneg k) (Ne.symm hk))))
  have h2 : ∑ k, (P k * Real.log (P k / M k) - (P k - M k)) = 0 := by
    rw [Finset.sum_sub_distrib, ← klDivergence, Finset.sum_sub_distrib, hP.sum, hM.sum, sub_self,
      sub_zero, h]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => h1 k).1 h2
  funext k
  have h4 := h3 k (Finset.mem_univ k)
  by_cases hk : P k = 0
  · rw [hk] at h4 ⊢
    simp only [zero_div, Real.log_zero, zero_mul, zero_sub, neg_neg] at h4
    exact h4.symm
  · have hp : 0 < P k := lt_of_le_of_ne (hP.nonneg k) (Ne.symm hk)
    have hm : 0 < M k := hpos k hp
    have ht : 0 < P k / M k := div_pos hp hm
    have hcancel : P k * (M k / P k) = M k := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']
    have hkey : P k * (Real.log (P k / M k) + M k / P k - 1) = 0 := by
      nlinarith
    have ht1 : P k / M k = 1 := by
      by_contra hne
      have hinv : (P k / M k)⁻¹ ≠ 1 := by
        intro hinv
        rw [← inv_one, inv_inj] at hinv
        exact hne hinv
      have hlt : Real.log ((P k / M k)⁻¹) < (P k / M k)⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (inv_pos.mpr ht) hinv
      rw [Real.log_inv, inv_div] at hlt
      have hpos' : 0 < Real.log (P k / M k) + M k / P k - 1 := by linarith
      have := mul_pos hp hpos'
      linarith
    rw [div_eq_one_iff_eq hm.ne'] at ht1
    exact ht1

/-- `2 JS(P, Q) = KL(P ‖ M) + KL(Q ‖ M)` for the midpoint `M = (P + Q)/2`. -/
theorem two_mul_jsDivergence (hP : IsDist P) (hQ : IsDist Q) :
    2 * jsDivergence P Q = klDivergence P ((P + Q) / 2) + klDivergence Q ((P + Q) / 2) := by
  have h1 : klDivergence P ((P + Q) / 2)
      = (∑ k, P k * Real.log (P k)) - ∑ k, P k * Real.log (((P + Q) / 2) k) := by
    rw [klDivergence, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      mul_log_div (hP.nonneg k) (midpoint_pos_of_left hP hQ k)
  have h2 : klDivergence Q ((P + Q) / 2)
      = (∑ k, Q k * Real.log (Q k)) - ∑ k, Q k * Real.log (((P + Q) / 2) k) := by
    rw [klDivergence, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ =>
      mul_log_div (hQ.nonneg k) (midpoint_pos_of_right hP hQ k)
  have h3 : 2 * (∑ k, ((P + Q) / 2) k * Real.log (((P + Q) / 2) k))
      = (∑ k, P k * Real.log (((P + Q) / 2) k)) + ∑ k, Q k * Real.log (((P + Q) / 2) k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, two_mul_midpoint, add_mul]
  simp only [jsDivergence, entropy, h1, h2]
  linear_combination -h3

theorem jsDivergence_nonneg (hP : IsDist P) (hQ : IsDist Q) : 0 ≤ jsDivergence P Q := by
  have h := two_mul_jsDivergence hP hQ
  have hM := hP.midpoint hQ
  have h1 := klDivergence_nonneg hP hM (midpoint_pos_of_left hP hQ)
  have h2 := klDivergence_nonneg hQ hM (midpoint_pos_of_right hP hQ)
  linarith

theorem jsDivergence_symm : jsDivergence P Q = jsDivergence Q P := by
  simp only [jsDivergence]
  rw [add_comm P Q]
  ring

theorem jsDivergence_le_log_two (hP : IsDist P) (hQ : IsDist Q) :
    jsDivergence P Q ≤ Real.log 2 := by
  have h := two_mul_jsDivergence hP hQ
  have hM := hP.midpoint hQ
  have h1 := klDivergence_le_log_two hP hM (midpoint_le_two_left hQ)
  have h2 := klDivergence_le_log_two hQ hM (midpoint_le_two_right hP)
  linarith

/-- `JS(P, P) = 0`. -/
theorem jsDivergence_self (hP : IsDist P) : jsDivergence P P = 0 := by
  have h := two_mul_jsDivergence hP hP
  have hkl : klDivergence P ((P + P) / 2) = 0 := by
    rw [klDivergence]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : P k = 0
    · rw [hk]
      simp
    · have hmid : ((P + P) / 2) k = P k := by
        show (P k + P k) / 2 = P k
        ring
      have hp : 0 < P k := lt_of_le_of_ne (hP.nonneg k) (Ne.symm hk)
      rw [hmid, div_self hp.ne', Real.log_one, mul_zero]
  linarith

/-- `JS(P, Q) = 0` if and only if `P = Q`. -/
theorem jsDivergence_eq_zero_iff (hP : IsDist P) (hQ : IsDist Q) :
    jsDivergence P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have hk := two_mul_jsDivergence hP hQ
    have hM := hP.midpoint hQ
    have h1 := klDivergence_nonneg hP hM (midpoint_pos_of_left hP hQ)
    have h2 := klDivergence_nonneg hQ hM (midpoint_pos_of_right hP hQ)
    have e1 := eq_of_klDivergence_eq_zero hP hM (midpoint_pos_of_left hP hQ) (by linarith)
    have e2 := eq_of_klDivergence_eq_zero hQ hM (midpoint_pos_of_right hP hQ) (by linarith)
    exact e1.trans e2.symm
  · rintro rfl
    exact jsDivergence_self hP

/-- `KL(P ‖ (P + Q)/2) = log 2` when `Q` vanishes on the support of `P`. -/
theorem klDivergence_midpoint_eq_log_two_of_disjoint (hP : IsDist P) (_hQ : IsDist Q)
    (hd : ∀ k, P k = 0 ∨ Q k = 0) : klDivergence P ((P + Q) / 2) = Real.log 2 := by
  have hterm : ∀ k, P k * Real.log (P k / ((P + Q) / 2) k) = P k * Real.log 2 := by
    intro k
    rcases hd k with hk0 | hk0
    · rw [hk0]
      simp
    · have hmid : ((P + Q) / 2) k = P k / 2 := by
        show (P k + Q k) / 2 = P k / 2
        rw [hk0, add_zero]
      by_cases hp0 : P k = 0
      · rw [hp0]
        simp
      · have hp : 0 < P k := lt_of_le_of_ne (hP.nonneg k) (Ne.symm hp0)
        have hratio : P k / (P k / 2) = 2 := by field_simp
        rw [hmid, hratio]
  rw [klDivergence, Finset.sum_congr rfl (fun k _ => hterm k), ← Finset.sum_mul, hP.sum, one_mul]

/-- `JS(P, Q) = log 2` if and only if `P` and `Q` have disjoint supports. -/
theorem jsDivergence_eq_log_two_iff (hP : IsDist P) (hQ : IsDist Q) :
    jsDivergence P Q = Real.log 2 ↔ ∀ k, P k = 0 ∨ Q k = 0 := by
  have hM := hP.midpoint hQ
  constructor
  · intro h
    have hk := two_mul_jsDivergence hP hQ
    have hb1 := klDivergence_le_log_two hP hM (midpoint_le_two_left hQ)
    have hb2 := klDivergence_le_log_two hQ hM (midpoint_le_two_right hP)
    have hk1 : klDivergence P ((P + Q) / 2) = Real.log 2 := by linarith
    intro k
    by_cases hk0 : P k = 0
    · exact Or.inl hk0
    · right
      have hp : 0 < P k := lt_of_le_of_ne (hP.nonneg k) (Ne.symm hk0)
      have hm : 0 < ((P + Q) / 2) k := midpoint_pos_of_left hP hQ k hp
      have hgap : ∑ k, (P k * Real.log 2 - P k * Real.log (P k / ((P + Q) / 2) k)) = 0 := by
        rw [← klDivergence_sub_log_two hP, hk1, sub_self]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        sub_nonneg.mpr (kl_term_le_log_two (hP.nonneg k) (midpoint_pos_of_left hP hQ k)
          (midpoint_le_two_left hQ k)))).1 hgap
      have hterm := hz k (Finset.mem_univ k)
      rw [sub_eq_zero] at hterm
      have hlog : Real.log (P k / ((P + Q) / 2) k) = Real.log 2 := by
        rw [← mul_right_inj' hp.ne']
        exact hterm.symm
      have hratio : P k / ((P + Q) / 2) k = 2 :=
        Real.log_injOn_pos (Set.mem_Ioi.2 (div_pos hp hm)) (Set.mem_Ioi.2 (by norm_num)) hlog
      have h5 := (div_eq_iff hm.ne').1 hratio
      have h6 := two_mul_midpoint (P := P) (Q := Q) (k := k)
      linarith
  · intro h
    have hk1 := klDivergence_midpoint_eq_log_two_of_disjoint hP hQ h
    have hk2 := klDivergence_midpoint_eq_log_two_of_disjoint hQ hP (fun k => (h k).symm)
    have hk := two_mul_jsDivergence hP hQ
    rw [add_comm Q P] at hk2
    linarith

end Js


/-! ## Section 2: binomial padding of isolated atoms (Eq. (5)) -/

section Binomial

/-- The binomial mass function of Eq. (5), `b^{(p)}_m(k) = C(m, k) p^k (1 − p)^{m − k}`; it vanishes
for `k > m` because `m.choose k = 0`. -/
noncomputable def binomPdf (p : ℝ) (m k : ℕ) : ℝ := m.choose k * p ^ k * (1 - p) ^ (m - k)

/-- `b^{(p)}_m` is a probability distribution (the binomial theorem for `p + (1 − p) = 1`). -/
theorem binomPdf_sum (p : ℝ) (m : ℕ) : ∑ k ∈ Finset.range (m + 1), binomPdf p m k = 1 := by
  have h := add_pow p (1 - p) m
  calc ∑ k ∈ Finset.range (m + 1), binomPdf p m k
      = ∑ k ∈ Finset.range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) :=
        Finset.sum_congr rfl fun k _ => by simp only [binomPdf]; ring
    _ = (p + (1 - p)) ^ m := h.symm
    _ = 1 := by rw [show p + (1 - p) = (1 : ℝ) by ring, one_pow]

theorem binomPdf_eq_zero_of_lt (p : ℝ) {m k : ℕ} (h : m < k) : binomPdf p m k = 0 := by
  simp [binomPdf, Nat.choose_eq_zero_of_lt h]

theorem binomPdf_mul (p : ℝ) {a b n k : ℕ} (hk : k ≤ n) :
    binomPdf p a k * binomPdf p b (n - k)
      = a.choose k * b.choose (n - k) * p ^ n * (1 - p) ^ (a - k + (b - (n - k))) := by
  have h1 : k + (n - k) = n := Nat.add_sub_cancel' hk
  have hp : p ^ k * p ^ (n - k) = p ^ n := by rw [← pow_add, h1]
  have hq : (1 - p) ^ (a - k) * (1 - p) ^ (b - (n - k))
      = (1 - p) ^ (a - k + (b - (n - k))) := by rw [← pow_add]
  calc binomPdf p a k * binomPdf p b (n - k)
      = a.choose k * b.choose (n - k) * (p ^ k * p ^ (n - k))
          * ((1 - p) ^ (a - k) * (1 - p) ^ (b - (n - k))) := by
        simp only [binomPdf]; ring
    _ = a.choose k * b.choose (n - k) * p ^ n * (1 - p) ^ (a - k + (b - (n - k))) := by
      rw [hp, hq]

/-- Vandermonde's convolution law `Bin(a) ∗ Bin(b) = Bin(a + b)` for the binomial histograms of
Eq. (5): `ΔN` non-interacting atoms added to `N_i` independent atoms give back the histogram of
`N_i + ΔN` independent atoms. -/
theorem binomPdf_conv (p : ℝ) (a b n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), binomPdf p a k * binomPdf p b (n - k) = binomPdf p (a + b) n := by
  have hv : ∑ k ∈ Finset.range (n + 1), a.choose k * b.choose (n - k) = (a + b).choose n := by
    rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  by_cases hn : n ≤ a + b
  · calc ∑ k ∈ Finset.range (n + 1), binomPdf p a k * binomPdf p b (n - k)
        = ∑ k ∈ Finset.range (n + 1),
            a.choose k * b.choose (n - k) * p ^ n * (1 - p) ^ (a + b - n) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          by_cases hka : k ≤ a
          · by_cases hkb : n - k ≤ b
            · have he : a - k + (b - (n - k)) = a + b - n := by omega
              rw [binomPdf_mul p hkn, he]
            · simp only [binomPdf, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkb), Nat.cast_zero,
                zero_mul, mul_zero]
          · simp only [binomPdf, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hka), Nat.cast_zero,
                zero_mul]
      _ = (a + b).choose n * p ^ n * (1 - p) ^ (a + b - n) := by
          rw [← hv]
          simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_mul]
      _ = binomPdf p (a + b) n := rfl
  · have hn' : a + b < n := Nat.lt_of_not_ge hn
    rw [binomPdf, Nat.choose_eq_zero_of_lt hn', Nat.cast_zero]
    simp
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hka : k ≤ a
    · have hkb : b < n - k := by
        have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        omega
      rw [binomPdf_eq_zero_of_lt p hkb, mul_zero]
    · rw [binomPdf_eq_zero_of_lt p (Nat.lt_of_not_ge hka), zero_mul]

theorem binomPdf_one_one (p : ℝ) : binomPdf p 1 1 = p := by
  simp [binomPdf, Nat.choose_self]

theorem binomPdf_one_zero (p : ℝ) : binomPdf p 1 0 = 1 - p := by
  simp [binomPdf]

/-- Erratum `e001`: Eq. (5) gives probability `p` to one excitation of the added isolated atom,
whereas the sentence following Eq. (5) gives `1 − p` to `|1⟩`; both readings agree only at
`p = 1/2`. -/
theorem binomPdf_one_one_eq_one_sub_iff (p : ℝ) : binomPdf p 1 1 = 1 - p ↔ p = 1 / 2 := by
  simp only [binomPdf_one_one]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

end Binomial

/-! ## Section 3: the quantum evolution kernel (Eq. (4)) and kernel matrices -/

section Qek

variable {n : Type*} [Fintype n] {P Q : n → ℝ}

/-- The quantum evolution kernel of Eq. (4), `K(P, Q) = exp(−JS(P, Q))`. -/
noncomputable def qekKernel (P Q : n → ℝ) : ℝ := Real.exp (-jsDivergence P Q)

theorem qekKernel_pos (P Q : n → ℝ) : 0 < qekKernel P Q := Real.exp_pos _

theorem qekKernel_symm (P Q : n → ℝ) : qekKernel P Q = qekKernel Q P := by
  simp only [qekKernel, jsDivergence_symm]

theorem qekKernel_le_one (hP : IsDist P) (hQ : IsDist Q) : qekKernel P Q ≤ 1 := by
  rw [qekKernel, Real.exp_le_one_iff, neg_nonpos]
  exact jsDivergence_nonneg hP hQ

theorem qekKernel_self (hP : IsDist P) : qekKernel P P = 1 := by
  rw [qekKernel, jsDivergence_self hP, neg_zero, Real.exp_zero]

theorem qekKernel_eq_one_iff (hP : IsDist P) (hQ : IsDist Q) : qekKernel P Q = 1 ↔ P = Q := by
  rw [qekKernel]
  constructor
  · intro h
    have h0 : -jsDivergence P Q = 0 := Real.exp_injective (h.trans Real.exp_zero.symm)
    exact (jsDivergence_eq_zero_iff hP hQ).1 (neg_eq_zero.1 h0)
  · rintro rfl
    rw [jsDivergence_self hP, neg_zero, Real.exp_zero]

theorem qekKernel_lt_one_of_ne (hP : IsDist P) (hQ : IsDist Q) (h : P ≠ Q) : qekKernel P Q < 1 := by
  have h1 := qekKernel_le_one hP hQ
  have h2 : qekKernel P Q ≠ 1 := fun he => h ((qekKernel_eq_one_iff hP hQ).1 he)
  exact lt_of_le_of_ne h1 h2

theorem qekKernel_disjoint (hP : IsDist P) (hQ : IsDist Q) (hd : ∀ k, P k = 0 ∨ Q k = 0) :
    qekKernel P Q = 1 / 2 := by
  rw [qekKernel, (jsDivergence_eq_log_two_iff hP hQ).2 hd, Real.exp_neg,
    Real.exp_log (by norm_num)]
  ring

/-- Quadratic form `xᵀ K x = Σ_{i,j} x_i K_{ij} x_j` of a real square matrix. -/
noncomputable def quadForm {m : Type*} [Fintype m] (K : Matrix m m ℝ) (x : m → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * K i j * x j

/-- The kernel matrix `K_{ij} = κ(v_i, v_j)` of a kernel `κ` on a finite sample `v`. -/
noncomputable def kerMat {m : ℕ} {Ω : Type*} (κ : Ω → Ω → ℝ) (v : Fin m → Ω) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => κ (v i) (v j)

theorem kerMat_apply {m : ℕ} {Ω : Type*} (κ : Ω → Ω → ℝ) (v : Fin m → Ω) (i j : Fin m) :
    kerMat κ v i j = κ (v i) (v j) := rfl

/-- A real kernel is positive semidefinite when all its finite kernel matrices are. -/
def KernelPSD {Ω : Type*} (κ : Ω → Ω → ℝ) : Prop :=
  ∀ (m : ℕ) (v : Fin m → Ω), (kerMat κ v).PosSemidef

theorem quadForm_eq_dotProduct {m : Type*} [Fintype m] [DecidableEq m] (K : Matrix m m ℝ)
    (x : m → ℝ) : quadForm K x = dotProduct (star x) (Matrix.mulVec K x) := by
  simp only [quadForm, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc]

theorem posSemidef_iff_quadForm {m : Type*} [Fintype m] [DecidableEq m] {K : Matrix m m ℝ} :
    K.PosSemidef ↔ K.IsHermitian ∧ ∀ x : m → ℝ, 0 ≤ quadForm K x := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  simp only [quadForm_eq_dotProduct]

/-- Erratum `e002`: for two coincident histograms the QEK matrix is `[[1, 1], [1, 1]]`, which is
singular; the kernel of Eq. (4) is therefore not *always positive definite*. -/
theorem qekKernelMat_det_coincident (hP : IsDist P) :
    (kerMat (fun R S : n → ℝ => qekKernel R S) (fun _ : Fin 2 => P)).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [kerMat_apply, qekKernel_self hP]
  ring

theorem qekKernelMat_not_isUnit_coincident (hP : IsDist P) :
    ¬ IsUnit (kerMat (fun R S : n → ℝ => qekKernel R S) (fun _ : Fin 2 => P)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, qekKernelMat_det_coincident hP]
  simp

/-- Erratum `e004`: for two distinct histograms the `2 × 2` QEK matrix has determinant
`1 − K(P, Q)² > 0`, so `(K₁)⁻¹` in Eq. (7) exists; for coincident histograms it does not. -/
theorem qekKernelMat_det_pair (hP : IsDist P) (hQ : IsDist Q) :
    (kerMat (fun R S : n → ℝ => qekKernel R S) (![P, Q] : Fin 2 → n → ℝ)).det
      = 1 - qekKernel P Q ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [kerMat_apply, Matrix.cons_val_zero, Matrix.cons_val_one, qekKernel_self hP,
    qekKernel_self hQ, qekKernel_symm Q P]
  ring

theorem qekKernelMat_det_pair_pos (hP : IsDist P) (hQ : IsDist Q) (h : P ≠ Q) :
    0 < (kerMat (fun R S : n → ℝ => qekKernel R S) (![P, Q] : Fin 2 → n → ℝ)).det := by
  rw [qekKernelMat_det_pair hP hQ]
  have hk := qekKernel_lt_one_of_ne hP hQ h
  have hpos := qekKernel_pos P Q
  nlinarith [mul_pos (sub_pos.mpr hk) (add_pos hpos zero_lt_one)]

end Qek

/-! ## Section 4: the size-compensated kernel (Eq. (6)) -/

section Padding

/-- Eq. (6): the histogram of a graph enlarged from `a` to `b ≥ a` atoms when the `b − a` additional
atoms are isolated and excited independently with probability `p`,
`P̃(i) = Σ_{k ≤ i} P(k) b^{(p)}_{b − a}(i − k)`, i.e. the convolution `P ∗ b^{(p)}_{b − a}`. -/
noncomputable def padHist {a : ℕ} (P : Fin a → ℝ) (b : ℕ) (_h : a ≤ b) (p : ℝ) : Fin b → ℝ :=
  fun i => ∑ k : Fin a, if (k : ℕ) ≤ (i : ℕ) then P k * binomPdf p (b - a) ((i : ℕ) - (k : ℕ)) else 0

theorem padHist_self {a : ℕ} (P : Fin a → ℝ) (h : a ≤ a) (p : ℝ) : padHist P a h p = P := by
  funext i
  have hz : ∀ k : Fin a, k ≠ i →
      (if (k : ℕ) ≤ (i : ℕ) then P k * binomPdf p (a - a) ((i : ℕ) - (k : ℕ)) else 0) = 0 := by
    intro k hk
    by_cases hki : (k : ℕ) ≤ (i : ℕ)
    · have hne : (i : ℕ) - (k : ℕ) ≠ 0 := by
        intro he
        exact hk (Fin.ext (by omega))
      simp [binomPdf, Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hne)]
    · simp [hki]
  show (∑ k : Fin a, if (k : ℕ) ≤ (i : ℕ) then P k * binomPdf p (a - a) ((i : ℕ) - (k : ℕ)) else 0)
    = P i
  rw [Finset.sum_eq_single i (fun k _ hk => hz k hk) (fun hi => absurd (Finset.mem_univ i) hi)]
  simp [binomPdf]

/-- Eq. (6): the size-compensated kernel `K_conv(P, Q) = exp(−JS(P̃, Q))` between the histogram
`P : Fin a → ℝ` of the smaller graph and the histogram `Q : Fin b → ℝ` of the larger one, `a ≤ b`. -/
noncomputable def kconvKernel (p : ℝ) {a b : ℕ} (h : a ≤ b) (P : Fin a → ℝ) (Q : Fin b → ℝ) : ℝ :=
  qekKernel (padHist P b h p) Q

/-- Eq. (6) as a kernel on graphs `G = (N + 1, P)`; the smaller histogram is padded up to the
larger size. -/
noncomputable def kconvGraphKernel (p : ℝ) (G H : (a : ℕ) × (Fin a → ℝ)) : ℝ :=
  if h : G.1 ≤ H.1 then kconvKernel p h G.2 H.2 else kconvKernel p (Nat.lt_of_not_ge h).le H.2 G.2

theorem kconvGraphKernel_apply_le (p : ℝ) (G H : (a : ℕ) × (Fin a → ℝ)) (h : G.1 ≤ H.1) :
    kconvGraphKernel p G H = kconvKernel p h G.2 H.2 := by
  simp only [kconvGraphKernel, dite_eq_left h]

theorem kconvGraphKernel_apply_gt (p : ℝ) (G H : (a : ℕ) × (Fin a → ℝ)) (h : H.1 < G.1) :
    kconvGraphKernel p G H = kconvKernel p h.le H.2 G.2 := by
  have h' : ¬ G.1 ≤ H.1 := by omega
  rw [kconvGraphKernel, dite_eq_right h']

/-- The `e003` sample: histograms `P₁ = (1, 0)`, `P₂ = (0, 1)` of one-atom graphs and
`P₃ = (½, ½, 0)` of a two-atom graph. -/
noncomputable def sampleP1 : Fin 2 → ℝ := ![1, 0]
noncomputable def sampleP2 : Fin 2 → ℝ := ![0, 1]
noncomputable def sampleP3 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

theorem sampleP1_dist : IsDist sampleP1 := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [sampleP1]
  · simp only [sampleP1, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

theorem sampleP2_dist : IsDist sampleP2 := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [sampleP2]
  · simp only [sampleP2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

theorem sampleP3_dist : IsDist sampleP3 := by
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [sampleP3]
  · simp only [sampleP3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num

theorem padHist_sampleP1 : padHist sampleP1 3 (by norm_num) (1 / 2) = sampleP3 := by
  funext i
  fin_cases i <;>
    simp only [padHist, sampleP1, sampleP3, binomPdf, Fin.sum_univ_two] <;>
    norm_num

theorem padHist_sampleP2 : padHist sampleP2 3 (by norm_num) (1 / 2) = ![0, 1 / 2, 1 / 2] := by
  funext i
  fin_cases i <;>
    simp only [padHist, sampleP2, binomPdf, Fin.sum_univ_two] <;>
    norm_num

theorem kconvKernel_sampleP1_sampleP3 :
    kconvKernel (1 / 2) (by norm_num) sampleP1 sampleP3 = 1 := by
  simp only [kconvKernel, padHist_sampleP1]
  exact qekKernel_self sampleP3_dist

theorem qekKernel_sampleP1_sampleP2 : qekKernel sampleP1 sampleP2 = 1 / 2 := by
  refine qekKernel_disjoint sampleP1_dist sampleP2_dist fun k => ?_
  fin_cases k <;> simp [sampleP1, sampleP2]

theorem entropy_quarter_half_quarter :
    entropy (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) = 3 / 2 * Real.log 2 := by
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  have hl4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.log_pow, hl]
    ring
  simp only [entropy, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hl, hl4]
  ring

theorem entropy_zero_half_half : entropy (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) = Real.log 2 := by
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  simp only [entropy, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hl]
  ring

theorem entropy_half_half_zero : entropy (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) = Real.log 2 := by
  have hl : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
  simp only [entropy, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hl]
  ring

theorem jsDivergence_half_shift :
    jsDivergence (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) (![1 / 2, 1 / 2, 0]) = Real.log 2 / 2 := by
  have hM : ((![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) + ![1 / 2, 1 / 2, 0]) / 2
      = ![1 / 4, 1 / 2, 1 / 4] := by
    funext i
    fin_cases i <;> simp only [midpoint_apply] <;> norm_num
  rw [jsDivergence, hM, entropy_quarter_half_quarter, entropy_zero_half_half,
    entropy_half_half_zero]
  ring

theorem kconvKernel_sampleP2_sampleP3 :
    kconvKernel (1 / 2) (by norm_num) sampleP2 sampleP3 = Real.exp (-(Real.log 2 / 2)) := by
  simp only [kconvKernel, padHist_sampleP2]
  simp only [sampleP3]
  rw [qekKernel, jsDivergence_half_shift]

theorem exp_half_log_two_gt : 2 / 3 < Real.exp (-(Real.log 2 / 2)) := by
  have h1 : Real.log 2 < 2 * Real.log (3 / 2) := by
    rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hl : Real.log 3 = Real.log (3 / 2) + Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  have h2 : Real.log (2 / 3) < -(Real.log 2 / 2) := by
    rw [Real.log_div (by norm_num) (by norm_num), hl]
    linarith
  calc 2 / 3 = Real.exp (Real.log (2 / 3)) := (Real.exp_log (by norm_num)).symm
    _ < Real.exp (-(Real.log 2 / 2)) := Real.exp_strictMono h2

/-- The kernel matrix of Eq. (6) on the sample `(G₁, G₂, G₃)`, parametrised by the off-diagonal
entry `c = K_conv(G₂, G₃)`. -/
noncomputable def sampleKconv (c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1 / 2, 1; 1 / 2, 1, c; 1, c, 1]

/-- The three graphs of the `e003` sample, `G_i = (N_i + 1, P_i)`. -/
noncomputable def sampleGraphs : Fin 3 → (a : ℕ) × (Fin a → ℝ) :=
  ![⟨2, sampleP1⟩, ⟨2, sampleP2⟩, ⟨3, sampleP3⟩]

theorem sampleKconv_det (c : ℝ) : (sampleKconv c).det = -(c - 1 / 2) ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [sampleKconv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem sampleKconv_quadForm (c : ℝ) :
    quadForm (sampleKconv c) (![3, 1, -3] : Fin 3 → ℝ) = 4 - 6 * c := by
  simp only [quadForm, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sampleKconv, Matrix.of_apply]
  ring

theorem sampleKconv_not_posSemidef (c : ℝ) (hc : 2 / 3 < c) : ¬ (sampleKconv c).PosSemidef := by
  rw [posSemidef_iff_quadForm]
  rintro ⟨-, hq⟩
  have h := hq (![3, 1, -3] : Fin 3 → ℝ)
  rw [sampleKconv_quadForm] at h
  linarith

theorem kconvGraphKernel_mat :
    kerMat (kconvGraphKernel (1 / 2)) sampleGraphs
      = sampleKconv (Real.exp (-(Real.log 2 / 2))) := by
  refine Matrix.ext ?_
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  refine ⟨?_, ?_, ?_⟩ <;> refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [kerMat_apply, sampleGraphs, sampleKconv, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | (rw [kconvGraphKernel_apply_le (1 / 2) ⟨2, sampleP1⟩ ⟨2, sampleP1⟩ (le_refl 2), kconvKernel, padHist_self]; exact qekKernel_self sampleP1_dist)
    | (rw [kconvGraphKernel_apply_le (1 / 2) ⟨2, sampleP2⟩ ⟨2, sampleP2⟩ (le_refl 2), kconvKernel, padHist_self]; exact qekKernel_self sampleP2_dist)
    | (rw [kconvGraphKernel_apply_le (1 / 2) ⟨3, sampleP3⟩ ⟨3, sampleP3⟩ (le_refl 3), kconvKernel, padHist_self]; exact qekKernel_self sampleP3_dist)
    | (rw [kconvGraphKernel_apply_le (1 / 2) ⟨2, sampleP1⟩ ⟨2, sampleP2⟩ (le_refl 2), kconvKernel, padHist_self]; exact qekKernel_sampleP1_sampleP2)
    | (rw [kconvGraphKernel_apply_le (1 / 2) ⟨2, sampleP2⟩ ⟨2, sampleP1⟩ (le_refl 2), kconvKernel, padHist_self, qekKernel_symm]; exact qekKernel_sampleP1_sampleP2)
    | (rw [kconvGraphKernel_apply_le (1 / 2) ⟨2, sampleP1⟩ ⟨3, sampleP3⟩ (by decide)]; exact kconvKernel_sampleP1_sampleP3)
    | (rw [kconvGraphKernel_apply_le (1 / 2) ⟨2, sampleP2⟩ ⟨3, sampleP3⟩ (by decide)]; exact kconvKernel_sampleP2_sampleP3)
    | (rw [kconvGraphKernel_apply_gt (1 / 2) ⟨3, sampleP3⟩ ⟨2, sampleP1⟩ (by decide)]; exact kconvKernel_sampleP1_sampleP3)
    | (rw [kconvGraphKernel_apply_gt (1 / 2) ⟨3, sampleP3⟩ ⟨2, sampleP2⟩ (by decide)]; exact kconvKernel_sampleP2_sampleP3)

/-- Erratum `e003`: the size-compensated kernel of Eq. (6) is not positive semidefinite. On the
three graphs of sizes `1, 1, 2` with histograms `(1, 0)`, `(0, 1)`, `(½, ½, 0)` and `p = ½` the
kernel matrix has determinant `−(c − ½)² < 0` for `c = exp(−½ log 2) > 2/3`, and the vector
`(3, 1, −3)` has the negative quadratic form `4 − 6c`. -/
theorem kconvGraphKernel_not_KernelPSD : ¬ KernelPSD (kconvGraphKernel (1 / 2)) := by
  intro h
  have hmat := h 3 sampleGraphs
  rw [kconvGraphKernel_mat] at hmat
  exact sampleKconv_not_posSemidef _ exp_half_log_two_gt hmat

theorem sampleKconv_det_neg :
    (sampleKconv (Real.exp (-(Real.log 2 / 2)))).det < 0 := by
  rw [sampleKconv_det]
  have hpos : 0 < Real.exp (-(Real.log 2 / 2)) - 1 / 2 := by linarith [exp_half_log_two_gt]
  have := sq_pos_of_pos hpos
  linarith

end Padding

/-! ## Section 5: the size kernel (§III.D, Fig. 4c) is positive semidefinite -/

section SizeKernel

/-- The size kernel of §III.D (Fig. 4c), `K_size(x, y) = exp(−γ (x − y)²)`. -/
noncomputable def sizeKernel (γ x y : ℝ) : ℝ := Real.exp (-γ * (x - y) ^ 2)

/-- Partial sums of the exponential series, `E_N(z) = ∑_{n < N} z^n / n!`. -/
noncomputable def expPartial (N : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, z ^ n / (Nat.factorial n : ℝ)

theorem tendsto_expPartial (z : ℝ) :
    Filter.Tendsto (fun N => expPartial N z) Filter.atTop (nhds (Real.exp z)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp z).tendsto_sum_nat

theorem sum_mul_sq_swap {m : Type*} [Fintype m] (w v : m → ℝ) (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, f n * ((∑ i, w i * v i ^ n) * (∑ i, w i * v i ^ n))
      = ∑ i, ∑ j, ∑ n ∈ Finset.range N, f n * (w i * v i ^ n) * (w j * v j ^ n) := by
  have key : ∀ n, f n * ((∑ i, w i * v i ^ n) * (∑ i, w i * v i ^ n))
      = ∑ i, ∑ j, f n * (w i * v i ^ n) * (w j * v j ^ n) := by
    intro n
    rw [← mul_assoc]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun n _ => key n, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- The size kernel is positive semidefinite for `γ ≥ 0`: expanding
`exp(−γ(x − y)²) = exp(−γx²) exp(−γy²) exp(2γxy)` and the last factor as a power series writes
every quadratic form as a limit of sums `Σ_n (2γ)^n / n! · (Σ_i c_i e^{−γ x_i²} x_i^n)² ≥ 0`. -/
theorem sizeKernel_posSemidef {γ : ℝ} (hγ : 0 ≤ γ) {m : ℕ} (v : Fin m → ℝ) :
    (kerMat (sizeKernel γ) v).PosSemidef := by
  rw [posSemidef_iff_quadForm]
  constructor
  · show Matrix.conjTranspose (kerMat (sizeKernel γ) v) = kerMat (sizeKernel γ) v
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, kerMat_apply, sizeKernel]
    congr 1
    ring
  · intro c
    have hentry : ∀ i j : Fin m, sizeKernel γ (v i) (v j)
        = Real.exp (-γ * v i ^ 2) * Real.exp (-γ * v j ^ 2) * Real.exp (2 * γ * (v i * v j)) := by
      intro i j
      rw [sizeKernel,
        show -γ * (v i - v j) ^ 2 = -γ * v i ^ 2 + (-γ * v j ^ 2) + 2 * γ * (v i * v j) by ring,
        Real.exp_add, Real.exp_add]
    have hquad : quadForm (kerMat (sizeKernel γ) v) c
        = ∑ i, ∑ j, (c i * Real.exp (-γ * v i ^ 2)) * (c j * Real.exp (-γ * v j ^ 2))
            * Real.exp (2 * γ * (v i * v j)) := by
      simp only [quadForm, kerMat_apply, hentry]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hsum : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, (2 * γ) ^ n / (Nat.factorial n : ℝ)
            * ((∑ i, (c i * Real.exp (-γ * v i ^ 2)) * v i ^ n)
                * (∑ i, (c i * Real.exp (-γ * v i ^ 2)) * v i ^ n))
          = ∑ i, ∑ j, (c i * Real.exp (-γ * v i ^ 2)) * (c j * Real.exp (-γ * v j ^ 2))
              * expPartial N (2 * γ * (v i * v j)) := by
      intro N
      rw [sum_mul_sq_swap (fun i => c i * Real.exp (-γ * v i ^ 2)) v (fun n => (2 * γ) ^ n / (Nat.factorial n : ℝ)) N]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [expPartial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [div_mul_eq_mul_div, mul_pow]
      ring
    have hnn : ∀ N : ℕ, 0 ≤ ∑ n ∈ Finset.range N,
        (2 * γ) ^ n / (Nat.factorial n : ℝ)
            * ((∑ i, (c i * Real.exp (-γ * v i ^ 2)) * v i ^ n)
                * (∑ i, (c i * Real.exp (-γ * v i ^ 2)) * v i ^ n)) := by
      intro N
      refine Finset.sum_nonneg fun n _ => ?_
      exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (by norm_num) hγ) n)
        (Nat.cast_nonneg _)) (mul_self_nonneg _)
    have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin m)) fun j _ =>
        (tendsto_expPartial (2 * γ * (v i * v j))).const_mul
          ((c i * Real.exp (-γ * v i ^ 2)) * (c j * Real.exp (-γ * v j ^ 2)))
    have hle := ge_of_tendsto' hlim (fun N => (hsum N) ▸ hnn N)
    rw [hquad]
    exact hle

theorem sizeKernel_KernelPSD {γ : ℝ} (hγ : 0 ≤ γ) : KernelPSD (sizeKernel γ) :=
  fun _ v => sizeKernel_posSemidef hγ v

end SizeKernel

end QatlibQuantumMachineLearning.Papers.GraphQFM22
