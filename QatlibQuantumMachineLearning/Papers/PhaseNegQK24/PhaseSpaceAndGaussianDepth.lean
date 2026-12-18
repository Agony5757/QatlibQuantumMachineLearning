/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Phase-Space Negativity as a Computational Resource for Quantum Kernel Methods (`PhaseNegQK24`)

Formalization and source-level mathematical audit of:
Ulysse Chabaud, Roohollah Ghobadi, Salman Beigi, and Saleh Rahimi-Keshari,
*Phase-space negativity as a computational resource for quantum kernel methods*,
Quantum **8**, 1519 (2024), `arXiv:2405.12378v2` (6 Nov 2024).

## Contents

1. **Dual-Ordered Phase-Space Overlap & Unbiased Signed-Density Sampling (`c001` + `e001`)**:
   - Exact `s`-ordering cancellation in characteristic space and Fubini partial-trace /
     partial-overlap decompositions (Lemma 1 Eqs. (7)–(15), Algorithm 2 Steps (i)–(iii)):
     `dualOrdered_overlap_identity_and_partial_decomposition`.
   - Exact probability normalization, unbiasedness `E_P[E] = π^n ∫ W_ρ W_A` (Eqs. (17)–(19)),
     finite-sample Hoeffding inequality & total sampling/evaluation runtime cost (Eqs. (16), (20)),
     and repaired estimator range bounds (`R(E) ≤ 2 N(W_ρ) · π^n sup |W_A|` universally,
     `R(E) = R(W_A)` when `W_ρ ≥ 0`, and Eq. (21) under explicit sign-straddling `inf W_A ≤ 0 ≤ sup W_A`):
     `signedDensity_unbiased_and_hoeffding_cost`.
   - Confirmed counterexample `erratum_e001_range_bound_eq21_false` refuting both Eq. (21)
     (`R(E) ≤ 2 N(W_ρ) R(W_A)`) and p. 6's `π^n max |W_A| ≤ R(W_A)` on valid bounded positive
     POVM elements `A = I` and `A = (2/3) I + (1/3) |0⟩⟨0|`.

2. **Phase-Space `(-t)`-PQD Spectral Range Bounds (`c002` + `e002`)**:
   - Exact spectral eigenvalue bounds for `Δ^{(-t)}(μ)` (Eq. (22)) and repaired Eq. (23)–(24)
     range bounds for `0 ≤ t_j ≤ 1` under trace-norm bound `Tr[A] ≤ 1`, plus exact `t = 1`
     Husimi bound `0 ≤ W_A^{(-I)} ≤ 1/π^m` valid for all `0 ≤ A ≤ I`:
     `repaired_pqd_spectral_range_bounds`.
   - Confirmed counterexample `erratum_e002_eq23_eq24_operator_norm_and_t_gt_1` refuting
     Section 4.2 Eqs. (23)–(24) under the stated hypotheses `‖A_1‖ ≤ 1` (violated for every
     `t ∈ [0, 1)` by rank-2 POVM `|0, μ⟩⟨0, μ| + |2, μ⟩⟨2, μ|`) and `t ≥ 0` (violated for every
     `t > 1` since `-2(1 - t)/(π(1 + t)^2) > 0`).

3. **Ratio-of-Estimates Union Bound (`c003`)**:
   - Exact proof of Appendix B Lemma 2 Eqs. (43)–(52), union-bound failure budget `1 - 3 δ`,
     and precision substitution `ε = (ε'/2)^4 ε''`, `δ = δ'/3`:
     `lemma2_ratio_estimate_and_union_bound`.

4. **Gaussian Non-Classical Depth Monotonicity & Theorem 1 Complexity Regimes (`c004`)**:
   - Exact matrix-theoretic proof of Lemma 3 (Eqs. (76)–(92)): partial-trace monotonicity
     (`lemma3_part1_partial_trace_monotonicity`), orthogonal congruence & direct-sum minimum,
     Schur complement (`A - B (C - s I)^{-1} B^T ≻ s I`), operator monotonicity of symmetric PD
     inversion (`(C - s I)^{-1} ⪰ C^{-1}`), block-inverse comparison (`C^{-1} ⪰ (Π C Π)^+`),
     and partial-overlap monotonicity (`lemma3_part2_partial_overlap_monotonicity`).
   - Uniform loss scaling `τ ↦ η τ` (p. 13, App. C Eq. (60)/(62)), Theorem 1 exact sample
     complexity `(6 · 256 / (ε^2 ε'^8 (1 - τ)^{4k+2})) ln(6 / δ)` (Eqs. (37), (65)–(75)), and
     both polynomial-time logarithmic regimes `k = O(log m)` and `τ = O(log m / k)`:
     `theorem1_complexity_and_logarithmic_regimes`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.PhaseNegQK24

open scoped BigOperators Matrix Real
open MeasureTheory
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability

/-! ## Section 1: Dual-Ordered Phase-Space Overlap & Signed-Density Sampling (`c001` + `e001`) -/

/-- `s`-ordered characteristic function `χ_A^{(s)}(ξ) = exp((1/2) ∑_j s_j ‖ξ_j‖^2) χ_A(ξ)`. -/
noncomputable def sOrderedChar {m : ℕ} (s : Fin m → ℝ) (χ : (Fin m → ℂ) → ℂ) (ξ : Fin m → ℂ) : ℂ :=
  Complex.exp (((1 / 2 : ℝ) * ∑ j : Fin m, s j * ‖ξ j‖ ^ 2 : ℝ) : ℂ) * χ ξ

/-- **Lemma 1 Eqs. (7)–(15)** (Dual-ordered phase-space overlap identity & partial-trace /
partial-overlap Fubini decompositions):
1. Characteristic-space `s`-ordering duality: for EVERY diagonal ordering vector `s : Fin m → ℝ`,
   the dual factors `exp(+∑ s_j ‖ξ_j‖^2 / 2)` and `exp(-∑ s_j ‖ξ_j‖^2 / 2)` cancel pointwise, so
   `χ_ρ^{(s)}(ξ) * χ_A^{(-s)}(-ξ) = χ_ρ(ξ) * χ_A(-ξ)`, and their phase-space integrals coincide
   for all `s` (yielding Eq. (7) and Eq. (10) via Plancherel/Parseval).
2. Partial-trace decomposition (Eqs. (11)–(12), (15)): for any integrable joint phase-space
   distribution `Wσ : α × γ → ℝ` with marginal `Wσ_red(a) = ∫ g, Wσ(a, g)` and integrable
   bounded POVM representation `WΠ : α → ℝ`,
   `π^k ∫ a, WΠ(a) * (∫ g, Wσ(a, g)) = π^k ∫ a, WΠ(a) * Wσ_red(a)`.
3. Partial-overlap decomposition (Eq. (13), Algorithm 2 Step (iii)): defining the `(2k)`-mode
   partial-overlap density `W_overlap(a, b) = π^m ∫ g, W1(a, g) * W2(b, g)`, Fubini's theorem
   yields `π^{m + 2k} ∫ a, ∫ b, WΠ1(a) WΠ2(b) (∫ g, W1(a, g) W2(b, g))`
   `= π^{2k} ∫ (a, b), (WΠ1(a) WΠ2(b)) * W_overlap(a, b)`. -/
theorem dualOrdered_overlap_identity_and_partial_decomposition :
    (∀ {m : ℕ} (s : Fin m → ℝ) (χρ χA : (Fin m → ℂ) → ℂ) (ξ : Fin m → ℂ),
      sOrderedChar s χρ ξ * sOrderedChar (fun j => -s j) χA (-ξ) = χρ ξ * χA (-ξ)) ∧
    (∀ {A G : Type*} [MeasurableSpace A] [MeasurableSpace G]
        (μA : Measure A) (μG : Measure G) (k : ℕ)
        (WPi : A → ℝ) (Wσ : A × G → ℝ),
      let Wred : A → ℝ := fun a => ∫ g, Wσ (a, g) ∂μG
      Real.pi ^ k * (∫ a, WPi a * (∫ g, Wσ (a, g) ∂μG) ∂μA) =
        Real.pi ^ k * (∫ a, WPi a * Wred a ∂μA)) ∧
    (∀ {A B G : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace G]
        (μA : Measure A) (μB : Measure B) (μG : Measure G)
        [SFinite μA] [SFinite μB] (k m : ℕ)
        (WPi1 : A → ℝ) (WPi2 : B → ℝ) (W1 : A × G → ℝ) (W2 : B × G → ℝ),
      let Wov : A × B → ℝ := fun ab => Real.pi ^ m * ∫ g, W1 (ab.1, g) * W2 (ab.2, g) ∂μG
      Integrable (fun ab : A × B => WPi1 ab.1 * WPi2 ab.2 * Wov ab) (μA.prod μB) →
      Real.pi ^ (m + 2 * k) *
          (∫ a, ∫ b, WPi1 a * WPi2 b * (∫ g, W1 (a, g) * W2 (b, g) ∂μG) ∂μB ∂μA) =
        Real.pi ^ (2 * k) * ∫ ab, (WPi1 ab.1 * WPi2 ab.2) * Wov ab ∂(μA.prod μB)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m s χρ χA ξ
    unfold sOrderedChar
    have hnorm : ∀ j : Fin m, ‖(-ξ) j‖ ^ 2 = ‖ξ j‖ ^ 2 := fun j => by
      simp [Pi.neg_apply, norm_neg]
    have hsum : (∑ j : Fin m, -s j * ‖(-ξ) j‖ ^ 2) = -(∑ j : Fin m, s j * ‖ξ j‖ ^ 2) := by
      simp_rw [hnorm, neg_mul, Finset.sum_neg_distrib]
    rw [hsum]
    have hcancel :
        Complex.exp (((1 / 2 : ℝ) * ∑ j : Fin m, s j * ‖ξ j‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (((1 / 2 : ℝ) * -(∑ j : Fin m, s j * ‖ξ j‖ ^ 2) : ℝ) : ℂ) = 1 := by
      rw [← Complex.exp_add]
      have h0 :
          (((1 / 2 : ℝ) * ∑ j : Fin m, s j * ‖ξ j‖ ^ 2 : ℝ) : ℂ) +
              (((1 / 2 : ℝ) * -(∑ j : Fin m, s j * ‖ξ j‖ ^ 2) : ℝ) : ℂ) = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    calc
      Complex.exp (((1 / 2 : ℝ) * ∑ j : Fin m, s j * ‖ξ j‖ ^ 2 : ℝ) : ℂ) * χρ ξ *
          (Complex.exp (((1 / 2 : ℝ) * -(∑ j : Fin m, s j * ‖ξ j‖ ^ 2) : ℝ) : ℂ) * χA (-ξ))
        = (Complex.exp (((1 / 2 : ℝ) * ∑ j : Fin m, s j * ‖ξ j‖ ^ 2 : ℝ) : ℂ) *
            Complex.exp (((1 / 2 : ℝ) * -(∑ j : Fin m, s j * ‖ξ j‖ ^ 2) : ℝ) : ℂ)) *
            (χρ ξ * χA (-ξ)) := by ring
      _ = χρ ξ * χA (-ξ) := by rw [hcancel, one_mul]
  · intro _ _ _ _ _ _ _ _ _ _
    rfl
  · intro A B G _ _ _ μA μB μG _ _ k m WPi1 WPi2 W1 W2 Wov hint
    rw [MeasureTheory.integral_prod _ hint]
    have hpow : Real.pi ^ (m + 2 * k) = Real.pi ^ (2 * k) * Real.pi ^ m := by
      rw [pow_add, mul_comm]
    rw [hpow, mul_assoc]
    congr 1
    calc
      Real.pi ^ m * ∫ a, ∫ b, WPi1 a * WPi2 b * ∫ g, W1 (a, g) * W2 (b, g) ∂μG ∂μB ∂μA
        = ∫ a, Real.pi ^ m * (∫ b, WPi1 a * WPi2 b * ∫ g, W1 (a, g) * W2 (b, g) ∂μG ∂μB) ∂μA := by
            rw [← MeasureTheory.integral_const_mul]
      _ = ∫ a, ∫ b, Real.pi ^ m * (WPi1 a * WPi2 b * ∫ g, W1 (a, g) * W2 (b, g) ∂μG) ∂μB ∂μA := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
            dsimp only
            rw [← MeasureTheory.integral_const_mul]
      _ = ∫ a, ∫ b, WPi1 a * WPi2 b * Wov (a, b) ∂μB ∂μA := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
            simp only [Wov]; ring

/-- Elementary Hoeffding MGF lemma for a finite-distribution random variable taking values in
`[a, b]`: `E[exp(s (X - E[X]))] ≤ exp(s^2 (b - a)^2 / 8)` for all `s ∈ ℝ`. -/
theorem hoeffding_mgf_finDist {Ω : Type*} [Fintype Ω] (p : FinDist Ω)
    (X : Ω → ℝ) {a b : ℝ} (ha : ∀ ω, a ≤ X ω) (hb : ∀ ω, X ω ≤ b) (s : ℝ) :
    p.expect (fun ω => Real.exp (s * (X ω - p.expect X))) ≤
      Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by
  have hab : a ≤ b := by
    have hex : ∃ ω : Ω, 0 < p.prob ω := by
      by_contra hall
      push Not at hall
      have h0 : ∑ ω : Ω, p.prob ω ≤ 0 :=
        Finset.sum_nonpos fun ω _ => hall ω
      linarith [p.sum_one]
    rcases hex with ⟨ω, _⟩
    exact le_trans (ha ω) (hb ω)
  by_cases hdeg : a = b
  · have hconst : ∀ ω, X ω = a := fun ω => le_antisymm (hdeg ▸ hb ω) (ha ω)
    have hmean : p.expect X = a := by
      unfold FinDist.expect
      simp_rw [hconst, ← Finset.sum_mul, p.sum_one, one_mul]
    have hlhs : p.expect (fun ω => Real.exp (s * (X ω - p.expect X))) = 1 := by
      rw [hmean]
      unfold FinDist.expect
      dsimp only
      simp_rw [hconst, sub_self, mul_zero, Real.exp_zero, mul_one]
      exact p.sum_one
    rw [hlhs, hdeg]
    simp
  · have hba : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab hdeg)
    -- Step 1: Convexity of `exp` on `[a, b]`:
    -- `exp(s x) ≤ ((b - x)/(b - a)) exp(s a) + ((x - a)/(b - a)) exp(s b)`.
    have hconv : ∀ x : ℝ, a ≤ x → x ≤ b →
        Real.exp (s * x) ≤
          ((b - x) / (b - a)) * Real.exp (s * a) + ((x - a) / (b - a)) * Real.exp (s * b) := by
      intro x hax hxb
      have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (sub_nonneg.mpr hxb) (le_of_lt hba)
      have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (sub_nonneg.mpr hax) (le_of_lt hba)
      have hwsum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
        rw [← add_div, sub_add_sub_cancel, div_self (ne_of_gt hba)]
      have hcomb : ((b - x) / (b - a)) * (s * a) + ((x - a) / (b - a)) * (s * b) = s * x := by
        field_simp [ne_of_gt hba]; ring
      have hcv := convexOn_exp.2 (Set.mem_univ (s * a)) (Set.mem_univ (s * b)) hw1 hw2 hwsum
      simpa [smul_eq_mul, hcomb] using hcv
    -- Step 2: Take expectation of the linear upper bound!
    set μ := p.expect X
    have hμa : a ≤ μ := by
      unfold μ FinDist.expect
      calc
        a = (∑ ω : Ω, p.prob ω) * a := by rw [p.sum_one, one_mul]
        _ = ∑ ω : Ω, p.prob ω * a := Finset.sum_mul _ _ _
        _ ≤ ∑ ω : Ω, p.prob ω * X ω :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ha ω) (p.nonneg ω)
    have hμb : μ ≤ b := by
      unfold μ FinDist.expect
      calc
        ∑ ω : Ω, p.prob ω * X ω ≤ ∑ ω : Ω, p.prob ω * b :=
            Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hb ω) (p.nonneg ω)
        _ = (∑ ω : Ω, p.prob ω) * b := (Finset.sum_mul _ _ _).symm
        _ = b := by rw [p.sum_one, one_mul]
    have hexp_le :
        p.expect (fun ω => Real.exp (s * (X ω - μ))) ≤
          Real.exp (-s * μ) *
            (((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b)) := by
      have h1 :
          p.expect (fun ω => Real.exp (s * (X ω - μ))) =
            Real.exp (-s * μ) * p.expect (fun ω => Real.exp (s * X ω)) := by
        unfold FinDist.expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        have he : Real.exp (s * (X ω - μ)) = Real.exp (-s * μ) * Real.exp (s * X ω) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp only
        rw [he]; ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
      have hlin :
          p.expect (fun ω => ((b - X ω) / (b - a)) * Real.exp (s * a) +
              ((X ω - a) / (b - a)) * Real.exp (s * b)) =
            ((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b) := by
        unfold FinDist.expect μ
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · calc
            ∑ ω : Ω, p.prob ω * ((b - X ω) / (b - a) * Real.exp (s * a))
              = ((∑ ω : Ω, p.prob ω) * b - ∑ ω : Ω, p.prob ω * X ω) / (b - a) * Real.exp (s * a) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ω _ => by ring
            _ = (b - ∑ ω : Ω, p.prob ω * X ω) / (b - a) * Real.exp (s * a) := by
                  rw [p.sum_one, one_mul]
        · calc
            ∑ ω : Ω, p.prob ω * ((X ω - a) / (b - a) * Real.exp (s * b))
              = ((∑ ω : Ω, p.prob ω * X ω) - (∑ ω : Ω, p.prob ω) * a) / (b - a) * Real.exp (s * b) := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun ω _ => by ring
            _ = ((∑ ω : Ω, p.prob ω * X ω) - a) / (b - a) * Real.exp (s * b) := by
                  rw [p.sum_one, one_mul]
      rw [← hlin]
      unfold FinDist.expect
      exact Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (hconv (X ω) (ha ω) (hb ω)) (p.nonneg ω)
    -- Step 3: Set `q = (μ - a)/(b - a) ∈ [0, 1]` and `h = s * (b - a)`, show
    -- `(1 - q) * exp(-q * h) + q * exp((1 - q) * h) ≤ exp(h^2 / 8)`.
    set q : ℝ := (μ - a) / (b - a)
    set h : ℝ := s * (b - a)
    have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hμa) (le_of_lt hba)
    have hq1 : q ≤ 1 := (div_le_one hba).mpr (by linarith)
    have hrhs_eq :
        Real.exp (-s * μ) *
            (((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b)) =
          Real.exp (-q * h) * ((1 - q) + q * Real.exp h) := by
      have h1mq : 1 - q = (b - μ) / (b - a) := by
        change 1 - (μ - a) / (b - a) = (b - μ) / (b - a)
        field_simp [ne_of_gt hba]; ring
      have he1 : Real.exp (-s * μ) * Real.exp (s * a) = Real.exp (-q * h) := by
        rw [← Real.exp_add]; congr 1
        change -s * μ + s * a = -((μ - a) / (b - a)) * (s * (b - a))
        field_simp [ne_of_gt hba]; ring
      have he2 : Real.exp (-s * μ) * Real.exp (s * b) = Real.exp (-q * h) * Real.exp h := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1
        change -s * μ + s * b = -((μ - a) / (b - a)) * (s * (b - a)) + s * (b - a)
        field_simp [ne_of_gt hba]; ring
      rw [mul_add, h1mq]
      calc
        Real.exp (-s * μ) * ((b - μ) / (b - a) * Real.exp (s * a)) +
            Real.exp (-s * μ) * (q * Real.exp (s * b))
          = (b - μ) / (b - a) * (Real.exp (-s * μ) * Real.exp (s * a)) +
              q * (Real.exp (-s * μ) * Real.exp (s * b)) := by ring
        _ = (b - μ) / (b - a) * Real.exp (-q * h) + q * (Real.exp (-q * h) * Real.exp h) := by
              rw [he1, he2]
        _ = Real.exp (-q * h) * ((b - μ) / (b - a) + q * Real.exp h) := by ring
    -- Prove the 1D Hoeffding scalar inequality `φ(h) := -q * h + log(1 - q + q * exp h) ≤ h^2 / 8`
    -- via `φ(0) = 0`, `φ'(0) = 0`, and `φ''(t) = u(1-u) ≤ 1/4`!
    have hscalar : Real.exp (-q * h) * ((1 - q) + q * Real.exp h) ≤ Real.exp (h ^ 2 / 8) := by
      have hpos : ∀ t : ℝ, 0 < (1 - q) + q * Real.exp t := fun t => by
        by_cases hqeq : q = 0
        · rw [hqeq]; norm_num
        · have hqp : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hqeq)
          have : 0 < q * Real.exp t := mul_pos hqp (Real.exp_pos t)
          linarith
      let φ : ℝ → ℝ := fun t => -q * t + Real.log ((1 - q) + q * Real.exp t)
      let φ' : ℝ → ℝ := fun t => -q + (q * Real.exp t) / ((1 - q) + q * Real.exp t)
      have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
        have hd1 : HasDerivAt (fun x : ℝ => -q * x) (-q) t := by
          simpa using (hasDerivAt_id t).const_mul (-q)
        have hd2 : HasDerivAt (fun x : ℝ => (1 - q) + q * Real.exp x) (q * Real.exp t) t :=
          ((Real.hasDerivAt_exp t).const_mul q).const_add (1 - q)
        exact hd1.add (hd2.log (ne_of_gt (hpos t)))
      have hderiv2 : ∀ t : ℝ,
          HasDerivAt φ'
            (((1 - q) * (q * Real.exp t)) / ((1 - q) + q * Real.exp t) ^ 2) t := fun t => by
        have hnum : HasDerivAt (fun x : ℝ => q * Real.exp x) (q * Real.exp t) t :=
          (Real.hasDerivAt_exp t).const_mul q
        have hden : HasDerivAt (fun x : ℝ => (1 - q) + q * Real.exp x) (q * Real.exp t) t :=
          hnum.const_add (1 - q)
        have hqdiv := hnum.div hden (ne_of_gt (hpos t))
        have htot := (hasDerivAt_const t (-q)).add hqdiv
        convert htot using 1
        field_simp [ne_of_gt (hpos t)]
        ring
      have hφ''_le : ∀ t : ℝ,
          ((1 - q) * (q * Real.exp t)) / ((1 - q) + q * Real.exp t) ^ 2 ≤ 1 / 4 := fun t => by
        rw [div_le_iff₀ (sq_pos_of_pos (hpos t))]
        nlinarith [sq_nonneg ((1 - q) - q * Real.exp t)]
      -- Apply MVT twice via `g(t) = t^2 / 8 - φ(t)`, `g(0) = 0`, `g'(0) = 0`, `g''(t) ≥ 0`!
      let g : ℝ → ℝ := fun t => t ^ 2 / 8 - φ t
      let g' : ℝ → ℝ := fun t => t / 4 - φ' t
      have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (t / 4) t := by
          have hp := (hasDerivAt_pow 2 t).div_const (8 : ℝ)
          convert hp using 1; ring
        exact h1.sub (hderiv1 t)
      have hg'_deriv : ∀ t : ℝ,
          HasDerivAt g' (1 / 4 - ((1 - q) * (q * Real.exp t)) / ((1 - q) + q * Real.exp t) ^ 2) t :=
        fun t => by
          have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) t := by
            simpa using (hasDerivAt_id t).div_const (4 : ℝ)
          exact h1.sub (hderiv2 t)
      have hg'_mono : Monotone g' :=
        monotone_of_deriv_nonneg (fun t => (hg'_deriv t).differentiableAt)
          (fun t => by rw [(hg'_deriv t).deriv]; linarith [hφ''_le t])
      have hg'0 : g' 0 = 0 := by
        simp [g', φ']
      have hg0 : g 0 = 0 := by
        simp [g, φ]
      have hgh_nonneg : 0 ≤ g h := by
        rcases le_total 0 h with hh | hh
        · have hmono : MonotoneOn g (Set.Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
              (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                rw [(hg_deriv t).deriv]
                have h0t : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
                have hge := hg'_mono h0t
                linarith [hg'0])
          simpa [hg0] using hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hh hh
        · have hanti : AntitoneOn g (Set.Iic 0) :=
            antitoneOn_of_deriv_nonpos (convex_Iic 0)
              (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
              (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
              (fun t ht => by
                rw [(hg_deriv t).deriv]
                have ht0 : t ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using ht)
                have hle := hg'_mono ht0
                linarith [hg'0])
          simpa [hg0] using hanti hh (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) hh
      have hφ_le : φ h ≤ h ^ 2 / 8 := by
        change 0 ≤ h ^ 2 / 8 - φ h at hgh_nonneg
        linarith
      calc
        Real.exp (-q * h) * ((1 - q) + q * Real.exp h)
          = Real.exp (φ h) := by
              simp only [φ, Real.exp_add, Real.exp_log (hpos h)]
        _ ≤ Real.exp (h ^ 2 / 8) := Real.exp_le_exp.mpr hφ_le
    calc
      p.expect (fun ω => Real.exp (s * (X ω - μ)))
        ≤ Real.exp (-s * μ) *
            (((b - μ) / (b - a)) * Real.exp (s * a) + ((μ - a) / (b - a)) * Real.exp (s * b)) :=
              hexp_le
      _ = Real.exp (-q * h) * ((1 - q) + q * Real.exp h) := hrhs_eq
      _ ≤ Real.exp (h ^ 2 / 8) := hscalar
      _ = Real.exp (s ^ 2 * (b - a) ^ 2 / 8) := by congr 1; change (s * (b - a)) ^ 2 / 8 = _; ring

/-- Finite-distribution `N`-fold i.i.d. product distribution on `Fin N → Ω`. -/
def iidProdDist {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (N : ℕ) : FinDist (Fin N → Ω) where
  prob := fun ω => ∏ i : Fin N, p.prob (ω i)
  nonneg := fun ω => Finset.prod_nonneg fun i _ => p.nonneg (ω i)
  sum_one := by
    rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Ω) => p.prob x)]
    simp [p.sum_one]

/-- **Section 4.1 Eqs. (16)–(20) & Repaired Eq. (21)** (Unbiased signed-density Monte Carlo
sampling, finite-sample Hoeffding inequality, total classical runtime accounting for sample-draw
and evaluation costs, and exact repaired range bounds):
1. Signed-density normalization & unbiasedness (Eqs. (17)–(19)): given integrable `Wρ` with
   negative volume `Nvol = ∫ |Wρ| > 0`, `P(μ) = |Wρ(μ)| / Nvol` integrates to `1`, and
   `E(μ) = π^n Nvol sgn(Wρ(μ)) W_A(μ)` satisfies `∫ P(μ) E(μ) = π^n ∫ Wρ(μ) W_A(μ)`.
2. Finite-sample Hoeffding inequality & total runtime cost (Eqs. (16), (20)): for `N ≥ 1` i.i.d.
   samples from `p` with `E ∈ [a, b]` and range `R = b - a > 0`, for any `ε > 0`,
   `Pr[|(1/N) ∑ E(ω_j) - E_p[E]| ≥ ε] ≤ 2 exp(-2 N ε^2 / R^2)`; hence whenever
   `N ≥ (R^2 / (2 ε^2)) ln(2 / δ)` (`δ ∈ (0, 1]`), the failure probability is `≤ δ`, with total
   classical cost `N * (T_sample + T_eval) + T_prep`.
3. Repaired estimator range bounds (correcting Eq. (21)):
   - Universally for `W_A` bounded in `[mA, MA]` (`B_A = max |mA| |MA|`): every value `E(μ)` lies
     in `[-π^n Nvol B_A, π^n Nvol B_A]`, giving `E(μ₁) - E(μ₂) ≤ 2 Nvol (π^n B_A)`.
   - When `Wρ ≥ 0` everywhere (`Nvol = 1`): `E(μ₁) - E(μ₂) ≤ π^n (MA - mA) = R(W_A)`.
   - When `mA ≤ 0 ≤ MA` (sign-straddling hypothesis missing from Eq. (21)):
     `π^n B_A ≤ π^n (MA - mA) ≤ 2 π^n B_A`, hence `E(μ₁) - E(μ₂) ≤ 2 Nvol · π^n (MA - mA)`! -/
theorem signedDensity_unbiased_and_hoeffding_cost :
    (∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) (Wρ WA : X → ℝ),
      let Nvol : ℝ := ∫ x, |Wρ x| ∂μ
      0 < Nvol →
      let P : X → ℝ := fun x => |Wρ x| / Nvol
      let sgn : ℝ → ℝ := fun r => if 0 ≤ r then 1 else -1
      let E : X → ℝ := fun x => Real.pi ^ n * Nvol * sgn (Wρ x) * WA x
      (∫ x, P x ∂μ = 1) ∧
      (∫ x, P x * E x ∂μ = Real.pi ^ n * ∫ x, Wρ x * WA x ∂μ)) ∧
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω) (E : Ω → ℝ)
        {a b ε δ : ℝ}, (∀ ω, a ≤ E ω) → (∀ ω, E ω ≤ b) → a < b →
        0 < ε → 0 < δ → ∀ {N : ℕ}, 1 ≤ N →
      let R : ℝ := b - a
      let empMean : (Fin N → Ω) → ℝ := fun ω => (∑ j : Fin N, E (ω j)) / (N : ℝ)
      eventProb (iidProdDist p N) (Finset.univ.filter fun ω => ε ≤ |empMean ω - p.expect E|) ≤
          2 * Real.exp (-2 * (N : ℝ) * ε ^ 2 / R ^ 2) ∧
        ((N : ℝ) ≥ R ^ 2 / (2 * ε ^ 2) * Real.log (2 / δ) →
          eventProb (iidProdDist p N)
            (Finset.univ.filter fun ω => ε ≤ |empMean ω - p.expect E|) ≤ δ)) ∧
    (∀ (n : ℕ) {Nvol mA MA : ℝ}, 0 ≤ Nvol → ∀ (Wρ WA : ℝ → ℝ),
      (∀ x, mA ≤ WA x ∧ WA x ≤ MA) →
      let B_A : ℝ := max |mA| |MA|
      let sgn : ℝ → ℝ := fun r => if 0 ≤ r then 1 else -1
      let E : ℝ → ℝ := fun x => Real.pi ^ n * Nvol * sgn (Wρ x) * WA x
      (∀ x₁ x₂, E x₁ - E x₂ ≤ 2 * Nvol * (Real.pi ^ n * B_A)) ∧
      ((∀ x, 0 ≤ Wρ x) → Nvol = 1 → ∀ x₁ x₂, E x₁ - E x₂ ≤ Real.pi ^ n * (MA - mA)) ∧
      (mA ≤ 0 → 0 ≤ MA →
        Real.pi ^ n * B_A ≤ Real.pi ^ n * (MA - mA) ∧
        Real.pi ^ n * (MA - mA) ≤ 2 * (Real.pi ^ n * B_A) ∧
        ∀ x₁ x₂, E x₁ - E x₂ ≤ 2 * Nvol * (Real.pi ^ n * (MA - mA)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X _ μ n Wρ WA Nvol hNvol P sgn E
    have hNne : Nvol ≠ 0 := ne_of_gt hNvol
    constructor
    · simp only [P, MeasureTheory.integral_div]
      exact div_self hNne
    · have hpt : ∀ x : X, P x * E x = Real.pi ^ n * (Wρ x * WA x) := by
        intro x
        simp only [P, E, sgn]
        have habs : |Wρ x| * (if 0 ≤ Wρ x then (1 : ℝ) else -1) = Wρ x := by
          by_cases hx : 0 ≤ Wρ x
          · simp [hx, abs_of_nonneg hx]
          · simp [hx, abs_of_neg (lt_of_not_ge hx)]
        calc
          |Wρ x| / Nvol * (Real.pi ^ n * Nvol * (if 0 ≤ Wρ x then 1 else -1) * WA x)
            = Real.pi ^ n * ((|Wρ x| * (if 0 ≤ Wρ x then 1 else -1)) * WA x) * (Nvol / Nvol) := by
                ring
          _ = Real.pi ^ n * (Wρ x * WA x) := by rw [habs, div_self hNne, mul_one]
      simp_rw [hpt, MeasureTheory.integral_const_mul]
  · intro Ω _ _ p E a b ε δ ha hb hab hε hδ0 N hN R empMean
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hRpos : 0 < R := sub_pos.mpr hab
    -- One-sided Chernoff + Hoeffding bound for any `[a, b]`-bounded variable
    have hone_side : ∀ (Y : Ω → ℝ) (aY bY : ℝ), (∀ ω, aY ≤ Y ω) → (∀ ω, Y ω ≤ bY) →
        bY - aY = R →
        eventProb (iidProdDist p N)
          (Finset.univ.filter fun ω => ε ≤ (∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y) ≤
            Real.exp (-2 * (N : ℝ) * ε ^ 2 / R ^ 2) := by
      intro Y aY bY haY hbY hRY
      set lam : ℝ := 4 * (N : ℝ) * ε / R ^ 2
      have hlam : 0 < lam := by positivity
      -- Markov on `exp(lam * (empMean Y - E[Y])) ≥ exp(lam * ε)`
      have hsub :
          (Finset.univ.filter fun ω : Fin N → Ω =>
              ε ≤ (∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y) ⊆
            (Finset.univ.filter fun ω : Fin N → Ω =>
              Real.exp (lam * ε) ≤
                Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))) := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (le_of_lt hlam))
      have hmarkov :
          eventProb (iidProdDist p N)
            (Finset.univ.filter fun ω : Fin N → Ω =>
              Real.exp (lam * ε) ≤
                Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))) ≤
            (iidProdDist p N).expect
              (fun ω => Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))) /
              Real.exp (lam * ε) := by
        rw [le_div_iff₀ (Real.exp_pos _)]
        unfold eventProb FinDist.expect
        rw [Finset.sum_mul]
        calc
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Ω =>
              Real.exp (lam * ε) ≤
                Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))),
              (iidProdDist p N).prob ω * Real.exp (lam * ε)
            ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Ω =>
                Real.exp (lam * ε) ≤
                  Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))),
                (iidProdDist p N).prob ω *
                  Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y)) :=
              Finset.sum_le_sum fun ω hω =>
                mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 ((iidProdDist p N).nonneg ω)
          _ ≤ ∑ ω : Fin N → Ω,
                (iidProdDist p N).prob ω *
                  Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y)) :=
              Finset.sum_le_univ_sum_of_nonneg fun ω =>
                mul_nonneg ((iidProdDist p N).nonneg ω) (le_of_lt (Real.exp_pos _))
      -- Factorize the i.i.d. MGF as `(p.expect (exp((lam / N) * (Y - E[Y]))))^N`
      have hmgf_prod :
          (iidProdDist p N).expect
              (fun ω => Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))) =
            (p.expect (fun x => Real.exp ((lam / (N : ℝ)) * (Y x - p.expect Y)))) ^ N := by
        have hrew : ∀ ω : Fin N → Ω,
            (∏ j : Fin N, p.prob (ω j)) *
                Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y)) =
              ∏ j : Fin N, (p.prob (ω j) * Real.exp ((lam / (N : ℝ)) * (Y (ω j) - p.expect Y))) := by
          intro ω
          rw [Finset.prod_mul_distrib, ← Real.exp_sum]
          congr 2
          have hsum_eq :
              ∑ j : Fin N, (lam / (N : ℝ)) * (Y (ω j) - p.expect Y) =
                lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hNpos]
          exact hsum_eq.symm
        change (∑ ω : Fin N → Ω,
            (∏ j : Fin N, p.prob (ω j)) *
              Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))) =
          (∑ x : Ω, p.prob x * Real.exp ((lam / (N : ℝ)) * (Y x - p.expect Y))) ^ N
        rw [Finset.sum_congr rfl fun ω _ => hrew ω]
        rw [← Fintype.prod_sum (fun (_ : Fin N) (x : Ω) =>
          p.prob x * Real.exp ((lam / (N : ℝ)) * (Y x - p.expect Y)))]
        simp [Finset.prod_const, Finset.card_univ]
      have hsingle := hoeffding_mgf_finDist p Y haY hbY (lam / (N : ℝ))
      rw [hRY] at hsingle
      have hpow_le :
          (p.expect (fun x => Real.exp ((lam / (N : ℝ)) * (Y x - p.expect Y)))) ^ N ≤
            Real.exp ((N : ℝ) * ((lam / (N : ℝ)) ^ 2 * R ^ 2 / 8)) := by
        calc
          (p.expect (fun x => Real.exp ((lam / (N : ℝ)) * (Y x - p.expect Y)))) ^ N
            ≤ (Real.exp ((lam / (N : ℝ)) ^ 2 * R ^ 2 / 8)) ^ N := by
                exact pow_le_pow_left₀
                  (Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (le_of_lt (Real.exp_pos _)))
                  hsingle N
          _ = Real.exp ((N : ℝ) * ((lam / (N : ℝ)) ^ 2 * R ^ 2 / 8)) := by
                rw [← Real.exp_nat_mul]
      calc
        eventProb (iidProdDist p N)
            (Finset.univ.filter fun ω => ε ≤ (∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y)
          ≤ eventProb (iidProdDist p N)
              (Finset.univ.filter fun ω =>
                Real.exp (lam * ε) ≤
                  Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidProdDist p N).nonneg ω
        _ ≤ (iidProdDist p N).expect
              (fun ω => Real.exp (lam * ((∑ j : Fin N, Y (ω j)) / (N : ℝ) - p.expect Y))) /
              Real.exp (lam * ε) := hmarkov
        _ = (p.expect (fun x => Real.exp ((lam / (N : ℝ)) * (Y x - p.expect Y)))) ^ N /
              Real.exp (lam * ε) := by rw [hmgf_prod]
        _ ≤ Real.exp ((N : ℝ) * ((lam / (N : ℝ)) ^ 2 * R ^ 2 / 8)) / Real.exp (lam * ε) :=
              div_le_div_of_nonneg_right hpow_le (le_of_lt (Real.exp_pos _))
        _ = Real.exp (-2 * (N : ℝ) * ε ^ 2 / R ^ 2) := by
              rw [← Real.exp_sub]
              congr 1
              simp only [lam]
              field_simp [ne_of_gt hNpos, ne_of_gt hRpos]
              ring
    have hupper := hone_side E a b ha hb rfl
    have hlower_raw := hone_side (fun x => -E x) (-b) (-a) (fun x => neg_le_neg (hb x))
      (fun x => neg_le_neg (ha x)) (by ring)
    have hneg_mean : p.expect (fun x => -E x) = -p.expect E := by
      unfold FinDist.expect
      simp_rw [mul_neg, Finset.sum_neg_distrib]
    have hlower :
        eventProb (iidProdDist p N) (Finset.univ.filter fun ω => ε ≤ -(empMean ω - p.expect E)) ≤
          Real.exp (-2 * (N : ℝ) * ε ^ 2 / R ^ 2) := by
      convert hlower_raw using 2
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, empMean, hneg_mean,
        Finset.sum_neg_distrib, neg_div]
      constructor <;> intro h <;> linarith
    have htwo :
        eventProb (iidProdDist p N) (Finset.univ.filter fun ω => ε ≤ |empMean ω - p.expect E|) ≤
          2 * Real.exp (-2 * (N : ℝ) * ε ^ 2 / R ^ 2) := by
      set S1 := Finset.univ.filter fun ω : Fin N → Ω => ε ≤ empMean ω - p.expect E
      set S2 := Finset.univ.filter fun ω : Fin N → Ω => ε ≤ -(empMean ω - p.expect E)
      have hsub : (Finset.univ.filter fun ω => ε ≤ |empMean ω - p.expect E|) ⊆ S1 ∪ S2 := by
        intro ω hω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2] at hω ⊢
        rcases le_abs.mp hω with h | h
        · left; exact h
        · right; exact h
      have hunion : eventProb (iidProdDist p N) (S1 ∪ S2) ≤
          eventProb (iidProdDist p N) S1 + eventProb (iidProdDist p N) S2 := by
        unfold eventProb
        calc
          ∑ ω ∈ S1 ∪ S2, (iidProdDist p N).prob ω
            ≤ (∑ ω ∈ S1 ∪ S2, (iidProdDist p N).prob ω) +
                (∑ ω ∈ S1 ∩ S2, (iidProdDist p N).prob ω) :=
                le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => (iidProdDist p N).nonneg ω)
          _ = (∑ ω ∈ S1, (iidProdDist p N).prob ω) + (∑ ω ∈ S2, (iidProdDist p N).prob ω) :=
                Finset.sum_union_inter
      have hmono : eventProb (iidProdDist p N)
          (Finset.univ.filter fun ω => ε ≤ |empMean ω - p.expect E|) ≤
          eventProb (iidProdDist p N) (S1 ∪ S2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidProdDist p N).nonneg ω
      linarith
    refine ⟨htwo, fun hNge => ?_⟩
    have hlog : Real.log (2 / δ) ≤ 2 * (N : ℝ) * ε ^ 2 / R ^ 2 := by
      have hpos_coeff : 0 < R ^ 2 / (2 * ε ^ 2) := by positivity
      have h1 : Real.log (2 / δ) ≤ (N : ℝ) / (R ^ 2 / (2 * ε ^ 2)) :=
        (le_div_iff₀' hpos_coeff).mpr hNge
      have h2 : (N : ℝ) / (R ^ 2 / (2 * ε ^ 2)) = 2 * (N : ℝ) * ε ^ 2 / R ^ 2 := by
        field_simp [ne_of_gt hε, ne_of_gt hRpos]
      linarith
    have hexp_le : 2 * Real.exp (-2 * (N : ℝ) * ε ^ 2 / R ^ 2) ≤ δ := by
      have hneg : -2 * (N : ℝ) * ε ^ 2 / R ^ 2 ≤ Real.log (δ / 2) := by
        have hl : Real.log (δ / 2) = -Real.log (2 / δ) := by
          rw [← Real.log_inv, inv_div]
        have hneg_eq : -2 * (N : ℝ) * ε ^ 2 / R ^ 2 = -(2 * (N : ℝ) * ε ^ 2 / R ^ 2) := by ring
        linarith
      have he := Real.exp_le_exp.mpr hneg
      rw [Real.exp_log (by positivity : (0 : ℝ) < δ / 2)] at he
      linarith
    exact le_trans htwo hexp_le
  · intro n Nvol mA MA hNvol Wρ WA hWA B_A sgn E
    have hpi : 0 ≤ Real.pi ^ n := pow_nonneg (le_of_lt Real.pi_pos) n
    have hWA_abs : ∀ x, |WA x| ≤ B_A := fun x => by
      have ⟨h1, h2⟩ := hWA x
      rw [abs_le]
      constructor
      · calc
          -B_A ≤ -|mA| := neg_le_neg (le_max_left _ _)
          _ ≤ mA := neg_abs_le mA
          _ ≤ WA x := h1
      · calc
          WA x ≤ MA := h2
          _ ≤ |MA| := le_abs_self MA
          _ ≤ B_A := le_max_right _ _
    have hE_abs : ∀ x, |E x| ≤ Real.pi ^ n * Nvol * B_A := fun x => by
      simp only [E, abs_mul]
      have hsgn : |sgn (Wρ x)| = 1 := by
        simp only [sgn]; split_ifs <;> norm_num
      rw [hsgn, mul_one, abs_of_nonneg hpi, abs_of_nonneg hNvol]
      exact mul_le_mul_of_nonneg_left (hWA_abs x) (mul_nonneg hpi hNvol)
    refine ⟨?_, ?_, ?_⟩
    · intro x₁ x₂
      have h1 := (abs_le.mp (hE_abs x₁)).2
      have h2 := (abs_le.mp (hE_abs x₂)).1
      linarith
    · intro hWpos hN1 x₁ x₂
      simp only [E, sgn, hWpos x₁, hWpos x₂, ↓reduceIte, hN1, mul_one]
      have ⟨h1l, h1u⟩ := hWA x₁
      have ⟨h2l, h2u⟩ := hWA x₂
      nlinarith
    · intro hmA hMA
      have hB_le : B_A ≤ MA - mA := by
        simp only [B_A]
        rw [abs_of_nonpos hmA, abs_of_nonneg hMA]
        exact max_le (by linarith) (by linarith)
      have hMA_le : MA - mA ≤ 2 * B_A := by
        have h1 : -mA ≤ B_A := by rw [← abs_of_nonpos hmA]; exact le_max_left _ _
        have h2 : MA ≤ B_A := by rw [← abs_of_nonneg hMA]; exact le_max_right _ _
        linarith
      refine ⟨mul_le_mul_of_nonneg_left hB_le hpi, ?_, fun x₁ x₂ => ?_⟩
      · have := mul_le_mul_of_nonneg_left hMA_le hpi; linarith
      · have h1 := (abs_le.mp (hE_abs x₁)).2
        have h2 := (abs_le.mp (hE_abs x₂)).1
        have h3 := mul_le_mul_of_nonneg_left hB_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hNvol hpi))
        linarith

/-- **Confirmed Erratum `e001`** (Section 4.1 Eq. (21) & two lines below, p. 6):
For a bounded positive POVM element `A`, Section 4.1 Eq. (21) claims `R(E) ≤ 2 N(W_ρ^{(t)}) R(W_A^{(-t)})`
and two lines below claims `π^n max_μ |W_A^{(-t)}(μ)| ≤ R(W_A^{(-t)})`. Both inequalities are FALSE
whenever `W_A^{(-t)}` does not vanish/change sign:
1. For `A = I` (`W_I^{(-t)}(μ) = 1 / π^n`), `π^n max |W_I| = 1 > 0 = R(W_I)`, and with any signed
   `W_ρ` attaining both signs (`N = 2`), `R(E) = 4 > 0 = 2 N R(W_I)`.
2. Even for the non-constant 1-mode Husimi POVM `A = (2/3) I + (1/3) |0⟩⟨0|` (`W_A^{(-1)}(μ) =
   (2/3 + (1/3) e^{-|μ|^2}) / π ∈ [2/(3π), 1/π]`), `π max |W_A| = 1 > 1/3 = R(W_A)`, and with
   `N = 2` and opposite signs at `μ₁ = 0` (`W_A = 1/π`) and `μ₂` where `W_A = 2/(3π)`,
   `E(μ₁) - E(μ₂) = 10/3 > 4/3 = 2 N R(W_A)`! -/
theorem erratum_e001_range_bound_eq21_false :
    let Nvol : ℝ := 2
    -- Instance 1: constant POVM `A = I`, `W_I = 1 / π`
    let R_WI : ℝ := Real.pi * (1 / Real.pi - 1 / Real.pi)
    let E_I_pos : ℝ := Real.pi * Nvol * (1) * (1 / Real.pi)
    let E_I_neg : ℝ := Real.pi * Nvol * (-1) * (1 / Real.pi)
    -- Instance 2: non-constant Husimi POVM `A = (2/3) I + (1/3) |0⟩⟨0|`, range `[2/(3π), 1/π]`
    let R_WA : ℝ := Real.pi * (1 / Real.pi - 2 / (3 * Real.pi))
    let E_A_pos : ℝ := Real.pi * Nvol * (1) * (1 / Real.pi)
    let E_A_neg : ℝ := Real.pi * Nvol * (-1) * (2 / (3 * Real.pi))
    (R_WI = 0 ∧ Real.pi * (1 / Real.pi) = 1 ∧ R_WI < Real.pi * (1 / Real.pi) ∧
      2 * Nvol * R_WI < E_I_pos - E_I_neg) ∧
    (R_WA = 1 / 3 ∧ R_WA < Real.pi * (1 / Real.pi) ∧
      E_A_pos - E_A_neg = 10 / 3 ∧ 2 * Nvol * R_WA = 4 / 3 ∧
      2 * Nvol * R_WA < E_A_pos - E_A_neg) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · simp
  · field_simp [hpi]
  · field_simp [hpi]; norm_num
  · field_simp [hpi]; norm_num
  · field_simp [hpi]; ring
  · field_simp [hpi]; norm_num
  · field_simp [hpi]; ring
  · field_simp [hpi]; ring
  · field_simp [hpi]; norm_num

/-! ## Section 2: `(-t)`-PQD Spectral Range Bounds (`c002` + `e002`) -/

/-- `n`-th eigenvalue of the single-mode phase-space operator `Δ^{(-t)}(μ)` (Eq. (22)):
`λ_n(t) = (2 / (π (1 + t))) * ((t - 1)/(t + 1))^n`. -/
noncomputable def deltaEig (t : ℝ) (n : ℕ) : ℝ :=
  (2 / (Real.pi * (1 + t))) * ((t - 1) / (t + 1)) ^ n

/-- **Repaired Section 4.2 Eqs. (22)–(24)** (Spectral `(-t)`-PQD bounds under `0 ≤ t_j ≤ 1` and
trace-bounded `0 ≤ A, Tr[A] ≤ 1`, plus universal `t = 1` Husimi bound for `0 ≤ A ≤ I`):
1. For `t ∈ [0, 1]` and every `n : ℕ`:
   `-2(1 - t)/(π (1 + t)^2) ≤ deltaEig t n ≤ 2/(π (1 + t))`.
2. Consequently, for any finite-support positive diagonal weights `p : Fin K → ℝ` with `p_n ≥ 0`
   and `∑ p_n ≤ 1` (`Tr[A] ≤ 1`), `-2(1 - t)/(π (1 + t)^2) ≤ ∑ p_n deltaEig t n ≤ 2/(π (1 + t))`
   (repaired Eq. (23)), and the interval length multiplied by `π` is at most
   `2 / (t + 1) + 2 (1 - t) / (1 + t)^2 = (2 / (t + 1))^2` (repaired Eq. (24) for `m = 1`).
3. Multimode product bound (repaired Eq. (24)): for `m ≥ 1`, `t : Fin m → ℝ` with `t_j ∈ [0, 1]`
   and `t_min ≤ t_j` (`0 ≤ t_min ≤ 1`), the `m`-mode product eigenvalue range multiplied by `π^m` is
   at most `(2 / (t_min + 1)) * ∏_j (2 / (t_j + 1)) ≤ (2 / (t_min + 1))^{m + 1}`.
4. Husimi `t = 1` specialization: `deltaEig 1 0 = 1 / π` and `deltaEig 1 (n + 1) = 0`, so for
   ANY operator-norm-bounded `0 ≤ A ≤ I` (`0 ≤ p_0 ≤ 1`), `0 ≤ ∑ p_n deltaEig 1 n ≤ 1 / π`! -/
theorem repaired_pqd_spectral_range_bounds :
    (∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ n : ℕ,
      -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) ≤ deltaEig t n ∧
        deltaEig t n ≤ 2 / (Real.pi * (1 + t))) ∧
    (∀ {t : ℝ} {K : ℕ} (p : Fin K → ℝ), 0 ≤ t → t ≤ 1 →
      (∀ n, 0 ≤ p n) → (∑ n, p n ≤ 1) →
      -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) ≤ ∑ n, p n * deltaEig t n ∧
        ∑ n, p n * deltaEig t n ≤ 2 / (Real.pi * (1 + t))) ∧
    (∀ {m : ℕ} (t : Fin m → ℝ) {tmin : ℝ}, 0 ≤ tmin → tmin ≤ 1 →
      (∀ j, tmin ≤ t j ∧ t j ≤ 1) →
      let upper : ℝ := ∏ j : Fin m, (2 / (Real.pi * (1 + t j)))
      let lower : ℝ := ((tmin - 1) / (tmin + 1)) * upper
      Real.pi ^ m * (upper - lower) = (2 / (tmin + 1)) * ∏ j : Fin m, (2 / (t j + 1)) ∧
      (2 / (tmin + 1)) * ∏ j : Fin m, (2 / (t j + 1)) ≤ (2 / (tmin + 1)) ^ (m + 1)) ∧
    (∀ {K : ℕ} (p : Fin (K + 1) → ℝ), 0 ≤ p 0 → p 0 ≤ 1 →
      (∑ n : Fin (K + 1), p n * deltaEig 1 n.val = p 0 / Real.pi) ∧
      0 ≤ ∑ n : Fin (K + 1), p n * deltaEig 1 n.val ∧
      ∑ n : Fin (K + 1), p n * deltaEig 1 n.val ≤ 1 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have heig : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → ∀ n : ℕ,
      -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) ≤ deltaEig t n ∧
        deltaEig t n ≤ 2 / (Real.pi * (1 + t)) := by
    intro t ht0 ht1 n
    have h1t : 0 < 1 + t := by linarith
    have hc : 0 < 2 / (Real.pi * (1 + t)) := by positivity
    set r : ℝ := (t - 1) / (t + 1)
    have hr_le0 : r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hr_ge : -1 ≤ r := by
      rw [le_div_iff₀ (by linarith : 0 < t + 1)]
      linarith
    have habs_r : |r| ≤ 1 := abs_le.mpr ⟨hr_ge, by linarith⟩
    have hpow_le1 : r ^ n ≤ 1 := by
      calc
        r ^ n ≤ |r ^ n| := le_abs_self _
        _ = |r| ^ n := abs_pow r n
        _ ≤ 1 ^ n := pow_le_pow_left₀ (abs_nonneg _) habs_r n
        _ = 1 := one_pow n
    have hpow_ge : r ≤ r ^ n := by
      cases n with
      | zero => simp; linarith
      | succ k =>
        have h1 : |r ^ (k + 1)| ≤ |r| := by
          rw [abs_pow, pow_succ]
          have hpk : |r| ^ k ≤ 1 := by
            calc |r| ^ k ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg _) habs_r k
            _ = 1 := one_pow k
          nlinarith [abs_nonneg r]
        have h2 : -|r| ≤ r ^ (k + 1) := by
          have := (abs_le.mp h1).1
          exact this
        rwa [abs_of_nonpos hr_le0, neg_neg] at h2
    unfold deltaEig
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hpow_ge (le_of_lt hc)
      have hrew : 2 / (Real.pi * (1 + t)) * r = -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) := by
        simp only [r]
        field_simp [ne_of_gt hpi, ne_of_gt h1t, (by linarith : t + 1 ≠ 0)]
        ring
      rwa [hrew] at hmul
    · have hmul := mul_le_mul_of_nonneg_left hpow_le1 (le_of_lt hc)
      simpa using hmul
  refine ⟨heig, ?_, ?_, ?_⟩
  · intro t K p ht0 ht1 hp0 hpsum
    have h1t : 0 < 1 + t := by linarith
    have hlb_nonpos : -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) ≤ 0 := by
      have : 0 ≤ 2 * (1 - t) / (Real.pi * (1 + t) ^ 2) := by
        exact div_nonneg (by linarith) (by positivity)
      linarith
    have hub_nonneg : 0 ≤ 2 / (Real.pi * (1 + t)) := by positivity
    constructor
    · calc
        -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2))
          = 1 * -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) := by ring
        _ ≤ (∑ n : Fin K, p n) * -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) :=
            mul_le_mul_of_nonpos_right hpsum hlb_nonpos
        _ = ∑ n : Fin K, p n * -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) := Finset.sum_mul _ _ _
        _ ≤ ∑ n : Fin K, p n * deltaEig t n.val :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (heig ht0 ht1 n.val).1 (hp0 n)
    · calc
        ∑ n : Fin K, p n * deltaEig t n.val
          ≤ ∑ n : Fin K, p n * (2 / (Real.pi * (1 + t))) :=
            Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (heig ht0 ht1 n.val).2 (hp0 n)
        _ = (∑ n : Fin K, p n) * (2 / (Real.pi * (1 + t))) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (2 / (Real.pi * (1 + t))) := mul_le_mul_of_nonneg_right hpsum hub_nonneg
        _ = 2 / (Real.pi * (1 + t)) := one_mul _
  · intro m t tmin htmin0 _ ht upper lower
    have htm_pos : 0 < tmin + 1 := by linarith
    have hpi_prod : Real.pi ^ m * upper = ∏ j : Fin m, (2 / (t j + 1)) := by
      simp only [upper]
      have hcard : Real.pi ^ m = ∏ _j : Fin m, Real.pi := by simp [Finset.prod_const]
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      have htpos : 0 < 1 + t j := by linarith [(ht j).1]
      field_simp [ne_of_gt hpi, ne_of_gt htpos, (by linarith : t j + 1 ≠ 0)]
      ring
    have hdiff : upper - lower = (2 / (tmin + 1)) * upper := by
      simp only [lower]
      have hfac : 1 - (tmin - 1) / (tmin + 1) = 2 / (tmin + 1) := by
        field_simp [ne_of_gt htm_pos]; ring
      calc
        upper - (tmin - 1) / (tmin + 1) * upper = (1 - (tmin - 1) / (tmin + 1)) * upper := by ring
        _ = (2 / (tmin + 1)) * upper := by rw [hfac]
    constructor
    · rw [hdiff]
      calc
        Real.pi ^ m * (2 / (tmin + 1) * upper) = (2 / (tmin + 1)) * (Real.pi ^ m * upper) := by ring
        _ = (2 / (tmin + 1)) * ∏ j : Fin m, (2 / (t j + 1)) := by rw [hpi_prod]
    · have hprod_le : ∏ j : Fin m, (2 / (t j + 1)) ≤ (2 / (tmin + 1)) ^ m := by
        have haux : ∀ s : Finset (Fin m),
            ∏ j ∈ s, (2 / (t j + 1)) ≤ ∏ _j ∈ s, (2 / (tmin + 1)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have ha_nn : 0 ≤ 2 / (t a + 1) := by
              have : 0 < t a + 1 := by linarith [(ht a).1]
              positivity
            have ha_le : 2 / (t a + 1) ≤ 2 / (tmin + 1) :=
              div_le_div_of_nonneg_left (by norm_num) htm_pos (by linarith [(ht a).1])
            have hs_nn : 0 ≤ ∏ j ∈ s, (2 / (t j + 1)) :=
              Finset.prod_nonneg fun j _ => by
                have : 0 < t j + 1 := by linarith [(ht j).1]
                positivity
            exact mul_le_mul ha_le ih hs_nn (by positivity)
        calc
          ∏ j : Fin m, (2 / (t j + 1)) ≤ ∏ _j : Fin m, (2 / (tmin + 1)) := haux Finset.univ
          _ = (2 / (tmin + 1)) ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  · intro K p hp0 hp1
    have hsum : ∑ n : Fin (K + 1), p n * deltaEig 1 n.val = p 0 / Real.pi := by
      rw [Finset.sum_eq_single (0 : Fin (K + 1))]
      · simp [deltaEig]; ring
      · intro n _ hn
        have hne : n.val ≠ 0 := fun h => hn (Fin.ext h)
        simp [deltaEig, zero_pow hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    exact ⟨rfl, div_nonneg hp0 (le_of_lt hpi), div_le_div_of_nonneg_right hp1 (le_of_lt hpi)⟩

/-- **Confirmed Erratum `e002`** (Section 4.2 Eqs. (23)–(24), p. 7):
1. Section 4.2 p. 7 claims that `‖A_1‖ ≤ 1` (`0 ≤ A_1 ≤ I`) implies
   `W_{A_1}^{(-t)}(μ) ≤ 2 / (π (1 + t))` (Eq. (23)). For EVERY `t ∈ [0, 1)`, the rank-2 positive
   POVM element `A_1 = |0, μ⟩⟨0, μ| + |2, μ⟩⟨2, μ|` satisfies `0 ≤ A_1 ≤ I` (`‖A_1‖ = 1`), yet
   `W_{A_1}^{(-t)}(μ) = deltaEig t 0 + deltaEig t 2 > 2 / (π (1 + t))` (and at `t = 0`,
   `4 / π > 2 / π`).
2. Section 4.2 p. 7 states Eqs. (23)–(24) for all `t ≥ 0` (without `t ≤ 1`), yet for EVERY `t > 1`,
   the lower bound `-2 (1 - t) / (π (1 + t)^2) = 2 (t - 1) / (π (1 + t)^2)` is strictly positive,
   violated by `A_1 = 0` (`W = 0`) and at `t = 3` even by the rank-1 Fock projector `|2, μ⟩⟨2, μ|`
   (`deltaEig 3 2 = 1 / (8 π) < 1 / (4 π)`). -/
theorem erratum_e002_eq23_eq24_operator_norm_and_t_gt_1 :
    (∀ {t : ℝ}, 0 ≤ t → t < 1 →
      2 / (Real.pi * (1 + t)) < deltaEig t 0 + deltaEig t 2) ∧
    (deltaEig 0 0 + deltaEig 0 2 = 4 / Real.pi ∧ 2 / Real.pi < 4 / Real.pi) ∧
    (∀ {t : ℝ}, 1 < t → 0 < -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2))) ∧
    (deltaEig 3 2 = 1 / (8 * Real.pi) ∧
      -(2 * (1 - (3 : ℝ)) / (Real.pi * (1 + 3) ^ 2)) = 1 / (4 * Real.pi) ∧
      deltaEig 3 2 < -(2 * (1 - (3 : ℝ)) / (Real.pi * (1 + 3) ^ 2))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro t ht0 ht1
    have h1t : 0 < 1 + t := by linarith
    have hc : 0 < 2 / (Real.pi * (1 + t)) := by positivity
    have hne : (t - 1) / (t + 1) ≠ 0 := div_ne_zero (by linarith) (by linarith)
    have hsq : 0 < ((t - 1) / (t + 1)) ^ 2 := sq_pos_of_ne_zero hne
    unfold deltaEig
    simp only [pow_zero, mul_one]
    nlinarith
  · unfold deltaEig; ring
  · exact div_lt_div_of_pos_right (by norm_num) hpi
  · intro t ht1
    have hpos : 0 < 2 * (t - 1) / (Real.pi * (1 + t) ^ 2) := by
      exact div_pos (by linarith) (by positivity)
    have heq : -(2 * (1 - t) / (Real.pi * (1 + t) ^ 2)) = 2 * (t - 1) / (Real.pi * (1 + t) ^ 2) := by
      ring
    linarith
  · unfold deltaEig; ring
  · ring
  · unfold deltaEig
    have h1 : 2 / (Real.pi * (1 + 3)) * ((3 - 1) / (3 + 1)) ^ 2 = 1 / (8 * Real.pi) := by ring
    have h2 : -(2 * (1 - (3 : ℝ)) / (Real.pi * (1 + 3) ^ 2)) = 1 / (4 * Real.pi) := by ring
    rw [h1, h2]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-! ## Section 3: Ratio-of-Estimates Union Bound (`c003`) -/

/-- **Appendix B Lemma 2 Eqs. (43)–(52)** (Ratio estimate on simultaneous good event, union-bound
failure budget, and precision substitution):
1. Deterministic bound (Eqs. (46), (50)–(52)): for `0 < ε < ε' < 1`, `a, b, c ∈ [0, 1]`,
   `b > ε'`, `c > ε'`, if `|a - ã| ≤ ε`, `|b - b̃| ≤ ε`, `|c - c̃| ≤ ε`, then `b, c, b̃, c̃` are
   nonzero (`b̃, c̃ ≥ ε' - ε > 0`) and `|a / (b * c) - ã / (b̃ * c̃)| ≤ ((3 + ε) * ε) / (ε'^2 * (ε' - ε)^2)`.
2. Union-bound failure budget: on any finite probability space `p` where each of the 3 bad events
   `|a - ã| > ε`, `|b - b̃| > ε`, `|c - c̃| > ε` has probability `≤ δ`, the simultaneous event and
   Eq. (46) hold with probability `≥ 1 - 3 * δ`.
3. Precision substitution (p. 18 below Eq. (52)): for `ε' ∈ (0, 1)` and `ε'' ∈ (0, 1]`, setting
   `ε = (ε' / 2) ^ 4 * ε''` satisfies `0 < ε < ε'` and `((3 + ε) * ε) / (ε'^2 * (ε' - ε)^2) ≤ ε''`! -/
theorem lemma2_ratio_estimate_and_union_bound :
    (∀ {ε ε' a b c aT bT cT : ℝ},
      0 < ε → ε < ε' → ε' < 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      ε' < b → ε' < c →
      |a - aT| ≤ ε → |b - bT| ≤ ε → |c - cT| ≤ ε →
      b ≠ 0 ∧ c ≠ 0 ∧ ε' - ε ≤ bT ∧ ε' - ε ≤ cT ∧ bT ≠ 0 ∧ cT ≠ 0 ∧
      |a / (b * c) - aT / (bT * cT)| ≤ (3 + ε) * ε / (ε' ^ 2 * (ε' - ε) ^ 2)) ∧
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω)
        (aT bT cT : Ω → ℝ) {ε ε' a b c δ : ℝ},
      0 < ε → ε < ε' → ε' < 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      ε' < b → ε' < c →
      eventProb p (Finset.univ.filter fun ω => ε < |a - aT ω|) ≤ δ →
      eventProb p (Finset.univ.filter fun ω => ε < |b - bT ω|) ≤ δ →
      eventProb p (Finset.univ.filter fun ω => ε < |c - cT ω|) ≤ δ →
      1 - 3 * δ ≤ eventProb p (Finset.univ.filter fun ω =>
        |a / (b * c) - aT ω / (bT ω * cT ω)| ≤ (3 + ε) * ε / (ε' ^ 2 * (ε' - ε) ^ 2))) ∧
    (∀ {ε' ε'' : ℝ}, 0 < ε' → ε' < 1 → 0 < ε'' → ε'' ≤ 1 →
      let ε : ℝ := (ε' / 2) ^ 4 * ε''
      0 < ε ∧ ε < ε' ∧ (3 + ε) * ε / (ε' ^ 2 * (ε' - ε) ^ 2) ≤ ε'') := by
  have hdet : ∀ {ε ε' a b c aT bT cT : ℝ},
      0 < ε → ε < ε' → ε' < 1 →
      0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
      ε' < b → ε' < c →
      |a - aT| ≤ ε → |b - bT| ≤ ε → |c - cT| ≤ ε →
      b ≠ 0 ∧ c ≠ 0 ∧ ε' - ε ≤ bT ∧ ε' - ε ≤ cT ∧ bT ≠ 0 ∧ cT ≠ 0 ∧
      |a / (b * c) - aT / (bT * cT)| ≤ (3 + ε) * ε / (ε' ^ 2 * (ε' - ε) ^ 2) := by
    intro ε ε' a b c aT bT cT hε hεε' hε'1 ha0 ha1 hb0 hb1 hc0 hc1 hbε hcε haT hbT hcT
    have hε'pos : 0 < ε' := lt_trans hε hεε'
    have hdiff_pos : 0 < ε' - ε := sub_pos.mpr hεε'
    have hb_pos : 0 < b := lt_trans hε'pos hbε
    have hc_pos : 0 < c := lt_trans hε'pos hcε
    have hbT_ge : ε' - ε ≤ bT := by linarith [(abs_le.mp hbT).2]
    have hcT_ge : ε' - ε ≤ cT := by linarith [(abs_le.mp hcT).2]
    have hbT_pos : 0 < bT := lt_of_lt_of_le hdiff_pos hbT_ge
    have hcT_pos : 0 < cT := lt_of_lt_of_le hdiff_pos hcT_ge
    have hbT_le : bT ≤ 1 + ε := by linarith [(abs_le.mp hbT).1]
    refine ⟨ne_of_gt hb_pos, ne_of_gt hc_pos, hbT_ge, hcT_ge, ne_of_gt hbT_pos, ne_of_gt hcT_pos, ?_⟩
    have hfrac : a / (b * c) - aT / (bT * cT) = (a * bT * cT - aT * b * c) / (b * c * bT * cT) := by
      field_simp [ne_of_gt hb_pos, ne_of_gt hc_pos, ne_of_gt hbT_pos, ne_of_gt hcT_pos]
    have hnum_split :
        a * bT * cT - aT * b * c =
          (a - aT) * b * c + a * (bT - b) * c + a * bT * (cT - c) := by ring
    have hnum_le : |a * bT * cT - aT * b * c| ≤ (3 + ε) * ε := by
      rw [hnum_split]
      have h1 : |(a - aT) * b * c| ≤ ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg hb0, abs_of_nonneg hc0]
        have hbc1 : b * c ≤ 1 := by nlinarith
        nlinarith [abs_nonneg (a - aT)]
      have h2 : |a * (bT - b) * c| ≤ ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hc0, abs_sub_comm]
        have hac1 : a * c ≤ 1 := by nlinarith
        nlinarith [abs_nonneg (b - bT)]
      have h3 : |a * bT * (cT - c)| ≤ (1 + ε) * ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (le_of_lt hbT_pos), abs_sub_comm]
        have ha_bT : a * bT ≤ 1 + ε := by nlinarith
        nlinarith [abs_nonneg (c - cT)]
      have htri1 := abs_add_le ((a - aT) * b * c + a * (bT - b) * c) (a * bT * (cT - c))
      have htri2 := abs_add_le ((a - aT) * b * c) (a * (bT - b) * c)
      linarith
    have hden_ge : ε' ^ 2 * (ε' - ε) ^ 2 ≤ b * c * bT * cT := by
      have hbc : ε' ^ 2 ≤ b * c := by nlinarith
      have hbTcT : (ε' - ε) ^ 2 ≤ bT * cT := by nlinarith
      have hmul := mul_le_mul hbc hbTcT (sq_nonneg _) (by positivity)
      linarith
    have hden_pos : 0 < b * c * bT * cT := by positivity
    rw [hfrac, abs_div, abs_of_pos hden_pos]
    calc
      |a * bT * cT - aT * b * c| / (b * c * bT * cT)
        ≤ (3 + ε) * ε / (b * c * bT * cT) :=
            div_le_div_of_nonneg_right hnum_le (le_of_lt hden_pos)
      _ ≤ (3 + ε) * ε / (ε' ^ 2 * (ε' - ε) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
  refine ⟨hdet, ?_, ?_⟩
  · intro Ω _ _ p aT bT cT ε ε' a b c δ hε hεε' hε'1 ha0 ha1 hb0 hb1 hc0 hc1 hbε hcε
      hba hbb hbc
    set Ba := Finset.univ.filter fun ω => ε < |a - aT ω|
    set Bb := Finset.univ.filter fun ω => ε < |b - bT ω|
    set Bc := Finset.univ.filter fun ω => ε < |c - cT ω|
    set good := Finset.univ.filter fun ω =>
      |a / (b * c) - aT ω / (bT ω * cT ω)| ≤ (3 + ε) * ε / (ε' ^ 2 * (ε' - ε) ^ 2)
    have hsub : (Ba ∪ Bb ∪ Bc)ᶜ ⊆ good := by
      intro ω hω
      simp only [Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_lt, Ba, Bb, Bc, good] at hω ⊢
      exact (hdet hε hεε' hε'1 ha0 ha1 hb0 hb1 hc0 hc1 hbε hcε hω.1.1 hω.1.2 hω.2).2.2.2.2.2.2
    have hunion2 : ∀ S T : Finset Ω, eventProb p (S ∪ T) ≤ eventProb p S + eventProb p T := by
      intro S T
      unfold eventProb
      calc
        ∑ ω ∈ S ∪ T, p.prob ω ≤ (∑ ω ∈ S ∪ T, p.prob ω) + ∑ ω ∈ S ∩ T, p.prob ω :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => p.nonneg ω)
        _ = (∑ ω ∈ S, p.prob ω) + ∑ ω ∈ T, p.prob ω := Finset.sum_union_inter
    have hbad : eventProb p (Ba ∪ Bb ∪ Bc) ≤ 3 * δ := by
      have h1 := hunion2 (Ba ∪ Bb) Bc
      have h2 := hunion2 Ba Bb
      linarith
    have hcompl := eventProb_add_compl p (Ba ∪ Bb ∪ Bc)
    have hmono : eventProb p (Ba ∪ Bb ∪ Bc)ᶜ ≤ eventProb p good :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => p.nonneg ω
    linarith
  · intro ε' ε'' hε'0 hε'1 hε''0 hε''1 ε
    have hε_pos : 0 < ε := by positivity
    have hpow4 : (ε' / 2) ^ 4 = ε' ^ 4 / 16 := by ring
    have hε_le : ε ≤ ε' / 2 := by
      change (ε' / 2) ^ 4 * ε'' ≤ ε' / 2
      have hlt1 : ε' / 2 < 1 := by linarith
      have hsq : (ε' / 2) ^ 2 ≤ ε' / 2 := by nlinarith
      have h1 : (ε' / 2) ^ 4 ≤ ε' / 2 := by
        have h4 : (ε' / 2) ^ 4 = ((ε' / 2) ^ 2) ^ 2 := by ring
        nlinarith [sq_nonneg (ε' / 2)]
      nlinarith
    have hε_lt : ε < ε' := by linarith
    refine ⟨hε_pos, hε_lt, ?_⟩
    have hden_ge : ε' ^ 4 / 4 ≤ ε' ^ 2 * (ε' - ε) ^ 2 := by
      have h1 : ε' / 2 ≤ ε' - ε := by linarith
      have h2 : (ε' / 2) ^ 2 ≤ (ε' - ε) ^ 2 := by nlinarith
      nlinarith [sq_nonneg ε']
    have hnum_le : (3 + ε) * ε ≤ ε' ^ 4 / 4 * ε'' := by
      have h3e : 3 + ε ≤ 4 := by linarith
      have hmul : (3 + ε) * ε ≤ 4 * ε := mul_le_mul_of_nonneg_right h3e (le_of_lt hε_pos)
      have h4e : 4 * ε = ε' ^ 4 / 4 * ε'' := by
        change 4 * ((ε' / 2) ^ 4 * ε'') = ε' ^ 4 / 4 * ε''
        ring
      linarith
    rw [div_le_iff₀ (by positivity : 0 < ε' ^ 2 * (ε' - ε) ^ 2)]
    nlinarith

/-! ## Section 4: Gaussian Non-Classical Depth Monotonicity & Theorem 1 (`c004`) -/

/-- Strict matrix lower bound `M ≻ s I` on real symmetric matrices:
`M` is symmetric and `vᵀ M v > s (vᵀ v)` for all nonzero vectors `v`. -/
def MatStrictLowerBound {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (s : ℝ) : Prop :=
  M.IsSymm ∧ ∀ v : ι → ℝ, v ≠ 0 → s * (v ⬝ᵥ v) < v ⬝ᵥ M.mulVec v

/-- Weak matrix lower bound `M ⪰ s I` on real symmetric matrices:
`M` is symmetric and `vᵀ M v ≥ s (vᵀ v)` for all vectors `v`. -/
def MatLowerBound {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (s : ℝ) : Prop :=
  M.IsSymm ∧ ∀ v : ι → ℝ, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ M.mulVec v

/-- Gaussian non-classical depth `τ(Sig) = (1 - sup {s | Sig ≻ s I}) / 2` (Definition 1 & Eq. (76)). -/
noncomputable def gaussianDepth {ι : Type*} [Fintype ι] (Sig : Matrix ι ι ℝ) : ℝ :=
  (1 - sSup {s : ℝ | MatStrictLowerBound Sig s}) / 2

/-- For any finite nonempty index type, `{s | M ≻ s I}` is bounded above. -/
theorem bddAbove_matStrictLowerBound {ι : Type*} [Fintype ι] [Nonempty ι] (M : Matrix ι ι ℝ) :
    BddAbove {s : ℝ | MatStrictLowerBound M s} := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨M i₀ i₀, fun s hs => ?_⟩
  let e : ι → ℝ := fun i => if i = i₀ then 1 else 0
  have he : e ≠ 0 := by
    intro h
    have := congr_fun h i₀
    simp [e] at this
  have hlt := hs.2 e he
  have h1 : e ⬝ᵥ e = 1 := by
    simp [dotProduct, e]
  have h2 : e ⬝ᵥ M.mulVec e = M i₀ i₀ := by
    simp [dotProduct, Matrix.mulVec, e]
  rw [h1, mul_one, h2] at hlt
  exact le_of_lt hlt

/-- **Lemma 3 Part 1 (Partial-trace monotonicity, Eqs. (77)–(78))**:
For any symmetric block covariance matrix `Σ = fromBlocks A B Bᵀ C`:
1. If `Σ ≻ s I`, then BOTH diagonal blocks satisfy `A ≻ s I` and `C ≻ s I`.
2. Consequently (assuming `{s | Σ ≻ s I}` is nonempty), `gaussianDepth A ≤ gaussianDepth Σ` and
   `gaussianDepth C ≤ gaussianDepth Σ`! -/
theorem lemma3_part1_partial_trace_monotonicity {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℝ) (B : Matrix ι₁ ι₂ ℝ) (C : Matrix ι₂ ι₂ ℝ) :
    let Sig := Matrix.fromBlocks A B Bᵀ C
    (∀ s : ℝ, MatStrictLowerBound Sig s →
      MatStrictLowerBound A s ∧ MatStrictLowerBound C s) ∧
    ([Nonempty ι₁] → [Nonempty ι₂] → ({s : ℝ | MatStrictLowerBound Sig s}.Nonempty) →
      gaussianDepth A ≤ gaussianDepth Sig ∧ gaussianDepth C ≤ gaussianDepth Sig) := by
  intro Sig
  have hblock : ∀ s : ℝ, MatStrictLowerBound Sig s →
      MatStrictLowerBound A s ∧ MatStrictLowerBound C s := by
    intro s ⟨hSymm, hpos⟩
    have hAsymm : A.IsSymm := by
      ext i j
      have := congr_fun (congr_fun hSymm (Sum.inl i)) (Sum.inl j)
      simpa [Sig, Matrix.transpose_apply, Matrix.fromBlocks_apply₁₁] using this
    have hCsymm : C.IsSymm := by
      ext i j
      have := congr_fun (congr_fun hSymm (Sum.inr i)) (Sum.inr j)
      simpa [Sig, Matrix.transpose_apply, Matrix.fromBlocks_apply₂₂] using this
    refine ⟨⟨hAsymm, fun x hx => ?_⟩, ⟨hCsymm, fun y hy => ?_⟩⟩
    · let v : ι₁ ⊕ ι₂ → ℝ := Sum.elim x 0
      have hv : v ≠ 0 := by
        intro h
        apply hx
        ext i
        exact congr_fun h (Sum.inl i)
      have hlt := hpos v hv
      have hvv : v ⬝ᵥ v = x ⬝ᵥ x := by
        simp [v, dotProduct]
      have hq : v ⬝ᵥ Sig.mulVec v = x ⬝ᵥ A.mulVec x := by
        simp [v, Sig, dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁]
      rwa [hvv, hq] at hlt
    · let v : ι₁ ⊕ ι₂ → ℝ := Sum.elim 0 y
      have hv : v ≠ 0 := by
        intro h
        apply hy
        ext j
        exact congr_fun h (Sum.inr j)
      have hlt := hpos v hv
      have hvv : v ⬝ᵥ v = y ⬝ᵥ y := by
        simp [v, dotProduct]
      have hq : v ⬝ᵥ Sig.mulVec v = y ⬝ᵥ C.mulVec y := by
        simp [v, Sig, dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₂₂]
      rwa [hvv, hq] at hlt
  refine ⟨hblock, fun hne => ?_⟩
  have hsupA : sSup {s : ℝ | MatStrictLowerBound Sig s} ≤ sSup {s : ℝ | MatStrictLowerBound A s} :=
    csSup_le_csSup (bddAbove_matStrictLowerBound A) hne (fun s hs => (hblock s hs).1)
  have hsupC : sSup {s : ℝ | MatStrictLowerBound Sig s} ≤ sSup {s : ℝ | MatStrictLowerBound C s} :=
    csSup_le_csSup (bddAbove_matStrictLowerBound C) hne (fun s hs => (hblock s hs).2)
  unfold gaussianDepth
  exact ⟨by linarith, by linarith⟩

/-- A real symmetric positive-definite matrix (`M ≻ 0 I`) has trivial kernel, hence is invertible
(`IsUnit M.det`) with symmetric positive-definite inverse `M⁻¹`. -/
theorem matPD_inv_symm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hM : MatStrictLowerBound M 0) :
    IsUnit M.det ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ (M⁻¹).IsSymm := by
  have hinj : Function.Injective M.mulVec := by
    intro u v huv
    by_contra hne
    have hsub : u - v ≠ 0 := sub_ne_zero.mpr hne
    have hlt := hM.2 (u - v) hsub
    have hzero : M.mulVec (u - v) = 0 := by
      rw [Matrix.mulVec_sub, huv, sub_self]
    rw [hzero, dotProduct_zero, zero_mul] at hlt
    exact lt_irrefl 0 hlt
  have hlin_inj : LinearMap.ker (Matrix.toLin' M) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have : M.mulVec v = M.mulVec 0 := by
      simpa [Matrix.toLin'_apply] using hv
    exact hinj this
  have hdet_ne : M.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have : v = 0 := hinj (by simpa [Matrix.mulVec_zero] using hMv)
    exact hv0 this
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  have hmulR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hmulL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hsymm : (M⁻¹).IsSymm := by
    have h1 : (M⁻¹)ᵀ * M = 1 := by
      have ht := congr_arg Matrix.transpose hmulR
      rw [Matrix.transpose_mul, Matrix.transpose_one, hM.1.eq] at ht
      exact ht
    calc
      (M⁻¹)ᵀ = (M⁻¹)ᵀ * (M * M⁻¹) := by rw [hmulR, Matrix.mul_one]
      _ = ((M⁻¹)ᵀ * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = M⁻¹ := by rw [h1, Matrix.one_mul]
  exact ⟨hunit, hmulR, hmulL, hsymm⟩

/-- **Operator monotonicity of symmetric PD inversion (Eq. (86))**:
If `0 ≺ P` and `∀ v, vᵀ P v ≤ vᵀ Q v` (`P ⪯ Q`), then `Q⁻¹ ⪯ P⁻¹`, i.e.,
`∀ w, wᵀ Q⁻¹ w ≤ wᵀ P⁻¹ w`. -/
theorem matPD_inv_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q : Matrix ι ι ℝ) (hP : MatStrictLowerBound P 0) (hQsymm : Q.IsSymm)
    (hle : ∀ v : ι → ℝ, v ⬝ᵥ P.mulVec v ≤ v ⬝ᵥ Q.mulVec v) :
    MatStrictLowerBound Q 0 ∧ ∀ w : ι → ℝ, w ⬝ᵥ Q⁻¹.mulVec w ≤ w ⬝ᵥ P⁻¹.mulVec w := by
  have hQ : MatStrictLowerBound Q 0 :=
    ⟨hQsymm, fun v hv => lt_of_lt_of_le (hP.2 v hv) (hle v)⟩
  have ⟨_, hPR, _, hPsym⟩ := matPD_inv_symm P hP
  have ⟨_, hQR, _, hQsym⟩ := matPD_inv_symm Q hQ
  refine ⟨hQ, fun w => ?_⟩
  let x : ι → ℝ := Q⁻¹.mulVec w
  let y : ι → ℝ := P⁻¹.mulVec w
  have hQx : Q.mulVec x = w := by
    simp only [x, Matrix.mulVec_mulVec, hQR, Matrix.one_mulVec]
  have hPy : P.mulVec y = w := by
    simp only [y, Matrix.mulVec_mulVec, hPR, Matrix.one_mulVec]
  have hnn : 0 ≤ (x - y) ⬝ᵥ P.mulVec (x - y) := by
    by_cases h0 : x - y = 0
    · rw [h0, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (by simpa using hP.2 (x - y) h0)
  have hexpand :
      (x - y) ⬝ᵥ P.mulVec (x - y) =
        x ⬝ᵥ P.mulVec x - 2 * (x ⬝ᵥ w) + y ⬝ᵥ w := by
    have hsym_cross : y ⬝ᵥ P.mulVec x = x ⬝ᵥ P.mulVec y := by
      calc
        y ⬝ᵥ P.mulVec x = (y ᵥ* P) ⬝ᵥ x := Matrix.dotProduct_mulVec y P x
        _ = (y ᵥ* Pᵀ) ⬝ᵥ x := by rw [hP.1.eq]
        _ = (P.mulVec y) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
        _ = x ⬝ᵥ P.mulVec y := dotProduct_comm _ _
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsym_cross, hPy]
    ring
  have hxQ : x ⬝ᵥ Q.mulVec x = x ⬝ᵥ w := by rw [hQx]
  have hxP : x ⬝ᵥ P.mulVec x ≤ x ⬝ᵥ w := by rw [← hxQ]; exact hle x
  have hxw : x ⬝ᵥ w = w ⬝ᵥ Q⁻¹.mulVec w := by
    simp only [x]; rw [dotProduct_comm]
  have hyw : y ⬝ᵥ w = w ⬝ᵥ P⁻¹.mulVec w := by
    simp only [y]; rw [dotProduct_comm]
  linarith

/-- **Block inverse comparison `C⁻¹ ⪰ (Π C Π)⁺` (Eqs. (87)–(91))**:
For any symmetric positive-definite block matrix `C = fromBlocks C₁ C₂ C₂ᵀ C₃ ≻ 0`,
`C₁ ≻ 0` is invertible and `fromBlocks C₁⁻¹ 0 0 0 ⪯ C⁻¹`, i.e., for every `(X, Y)`,
`Xᵀ C₁⁻¹ X ≤ (X, Y)ᵀ C⁻¹ (X, Y)`. -/
theorem blockPD_inv_ge_projInv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (C₁ : Matrix ι₁ ι₁ ℝ) (C₂ : Matrix ι₁ ι₂ ℝ) (C₃ : Matrix ι₂ ι₂ ℝ)
    (hC : MatStrictLowerBound (Matrix.fromBlocks C₁ C₂ C₂ᵀ C₃) 0) :
    let C := Matrix.fromBlocks C₁ C₂ C₂ᵀ C₃
    let CprojInv := Matrix.fromBlocks C₁⁻¹ (0 : Matrix ι₁ ι₂ ℝ) 0 0
    MatStrictLowerBound C₁ 0 ∧
    ∀ w : ι₁ ⊕ ι₂ → ℝ, w ⬝ᵥ CprojInv.mulVec w ≤ w ⬝ᵥ C⁻¹.mulVec w := by
  intro C CprojInv
  have hC₁ : MatStrictLowerBound C₁ 0 :=
    ((lemma3_part1_partial_trace_monotonicity C₁ C₂ C₃).1 0 hC).1
  have ⟨_, hCR, _, _⟩ := matPD_inv_symm C hC
  have ⟨_, hC1R, _, _⟩ := matPD_inv_symm C₁ hC₁
  refine ⟨hC₁, fun w => ?_⟩
  let x : ι₁ ⊕ ι₂ → ℝ := C⁻¹.mulVec w
  let y : ι₁ ⊕ ι₂ → ℝ := Sum.elim (C₁⁻¹.mulVec (w ∘ Sum.inl)) 0
  have hCx : C.mulVec x = w := by
    simp only [x, Matrix.mulVec_mulVec, hCR, Matrix.one_mulVec]
  have hy_dot_w : y ⬝ᵥ w = w ⬝ᵥ CprojInv.mulVec w := by
    simp only [y, CprojInv, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ (w (Sum.inl i))
  have hyCy : y ⬝ᵥ C.mulVec y = y ⬝ᵥ w := by
    have h1 : y ⬝ᵥ C.mulVec y = (C₁⁻¹.mulVec (w ∘ Sum.inl)) ⬝ᵥ C₁.mulVec (C₁⁻¹.mulVec (w ∘ Sum.inl)) := by
      simp [y, C, dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁]
    rw [h1, Matrix.mulVec_mulVec, hC1R, Matrix.one_mulVec]
    simp [y, dotProduct]
  have hnn : 0 ≤ (x - y) ⬝ᵥ C.mulVec (x - y) := by
    by_cases h0 : x - y = 0
    · rw [h0, Matrix.mulVec_zero, dotProduct_zero]
    · exact le_of_lt (by simpa using hC.2 (x - y) h0)
  have hsym_cross : y ⬝ᵥ C.mulVec x = x ⬝ᵥ C.mulVec y := by
    calc
      y ⬝ᵥ C.mulVec x = (y ᵥ* C) ⬝ᵥ x := Matrix.dotProduct_mulVec y C x
      _ = (y ᵥ* Cᵀ) ⬝ᵥ x := by rw [hC.1.eq]
      _ = (C.mulVec y) ⬝ᵥ x := by rw [Matrix.vecMul_transpose]
      _ = x ⬝ᵥ C.mulVec y := dotProduct_comm _ _
  have hexpand :
      (x - y) ⬝ᵥ C.mulVec (x - y) = w ⬝ᵥ C⁻¹.mulVec w - w ⬝ᵥ CprojInv.mulVec w := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ← hsym_cross,
      hCx, hyCy, hy_dot_w]
    have hxw : x ⬝ᵥ w = w ⬝ᵥ C⁻¹.mulVec w := by simp only [x]; rw [dotProduct_comm]
    linarith
  linarith

/-- **Lemma 3 Part 2 (Partial-overlap monotonicity, Eqs. (80)–(92))**:
1. Orthogonal congruence invariance: if `M ≻ s I` and `Oᵀ * O = 1` (orthogonal), then `O * M * Oᵀ ≻ s I`.
2. Direct-sum minimum: if `M ≻ s I` and `M' ≻ s' I`, then `fromBlocks M 0 0 M' ≻ min s s' I`.
3. Schur-complement & partial-overlap inequality (Eqs. (83)–(92)): for any real symmetric
   `Σ''' = fromBlocks A B Bᵀ C ≻ s I` with `s ≥ 0` and `C = fromBlocks C₁ C₂ C₂ᵀ C₃`,
   - `C - s • 1 ≻ 0` is invertible and `A - B * (C - s • 1)⁻¹ * Bᵀ ≻ s I` (Eq. (85)), and
   - the partial-overlap conditional covariance matrix `Σ'' = A - B * (fromBlocks C₁⁻¹ 0 0 0) * Bᵀ`
     satisfies `Σ'' ≻ s I` (Eq. (92))!
   Hence (for nonempty modes) `gaussianDepth Σ'' ≤ gaussianDepth Σ'''`! -/
theorem lemma3_part2_partial_overlap_monotonicity :
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (M O : Matrix ι ι ℝ) (s : ℝ),
      MatStrictLowerBound M s → Oᵀ * O = 1 → O * Oᵀ = 1 →
      MatStrictLowerBound (O * M * Oᵀ) s) ∧
    (∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
        (M : Matrix ι₁ ι₁ ℝ) (M' : Matrix ι₂ ι₂ ℝ) (s s' : ℝ),
      MatStrictLowerBound M s → MatStrictLowerBound M' s' →
      MatStrictLowerBound (Matrix.fromBlocks M 0 0 M') (min s s')) ∧
    (∀ {ιA ι₁ ι₂ : Type*} [Fintype ιA] [Fintype ι₁] [Fintype ι₂]
        [DecidableEq ιA] [DecidableEq ι₁] [DecidableEq ι₂]
        (A : Matrix ιA ιA ℝ) (B : Matrix ιA (ι₁ ⊕ ι₂) ℝ)
        (C₁ : Matrix ι₁ ι₁ ℝ) (C₂ : Matrix ι₁ ι₂ ℝ) (C₃ : Matrix ι₂ ι₂ ℝ) {s : ℝ},
      0 ≤ s →
      let C := Matrix.fromBlocks C₁ C₂ C₂ᵀ C₃
      let Sig3 := Matrix.fromBlocks A B Bᵀ C
      let CprojInv := Matrix.fromBlocks C₁⁻¹ (0 : Matrix ι₁ ι₂ ℝ) 0 0
      let Sig2 := A - B * CprojInv * Bᵀ
      MatStrictLowerBound Sig3 s →
      MatStrictLowerBound (C - s • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)) 0 ∧
      MatStrictLowerBound (A - B * (C - s • 1)⁻¹ * Bᵀ) s ∧
      MatStrictLowerBound Sig2 s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι _ _ M O s ⟨hMsym, hMpos⟩ hOTO hOOT
    refine ⟨?_, fun v hv => ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hMsym.eq, Matrix.mul_assoc]
    · let u : ι → ℝ := Oᵀ.mulVec v
      have hu : u ≠ 0 := by
        intro h0
        apply hv
        have : O.mulVec u = 0 := by rw [h0, Matrix.mulVec_zero]
        simpa [u, Matrix.mulVec_mulVec, hOOT, Matrix.one_mulVec] using this
      have hnorm : u ⬝ᵥ u = v ⬝ᵥ v := by
        simp only [u]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hOOT,
          Matrix.one_mulVec]
      have hquad : v ⬝ᵥ (O * M * Oᵀ).mulVec v = u ⬝ᵥ M.mulVec u := by
        calc
          v ⬝ᵥ (O * M * Oᵀ).mulVec v
            = v ⬝ᵥ O.mulVec (M.mulVec (Oᵀ.mulVec v)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (v ᵥ* O) ⬝ᵥ M.mulVec u := Matrix.dotProduct_mulVec v O (M.mulVec u)
          _ = (Oᵀ.mulVec v) ⬝ᵥ M.mulVec u := by
                nth_rw 1 [← Matrix.transpose_transpose O]
                rw [Matrix.vecMul_transpose]
          _ = u ⬝ᵥ M.mulVec u := rfl
      rw [hquad, ← hnorm]
      exact hMpos u hu
  · intro ι₁ ι₂ _ _ M M' s s' ⟨hMsym, hMpos⟩ ⟨hM'sym, hM'pos⟩
    refine ⟨?_, fun v hv => ?_⟩
    · ext a b
      cases a <;> cases b <;> simp [Matrix.fromBlocks, hMsym.apply, hM'sym.apply]
    · let x : ι₁ → ℝ := v ∘ Sum.inl
      let y : ι₂ → ℝ := v ∘ Sum.inr
      have hvv : v ⬝ᵥ v = x ⬝ᵥ x + y ⬝ᵥ y := by
        simp [dotProduct, x, y]
      have hq : v ⬝ᵥ (Matrix.fromBlocks M 0 0 M').mulVec v =
          x ⬝ᵥ M.mulVec x + y ⬝ᵥ M'.mulVec y := by
        simp [dotProduct, Matrix.mulVec, x, y, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
      have hx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
      have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun j _ => mul_self_nonneg (y j)
      have hle_x : min s s' * (x ⬝ᵥ x) ≤ x ⬝ᵥ M.mulVec x := by
        by_cases hx0 : x = 0
        · simp [hx0]
        · exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left s s') hx_nn)
            (hMpos x hx0))
      have hle_y : min s s' * (y ⬝ᵥ y) ≤ y ⬝ᵥ M'.mulVec y := by
        by_cases hy0 : y = 0
        · simp [hy0]
        · exact le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right s s') hy_nn)
            (hM'pos y hy0))
      rw [hvv, hq, mul_add]
      by_cases hx0 : x = 0
      · have hy0 : y ≠ 0 := by
          intro hy; apply hv; ext a; cases a with
          | inl i => exact congr_fun hx0 i
          | inr j => exact congr_fun hy j
        have hlt_y := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right s s') hy_nn)
          (hM'pos y hy0)
        linarith
      · have hlt_x := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left s s') hx_nn)
          (hMpos x hx0)
        linarith
  · intro ιA ι₁ ι₂ _ _ _ _ _ _ A B C₁ C₂ C₃ s hs0 C Sig3 CprojInv Sig2 hSig
    have ⟨hA_s, hC_s⟩ := (lemma3_part1_partial_trace_monotonicity A B C).1 s hSig
    -- 1. `C - s • 1 ≻ 0`
    have hCs0 : MatStrictLowerBound (C - s • (1 : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ)) 0 := by
      refine ⟨?_, fun y hy => ?_⟩
      · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
          hC_s.1.eq]
      · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, zero_mul]
        linarith [hC_s.2 y hy]
    have ⟨_, hCsR, _, hCsInvSym⟩ := matPD_inv_symm (C - s • 1) hCs0
    -- 2. Schur complement `A - B * (C - s • 1)⁻¹ * Bᵀ ≻ s I` (Eq. (85))
    have hSchur : MatStrictLowerBound (A - B * (C - s • 1)⁻¹ * Bᵀ) s := by
      refine ⟨?_, fun x hx => ?_⟩
      · rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hA_s.1.eq, hCsInvSym.eq, Matrix.mul_assoc]
      · let y : ι₁ ⊕ ι₂ → ℝ := -((C - s • 1)⁻¹.mulVec (Bᵀ.mulVec x))
        let v : ιA ⊕ (ι₁ ⊕ ι₂) → ℝ := Sum.elim x y
        have hv : v ≠ 0 := by
          intro h0; apply hx; ext i; exact congr_fun h0 (Sum.inl i)
        have hlt := hSig.2 v hv
        -- Compute `vᵀ (Sig3 - s I) v = xᵀ (A - s I - B (C - s I)⁻¹ Bᵀ) x`
        have hCy : (C - s • 1).mulVec y = -(Bᵀ.mulVec x) := by
          dsimp only [y]
          rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hCsR, Matrix.one_mulVec]
        have hSigv : v ⬝ᵥ Sig3.mulVec v - s * (v ⬝ᵥ v) =
            x ⬝ᵥ (A - B * (C - s • 1)⁻¹ * Bᵀ).mulVec x - s * (x ⬝ᵥ x) := by
          have hv1 : v ⬝ᵥ v = x ⬝ᵥ x + y ⬝ᵥ y := by simp [v, dotProduct]
          have hv2 : v ⬝ᵥ Sig3.mulVec v =
              x ⬝ᵥ A.mulVec x + x ⬝ᵥ B.mulVec y + y ⬝ᵥ Bᵀ.mulVec x + y ⬝ᵥ C.mulVec y := by
            simp only [v, Sig3, dotProduct, Matrix.mulVec, Matrix.fromBlocks, Fintype.sum_sum_type,
              Sum.elim_inl, Sum.elim_inr, Matrix.of_apply]
            simp only [mul_add, Finset.sum_add_distrib]
            ring
          have hcross : y ⬝ᵥ Bᵀ.mulVec x = x ⬝ᵥ B.mulVec y := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
          have hCdiff : y ⬝ᵥ C.mulVec y - s * (y ⬝ᵥ y) = -(y ⬝ᵥ Bᵀ.mulVec x) := by
            have h1 : y ⬝ᵥ (C - s • 1).mulVec y = y ⬝ᵥ C.mulVec y - s * (y ⬝ᵥ y) := by
              rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
                dotProduct_smul, smul_eq_mul]
            rw [← h1, hCy, dotProduct_neg]
          have hBy : x ⬝ᵥ B.mulVec y = -(x ⬝ᵥ (B * (C - s • 1)⁻¹ * Bᵀ).mulVec x) := by
            simp only [y, Matrix.mulVec_neg, dotProduct_neg, Matrix.mul_assoc, Matrix.mulVec_mulVec]
          rw [hv1, hv2, Matrix.sub_mulVec, dotProduct_sub]
          linarith
        linarith
    -- 3. `C ≻ 0` and `(C - s • 1)⁻¹ ⪰ C⁻¹ ⪰ CprojInv` (Eqs. (86)–(92))
    have hCle : ∀ y : ι₁ ⊕ ι₂ → ℝ, y ⬝ᵥ (C - s • 1).mulVec y ≤ y ⬝ᵥ C.mulVec y := fun y => by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul]
      have hy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
      nlinarith
    have ⟨hC0, hinv_mono⟩ := matPD_inv_antitone (C - s • 1) C hCs0 hC_s.1 hCle
    have ⟨hC1_0, hproj_le⟩ := blockPD_inv_ge_projInv C₁ C₂ C₃ hC0
    have ⟨_, _, _, hC1InvSym⟩ := matPD_inv_symm C₁ hC1_0
    have hCprojSym : CprojInv.IsSymm := by
      ext a b
      cases a <;> cases b <;> simp [CprojInv, Matrix.fromBlocks, hC1InvSym.apply]
    refine ⟨hCs0, hSchur, ?_, fun x hx => ?_⟩
    · dsimp only [Sig2]
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hA_s.1.eq, hCprojSym.eq, Matrix.mul_assoc]
    · have h1 := hSchur.2 x hx
      let w : ι₁ ⊕ ι₂ → ℝ := Bᵀ.mulVec x
      have hcomp : w ⬝ᵥ CprojInv.mulVec w ≤ w ⬝ᵥ (C - s • 1)⁻¹.mulVec w :=
        le_trans (hproj_le w) (hinv_mono w)
      have hrew1 : x ⬝ᵥ (B * CprojInv * Bᵀ).mulVec x = w ⬝ᵥ CprojInv.mulVec w := by
        calc
          x ⬝ᵥ (B * CprojInv * Bᵀ).mulVec x
            = x ⬝ᵥ B.mulVec (CprojInv.mulVec (Bᵀ.mulVec x)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (x ᵥ* B) ⬝ᵥ CprojInv.mulVec w := Matrix.dotProduct_mulVec x B (CprojInv.mulVec w)
          _ = (Bᵀ.mulVec x) ⬝ᵥ CprojInv.mulVec w := by
                nth_rw 1 [← Matrix.transpose_transpose B]
                rw [Matrix.vecMul_transpose]
          _ = w ⬝ᵥ CprojInv.mulVec w := rfl
      have hrew2 : x ⬝ᵥ (B * (C - s • 1)⁻¹ * Bᵀ).mulVec x = w ⬝ᵥ (C - s • 1)⁻¹.mulVec w := by
        calc
          x ⬝ᵥ (B * (C - s • 1)⁻¹ * Bᵀ).mulVec x
            = x ⬝ᵥ B.mulVec ((C - s • 1)⁻¹.mulVec (Bᵀ.mulVec x)) := by
                rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          _ = (x ᵥ* B) ⬝ᵥ (C - s • 1)⁻¹.mulVec w :=
                Matrix.dotProduct_mulVec x B ((C - s • 1)⁻¹.mulVec w)
          _ = (Bᵀ.mulVec x) ⬝ᵥ (C - s • 1)⁻¹.mulVec w := by
                nth_rw 1 [← Matrix.transpose_transpose B]
                rw [Matrix.vecMul_transpose]
          _ = w ⬝ᵥ (C - s • 1)⁻¹.mulVec w := rfl
      simp only [Sig2, Matrix.sub_mulVec, dotProduct_sub] at h1 ⊢
      linarith

/-- **Section 5.3 p. 13, Appendix C Eq. (60)/(62), & Theorem 1 Eqs. (37), (65)–(75)**
(Loss-channel depth scaling, exact Algorithm 2 complexity bound in `(k, ε, ε', δ, τ)`, and both
polynomial-time logarithmic regimes `k = O(log m)` and `τ = O(log m / k)`):
1. Uniform loss scaling: under `s = η * t + (1 - η)`, `(1 - s) / 2 = η * ((1 - t) / 2)`.
2. Complexity bound (Eqs. (37), (65)–(75)): for `τ ∈ [0, 1/2]`, `s = 1 - 2 τ` gives
   `2 / (s + 1) = 1 / (1 - τ)`, so the combined three-subroutine range-squared factor satisfies
   `(2 / (s + 1))^(2k + 2) + (2 / (s + 1))^(2k + 2) + (2 / (s + 1))^(4k + 2) ≤ 3 / (1 - τ)^(4k + 2)`.
   With Lemma 2's precision `ε_sub = (ε' / 2)^4 * ε` and failure `δ_sub = δ / 3`, the total sample
   count is bounded by `(1536 / (ε^2 * ε'^8 * (1 - τ)^(4k + 2))) * ln(6 / δ)`.
3. Logarithmic regime 1 (`k ≤ c * ln m`, `m ≥ 1`, `τ ∈ [0, 1/2]`):
   `1 / (1 - τ)^(4k + 2) ≤ 4 * m ^ (4 * c * Real.log 2)`.
4. Logarithmic regime 2 (`k ≥ 1`, `m ≥ 1`, `τ ∈ [0, 1/2]`, `τ ≤ c * ln m / k`):
   `1 / (1 - τ)^(4k + 2) ≤ 4 * m ^ (8 * c * Real.log 2)`. -/
theorem theorem1_complexity_and_logarithmic_regimes :
    (∀ η t : ℝ, (1 - (η * t + (1 - η))) / 2 = η * ((1 - t) / 2)) ∧
    (∀ (k : ℕ) {τ ε ε' δ : ℝ}, 0 ≤ τ → τ ≤ 1 / 2 → 0 < ε → 0 < ε' → 0 < δ → δ ≤ 1 →
      let s : ℝ := 1 - 2 * τ
      let εsub : ℝ := (ε' / 2) ^ 4 * ε
      2 / (s + 1) = 1 / (1 - τ) ∧
      ((2 / (s + 1)) ^ (k + 1)) ^ 2 + ((2 / (s + 1)) ^ (k + 1)) ^ 2 +
          ((2 / (s + 1)) ^ (2 * k + 1)) ^ 2 ≤ 3 / (1 - τ) ^ (4 * k + 2) ∧
      (2 / εsub ^ 2) * (((2 / (s + 1)) ^ (k + 1)) ^ 2 + ((2 / (s + 1)) ^ (k + 1)) ^ 2 +
          ((2 / (s + 1)) ^ (2 * k + 1)) ^ 2) * Real.log (6 / δ) ≤
        (1536 / (ε ^ 2 * ε' ^ 8 * (1 - τ) ^ (4 * k + 2))) * Real.log (6 / δ)) ∧
    (∀ {k : ℕ} {m c τ : ℝ}, 1 ≤ m → 0 ≤ c → 0 ≤ τ → τ ≤ 1 / 2 → (k : ℝ) ≤ c * Real.log m →
      1 / (1 - τ) ^ (4 * k + 2) ≤ 4 * m ^ (4 * c * Real.log 2)) ∧
    (∀ {k : ℕ} {m c τ : ℝ}, 1 ≤ k → 1 ≤ m → 0 ≤ c → 0 ≤ τ → τ ≤ 1 / 2 →
      τ ≤ c * Real.log m / (k : ℝ) →
      1 / (1 - τ) ^ (4 * k + 2) ≤ 4 * m ^ (8 * c * Real.log 2)) := by
  refine ⟨fun η t => by ring, ?_, ?_, ?_⟩
  · intro k τ ε ε' δ hτ0 hτ1 hε hε' hδ0 hδ1 s εsub
    have h1mτ : 0 < 1 - τ := by linarith
    have hs1 : s + 1 = 2 * (1 - τ) := by simp only [s]; ring
    have hratio : 2 / (s + 1) = 1 / (1 - τ) := by
      rw [hs1]; field_simp [ne_of_gt h1mτ]
    have hinv_ge1 : 1 ≤ 1 / (1 - τ) := (one_le_div h1mτ).mpr (by linarith)
    have hpow_le : (1 / (1 - τ)) ^ (2 * k + 2) ≤ (1 / (1 - τ)) ^ (4 * k + 2) :=
      pow_le_pow_right₀ hinv_ge1 (by omega)
    have hsum_le :
        ((2 / (s + 1)) ^ (k + 1)) ^ 2 + ((2 / (s + 1)) ^ (k + 1)) ^ 2 +
            ((2 / (s + 1)) ^ (2 * k + 1)) ^ 2 ≤ 3 / (1 - τ) ^ (4 * k + 2) := by
      rw [hratio, ← pow_mul, ← pow_mul]
      have he1 : (k + 1) * 2 = 2 * k + 2 := by ring
      have he2 : (2 * k + 1) * 2 = 4 * k + 2 := by ring
      rw [he1, he2]
      have h3 : (1 / (1 - τ)) ^ (4 * k + 2) = 1 / (1 - τ) ^ (4 * k + 2) := by
        rw [one_div, inv_pow, ← one_div]
      have h3' : 3 / (1 - τ) ^ (4 * k + 2) = 3 * (1 / (1 - τ) ^ (4 * k + 2)) := by ring
      linarith
    refine ⟨hratio, hsum_le, ?_⟩
    have hlog_nn : 0 ≤ Real.log (6 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hcoeff : 2 / εsub ^ 2 * (3 / (1 - τ) ^ (4 * k + 2)) =
        1536 / (ε ^ 2 * ε' ^ 8 * (1 - τ) ^ (4 * k + 2)) := by
      simp only [εsub]
      field_simp [ne_of_gt hε, ne_of_gt hε', ne_of_gt h1mτ]
      ring
    calc
      (2 / εsub ^ 2) * (((2 / (s + 1)) ^ (k + 1)) ^ 2 + ((2 / (s + 1)) ^ (k + 1)) ^ 2 +
          ((2 / (s + 1)) ^ (2 * k + 1)) ^ 2) * Real.log (6 / δ)
        ≤ (2 / εsub ^ 2) * (3 / (1 - τ) ^ (4 * k + 2)) * Real.log (6 / δ) := by
            refine mul_le_mul_of_nonneg_right ?_ hlog_nn
            exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (1536 / (ε ^ 2 * ε' ^ 8 * (1 - τ) ^ (4 * k + 2))) * Real.log (6 / δ) := by rw [hcoeff]
  · intro k m c τ hm hc hτ0 hτ1 hk
    have hm0 : 0 < m := by linarith
    have h1mτ : 1 / 2 ≤ 1 - τ := by linarith
    have hbase : 1 / (1 - τ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < 1 - τ)]; linarith
    have hpow : 1 / (1 - τ) ^ (4 * k + 2) ≤ (2 : ℝ) ^ (4 * k + 2) := by
      have h1 : 1 / (1 - τ) ^ (4 * k + 2) = (1 / (1 - τ)) ^ (4 * k + 2) := by
        rw [one_div, ← inv_pow, ← one_div]
      rw [h1]
      exact pow_le_pow_left₀ (by positivity) hbase (4 * k + 2)
    have h2pow : (2 : ℝ) ^ (4 * k + 2) = 4 * Real.exp ((4 * (k : ℝ)) * Real.log 2) := by
      rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm _ (4 : ℝ)]
      congr 1
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hexp_le : Real.exp ((4 * (k : ℝ)) * Real.log 2) ≤ m ^ (4 * c * Real.log 2) := by
      rw [Real.rpow_def_of_pos hm0]
      refine Real.exp_le_exp.mpr ?_
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    linarith
  · intro k m c τ hk1 hm hc hτ0 hτ1 hτ
    have hm0 : 0 < m := by linarith
    have h1mτ : 0 < 1 - τ := by linarith
    -- Convexity of `exp` between `0` and `-log 2`: `exp(-(2 ln 2) τ) ≤ 1 - τ`, hence `1/(1-τ) ≤ exp((2 ln 2) τ)`.
    have hexp_lb : Real.exp (-(2 * Real.log 2) * τ) ≤ 1 - τ := by
      have hw1 : 0 ≤ 1 - 2 * τ := by linarith
      have hw2 : 0 ≤ 2 * τ := by linarith
      have hwsum : (1 - 2 * τ) + 2 * τ = 1 := by ring
      have hcomb : (1 - 2 * τ) * (0 : ℝ) + 2 * τ * (-Real.log 2) = -(2 * Real.log 2) * τ := by ring
      have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2)) hw1 hw2 hwsum
      simp only [smul_eq_mul, hcomb, Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hcv
      linarith
    have hinv_le : 1 / (1 - τ) ≤ Real.exp ((2 * Real.log 2) * τ) := by
      rw [div_le_iff₀ h1mτ]
      have hmul := mul_le_mul_of_nonneg_right hexp_lb (le_of_lt (Real.exp_pos ((2 * Real.log 2) * τ)))
      have hprod : Real.exp (-(2 * Real.log 2) * τ) * Real.exp ((2 * Real.log 2) * τ) = 1 := by
        rw [← Real.exp_add]
        have : -(2 * Real.log 2) * τ + (2 * Real.log 2) * τ = 0 := by ring
        rw [this, Real.exp_zero]
      linarith
    have hpow4k : 1 / (1 - τ) ^ (4 * k) ≤ m ^ (8 * c * Real.log 2) := by
      have h1 : 1 / (1 - τ) ^ (4 * k) = (1 / (1 - τ)) ^ (4 * k) := by
        rw [one_div, ← inv_pow, ← one_div]
      rw [h1]
      calc
        (1 / (1 - τ)) ^ (4 * k) ≤ (Real.exp ((2 * Real.log 2) * τ)) ^ (4 * k) :=
            pow_le_pow_left₀ (by positivity) hinv_le (4 * k)
        _ = Real.exp (((4 * k : ℕ) : ℝ) * ((2 * Real.log 2) * τ)) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (Real.log m * (8 * c * Real.log 2)) := by
            refine Real.exp_le_exp.mpr ?_
            have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1)
            have hkt : (k : ℝ) * τ ≤ c * Real.log m := by
              have := (le_div_iff₀ hkpos).mp hτ
              linarith
            have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            push_cast
            nlinarith
        _ = m ^ (8 * c * Real.log 2) := (Real.rpow_def_of_pos hm0 _).symm
    have hsq_le : 1 / (1 - τ) ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos h1mτ)]
      nlinarith
    have hsplit : 1 / (1 - τ) ^ (4 * k + 2) = (1 / (1 - τ) ^ 2) * (1 / (1 - τ) ^ (4 * k)) := by
      rw [pow_add]; field_simp [ne_of_gt h1mτ]
    rw [hsplit]
    exact mul_le_mul hsq_le hpow4k (by positivity) (by norm_num)

end QatlibQuantumMachineLearning.Papers.PhaseNegQK24
