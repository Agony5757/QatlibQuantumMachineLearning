/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Shot-Frugal and Robust Quantum Kernel Classifiers (`ShotFrugalQK22`)

Formalization and source-level mathematical audit of:
Abhay Shastry, Abhijith Jayakumar, Apoorva D. Patel, and Chiranjib Bhattacharyya,
*Shot-frugal and Robust quantum kernel classifiers*,
`arXiv:2210.06971v3` (31 Dec 2023).

## Contents

1. **Quantum Sampling Noise, Exact GATES/SWAP Variances & Uncertainty Model (`c001` + `e001`)**:
   - Exact finite-product distribution infrastructure, Bernoulli Hoeffding sub-Gaussian MGF bound,
     independent linear combination closure (Fact 2), and Lemma 1 tail sufficiency (Eqs. (1)–(4)):
     `bernoulli_hoeffding_subG`, `finProdDist_linear_subG`, `subG_chernoff_and_lemma1`.
   - Exact unbiasedness, exact variances `K*(1 - K*)/N` (GATES) and `(1 - (K*)^2)/N` (SWAP),
     variance domination `Var(GATES) ≤ Var(SWAP)` (Eqs. (C3)–(C4)), universal Hoeffding
     sub-Gaussian constants `c = 1` (GATES) and `c = 2` (SWAP) (Definition 7 Eq. (20), `(UM)`),
     and independent noise variance additivity (Appendix B Eq. (B2)):
     `gates_swap_mean_var_and_subG`.
   - Confirmed counterexample `erratum_e001_fact1_bernoulli_subG_false` refuting Section II Fact 1
     (p. 3), which falsely claims `X/N - p ~ SubG(σ^2)` for any `σ^2 ≥ Var(Z)`.

2. **Pointwise Reliability, Margin-Error Union Bound & Corollaries (`c002` + `e002`)**:
   - Theorem 1 (Eq. (21), Eqs. (E1)–(E2)) for nonzero exact score `g*(x) ≠ 0`, with explicit
     separate treatment of tied scores `g*(x) = 0`: `theorem1_pointwise_reliability_and_ties`.
   - Theorem 2 (Eqs. (24)–(25), Eqs. (E3)–(E6)) via finite union bound, Remark 2 (Eq. (29)),
     Corollaries 2.2 & 2.3 (pp. 8, 23), and repaired Corollary 2.1 under symmetric margin
     `γ_abs ≤ min_i |g*(x_i)|`: `theorem2_margin_error_remark2_and_corollaries`.
   - Confirmed counterexample `erratum_e002_corollary21_misclassified_reliability_false` refuting
     Corollary 2.1 Eqs. (26)–(28) & Eqs. (E7)–(E8) whenever `ε_0(f*) > 0` (`N = 5`, `δ = e^{-2}`).

3. **ShofaR & L1-ShofaR Programs (`c003` + `e003`)**:
   - Exact `PRIMAL-2` equivalence, `‖β‖_2 ≤ ‖β‖_1` L1 relaxation (`J_rob^* ≤ J_{L1-rob}^*`),
     PSD convexity, independent-`m^2` Theorem 3 / Corollary 3.1, and repaired symmetric shared-entry
     (`K_{ij} = K_{ji}`) Theorem 3 / Corollary 3.1 with exact `√2` diagonal shift factor:
     `theorem3_shofar_and_corollary31_l1_repaired`.
   - Confirmed counterexample `erratum_e003_theorem3_symmetric_variance_factor2` refuting
     Theorem 3 (suff-chance-2) & Eq. (E12) under symmetric shared entries `K_{ij} = K_{ji}` on an
     explicit `m = 5` quantum kernel (`M = 10` off-diagonal pairs, `11/1024 > e^{-5}`).

4. **ShofaR-Est & L1-ShofaR-Est Optimizer-Noise Audit (`c004` + `e004`)**:
   - Remark 3 (Eq. (37)) two-sided confidence interval and repaired uniform operator-norm
     `ShofaR-Est` & `L1-ShofaR-Est` dominance valid for data-dependent minimizers `β̂*(K̂)` with
     automatic PSD preservation: `remark3_and_repaired_shofar_est_uniform`.
   - Confirmed counterexample `erratum_e004_theorem4_optimizer_dependence_counterexample` refuting
     Theorem 4 Eq. (38) & Corollary 4.1 Eq. (45) via an explicit valid quantum kernel on `ℂ^{m+1}`
     and `K̂`-dependent direction `v(K̂)` showing `ShofaR-Est` and `L1-ShofaR-Est` become unbounded
     below (`< 0 ≤ J_rob^*`) with probability `≥ 1 - 4/√(m-1) - 8/(m-1)` (`≥ 11/18 > 1/2` at
     `m = 145, N = 100, T = 1, δ_2 = δ_1' = δ_2' = 1/4`).

5. **Precise Kernel Estimation & Depolarizing Device Noise (`c005` + `e005`)**:
   - Repaired Theorem 5 (Eq. (F1) with missing factor `2` inside `log`), exact Appendix G Eq. (G1)
     depolarizing trace formula `(1 - λ_i)(1 - λ_j) K_{ij} + (1 - (1 - λ_i)(1 - λ_j))/d` with
     bias-mitigation inversion, and Appendix G Eqs. (G4)–(G5) spectral shift PSD preservation:
     `repaired_theorem5_and_appendixG_depolarizing_shift`.
   - Confirmed counterexample `erratum_e005_theorem5_factor2_and_eqG2_inconsistency` refuting both
     Theorem 5 Eq. (F1) (`m_sv = M = 1, N = 1, ε = 1/4, δ = e^{-1/8}`) and Appendix G Eq. (G2)
     against Eq. (G1) on `|0⟩⟨0|` (`5/8 ≠ 7/8` at `λ = 1/2`, `1/2 ≠ 1` at `λ_i = 1, λ_j = 0`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ShotFrugalQK22

open scoped BigOperators Classical Matrix Real
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability

/-! ## Section 0: Finite-Product Distributions & Sub-Gaussian Infrastructure (`s001`) -/

/-- Finite product distribution of independent distributions `p i : FinDist Ω` indexed by `i : ι`. -/
noncomputable def finProdDist {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → FinDist Ω) : FinDist (ι → Ω) where
  prob ω := ∏ i : ι, (p i).prob (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => (p i).nonneg (ω i)
  sum_one := by
    rw [← Fintype.prod_sum (fun i x => (p i).prob x)]
    simp only [FinDist.sum_one, Finset.prod_const_one]

/-- Bernoulli distribution on `Bool` with `Pr[true] = p`, `Pr[false] = 1 - p`. -/
noncomputable def bernoulliDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> dsimp <;> linarith
  sum_one := by
    rw [Fintype.sum_bool]
    dsimp
    ring

/-- Fair coin distribution on `Bool` (`Pr[true] = Pr[false] = 1/2`). -/
noncomputable def fairBoolDist : FinDist Bool :=
  bernoulliDist (1 / 2) (by norm_num) (by norm_num)

/-- Centered Rademacher variable `±1/2` on `Bool`. -/
noncomputable def radHalf (b : Bool) : ℝ := if b then 1 / 2 else -(1 / 2)

/-- Sub-Gaussian predicate `X ~ SubG(σSq)` (Definition 1, Eq. (1)):
`E[X] = 0` and `E[exp(s * X)] ≤ exp(s^2 * σSq / 2)` for all `s ∈ ℝ`. -/
def IsSubG {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (X : Ω → ℝ) (σSq : ℝ) : Prop :=
  p.expect X = 0 ∧ ∀ s : ℝ, p.expect (fun ω => Real.exp (s * X ω)) ≤ Real.exp (s ^ 2 * σSq / 2)

/-- Confidence factor `κ(δ) = √(2 log(1 / δ))` (Lemma 1 Eq. (4)). -/
noncomputable def kappa (δ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.log (1 / δ))

/-- Finite-distribution variance `Var_p[X] = E_p[(X - E_p[X])^2]`. -/
noncomputable def finVar {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (X : Ω → ℝ) : ℝ :=
  p.expect (fun ω => (X ω - p.expect X) ^ 2)

/-- Finite-distribution Markov inequality for a nonnegative random variable. -/
theorem markov_finDist_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (Y : Ω → ℝ) (hY : ∀ ω, 0 ≤ Y ω) {t : ℝ} (ht : 0 < t) :
    eventProb p (Finset.univ.filter fun ω => t ≤ Y ω) ≤ p.expect Y / t := by
  rw [le_div_iff₀ ht]
  unfold eventProb FinDist.expect
  calc
    (∑ ω ∈ Finset.univ.filter fun ω => t ≤ Y ω, p.prob ω) * t
      = ∑ ω ∈ Finset.univ.filter fun ω => t ≤ Y ω, p.prob ω * t := Finset.sum_mul _ _ _
    _ ≤ ∑ ω ∈ Finset.univ.filter fun ω => t ≤ Y ω, p.prob ω * Y ω := by
          refine Finset.sum_le_sum fun ω hω => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
          exact mul_le_mul_of_nonneg_left hω (p.nonneg ω)
    _ ≤ ∑ ω : Ω, p.prob ω * Y ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (p.nonneg ω) (hY ω)

/-- Finite-distribution monotonicity of `eventProb`. -/
theorem eventProb_mono {Ω : Type*} [Fintype Ω] (p : FinDist Ω) {S T : Finset Ω} (h : S ⊆ T) :
    eventProb p S ≤ eventProb p T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => p.nonneg ω

/-- Product expectation identity for `finProdDist`:
`E[∏ i, g i (ω i)] = ∏ i, E_{p i}[g i]`. -/
theorem finProdDist_expect_prod {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → FinDist Ω) (g : ι → Ω → ℝ) :
    (finProdDist p).expect (fun ω => ∏ i : ι, g i (ω i)) = ∏ i : ι, (p i).expect (g i) := by
  unfold FinDist.expect finProdDist
  dsimp only
  have hrew : ∀ ω : ι → Ω,
      (∏ i : ι, (p i).prob (ω i)) * (∏ i : ι, g i (ω i)) =
        ∏ i : ι, ((p i).prob (ω i) * g i (ω i)) := fun ω =>
    (Finset.prod_mul_distrib).symm
  rw [Finset.sum_congr rfl fun ω _ => hrew ω]
  exact (Fintype.prod_sum (fun i x => (p i).prob x * g i x)).symm

/-- Marginal expectation of a single coordinate under `finProdDist`. -/
theorem finProdDist_expect_coord {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → FinDist Ω) (i₀ : ι) (f : Ω → ℝ) :
    (finProdDist p).expect (fun ω => f (ω i₀)) = (p i₀).expect f := by
  let g : ι → Ω → ℝ := fun i x => if i = i₀ then f x else 1
  have hfg : ∀ ω : ι → Ω, f (ω i₀) = ∏ i : ι, g i (ω i) := fun ω => by
    rw [Finset.prod_eq_single i₀]
    · simp [g]
    · intro i _ hi; simp [g, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : (finProdDist p).expect (fun ω => f (ω i₀)) =
      (finProdDist p).expect (fun ω => ∏ i : ι, g i (ω i)) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [hfg ω]
  rw [h1, finProdDist_expect_prod]
  rw [Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi
    simp only [g, hi, ↓reduceIte, FinDist.expect, mul_one, (p i).sum_one]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Marginal expectation of a product of two distinct coordinates under `finProdDist`. -/
theorem finProdDist_expect_pair {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → FinDist Ω) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) (f₁ f₂ : Ω → ℝ) :
    (finProdDist p).expect (fun ω => f₁ (ω i₁) * f₂ (ω i₂)) =
      (p i₁).expect f₁ * (p i₂).expect f₂ := by
  let g : ι → Ω → ℝ := fun i x => if i = i₁ then f₁ x else if i = i₂ then f₂ x else 1
  have hfg : ∀ ω : ι → Ω, f₁ (ω i₁) * f₂ (ω i₂) = ∏ i : ι, g i (ω i) := fun ω => by
    have hmem : ({i₁, i₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hprod_sub : ∏ i : ι, g i (ω i) = ∏ i ∈ ({i₁, i₂} : Finset ι), g i (ω i) := by
      refine (Finset.prod_subset hmem fun i _ hi => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [g, hi.1, hi.2]
    rw [hprod_sub, Finset.prod_pair hne]
    simp [g, hne.symm]
  have h1 : (finProdDist p).expect (fun ω => f₁ (ω i₁) * f₂ (ω i₂)) =
      (finProdDist p).expect (fun ω => ∏ i : ι, g i (ω i)) := by
    unfold FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    dsimp only
    rw [hfg ω]
  rw [h1, finProdDist_expect_prod]
  have hmem : ({i₁, i₂} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
  have hprod_sub : (∏ i : ι, (p i).expect (g i)) = ∏ i ∈ ({i₁, i₂} : Finset ι), (p i).expect (g i) := by
    refine (Finset.prod_subset hmem fun i _ hi => ?_).symm
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [g, hi.1, hi.2, ↓reduceIte, FinDist.expect, mul_one, (p i).sum_one]
  rw [hprod_sub, Finset.prod_pair hne]
  simp [g, hne.symm]

/-- Involution zero-expectation lemma for i.i.d. fair Rademacher coordinates:
if `g : (ι → Bool) → ℝ` does not depend on coordinate `i₀`, then `E[radHalf (ω i₀) * g ω] = 0`. -/
theorem finProdDist_fair_rad_mul_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ : ι) (g : (ι → Bool) → ℝ)
    (hindep : ∀ ω : ι → Bool, g (Function.update ω i₀ (!ω i₀)) = g ω) :
    (finProdDist (fun _ : ι => fairBoolDist)).expect (fun ω => radHalf (ω i₀) * g ω) = 0 := by
  let flip : (ι → Bool) → (ι → Bool) := fun ω => Function.update ω i₀ (!ω i₀)
  have hinv : ∀ ω, flip (flip ω) = ω := fun ω => by
    ext i
    by_cases hi : i = i₀
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hprob : ∀ ω, (finProdDist (fun _ : ι => fairBoolDist)).prob (flip ω) =
      (finProdDist (fun _ : ι => fairBoolDist)).prob ω := fun ω => by
    unfold finProdDist fairBoolDist bernoulliDist
    dsimp only
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi; cases ω i <;> norm_num [flip]
    · simp [flip, hi]
  have hrad : ∀ ω, radHalf (flip ω i₀) = -radHalf (ω i₀) := fun ω => by
    cases h : ω i₀ <;> simp [flip, radHalf, h]
  let S := (finProdDist (fun _ : ι => fairBoolDist)).expect (fun ω => radHalf (ω i₀) * g ω)
  have hneg : S = -S := by
    change ∑ ω : ι → Bool, (finProdDist (fun _ : ι => fairBoolDist)).prob ω * (radHalf (ω i₀) * g ω) =
      -(∑ ω : ι → Bool, (finProdDist (fun _ : ι => fairBoolDist)).prob ω * (radHalf (ω i₀) * g ω))
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mk flip flip hinv hinv) _ _ fun ω => ?_
    dsimp only [Equiv.coe_fn_mk]
    rw [hprob ω, hrad ω, hindep ω]
    ring
  linarith

/-- Centered Bernoulli Hoeffding sub-Gaussian lemma:
for `p ∈ [0, 1]`, the centered Bernoulli random variable `X(b) = (if b then 1 else 0) - p`
is `SubG(1 / 4)` (and its negation `p - (if b then 1 else 0)` is also `SubG(1 / 4)`). -/
theorem bernoulli_hoeffding_subG {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSubG (bernoulliDist p hp0 hp1) (fun b => (if b then (1 : ℝ) else 0) - p) (1 / 4) ∧
    IsSubG (bernoulliDist p hp0 hp1) (fun b => p - (if b then (1 : ℝ) else 0)) (1 / 4) := by
  have hscalar : ∀ h : ℝ, Real.exp (-p * h) * ((1 - p) + p * Real.exp h) ≤ Real.exp (h ^ 2 / 8) := by
    intro h
    have hpos : ∀ t : ℝ, 0 < (1 - p) + p * Real.exp t := fun t => by
      by_cases hpeq : p = 0
      · rw [hpeq]; norm_num
      · have hpp : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpeq)
        have : 0 < p * Real.exp t := mul_pos hpp (Real.exp_pos t)
        linarith
    let φ : ℝ → ℝ := fun t => -p * t + Real.log ((1 - p) + p * Real.exp t)
    let φ' : ℝ → ℝ := fun t => -p + (p * Real.exp t) / ((1 - p) + p * Real.exp t)
    have hderiv1 : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
      have hd1 : HasDerivAt (fun x : ℝ => -p * x) (-p) t := by
        simpa using (hasDerivAt_id t).const_mul (-p)
      have hd2 : HasDerivAt (fun x : ℝ => (1 - p) + p * Real.exp x) (p * Real.exp t) t :=
        ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
      exact hd1.add (hd2.log (ne_of_gt (hpos t)))
    have hderiv2 : ∀ t : ℝ,
        HasDerivAt φ'
          (((1 - p) * (p * Real.exp t)) / ((1 - p) + p * Real.exp t) ^ 2) t := fun t => by
      have hnum : HasDerivAt (fun x : ℝ => p * Real.exp x) (p * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul p
      have hden : HasDerivAt (fun x : ℝ => (1 - p) + p * Real.exp x) (p * Real.exp t) t :=
        hnum.const_add (1 - p)
      have htot := (hasDerivAt_const t (-p)).add (hnum.div hden (ne_of_gt (hpos t)))
      convert htot using 1
      field_simp [ne_of_gt (hpos t)]
      ring
    have hφ''_le : ∀ t : ℝ,
        ((1 - p) * (p * Real.exp t)) / ((1 - p) + p * Real.exp t) ^ 2 ≤ 1 / 4 := fun t => by
      rw [div_le_iff₀ (sq_pos_of_pos (hpos t))]
      nlinarith [sq_nonneg ((1 - p) - p * Real.exp t)]
    let g : ℝ → ℝ := fun t => t ^ 2 / 8 - φ t
    let g' : ℝ → ℝ := fun t => t / 4 - φ' t
    have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (t / 4) t := by
        have hp := (hasDerivAt_pow 2 t).div_const (8 : ℝ)
        convert hp using 1; ring
      exact h1.sub (hderiv1 t)
    have hg'_deriv : ∀ t : ℝ,
        HasDerivAt g' (1 / 4 - ((1 - p) * (p * Real.exp t)) / ((1 - p) + p * Real.exp t) ^ 2) t :=
      fun t => by
        have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) t := by
          simpa using (hasDerivAt_id t).div_const (4 : ℝ)
        exact h1.sub (hderiv2 t)
    have hg'_mono : Monotone g' :=
      monotone_of_deriv_nonneg (fun t => (hg'_deriv t).differentiableAt)
        (fun t => by rw [(hg'_deriv t).deriv]; linarith [hφ''_le t])
    have hg'0 : g' 0 = 0 := by simp [g', φ']
    have hg0 : g 0 = 0 := by simp [g, φ]
    have hgh_nn : 0 ≤ g h := by
      rcases le_total 0 h with hh | hh
      · have hmono : MonotoneOn g (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0)
            (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
            (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hg_deriv t).deriv]
              have h0t : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
              have := hg'_mono h0t
              linarith [hg'0])
        simpa [hg0] using hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hh hh
      · have hanti : AntitoneOn g (Set.Iic 0) :=
          antitoneOn_of_deriv_nonpos (convex_Iic 0)
            (fun t _ => (hg_deriv t).continuousAt.continuousWithinAt)
            (fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [(hg_deriv t).deriv]
              have ht0 : t ≤ (0 : ℝ) := le_of_lt (by simpa [interior_Iic] using ht)
              have := hg'_mono ht0
              linarith [hg'0])
        simpa [hg0] using hanti hh (show (0 : ℝ) ∈ Set.Iic 0 from le_rfl) hh
    have hφ_le : φ h ≤ h ^ 2 / 8 := by
      change 0 ≤ h ^ 2 / 8 - φ h at hgh_nn
      linarith
    calc
      Real.exp (-p * h) * ((1 - p) + p * Real.exp h) = Real.exp (φ h) := by
        simp only [φ, Real.exp_add, Real.exp_log (hpos h)]
      _ ≤ Real.exp (h ^ 2 / 8) := Real.exp_le_exp.mpr hφ_le
  have hpos_subG : IsSubG (bernoulliDist p hp0 hp1) (fun b => (if b then (1 : ℝ) else 0) - p) (1 / 4) := by
    refine ⟨?_, fun s => ?_⟩
    · unfold FinDist.expect bernoulliDist
      rw [Fintype.sum_bool]; dsimp; ring
    · unfold FinDist.expect bernoulliDist
      rw [Fintype.sum_bool]; dsimp
      have heq : p * Real.exp (s * (1 - p)) + (1 - p) * Real.exp (s * (0 - p)) =
          Real.exp (-p * s) * ((1 - p) + p * Real.exp s) := by
        have h1 : Real.exp (s * (1 - p)) = Real.exp (-p * s) * Real.exp s := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (s * (0 - p)) = Real.exp (-p * s) := by congr 1; ring
        rw [h1, h2]; ring
      rw [heq]
      have hr : s ^ 2 * (1 / 4 : ℝ) / 2 = s ^ 2 / 8 := by ring
      rw [hr]
      exact hscalar s
  refine ⟨hpos_subG, ?_, fun s => ?_⟩
  · unfold FinDist.expect bernoulliDist
    rw [Fintype.sum_bool]; dsimp; ring
  · have hrew : (fun b : Bool => Real.exp (s * (p - if b then (1 : ℝ) else 0))) =
        (fun b : Bool => Real.exp ((-s) * ((if b then (1 : ℝ) else 0) - p))) := by
      ext b; congr 1; ring
    rw [hrew]
    have h2 := hpos_subG.2 (-s)
    simpa [neg_sq] using h2

/-- Independent linear combination closure for sub-Gaussian variables (Fact 2 part 2 & App. C):
if `X i ~ SubG(σSq i)` under `p i`, then `Y(ω) = ∑ i, a i * X i (ω i)` is
`SubG(∑ i, (a i)^2 * σSq i)` under `finProdDist p`. -/
theorem finProdDist_linear_subG {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (p : ι → FinDist Ω) (X : ι → Ω → ℝ) (σSq : ι → ℝ) (a : ι → ℝ)
    (hsub : ∀ i, IsSubG (p i) (X i) (σSq i)) :
    IsSubG (finProdDist p) (fun ω => ∑ i : ι, a i * X i (ω i)) (∑ i : ι, (a i) ^ 2 * σSq i) := by
  refine ⟨?_, fun s => ?_⟩
  · unfold FinDist.expect
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hzero : ∀ i : ι, ∑ ω : ι → Ω, (finProdDist p).prob ω * (a i * X i (ω i)) = 0 := fun i => by
      have hmul : ∑ ω : ι → Ω, (finProdDist p).prob ω * (a i * X i (ω i)) =
          a i * (finProdDist p).expect (fun ω => X i (ω i)) := by
        unfold FinDist.expect
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω _ => by ring
      rw [hmul, finProdDist_expect_coord, (hsub i).1, mul_zero]
    simp_rw [hzero, Finset.sum_const_zero]
  · have hexp : (fun ω : ι → Ω => Real.exp (s * ∑ i : ι, a i * X i (ω i))) =
        (fun ω : ι → Ω => ∏ i : ι, Real.exp ((s * a i) * X i (ω i))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by congr 1; ring
    rw [hexp, finProdDist_expect_prod p (fun i x => Real.exp ((s * a i) * X i x))]
    have hprod_le : ∀ S : Finset ι,
        ∏ i ∈ S, (p i).expect (fun x => Real.exp ((s * a i) * X i x)) ≤
          ∏ i ∈ S, Real.exp ((s * a i) ^ 2 * σSq i / 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        have hi_nn : 0 ≤ (p i).expect (fun x => Real.exp ((s * a i) * X i x)) :=
          Finset.sum_nonneg fun x _ => mul_nonneg ((p i).nonneg x) (le_of_lt (Real.exp_pos _))
        have hS_nn : 0 ≤ ∏ j ∈ S, (p j).expect (fun x => Real.exp ((s * a j) * X j x)) :=
          Finset.prod_nonneg fun j _ =>
            Finset.sum_nonneg fun x _ => mul_nonneg ((p j).nonneg x) (le_of_lt (Real.exp_pos _))
        exact mul_le_mul ((hsub i).2 (s * a i)) ih hS_nn (le_of_lt (Real.exp_pos _))
    calc
      ∏ i : ι, (p i).expect (fun x => Real.exp ((s * a i) * X i x))
        ≤ ∏ i : ι, Real.exp ((s * a i) ^ 2 * σSq i / 2) := hprod_le Finset.univ
      _ = Real.exp (∑ i : ι, (s * a i) ^ 2 * σSq i / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (s ^ 2 * (∑ i : ι, (a i) ^ 2 * σSq i) / 2) := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring

/-- **Fact 2 & Lemma 1 (Section II, Eqs. (2)–(4), p. 3)**:
For any `Y ~ SubG(V)` with `V > 0`:
1. One-sided Chernoff tail: for `t ≥ 0`, `Pr[Y ≥ t] ≤ exp(-t^2 / (2 V))` (and `Pr[Y ≤ -t] ≤ exp(-t^2 / (2 V))`).
2. Two-sided Chernoff tail: for `t ≥ 0`, `Pr[|Y| ≥ t] ≤ 2 exp(-t^2 / (2 V))`.
3. Lemma 1 (Eqs. (3)–(4)): for `δ ∈ (0, 1]` and `t ≥ √V * κ(δ)` (where `κ(δ) = √(2 log(1/δ))`),
   `Pr[Y ≥ t] ≤ δ` (and `Pr[|Y| ≥ t] ≤ 2 δ`). -/
theorem subG_chernoff_and_lemma1 {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (Y : Ω → ℝ) {V : ℝ} (hV : 0 < V) (hsub : IsSubG p Y V) :
    (∀ {t : ℝ}, 0 ≤ t →
      eventProb p (Finset.univ.filter fun ω => t ≤ Y ω) ≤ Real.exp (-(t ^ 2) / (2 * V)) ∧
      eventProb p (Finset.univ.filter fun ω => t ≤ -Y ω) ≤ Real.exp (-(t ^ 2) / (2 * V)) ∧
      eventProb p (Finset.univ.filter fun ω => t ≤ |Y ω|) ≤ 2 * Real.exp (-(t ^ 2) / (2 * V))) ∧
    (∀ {δ t : ℝ}, 0 < δ → δ ≤ 1 → Real.sqrt V * kappa δ ≤ t →
      eventProb p (Finset.univ.filter fun ω => t ≤ Y ω) ≤ δ ∧
      eventProb p (Finset.univ.filter fun ω => t ≤ |Y ω|) ≤ 2 * δ) := by
  have hone : ∀ (Z : Ω → ℝ), IsSubG p Z V → ∀ {t : ℝ}, 0 ≤ t →
      eventProb p (Finset.univ.filter fun ω => t ≤ Z ω) ≤ Real.exp (-(t ^ 2) / (2 * V)) := by
    intro Z hZ t ht
    let lam : ℝ := t / V
    have hlam : 0 ≤ lam := div_nonneg ht (le_of_lt hV)
    have hsub_ev : (Finset.univ.filter fun ω => t ≤ Z ω) ⊆
        (Finset.univ.filter fun ω => Real.exp (lam * t) ≤ Real.exp (lam * Z ω)) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
    have hmono : eventProb p (Finset.univ.filter fun ω => t ≤ Z ω) ≤
        eventProb p (Finset.univ.filter fun ω => Real.exp (lam * t) ≤ Real.exp (lam * Z ω)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ev fun ω _ _ => p.nonneg ω
    have hmark := markov_finDist_nonneg p (fun ω => Real.exp (lam * Z ω))
      (fun ω => le_of_lt (Real.exp_pos _)) (Real.exp_pos (lam * t))
    calc
      eventProb p (Finset.univ.filter fun ω => t ≤ Z ω)
        ≤ p.expect (fun ω => Real.exp (lam * Z ω)) / Real.exp (lam * t) := le_trans hmono hmark
      _ ≤ Real.exp (lam ^ 2 * V / 2) / Real.exp (lam * t) :=
            div_le_div_of_nonneg_right (hZ.2 lam) (le_of_lt (Real.exp_pos _))
      _ = Real.exp (-(t ^ 2) / (2 * V)) := by
            rw [← Real.exp_sub]
            congr 1
            simp only [lam]
            field_simp [ne_of_gt hV]
            ring
  have hnegY : IsSubG p (fun ω => -Y ω) V := by
    refine ⟨?_, fun s => ?_⟩
    · unfold FinDist.expect
      simp_rw [mul_neg, Finset.sum_neg_distrib]
      have := hsub.1
      unfold FinDist.expect at this
      linarith
    · have hrew : (fun ω => Real.exp (s * -Y ω)) = (fun ω => Real.exp ((-s) * Y ω)) := by
        ext ω; congr 1; ring
      rw [hrew]
      simpa [neg_sq] using hsub.2 (-s)
  have hchern : ∀ {t : ℝ}, 0 ≤ t →
      eventProb p (Finset.univ.filter fun ω => t ≤ Y ω) ≤ Real.exp (-(t ^ 2) / (2 * V)) ∧
      eventProb p (Finset.univ.filter fun ω => t ≤ -Y ω) ≤ Real.exp (-(t ^ 2) / (2 * V)) ∧
      eventProb p (Finset.univ.filter fun ω => t ≤ |Y ω|) ≤ 2 * Real.exp (-(t ^ 2) / (2 * V)) := by
    intro t ht
    have h1 := hone Y hsub ht
    have h2 := hone (fun ω => -Y ω) hnegY ht
    refine ⟨h1, h2, ?_⟩
    set S1 := Finset.univ.filter fun ω => t ≤ Y ω
    set S2 := Finset.univ.filter fun ω => t ≤ -Y ω
    have hsub_u : (Finset.univ.filter fun ω => t ≤ |Y ω|) ⊆ S1 ∪ S2 := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S1, S2] at hω ⊢
      exact le_abs.mp hω
    have hmono : eventProb p (Finset.univ.filter fun ω => t ≤ |Y ω|) ≤ eventProb p (S1 ∪ S2) :=
      eventProb_mono p hsub_u
    have hunion : eventProb p (S1 ∪ S2) ≤ eventProb p S1 + eventProb p S2 := by
      unfold eventProb
      calc
        ∑ ω ∈ S1 ∪ S2, p.prob ω ≤ (∑ ω ∈ S1 ∪ S2, p.prob ω) + ∑ ω ∈ S1 ∩ S2, p.prob ω :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => p.nonneg ω)
        _ = (∑ ω ∈ S1, p.prob ω) + ∑ ω ∈ S2, p.prob ω := Finset.sum_union_inter
    linarith
  refine ⟨hchern, fun {δ t} hδ0 hδ1 ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  have htsq : 2 * V * Real.log (1 / δ) ≤ t ^ 2 := by
    have hsq : (Real.sqrt V * kappa δ) ^ 2 ≤ t ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) ht 2
    have hlhs : (Real.sqrt V * kappa δ) ^ 2 = 2 * V * Real.log (1 / δ) := by
      unfold kappa
      rw [mul_pow, Real.sq_sqrt (le_of_lt hV), Real.sq_sqrt (by linarith)]
      ring
    linarith
  have hexp_le : Real.exp (-(t ^ 2) / (2 * V)) ≤ δ := by
    have hneg : -(t ^ 2) / (2 * V) ≤ Real.log δ := by
      have hdiv : Real.log (1 / δ) ≤ t ^ 2 / (2 * V) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have hlinv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      have hneg_eq : -(t ^ 2) / (2 * V) = -(t ^ 2 / (2 * V)) := by ring
      linarith
    calc
      Real.exp (-(t ^ 2) / (2 * V)) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
      _ = δ := Real.exp_log hδ0
  have ⟨h1, _, h3⟩ := hchern ht0
  exact ⟨le_trans h1 hexp_le, by linarith⟩

/-- Sub-Gaussian tail bound for `0 ≤ V` (including degenerate `V = 0`):
if `Z ~ SubG(V)` and `2 V log(1 / δ) ≤ bound^2`, then `Pr[bound < Z] ≤ δ`, and if `0 < bound`
then also `Pr[bound ≤ Z] ≤ δ`. -/
theorem subG_tail_le_delta_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (dist : FinDist Ω) (Z : Ω → ℝ) {V bound δ : ℝ}
    (hVnn : 0 ≤ V) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hZ : IsSubG dist Z V)
    (hsq : 2 * V * Real.log (1 / δ) ≤ bound ^ 2) (hbd : 0 ≤ bound) :
    eventProb dist (Finset.univ.filter fun ω => bound < Z ω) ≤ δ ∧
    (0 < bound → eventProb dist (Finset.univ.filter fun ω => bound ≤ Z ω) ≤ δ) := by
  by_cases hV0 : V = 0
  · rw [hV0] at hZ
    have hzero_ae : ∀ ω, dist.prob ω ≠ 0 → Z ω ≤ 0 := fun ω hω => by
      by_contra hgt; push Not at hgt
      have hppos : 0 < dist.prob ω := lt_of_le_of_ne (dist.nonneg ω) (Ne.symm hω)
      let s : ℝ := Real.log (2 / dist.prob ω) / Z ω
      have hle := hZ.2 s
      simp only [mul_zero, zero_div, Real.exp_zero] at hle
      have hsingle : dist.prob ω * Real.exp (s * Z ω) ≤ dist.expect (fun ω' => Real.exp (s * Z ω')) := by
        unfold FinDist.expect
        exact Finset.single_le_sum
          (f := fun ω' => dist.prob ω' * Real.exp (s * Z ω'))
          (fun ω' _ => mul_nonneg (dist.nonneg ω') (le_of_lt (Real.exp_pos _)))
          (Finset.mem_univ ω)
      have hval : dist.prob ω * Real.exp (s * Z ω) = 2 := by
        have hs : s * Z ω = Real.log (2 / dist.prob ω) := div_mul_cancel₀ _ (ne_of_gt hgt)
        rw [hs, Real.exp_log (by positivity)]
        exact mul_div_cancel₀ _ (ne_of_gt hppos)
      linarith
    refine ⟨?_, fun hbd_pos => ?_⟩
    · have hsum0 : eventProb dist (Finset.univ.filter fun ω => bound < Z ω) = 0 := by
        unfold eventProb
        refine Finset.sum_eq_zero fun ω hω => ?_
        by_contra hne
        have := hzero_ae ω hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        linarith
      rw [hsum0]; exact le_of_lt hδ0
    · have hsum0 : eventProb dist (Finset.univ.filter fun ω => bound ≤ Z ω) = 0 := by
        unfold eventProb
        refine Finset.sum_eq_zero fun ω hω => ?_
        by_contra hne
        have := hzero_ae ω hne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
        linarith
      rw [hsum0]; exact le_of_lt hδ0
  · have hVpos : 0 < V := lt_of_le_of_ne hVnn (Ne.symm hV0)
    have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have ht_ge : Real.sqrt V * kappa δ ≤ bound := by
      have hsq' : (Real.sqrt V * kappa δ) ^ 2 ≤ bound ^ 2 := by
        unfold kappa
        rw [mul_pow, Real.sq_sqrt (le_of_lt hVpos), Real.sq_sqrt (by linarith)]
        linarith
      nlinarith [Real.sqrt_nonneg V, Real.sqrt_nonneg (2 * Real.log (1 / δ)),
        sq_nonneg (Real.sqrt V * kappa δ - bound)]
    have hle := ((subG_chernoff_and_lemma1 dist Z hVpos hZ).2 hδ0 hδ1 ht_ge).1
    have hsub_ev : (Finset.univ.filter fun ω => bound < Z ω) ⊆
        (Finset.univ.filter fun ω => bound ≤ Z ω) := by
      intro ω hω; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact le_of_lt hω
    exact ⟨le_trans (eventProb_mono dist hsub_ev) hle, fun _ => hle⟩

/-- Elementary `ℓ₂ ≤ ℓ₁` norm inequality `√(∑ β_j^2) ≤ ∑ |β_j|`. -/
theorem l2_le_l1 {m : ℕ} (β : Fin m → ℝ) :
    Real.sqrt (∑ j : Fin m, (β j) ^ 2) ≤ ∑ j : Fin m, |β j| := by
  have hsum_nn : 0 ≤ ∑ j : Fin m, |β j| := Finset.sum_nonneg fun j _ => abs_nonneg (β j)
  have hsq : ∑ j : Fin m, (β j) ^ 2 ≤ (∑ j : Fin m, |β j|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, |β i| * |β j| =
        (∑ i : Fin m, |β i| * |β i|) +
          ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), |β i| * |β j| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr (by ext j; simp [Finset.mem_erase]) fun _ _ => rfl
    rw [hsplit]
    have hdiag : ∑ i : Fin m, |β i| * |β i| = ∑ i : Fin m, (β i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by rw [← sq, sq_abs]
    have hoff : 0 ≤ ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), |β i| * |β j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  rw [Real.sqrt_le_left hsum_nn]
  exact hsq

/-! ## Section 1: GATES vs SWAP Variances & Uncertainty Model (`c001` + `e001`) -/

/-- **Section III.B, Definition 7 Eq. (20), `(GATES)`, `(SWAP)`, `(UM)`, & Appendix C Eqs. (C3)–(C5)**
(Exact unbiasedness, exact variances, variance domination `Var(GATES) ≤ Var(SWAP)`, universal
sub-Gaussian constants `c = 1` vs `c = 2`, and Appendix B Eq. (B2) independent noise additivity):
For any true kernel value `K* ∈ [0, 1]` and `N ≥ 1` independent shots:
1. GATES (`K_G = (1/N) ∑ B_k(K*)`): `E[K_G] = K*`, `Var[K_G] = K*(1 - K*)/N ≤ 1/(4N)`, and
   `ΔK_G = K* - K_G ~ SubG(1^2 / (4 N))` (`c = 1`).
2. SWAP (`K_S = (2/N) ∑ B_k((1 + K*)/2) - 1`): `E[K_S] = K*`, `Var[K_S] = (1 - (K*)^2)/N ≤ 1/N`,
   and `ΔK_S = K* - K_S ~ SubG(2^2 / (4 N))` (`c = 2`).
3. Variance domination (Eq. (C4)): `K*(1 - K*)/N ≤ (1 - (K*)^2)/N`.
4. Appendix B Eq. (B2): if `Δ_shot ~ SubG(c^2/(4N))` and `Δ_other ~ SubG(σ_other^2)` are
   independent, then `Δ_shot + Δ_other ~ SubG(c^2/(4N) + σ_other^2)`. -/
theorem gates_swap_mean_var_and_subG :
    (∀ {N : ℕ}, 1 ≤ N → ∀ {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K ≤ 1),
      let pG := finProdDist (fun _ : Fin N => bernoulliDist K hK0 hK1)
      let KG : (Fin N → Bool) → ℝ := fun ω => (∑ j : Fin N, if ω j then (1 : ℝ) else 0) / (N : ℝ)
      let hS0 : 0 ≤ (1 + K) / 2 := by linarith
      let hS1 : (1 + K) / 2 ≤ 1 := by linarith
      let pS := finProdDist (fun _ : Fin N => bernoulliDist ((1 + K) / 2) hS0 hS1)
      let KS : (Fin N → Bool) → ℝ :=
        fun ω => (2 / (N : ℝ)) * (∑ j : Fin N, if ω j then (1 : ℝ) else 0) - 1
      pG.expect KG = K ∧
      finVar pG KG = K * (1 - K) / (N : ℝ) ∧
      finVar pG KG ≤ (1 : ℝ) ^ 2 / (4 * (N : ℝ)) ∧
      IsSubG pG (fun ω => K - KG ω) ((1 : ℝ) ^ 2 / (4 * (N : ℝ))) ∧
      pS.expect KS = K ∧
      finVar pS KS = (1 - K ^ 2) / (N : ℝ) ∧
      finVar pS KS ≤ (2 : ℝ) ^ 2 / (4 * (N : ℝ)) ∧
      IsSubG pS (fun ω => K - KS ω) ((2 : ℝ) ^ 2 / (4 * (N : ℝ))) ∧
      finVar pG KG ≤ finVar pS KS) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p1 p2 : FinDist Ω) (X1 X2 : Ω → ℝ) {σ1Sq σ2Sq : ℝ},
      IsSubG p1 X1 σ1Sq → IsSubG p2 X2 σ2Sq →
      IsSubG (finProdDist (fun i : Fin 2 => if i = 0 then p1 else p2))
        (fun ω => X1 (ω 0) + X2 (ω 1)) (σ1Sq + σ2Sq)) := by
  have hber_mean_var : ∀ {N : ℕ}, 1 ≤ N → ∀ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      let dist := finProdDist (fun _ : Fin N => bernoulliDist p hp0 hp1)
      let avg : (Fin N → Bool) → ℝ := fun ω => (∑ j : Fin N, if ω j then (1 : ℝ) else 0) / (N : ℝ)
      dist.expect avg = p ∧
      finVar dist avg = p * (1 - p) / (N : ℝ) ∧
      IsSubG dist (fun ω => p - avg ω) (1 / (4 * (N : ℝ))) := by
    intro N hN p hp0 hp1 dist avg
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    let X : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - p
    have hXmean : (bernoulliDist p hp0 hp1).expect X = 0 := by
      unfold FinDist.expect bernoulliDist X
      rw [Fintype.sum_bool]; dsimp; ring
    have hXsq : (bernoulliDist p hp0 hp1).expect (fun b => (X b) ^ 2) = p * (1 - p) := by
      unfold FinDist.expect bernoulliDist X
      rw [Fintype.sum_bool]; dsimp; ring
    have hdiff : ∀ ω : Fin N → Bool, avg ω - p = (∑ j : Fin N, X (ω j)) / (N : ℝ) := fun ω => by
      simp only [avg, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNne]
    have hmean : dist.expect avg = p := by
      have h1 : dist.expect (fun ω => avg ω - p) = 0 := by
        have h2 : dist.expect (fun ω => avg ω - p) =
            (1 / (N : ℝ)) * ∑ j : Fin N, dist.expect (fun ω => X (ω j)) := by
          unfold FinDist.expect
          rw [Finset.mul_sum]
          calc
            ∑ ω : Fin N → Bool, dist.prob ω * (avg ω - p)
              = ∑ ω : Fin N → Bool, ∑ j : Fin N, (1 / (N : ℝ)) * (dist.prob ω * X (ω j)) := by
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [hdiff ω, Finset.sum_div, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ j : Fin N, ∑ ω : Fin N → Bool, (1 / (N : ℝ)) * (dist.prob ω * X (ω j)) :=
                  Finset.sum_comm
            _ = ∑ j : Fin N, (1 / (N : ℝ)) * ∑ ω : Fin N → Bool, dist.prob ω * X (ω j) :=
                  Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [h2]
        have h3 : ∀ j : Fin N, dist.expect (fun ω => X (ω j)) = 0 := fun j => by
          rw [finProdDist_expect_coord]; exact hXmean
        simp [h3]
      have hlin : dist.expect (fun ω => avg ω - p) = dist.expect avg - p := by
        unfold FinDist.expect
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, dist.sum_one, one_mul]
      linarith
    have hvar : finVar dist avg = p * (1 - p) / (N : ℝ) := by
      unfold finVar
      rw [hmean]
      have hsq : ∀ ω : Fin N → Bool, (avg ω - p) ^ 2 =
          (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, X (ω j) * X (ω k) := fun ω => by
        rw [hdiff ω, div_pow, ← Finset.sum_mul_sum]
        ring
      have hexp_sq : dist.expect (fun ω => (avg ω - p) ^ 2) =
          (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N, dist.expect (fun ω => X (ω j) * X (ω k)) := by
        unfold FinDist.expect
        calc
          ∑ ω : Fin N → Bool, dist.prob ω * (avg ω - p) ^ 2
            = ∑ ω : Fin N → Bool, ∑ j : Fin N, ∑ k : Fin N,
                (1 / (N : ℝ) ^ 2) * (dist.prob ω * (X (ω j) * X (ω k))) := by
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [hsq ω, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ j : Fin N, ∑ ω : Fin N → Bool, ∑ k : Fin N,
                (1 / (N : ℝ) ^ 2) * (dist.prob ω * (X (ω j) * X (ω k))) := Finset.sum_comm
          _ = ∑ j : Fin N, ∑ k : Fin N, ∑ ω : Fin N → Bool,
                (1 / (N : ℝ) ^ 2) * (dist.prob ω * (X (ω j) * X (ω k))) :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
          _ = (1 / (N : ℝ) ^ 2) * ∑ j : Fin N, ∑ k : Fin N,
                ∑ ω : Fin N → Bool, dist.prob ω * (X (ω j) * X (ω k)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [hexp_sq]
      have hterm : ∀ j k : Fin N, dist.expect (fun ω => X (ω j) * X (ω k)) =
          if j = k then p * (1 - p) else 0 := fun j k => by
        by_cases hjk : j = k
        · subst hjk
          simp only [↓reduceIte]
          have hsq' : (fun ω : Fin N → Bool => X (ω j) * X (ω j)) =
              (fun ω => (X (ω j)) ^ 2) := by ext ω; ring
          rw [hsq', finProdDist_expect_coord (fun _ : Fin N => bernoulliDist p hp0 hp1) j (fun b => (X b) ^ 2)]
          exact hXsq
        · simp only [hjk, ↓reduceIte]
          rw [finProdDist_expect_pair _ hjk, hXmean, mul_zero]
      simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNne]
    have hsubG : IsSubG dist (fun ω => p - avg ω) (1 / (4 * (N : ℝ))) := by
      have hlin := finProdDist_linear_subG
        (fun _ : Fin N => bernoulliDist p hp0 hp1)
        (fun _ b => p - (if b then (1 : ℝ) else 0))
        (fun _ => (1 / 4 : ℝ))
        (fun _ => 1 / (N : ℝ))
        (fun _ => (bernoulli_hoeffding_subG hp0 hp1).2)
      have hfn : (fun ω : Fin N → Bool => ∑ j : Fin N, (1 / (N : ℝ)) * (p - if ω j then (1 : ℝ) else 0)) =
          (fun ω => p - avg ω) := by
        ext ω
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        simp only [avg]
        field_simp [hNne]
      have hV : (∑ _j : Fin N, (1 / (N : ℝ)) ^ 2 * (1 / 4 : ℝ)) = 1 / (4 * (N : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNne]
      rwa [hfn, hV] at hlin
    exact ⟨hmean, hvar, hsubG⟩
  refine ⟨?_, ?_⟩
  · intro N hN K hK0 hK1 pG KG hS0 hS1 pS KS
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
    have ⟨hGm, hGv, hGsg⟩ := hber_mean_var hN hK0 hK1
    have ⟨hSm0, hSv0, hSsg0⟩ := hber_mean_var hN hS0 hS1
    let avgS : (Fin N → Bool) → ℝ := fun ω => (∑ j : Fin N, if ω j then (1 : ℝ) else 0) / (N : ℝ)
    have hKS_eq : ∀ ω, KS ω = 2 * avgS ω - 1 := fun ω => by
      simp only [KS, avgS]; ring
    have hSm : pS.expect KS = K := by
      have h1 : pS.expect KS = 2 * pS.expect avgS - 1 := by
        unfold FinDist.expect
        calc
          ∑ ω : Fin N → Bool, pS.prob ω * KS ω
            = ∑ ω : Fin N → Bool, (2 * (pS.prob ω * avgS ω) - pS.prob ω) :=
                Finset.sum_congr rfl fun ω _ => by rw [hKS_eq ω]; ring
          _ = (∑ ω : Fin N → Bool, 2 * (pS.prob ω * avgS ω)) - ∑ ω : Fin N → Bool, pS.prob ω :=
                Finset.sum_sub_distrib _ _
          _ = 2 * (∑ ω : Fin N → Bool, pS.prob ω * avgS ω) - 1 := by
                rw [← Finset.mul_sum, pS.sum_one]
      rw [h1, hSm0]; ring
    have hSv : finVar pS KS = (1 - K ^ 2) / (N : ℝ) := by
      unfold finVar
      rw [hSm]
      have h1 : ∀ ω, (KS ω - K) ^ 2 = 4 * (avgS ω - (1 + K) / 2) ^ 2 := fun ω => by
        rw [hKS_eq ω]; ring
      have h2 : pS.expect (fun ω => (KS ω - K) ^ 2) = 4 * finVar pS avgS := by
        unfold finVar
        rw [hSm0]
        unfold FinDist.expect
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only
        rw [h1 ω]; ring
      rw [h2, hSv0]
      field_simp [hNne]; ring
    have hSsg : IsSubG pS (fun ω => K - KS ω) ((2 : ℝ) ^ 2 / (4 * (N : ℝ))) := by
      have hdiff : ∀ ω, K - KS ω = 2 * ((1 + K) / 2 - avgS ω) := fun ω => by
        rw [hKS_eq ω]; ring
      refine ⟨?_, fun s => ?_⟩
      · unfold FinDist.expect
        simp_rw [hdiff]
        have hlin : ∑ ω, pS.prob ω * (2 * ((1 + K) / 2 - avgS ω)) =
            2 * pS.expect (fun ω => (1 + K) / 2 - avgS ω) := by
          unfold FinDist.expect
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω _ => by ring
        rw [hlin, hSsg0.1, mul_zero]
      · have hrew : (fun ω => Real.exp (s * (K - KS ω))) =
            (fun ω => Real.exp ((2 * s) * ((1 + K) / 2 - avgS ω))) := by
          ext ω; rw [hdiff ω]; congr 1; ring
        rw [hrew]
        have hle := hSsg0.2 (2 * s)
        have hVeq : (2 * s) ^ 2 * (1 / (4 * (N : ℝ))) / 2 =
            s ^ 2 * ((2 : ℝ) ^ 2 / (4 * (N : ℝ))) / 2 := by ring
        rwa [hVeq] at hle
    have hGv_le : finVar pG KG ≤ (1 : ℝ) ^ 2 / (4 * (N : ℝ)) := by
      rw [hGv]
      have hq : K * (1 - K) ≤ 1 / 4 := by nlinarith [sq_nonneg (K - 1 / 2)]
      have : (1 : ℝ) ^ 2 / (4 * (N : ℝ)) = (1 / 4) / (N : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hq (le_of_lt hNpos)
    have hSv_le : finVar pS KS ≤ (2 : ℝ) ^ 2 / (4 * (N : ℝ)) := by
      rw [hSv]
      have hq : 1 - K ^ 2 ≤ 1 := by nlinarith [sq_nonneg K]
      have : (2 : ℝ) ^ 2 / (4 * (N : ℝ)) = 1 / (N : ℝ) := by ring
      rw [this]
      exact div_le_div_of_nonneg_right hq (le_of_lt hNpos)
    have hdom : finVar pG KG ≤ finVar pS KS := by
      rw [hGv, hSv]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hNpos)
      nlinarith
    have hGsg' : IsSubG pG (fun ω => K - KG ω) ((1 : ℝ) ^ 2 / (4 * (N : ℝ))) := by
      simpa only [one_pow] using hGsg
    exact ⟨hGm, hGv, hGv_le, hGsg', hSm, hSv, hSv_le, hSsg, hdom⟩
  · intro Ω _ p1 p2 X1 X2 σ1Sq σ2Sq h1 h2
    have hlin := finProdDist_linear_subG
      (fun i : Fin 2 => if i = 0 then p1 else p2)
      (fun i => if i = 0 then X1 else X2)
      (fun i => if i = 0 then σ1Sq else σ2Sq)
      (fun _ => (1 : ℝ))
      (fun i => by fin_cases i <;> simpa using ‹_›)
    have hfn : (fun ω : Fin 2 → Ω => ∑ i : Fin 2, (1 : ℝ) * (if i = 0 then X1 else X2) (ω i)) =
        (fun ω => X1 (ω 0) + X2 (ω 1)) := by
      ext ω; simp [Fin.sum_univ_two]
    have hV : (∑ i : Fin 2, (1 : ℝ) ^ 2 * (if i = 0 then σ1Sq else σ2Sq)) = σ1Sq + σ2Sq := by
      simp [Fin.sum_univ_two]
    rwa [hfn, hV] at hlin

/-- **Confirmed Erratum `e001`** (Section II Fact 1, p. 3):
Fact 1 claims that `Z = X/N - p` with `X ~ Bin(N, p)` satisfies `Z ~ SubG(σ^2)` for ANY
`σ^2 ≥ Var(Z)`. This is FALSE for asymmetric Bernoulli distributions (contradicting the paper's
own Kearns–Saul optimal variance proxy Eq. (C6)): at `N = 1`, `p = 1/4`, `Var(Z) = 3/16`, yet at
`s = 2`, `E[exp(2 Z)] = (1/4) exp(3/2) + (3/4) exp(-1/2) > exp(3/8) = exp((1/2) 2^2 Var(Z))`,
so `¬ IsSubG (bernoulliDist (1/4)) Z (3/16)`! -/
theorem erratum_e001_fact1_bernoulli_subG_false :
    let hp0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hp1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
    let d := bernoulliDist (1 / 4) hp0 hp1
    let Z : Bool → ℝ := fun b => (if b then (1 : ℝ) else 0) - 1 / 4
    finVar d Z = 3 / 16 ∧
    Real.exp ((2 : ℝ) ^ 2 * (3 / 16) / 2) < d.expect (fun b => Real.exp (2 * Z b)) ∧
    ¬ IsSubG d Z (finVar d Z) := by
  intro hp0 hp1 d Z
  have hmean : d.expect Z = 0 := by
    unfold d FinDist.expect bernoulliDist Z
    rw [Fintype.sum_bool]; dsimp; ring
  have hvar : finVar d Z = 3 / 16 := by
    unfold finVar
    rw [hmean]
    unfold d FinDist.expect bernoulliDist Z
    rw [Fintype.sum_bool]; dsimp; ring
  have hmgf : Real.exp ((2 : ℝ) ^ 2 * (3 / 16) / 2) < d.expect (fun b => Real.exp (2 * Z b)) := by
    have he2 : (7 : ℝ) ≤ Real.exp 2 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have he78 : Real.exp (7 / 8 : ℝ) < 5 / 2 := by
      have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpow : (Real.exp (7 / 8 : ℝ)) ^ 8 < (5 / 2 : ℝ) ^ 8 := by
        have h1 : (Real.exp (7 / 8 : ℝ)) ^ 8 = (Real.exp 1) ^ 7 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1; norm_num
        rw [h1]
        have h2 : (Real.exp 1) ^ 7 < (272 / 100 : ℝ) ^ 7 :=
          pow_lt_pow_left₀ he1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        have h3 : (272 / 100 : ℝ) ^ 7 < (5 / 2 : ℝ) ^ 8 := by norm_num
        exact lt_trans h2 h3
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) hge 8
      linarith
    have hmul : 4 * Real.exp (7 / 8 : ℝ) < Real.exp 2 + 3 := by linarith
    have hlhs : d.expect (fun b => Real.exp (2 * Z b)) =
        (Real.exp (-(1 / 2 : ℝ)) / 4) * (Real.exp 2 + 3) := by
      unfold d FinDist.expect bernoulliDist Z
      rw [Fintype.sum_bool]; dsimp
      have h1 : Real.exp (2 * (1 - 1 / 4 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) * Real.exp 2 := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (2 * (0 - 1 / 4 : ℝ)) = Real.exp (-(1 / 2 : ℝ)) := by congr 1; ring
      rw [h1, h2]; ring
    have hrhs : Real.exp ((2 : ℝ) ^ 2 * (3 / 16) / 2) =
        (Real.exp (-(1 / 2 : ℝ)) / 4) * (4 * Real.exp (7 / 8 : ℝ)) := by
      have h1 : Real.exp (-(1 / 2 : ℝ)) * Real.exp (7 / 8 : ℝ) = Real.exp ((2 : ℝ) ^ 2 * (3 / 16) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left hmul (by positivity)
  refine ⟨hvar, hmgf, fun hsub => ?_⟩
  rw [hvar] at hsub
  have hle := hsub.2 2
  linarith

/-! ## Section 2: Pointwise Reliability, Margin Error & Corollaries (`c002` + `e002`) -/

/-- **Section III.C Theorem 1 (Eq. (21), p. 7; Appendix E Eqs. (E1)–(E2), p. 21)**
(Pointwise reliability for nonzero score, with explicit separate treatment of tied scores):
1. Nonzero score (`g* ≠ 0`, `y ∈ {-1, +1}`, `γ = y * g*`, `c > 0`, `δ ∈ (0, 1]`, `N ≥ 1`):
   if the support-vector perturbations `ΔK_j` are independent `SubG(c^2 / (4 N))` and
   `N ≥ (1 / 2) * (c * ‖β*‖_2 / γ)^2 * log(1 / δ)`, then
   `Pr[g^(N) * g* ≤ 0] ≤ δ` (hence reliability `Pr[g^(N) * g* > 0] ≥ 1 - δ`).
2. Tied score (`g* = 0`): `γ = y * g* = 0`, Eq. (21)'s denominator vanishes, and the strict
   opposite-sign event `{g^(N) * g* < 0}` has probability `0` for every `N`, while sign agreement
   depends purely on the tie-breaking convention for `sgn(0)`. -/
theorem theorem1_pointwise_reliability_and_ties :
    (∀ {m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
        (p : Fin m → FinDist Ω) (ΔK : Fin m → Ω → ℝ) (β : Fin m → ℝ)
        {c y gStar δ : ℝ} {N : ℕ},
      0 < c → (y = 1 ∨ y = -1) → gStar ≠ 0 → 0 < δ → δ ≤ 1 → 1 ≤ N →
      (∀ j, IsSubG (p j) (ΔK j) (c ^ 2 / (4 * (N : ℝ)))) →
      let γ : ℝ := y * gStar
      let normSq : ℝ := ∑ j : Fin m, (β j) ^ 2
      let gN : (Fin m → Ω) → ℝ := fun ω => gStar - ∑ j : Fin m, β j * ΔK j (ω j)
      (N : ℝ) ≥ (1 / 2) * (c ^ 2 * normSq / γ ^ 2) * Real.log (1 / δ) →
      eventProb (finProdDist p) (Finset.univ.filter fun ω => gN ω * gStar ≤ 0) ≤ δ ∧
      1 - δ ≤ eventProb (finProdDist p) (Finset.univ.filter fun ω => 0 < gN ω * gStar)) ∧
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω) (gN : Ω → ℝ) (y : ℝ),
      y * (0 : ℝ) = 0 ∧
      eventProb p (Finset.univ.filter fun ω => gN ω * (0 : ℝ) < 0) = 0) := by
  refine ⟨?_, ?_⟩
  · intro m Ω _ _ p ΔK β c y gStar δ N hc hy hgStar hδ0 hδ1 hN hsub γ normSq gN hNge
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hγsq : γ ^ 2 = gStar ^ 2 := by
      simp only [γ]
      rcases hy with rfl | rfl <;> ring
    have hgSq : 0 < gStar ^ 2 := sq_pos_of_ne_zero hgStar
    have hnorm_nn : 0 ≤ normSq := Finset.sum_nonneg fun j _ => sq_nonneg (β j)
    by_cases hβ0 : normSq = 0
    · have hβzero : ∀ j : Fin m, β j = 0 := fun j => by
        by_contra hne
        have hpos : 0 < (β j) ^ 2 := sq_pos_of_ne_zero hne
        have hle : (β j) ^ 2 ≤ ∑ k : Fin m, (β k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (β k)) (Finset.mem_univ j)
        linarith
      have hbad0 : (Finset.univ.filter fun ω : Fin m → Ω => gN ω * gStar ≤ 0) = ∅ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_le, gN, hβzero, zero_mul, Finset.sum_const_zero, sub_zero]
        nlinarith [sq_pos_of_ne_zero hgStar]
      have hgood1 : (Finset.univ.filter fun ω : Fin m → Ω => 0 < gN ω * gStar) = Finset.univ := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, gN, hβzero, zero_mul,
          Finset.sum_const_zero, sub_zero]
        nlinarith [sq_pos_of_ne_zero hgStar]
      rw [hbad0, hgood1]
      have h0 : eventProb (finProdDist p) ∅ = 0 := by unfold eventProb; simp
      have h1 : eventProb (finProdDist p) Finset.univ = 1 := (finProdDist p).sum_one
      rw [h0, h1]
      exact ⟨le_of_lt hδ0, by linarith⟩
    · have hnorm_pos : 0 < normSq := lt_of_le_of_ne hnorm_nn (Ne.symm hβ0)
      let a : Fin m → ℝ := fun j => gStar * β j
      let Y : (Fin m → Ω) → ℝ := fun ω => ∑ j : Fin m, a j * ΔK j (ω j)
      let V : ℝ := ∑ j : Fin m, (a j) ^ 2 * (c ^ 2 / (4 * (N : ℝ)))
      have hVeq : V = gStar ^ 2 * normSq * c ^ 2 / (4 * (N : ℝ)) := by
        simp only [V, a, normSq, mul_pow]
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        ring
      have hVpos : 0 < V := by rw [hVeq]; positivity
      have hYsub : IsSubG (finProdDist p) Y V :=
        finProdDist_linear_subG p ΔK (fun _ => c ^ 2 / (4 * (N : ℝ))) a hsub
      have ht_ge : Real.sqrt V * kappa δ ≤ gStar ^ 2 := by
        have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
        have hsq : 2 * V * Real.log (1 / δ) ≤ (gStar ^ 2) ^ 2 := by
          rw [hVeq, ← hγsq]
          have h1 : (1 / 2) * (c ^ 2 * normSq / γ ^ 2) * Real.log (1 / δ) * (γ ^ 2 * γ ^ 2 / (N : ℝ)) ≤
              (N : ℝ) * (γ ^ 2 * γ ^ 2 / (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hNge (by positivity)
          have hl : (1 / 2) * (c ^ 2 * normSq / γ ^ 2) * Real.log (1 / δ) * (γ ^ 2 * γ ^ 2 / (N : ℝ)) =
              2 * (γ ^ 2 * normSq * c ^ 2 / (4 * (N : ℝ))) * Real.log (1 / δ) := by
            field_simp [ne_of_gt hNpos, ne_of_gt (hγsq ▸ hgSq : 0 < γ ^ 2)]; ring
          have hr : (N : ℝ) * (γ ^ 2 * γ ^ 2 / (N : ℝ)) = (γ ^ 2) ^ 2 := by
            field_simp [ne_of_gt hNpos]
          linarith
        have hsq' : (Real.sqrt V * kappa δ) ^ 2 ≤ (gStar ^ 2) ^ 2 := by
          unfold kappa
          rw [mul_pow, Real.sq_sqrt (le_of_lt hVpos), Real.sq_sqrt (by linarith)]
          linarith
        nlinarith [Real.sqrt_nonneg V, Real.sqrt_nonneg (2 * Real.log (1 / δ)),
          sq_nonneg (Real.sqrt V * kappa δ - gStar ^ 2)]
      have hbad_eq : (Finset.univ.filter fun ω : Fin m → Ω => gN ω * gStar ≤ 0) =
          (Finset.univ.filter fun ω : Fin m → Ω => gStar ^ 2 ≤ Y ω) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, gN, Y, a]
        have heq : (gStar - ∑ j : Fin m, β j * ΔK j (ω j)) * gStar =
            gStar ^ 2 - ∑ j : Fin m, gStar * β j * ΔK j (ω j) := by
          rw [sub_mul, Finset.sum_mul]
          congr 1; · ring
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [heq]
        constructor <;> intro h <;> linarith
      have hle := ((subG_chernoff_and_lemma1 (finProdDist p) Y hVpos hYsub).2 hδ0 hδ1 ht_ge).1
      rw [← hbad_eq] at hle
      have hcompl := eventProb_add_compl (finProdDist p)
        (Finset.univ.filter fun ω : Fin m → Ω => gN ω * gStar ≤ 0)
      have hgood_eq : (Finset.univ.filter fun ω : Fin m → Ω => gN ω * gStar ≤ 0)ᶜ =
          (Finset.univ.filter fun ω : Fin m → Ω => 0 < gN ω * gStar) := by
        ext ω; simp [not_le]
      rw [hgood_eq] at hcompl
      exact ⟨hle, by linarith⟩
  · intro Ω _ _ p gN y
    refine ⟨mul_zero y, ?_⟩
    have hempty : (Finset.univ.filter fun ω : Ω => gN ω * (0 : ℝ) < 0) = ∅ := by
      ext ω; simp
    rw [hempty]; unfold eventProb; simp

/-- **Section IV Theorem 2 (Eqs. (24)–(25)), Remark 2 (Eq. (29)), Corollaries 2.2 & 2.3 (pp. 8, 23),
and Repaired Corollary 2.1**:
1. Theorem 2: On a finite probability space where for each datapoint `i : Fin M` (`M ≥ 1`), the
   margin perturbation `y_i ∑_j β_j ΔK_{ij}` is `SubG(c^2 ‖β‖_2^2 / (4 N))`, if `γ > 0`,
   `δ ∈ (0, 1]`, and `N ≥ (c^2 / (2 γ^2)) ‖β‖_2^2 log(M / δ)`, then with probability at least
   `1 - δ`, every point with `y_i g*(x_i) ≥ γ` satisfies `y_i g^(N)(x_i) > 0`, so
   `S_0[f^(N)] ⊆ S_γ[f*]` and `ε_0(f^(N)) ≤ ε_γ(f*)`.
   Setting `γ = 1` gives Corollary 2.3 (`ε_0(f^(N)) ≤ ε_1(f*)`, Eqs. (F6)–(F7)); when
   `ε_{γ*}(f*) = 0`, this gives Corollary 2.2 (`ε_0(f^(N)) = 0`).
2. Remark 2 (Eq. (29)): If `β_j = y_j α_j` with `y_j ∈ {-1, +1}`, `0 ≤ α_j ≤ C` on a support-vector
   set `S` of size `m_sv`, and `α_j = 0` outside `S`, then `‖β‖_2^2 ≤ m_sv C^2`.
3. Repaired Corollary 2.1: If `γ_abs > 0` lower-bounds `|g*(x_i)|` for EVERY datapoint `i` (both
   correctly classified and misclassified!), then `N ≥ (c^2 / (2 γ_abs^2)) ‖β‖_2^2 log(1 / δ)`
   ensures pointwise reliability `Pr[g^(N)(x_i) g*(x_i) > 0] ≥ 1 - δ` for every `i : Fin M`. -/
theorem theorem2_margin_error_remark2_and_corollaries :
    (∀ {M : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
        (p : FinDist Ω) (y gStar : Fin M → ℝ) (gN : Fin M → Ω → ℝ)
        {c normSq γ δ : ℝ} {N : ℕ},
      1 ≤ M → 0 < c → 0 ≤ normSq → 0 < γ → 0 < δ → δ ≤ 1 → 1 ≤ N →
      (∀ i : Fin M, IsSubG p (fun ω => y i * (gStar i - gN i ω))
        (c ^ 2 * normSq / (4 * (N : ℝ)))) →
      (N : ℝ) ≥ (c ^ 2 / (2 * γ ^ 2)) * normSq * Real.log ((M : ℝ) / δ) →
      1 - δ ≤ eventProb p (Finset.univ.filter fun ω =>
        (Finset.univ.filter fun i : Fin M => y i * gN i ω ≤ 0) ⊆
          (Finset.univ.filter fun i : Fin M => y i * gStar i < γ) ∧
        ((Finset.univ.filter fun i : Fin M => y i * gN i ω ≤ 0).card : ℝ) / (M : ℝ) ≤
          ((Finset.univ.filter fun i : Fin M => y i * gStar i < γ).card : ℝ) / (M : ℝ))) ∧
    (∀ {m : ℕ} (S : Finset (Fin m)) (y α : Fin m → ℝ) {C : ℝ},
      0 ≤ C → (∀ j, y j = 1 ∨ y j = -1) →
      (∀ j ∈ S, 0 ≤ α j ∧ α j ≤ C) → (∀ j, j ∉ S → α j = 0) →
      ∑ j : Fin m, (y j * α j) ^ 2 ≤ (S.card : ℝ) * C ^ 2) ∧
    (∀ {M : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
        (p : FinDist Ω) (gStar : Fin M → ℝ) (gN : Fin M → Ω → ℝ)
        {c normSq γAbs δ : ℝ} {N : ℕ},
      0 < c → 0 ≤ normSq → 0 < γAbs → 0 < δ → δ ≤ 1 → 1 ≤ N →
      (∀ i : Fin M, γAbs ≤ |gStar i|) →
      (∀ i : Fin M, IsSubG p (fun ω => gStar i - gN i ω) (c ^ 2 * normSq / (4 * (N : ℝ)))) →
      (N : ℝ) ≥ (c ^ 2 / (2 * γAbs ^ 2)) * normSq * Real.log (1 / δ) →
      ∀ i : Fin M, 1 - δ ≤ eventProb p (Finset.univ.filter fun ω => 0 < gN i ω * gStar i)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M Ω _ _ p y gStar gN c normSq γ δ N hM hc hnorm hγ hδ0 hδ1 hN hsub hNge
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    let bad : Fin M → Finset Ω := fun i => Finset.univ.filter fun ω => γ ≤ y i * (gStar i - gN i ω)
    have hbad_i : ∀ i : Fin M, eventProb p (bad i) ≤ δ / (M : ℝ) := fun i => by
      have hδM0 : 0 < δ / (M : ℝ) := by positivity
      have hδM1 : δ / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith)
      have hlog_eq : 1 / (δ / (M : ℝ)) = (M : ℝ) / δ := by field_simp [ne_of_gt hδ0, ne_of_gt hMpos]
      have hsq : 2 * (c ^ 2 * normSq / (4 * (N : ℝ))) * Real.log (1 / (δ / (M : ℝ))) ≤ γ ^ 2 := by
        rw [hlog_eq]
        have h1 := mul_le_mul_of_nonneg_right hNge (by positivity : 0 ≤ γ ^ 2 / (N : ℝ))
        have hl : (c ^ 2 / (2 * γ ^ 2)) * normSq * Real.log ((M : ℝ) / δ) * (γ ^ 2 / (N : ℝ)) =
            2 * (c ^ 2 * normSq / (4 * (N : ℝ))) * Real.log ((M : ℝ) / δ) := by
          field_simp [ne_of_gt hγ, ne_of_gt hNpos]; ring
        have hr : (N : ℝ) * (γ ^ 2 / (N : ℝ)) = γ ^ 2 := by field_simp [ne_of_gt hNpos]
        linarith
      exact (subG_tail_le_delta_nonneg p _ (by positivity) hδM0 hδM1 (hsub i) hsq (le_of_lt hγ)).2 hγ
    let badAll : Finset Ω := Finset.univ.biUnion bad
    have hbadAll_le : eventProb p badAll ≤ δ := by
      have hunion : eventProb p badAll ≤ ∑ i : Fin M, eventProb p (bad i) := by
        have haux : ∀ S : Finset (Fin M), eventProb p (S.biUnion bad) ≤ ∑ i ∈ S, eventProb p (bad i) := by
          intro S
          induction S using Finset.induction_on with
          | empty => unfold eventProb; simp
          | @insert i S hi ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hi]
            have hpair : eventProb p (bad i ∪ S.biUnion bad) ≤
                eventProb p (bad i) + eventProb p (S.biUnion bad) := by
              unfold eventProb
              calc
                ∑ ω ∈ bad i ∪ S.biUnion bad, p.prob ω
                  ≤ (∑ ω ∈ bad i ∪ S.biUnion bad, p.prob ω) +
                      ∑ ω ∈ bad i ∩ S.biUnion bad, p.prob ω :=
                      le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => p.nonneg ω)
                _ = (∑ ω ∈ bad i, p.prob ω) + ∑ ω ∈ S.biUnion bad, p.prob ω :=
                      Finset.sum_union_inter
            linarith
        exact haux Finset.univ
      calc
        eventProb p badAll ≤ ∑ i : Fin M, eventProb p (bad i) := hunion
        _ ≤ ∑ _i : Fin M, (δ / (M : ℝ)) := Finset.sum_le_sum fun i _ => hbad_i i
        _ = (M : ℝ) * (δ / (M : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = δ := by field_simp [ne_of_gt hMpos]
    have hsub_good : badAllᶜ ⊆ Finset.univ.filter fun ω =>
        (Finset.univ.filter fun i : Fin M => y i * gN i ω ≤ 0) ⊆
          (Finset.univ.filter fun i : Fin M => y i * gStar i < γ) ∧
        ((Finset.univ.filter fun i : Fin M => y i * gN i ω ≤ 0).card : ℝ) / (M : ℝ) ≤
          ((Finset.univ.filter fun i : Fin M => y i * gStar i < γ).card : ℝ) / (M : ℝ) := by
      intro ω hω
      simp only [Finset.mem_compl, badAll, Finset.mem_biUnion, Finset.mem_univ, true_and,
        bad, Finset.mem_filter, not_exists, not_le] at hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsub_set : (Finset.univ.filter fun i : Fin M => y i * gN i ω ≤ 0) ⊆
          (Finset.univ.filter fun i : Fin M => y i * gStar i < γ) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        have hlt := hω i
        linarith
      refine ⟨hsub_set, ?_⟩
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_set)) (le_of_lt hMpos)
    have hcompl := eventProb_add_compl p badAll
    have hmono := eventProb_mono p hsub_good
    linarith
  · intro m S y α C hC hy hS hnotS
    have hsum_eq : ∑ j : Fin m, (y j * α j) ^ 2 = ∑ j ∈ S, (α j) ^ 2 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rcases hy j with h | h <;> rw [h] <;> ring
      · intro j _ hj
        rw [hnotS j hj]; ring
    rw [hsum_eq]
    calc
      ∑ j ∈ S, (α j) ^ 2 ≤ ∑ _j ∈ S, C ^ 2 :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (hS j hj).1 (hS j hj).2 2
      _ = (S.card : ℝ) * C ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  · intro M Ω _ _ p gStar gN c normSq γAbs δ N hc hnorm hγ hδ0 hδ1 hN hmag hsub hNge i
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hgAbs : γAbs ≤ |gStar i| := hmag i
    have hgNe : gStar i ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hgAbs; linarith
    -- Sign `s_i ∈ {-1, +1}` with `s_i * gStar i = |gStar i| ≥ γAbs`
    let si : ℝ := if 0 ≤ gStar i then 1 else -1
    have hsi_g : si * gStar i = |gStar i| := by
      simp only [si]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsub_signed : IsSubG p (fun ω => si * (gStar i - gN i ω)) (c ^ 2 * normSq / (4 * (N : ℝ))) := by
      have hraw := hsub i
      simp only [si]
      split_ifs
      · simpa using hraw
      · refine ⟨?_, fun s => ?_⟩
        · unfold FinDist.expect
          simp_rw [neg_one_mul, mul_neg, Finset.sum_neg_distrib]
          have := hraw.1; unfold FinDist.expect at this; linarith
        · have hrew : (fun ω => Real.exp (s * (-1 * (gStar i - gN i ω)))) =
              (fun ω => Real.exp ((-s) * (gStar i - gN i ω))) := by ext ω; congr 1; ring
          rw [hrew]; simpa [neg_sq] using hraw.2 (-s)
    -- Apply single-point tail bound at threshold `γAbs`
    have hbad_le : eventProb p (Finset.univ.filter fun ω => γAbs ≤ si * (gStar i - gN i ω)) ≤ δ := by
      have hsq : 2 * (c ^ 2 * normSq / (4 * (N : ℝ))) * Real.log (1 / δ) ≤ γAbs ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hNge (by positivity : 0 ≤ γAbs ^ 2 / (N : ℝ))
        have hl : (c ^ 2 / (2 * γAbs ^ 2)) * normSq * Real.log (1 / δ) * (γAbs ^ 2 / (N : ℝ)) =
            2 * (c ^ 2 * normSq / (4 * (N : ℝ))) * Real.log (1 / δ) := by
          field_simp [ne_of_gt hγ, ne_of_gt hNpos]; ring
        have hr : (N : ℝ) * (γAbs ^ 2 / (N : ℝ)) = γAbs ^ 2 := by field_simp [ne_of_gt hNpos]
        linarith
      exact (subG_tail_le_delta_nonneg p _ (by positivity) hδ0 hδ1 hsub_signed hsq (le_of_lt hγ)).2 hγ
    have hsub_ev : (Finset.univ.filter fun ω => γAbs ≤ si * (gStar i - gN i ω))ᶜ ⊆
        (Finset.univ.filter fun ω => 0 < gN i ω * gStar i) := by
      intro ω hω
      simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hω ⊢
      have hpos_si : 0 < si * gN i ω := by linarith [hsi_g]
      have hprod : gN i ω * gStar i = (si * gN i ω) * (si * gStar i) := by
        simp only [si]; split_ifs <;> ring
      rw [hprod, hsi_g]
      exact mul_pos hpos_si (lt_of_lt_of_le hγ hgAbs)
    have hcompl := eventProb_add_compl p (Finset.univ.filter fun ω => γAbs ≤ si * (gStar i - gN i ω))
    have hmono := eventProb_mono p hsub_ev
    linarith

/-- **Confirmed Erratum `e002`** (Section IV Corollary 2.1 Eqs. (26)–(28), p. 8; Appendix E Proof
Eqs. (E7)–(E8), p. 21):
Corollary 2.1 defines `γ* = argmax_γ {ε_γ(f*) = ε_0(f*)}` (which only constrains margins of
*correctly classified* points) and claims that `N ≥ (c^2 / (2 γ*^2)) ‖β*‖_2^2 log(1/δ)` implies
`R_δ(f^(N), f*) = 1` (every datapoint has reliability `≥ 1 - δ`).
Counterexample (`m = 1` support vector `β* = (1)`, `b* = -51/100`, `y_1 = y_2 = +1`,
`K*(x_1, x_sv) = 1`, `K*(x_2, x_sv) = 1/2`, GATES `c = 1`, `δ = e^{-2}`, `N = 5`):
- `g*(x_1) = 49/100 > 0` (correctly classified) and `g*(x_2) = -1/100 < 0` (misclassified), so
  `γ* = 49/100` satisfies `ε_{γ*}(f*) = ε_0(f*) = 1/2`;
- `N = 5` strictly satisfies Eq. (28) (`(1 / (2 * (49/100)^2)) * 1 * log(1 / e^{-2}) = 10000/2401 ≤ 5`);
- yet on `x_2`, `K^(5)(x_2, x_sv) = Bin(5, 1/2) / 5`, so `g^(5)(x_2) = k/5 - 51/100` has the same
  negative sign as `g*(x_2)` iff `k ≤ 2`, which occurs with exact probability `1/2 < 1 - e^{-2} = 1 - δ`! -/
theorem erratum_e002_corollary21_misclassified_reliability_false :
    let γStar : ℝ := 49 / 100
    let δ : ℝ := Real.exp (-2)
    let N : ℕ := 5
    let p5 := finProdDist (fun _ : Fin 5 => fairBoolDist)
    let g5x2 : (Fin 5 → Bool) → ℝ :=
      fun ω => (∑ j : Fin 5, if ω j then (1 : ℝ) else 0) / 5 - 51 / 100
    let gStarX2 : ℝ := 1 / 2 - 51 / 100
    -- 1. `g*(x_1) = 49/100 > 0`, `g*(x_2) = -1/100 < 0`, so `γ* = 49/100` preserves `ε_0(f*)`
    (1 - (51 / 100 : ℝ) = γStar ∧ gStarX2 < 0) ∧
    -- 2. `N = 5` satisfies Corollary 2.1 Eq. (28)
    ((1 : ℝ) ^ 2 / (2 * γStar ^ 2) * (1 : ℝ) ^ 2 * Real.log (1 / δ) ≤ (N : ℝ)) ∧
    -- 3. Yet pointwise reliability at `x_2` is exactly `1/2 < 1 - δ`, refuting `R_δ(f^(N), f*) = 1`!
    eventProb p5 (Finset.univ.filter fun ω => 0 < g5x2 ω * gStarX2) = 1 / 2 ∧
    eventProb p5 (Finset.univ.filter fun ω => 0 < g5x2 ω * gStarX2) < 1 - δ := by
  intro γStar δ N p5 g5x2 gStarX2
  have hlog : Real.log (1 / δ) = 2 := by
    simp only [δ, one_div, Real.exp_neg, inv_inv, Real.log_exp]
  have hcond : (1 : ℝ) ^ 2 / (2 * γStar ^ 2) * (1 : ℝ) ^ 2 * Real.log (1 / δ) ≤ (N : ℝ) := by
    rw [hlog]; norm_num [γStar, N]
  have hprob : eventProb p5 (Finset.univ.filter fun ω => 0 < g5x2 ω * gStarX2) = 1 / 2 := by
    -- Involution `ω ↦ (!ω ·)` bijects `{k ≤ 2}` with `{k ≥ 3}`, hence probability is `1/2`!
    let S := Finset.univ.filter fun ω : Fin 5 → Bool => 0 < g5x2 ω * gStarX2
    let inv : (Fin 5 → Bool) → (Fin 5 → Bool) := fun ω j => !(ω j)
    have hinv_inv : ∀ ω, inv (inv ω) = ω := fun ω => by ext j; simp [inv]
    have hprob_eq : ∀ ω, p5.prob (inv ω) = p5.prob ω := fun ω => by
      unfold p5 finProdDist fairBoolDist bernoulliDist
      dsimp only
      refine Finset.prod_congr rfl fun j _ => ?_
      cases ω j <;> norm_num [inv]
    have hsum_inv : ∀ ω : Fin 5 → Bool,
        (∑ j : Fin 5, if inv ω j then (1 : ℝ) else 0) +
          (∑ j : Fin 5, if ω j then (1 : ℝ) else 0) = 5 := fun ω => by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ j : Fin 5, (if inv ω j then (1 : ℝ) else 0) + (if ω j then (1 : ℝ) else 0) = 1 :=
        fun j => by cases h : ω j <;> simp [inv, h]
      simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      norm_num
    have hmem_iff : ∀ ω : Fin 5 → Bool, ω ∈ S ↔ (∑ j : Fin 5, if ω j then (1 : ℝ) else 0) ≤ 2 := by
      intro ω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, g5x2, gStarX2]
      have hnat : ∃ k : ℕ, (∑ j : Fin 5, if ω j then (1 : ℝ) else 0) = (k : ℝ) := by
        refine ⟨(Finset.univ.filter fun j : Fin 5 => ω j = true).card, ?_⟩
        rw [Finset.sum_boole]
      rcases hnat with ⟨k, hk⟩
      rw [hk]
      constructor
      · intro hpos
        have hlt : (k : ℝ) < 51 / 20 := by nlinarith
        have hknat : k ≤ 2 := by
          by_contra hge
          have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
          linarith
        exact_mod_cast hknat
      · intro hle
        nlinarith
    have hcompl_eq : Sᶜ = S.image inv := by
      ext ω
      simp only [Finset.mem_compl, Finset.mem_image, hmem_iff]
      constructor
      · intro hnot
        refine ⟨inv ω, ?_, hinv_inv ω⟩
        have hsum := hsum_inv ω
        have hnat : ∃ k : ℕ, (∑ j : Fin 5, if ω j then (1 : ℝ) else 0) = (k : ℝ) := by
          refine ⟨(Finset.univ.filter fun j : Fin 5 => ω j = true).card, ?_⟩
          rw [Finset.sum_boole]
        rcases hnat with ⟨k, hk⟩
        have hk3 : 3 ≤ k := by
          by_contra hlt
          have : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
          exact hnot (hk ▸ this)
        have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      · rintro ⟨ω', hω', rfl⟩
        have hsum := hsum_inv ω'
        linarith
    have hpeq : eventProb p5 Sᶜ = eventProb p5 S := by
      rw [hcompl_eq]
      unfold eventProb
      rw [Finset.sum_image (fun a _ b _ hab => by
        have := congr_arg inv hab; rwa [hinv_inv, hinv_inv] at this)]
      exact Finset.sum_congr rfl fun ω _ => hprob_eq ω
    have htot := eventProb_add_compl p5 S
    change eventProb p5 S = 1 / 2
    linarith
  have hδ_lt : 1 / 2 < 1 - δ := by
    have he2 : (7 : ℝ) ≤ Real.exp 2 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have hinv : δ ≤ 1 / 7 := by
      simp only [δ, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    linarith
  exact ⟨⟨by norm_num [γStar], by norm_num [gStarX2]⟩, hcond, hprob, hprob.symm ▸ hδ_lt⟩

/-! ## Section 3: ShofaR & L1-ShofaR Programs (`c003` + `e003`) -/

/-- Exact `PRIMAL` SVM objective `J(β, b; K) = C ∑ max(0, 1 - y_i ((K β)_i + b)) + (1/2) β^T K β`. -/
noncomputable def primalObj {m : ℕ} (C : ℝ) (y : Fin m → ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (β : Fin m → ℝ) (b : ℝ) : ℝ :=
  C * (∑ i : Fin m, max (0 : ℝ) (1 - y i * (K.mulVec β i + b))) +
    (1 / 2) * (β ⬝ᵥ K.mulVec β)

/-- `PRIMAL-2` feasibility predicate (Eq. (33), constraint-1 & constraint-2, Appendix D Eqs. (D4)–(D6)). -/
def Primal2Feas {m : ℕ} (y : Fin m → ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
    (β : Fin m → ℝ) (b : ℝ) (ξ : Fin m → ℝ) (t : ℝ) : Prop :=
  (∀ i, 0 ≤ ξ i) ∧
  (∀ i, 1 - y i * (K.mulVec β i + b) ≤ ξ i) ∧
  (1 / 2) * (β ⬝ᵥ K.mulVec β) ≤ t

/-- `ShofaR` feasibility predicate parameterized by hinge penalty `r_1` (multiplying `‖β‖_2`) and
quadratic diagonal shift `r_2` (Eq. (35), suff-chance-1, suff-chance-2; and repaired symmetric
shift with extra `√2` factor). -/
def ShofaRFeas {m : ℕ} (y : Fin m → ℝ) (K : Matrix (Fin m) (Fin m) ℝ) (r₁ r₂ : ℝ)
    (β : Fin m → ℝ) (b : ℝ) (ξ : Fin m → ℝ) (t : ℝ) : Prop :=
  (∀ i, 0 ≤ ξ i) ∧
  (∀ i, 1 + r₁ * Real.sqrt (∑ j : Fin m, (β j) ^ 2) - y i * (K.mulVec β i + b) ≤ ξ i) ∧
  (1 / 2) * (β ⬝ᵥ (K + r₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec β) ≤ t

/-- `L1-ShofaR` feasibility predicate (Corollary 3.1 Eq. (44), L1-suff-chance-1, p. 14). -/
def L1ShofaRFeas {m : ℕ} (y : Fin m → ℝ) (K : Matrix (Fin m) (Fin m) ℝ) (r₁ r₂ : ℝ)
    (β : Fin m → ℝ) (b : ℝ) (ξ : Fin m → ℝ) (t : ℝ) : Prop :=
  (∀ i, 0 ≤ ξ i) ∧
  (∀ i, 1 + r₁ * (∑ j : Fin m, |β j|) - y i * (K.mulVec β i + b) ≤ ξ i) ∧
  (1 / 2) * (β ⬝ᵥ (K + r₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec β) ≤ t

/-- **Section V.A Theorem 3, Section V.C Corollary 3.1, & Appendices D–E**
(PRIMAL-2 equivalence, L1 relaxation `‖β‖_2 ≤ ‖β‖_1`, PSD convexity, independent-`m^2` ShofaR,
and repaired symmetric shared-entry ShofaR with exact `√2` shift factor):
1. `PRIMAL-2` equivalence: for `C ≥ 0`, every `PRIMAL-2` feasible `(β, b, ξ, t)` satisfies
   `primalObj C y K β b ≤ C ∑ ξ_i + t`, with equality achieved at the canonical slack choice.
2. L1 relaxation (`‖β‖_2 ≤ ‖β‖_1`): for `r₁ ≥ 0`, every `L1ShofaRFeas` point is `ShofaRFeas`
   with the same objective (`J_rob^* ≤ J_{L1-rob}^*`), and if `K* ⪰ 0` and `r₂ ≥ 0`, the quadratic
   matrix `K* + r₂ I` is positive semidefinite (`v^T (K* + r₂ I) v ≥ 0`).
3. Independent `m^2`-entry Theorem 3 & Corollary 3.1: when all `m^2` entries `ΔK_{ij}` are
   independent `SubG(c^2/(4N))`, any deterministic `ShofaR` (or `L1-ShofaR`) feasible point with
   `r₁ = (c/(2√N)) κ(δ₁/m)`, `r₂ = (c/(2√N)) κ(δ₂)` is `PRIMAL-2(K^(N))`-feasible (hence bounds
   `J*(K^(N)) ≤ C ∑ ξ_i + t`) with probability at least `1 - δ₁ - δ₂`.
4. Repaired Symmetric Shared-Entry Theorem 3 & Corollary 3.1 (`K_{ij} = K_{ji}` shared for `i ≤ j`):
   exact variance-proxy identity `∑_i (β_i^2 / 2)^2 + ∑_{i < j} (β_i β_j)^2 = (1/4)(2 ‖β‖_2^4 - ∑_i β_i^4) ≤ (1/2) ‖β‖_2^4`,
   so replacing `r₂` by `r₂^{sym} = (√2 * c / (2 √N)) κ(δ₂)` restores `Pr[Primal2Feas(K^(N))] ≥ 1 - δ₁ - δ₂`
   for EVERY deterministic `ShofaR` / `L1-ShofaR` feasible point! -/
theorem theorem3_shofar_and_corollary31_l1_repaired :
    (∀ {m : ℕ} {C : ℝ} (y : Fin m → ℝ) (K : Matrix (Fin m) (Fin m) ℝ)
        (β : Fin m → ℝ) (b : ℝ) (ξ : Fin m → ℝ) (t : ℝ),
      0 ≤ C →
      (Primal2Feas y K β b ξ t → primalObj C y K β b ≤ C * (∑ i, ξ i) + t) ∧
      (let ξ0 : Fin m → ℝ := fun i => max (0 : ℝ) (1 - y i * (K.mulVec β i + b))
       let t0 : ℝ := (1 / 2) * (β ⬝ᵥ K.mulVec β)
       Primal2Feas y K β b ξ0 t0 ∧ C * (∑ i, ξ0 i) + t0 = primalObj C y K β b)) ∧
    (∀ {m : ℕ} (y : Fin m → ℝ) (K : Matrix (Fin m) (Fin m) ℝ) {r₁ r₂ : ℝ}
        (β : Fin m → ℝ) (b : ℝ) (ξ : Fin m → ℝ) (t : ℝ),
      Real.sqrt (∑ j : Fin m, (β j) ^ 2) ≤ ∑ j : Fin m, |β j| ∧
      (0 ≤ r₁ → L1ShofaRFeas y K r₁ r₂ β b ξ t → ShofaRFeas y K r₁ r₂ β b ξ t) ∧
      ((∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ K.mulVec v) → 0 ≤ r₂ →
        ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (K + r₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec v)) ∧
    (∀ {m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
        (p : Fin m × Fin m → FinDist Ω) (ΔK : Fin m × Fin m → Ω → ℝ)
        (y : Fin m → ℝ) (KStar : Matrix (Fin m) (Fin m) ℝ)
        (β : Fin m → ℝ) (b : ℝ) (ξ : Fin m → ℝ) (t : ℝ)
        {c δ₁ δ₂ : ℝ} {N : ℕ},
      1 ≤ m → 0 < c → 0 < δ₁ → δ₁ ≤ 1 → 0 < δ₂ → δ₂ ≤ 1 → 1 ≤ N →
      (∀ i, y i = 1 ∨ y i = -1) →
      (∀ e, IsSubG (p e) (ΔK e) (c ^ 2 / (4 * (N : ℝ)))) →
      let r₁ : ℝ := (c / (2 * Real.sqrt (N : ℝ))) * kappa (δ₁ / (m : ℝ))
      let r₂ : ℝ := (c / (2 * Real.sqrt (N : ℝ))) * kappa δ₂
      let KN : (Fin m × Fin m → Ω) → Matrix (Fin m) (Fin m) ℝ :=
        fun ω i j => KStar i j - ΔK (i, j) (ω (i, j))
      ShofaRFeas y KStar r₁ r₂ β b ξ t →
      1 - δ₁ - δ₂ ≤ eventProb (finProdDist p)
        (Finset.univ.filter fun ω => Primal2Feas y (KN ω) β b ξ t)) ∧
    (∀ {m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
        (p : {e : Fin m × Fin m // e.1 ≤ e.2} → FinDist Ω)
        (ΔU : {e : Fin m × Fin m // e.1 ≤ e.2} → Ω → ℝ)
        (y : Fin m → ℝ) (KStar : Matrix (Fin m) (Fin m) ℝ)
        (β : Fin m → ℝ) (b : ℝ) (ξ : Fin m → ℝ) (t : ℝ)
        {c δ₁ δ₂ : ℝ} {N : ℕ},
      1 ≤ m → 0 < c → 0 < δ₁ → δ₁ ≤ 1 → 0 < δ₂ → δ₂ ≤ 1 → 1 ≤ N →
      (∀ i, y i = 1 ∨ y i = -1) →
      (∀ e, IsSubG (p e) (ΔU e) (c ^ 2 / (4 * (N : ℝ)))) →
      let symNoise : ({e : Fin m × Fin m // e.1 ≤ e.2} → Ω) → Fin m → Fin m → ℝ :=
        fun ω i j => if h : i ≤ j then ΔU ⟨(i, j), h⟩ (ω ⟨(i, j), h⟩)
          else ΔU ⟨(j, i), le_of_not_ge h⟩ (ω ⟨(j, i), le_of_not_ge h⟩)
      let Ksym : ({e : Fin m × Fin m // e.1 ≤ e.2} → Ω) → Matrix (Fin m) (Fin m) ℝ :=
        fun ω i j => KStar i j - symNoise ω i j
      let r₁ : ℝ := (c / (2 * Real.sqrt (N : ℝ))) * kappa (δ₁ / (m : ℝ))
      let r₂Sym : ℝ := (Real.sqrt 2 * c / (2 * Real.sqrt (N : ℝ))) * kappa δ₂
      -- Exact symmetric squared-coefficient identity & repaired bound
      (∑ e : {e : Fin m × Fin m // e.1 ≤ e.2},
          ((if e.1.1 = e.1.2 then (1 / 2 : ℝ) * (β e.1.1) ^ 2 else β e.1.1 * β e.1.2)) ^ 2 =
        (1 / 4) * (2 * (∑ j, (β j) ^ 2) ^ 2 - ∑ j, (β j) ^ 4)) ∧
      (ShofaRFeas y KStar r₁ r₂Sym β b ξ t →
        1 - δ₁ - δ₂ ≤ eventProb (finProdDist p)
          (Finset.univ.filter fun ω => Primal2Feas y (Ksym ω) β b ξ t))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m C y K β b ξ t hC
    refine ⟨fun ⟨hξ0, hξ1, ht⟩ => ?_, ?_, ?_⟩
    · have hsum : ∑ i : Fin m, max (0 : ℝ) (1 - y i * (K.mulVec β i + b)) ≤ ∑ i, ξ i :=
        Finset.sum_le_sum fun i _ => max_le (hξ0 i) (hξ1 i)
      unfold primalObj
      nlinarith
    · exact ⟨fun i => le_max_left _ _, fun i => le_max_right _ _, le_rfl⟩
    · unfold primalObj; rfl
  · intro m y K r₁ r₂ β b ξ t
    have hl2_le_l1 : Real.sqrt (∑ j : Fin m, (β j) ^ 2) ≤ ∑ j : Fin m, |β j| := l2_le_l1 β
    refine ⟨hl2_le_l1, fun hr₁ ⟨h0, h1, h2⟩ => ⟨h0, fun i => ?_, h2⟩, fun hpsd hr₂ v => ?_⟩
    · have := mul_le_mul_of_nonneg_left hl2_le_l1 hr₁
      linarith [h1 i]
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      nlinarith [hpsd v]
  · intro m Ω _ _ p ΔK y KStar β b ξ t c δ₁ δ₂ N hm hc hδ1_0 hδ1_1 hδ2_0 hδ2_1 hN hy hsub
      r₁ r₂ KN ⟨hξ0, hξ1, ht⟩
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hδ1m0 : 0 < δ₁ / (m : ℝ) := by positivity
    have hδ1m1 : δ₁ / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
    set normSq : ℝ := ∑ j : Fin m, (β j) ^ 2
    have hnorm_nn : 0 ≤ normSq := Finset.sum_nonneg fun j _ => sq_nonneg (β j)
    let badRow : Fin m → Finset (Fin m × Fin m → Ω) :=
      fun i => Finset.univ.filter fun ω =>
        r₁ * Real.sqrt normSq < y i * ∑ j : Fin m, β j * ΔK (i, j) (ω (i, j))
    let badQuad : Finset (Fin m × Fin m → Ω) :=
      Finset.univ.filter fun ω =>
        (1 / 2) * r₂ * normSq < -(1 / 2) * ∑ i : Fin m, ∑ j : Fin m, β i * β j * ΔK (i, j) (ω (i, j))
    have hrow_le : ∀ i : Fin m, eventProb (finProdDist p) (badRow i) ≤ δ₁ / (m : ℝ) := fun i => by
      let a : Fin m × Fin m → ℝ := fun e => if e.1 = i then y i * β e.2 else 0
      have hsub_row := finProdDist_linear_subG p ΔK (fun _ => c ^ 2 / (4 * (N : ℝ))) a hsub
      have hfn : (fun ω : Fin m × Fin m → Ω => ∑ e : Fin m × Fin m, a e * ΔK e (ω e)) =
          (fun ω => y i * ∑ j : Fin m, β j * ΔK (i, j) (ω (i, j))) := by
        ext ω
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [a]; ring
        · intro i' _ hi'; simp [a, hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      have hV : (∑ e : Fin m × Fin m, (a e) ^ 2 * (c ^ 2 / (4 * (N : ℝ)))) =
          normSq * (c ^ 2 / (4 * (N : ℝ))) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
        · rw [← Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [a, ↓reduceIte]
          rcases hy i with h | h <;> rw [h] <;> ring
        · intro i' _ hi'; simp [a, hi']
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hfn, hV] at hsub_row
      have hlog_nn : 0 ≤ Real.log (1 / (δ₁ / (m : ℝ))) :=
        Real.log_nonneg ((one_le_div hδ1m0).mpr hδ1m1)
      have hsq : 2 * (normSq * (c ^ 2 / (4 * (N : ℝ)))) * Real.log (1 / (δ₁ / (m : ℝ))) ≤
          (r₁ * Real.sqrt normSq) ^ 2 := by
        simp only [r₁, kappa]
        rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hNpos),
          Real.sq_sqrt (by linarith), Real.sq_sqrt hnorm_nn]
        have : ((c ^ 2 / (2 ^ 2 * (N : ℝ))) * (2 * Real.log (1 / (δ₁ / (m : ℝ)))) * normSq) =
            2 * (normSq * (c ^ 2 / (4 * (N : ℝ)))) * Real.log (1 / (δ₁ / (m : ℝ))) := by ring
        linarith
      have hr₁_nn : 0 ≤ r₁ := by simp only [r₁, kappa]; positivity
      exact (subG_tail_le_delta_nonneg (finProdDist p) _ (by positivity) hδ1m0 hδ1m1 hsub_row hsq
        (mul_nonneg hr₁_nn (Real.sqrt_nonneg _))).1
    have hquad_le : eventProb (finProdDist p) badQuad ≤ δ₂ := by
      let a : Fin m × Fin m → ℝ := fun e => -(1 / 2) * β e.1 * β e.2
      have hsub_q := finProdDist_linear_subG p ΔK (fun _ => c ^ 2 / (4 * (N : ℝ))) a hsub
      have hfn : (fun ω : Fin m × Fin m → Ω => ∑ e : Fin m × Fin m, a e * ΔK e (ω e)) =
          (fun ω => -(1 / 2) * ∑ i : Fin m, ∑ j : Fin m, β i * β j * ΔK (i, j) (ω (i, j))) := by
        ext ω
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [a]; ring
      have hV : (∑ e : Fin m × Fin m, (a e) ^ 2 * (c ^ 2 / (4 * (N : ℝ)))) =
          (1 / 4) * normSq ^ 2 * (c ^ 2 / (4 * (N : ℝ))) := by
        rw [← Finset.sum_mul, Fintype.sum_prod_type]
        congr 1
        have h1 : ∑ i : Fin m, ∑ j : Fin m, (a (i, j)) ^ 2 =
            (1 / 4) * (∑ i : Fin m, (β i) ^ 2) * (∑ j : Fin m, (β j) ^ 2) := by
          rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by simp [a]; ring
        rw [h1]; simp only [normSq]; ring
      rw [hfn, hV] at hsub_q
      have hlog_nn : 0 ≤ Real.log (1 / δ₂) := Real.log_nonneg ((one_le_div hδ2_0).mpr hδ2_1)
      have hsq : 2 * ((1 / 4) * normSq ^ 2 * (c ^ 2 / (4 * (N : ℝ)))) * Real.log (1 / δ₂) ≤
          ((1 / 2) * r₂ * normSq) ^ 2 := by
        simp only [r₂, kappa]
        rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hNpos),
          Real.sq_sqrt (by linarith)]
        ring_nf; exact le_rfl
      have hr₂_nn : 0 ≤ r₂ := by simp only [r₂, kappa]; positivity
      exact (subG_tail_le_delta_nonneg (finProdDist p) _ (by positivity) hδ2_0 hδ2_1 hsub_q hsq
        (by positivity)).1
    let badAll := Finset.univ.biUnion badRow ∪ badQuad
    have hbadAll_le : eventProb (finProdDist p) badAll ≤ δ₁ + δ₂ := by
      have hunion2 : ∀ S T : Finset (Fin m × Fin m → Ω),
          eventProb (finProdDist p) (S ∪ T) ≤
            eventProb (finProdDist p) S + eventProb (finProdDist p) T := by
        intro S T; unfold eventProb
        calc
          ∑ ω ∈ S ∪ T, (finProdDist p).prob ω
            ≤ (∑ ω ∈ S ∪ T, (finProdDist p).prob ω) + ∑ ω ∈ S ∩ T, (finProdDist p).prob ω :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => (finProdDist p).nonneg ω)
          _ = (∑ ω ∈ S, (finProdDist p).prob ω) + ∑ ω ∈ T, (finProdDist p).prob ω :=
              Finset.sum_union_inter
      have hrows : eventProb (finProdDist p) (Finset.univ.biUnion badRow) ≤ δ₁ := by
        have haux : ∀ S : Finset (Fin m),
            eventProb (finProdDist p) (S.biUnion badRow) ≤ ∑ i ∈ S, eventProb (finProdDist p) (badRow i) := by
          intro S
          induction S using Finset.induction_on with
          | empty => unfold eventProb; simp
          | @insert i S hi ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hi]
            linarith [hunion2 (badRow i) (S.biUnion badRow)]
        calc
          eventProb (finProdDist p) (Finset.univ.biUnion badRow)
            ≤ ∑ i : Fin m, eventProb (finProdDist p) (badRow i) := haux Finset.univ
          _ ≤ ∑ _i : Fin m, (δ₁ / (m : ℝ)) := Finset.sum_le_sum fun i _ => hrow_le i
          _ = (m : ℝ) * (δ₁ / (m : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = δ₁ := by field_simp [ne_of_gt hmpos]
      linarith [hunion2 (Finset.univ.biUnion badRow) badQuad]
    have hsub_good : badAllᶜ ⊆ Finset.univ.filter fun ω => Primal2Feas y (KN ω) β b ξ t := by
      intro ω hω
      simp only [Finset.mem_compl, badAll, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, badRow, badQuad, Finset.mem_filter, not_or, not_exists, not_lt] at hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hξ0, fun i => ?_, ?_⟩
      · have hrow_id : (KN ω).mulVec β i = KStar.mulVec β i - ∑ j : Fin m, β j * ΔK (i, j) (ω (i, j)) := by
          simp only [Matrix.mulVec, dotProduct, KN, sub_mul, Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrow_id]
        have hi1 := hξ1 i
        have hgood := hω.1 i
        linarith
      · have hq_id : (1 / 2) * (β ⬝ᵥ (KN ω).mulVec β) =
            (1 / 2) * (β ⬝ᵥ KStar.mulVec β) +
              (-(1 / 2) * ∑ i : Fin m, ∑ j : Fin m, β i * β j * ΔK (i, j) (ω (i, j))) := by
          have hdiff : β ⬝ᵥ (KN ω).mulVec β =
              β ⬝ᵥ KStar.mulVec β - ∑ i : Fin m, ∑ j : Fin m, β i * β j * ΔK (i, j) (ω (i, j)) := by
            simp only [dotProduct, Matrix.mulVec, KN]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        have ht_exp : (1 / 2) * (β ⬝ᵥ (KStar + r₂ • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec β) =
            (1 / 2) * (β ⬝ᵥ KStar.mulVec β) + (1 / 2) * r₂ * normSq := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul]
          have hbb : β ⬝ᵥ β = normSq := by
            simp only [dotProduct, normSq]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [hbb]; ring
        linarith [hω.2]
    have hcompl := eventProb_add_compl (finProdDist p) badAll
    have hmono := eventProb_mono (finProdDist p) hsub_good
    linarith
  · intro m Ω _ _ p ΔU y KStar β b ξ t c δ₁ δ₂ N hm hc hδ1_0 hδ1_1 hδ2_0 hδ2_1 hN hy hsub
      symNoise Ksym r₁ r₂Sym
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hδ1m0 : 0 < δ₁ / (m : ℝ) := by positivity
    have hδ1m1 : δ₁ / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith)
    set normSq : ℝ := ∑ j : Fin m, (β j) ^ 2
    have hnorm_nn : 0 ≤ normSq := Finset.sum_nonneg fun j _ => sq_nonneg (β j)
    let aQuad : {e : Fin m × Fin m // e.1 ≤ e.2} → ℝ :=
      fun e => if e.1.1 = e.1.2 then (1 / 2 : ℝ) * (β e.1.1) ^ 2 else β e.1.1 * β e.1.2
    -- Prove the exact symmetric squared-coefficient identity!
    have hsym_coeff : ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, (aQuad e) ^ 2 =
        (1 / 4) * (2 * normSq ^ 2 - ∑ j : Fin m, (β j) ^ 4) := by
      -- Map `{e | e.1 ≤ e.2}` to `Fin m × Fin m` via `2 * ∑_{i < j} + ∑_{i = j} = ∑_{i, j}`
      let f : Fin m × Fin m → ℝ := fun e => (β e.1) ^ 2 * (β e.2) ^ 2
      have hfull : ∑ e : Fin m × Fin m, f e = normSq ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [f, normSq, sq, Finset.sum_mul_sum]
      have hdiag : ∑ i : Fin m, f (i, i) = ∑ j : Fin m, (β j) ^ 4 :=
        Finset.sum_congr rfl fun i _ => by simp only [f]; ring
      -- Split `Fin m × Fin m` into `i < j`, `i = j`, `j < i`
      let Slt := Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2
      let Seq := Finset.univ.filter fun e : Fin m × Fin m => e.1 = e.2
      let Sgt := Finset.univ.filter fun e : Fin m × Fin m => e.2 < e.1
      have hpart : ∑ e : Fin m × Fin m, f e = (∑ e ∈ Slt, f e) + (∑ e ∈ Seq, f e) + (∑ e ∈ Sgt, f e) := by
        have hdisj1 : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun e _ h1 h2 => ne_of_lt h1 h2
        have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Seq, Sgt] at he1 he2
          rcases he1 with h | h
          · exact lt_asymm h he2
          · rw [h] at he2; exact lt_irrefl _ he2
        have huniv : Slt ∪ Seq ∪ Sgt = Finset.univ := by
          ext e
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
            Slt, Seq, Sgt]
          rcases lt_trichotomy e.1 e.2 with h | h | h
          · left; left; exact h
          · left; right; exact h
          · right; exact h
        rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, huniv]
      have hlt_eq_gt : ∑ e ∈ Sgt, f e = ∑ e ∈ Slt, f e := by
        refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
        · intro e he; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
        · intro a _ b _ hab; cases a; cases b; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2 hab.1
        · intro b hb; refine ⟨(b.2, b.1), ?_, rfl⟩
          simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
        · intro e _; simp only [f]; ring
      have heq_sum : ∑ e ∈ Seq, f e = ∑ j : Fin m, (β j) ^ 4 := by
        rw [← hdiag]
        refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b hb hab
          simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact Prod.ext hab (by rw [← ha, ← hb, hab])
        · intro j _; exact ⟨(j, j), by simp [Seq], rfl⟩
        · intro e he
          simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at he
          simp only [f, he]
      -- Now express `∑ e : {e | e.1 ≤ e.2}, (aQuad e)^2` in terms of `Slt` and `Seq`
      have hsub_sum : ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, (aQuad e) ^ 2 =
          (∑ e ∈ Slt, f e) + (1 / 4) * (∑ e ∈ Seq, f e) := by
        let Sle := Finset.univ.filter fun e : Fin m × Fin m => e.1 ≤ e.2
        have h1 : ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, (aQuad e) ^ 2 =
            ∑ e ∈ Sle, (if e.1 = e.2 then (1 / 4 : ℝ) * f e else f e) := by
          refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
          · intro e _; simp [Sle, e.2]
          · intro a _ b _ hab; exact Subtype.ext hab
          · intro b hb; simp only [Sle, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
          · intro e _
            by_cases h : e.1.1 = e.1.2
            · simp only [aQuad, f, h, ↓reduceIte]; ring
            · simp only [aQuad, f, h, ↓reduceIte]; ring
        have hdisj : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun e _ h1 h2 => ne_of_lt h1 h2
        have hSle : Sle = Slt ∪ Seq := by
          ext e
          simp only [Sle, Slt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            le_iff_lt_or_eq]
        rw [h1, hSle, Finset.sum_union hdisj, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun e he => ?_
          simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at he
          simp [ne_of_lt he]
        · refine Finset.sum_congr rfl fun e he => ?_
          simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at he
          simp [he]
      linarith
    refine ⟨hsym_coeff, fun ⟨hξ0, hξ1, ht⟩ => ?_⟩
    -- Prove repaired symmetric Theorem 3!
    let badRow : Fin m → Finset ({e : Fin m × Fin m // e.1 ≤ e.2} → Ω) :=
      fun i => Finset.univ.filter fun ω =>
        r₁ * Real.sqrt normSq < y i * ∑ j : Fin m, β j * symNoise ω i j
    let badQuad : Finset ({e : Fin m × Fin m // e.1 ≤ e.2} → Ω) :=
      Finset.univ.filter fun ω =>
        (1 / 2) * r₂Sym * normSq < -(1 / 2) * ∑ i : Fin m, ∑ j : Fin m, β i * β j * symNoise ω i j
    have hrow_le : ∀ i : Fin m, eventProb (finProdDist p) (badRow i) ≤ δ₁ / (m : ℝ) := fun i => by
      -- For fixed row `i`, the entries `(i, j)` for distinct `j` map to DISTINCT upper-triangular pairs!
      let pairOf : Fin m → {e : Fin m × Fin m // e.1 ≤ e.2} :=
        fun j => if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
      have hpair_inj : Function.Injective pairOf := by
        intro j₁ j₂ h12
        by_cases h1 : i ≤ j₁ <;> by_cases h2 : i ≤ j₂
        · simp only [pairOf, h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h12
          exact h12.2
        · simp only [pairOf, h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h12
          have : j₂ < i := lt_of_not_ge h2
          rw [h12.1] at this; exact absurd this (lt_irrefl _)
        · simp only [pairOf, h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h12
          have : j₁ < i := lt_of_not_ge h1
          rw [← h12.1] at this; exact absurd this (lt_irrefl _)
        · simp only [pairOf, h1, h2, ↓reduceDIte, Subtype.mk.injEq, Prod.mk.injEq] at h12
          exact h12.1
      let a : {e : Fin m × Fin m // e.1 ≤ e.2} → ℝ := fun e =>
        if e.1.1 = i then y i * β e.1.2
        else if e.1.2 = i then y i * β e.1.1
        else 0
      have hsub_row := finProdDist_linear_subG p ΔU (fun _ => c ^ 2 / (4 * (N : ℝ))) a hsub
      have hfn : (fun ω => ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, a e * ΔU e (ω e)) =
          (fun ω => y i * ∑ j : Fin m, β j * symNoise ω i j) := by
        ext ω
        rw [Finset.mul_sum]
        have hsupp : ∀ e : {e : Fin m × Fin m // e.1 ≤ e.2},
            e ∉ Finset.univ.image pairOf → a e * ΔU e (ω e) = 0 := by
          intro e he
          have h1 : e.1.1 ≠ i := by
            intro h
            apply he
            rw [Finset.mem_image]
            refine ⟨e.1.2, Finset.mem_univ _, ?_⟩
            have hle : i ≤ e.1.2 := h ▸ e.2
            simp only [pairOf, hle, ↓reduceDIte]
            exact Subtype.ext (Prod.ext h.symm rfl)
          have h2 : e.1.2 ≠ i := by
            intro h
            apply he
            rw [Finset.mem_image]
            refine ⟨e.1.1, Finset.mem_univ _, ?_⟩
            by_cases hle : i ≤ e.1.1
            · have heq : e.1.1 = i := le_antisymm (h ▸ e.2) hle
              exact absurd heq h1
            · simp only [pairOf, hle, ↓reduceDIte]
              exact Subtype.ext (Prod.ext rfl h.symm)
          simp [a, h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pairOf)) (fun e _ he => hsupp e he)]
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => hpair_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hle : i ≤ j
        · simp only [pairOf, symNoise, hle, ↓reduceDIte, a, ↓reduceIte]; ring
        · have hne : j ≠ i := ne_of_lt (lt_of_not_ge hle)
          simp only [pairOf, symNoise, hle, ↓reduceDIte, a, hne, ↓reduceIte]; ring
      have hV : (∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, (a e) ^ 2 * (c ^ 2 / (4 * (N : ℝ)))) =
          normSq * (c ^ 2 / (4 * (N : ℝ))) := by
        rw [← Finset.sum_mul]
        congr 1
        have hsupp : ∀ e : {e : Fin m × Fin m // e.1 ≤ e.2},
            e ∉ Finset.univ.image pairOf → (a e) ^ 2 = 0 := by
          intro e he
          have h1 : e.1.1 ≠ i := by
            intro h; apply he; rw [Finset.mem_image]
            refine ⟨e.1.2, Finset.mem_univ _, ?_⟩
            have hle : i ≤ e.1.2 := h ▸ e.2
            simp only [pairOf, hle, ↓reduceDIte]
            exact Subtype.ext (Prod.ext h.symm rfl)
          have h2 : e.1.2 ≠ i := by
            intro h; apply he; rw [Finset.mem_image]
            refine ⟨e.1.1, Finset.mem_univ _, ?_⟩
            by_cases hle : i ≤ e.1.1
            · exact absurd (le_antisymm (h ▸ e.2) hle) h1
            · simp only [pairOf, hle, ↓reduceDIte]
              exact Subtype.ext (Prod.ext rfl h.symm)
          simp [a, h1, h2]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image pairOf)) (fun e _ he => hsupp e he)]
        rw [Finset.sum_image (fun j₁ _ j₂ _ h => hpair_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hle : i ≤ j
        · simp only [pairOf, hle, ↓reduceDIte, a, ↓reduceIte]
          rcases hy i with h | h <;> rw [h] <;> ring
        · have hne : j ≠ i := ne_of_lt (lt_of_not_ge hle)
          simp only [pairOf, hle, ↓reduceDIte, a, hne, ↓reduceIte]
          rcases hy i with h | h <;> rw [h] <;> ring
      rw [hfn, hV] at hsub_row
      have hlog_nn : 0 ≤ Real.log (1 / (δ₁ / (m : ℝ))) :=
        Real.log_nonneg ((one_le_div hδ1m0).mpr hδ1m1)
      have hsq : 2 * (normSq * (c ^ 2 / (4 * (N : ℝ)))) * Real.log (1 / (δ₁ / (m : ℝ))) ≤
          (r₁ * Real.sqrt normSq) ^ 2 := by
        simp only [r₁, kappa]
        rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hNpos),
          Real.sq_sqrt (by linarith), Real.sq_sqrt hnorm_nn]
        ring_nf; exact le_rfl
      have hr₁_nn : 0 ≤ r₁ := by simp only [r₁, kappa]; positivity
      exact (subG_tail_le_delta_nonneg (finProdDist p) _ (by positivity) hδ1m0 hδ1m1 hsub_row hsq
        (mul_nonneg hr₁_nn (Real.sqrt_nonneg _))).1
    have hquad_le : eventProb (finProdDist p) badQuad ≤ δ₂ := by
      let aNeg : {e : Fin m × Fin m // e.1 ≤ e.2} → ℝ := fun e => -aQuad e
      have hsub_q := finProdDist_linear_subG p ΔU (fun _ => c ^ 2 / (4 * (N : ℝ))) aNeg hsub
      have hfn : (fun ω => ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, aNeg e * ΔU e (ω e)) =
          (fun ω => -(1 / 2) * ∑ i : Fin m, ∑ j : Fin m, β i * β j * symNoise ω i j) := by
        ext ω
        let F : Fin m × Fin m → ℝ := fun e => β e.1 * β e.2 * symNoise ω e.1 e.2
        have hFsym : ∀ i j : Fin m, F (i, j) = F (j, i) := fun i j => by
          simp only [F, symNoise]
          by_cases h1 : i ≤ j
          · by_cases h2 : j ≤ i
            · have heq : i = j := le_antisymm h1 h2; subst heq; ring
            · simp only [h1, h2, ↓reduceDIte]; ring
          · have h2 : j ≤ i := le_of_not_ge h1
            simp only [h1, h2, ↓reduceDIte]; ring
        let Slt := Finset.univ.filter fun e : Fin m × Fin m => e.1 < e.2
        let Seq := Finset.univ.filter fun e : Fin m × Fin m => e.1 = e.2
        let Sgt := Finset.univ.filter fun e : Fin m × Fin m => e.2 < e.1
        have hpart : ∑ i : Fin m, ∑ j : Fin m, F (i, j) =
            (∑ e ∈ Slt, F e) + (∑ e ∈ Seq, F e) + (∑ e ∈ Sgt, F e) := by
          rw [← Fintype.sum_prod_type]
          have hdisj1 : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun e _ h1 h2 => ne_of_lt h1 h2
          have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := by
            rw [Finset.disjoint_left]; intro e he1 he2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Seq, Sgt] at he1 he2
            rcases he1 with h | h
            · exact lt_asymm h he2
            · rw [h] at he2; exact lt_irrefl _ he2
          have huniv : Slt ∪ Seq ∪ Sgt = Finset.univ := by
            ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
              Slt, Seq, Sgt]
            rcases lt_trichotomy e.1 e.2 with h | h | h
            · left; left; exact h
            · left; right; exact h
            · right; exact h
          rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2, huniv]
        have hlt_eq_gt : ∑ e ∈ Sgt, F e = ∑ e ∈ Slt, F e := by
          refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
          · intro e he; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
          · intro a _ b _ hab; cases a; cases b; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2 hab.1
          · intro b hb; refine ⟨(b.2, b.1), ?_, rfl⟩
            simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
          · intro e _; exact hFsym e.1 e.2
        have hsub_sum : ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, aNeg e * ΔU e (ω e) =
            -(∑ e ∈ Slt, F e) - (1 / 2) * (∑ e ∈ Seq, F e) := by
          let Sle := Finset.univ.filter fun e : Fin m × Fin m => e.1 ≤ e.2
          have h1 : ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, aNeg e * ΔU e (ω e) =
              ∑ e ∈ Sle, (if e.1 = e.2 then -(1 / 2 : ℝ) * F e else -F e) := by
            refine Finset.sum_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
            · intro e _; simp [Sle, e.2]
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro b hb; simp only [Sle, Finset.mem_filter, Finset.mem_univ, true_and] at hb
              exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
            · rintro ⟨⟨i, j⟩, hij⟩ _
              by_cases h : i = j
              · subst h
                simp only [aNeg, aQuad, F, symNoise, le_refl, ↓reduceDIte, ↓reduceIte]; ring
              · simp only [aNeg, aQuad, F, symNoise, hij, ↓reduceDIte, h, ↓reduceIte]; ring
          have hdisj : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun e _ h1 h2 => ne_of_lt h1 h2
          have hSle : Sle = Slt ∪ Seq := by
            ext e
            simp only [Sle, Slt, Seq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              le_iff_lt_or_eq]
          rw [h1, hSle, Finset.sum_union hdisj]
          have hlt' : ∑ e ∈ Slt, (if e.1 = e.2 then -(1 / 2 : ℝ) * F e else -F e) = -(∑ e ∈ Slt, F e) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at he
            simp [ne_of_lt he]
          have heq' : ∑ e ∈ Seq, (if e.1 = e.2 then -(1 / 2 : ℝ) * F e else -F e) =
              -(1 / 2 : ℝ) * ∑ e ∈ Seq, F e := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at he
            simp [he]
          linarith
        change ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, aNeg e * ΔU e (ω e) =
          -(1 / 2) * ∑ i : Fin m, ∑ j : Fin m, F (i, j)
        linarith
      have hVeq : ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, (aNeg e) ^ 2 * (c ^ 2 / (4 * (N : ℝ))) =
          ((1 / 4) * (2 * normSq ^ 2 - ∑ j : Fin m, (β j) ^ 4)) * (c ^ 2 / (4 * (N : ℝ))) := by
        rw [← Finset.sum_mul]
        congr 1
        have : ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, (aNeg e) ^ 2 =
            ∑ e : {e : Fin m × Fin m // e.1 ≤ e.2}, (aQuad e) ^ 2 :=
          Finset.sum_congr rfl fun e _ => neg_sq (aQuad e)
        rw [this, hsym_coeff]
      rw [hfn, hVeq] at hsub_q
      have hVnn : 0 ≤ ((1 / 4) * (2 * normSq ^ 2 - ∑ j : Fin m, (β j) ^ 4)) * (c ^ 2 / (4 * (N : ℝ))) := by
        rw [← hsym_coeff]
        exact mul_nonneg (Finset.sum_nonneg fun e _ => sq_nonneg (aQuad e)) (by positivity)
      have hlog_nn : 0 ≤ Real.log (1 / δ₂) := Real.log_nonneg ((one_le_div hδ2_0).mpr hδ2_1)
      have hβ4_nn : 0 ≤ ∑ j : Fin m, (β j) ^ 4 := Finset.sum_nonneg fun j _ => by positivity
      have hsq : 2 * (((1 / 4) * (2 * normSq ^ 2 - ∑ j : Fin m, (β j) ^ 4)) * (c ^ 2 / (4 * (N : ℝ)))) *
          Real.log (1 / δ₂) ≤ ((1 / 2) * r₂Sym * normSq) ^ 2 := by
        have hrhs : ((1 / 2) * r₂Sym * normSq) ^ 2 =
            2 * ((1 / 4) * (2 * normSq ^ 2) * (c ^ 2 / (4 * (N : ℝ)))) * Real.log (1 / δ₂) := by
          simp only [r₂Sym, kappa]
          rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow,
            Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
            Real.sq_sqrt (le_of_lt hNpos), Real.sq_sqrt (by linarith)]
          ring
        rw [hrhs]
        have hfac : 0 ≤ (1 / 4 : ℝ) * (c ^ 2 / (4 * (N : ℝ))) * Real.log (1 / δ₂) := by positivity
        nlinarith
      have hr₂Sym_nn : 0 ≤ r₂Sym := by simp only [r₂Sym, kappa]; positivity
      exact (subG_tail_le_delta_nonneg (finProdDist p) _ hVnn hδ2_0 hδ2_1 hsub_q hsq
        (by positivity)).1
    let badAll := Finset.univ.biUnion badRow ∪ badQuad
    have hbadAll_le : eventProb (finProdDist p) badAll ≤ δ₁ + δ₂ := by
      have hunion2 : ∀ S T : Finset ({e : Fin m × Fin m // e.1 ≤ e.2} → Ω),
          eventProb (finProdDist p) (S ∪ T) ≤
            eventProb (finProdDist p) S + eventProb (finProdDist p) T := by
        intro S T; unfold eventProb
        calc
          ∑ ω ∈ S ∪ T, (finProdDist p).prob ω
            ≤ (∑ ω ∈ S ∪ T, (finProdDist p).prob ω) + ∑ ω ∈ S ∩ T, (finProdDist p).prob ω :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => (finProdDist p).nonneg ω)
          _ = (∑ ω ∈ S, (finProdDist p).prob ω) + ∑ ω ∈ T, (finProdDist p).prob ω :=
              Finset.sum_union_inter
      have hrows : eventProb (finProdDist p) (Finset.univ.biUnion badRow) ≤ δ₁ := by
        have haux : ∀ S : Finset (Fin m),
            eventProb (finProdDist p) (S.biUnion badRow) ≤ ∑ i ∈ S, eventProb (finProdDist p) (badRow i) := by
          intro S
          induction S using Finset.induction_on with
          | empty => unfold eventProb; simp
          | @insert i S hi ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hi]
            linarith [hunion2 (badRow i) (S.biUnion badRow)]
        calc
          eventProb (finProdDist p) (Finset.univ.biUnion badRow)
            ≤ ∑ i : Fin m, eventProb (finProdDist p) (badRow i) := haux Finset.univ
          _ ≤ ∑ _i : Fin m, (δ₁ / (m : ℝ)) := Finset.sum_le_sum fun i _ => hrow_le i
          _ = (m : ℝ) * (δ₁ / (m : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ = δ₁ := by field_simp [ne_of_gt hmpos]
      linarith [hunion2 (Finset.univ.biUnion badRow) badQuad]
    have hsub_good : badAllᶜ ⊆ Finset.univ.filter fun ω => Primal2Feas y (Ksym ω) β b ξ t := by
      intro ω hω
      simp only [Finset.mem_compl, badAll, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
        true_and, badRow, badQuad, Finset.mem_filter, not_or, not_exists, not_lt] at hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hξ0, fun i => ?_, ?_⟩
      · have hrow_id : (Ksym ω).mulVec β i = KStar.mulVec β i - ∑ j : Fin m, β j * symNoise ω i j := by
          simp only [Matrix.mulVec, dotProduct, Ksym, sub_mul, Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrow_id]
        linarith [hξ1 i, hω.1 i]
      · have hq_id : (1 / 2) * (β ⬝ᵥ (Ksym ω).mulVec β) =
            (1 / 2) * (β ⬝ᵥ KStar.mulVec β) +
              (-(1 / 2) * ∑ i : Fin m, ∑ j : Fin m, β i * β j * symNoise ω i j) := by
          have hdiff : β ⬝ᵥ (Ksym ω).mulVec β =
              β ⬝ᵥ KStar.mulVec β - ∑ i : Fin m, ∑ j : Fin m, β i * β j * symNoise ω i j := by
            simp only [dotProduct, Matrix.mulVec, Ksym]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          linarith
        have ht_exp : (1 / 2) * (β ⬝ᵥ (KStar + r₂Sym • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec β) =
            (1 / 2) * (β ⬝ᵥ KStar.mulVec β) + (1 / 2) * r₂Sym * normSq := by
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_smul, smul_eq_mul]
          have hbb : β ⬝ᵥ β = normSq := by
            simp only [dotProduct, normSq]; exact Finset.sum_congr rfl fun j _ => by ring
          rw [hbb]; ring
        linarith [hω.2]
    have hcompl := eventProb_add_compl (finProdDist p) badAll
    have hmono := eventProb_mono (finProdDist p) hsub_good
    linarith

/-- **Confirmed Erratum `e003`** (Section V.A Theorem 3 suff-chance-2, p. 10; Appendix E Eqs.
(E11)–(E12), p. 22):
In `R = -(1/2) β^T ΔK^(N) β = -(1/2) ∑_{i, j} ΔK_{ij}^(N) β_i β_j`, the proof treats all `m^2`
entries `ΔK_{ij}` as independent, yielding variance-proxy weight `(1/4) ‖β‖_2^4` and threshold
`t' = (c / (4 √N)) ‖β‖_2^2 κ(δ₂)` (Eq. (E12)). When the estimated training kernel matrix is
symmetric (`K_{ij} = K_{ji}` shared for `i < j`, even with exact diagonal `K_{ii} = 1`), the true
off-diagonal squared-coefficient sum is `∑_{i < j} β_i^2 β_j^2 = (1/2)(‖β‖_2^4 - ∑_i β_i^4)`, which
strictly exceeds `(1/4) ‖β‖_2^4` for every `m ≥ 3` at `β = 1`!
Concrete counterexample (`m = 5`, `M = 10` off-diagonal pairs, `K*_{ii} = 1`, `K*_{ij} = 1/2`
realized by `|φ_i⟩ = (1/√2)|0⟩ + (1/√2)|i⟩` in `ℂ^6`, `β = (1, 1, 1, 1, 1)`, `N = 1`, `c = 1`
GATES, `δ₂ = e^{-5}`):
- Printed Eq. (E12) threshold is `t' = (1/4) * 5 * √(2 * 5) < 4`;
- Yet `Pr[R > t'] ≥ Pr[Bin(10, 1/2) ≥ 9] = 11 / 1024 > e^{-5} = δ₂`! -/
theorem erratum_e003_theorem3_symmetric_variance_factor2 :
    let δ₂ : ℝ := Real.exp (-5)
    let tPrinted : ℝ := (1 / 4 : ℝ) * (5 : ℝ) * kappa δ₂
    let p10 := finProdDist (fun _ : Fin 10 => fairBoolDist)
    -- `R = -∑_{k=1}^{10} ΔK_k = ∑_{k=1}^{10} radHalf(ω k)` (since `1/2 - B(1, 1/2) = ±1/2`)
    let R : (Fin 10 → Bool) → ℝ := fun ω => ∑ k : Fin 10, radHalf (ω k)
    -- 1. True off-diagonal variance weight `10` strictly exceeds printed `(1/4) ‖β‖_2^4 = 25/4`
    ((25 / 4 : ℝ) < 10) ∧
    -- 2. Printed threshold `t' < 4`
    (tPrinted < 4) ∧
    -- 3. Exact probability `Pr[R ≥ 4] = 11 / 1024 > δ₂`, hence `Pr[R > t'] > δ₂`!
    eventProb p10 (Finset.univ.filter fun ω => 4 ≤ R ω) = 11 / 1024 ∧
    δ₂ < eventProb p10 (Finset.univ.filter fun ω => tPrinted < R ω) := by
  intro δ₂ tPrinted p10 R
  have hlog : Real.log (1 / δ₂) = 5 := by
    simp only [δ₂, one_div, Real.exp_neg, inv_inv, Real.log_exp]
  have ht_lt : tPrinted < 4 := by
    have hsq : tPrinted ^ 2 < 4 ^ 2 := by
      simp only [tPrinted, kappa, hlog]
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 * 5)]
      norm_num
    nlinarith [Real.sqrt_nonneg (2 * Real.log (1 / δ₂))]
  have hprob11 : eventProb p10 (Finset.univ.filter fun ω => 4 ≤ R ω) = 11 / 1024 := by
    -- `R ω ≥ 4` iff at least 9 of the 10 coordinates are `true` (all 10 true, or exactly 1 false)
    let S := Finset.univ.filter fun ω : Fin 10 → Bool => 4 ≤ R ω
    let allT : Fin 10 → Bool := fun _ => true
    let oneF : Fin 10 → (Fin 10 → Bool) := fun i j => j != i
    have hS_eq : S = insert allT (Finset.univ.image oneF) := by
      ext ω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      -- Express `R ω = k - 5` where `k` is the count of `true` entries
      let Tset := Finset.univ.filter fun j : Fin 10 => ω j = true
      have hR : R ω = (Tset.card : ℝ) - 5 := by
        have hpt : ∀ j : Fin 10, radHalf (ω j) = (if ω j = true then (1 : ℝ) else 0) - 1 / 2 :=
          fun j => by cases ω j <;> norm_num [radHalf]
        simp only [R, hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hboole : (∑ j : Fin 10, if ω j = true then (1 : ℝ) else 0) = (Tset.card : ℝ) := by
          rw [Finset.sum_boole]
        rw [hboole]; ring
      rw [hR]
      constructor
      · intro hge
        have hcard9 : 9 ≤ Tset.card := by
          by_contra hlt
          have : (Tset.card : ℝ) ≤ 8 := by exact_mod_cast (show Tset.card ≤ 8 by omega)
          linarith
        have hle10 : Tset.card ≤ 10 := by
          have := Finset.card_le_univ Tset; simpa using this
        have hcomp_le : Tsetᶜ.card ≤ 1 := by
          have := Finset.card_add_card_compl Tset
          simp only [Fintype.card_fin] at this
          omega
        by_cases h0 : Tsetᶜ.card = 0
        · left
          rw [Finset.card_eq_zero] at h0
          ext j
          have : j ∉ Tsetᶜ := by rw [h0]; simp
          simp only [Finset.mem_compl, Tset, Finset.mem_filter, Finset.mem_univ, true_and,
            not_not] at this
          exact this
        · right
          have h1 : Tsetᶜ.card = 1 := by omega
          rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
          refine ⟨i, ?_⟩
          ext j
          simp only [oneF]
          by_cases hji : j = i
          · subst hji
            have : j ∈ Tsetᶜ := by rw [hi]; simp
            simp only [Finset.mem_compl, Tset, Finset.mem_filter, Finset.mem_univ, true_and] at this
            cases h : ω j
            · simp
            · exact absurd h this
          · have : j ∉ Tsetᶜ := by rw [hi]; simp [hji]
            simp only [Finset.mem_compl, Tset, Finset.mem_filter, Finset.mem_univ, true_and,
              not_not] at this
            simp [hji, this]
      · rintro (rfl | ⟨i, rfl⟩)
        · have : Tset = Finset.univ := by ext j; simp [Tset, allT]
          rw [this]; norm_num
        · have : Tset = Finset.univ.erase i := by
            ext j; simp [Tset, oneF, bne_iff_ne]
          rw [this, Finset.card_erase_of_mem (Finset.mem_univ i)]
          norm_num
    have hprob_pt : ∀ ω : Fin 10 → Bool, p10.prob ω = 1 / 1024 := fun ω => by
      unfold p10 finProdDist fairBoolDist bernoulliDist
      dsimp only
      have hpt : ∀ j : Fin 10, (if ω j then (1 / 2 : ℝ) else 1 - 1 / 2) = 1 / 2 := fun j => by
        cases ω j <;> norm_num
      simp_rw [hpt, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    have hnotmem : allT ∉ Finset.univ.image oneF := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congr_fun hi i
      simp [allT, oneF] at this
    have hinj : Function.Injective oneF := by
      intro i j hij
      have := congr_fun hij j
      simp [oneF] at this
      exact this.symm
    have hcardS : S.card = 11 := by
      rw [hS_eq, Finset.card_insert_of_notMem hnotmem,
        Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    unfold eventProb
    change ∑ ω ∈ S, p10.prob ω = 11 / 1024
    simp_rw [hprob_pt, Finset.sum_const, hcardS, nsmul_eq_mul]
    norm_num
  have hδ_lt : δ₂ < 11 / 1024 := by
    have he1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at hs
      linarith
    have he5 : (3125 / 32 : ℝ) ≤ Real.exp 5 := by
      have h1 : (5 / 2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he1 5
      rw [← Real.exp_nat_mul] at h1
      norm_num at h1 ⊢
      linarith
    have hinv : δ₂ ≤ 32 / 3125 := by
      simp only [δ₂, Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
      linarith
    linarith
  have hsub_ev : (Finset.univ.filter fun ω => 4 ≤ R ω) ⊆
      (Finset.univ.filter fun ω => tPrinted < R ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    linarith
  have hmono := eventProb_mono p10 hsub_ev
  exact ⟨by norm_num, ht_lt, hprob11, by linarith⟩

/-! ## Section 4: ShofaR-Est Audit & Repaired Uniform Bound (`c004` + `e004`) -/

/-- **Section V.B Remark 3 (Eq. (37), p. 12) & Repaired Uniform Operator-Norm Theorem 4 / Corollary 4.1**:
1. Remark 3 (Eq. (37)): for `Δ(δ, T) = (c / (2 √T)) κ(δ)` and `ΔK_{ij}^(T) ~ SubG(c^2/(4T))`,
   `Pr[|K*_{ij} - K̂_{ij}| ≥ Δ(δ, T)] ≤ 2 δ`.
2. Repaired Uniform Dominance for Data-Dependent Minimizers: on any outcome where
   `∀ i j, |K*_{ij} - K̂_{ij}| ≤ Δ_u`, BOTH row norms `‖(K* - K̂)_i‖_2 ≤ √m Δ_u` and quadratic
   forms `|β^T (K* - K̂) β| ≤ m Δ_u ‖β‖_2^2` hold SIMULTANEOUSLY for EVERY `β ∈ ℝ^m` (including
   any `K̂`-dependent minimizer `β̂*(K̂)`!). Consequently:
   - `K* ⪰ 0 ⇒ K̂ + (m Δ_u) I ⪰ 0` (automatic convexity!), and
   - every feasible point `(β, b, ξ, t)` of uniform `ShofaR-Est` (`r₁ + √m Δ_u`, `r₂ + m Δ_u`) or
     uniform `L1-ShofaR-Est` (`r₁ + √m Δ_u`, `r₂ + m Δ_u`) is feasible for `ShofaR(K*)` (resp.
     `L1-ShofaR(K*)`) with identical objective, so `J_rob^* ≤ Ĵ_rob^{unif,*}` and
     `J_{L1-rob}^* ≤ Ĵ_{L1-rob}^{unif,*}`!
3. High-probability uniform event: with `Δ_u = (c / (2 √T)) √(2 log(2 m^2 / δ'))`, the uniform
   entrywise event `∀ i j, |K*_{ij} - K̂_{ij}| ≤ Δ_u` holds with probability at least `1 - δ'`. -/
theorem remark3_and_repaired_shofar_est_uniform :
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω) (ΔK : Ω → ℝ)
        {c δ : ℝ} {T : ℕ},
      0 < c → 0 < δ → δ ≤ 1 → 1 ≤ T →
      IsSubG p ΔK (c ^ 2 / (4 * (T : ℝ))) →
      let Δ : ℝ := (c / (2 * Real.sqrt (T : ℝ))) * kappa δ
      eventProb p (Finset.univ.filter fun ω => Δ ≤ |ΔK ω|) ≤ 2 * δ) ∧
    (∀ {m : ℕ} (y : Fin m → ℝ) (KStar KHat : Matrix (Fin m) (Fin m) ℝ) {r₁ r₂ Δu : ℝ},
      0 ≤ Δu → (∀ i, y i = 1 ∨ y i = -1) →
      (∀ i j, |KStar i j - KHat i j| ≤ Δu) →
      ((∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ KStar.mulVec v) →
        ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (KHat + ((m : ℝ) * Δu) • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec v) ∧
      (∀ β b ξ t, ShofaRFeas y KHat (r₁ + Real.sqrt (m : ℝ) * Δu) (r₂ + (m : ℝ) * Δu) β b ξ t →
        ShofaRFeas y KStar r₁ r₂ β b ξ t) ∧
      (∀ β b ξ t, L1ShofaRFeas y KHat (r₁ + Real.sqrt (m : ℝ) * Δu) (r₂ + (m : ℝ) * Δu) β b ξ t →
        L1ShofaRFeas y KStar r₁ r₂ β b ξ t)) ∧
    (∀ {m : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
        (p : FinDist Ω) (ΔK : Fin m → Fin m → Ω → ℝ) {c δ' : ℝ} {T : ℕ},
      1 ≤ m → 0 < c → 0 < δ' → δ' ≤ 1 → 1 ≤ T →
      (∀ i j, IsSubG p (ΔK i j) (c ^ 2 / (4 * (T : ℝ)))) →
      let Δu : ℝ := (c / (2 * Real.sqrt (T : ℝ))) * kappa (δ' / (2 * (m : ℝ) ^ 2))
      1 - δ' ≤ eventProb p (Finset.univ.filter fun ω => ∀ i j, |ΔK i j ω| ≤ Δu)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ _ p ΔK c δ T hc hδ0 hδ1 hT hsub Δ
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
    have hVpos : 0 < c ^ 2 / (4 * (T : ℝ)) := by positivity
    have hsqrtV : Real.sqrt (c ^ 2 / (4 * (T : ℝ))) = c / (2 * Real.sqrt (T : ℝ)) := by
      rw [Real.sqrt_div (sq_nonneg c), Real.sqrt_sq (le_of_lt hc),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have ht_eq : Real.sqrt (c ^ 2 / (4 * (T : ℝ))) * kappa δ = Δ := by
      simp only [Δ, hsqrtV]
    exact ((subG_chernoff_and_lemma1 p ΔK hVpos hsub).2 hδ0 hδ1 (le_of_eq ht_eq)).2
  · intro m y KStar KHat r₁ r₂ Δu hΔu hy hentry
    have hquad_err : ∀ v : Fin m → ℝ,
        |v ⬝ᵥ (KStar - KHat).mulVec v| ≤ (m : ℝ) * Δu * (v ⬝ᵥ v) := fun v => by
      have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      have hl1_sq : (∑ i : Fin m, |v i|) ^ 2 ≤ (m : ℝ) * (v ⬝ᵥ v) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ => (1 : ℝ)) (fun i => |v i|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at hcs
        have hvv : ∑ i : Fin m, (v i) ^ 2 = v ⬝ᵥ v :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hvv] at hcs
        exact hcs
      calc
        |v ⬝ᵥ (KStar - KHat).mulVec v|
          = |∑ i : Fin m, ∑ j : Fin m, v i * (KStar i j - KHat i j) * v j| := by
              congr 1
              simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : Fin m, |∑ j : Fin m, v i * (KStar i j - KHat i j) * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, |v i * (KStar i j - KHat i j) * v j| :=
              Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, Δu * (|v i| * |v j|) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul, abs_mul]
              have h1 := hentry i j
              have hnn : 0 ≤ |v i| * |v j| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
              nlinarith
        _ = Δu * (∑ i : Fin m, |v i|) ^ 2 := by
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
        _ ≤ Δu * ((m : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hl1_sq hΔu
        _ = (m : ℝ) * Δu * (v ⬝ᵥ v) := by ring
    have hrow_err : ∀ (i : Fin m) (β : Fin m → ℝ),
        |((KStar - KHat).mulVec β) i| ≤ Real.sqrt (m : ℝ) * Δu * Real.sqrt (∑ j : Fin m, (β j) ^ 2) :=
      fun i β => by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
          (fun _ => (1 : ℝ)) (fun j => |β j|)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, sq_abs] at hcs
        have hl1_le : ∑ j : Fin m, |β j| ≤ Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, (β j) ^ 2) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg m), Real.le_sqrt (Finset.sum_nonneg fun j _ => abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg fun j _ => sq_nonneg _))]
          exact hcs
        calc
          |((KStar - KHat).mulVec β) i|
            = |∑ j : Fin m, (KStar i j - KHat i j) * β j| := by
                simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
          _ ≤ ∑ j : Fin m, |(KStar i j - KHat i j) * β j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin m, Δu * |β j| := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hentry i j) (abs_nonneg _)
          _ = Δu * ∑ j : Fin m, |β j| := (Finset.mul_sum _ _ _).symm
          _ ≤ Δu * (Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, (β j) ^ 2)) :=
                mul_le_mul_of_nonneg_left hl1_le hΔu
          _ = Real.sqrt (m : ℝ) * Δu * Real.sqrt (∑ j : Fin m, (β j) ^ 2) := by ring
    have hl2_le_l1 : ∀ β : Fin m → ℝ, Real.sqrt (∑ j : Fin m, (β j) ^ 2) ≤ ∑ j : Fin m, |β j| :=
      fun β => l2_le_l1 β
    refine ⟨?_, ?_, ?_⟩
    · intro hpsd v
      have h1 := (abs_le.mp (hquad_err v)).2
      rw [Matrix.sub_mulVec, dotProduct_sub] at h1
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      linarith [hpsd v]
    · intro β b ξ t ⟨hξ0, hξ1, ht⟩
      refine ⟨hξ0, fun i => ?_, ?_⟩
      · have herr := (abs_le.mp (hrow_err i β)).2
        have hdiff : y i * (KHat.mulVec β i + b) - y i * (KStar.mulVec β i + b) =
            -(y i * ((KStar - KHat).mulVec β) i) := by
          simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
        have habs_y : |y i * ((KStar - KHat).mulVec β) i| = |((KStar - KHat).mulVec β) i| := by
          rw [abs_mul]; rcases hy i with h | h <;> rw [h] <;> simp
        have hle_y : -(y i * ((KStar - KHat).mulVec β) i) ≤
            Real.sqrt (m : ℝ) * Δu * Real.sqrt (∑ j : Fin m, (β j) ^ 2) := by
          have h2 := neg_le_abs (y i * ((KStar - KHat).mulVec β) i)
          rw [habs_y] at h2
          exact le_trans h2 (hrow_err i β)
        linarith [hξ1 i]
      · have h1 := (abs_le.mp (hquad_err β)).2
        rw [Matrix.sub_mulVec, dotProduct_sub] at h1
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul] at ht ⊢
        linarith
    · intro β b ξ t ⟨hξ0, hξ1, ht⟩
      refine ⟨hξ0, fun i => ?_, ?_⟩
      · have hdiff : y i * (KHat.mulVec β i + b) - y i * (KStar.mulVec β i + b) =
            -(y i * ((KStar - KHat).mulVec β) i) := by
          simp only [Matrix.sub_mulVec, Pi.sub_apply]; ring
        have habs_y : |y i * ((KStar - KHat).mulVec β) i| = |((KStar - KHat).mulVec β) i| := by
          rw [abs_mul]; rcases hy i with h | h <;> rw [h] <;> simp
        have hle_y : -(y i * ((KStar - KHat).mulVec β) i) ≤
            Real.sqrt (m : ℝ) * Δu * (∑ j : Fin m, |β j|) := by
          have h2 := neg_le_abs (y i * ((KStar - KHat).mulVec β) i)
          rw [habs_y] at h2
          exact le_trans h2 (le_trans (hrow_err i β)
            (mul_le_mul_of_nonneg_left (hl2_le_l1 β) (mul_nonneg (Real.sqrt_nonneg _) hΔu)))
        linarith [hξ1 i]
      · have h1 := (abs_le.mp (hquad_err β)).2
        rw [Matrix.sub_mulVec, dotProduct_sub] at h1
        rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul] at ht ⊢
        linarith
  · intro m Ω _ _ p ΔK c δ' T hm hc hδ0 hδ1 hT hsub Δu
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hT)
    have hδe0 : 0 < δ' / (2 * (m : ℝ) ^ 2) := by positivity
    have hδe1 : δ' / (2 * (m : ℝ) ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith)
    let bad : Fin m × Fin m → Finset Ω := fun e => Finset.univ.filter fun ω => Δu < |ΔK e.1 e.2 ω|
    have hbad_e : ∀ e : Fin m × Fin m, eventProb p (bad e) ≤ δ' / ((m : ℝ) ^ 2) := fun e => by
      have hsub_ev : bad e ⊆ Finset.univ.filter fun ω => Δu ≤ |ΔK e.1 e.2 ω| := by
        intro ω hω; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact le_of_lt hω
      have hmono := eventProb_mono p hsub_ev
      have hVpos : 0 < c ^ 2 / (4 * (T : ℝ)) := by positivity
      have hsqrtV : Real.sqrt (c ^ 2 / (4 * (T : ℝ))) = c / (2 * Real.sqrt (T : ℝ)) := by
        rw [Real.sqrt_div (sq_nonneg c), Real.sqrt_sq (le_of_lt hc),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      have ht_eq : Real.sqrt (c ^ 2 / (4 * (T : ℝ))) * kappa (δ' / (2 * (m : ℝ) ^ 2)) = Δu := by
        simp only [Δu, hsqrtV]
      have h2 := ((subG_chernoff_and_lemma1 p (ΔK e.1 e.2) hVpos (hsub e.1 e.2)).2 hδe0 hδe1
        (le_of_eq ht_eq)).2
      have hrew : 2 * (δ' / (2 * (m : ℝ) ^ 2)) = δ' / (m : ℝ) ^ 2 := by ring
      linarith
    let badAll := Finset.univ.biUnion bad
    have hbadAll_le : eventProb p badAll ≤ δ' := by
      have haux : ∀ S : Finset (Fin m × Fin m), eventProb p (S.biUnion bad) ≤ ∑ e ∈ S, eventProb p (bad e) := by
        intro S
        induction S using Finset.induction_on with
        | empty => unfold eventProb; simp
        | @insert e S he ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert he]
          have hpair : eventProb p (bad e ∪ S.biUnion bad) ≤
              eventProb p (bad e) + eventProb p (S.biUnion bad) := by
            unfold eventProb
            calc
              ∑ ω ∈ bad e ∪ S.biUnion bad, p.prob ω
                ≤ (∑ ω ∈ bad e ∪ S.biUnion bad, p.prob ω) + ∑ ω ∈ bad e ∩ S.biUnion bad, p.prob ω :=
                  le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => p.nonneg ω)
              _ = (∑ ω ∈ bad e, p.prob ω) + ∑ ω ∈ S.biUnion bad, p.prob ω := Finset.sum_union_inter
          linarith
      calc
        eventProb p badAll ≤ ∑ e : Fin m × Fin m, eventProb p (bad e) := haux Finset.univ
        _ ≤ ∑ _e : Fin m × Fin m, (δ' / (m : ℝ) ^ 2) := Finset.sum_le_sum fun e _ => hbad_e e
        _ = ((m * m : ℕ) : ℝ) * (δ' / (m : ℝ) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        _ = δ' := by push_cast; field_simp [ne_of_gt hmpos]
    have hsub_good : badAllᶜ ⊆ Finset.univ.filter fun ω => ∀ i j, |ΔK i j ω| ≤ Δu := by
      intro ω hω
      simp only [Finset.mem_compl, badAll, Finset.mem_biUnion, Finset.mem_univ, true_and,
        bad, Finset.mem_filter, not_exists, not_lt] at hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun i j => hω (i, j)
    have hcompl := eventProb_add_compl p badAll
    have hmono := eventProb_mono p hsub_good
    linarith

/-- Symmetric `T = 1` GATES measurement matrix `K̂(ω)` for the valid `(n + 1)`-point quantum kernel
`K* = (1/2) I + (1/2) J` realized by `|φ_i⟩ = (1/√2)|0⟩ + (1/√2)|i + 1⟩` in `ℂ^{n + 2}`:
off-diagonal entries `K̂_{ab}(ω) = 1/2 + radHalf(ω_{ab}) ∈ {0, 1}` are i.i.d. `Bernoulli(1/2)`
indexed by `Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}`. -/
noncomputable def symGatesNoiseMat {n : ℕ}
    (ω : Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2} → Bool) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b =>
    Fin.cases
      (Fin.cases 0 (fun j => radHalf (ω (Sum.inl j))) b)
      (fun i => Fin.cases (radHalf (ω (Sum.inl i)))
        (fun j =>
          if h : i < j then radHalf (ω (Sum.inr ⟨(i, j), h⟩))
          else if h' : j < i then radHalf (ω (Sum.inr ⟨(j, i), h'⟩))
          else 0) b)
      a

/-- **Confirmed Erratum `e004`** (Section V.B Theorem 4 Eq. (38), p. 12; Section V.C Corollary 4.1
Eq. (45), p. 14; Appendix E Proof Eqs. (E14)–(E18), p. 22):
Theorem 4 applies fixed-vector Lemma 1 to `(K* - K̂) β` and `β^T (K* - K̂) β` and concludes
`Pr[J_rob^* ≤ Ĵ_rob^*] ≥ 1 - δ₁' - δ₂'`, overlooking that the minimizer `β̂*(K̂)` depends on the
random matrix `K̂` (and that the diagonal shift `α = (c/(2√N)) κ(δ₂) + Δ(δ₂', T)` does not grow
with `m`, whereas `λ_min(K̂ - K*) = -Θ(√m / √T)`).
Using the explicit valid quantum kernel `K* = (1/2) I + (1/2) J` (`|⟨φ_a|φ_b⟩|^2 = 1/2` for `a ≠ b`,
`1` on the diagonal) and `T = 1` symmetric GATES measurements `K̂(ω) = K* + symGatesNoiseMat ω`:
1. Exact quantum kernel realizability: the unit vectors `φ_a : Fin (n + 2) → ℝ` defined by
   `φ_a(0) = 1 / 2^{1/4}`, `φ_a(a + 1) = √(1 - 1 / √2)` (else `0`) satisfy `⟨φ_a, φ_a⟩^2 = 1`
   and `⟨φ_a, φ_b⟩^2 = (1 / √2)^2 = 1/2` for all `a ≠ b`.
2. For EVERY `α ≥ 0` and `n ≥ 1` with `4 (1 + 2 α) < √n`, the `K̂`-dependent vector
   `v(ω) = (√n / 2, -E_{0, 1}, ..., -E_{0, n})` satisfies
   `Pr[v(ω)^T (K̂(ω) + α I) v(ω) < 0] ≥ 1 - 4 / √n - 8 / n`.
3. Whenever `v^T (K̂ + α I) v < 0`, for EVERY target bound `B : ℝ` (in particular `B = 0 ≤ J_rob^*`),
   BOTH `ShofaR-Est` (Eqs. (39)–(41)) and `L1-ShofaR-Est` (Eqs. (45)–(46)) admit a feasible point
   `(β, b, ξ, t)` with objective `C ∑ ξ_i + t < B` (unbounded below, violating Eq. (38) and Eq. (45))!
4. Concrete instantiation at `m = 145` (`n = 144, √n = 12`), `N = 100`, `T = 1`, `c = 1` (GATES),
   `δ₂ = δ₁' = δ₂' = 1/4`: `α = (1/(2√100)) κ(1/4) + (1/(2√1)) κ(1/4) < 1`, hence `4(1 + 2 α) < 12`
   and `Pr[ShofaR-Est & L1-ShofaR-Est unbounded below (< 0)] ≥ 11/18 > 1/2 = 1 - δ₁' - δ₂'`! -/
theorem erratum_e004_theorem4_optimizer_dependence_counterexample :
    -- 1. Valid pure-state quantum kernel realization of `K*_{aa} = 1`, `K*_{ab} = 1/2` (`a ≠ b`)
    (∀ (n : ℕ),
      let s0 : ℝ := Real.sqrt (1 / Real.sqrt 2)
      let s1 : ℝ := Real.sqrt (1 - 1 / Real.sqrt 2)
      let φ : Fin (n + 1) → Fin (n + 2) → ℝ :=
        fun a k => if k = 0 then s0 else if k = a.succ then s1 else 0
      ∀ a b : Fin (n + 1),
        (∑ k : Fin (n + 2), φ a k * φ b k) ^ 2 = if a = b then 1 else 1 / 2) ∧
    -- 2. General-`n` high-probability negative curvature witness via Markov + Chebyshev
    (∀ (n : ℕ) {α : ℝ}, 1 ≤ n → 0 ≤ α → 4 * (1 + 2 * α) < Real.sqrt (n : ℝ) →
      let ι := Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}
      let dist := finProdDist (fun _ : ι => fairBoolDist)
      let KStar : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun a b => if a = b then 1 else 1 / 2
      let KHat : (ι → Bool) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        fun ω => KStar + symGatesNoiseMat ω
      let v : (ι → Bool) → Fin (n + 1) → ℝ :=
        fun ω => Fin.cases (Real.sqrt (n : ℝ) / 2) (fun j => -radHalf (ω (Sum.inl j)))
      1 - 4 / Real.sqrt (n : ℝ) - 8 / (n : ℝ) ≤
        eventProb dist (Finset.univ.filter fun ω =>
          v ω ⬝ᵥ (KHat ω + α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).mulVec (v ω) < 0)) ∧
    -- 3. Negative quadratic form implies unbounded-below feasible objectives for ShofaR-Est & L1-ShofaR-Est
    (∀ {m : ℕ} {C r₁ α : ℝ} (y : Fin m → ℝ) (KHat : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
      0 ≤ C → 0 ≤ r₁ →
      v ⬝ᵥ (KHat + α • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec v < 0 →
      ∀ B : ℝ, ∃ β b ξ t,
        ShofaRFeas y KHat r₁ α β b ξ t ∧ L1ShofaRFeas y KHat r₁ α β b ξ t ∧
        C * (∑ i, ξ i) + t < B) ∧
    -- 4. Concrete instantiation at `m = 145` (`n = 144`), `N = 100`, `T = 1`, `c = 1`, `δ₂ = δ₁' = δ₂' = 1/4`
    (let α : ℝ := (1 / (2 * Real.sqrt 100)) * kappa (1 / 4) + (1 / (2 * Real.sqrt 1)) * kappa (1 / 4)
     0 ≤ α ∧ 4 * (1 + 2 * α) < Real.sqrt (144 : ℝ) ∧
     (1 / 2 : ℝ) < 1 - 4 / Real.sqrt (144 : ℝ) - 8 / (144 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n s0 s1 φ a b
    have hrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1rt2 : 1 / Real.sqrt 2 ≤ 1 := by
      rw [div_le_one hrt2]
      have : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      exact this
    have hs0_sq : s0 ^ 2 = 1 / Real.sqrt 2 := Real.sq_sqrt (by positivity)
    have hs1_sq : s1 ^ 2 = 1 - 1 / Real.sqrt 2 := Real.sq_sqrt (by linarith)
    have hsum : ∑ k : Fin (n + 2), φ a k * φ b k = if a = b then 1 else 1 / Real.sqrt 2 := by
      rw [Fin.sum_univ_succ]
      simp only [φ, ↓reduceIte]
      have htail : ∑ i : Fin (n + 1),
          (if i.succ = (0 : Fin (n + 2)) then s0 else if i.succ = a.succ then s1 else 0) *
          (if i.succ = (0 : Fin (n + 2)) then s0 else if i.succ = b.succ then s1 else 0) =
          if a = b then s1 ^ 2 else 0 := by
        have hpt : ∀ i : Fin (n + 1),
            (if i.succ = (0 : Fin (n + 2)) then s0 else if i.succ = a.succ then s1 else 0) *
            (if i.succ = (0 : Fin (n + 2)) then s0 else if i.succ = b.succ then s1 else 0) =
            if i = a then (if a = b then s1 ^ 2 else 0) else 0 := fun i => by
          simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj]
          by_cases hia : i = a
          · subst hia
            by_cases hab : i = b <;> simp [hab, sq]
          · simp [hia]
        simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [htail]
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]
        have : s0 * s0 = s0 ^ 2 := by ring
        linarith
      · simp only [hab, ↓reduceIte, add_zero]
        have : s0 * s0 = s0 ^ 2 := by ring
        linarith
    rw [hsum]
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · intro n α hn hα hthresh ι dist KStar KHat v
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    let a0 : ℝ := Real.sqrt (n : ℝ) / 2
    -- Decompose `v^T (KHat + α I) v = (1/2 + α)(n/2) - n^{3/2}/4 + R₁ + R₂`
    let R₁ : (ι → Bool) → ℝ := fun ω => (1 / 2) * (a0 - ∑ j : Fin n, radHalf (ω (Sum.inl j))) ^ 2
    let R₂ : (ι → Bool) → ℝ := fun ω =>
      2 * ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        radHalf (ω (Sum.inl p.1.1)) * radHalf (ω (Sum.inl p.1.2)) * radHalf (ω (Sum.inr p))
    have hrad_sq : ∀ b : Bool, (radHalf b) ^ 2 = 1 / 4 := fun b => by cases b <;> norm_num [radHalf]
    have hrad_mul : ∀ b : Bool, radHalf b * radHalf b = 1 / 4 := fun b => by cases b <;> norm_num [radHalf]
    have hquad_decomp : ∀ ω : ι → Bool,
        v ω ⬝ᵥ (KHat ω + α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).mulVec (v ω) =
          (1 / 2 + α) * ((n : ℝ) / 2) - (n : ℝ) * Real.sqrt (n : ℝ) / 4 + R₁ ω + R₂ ω := by
      intro ω
      have hv_norm : v ω ⬝ᵥ v ω = (n : ℝ) / 2 := by
        simp only [dotProduct, Fin.sum_univ_succ, v, Fin.cases_zero, Fin.cases_succ, neg_mul_neg]
        simp_rw [hrad_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have ha0 : (Real.sqrt (n : ℝ) / 2) * (Real.sqrt (n : ℝ) / 2) = (n : ℝ) / 4 := by
          rw [← sq, div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
        linarith
      have hv_sum : ∑ a : Fin (n + 1), v ω a = a0 - ∑ j : Fin n, radHalf (ω (Sum.inl j)) := by
        rw [Fin.sum_univ_succ]
        simp only [v, a0, Fin.cases_zero, Fin.cases_succ, Finset.sum_neg_distrib, sub_eq_add_neg]
      have hKStar_q : v ω ⬝ᵥ KStar.mulVec (v ω) = (1 / 2) * (v ω ⬝ᵥ v ω) + R₁ ω := by
        have h1 : ∀ a b : Fin (n + 1), KStar a b = (1 / 2) * (if a = b then (1 : ℝ) else 0) + 1 / 2 :=
          fun a b => by simp only [KStar, Matrix.of_apply]; split_ifs <;> norm_num
        calc
          v ω ⬝ᵥ KStar.mulVec (v ω)
            = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), v ω a * KStar a b * v ω b := by
                simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
                ((1 / 2) * (if a = b then v ω a * v ω b else 0) + (1 / 2) * (v ω a * v ω b)) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                rw [h1 a b]; split_ifs <;> ring
          _ = (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (1 / 2) * (if a = b then v ω a * v ω b else 0)) +
              (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), (1 / 2) * (v ω a * v ω b)) := by
                simp_rw [Finset.sum_add_distrib]
          _ = (1 / 2) * (v ω ⬝ᵥ v ω) + (1 / 2) * (∑ a : Fin (n + 1), v ω a) ^ 2 := by
                congr 1
                · simp_rw [← Finset.mul_sum]
                  congr 1
                  simp only [dotProduct]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp
                · rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
          _ = (1 / 2) * (v ω ⬝ᵥ v ω) + R₁ ω := by rw [hv_sum]
      have hNoise_q : v ω ⬝ᵥ (symGatesNoiseMat ω).mulVec (v ω) =
          -((n : ℝ) * Real.sqrt (n : ℝ) / 4) + R₂ ω := by
        have hstep : v ω ⬝ᵥ (symGatesNoiseMat ω).mulVec (v ω) =
            ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), v ω a * symGatesNoiseMat ω a b * v ω b := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hstep, Fin.sum_univ_succ]
        simp only [Fin.sum_univ_succ, v, symGatesNoiseMat, Matrix.of_apply, Fin.cases_zero,
          Fin.cases_succ, mul_zero, zero_mul, zero_add]
        -- Row `0` + Col `0` contribution: `-2 * a0 * ∑ j, (radHalf _)^2 = -n √n / 4`
        have hrow0 : ∑ j : Fin n, a0 * radHalf (ω (Sum.inl j)) * -radHalf (ω (Sum.inl j)) =
            -(a0 * ((n : ℝ) / 4)) := by
          have hpt : ∀ j : Fin n, a0 * radHalf (ω (Sum.inl j)) * -radHalf (ω (Sum.inl j)) =
              -(a0 / 4) := fun j => by
            calc
              a0 * radHalf (ω (Sum.inl j)) * -radHalf (ω (Sum.inl j))
                = -a0 * (radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl j))) := by ring
              _ = -(a0 / 4) := by rw [hrad_mul]; ring
          simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        have hcol0 : ∑ i : Fin n, -radHalf (ω (Sum.inl i)) * radHalf (ω (Sum.inl i)) * a0 =
            -(a0 * ((n : ℝ) / 4)) := by
          have hpt : ∀ i : Fin n, -radHalf (ω (Sum.inl i)) * radHalf (ω (Sum.inl i)) * a0 =
              -(a0 / 4) := fun i => by
            calc
              -radHalf (ω (Sum.inl i)) * radHalf (ω (Sum.inl i)) * a0
                = -a0 * (radHalf (ω (Sum.inl i)) * radHalf (ω (Sum.inl i))) := by ring
              _ = -(a0 / 4) := by rw [hrad_mul]; ring
          simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        -- Block `(i, j)` for `i, j : Fin n` equals `R₂ ω`!
        have hblock : ∑ i : Fin n, ∑ j : Fin n,
            -radHalf (ω (Sum.inl i)) *
              (if h : i < j then radHalf (ω (Sum.inr ⟨(i, j), h⟩))
               else if h' : j < i then radHalf (ω (Sum.inr ⟨(j, i), h'⟩))
               else 0) * -radHalf (ω (Sum.inl j)) = R₂ ω := by
          let G : Fin n × Fin n → ℝ := fun e =>
            if h : e.1 < e.2 then radHalf (ω (Sum.inl e.1)) * radHalf (ω (Sum.inl e.2)) * radHalf (ω (Sum.inr ⟨e, h⟩))
            else if h' : e.2 < e.1 then radHalf (ω (Sum.inl e.2)) * radHalf (ω (Sum.inl e.1)) * radHalf (ω (Sum.inr ⟨(e.2, e.1), h'⟩))
            else 0
          have hrew : ∑ i : Fin n, ∑ j : Fin n,
              -radHalf (ω (Sum.inl i)) *
                (if h : i < j then radHalf (ω (Sum.inr ⟨(i, j), h⟩))
                 else if h' : j < i then radHalf (ω (Sum.inr ⟨(j, i), h'⟩))
                 else 0) * -radHalf (ω (Sum.inl j)) = ∑ e : Fin n × Fin n, G e := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            simp only [G]
            split_ifs <;> ring
          rw [hrew]
          let Slt := Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2
          let Seq := Finset.univ.filter fun e : Fin n × Fin n => e.1 = e.2
          let Sgt := Finset.univ.filter fun e : Fin n × Fin n => e.2 < e.1
          have hdisj1 : Disjoint Slt Seq := Finset.disjoint_filter.mpr fun e _ h1 h2 => ne_of_lt h1 h2
          have hdisj2 : Disjoint (Slt ∪ Seq) Sgt := by
            rw [Finset.disjoint_left]; intro e he1 he2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Slt, Seq, Sgt] at he1 he2
            rcases he1 with h | h
            · exact lt_asymm h he2
            · rw [h] at he2; exact lt_irrefl _ he2
          have huniv : Slt ∪ Seq ∪ Sgt = Finset.univ := by
            ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Slt, Seq, Sgt]
            rcases lt_trichotomy e.1 e.2 with h | h | h
            · left; left; exact h
            · left; right; exact h
            · right; exact h
          rw [← huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
          have heq0 : ∑ e ∈ Seq, G e = 0 := by
            refine Finset.sum_eq_zero fun e he => ?_
            simp only [Seq, Finset.mem_filter, Finset.mem_univ, true_and] at he
            simp [G, he]
          have hgt_eq : ∑ e ∈ Sgt, G e = ∑ e ∈ Slt, G e := by
            refine Finset.sum_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
            · intro e he; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
            · intro a _ b _ hab; cases a; cases b; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2 hab.1
            · intro b hb; refine ⟨(b.2, b.1), ?_, rfl⟩
              simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
            · intro e he
              simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and] at he
              have hnot : ¬ e.1 < e.2 := lt_asymm he
              simp only [G, hnot, he, ↓reduceDIte]
          have hlt_eq : ∑ e ∈ Slt, G e = ∑ p : {p : Fin n × Fin n // p.1 < p.2},
              radHalf (ω (Sum.inl p.1.1)) * radHalf (ω (Sum.inl p.1.2)) * radHalf (ω (Sum.inr p)) := by
            refine (Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_).symm
            · intro p _; simp [Slt, p.2]
            · intro a _ b _ hab; exact Subtype.ext hab
            · intro b hb; simp only [Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hb
              exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
            · intro p _; simp only [G, p.2, ↓reduceDIte]
          rw [heq0, add_zero, hgt_eq, hlt_eq]
          simp only [R₂]; ring
        rw [Finset.sum_add_distrib, hrow0, hcol0, hblock]
        simp only [a0]; ring
      rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hKStar_q, hNoise_q, hv_norm]
      ring
    -- Moment 1: `E[R₁] = n / 4`
    have hE_R1 : dist.expect R₁ = (n : ℝ) / 4 := by
      have hexp : ∀ ω : ι → Bool, R₁ ω =
          (1 / 2) * a0 ^ 2 - a0 * (∑ j : Fin n, radHalf (ω (Sum.inl j))) +
            (1 / 2) * ∑ j : Fin n, ∑ k : Fin n, radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k)) := fun ω => by
        simp only [R₁]
        rw [sub_sq, sq (∑ j : Fin n, radHalf (ω (Sum.inl j))), Finset.sum_mul_sum]
        ring
      have h1 : dist.expect (fun ω => ∑ j : Fin n, radHalf (ω (Sum.inl j))) = 0 := by
        unfold FinDist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hzero := finProdDist_fair_rad_mul_indep (Sum.inl j : ι) (fun _ => (1 : ℝ)) (fun _ => rfl)
        simpa only [FinDist.expect, mul_one] using hzero
      have h2 : dist.expect (fun ω => ∑ j : Fin n, ∑ k : Fin n,
          radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k))) = (n : ℝ) / 4 := by
        unfold FinDist.expect
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hrow : ∀ j : Fin n,
            ∑ ω : ι → Bool, dist.prob ω * ∑ k : Fin n, radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k)) =
              1 / 4 := fun j => by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single j]
          · simp_rw [hrad_mul, ← Finset.sum_mul, dist.sum_one, one_mul]
          · intro k _ hkj
            have hne_sum : (Sum.inl k : ι) ≠ Sum.inl j := fun h => hkj (Sum.inl.inj h)
            have hzero := finProdDist_fair_rad_mul_indep (Sum.inl j : ι)
              (fun ω => radHalf (ω (Sum.inl k)))
              (fun ω => by simp [Function.update, hne_sum])
            exact hzero
          · intro h; exact absurd (Finset.mem_univ _) h
        have hstep : ∑ j : Fin n, ∑ ω : ι → Bool, ∑ k : Fin n,
            dist.prob ω * (radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k))) =
            ∑ j : Fin n, ∑ ω : ι → Bool,
              dist.prob ω * ∑ k : Fin n, radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm
        rw [hstep, Finset.sum_congr rfl fun j _ => hrow j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have htot : dist.expect R₁ = (1 / 2) * a0 ^ 2 -
          a0 * dist.expect (fun ω => ∑ j : Fin n, radHalf (ω (Sum.inl j))) +
          (1 / 2) * dist.expect (fun ω => ∑ j : Fin n, ∑ k : Fin n,
            radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k))) := by
        unfold FinDist.expect
        calc
          ∑ ω : ι → Bool, dist.prob ω * R₁ ω
            = (∑ ω : ι → Bool, dist.prob ω * ((1 / 2) * a0 ^ 2)) -
              (∑ ω : ι → Bool, dist.prob ω * (a0 * ∑ j : Fin n, radHalf (ω (Sum.inl j)))) +
              (∑ ω : ι → Bool, dist.prob ω * ((1 / 2) * ∑ j : Fin n, ∑ k : Fin n,
                radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k)))) := by
                  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun ω _ => ?_
                  rw [hexp ω]; ring
          _ = (1 / 2) * a0 ^ 2 -
              a0 * (∑ ω : ι → Bool, dist.prob ω * ∑ j : Fin n, radHalf (ω (Sum.inl j))) +
              (1 / 2) * (∑ ω : ι → Bool, dist.prob ω * ∑ j : Fin n, ∑ k : Fin n,
                radHalf (ω (Sum.inl j)) * radHalf (ω (Sum.inl k))) := by
                  congr 1
                  · congr 1
                    · rw [← Finset.sum_mul, dist.sum_one, one_mul]
                    · rw [Finset.mul_sum]
                      exact Finset.sum_congr rfl fun ω _ => by ring
                  · rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun ω _ => by ring
      rw [htot, h1, h2]
      have ha0 : a0 ^ 2 = (n : ℝ) / 4 := by
        simp only [a0]; rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
      linarith
    -- Moment 2: `E[R₂^2] ≤ n^2 / 32`
    have hE_R2sq : dist.expect (fun ω => (R₂ ω) ^ 2) ≤ (n : ℝ) ^ 2 / 32 := by
      let P := {p : Fin n × Fin n // p.1 < p.2}
      let term : P → (ι → Bool) → ℝ := fun p ω =>
        radHalf (ω (Sum.inl p.1.1)) * radHalf (ω (Sum.inl p.1.2)) * radHalf (ω (Sum.inr p))
      have hR2sq : ∀ ω : ι → Bool, (R₂ ω) ^ 2 =
          4 * ∑ p : P, ∑ q : P, term p ω * term q ω := fun ω => by
        simp only [R₂, term]
        rw [mul_pow, sq (∑ p : P, _), Finset.sum_mul_sum]
        ring
      have hcross : ∀ p q : P, dist.expect (fun ω => term p ω * term q ω) =
          if p = q then 1 / 64 else 0 := fun p q => by
        by_cases hpq : p = q
        · subst hpq
          simp only [↓reduceIte]
          have hpt : ∀ ω : ι → Bool, term p ω * term p ω = 1 / 64 := fun ω => by
            simp only [term]
            have h1 := hrad_mul (ω (Sum.inl p.1.1))
            have h2 := hrad_mul (ω (Sum.inl p.1.2))
            have h3 := hrad_mul (ω (Sum.inr p))
            calc
              (radHalf (ω (Sum.inl p.1.1)) * radHalf (ω (Sum.inl p.1.2)) * radHalf (ω (Sum.inr p))) *
                  (radHalf (ω (Sum.inl p.1.1)) * radHalf (ω (Sum.inl p.1.2)) * radHalf (ω (Sum.inr p)))
                = (radHalf (ω (Sum.inl p.1.1)) * radHalf (ω (Sum.inl p.1.1))) *
                    (radHalf (ω (Sum.inl p.1.2)) * radHalf (ω (Sum.inl p.1.2))) *
                    (radHalf (ω (Sum.inr p)) * radHalf (ω (Sum.inr p))) := by ring
              _ = (1 / 4) * (1 / 4) * (1 / 4) := by rw [h1, h2, h3]
              _ = 1 / 64 := by norm_num
          unfold FinDist.expect
          simp_rw [hpt, ← Finset.sum_mul, dist.sum_one, one_mul]
        · simp only [hpq, ↓reduceIte]
          let g : (ι → Bool) → ℝ := fun ω =>
            radHalf (ω (Sum.inl p.1.1)) * radHalf (ω (Sum.inl p.1.2)) * term q ω
          have hrew : (fun ω : ι → Bool => term p ω * term q ω) =
              (fun ω => radHalf (ω (Sum.inr p)) * g ω) := by
            ext ω; simp only [term, g]; ring
          rw [hrew]
          exact finProdDist_fair_rad_mul_indep (Sum.inr p : ι) g fun ω => by
            have hne1 : (Sum.inl p.1.1 : ι) ≠ Sum.inr p := by simp
            have hne2 : (Sum.inl p.1.2 : ι) ≠ Sum.inr p := by simp
            have hne3 : (Sum.inl q.1.1 : ι) ≠ Sum.inr p := by simp
            have hne4 : (Sum.inl q.1.2 : ι) ≠ Sum.inr p := by simp
            have hne5 : (Sum.inr q : ι) ≠ Sum.inr p := by
              intro h; exact hpq (Sum.inr.inj h).symm
            simp [g, term, Function.update, hne1, hne2, hne3, hne4, hne5]
      have htot : dist.expect (fun ω => (R₂ ω) ^ 2) =
          4 * ((Fintype.card P : ℝ) * (1 / 64)) := by
        have h1 : ∑ ω : ι → Bool, dist.prob ω * ∑ p : P, ∑ q : P, term p ω * term q ω =
            ∑ p : P, ∑ q : P, dist.expect (fun ω => term p ω * term q ω) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
          rfl
        unfold FinDist.expect
        calc
          ∑ ω : ι → Bool, dist.prob ω * (R₂ ω) ^ 2
            = 4 * ∑ ω : ι → Bool, dist.prob ω * ∑ p : P, ∑ q : P, term p ω * term q ω := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ω _ => ?_
                rw [hR2sq ω]; ring
          _ = 4 * ∑ p : P, ∑ q : P, dist.expect (fun ω => term p ω * term q ω) := by rw [h1]
          _ = 4 * ((Fintype.card P : ℝ) * (1 / 64)) := by
                congr 1
                have hinner : ∀ x : P, (∑ x₁ : P, if x = x₁ then (1 / 64 : ℝ) else 0) = 1 / 64 := fun x => by
                  rw [Finset.sum_eq_single x]
                  · simp
                  · intro y _ hxy; simp [Ne.symm hxy]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hcross, hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      -- Count `card P ≤ n^2 / 2` (in fact `2 * card P ≤ n^2` via `Slt ∪ Sgt ⊆ Fin n × Fin n`)
      have hcardP : 2 * (Fintype.card P : ℝ) ≤ (n : ℝ) ^ 2 := by
        let Slt := Finset.univ.filter fun e : Fin n × Fin n => e.1 < e.2
        let Sgt := Finset.univ.filter fun e : Fin n × Fin n => e.2 < e.1
        have hdisj : Disjoint Slt Sgt :=
          Finset.disjoint_filter.mpr fun e _ h1 h2 => lt_asymm h1 h2
        have hcard_eq : Sgt.card = Slt.card := by
          refine Finset.card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
          · intro e he; simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
          · intro a _ b _ hab; cases a; cases b; simp only [Prod.mk.injEq] at hab; exact Prod.ext hab.2 hab.1
          · intro b hb; refine ⟨(b.2, b.1), ?_, rfl⟩
            simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb
        have hP_eq : Fintype.card P = Slt.card := by
          rw [Fintype.card_subtype]
        have hle_nat : 2 * Fintype.card P ≤ n * n := by
          have hsub : (Slt ∪ Sgt).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
            Finset.card_le_univ _
          rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin] at hsub
          omega
        have hle_real : ((2 * Fintype.card P : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hle_nat
        push_cast at hle_real
        linarith
      rw [htot]
      linarith
    -- Apply Markov to `R₁` and Chebyshev to `R₂` at threshold `n √n / 16`!
    let T0 : ℝ := (n : ℝ) * Real.sqrt (n : ℝ) / 16
    have hT0_pos : 0 < T0 := by positivity
    let B1 := Finset.univ.filter fun ω : ι → Bool => T0 ≤ R₁ ω
    let B2 := Finset.univ.filter fun ω : ι → Bool => T0 ^ 2 ≤ (R₂ ω) ^ 2
    have hB1 : eventProb dist B1 ≤ 4 / Real.sqrt (n : ℝ) := by
      have hm := markov_finDist_nonneg dist R₁ (fun ω => by positivity) hT0_pos
      rw [hE_R1] at hm
      have heq : ((n : ℝ) / 4) / T0 = 4 / Real.sqrt (n : ℝ) := by
        simp only [T0]; field_simp [ne_of_gt hn_pos, ne_of_gt hsrtn_pos]; ring
      linarith
    have hB2 : eventProb dist B2 ≤ 8 / (n : ℝ) := by
      have hm := markov_finDist_nonneg dist (fun ω => (R₂ ω) ^ 2) (fun ω => sq_nonneg _) (sq_pos_of_pos hT0_pos)
      have h1 : dist.expect (fun ω => (R₂ ω) ^ 2) / T0 ^ 2 ≤ ((n : ℝ) ^ 2 / 32) / T0 ^ 2 :=
        div_le_div_of_nonneg_right hE_R2sq (le_of_lt (sq_pos_of_pos hT0_pos))
      have heq : ((n : ℝ) ^ 2 / 32) / T0 ^ 2 = 8 / (n : ℝ) := by
        simp only [T0]
        rw [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        field_simp [ne_of_gt hn_pos]; ring
      linarith
    have hunion : eventProb dist (B1 ∪ B2) ≤ eventProb dist B1 + eventProb dist B2 := by
      unfold eventProb
      calc
        ∑ ω ∈ B1 ∪ B2, dist.prob ω ≤ (∑ ω ∈ B1 ∪ B2, dist.prob ω) + ∑ ω ∈ B1 ∩ B2, dist.prob ω :=
          le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => dist.nonneg ω)
        _ = (∑ ω ∈ B1, dist.prob ω) + ∑ ω ∈ B2, dist.prob ω := Finset.sum_union_inter
    have hsub_good : (B1 ∪ B2)ᶜ ⊆ Finset.univ.filter fun ω =>
        v ω ⬝ᵥ (KHat ω + α • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).mulVec (v ω) < 0 := by
      intro ω hω
      simp only [Finset.mem_compl, Finset.mem_union, B1, B2, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_le] at hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hquad_decomp ω]
      have hR2_lt : R₂ ω < T0 := by
        by_contra hge; push Not at hge
        have : T0 ^ 2 ≤ (R₂ ω) ^ 2 := pow_le_pow_left₀ (le_of_lt hT0_pos) hge 2
        linarith [hω.2]
      have hneg_lead : (1 / 2 + α) * ((n : ℝ) / 2) - (n : ℝ) * Real.sqrt (n : ℝ) / 8 < 0 := by
        nlinarith [hthresh, hn_pos]
      have hsum_T : T0 + T0 = (n : ℝ) * Real.sqrt (n : ℝ) / 8 := by simp only [T0]; ring
      linarith [hω.1, hR2_lt]
    have hcompl := eventProb_add_compl dist (B1 ∪ B2)
    have hmono := eventProb_mono dist hsub_good
    linarith
  · intro m C r₁ α y KHat v hC hr₁ hneg B
    set q : ℝ := v ⬝ᵥ (KHat + α • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec v
    have hq_pos : 0 < -q := by linarith
    -- Linear growth bound `L` on `C * ∑ ξ_i` for `β = s • v` (`s ≥ 0`), `b = 0`
    let A : ℝ := C * ∑ i : Fin m, (r₁ * (∑ j : Fin m, |v j|) + |y i * KHat.mulVec v i|)
    have hA_nn : 0 ≤ A := mul_nonneg hC (Finset.sum_nonneg fun i _ =>
      add_nonneg (mul_nonneg hr₁ (Finset.sum_nonneg fun j _ => abs_nonneg _)) (abs_nonneg _))
    let s : ℝ := max 1 ((2 * (A + C * (m : ℝ) + |B| + 1)) / (-q))
    have hs1 : 1 ≤ s := le_max_left _ _
    have hs_pos : 0 < s := by linarith
    have hs_ge : 2 * (A + C * (m : ℝ) + |B| + 1) / (-q) ≤ s := le_max_right _ _
    let β : Fin m → ℝ := fun j => s * v j
    let ξ : Fin m → ℝ := fun i => 1 + s * (r₁ * (∑ j : Fin m, |v j|) + |y i * KHat.mulVec v i|)
    let t : ℝ := (1 / 2) * s ^ 2 * q
    have hβ_l1 : ∑ j : Fin m, |β j| = s * ∑ j : Fin m, |v j| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by simp only [β, abs_mul, abs_of_pos hs_pos]
    have hβ_mv : ∀ i : Fin m, KHat.mulVec β i = s * KHat.mulVec v i := fun i => by
      simp only [Matrix.mulVec, dotProduct, β, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hβ_quad : (1 / 2) * (β ⬝ᵥ (KHat + α • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec β) = t := by
      have h1 : β ⬝ᵥ (KHat + α • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVec β = s ^ 2 * q := by
        simp only [q, dotProduct, Matrix.mulVec, β, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1]; simp only [t]; ring
    have hl1_feas : L1ShofaRFeas y KHat r₁ α β 0 ξ t := by
      refine ⟨fun i => ?_, fun i => ?_, le_of_eq hβ_quad⟩
      · simp only [ξ]
        have : 0 ≤ s * (r₁ * (∑ j : Fin m, |v j|) + |y i * KHat.mulVec v i|) :=
          mul_nonneg (le_of_lt hs_pos)
            (add_nonneg (mul_nonneg hr₁ (Finset.sum_nonneg fun j _ => abs_nonneg _)) (abs_nonneg _))
        linarith
      · rw [hβ_l1, hβ_mv i, add_zero]
        have hneg_le : -(y i * (s * KHat.mulVec v i)) ≤ s * |y i * KHat.mulVec v i| := by
          have : -(y i * (s * KHat.mulVec v i)) = s * (-(y i * KHat.mulVec v i)) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (le_of_lt hs_pos)
        simp only [ξ]; linarith
    have hl2_feas : ShofaRFeas y KHat r₁ α β 0 ξ t := by
      refine ⟨hl1_feas.1, fun i => ?_, hl1_feas.2.2⟩
      have hnorm : Real.sqrt (∑ j : Fin m, (β j) ^ 2) ≤ ∑ j : Fin m, |β j| := l2_le_l1 β
      have hmul : r₁ * Real.sqrt (∑ j : Fin m, (β j) ^ 2) ≤ r₁ * (∑ j : Fin m, |β j|) :=
        mul_le_mul_of_nonneg_left hnorm hr₁
      linarith [hl1_feas.2.1 i]
    have hobj_lt : C * (∑ i : Fin m, ξ i) + t < B := by
      have hsum_ξ : C * (∑ i : Fin m, ξ i) = C * (m : ℝ) + s * A := by
        simp only [ξ, A, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        ring
      have hquad_neg : (1 / 2) * s ^ 2 * (-q) ≥ s * (A + C * (m : ℝ) + |B| + 1) := by
        have hmul : 2 * (A + C * (m : ℝ) + |B| + 1) ≤ s * (-q) := (div_le_iff₀ hq_pos).mp hs_ge
        nlinarith [hs_pos]
      have hCm : 0 ≤ C * (m : ℝ) := mul_nonneg hC (Nat.cast_nonneg m)
      have hlin_bound : C * (m : ℝ) + s * A ≤ s * (A + C * (m : ℝ)) := by nlinarith [hs1, hCm]
      have hB_le : -|B| ≤ B := neg_abs_le B
      rw [hsum_ξ]; simp only [t]
      nlinarith [hs1, abs_nonneg B]
    exact ⟨β, 0, ξ, t, hl2_feas, hl1_feas, hobj_lt⟩
  · intro α
    have hα_nn : 0 ≤ α := by
      simp only [α, kappa]
      positivity
    have hrt100 : Real.sqrt (100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hrt144 : Real.sqrt (144 : ℝ) = 12 := by
      rw [show (144 : ℝ) = 12 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlog2_lt : Real.log 2 < 4 / 5 := by
      have he : (2 : ℝ) < Real.exp (4 / 5) := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5) 3
        norm_num [Finset.sum_range_succ, Nat.factorial] at hs
        linarith
      calc
        Real.log 2 < Real.log (Real.exp (4 / 5)) := Real.log_lt_log (by norm_num) he
        _ = 4 / 5 := Real.log_exp _
    have hα_lt1 : α < 1 := by
      have hα_eq : α = (11 / 20 : ℝ) * kappa (1 / 4) := by
        simp only [α, hrt100, Real.sqrt_one]; ring
      have hlog4 : Real.log (1 / (1 / 4 : ℝ)) = 2 * Real.log 2 := by
        rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
      have hsq : α ^ 2 < 1 := by
        rw [hα_eq, mul_pow]
        unfold kappa
        rw [hlog4, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (2 * Real.log 2))]
        nlinarith [hlog2_lt]
      nlinarith [hα_nn]
    rw [hrt144]
    exact ⟨hα_nn, by linarith, by norm_num⟩

/-! ## Section 5: Precise Kernel Estimation & Appendix G Device Noise (`c005` + `e005`) -/

/-- Depolarizing quantum channel `D_λ[ρ] = (1 - λ) ρ + (λ / d) I` (Appendix G Eq. (G1), p. 23). -/
noncomputable def depolChannel {d : ℕ} (lam : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ((1 - lam : ℝ) : ℂ) • ρ + ((lam / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- Spectral shift `shift(K̂) = K̂ - min(0, κ_min) I` (Appendix G Eqs. (G4)–(G5), p. 23). -/
noncomputable def spectralShift {m : ℕ} (KHat : Matrix (Fin m) (Fin m) ℝ) (κMin : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if κMin < 0 then KHat - κMin • (1 : Matrix (Fin m) (Fin m) ℝ) else KHat

/-- **Repaired Appendix F Theorem 5 (Eqs. (F1)–(F2)) & Repaired Appendix G Device Noise / Spectral
Shift (Eqs. (G1), (G4)–(G5))**:
1. Repaired Theorem 5 (with the missing factor `2` inside `log`): for `m_sv ≥ 1`, `M ≥ 1`, `ε > 0`,
   `δ ∈ (0, 1]`, `c > 0`, `N ≥ 1`, if each entry `ΔK_{ij}` is `SubG(c^2 / (4 N))` and
   `N ≥ (c^2 / (2 ε^2)) * m_sv * M * log(2 * m_sv * M / δ)`, then
   `Pr[∑_{i, j} (ΔK_{ij})^2 ≤ ε^2] ≥ 1 - δ`!
2. Repaired Appendix G Depolarizing Trace Formula (correcting Eq. (G2) from Eq. (G1)):
   for `d ≥ 1` and trace-1 matrices `ρ_i, ρ_j : Matrix (Fin d) (Fin d) ℂ`,
   `Tr[D_{λ_i}[ρ_i] * D_{λ_j}[ρ_j]] = (1 - λ_i)(1 - λ_j) Tr[ρ_i * ρ_j] + (1 - (1 - λ_i)(1 - λ_j)) / d`,
   with exact linear bias-mitigation inversion whenever `(1 - λ_i)(1 - λ_j) ≠ 0`.
3. Appendix G Spectral Shift PSD (Eqs. (G4)–(G5)): for any real symmetric matrix `K̂` satisfying
   `∀ v, κ_min (v ⬝ᵥ v) ≤ v ⬝ᵥ K̂.mulVec v`, `spectralShift K̂ κ_min` is symmetric and positive
   semidefinite (`∀ v, 0 ≤ v ⬝ᵥ (spectralShift K̂ κ_min).mulVec v`). -/
theorem repaired_theorem5_and_appendixG_depolarizing_shift :
    (∀ {mSv M N : ℕ} {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
        (p : FinDist Ω) (ΔK : Fin mSv → Fin M → Ω → ℝ) {c ε δ : ℝ},
      1 ≤ mSv → 1 ≤ M → 1 ≤ N → 0 < c → 0 < ε → 0 < δ → δ ≤ 1 →
      (∀ i j, IsSubG p (ΔK i j) (c ^ 2 / (4 * (N : ℝ)))) →
      (N : ℝ) ≥ (c ^ 2 / (2 * ε ^ 2)) * (mSv : ℝ) * (M : ℝ) *
        Real.log (2 * (mSv : ℝ) * (M : ℝ) / δ) →
      1 - δ ≤ eventProb p (Finset.univ.filter fun ω =>
        ∑ i : Fin mSv, ∑ j : Fin M, (ΔK i j ω) ^ 2 ≤ ε ^ 2)) ∧
    (∀ {d : ℕ}, 1 ≤ d → ∀ (ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ) (lam₁ lam₂ : ℝ),
      ρ₁.trace = 1 → ρ₂.trace = 1 →
      let Kdev := (depolChannel lam₁ ρ₁ * depolChannel lam₂ ρ₂).trace
      let s := (1 - lam₁) * (1 - lam₂)
      Kdev = (s : ℂ) * (ρ₁ * ρ₂).trace + (((1 - s) / (d : ℝ) : ℝ) : ℂ) ∧
      (s ≠ 0 → (ρ₁ * ρ₂).trace = (Kdev - (((1 - s) / (d : ℝ) : ℝ) : ℂ)) / (s : ℂ))) ∧
    (∀ {m : ℕ} (KHat : Matrix (Fin m) (Fin m) ℝ) (κMin : ℝ),
      KHatᵀ = KHat → (∀ v : Fin m → ℝ, κMin * (v ⬝ᵥ v) ≤ v ⬝ᵥ KHat.mulVec v) →
      (spectralShift KHat κMin)ᵀ = spectralShift KHat κMin ∧
      ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (spectralShift KHat κMin).mulVec v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro mSv M N Ω _ _ p ΔK c ε δ hmSv hM hN hc hε hδ0 hδ1 hsub hNge
    have hmSv_pos : (0 : ℝ) < (mSv : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hmSv)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
    have hV_pos : 0 < c ^ 2 / (4 * (N : ℝ)) := by positivity
    let t : ℝ := ε / Real.sqrt ((mSv : ℝ) * (M : ℝ))
    have ht_pos : 0 < t := by positivity
    have hδe0 : 0 < δ / (2 * (mSv : ℝ) * (M : ℝ)) := by positivity
    have hδe1 : δ / (2 * (mSv : ℝ) * (M : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by
      have h1 : (1 : ℝ) ≤ (mSv : ℝ) := by exact_mod_cast hmSv
      have h2 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      nlinarith)
    have hlog_eq : 1 / (δ / (2 * (mSv : ℝ) * (M : ℝ))) = 2 * (mSv : ℝ) * (M : ℝ) / δ := by
      field_simp [ne_of_gt hδ0, ne_of_gt hmSv_pos, ne_of_gt hM_pos]
    have hlog_nn : 0 ≤ Real.log (2 * (mSv : ℝ) * (M : ℝ) / δ) := by
      rw [← hlog_eq]; exact Real.log_nonneg ((one_le_div hδe0).mpr hδe1)
    have ht_ge : Real.sqrt (c ^ 2 / (4 * (N : ℝ))) * kappa (δ / (2 * (mSv : ℝ) * (M : ℝ))) ≤ t := by
      have hsq : 2 * (c ^ 2 / (4 * (N : ℝ))) * Real.log (2 * (mSv : ℝ) * (M : ℝ) / δ) ≤ t ^ 2 := by
        have ht2 : t ^ 2 = ε ^ 2 / ((mSv : ℝ) * (M : ℝ)) := by
          simp only [t, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (mSv : ℝ) * (M : ℝ))]
        rw [ht2]
        have h1 := mul_le_mul_of_nonneg_right hNge (by positivity : 0 ≤ ε ^ 2 / ((N : ℝ) * (mSv : ℝ) * (M : ℝ)))
        have hl : (c ^ 2 / (2 * ε ^ 2)) * (mSv : ℝ) * (M : ℝ) * Real.log (2 * (mSv : ℝ) * (M : ℝ) / δ) *
            (ε ^ 2 / ((N : ℝ) * (mSv : ℝ) * (M : ℝ))) =
            2 * (c ^ 2 / (4 * (N : ℝ))) * Real.log (2 * (mSv : ℝ) * (M : ℝ) / δ) := by
          field_simp [ne_of_gt hε, ne_of_gt hN_pos, ne_of_gt hmSv_pos, ne_of_gt hM_pos]; ring
        have hr : (N : ℝ) * (ε ^ 2 / ((N : ℝ) * (mSv : ℝ) * (M : ℝ))) = ε ^ 2 / ((mSv : ℝ) * (M : ℝ)) := by
          field_simp [ne_of_gt hN_pos, ne_of_gt hmSv_pos, ne_of_gt hM_pos]
        linarith
      have hsq' : (Real.sqrt (c ^ 2 / (4 * (N : ℝ))) * kappa (δ / (2 * (mSv : ℝ) * (M : ℝ)))) ^ 2 ≤ t ^ 2 := by
        unfold kappa
        rw [mul_pow, Real.sq_sqrt (le_of_lt hV_pos), hlog_eq, Real.sq_sqrt (by linarith)]
        linarith
      nlinarith [Real.sqrt_nonneg (c ^ 2 / (4 * (N : ℝ))),
        Real.sqrt_nonneg (2 * Real.log (1 / (δ / (2 * (mSv : ℝ) * (M : ℝ))))),
        sq_nonneg (Real.sqrt (c ^ 2 / (4 * (N : ℝ))) * kappa (δ / (2 * (mSv : ℝ) * (M : ℝ))) - t)]
    let bad : Fin mSv × Fin M → Finset Ω := fun e => Finset.univ.filter fun ω => t < |ΔK e.1 e.2 ω|
    have hbad_e : ∀ e : Fin mSv × Fin M, eventProb p (bad e) ≤ δ / ((mSv : ℝ) * (M : ℝ)) := fun e => by
      have hsub_ev : bad e ⊆ Finset.univ.filter fun ω => t ≤ |ΔK e.1 e.2 ω| := by
        intro ω hω; simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢; exact le_of_lt hω
      have hmono := eventProb_mono p hsub_ev
      have h2 := ((subG_chernoff_and_lemma1 p (ΔK e.1 e.2) hV_pos (hsub e.1 e.2)).2 hδe0 hδe1 ht_ge).2
      have hrew : 2 * (δ / (2 * (mSv : ℝ) * (M : ℝ))) = δ / ((mSv : ℝ) * (M : ℝ)) := by ring
      linarith
    let badAll := Finset.univ.biUnion bad
    have hbadAll_le : eventProb p badAll ≤ δ := by
      have haux : ∀ S : Finset (Fin mSv × Fin M), eventProb p (S.biUnion bad) ≤ ∑ e ∈ S, eventProb p (bad e) := by
        intro S
        induction S using Finset.induction_on with
        | empty => unfold eventProb; simp
        | @insert e S he ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert he]
          have hpair : eventProb p (bad e ∪ S.biUnion bad) ≤
              eventProb p (bad e) + eventProb p (S.biUnion bad) := by
            unfold eventProb
            calc
              ∑ ω ∈ bad e ∪ S.biUnion bad, p.prob ω
                ≤ (∑ ω ∈ bad e ∪ S.biUnion bad, p.prob ω) + ∑ ω ∈ bad e ∩ S.biUnion bad, p.prob ω :=
                  le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => p.nonneg ω)
              _ = (∑ ω ∈ bad e, p.prob ω) + ∑ ω ∈ S.biUnion bad, p.prob ω := Finset.sum_union_inter
          linarith
      calc
        eventProb p badAll ≤ ∑ e : Fin mSv × Fin M, eventProb p (bad e) := haux Finset.univ
        _ ≤ ∑ _e : Fin mSv × Fin M, (δ / ((mSv : ℝ) * (M : ℝ))) := Finset.sum_le_sum fun e _ => hbad_e e
        _ = ((mSv * M : ℕ) : ℝ) * (δ / ((mSv : ℝ) * (M : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]
        _ = δ := by push_cast; field_simp [ne_of_gt hmSv_pos, ne_of_gt hM_pos]
    have hsub_good : badAllᶜ ⊆ Finset.univ.filter fun ω =>
        ∑ i : Fin mSv, ∑ j : Fin M, (ΔK i j ω) ^ 2 ≤ ε ^ 2 := by
      intro ω hω
      simp only [Finset.mem_compl, badAll, Finset.mem_biUnion, Finset.mem_univ, true_and,
        bad, Finset.mem_filter, not_exists, not_lt] at hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ht2 : t ^ 2 = ε ^ 2 / ((mSv : ℝ) * (M : ℝ)) := by
        simp only [t, div_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (mSv : ℝ) * (M : ℝ))]
      calc
        ∑ i : Fin mSv, ∑ j : Fin M, (ΔK i j ω) ^ 2
          ≤ ∑ _i : Fin mSv, ∑ _j : Fin M, t ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              have h1 := pow_le_pow_left₀ (abs_nonneg _) (hω (i, j)) 2
              rwa [sq_abs] at h1
        _ = (mSv : ℝ) * ((M : ℝ) * t ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ε ^ 2 := by rw [ht2]; field_simp [ne_of_gt hmSv_pos, ne_of_gt hM_pos]
    have hcompl := eventProb_add_compl p badAll
    have hmono := eventProb_mono p hsub_good
    linarith
  · intro d hd ρ₁ ρ₂ lam₁ lam₂ htr₁ htr₂ Kdev s
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have htr_one : (1 : Matrix (Fin d) (Fin d) ℂ).trace = (d : ℂ) := by
      simp [Matrix.trace]
    have hKdev : Kdev = (s : ℂ) * (ρ₁ * ρ₂).trace + (((1 - s) / (d : ℝ) : ℝ) : ℂ) := by
      simp only [Kdev, depolChannel, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, htr₁, htr₂, htr_one,
        smul_eq_mul]
      simp only [s]
      push_cast
      field_simp [hd_ne]
      ring
    refine ⟨hKdev, fun hs => ?_⟩
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [hKdev]
    field_simp [hsC]
    ring
  · intro m KHat κMin hsymm hlb
    unfold spectralShift
    split_ifs with hlt
    · refine ⟨?_, fun v => ?_⟩
      · rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hsymm]
      · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul]
        linarith [hlb v]
    · refine ⟨hsymm, fun v => ?_⟩
      have hge : 0 ≤ κMin := le_of_not_gt hlt
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
      nlinarith [hlb v]

/-- **Confirmed Erratum `e005`** (Appendix F Theorem 5 Eq. (F1), p. 22; Appendix G Eq. (G2), p. 23):
1. Theorem 5 Eq. (F1) omits the factor of `2` inside `log` for the two-sided Frobenius entrywise
   bound `|K_{ij}^(N) - K*_{ij}| ≤ ε / √(m_sv M)`. At `m_sv = M = 1`, `c = 1` (GATES), `K* = 1/2`,
   `ε = 1/4`, `N = 1`, `δ = e^{-1/8} ∈ (0, 1)`: printed Eq. (F1) RHS equals
   `(1 / (2 (1/4)^2)) * 1 * 1 * log(1 / e^{-1/8}) = 1 ≤ N`, yet `K^(1) ∈ {0, 1}` deterministically
   satisfies `|K^(1) - 1/2| = 1/2 > 1/4 = ε`, so `Pr[‖K^(1) - K*‖_F ≤ 1/4] = 0 < 1 - δ`!
2. Appendix G Eq. (G2) (`K_{ij}^{(dev)} = (1 - λ_i λ_j) K_{ij} + λ_i λ_j / d`) is algebraically
   inconsistent with Appendix G Eq. (G1) (`D_λ[ρ] = (1 - λ) ρ + (λ / d) I`), swapping error rate
   `λ` and survival `1 - λ`. On 1-qubit `ρ = |0⟩⟨0|` (`d = 2`, `K = Tr(ρ^2) = 1`):
   - at `λ_i = λ_j = 1/2`, true `Tr[D_{1/2}[ρ] D_{1/2}[ρ]] = 5/8 ≠ 7/8` (printed Eq. (G2));
   - at `λ_i = 1, λ_j = 0`, true `Tr[D_1[ρ] D_0[ρ]] = 1/2 ≠ 1` (printed Eq. (G2))! -/
theorem erratum_e005_theorem5_factor2_and_eqG2_inconsistency :
    -- Part 1: Theorem 5 Eq. (F1) refutation at `m_sv = M = 1, N = 1, c = 1, ε = 1/4, δ = e^{-1/8}`
    (let δ : ℝ := Real.exp (-(1 / 8 : ℝ))
     let ε : ℝ := 1 / 4
     let K1 : Bool → ℝ := fun b => if b then 1 else 0
     0 < δ ∧ δ < 1 ∧
     ((1 : ℝ) ^ 2 / (2 * ε ^ 2)) * 1 * 1 * Real.log (1 * 1 / δ) = 1 ∧
     eventProb fairBoolDist (Finset.univ.filter fun b => |K1 b - 1 / 2| ≤ ε) = 0 ∧
     eventProb fairBoolDist (Finset.univ.filter fun b => |K1 b - 1 / 2| ≤ ε) < 1 - δ) ∧
    -- Part 2: Appendix G Eq. (G2) inconsistency with Eq. (G1) on `ρ = |0⟩⟨0|` (`d = 2`)
    (let ρ0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
     ρ0.trace = 1 ∧ (ρ0 * ρ0).trace = 1 ∧
     (depolChannel (1 / 2) ρ0 * depolChannel (1 / 2) ρ0).trace = (5 / 8 : ℂ) ∧
     (1 - (1 / 2 : ℝ) * (1 / 2)) * 1 + ((1 / 2 : ℝ) * (1 / 2)) * (1 / 2) = (7 / 8 : ℝ) ∧
     ((5 / 8 : ℝ) ≠ 7 / 8) ∧
     (depolChannel 1 ρ0 * depolChannel 0 ρ0).trace = (1 / 2 : ℂ) ∧
     (1 - (1 : ℝ) * 0) * 1 + ((1 : ℝ) * 0) * (1 / 2) = (1 : ℝ) ∧
     ((1 / 2 : ℝ) ≠ 1)) := by
  refine ⟨?_, ?_⟩
  · intro δ ε K1
    have hδ0 : 0 < δ := Real.exp_pos _
    have hδ1 : δ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hlog : Real.log (1 * 1 / δ) = 1 / 8 := by
      simp only [δ, mul_one, one_div, Real.exp_neg, inv_inv, Real.log_exp]
    have hF1 : ((1 : ℝ) ^ 2 / (2 * ε ^ 2)) * 1 * 1 * Real.log (1 * 1 / δ) = 1 := by
      rw [hlog]; norm_num [ε]
    have hempty : (Finset.univ.filter fun b : Bool => |K1 b - 1 / 2| ≤ ε) = ∅ := by
      ext b; cases b <;> norm_num [K1, ε]
    have hprob0 : eventProb fairBoolDist (Finset.univ.filter fun b => |K1 b - 1 / 2| ≤ ε) = 0 := by
      rw [hempty]; unfold eventProb; simp
    exact ⟨hδ0, hδ1, hF1, hprob0, by linarith⟩
  · intro ρ0
    have htr : ρ0.trace = 1 := by simp [ρ0, Matrix.trace]
    have hsq : (ρ0 * ρ0).trace = 1 := by
      simp [ρ0, Matrix.trace, Fin.sum_univ_two]
    have hdep1 := (repaired_theorem5_and_appendixG_depolarizing_shift.{0}.2.1 (by norm_num : 1 ≤ 2)
      ρ0 ρ0 (1 / 2) (1 / 2) htr htr).1
    have hdep2 := (repaired_theorem5_and_appendixG_depolarizing_shift.{0}.2.1 (by norm_num : 1 ≤ 2)
      ρ0 ρ0 1 0 htr htr).1
    rw [hsq] at hdep1 hdep2
    refine ⟨htr, hsq, ?_, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
    · rw [hdep1]; norm_num
    · rw [hdep2]; norm_num

end QatlibQuantumMachineLearning.Papers.ShotFrugalQK22
