/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# QuProFS: Search Cost Accounting, Hybrid Rank Aggregation & Theorem 1 Audit (`QuProFS25`)

Formalization and source-level mathematical audit of:
Yaswitha Gujju, Romain Harang, Chao Li, Tetsuo Shibuya, and Qibin Zhao,
*QuProFS: An Evolutionary Training-free Approach to Efficient Quantum Feature Map Search*,
`arXiv:2508.07104v1` (9 Aug 2025).

## Contents

1. **Exact Per-Iteration & `T`-Iteration Operation Accounting (`c001` + `e001`)**:
   - Counts KTA unordered kernel pairs `C_cand · M(M-1)/2` (and full `C_cand · M²`),
     parameter-shift evaluations `C_filt · M · (1 + 2Θ)`, proxy ranking/aggregation operations,
     and mutation/pruning costs over `T` iterations as functions of actual candidate and survivor
     counts, deriving the page-5 leading order ONLY under explicit dominance conditions:
     `exact_iteration_and_horizon_cost_accounting`.
   - Confirmed counterexample `erratum_e001_p5_evolve_little_o_and_dropped_terms_false` refuting
     page 5's unconditional claim `T_evolve = o(C_ss M n D)` (exhibited both concretely and via
     an unbounded divergence family `G = 2(k + 1) M n D`) and isolating the dropped `+ 1` term at
     `Θ = 0`.

2. **Appendix Runtime Model & Theorem 1 Tolerance/Dominance Conditions (`c002` + `e002`)**:
   - Formalizes the Appendix pp. 12–13 Nyström/LED/expressivity runtime model, deriving the
     printed leading order `O(N M² D W / δ^α + N D W κ μ / δ^β + S D W)` under explicit
     tolerance (`ε₁ ≥ c₁ δ^α`, `ε₂ ≥ c₂ δ^β`) and evolution-dominance hypotheses, together with
     exact scaling in candidate pool count `C_eval` and horizon `T`:
     `repaired_appendix_runtime_and_theorem1_conditions`.
   - Confirmed counterexample `erratum_e002_main_vs_appendix_mismatch_and_tevo_neglect_false`
     proving the contradiction between main-text p. 5's `C_ss`-linear formula and Appendix
     Theorem 1's `C_ss`-independent formula, and refuting Appendix p. 13's unconditional neglect
     of `T_evo = C_gate · G`.

3. **Hybrid Rank Aggregation Audit & Boundary-Safe Repaired Score (`c003` + `e003`)**:
   - Proves well-definedness (`argument ∈ (0, 1]`), monotonicity on `M₁`, exact mirror symmetry
     and interior-rank maximality on `M₂` for the repaired normalized hybrid score:
     `repaired_hybrid_rank_aggregation_well_defined_and_symmetric`.
   - Confirmed counterexample `erratum_e003_eq3_eq5_log_zero_and_eq6_index_truncation` proving
     that Eq. (3) (p. 4) & Eq. (5) (p. 11)'s mid-rank factor `r(Z - r)/Z` vanishes at top rank
     `r = Z` (hitting the `log 0` singularity), exceeds `1` for `Z ≥ 6` at `r = Z/2` (giving
     positive `log` while `M₁` terms are nonpositive), and that Eq. (6) (p. 12)'s `j ≤ K` index
     constraint truncates the candidate pool and misses global maximizers at `j > K`.

4. **Theorem 1 Near-Optimality Audit & Repaired Coverage-Proxy-Ranking Bound (`c004` + `e004`)**:
   - Proves the corrected finite-sample high-probability near-optimality guarantee
     `Pr(Q* - Q(a_hat) ≤ ε_cov + 2 ε_proxy) ≥ 1 - δ_fail` under explicit candidate-coverage,
     uniform proxy-faithfulness, and full-pool argmax selection hypotheses:
     `repaired_near_optimality_with_coverage_proxy_and_ranking`.
   - Confirmed counterexample `erratum_e004_theorem1_near_optimality_false` exhibiting three
     explicit finite failures of Theorem 1's unconditioned near-optimality claim: (a) finite search
     omitting the optimum, (b) 80% KTA pre-filtering discarding the unique optimum even at zero
     proxy error, and (c) `M₂` mid-rank aggregation rejecting an extreme-rank optimum.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QuProFS25

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibQuantumMachineLearning.Concepts.Probability

/-! ## Section 1: Exact Per-Iteration & `T`-Iteration Cost Accounting (`c001`, `e001`) -/

/-- Discrete per-iteration operation parameters for Algorithm 1 (p. 5 & Appendix p. 10). -/
structure IterSchedule where
  /-- Number of candidate circuits evaluated in KTA filtering (`C_ss`). -/
  candCount : ℕ
  /-- Number of surviving circuits after KTA filtering (`C_filt ≤ C_cand`). -/
  survCount : ℕ
  /-- Number of top-`k` circuits evolved/mutated (`C_mut ≤ C_surv`). -/
  mutCount : ℕ
  /-- Subsample size `M`. -/
  subsample : ℕ
  /-- Shots per circuit evaluation `n`. -/
  shots : ℕ
  /-- Circuit depth `D`. -/
  depth : ℕ
  /-- Number of variational parameters `Θ`. -/
  params : ℕ
  /-- Number of gates per circuit `G`. -/
  gates : ℕ
  /-- Number of secondary proxies `P` aggregated in rank aggregation. -/
  numProxies : ℕ
  /-- Per-proxy sorting comparison budget per survivor (e.g. `⌈log₂ C_filt⌉`). -/
  sortStepsPerSurv : ℕ

/-- Unordered off-diagonal kernel pairs evaluated for KTA across `candCount` candidates. -/
def ktaUnorderedPairs (s : IterSchedule) : ℕ :=
  s.candCount * (s.subsample * (s.subsample - 1) / 2)

/-- Full `M × M` kernel entries evaluated across `candCount` candidates (p. 5 quadratic model). -/
def ktaFullEntries (s : IterSchedule) : ℕ :=
  s.candCount * (s.subsample * s.subsample)

/-- Shifted circuit evaluations (`2 Θ` per input) for LED / parameter-shift gradients on survivors. -/
def shiftedGradEvals (s : IterSchedule) : ℕ :=
  s.survCount * s.subsample * (2 * s.params)

/-- Total forward + shifted circuit passes (`1 + 2 Θ` per input) on survivors. -/
def survivorForwardAndShiftEvals (s : IterSchedule) : ℕ :=
  s.survCount * s.subsample * (1 + 2 * s.params)

/-- Discrete rank-aggregation comparison and summation work over `survCount` survivors. -/
def rankAggregationOps (s : IterSchedule) : ℕ :=
  s.numProxies * s.survCount * s.sortStepsPerSurv + s.numProxies * s.survCount

/-- Discrete evolution/mutation work over `mutCount` circuits (layer augmentation + pruning). -/
def mutationOps (s : IterSchedule) : ℕ :=
  s.mutCount * (s.params * s.depth + s.gates)

/-- Total discrete operation count for one iteration (full Gram + forward/shifted + rank + mutation). -/
def iterDiscreteCost (s : IterSchedule) : ℕ :=
  (ktaFullEntries s + survivorForwardAndShiftEvals s) * (s.shots * s.depth) +
    rankAggregationOps s + mutationOps s

/-- Continuous p. 5 proxy-evaluation runtime `T_metrics` (p. 5, left column). -/
def p5MetricsTime (C_ss M n D Θ p_f : ℝ) : ℝ :=
  C_ss * (p_f * (M * n * D + 2 * M * n * D * Θ) + M ^ 2 * n * D)

/-- Continuous p. 5 evolutionary runtime `T_evolve` (p. 5, left column). -/
noncomputable def p5EvolveTime (C_ss D Θ p_m G : ℝ) : ℝ :=
  C_ss * (Θ * D + (1 / 2) * p_m * G)

/-- Continuous p. 5 total per-iteration runtime `T_iteration = T_metrics + T_evolve`. -/
noncomputable def p5IterTime (C_ss M n D Θ p_f p_m G : ℝ) : ℝ :=
  p5MetricsTime C_ss M n D Θ p_f + p5EvolveTime C_ss D Θ p_m G

/-- Page-5 printed leading-order expression `C_ss · n D · M · (2 p_f Θ + M)`. -/
def p5LeadingOrder (C_ss M n D Θ p_f : ℝ) : ℝ :=
  C_ss * n * D * (M * (2 * p_f * Θ + M))

/-- **Claim `c001` (p. 5 & Appendix Algorithm 1, p. 10)**:
(1) Exact discrete operation accounting per iteration and over `T` iterations for arbitrary
time-varying candidate/survivor/mutation schedules (reducing to `T · iterDiscreteCost s` when
schedules are stationary), with exact relation `2 * ktaUnorderedPairs s + s.candCount * M =
ktaFullEntries s`.
(2) Exact algebraic factorization of p. 5's `T_metrics = C_ss · n D · (M · p_f · (1 + 2Θ) + M²)`.
(3) Sufficient dominance conditions (`1 ≤ M`, `0 ≤ p_f ≤ 1`, `Θ D + (1/2) p_m G ≤ c_evo M n D`)
under which `p5IterTime` is bounded by `(2 + c_evo) · p5LeadingOrder`, and exact `T`-iteration
horizon bound `T · p5IterTime ≤ T · (2 + c_evo) · p5LeadingOrder`. -/
theorem exact_iteration_and_horizon_cost_accounting :
    (∀ s : IterSchedule,
      2 * ktaUnorderedPairs s + s.candCount * s.subsample = ktaFullEntries s ∧
      survivorForwardAndShiftEvals s = s.survCount * s.subsample + shiftedGradEvals s) ∧
    (∀ {T : ℕ} (sched : Fin T → IterSchedule),
      (∑ t : Fin T, iterDiscreteCost (sched t)) =
        (∑ t : Fin T, (ktaFullEntries (sched t) + survivorForwardAndShiftEvals (sched t)) *
          ((sched t).shots * (sched t).depth)) +
        (∑ t : Fin T, rankAggregationOps (sched t)) +
        (∑ t : Fin T, mutationOps (sched t))) ∧
    (∀ (T : ℕ) (s : IterSchedule),
      (∑ _t : Fin T, iterDiscreteCost s) = T * iterDiscreteCost s) ∧
    (∀ (C_ss M n D Θ p_f : ℝ),
      p5MetricsTime C_ss M n D Θ p_f =
        C_ss * n * D * (M * p_f * (1 + 2 * Θ) + M ^ 2)) ∧
    (∀ {T : ℕ} {C_ss M n D Θ p_f p_m G c_evo : ℝ},
      0 ≤ C_ss → 1 ≤ M → 0 ≤ n → 0 ≤ D → 0 ≤ Θ →
      0 ≤ p_f → p_f ≤ 1 → 0 ≤ c_evo →
      Θ * D + (1 / 2) * p_m * G ≤ c_evo * (M * n * D) →
      p5IterTime C_ss M n D Θ p_f p_m G ≤
        (2 + c_evo) * p5LeadingOrder C_ss M n D Θ p_f ∧
      (T : ℝ) * p5IterTime C_ss M n D Θ p_f p_m G ≤
        (T : ℝ) * (2 + c_evo) * p5LeadingOrder C_ss M n D Θ p_f) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s
    constructor
    · unfold ktaUnorderedPairs ktaFullEntries
      have heven : 2 * (s.subsample * (s.subsample - 1) / 2) = s.subsample * (s.subsample - 1) := by
        have hdvd : 2 ∣ s.subsample * (s.subsample - 1) := by
          rcases Nat.even_or_odd s.subsample with ⟨k, hk⟩ | ⟨k, hk⟩
          · rw [hk]; exact ⟨k * (k + k - 1), by ring⟩
          · rw [hk]
            have hsub : 2 * k + 1 - 1 = 2 * k := by omega
            rw [hsub]; exact ⟨(2 * k + 1) * k, by ring⟩
        exact Nat.mul_div_cancel' hdvd
      have hsq : s.subsample * (s.subsample - 1) + s.subsample = s.subsample * s.subsample := by
        cases h : s.subsample with
        | zero => simp
        | succ m =>
          simp only [Nat.succ_sub_one]
          ring
      calc 2 * (s.candCount * (s.subsample * (s.subsample - 1) / 2)) + s.candCount * s.subsample
          = s.candCount * (2 * (s.subsample * (s.subsample - 1) / 2) + s.subsample) := by ring
        _ = s.candCount * (s.subsample * (s.subsample - 1) + s.subsample) := by rw [heven]
        _ = s.candCount * (s.subsample * s.subsample) := by rw [hsq]
    · unfold survivorForwardAndShiftEvals shiftedGradEvals
      ring
  · intro T sched
    simp only [iterDiscreteCost, Finset.sum_add_distrib]
  · intro T s
    simp [Finset.sum_const, smul_eq_mul]
  · intro C_ss M n D Θ p_f
    unfold p5MetricsTime
    ring
  · intro T C_ss M n D Θ p_f p_m G c_evo hC hM hn hD hΘ hpf0 hpf1 hcevo hdom
    have hM0 : 0 ≤ M := by linarith
    have hnD : 0 ≤ n * D := mul_nonneg hn hD
    have hCnD : 0 ≤ C_ss * n * D := mul_nonneg (mul_nonneg hC hn) hD
    have hmet : p5MetricsTime C_ss M n D Θ p_f ≤ 2 * p5LeadingOrder C_ss M n D Θ p_f := by
      unfold p5MetricsTime p5LeadingOrder
      have hpfM : M * p_f ≤ M ^ 2 := by nlinarith
      have hnonneg_extra : 0 ≤ 2 * M * p_f * Θ := by positivity
      have hinner : M * p_f * (1 + 2 * Θ) + M ^ 2 ≤ 2 * (M * (2 * p_f * Θ + M)) := by nlinarith
      calc C_ss * (p_f * (M * n * D + 2 * M * n * D * Θ) + M ^ 2 * n * D)
          = C_ss * n * D * (M * p_f * (1 + 2 * Θ) + M ^ 2) := by ring
        _ ≤ C_ss * n * D * (2 * (M * (2 * p_f * Θ + M))) := mul_le_mul_of_nonneg_left hinner hCnD
        _ = 2 * (C_ss * n * D * (M * (2 * p_f * Θ + M))) := by ring
    have hevo : p5EvolveTime C_ss D Θ p_m G ≤ c_evo * p5LeadingOrder C_ss M n D Θ p_f := by
      unfold p5EvolveTime p5LeadingOrder
      have hMle : M ≤ M * (2 * p_f * Θ + M) := by nlinarith [mul_nonneg hpf0 hΘ]
      calc C_ss * (Θ * D + 1 / 2 * p_m * G)
          ≤ C_ss * (c_evo * (M * n * D)) := mul_le_mul_of_nonneg_left hdom hC
        _ = c_evo * (C_ss * n * D * M) := by ring
        _ ≤ c_evo * (C_ss * n * D * (M * (2 * p_f * Θ + M))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMle hCnD) hcevo
        _ = c_evo * (C_ss * n * D * (M * (2 * p_f * Θ + M))) := rfl
    have hiter : p5IterTime C_ss M n D Θ p_f p_m G ≤
        (2 + c_evo) * p5LeadingOrder C_ss M n D Θ p_f := by
      unfold p5IterTime; linarith
    refine ⟨hiter, ?_⟩
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    calc (T : ℝ) * p5IterTime C_ss M n D Θ p_f p_m G
        ≤ (T : ℝ) * ((2 + c_evo) * p5LeadingOrder C_ss M n D Θ p_f) :=
          mul_le_mul_of_nonneg_left hiter hT0
      _ = (T : ℝ) * (2 + c_evo) * p5LeadingOrder C_ss M n D Θ p_f := by ring

/-- **Confirmed Erratum `e001` (p. 5, Runtime Analysis)**:
(1) Refutes the unconditional little-o claim `T_evolve = C_ss · (Θ D + 0.5 p_m G) = o(C_ss M n D)`:
at `(C_ss, M, n, D, Θ, p_m, G) = (1, 1, 1, 1, 2, 1, 4)`, `T_evolve = 4 > 1 = C_ss M n D`; more
generally, for any positive `C_ss, M, n, D` and any `k : ℕ`, setting `p_m = 1` and
`G = 2 (k + 1) M n D` makes `T_evolve ≥ (k + 1) · (C_ss M n D)`, refuting every constant-factor
domination `T_evolve ≤ c · (C_ss M n D)`.
(2) At `Θ = 0, p_f = 1, M = 1`, `p_f (1 + 2 Θ) = 1 > 0 = 2 p_f Θ`, so dropping the `+ 1` from
`p_f (1 + 2 Θ)` is only valid via absorption into `M²` under `p_f ≤ 1 ≤ M`. -/
theorem erratum_e001_p5_evolve_little_o_and_dropped_terms_false :
    (p5EvolveTime 1 1 2 1 4 = 4 ∧
     (1 : ℝ) * 1 * 1 * 1 < p5EvolveTime 1 1 2 1 4) ∧
    (∀ {C_ss M n D Θ : ℝ}, 0 < C_ss → 0 < M → 0 < n → 0 < D → 0 ≤ Θ →
      ∀ k : ℕ,
        let G := 2 * ((k : ℝ) + 1) * M * n * D
        ((k : ℝ) + 1) * (C_ss * M * n * D) ≤ p5EvolveTime C_ss D Θ 1 G ∧
        (k : ℝ) * (C_ss * M * n * D) < p5EvolveTime C_ss D Θ 1 G) ∧
    (p5MetricsTime 1 1 1 1 0 1 = 2 ∧
     p5LeadingOrder 1 1 1 1 0 1 = 1 ∧
     p5LeadingOrder 1 1 1 1 0 1 < p5MetricsTime 1 1 1 1 0 1) := by
  refine ⟨⟨by unfold p5EvolveTime; norm_num, by unfold p5EvolveTime; norm_num⟩, ?_, ?_⟩
  · intro C_ss M n D Θ hC hM hn hD hΘ k
    dsimp only
    unfold p5EvolveTime
    have hpos : 0 < C_ss * M * n * D := by positivity
    have hΘD : 0 ≤ C_ss * (Θ * D) := by positivity
    have heq : C_ss * (Θ * D + 1 / 2 * 1 * (2 * ((k : ℝ) + 1) * M * n * D)) =
        C_ss * (Θ * D) + ((k : ℝ) + 1) * (C_ss * M * n * D) := by ring
    rw [heq]
    exact ⟨by linarith, by linarith⟩
  · unfold p5MetricsTime p5LeadingOrder
    norm_num

/-! ## Section 2: Appendix Runtime Analysis & Theorem 1 Cost Conditions (`c002`, `e002`) -/

/-- Appendix pp. 12–13 single-candidate proxy evaluation runtime
`N M² (D W / ε₁) + N (D W κ μ / ε₂) + S D W`. -/
noncomputable def appProxyCost (N M D W κ μ S ε₁ ε₂ : ℝ) : ℝ :=
  N * M ^ 2 * (D * W / ε₁) + N * (D * W * κ * μ / ε₂) + S * D * W

/-- Appendix p. 13 Theorem 1 printed leading-order expression with tolerance parameters `δ_α, δ_β`
representing `δ^α` and `δ^β`. -/
noncomputable def appTheorem1Bound (N M D W κ μ S δ_α δ_β : ℝ) : ℝ :=
  N * M ^ 2 * (D * W / δ_α) + N * (D * W * κ * μ / δ_β) + S * D * W

/-- Appendix p. 13 evolution step cost `C_gate · G · L` (with `L = 1` appended layer). -/
def appEvoCost (C_gate G L : ℝ) : ℝ := C_gate * G * L

/-- **Claim `c002` (Appendix pp. 12–13, Runtime Analysis & Theorem 1 cost bound)**:
Under explicit tolerance lower bounds `c₁ δ_α ≤ ε₁`, `c₂ δ_β ≤ ε₂` (`c₁, c₂, δ_α, δ_β > 0`) and
explicit evolution-cost domination `C_gate · G · L ≤ c_evo · appProxyCost`, a single candidate's
proxy + evolution cost satisfies the Theorem 1 leading-order bound up to the explicit constant
`(1 + c_evo) · max (max (1 / c₁) (1 / c₂)) 1`, and over `T` iterations evaluating `C_eval`
circuits and mutating `C_mut` circuits the total runtime scales linearly with `T` and `C_eval`. -/
theorem repaired_appendix_runtime_and_theorem1_conditions :
    ∀ {T : ℕ} {C_eval C_mut N M D W κ μ S ε₁ ε₂ δ_α δ_β c₁ c₂ C_gate G L c_evo : ℝ},
      0 ≤ C_eval → 0 ≤ C_mut → C_mut ≤ C_eval →
      0 ≤ N → 0 ≤ M → 0 ≤ D → 0 ≤ W → 0 ≤ κ → 0 ≤ μ → 0 ≤ S →
      0 < δ_α → 0 < δ_β → 0 < c₁ → 0 < c₂ →
      c₁ * δ_α ≤ ε₁ → c₂ * δ_β ≤ ε₂ →
      0 ≤ c_evo →
      0 ≤ appEvoCost C_gate G L →
      appEvoCost C_gate G L ≤ c_evo * appProxyCost N M D W κ μ S ε₁ ε₂ →
      let K := max (max (1 / c₁) (1 / c₂)) 1
      appProxyCost N M D W κ μ S ε₁ ε₂ + appEvoCost C_gate G L ≤
        (1 + c_evo) * K * appTheorem1Bound N M D W κ μ S δ_α δ_β ∧
      (T : ℝ) * (C_eval * appProxyCost N M D W κ μ S ε₁ ε₂ + C_mut * appEvoCost C_gate G L) ≤
        (T : ℝ) * C_eval * (1 + c_evo) * K * appTheorem1Bound N M D W κ μ S δ_α δ_β := by
  intro T C_eval C_mut N M D W κ μ S ε₁ ε₂ δ_α δ_β c₁ c₂ C_gate G L c_evo
    hCe hCm hCmCe hN hM hD hW hκ hμ hS hδα hδβ hc1 hc2 hε1 hε2 hcevo hevo0 hdom
  dsimp only
  set K := max (max (1 / c₁) (1 / c₂)) 1
  have hK1 : 1 / c₁ ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : 1 / c₂ ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK3 : 1 ≤ K := le_max_right _ _
  have hε1_pos : 0 < ε₁ := lt_of_lt_of_le (mul_pos hc1 hδα) hε1
  have hε2_pos : 0 < ε₂ := lt_of_lt_of_le (mul_pos hc2 hδβ) hε2
  have hterm1 : N * M ^ 2 * (D * W / ε₁) ≤ K * (N * M ^ 2 * (D * W / δ_α)) := by
    have hdiv : 1 / ε₁ ≤ (1 / c₁) / δ_α := by
      rw [div_le_div_iff₀ hε1_pos hδα]
      have : 1 / c₁ * ε₁ = ε₁ / c₁ := by ring
      rw [this, le_div_iff₀ hc1]
      linarith
    have h1 : D * W / ε₁ ≤ K * (D * W / δ_α) := by
      have hDW : 0 ≤ D * W := mul_nonneg hD hW
      calc D * W / ε₁ = (D * W) * (1 / ε₁) := by ring
        _ ≤ (D * W) * ((1 / c₁) / δ_α) := mul_le_mul_of_nonneg_left hdiv hDW
        _ = (1 / c₁) * (D * W / δ_α) := by ring
        _ ≤ K * (D * W / δ_α) := mul_le_mul_of_nonneg_right hK1 (div_nonneg hDW (le_of_lt hδα))
    have hNM2 : 0 ≤ N * M ^ 2 := mul_nonneg hN (sq_nonneg M)
    calc N * M ^ 2 * (D * W / ε₁)
        ≤ N * M ^ 2 * (K * (D * W / δ_α)) := mul_le_mul_of_nonneg_left h1 hNM2
      _ = K * (N * M ^ 2 * (D * W / δ_α)) := by ring
  have hterm2 : N * (D * W * κ * μ / ε₂) ≤ K * (N * (D * W * κ * μ / δ_β)) := by
    have hdiv : 1 / ε₂ ≤ (1 / c₂) / δ_β := by
      rw [div_le_div_iff₀ hε2_pos hδβ]
      have : 1 / c₂ * ε₂ = ε₂ / c₂ := by ring
      rw [this, le_div_iff₀ hc2]
      linarith
    have hnum : 0 ≤ D * W * κ * μ := by positivity
    have h2 : D * W * κ * μ / ε₂ ≤ K * (D * W * κ * μ / δ_β) := by
      calc D * W * κ * μ / ε₂ = (D * W * κ * μ) * (1 / ε₂) := by ring
        _ ≤ (D * W * κ * μ) * ((1 / c₂) / δ_β) := mul_le_mul_of_nonneg_left hdiv hnum
        _ = (1 / c₂) * (D * W * κ * μ / δ_β) := by ring
        _ ≤ K * (D * W * κ * μ / δ_β) :=
            mul_le_mul_of_nonneg_right hK2 (div_nonneg hnum (le_of_lt hδβ))
    calc N * (D * W * κ * μ / ε₂)
        ≤ N * (K * (D * W * κ * μ / δ_β)) := mul_le_mul_of_nonneg_left h2 hN
      _ = K * (N * (D * W * κ * μ / δ_β)) := by ring
  have hterm3 : S * D * W ≤ K * (S * D * W) := by
    have hSDW : 0 ≤ S * D * W := by positivity
    nlinarith
  have hproxy : appProxyCost N M D W κ μ S ε₁ ε₂ ≤
      K * appTheorem1Bound N M D W κ μ S δ_α δ_β := by
    unfold appProxyCost appTheorem1Bound; linarith
  have hsingle : appProxyCost N M D W κ μ S ε₁ ε₂ + appEvoCost C_gate G L ≤
      (1 + c_evo) * K * appTheorem1Bound N M D W κ μ S δ_α δ_β := by
    calc appProxyCost N M D W κ μ S ε₁ ε₂ + appEvoCost C_gate G L
        ≤ (1 + c_evo) * appProxyCost N M D W κ μ S ε₁ ε₂ := by linarith
      _ ≤ (1 + c_evo) * (K * appTheorem1Bound N M D W κ μ S δ_α δ_β) :=
          mul_le_mul_of_nonneg_left hproxy (by linarith)
      _ = (1 + c_evo) * K * appTheorem1Bound N M D W κ μ S δ_α δ_β := by ring
  refine ⟨hsingle, ?_⟩
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hpool : C_eval * appProxyCost N M D W κ μ S ε₁ ε₂ + C_mut * appEvoCost C_gate G L ≤
      C_eval * (appProxyCost N M D W κ μ S ε₁ ε₂ + appEvoCost C_gate G L) := by
    nlinarith
  calc (T : ℝ) * (C_eval * appProxyCost N M D W κ μ S ε₁ ε₂ + C_mut * appEvoCost C_gate G L)
      ≤ (T : ℝ) * (C_eval * (appProxyCost N M D W κ μ S ε₁ ε₂ + appEvoCost C_gate G L)) :=
        mul_le_mul_of_nonneg_left hpool hT0
    _ ≤ (T : ℝ) * (C_eval * ((1 + c_evo) * K * appTheorem1Bound N M D W κ μ S δ_α δ_β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsingle hCe) hT0
    _ = (T : ℝ) * C_eval * (1 + c_evo) * K * appTheorem1Bound N M D W κ μ S δ_α δ_β := by ring

/-- **Confirmed Erratum `e002` (p. 5 vs. Appendix pp. 12–13 Theorem 1)**:
(1) Main-text p. 5 scales linearly in candidate pool size `C_ss` (`p5LeadingOrder (k+1) 1 1 1 1 1
= 3(k+1)`), whereas Appendix Theorem 1's printed per-iteration formula omits `C_ss` and shot count
`n` (`appTheorem1Bound 1 1 1 1 1 1 1 1 1 = 3` independently of `k`), violating any constant-factor
agreement as `C_ss` grows.
(2) Refutes Appendix p. 13's unconditional claim that `T_evo = C_gate · G` is negligible relative
to proxy evaluation: for any positive proxy parameters and any `K ≥ 0`, choosing
`G = (K + 1) · appProxyCost / C_gate` yields `appEvoCost C_gate G 1 > K · appProxyCost`. -/
theorem erratum_e002_main_vs_appendix_mismatch_and_tevo_neglect_false :
    (∀ k : ℕ,
      p5LeadingOrder ((k : ℝ) + 1) 1 1 1 1 1 = 3 * ((k : ℝ) + 1) ∧
      appTheorem1Bound 1 1 1 1 1 1 1 1 1 = 3 ∧
      (k : ℝ) * appTheorem1Bound 1 1 1 1 1 1 1 1 1 <
        p5LeadingOrder ((k : ℝ) + 1) 1 1 1 1 1) ∧
    (∀ {N M D W κ μ S ε₁ ε₂ C_gate K : ℝ},
      0 < N → 0 < M → 0 < D → 0 < W → 0 ≤ κ → 0 ≤ μ → 0 ≤ S →
      0 < ε₁ → 0 < ε₂ → 0 < C_gate → 0 ≤ K →
      let P := appProxyCost N M D W κ μ S ε₁ ε₂
      let G := (K + 1) * P / C_gate
      0 < P ∧
      appEvoCost C_gate G 1 = (K + 1) * P ∧
      K * P < appEvoCost C_gate G 1) := by
  constructor
  · intro k
    unfold p5LeadingOrder appTheorem1Bound
    refine ⟨by ring, by norm_num, by linarith⟩
  · intro N M D W κ μ S ε₁ ε₂ C_gate K hN hM hD hW hκ hμ hS hε1 hε2 hCg hK
    dsimp only
    have hPpos : 0 < appProxyCost N M D W κ μ S ε₁ ε₂ := by
      unfold appProxyCost
      have h1 : 0 < N * M ^ 2 * (D * W / ε₁) := by positivity
      have h2 : 0 ≤ N * (D * W * κ * μ / ε₂) := by positivity
      have h3 : 0 ≤ S * D * W := by positivity
      linarith
    have heq : appEvoCost C_gate ((K + 1) * appProxyCost N M D W κ μ S ε₁ ε₂ / C_gate) 1 =
        (K + 1) * appProxyCost N M D W κ μ S ε₁ ε₂ := by
      unfold appEvoCost
      field_simp [ne_of_gt hCg]
    exact ⟨hPpos, heq, by rw [heq]; linarith⟩

/-! ## Section 3: Hybrid Rank Aggregation Audit & Boundary-Safe Score (`c003`, `e003`) -/

/-- Best-ranked proxy score term `log(r / Z)` for `M₁` (Eq. (3), p. 4; Eq. (5), p. 11). -/
noncomputable def bestRankScore (Z r : ℕ) : ℝ :=
  Real.log ((r : ℝ) / (Z : ℝ))

/-- Printed mid-ranked proxy argument `r (Z - r) / Z` from Eq. (3) (p. 4) & Eq. (5) (p. 11). -/
noncomputable def printedMidRankArg (Z r : ℕ) : ℝ :=
  (r : ℝ) * ((Z : ℝ) - (r : ℝ)) / (Z : ℝ)

/-- Repaired boundary-safe normalized mid-ranked proxy argument `4 r (Z + 1 - r) / (Z + 1)² ∈ (0, 1]`
for all `1 ≤ r ≤ Z`. -/
noncomputable def repairedMidRankArg (Z r : ℕ) : ℝ :=
  4 * (r : ℝ) * ((Z : ℝ) + 1 - (r : ℝ)) / ((Z : ℝ) + 1) ^ 2

/-- Repaired mid-ranked proxy score `log(4 r (Z + 1 - r) / (Z + 1)²)` for `M₂`. -/
noncomputable def repairedMidRankScore (Z r : ℕ) : ℝ :=
  Real.log (repairedMidRankArg Z r)

/-- Repaired hybrid rank aggregation score over `M₁` (best-ranked) and `M₂` (mid-ranked) proxies. -/
noncomputable def repairedHybridScore {m₁ m₂ : ℕ} (Z : ℕ)
    (r₁ : Fin m₁ → ℕ) (r₂ : Fin m₂ → ℕ) : ℝ :=
  (∑ k : Fin m₁, bestRankScore Z (r₁ k)) + (∑ k : Fin m₂, repairedMidRankScore Z (r₂ k))

/-- **Claim `c003` (p. 4 Eq. (3), p. 11 Eq. (5) repaired)**:
For every candidate count `Z ≥ 1` and every rank `1 ≤ r ≤ Z`:
(1) Both `r / Z` and `repairedMidRankArg Z r` lie strictly in `(0, 1]`, making both `bestRankScore`
and `repairedMidRankScore` finite, nonpositive, and identically scale-normalized in `(-∞, 0]`.
(2) `bestRankScore Z` is strictly increasing on `[1, Z]` and attains its unique maximum `0` at `r = Z`.
(3) `repairedMidRankScore Z` is mirror-symmetric (`r ↔ Z + 1 - r`), strictly prefers interior ranks
over the extremes `r = 1` and `r = Z` whenever `Z ≥ 3`, and attains its unique maximum `0` at the
center rank `2 r = Z + 1`. -/
theorem repaired_hybrid_rank_aggregation_well_defined_and_symmetric :
    (∀ {Z r : ℕ}, 1 ≤ r → r ≤ Z →
      0 < (r : ℝ) / (Z : ℝ) ∧ (r : ℝ) / (Z : ℝ) ≤ 1 ∧ bestRankScore Z r ≤ 0 ∧
      0 < repairedMidRankArg Z r ∧ repairedMidRankArg Z r ≤ 1 ∧
      repairedMidRankScore Z r ≤ 0) ∧
    (∀ {Z r₁ r₂ : ℕ}, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ Z →
      bestRankScore Z r₁ < bestRankScore Z r₂ ∧ bestRankScore Z Z = 0) ∧
    (∀ {Z r : ℕ}, 1 ≤ r → r ≤ Z →
      repairedMidRankScore Z (Z + 1 - r) = repairedMidRankScore Z r) ∧
    (∀ {Z r : ℕ}, 1 ≤ r → r ≤ Z → 2 * r = Z + 1 →
      repairedMidRankScore Z r = 0 ∧
      ∀ r' : ℕ, 1 ≤ r' → r' ≤ Z → repairedMidRankScore Z r' ≤ repairedMidRankScore Z r) ∧
    (∀ {Z r : ℕ}, 3 ≤ Z → 2 ≤ r → r ≤ Z - 1 →
      repairedMidRankScore Z 1 < repairedMidRankScore Z r ∧
      repairedMidRankScore Z Z < repairedMidRankScore Z r) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Z r hr1 hrZ
    have hZpos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hrle : (r : ℝ) ≤ Z := by exact_mod_cast hrZ
    have hZ1pos : (0 : ℝ) < (Z : ℝ) + 1 := by linarith
    have hrem_pos : (0 : ℝ) < (Z : ℝ) + 1 - r := by linarith
    have hbest_pos : 0 < (r : ℝ) / (Z : ℝ) := div_pos hrpos hZpos
    have hbest_le1 : (r : ℝ) / (Z : ℝ) ≤ 1 := (div_le_one hZpos).mpr hrle
    have hmid_pos : 0 < repairedMidRankArg Z r := by
      unfold repairedMidRankArg; positivity
    have hmid_le1 : repairedMidRankArg Z r ≤ 1 := by
      unfold repairedMidRankArg
      rw [div_le_one (sq_pos_of_pos hZ1pos)]
      nlinarith [sq_nonneg ((Z : ℝ) + 1 - 2 * r)]
    exact ⟨hbest_pos, hbest_le1, Real.log_nonpos (le_of_lt hbest_pos) hbest_le1,
           hmid_pos, hmid_le1, Real.log_nonpos (le_of_lt hmid_pos) hmid_le1⟩
  · intro Z r₁ r₂ hr1 hlt hr2
    have hZpos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    have hr1pos : (0 : ℝ) < r₁ := by exact_mod_cast (by omega : 0 < r₁)
    have hltR : (r₁ : ℝ) < r₂ := by exact_mod_cast hlt
    refine ⟨?_, ?_⟩
    · unfold bestRankScore
      exact Real.log_lt_log (div_pos hr1pos hZpos) (div_lt_div_of_pos_right hltR hZpos)
    · unfold bestRankScore
      rw [div_self (ne_of_gt hZpos), Real.log_one]
  · intro Z r hr1 hrZ
    unfold repairedMidRankScore repairedMidRankArg
    congr 1
    have hcast : ((Z + 1 - r : ℕ) : ℝ) = (Z : ℝ) + 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]; ring
  · intro Z r hr1 hrZ hmid
    have hZ1pos : (0 : ℝ) < (Z : ℝ) + 1 := by positivity
    have hmidR : 2 * (r : ℝ) = (Z : ℝ) + 1 := by exact_mod_cast hmid
    have harg1 : repairedMidRankArg Z r = 1 := by
      unfold repairedMidRankArg
      rw [div_eq_one_iff_eq (ne_of_gt (sq_pos_of_pos hZ1pos))]
      nlinarith [hmidR]
    have hsc0 : repairedMidRankScore Z r = 0 := by
      unfold repairedMidRankScore; rw [harg1, Real.log_one]
    refine ⟨hsc0, ?_⟩
    intro r' hr'1 hr'Z
    rw [hsc0]
    have hrem : (0 : ℝ) < (Z : ℝ) + 1 - r' := by
      have : (r' : ℝ) ≤ Z := by exact_mod_cast hr'Z
      linarith
    have hr'pos : (0 : ℝ) < r' := by exact_mod_cast (by omega : 0 < r')
    have hpos : 0 < repairedMidRankArg Z r' := by unfold repairedMidRankArg; positivity
    have hle1 : repairedMidRankArg Z r' ≤ 1 := by
      unfold repairedMidRankArg
      rw [div_le_one (sq_pos_of_pos hZ1pos)]
      nlinarith [sq_nonneg ((Z : ℝ) + 1 - 2 * r')]
    exact Real.log_nonpos (le_of_lt hpos) hle1
  · intro Z r hZ3 hr2 hrZ1
    have hZ1pos : (0 : ℝ) < (Z : ℝ) + 1 := by positivity
    have hZpos : (0 : ℝ) < Z := by exact_mod_cast (by omega : 0 < Z)
    have hrR2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
    have hrRZ1 : (r : ℝ) ≤ (Z : ℝ) - 1 := by
      have : r + 1 ≤ Z := by omega
      have hR : (r : ℝ) + 1 ≤ Z := by exact_mod_cast this
      linarith
    have hpos1 : 0 < repairedMidRankArg Z 1 := by
      unfold repairedMidRankArg
      simp only [Nat.cast_one, add_sub_cancel_right]
      positivity
    have hlt_arg : repairedMidRankArg Z 1 < repairedMidRankArg Z r := by
      unfold repairedMidRankArg
      rw [div_lt_div_iff_of_pos_right (sq_pos_of_pos hZ1pos)]
      have hfact : 4 * (r : ℝ) * ((Z : ℝ) + 1 - r) - 4 * (1 : ℝ) * ((Z : ℝ) + 1 - 1) =
          4 * ((r : ℝ) - 1) * ((Z : ℝ) - r) := by ring
      have hpos_prod : 0 < 4 * ((r : ℝ) - 1) * ((Z : ℝ) - r) := by nlinarith
      simp only [Nat.cast_one]
      linarith
    have hsym : repairedMidRankArg Z Z = repairedMidRankArg Z 1 := by
      unfold repairedMidRankArg; simp only [Nat.cast_one]; ring
    refine ⟨Real.log_lt_log hpos1 hlt_arg, ?_⟩
    unfold repairedMidRankScore
    rw [hsym]
    exact Real.log_lt_log hpos1 hlt_arg

/-- **Confirmed Erratum `e003` (p. 4 Eq. (3), p. 11 Eq. (5), p. 12 Eq. (6))**:
(1) At the top rank `r = Z` (`Z ≥ 1`), the printed Eq. (3) / Eq. (5) mid-rank argument
`r(Z - r)/Z` equals `0` (hitting the `log 0` singularity).
(2) For every even `Z = 2 m` with `m ≥ 3` (`Z ≥ 6`), the unnormalized midpoint argument
`printedMidRankArg Z m = m / 2 > 1`, so `Real.log (printedMidRankArg Z m) > 0 ≥ bestRankScore Z r'`
for every `1 ≤ r' ≤ Z`, violating scale normalization between `M₁` and `M₂`.
(3) Eq. (6) (p. 12) writes `arg max_{j ∈ {1..Z}, j ≤ K} s^{AZ}(j)`, restricting the search to the
first `K` indices: on `Z = 3, K = 1` with scores `s = ![0, 0, 1]`, the unique maximizer over all
candidates is index `2` (score `1`), whereas every index `j < 1` has score `0 < 1`. -/
theorem erratum_e003_eq3_eq5_log_zero_and_eq6_index_truncation :
    (∀ {Z : ℕ}, 1 ≤ Z → printedMidRankArg Z Z = 0) ∧
    (∀ {m : ℕ}, 3 ≤ m →
      let Z := 2 * m
      printedMidRankArg Z m = (m : ℝ) / 2 ∧
      1 < printedMidRankArg Z m ∧
      0 < Real.log (printedMidRankArg Z m) ∧
      ∀ r' : ℕ, 1 ≤ r' → r' ≤ Z → bestRankScore Z r' < Real.log (printedMidRankArg Z m)) ∧
    (let s : Fin 3 → ℝ := ![0, 0, 1]
     (∀ j : Fin 3, s j ≤ s 2) ∧
     (∀ j : Fin 3, (j : ℕ) < 1 → s j < s 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Z _
    unfold printedMidRankArg; ring
  · intro m hm
    dsimp only
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by linarith
    have hval : printedMidRankArg (2 * m) m = (m : ℝ) / 2 := by
      unfold printedMidRankArg
      push_cast
      field_simp [ne_of_gt hmpos]
      ring
    have hgt1 : 1 < printedMidRankArg (2 * m) m := by rw [hval]; linarith
    have hlogpos : 0 < Real.log (printedMidRankArg (2 * m) m) := Real.log_pos hgt1
    refine ⟨hval, hgt1, hlogpos, ?_⟩
    intro r' hr'1 hr'Z
    have hZpos : (0 : ℝ) < (2 * m : ℕ) := by exact_mod_cast (by omega : 0 < 2 * m)
    have hr'pos : (0 : ℝ) < r' := by exact_mod_cast (by omega : 0 < r')
    have hr'le : (r' : ℝ) ≤ (2 * m : ℕ) := by exact_mod_cast hr'Z
    have hbest_le0 : bestRankScore (2 * m) r' ≤ 0 :=
      Real.log_nonpos (le_of_lt (div_pos hr'pos hZpos)) ((div_le_one hZpos).mpr hr'le)
    linarith
  · dsimp only
    constructor
    · intro j; fin_cases j <;> norm_num
    · intro j hj
      fin_cases j
      · norm_num
      · simp at hj
      · simp at hj

/-! ## Section 4: Theorem 1 Near-Optimality Audit & Repaired Bound (`c004`, `e004`) -/

/-- **Claim `c004` (Repaired Theorem 1 near-optimality guarantee, p. 13)**:
On a finite probability space `d : FinDist Ω` and finite architecture space `𝒜`, assume:
(1) **Candidate Coverage**: the surviving pool `S_filt` contains an `ε_cov`-near-optimal
    architecture `a_near` (`Q_opt - Q a_near ≤ ε_cov`);
(2) **Uniform Proxy Faithfulness**: with probability at least `1 - δ_fail`, the proxy score
    `s_hat ω` uniformly approximates true quality `Q` on `S_filt` within `ε_proxy`;
(3) **Full-Pool Selection**: `a_hat ω` maximizes `s_hat ω` over all `a ∈ S_filt`.
Then with probability at least `1 - δ_fail`, `Q_opt - Q (a_hat ω) ≤ ε_cov + 2 ε_proxy`. -/
theorem repaired_near_optimality_with_coverage_proxy_and_ranking
    {Ω 𝒜 : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype 𝒜] [DecidableEq 𝒜]
    (d : FinDist Ω) (S_filt : Finset 𝒜)
    (Q : 𝒜 → ℝ) (Q_opt : ℝ) (s_hat : Ω → 𝒜 → ℝ) (a_hat : Ω → 𝒜)
    {ε_cov ε_proxy δ_fail : ℝ}
    (hcov : ∃ a_near ∈ S_filt, Q_opt - Q a_near ≤ ε_cov)
    (hproxy : 1 - δ_fail ≤
      eventProb d (Finset.univ.filter fun ω => ∀ a ∈ S_filt, |s_hat ω a - Q a| ≤ ε_proxy))
    (hsel : ∀ ω, a_hat ω ∈ S_filt ∧ ∀ a ∈ S_filt, s_hat ω a ≤ s_hat ω (a_hat ω)) :
    1 - δ_fail ≤
      eventProb d (Finset.univ.filter fun ω => Q_opt - Q (a_hat ω) ≤ ε_cov + 2 * ε_proxy) := by
  rcases hcov with ⟨a_near, ha_near, hnear_gap⟩
  have hsub : (Finset.univ.filter fun ω => ∀ a ∈ S_filt, |s_hat ω a - Q a| ≤ ε_proxy) ⊆
      (Finset.univ.filter fun ω => Q_opt - Q (a_hat ω) ≤ ε_cov + 2 * ε_proxy) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have h1 : |s_hat ω a_near - Q a_near| ≤ ε_proxy := hω a_near ha_near
    have h2 : |s_hat ω (a_hat ω) - Q (a_hat ω)| ≤ ε_proxy := hω (a_hat ω) (hsel ω).1
    have hmax : s_hat ω a_near ≤ s_hat ω (a_hat ω) := (hsel ω).2 a_near ha_near
    rw [abs_le] at h1 h2
    linarith
  have hmono : eventProb d (Finset.univ.filter fun ω => ∀ a ∈ S_filt, |s_hat ω a - Q a| ≤ ε_proxy) ≤
      eventProb d (Finset.univ.filter fun ω => Q_opt - Q (a_hat ω) ≤ ε_cov + 2 * ε_proxy) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => d.nonneg ω
  exact le_trans hproxy hmono

/-- **Confirmed Erratum `e004` (Appendix p. 13, Theorem 1 near-optimality claim)**:
Refutes Theorem 1's unconditioned claim that QuProFS returns near-optimal architectures with high
probability solely from bounded `(D, W)` and low-rank Nyström structure, via three finite witnesses:
(1) **Incomplete coverage**: on `𝒜 = Fin (C + 1)` (`C ≥ 1`) with unique optimum `0` (`Q 0 = 1`,
    `Q a = 0` for `a ≠ 0`), any search restricted to a pool `S` omitting `0` incurs suboptimality
    gap `1` with probability `1`.
(2) **KTA 80% pre-filter drops the optimum**: on `𝒜 = Fin 5` with `Q 0 = 1, KTA 0 = 0` and
    `Q a = 0, KTA a = 1` for `a ≠ 0`, exact KTA filtering keeping scores `≥ 1/2` removes `0` and
    forces suboptimality gap `1` on every survivor even at zero proxy error.
(3) **Mid-rank (`M₂`) aggregation rejects an extreme-rank optimum**: on `Z = 3` candidates with
    ranks `![1, 2, 3]` and true quality `![0, 0, 1]`, `repairedMidRankScore 3` strictly selects
    index `1` (`Q = 0`) over the unique optimum index `2` (`Q = 1`), incurring suboptimality gap `1`. -/
theorem erratum_e004_theorem1_near_optimality_false :
    (∀ {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (d : FinDist Ω) {C : ℕ}, 1 ≤ C →
      let Q : Fin (C + 1) → ℝ := fun a => if a = 0 then 1 else 0
      ∀ (S : Finset (Fin (C + 1))) (a_hat : Ω → Fin (C + 1)),
        (0 : Fin (C + 1)) ∉ S →
        (∀ ω, a_hat ω ∈ S) →
        Q 0 = 1 ∧
        eventProb d (Finset.univ.filter fun ω => Q 0 - Q (a_hat ω) = 1) = 1) ∧
    (let Q : Fin 5 → ℝ := fun a => if a = 0 then 1 else 0
     let kta : Fin 5 → ℝ := fun a => if a = 0 then 0 else 1
     let S_filt : Finset (Fin 5) := Finset.univ.filter fun a => (1 / 2 : ℝ) ≤ kta a
     Q 0 = 1 ∧
     (0 : Fin 5) ∉ S_filt ∧
     S_filt.card = 4 ∧
     ∀ a ∈ S_filt, Q 0 - Q a = 1) ∧
    (let r : Fin 3 → ℕ := ![1, 2, 3]
     let Q : Fin 3 → ℝ := ![0, 0, 1]
     repairedMidRankScore 3 (r 0) < repairedMidRankScore 3 (r 1) ∧
     repairedMidRankScore 3 (r 2) < repairedMidRankScore 3 (r 1) ∧
     Q 2 - Q 1 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Ω _ _ d C _ Q S a_hat h0not hmem
    refine ⟨by simp [Q], ?_⟩
    have hall : (Finset.univ.filter fun ω : Ω => Q 0 - Q (a_hat ω) = 1) = Finset.univ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hne : a_hat ω ≠ 0 := fun h0 => h0not (h0 ▸ hmem ω)
      simp [Q, hne]
    rw [hall]
    exact d.sum_one
  · dsimp only
    have h0not : (0 : Fin 5) ∉ (Finset.univ.filter fun a : Fin 5 =>
        (1 / 2 : ℝ) ≤ if a = 0 then (0 : ℝ) else 1) := by
      simp
    have hfilt_eq : (Finset.univ.filter fun a : Fin 5 =>
        (1 / 2 : ℝ) ≤ if a = 0 then (0 : ℝ) else 1) = Finset.univ.erase (0 : Fin 5) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      by_cases ha : a = 0
      · subst ha; simp
      · simp [ha]; norm_num
    have hcard : (Finset.univ.filter fun a : Fin 5 =>
        (1 / 2 : ℝ) ≤ if a = 0 then (0 : ℝ) else 1).card = 4 := by
      rw [hfilt_eq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    refine ⟨by simp, h0not, hcard, ?_⟩
    intro a ha
    rw [hfilt_eq, Finset.mem_erase] at ha
    simp [ha.1]
  · dsimp only
    have hmid := repaired_hybrid_rank_aggregation_well_defined_and_symmetric.2.2.2.2
      (Z := 3) (r := 2) (by omega) (by omega) (by omega)
    refine ⟨hmid.1, hmid.2, by norm_num⟩

end QatlibQuantumMachineLearning.Papers.QuProFS25
