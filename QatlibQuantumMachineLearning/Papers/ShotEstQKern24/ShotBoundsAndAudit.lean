/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt

/-!
# Estimating the Number of Shots in Quantum Kernel Methods (`ShotEstQKern24`)

Formalization and source-level mathematical audit of:
Artur Miroszewski, Marco Fellous Asiani, Jakub Mielczarek, Bertrand Le Saux, and Jakub Nalepa,
*In Search of Quantum Advantage: Estimating the Number of Shots in Quantum Kernel Methods*,
`arXiv:2407.15776v1` (22 Jul 2024).

## Contents

1. **Fidelity Quantum Kernel Bernoulli Process, Spread Bound & Matrix-Wide Separation (`c001`)**:
   - Exact finite Binomial distribution `binomDist`, mean `p`, variance `p(1 - p)/N`,
     finite-distribution Chebyshev bound, Section 3.1 Eq. (12) / App. C.1.1 Eqs. (44)–(46)
     spread bound `fqk_spread_chebyshev_bound` (including zero-variance boundary endpoints
     `κ ∈ {0, 1}`), asymptotic consistency `N → ∞` (`fqk_estimator_consistent_tendsto`),
     per-entry vs. matrix-wide union-bound confidence separation & circuit-run totals
     `N_total^{FQ} = N m(m-1)/2`, `N_total^{PQ} = 3 m N`
     (`matrix_wide_confidence_vs_per_entry_and_total_runs`), and Haar fidelity standard
     deviation `σ(κ_Haar) = 2^{-n} √((1 - 2^{-n})/(1 + 2^{-n}))` (`haar_fidelity_std_and_limit`).

2. **Concentration Avoidance, One-Qubit Tomography & Dataset Scale Identities (`c002` + `e002`, `e003`)**:
   - Exact one-qubit tomography affine relations Eq. (5) & Eq. (77)
     (`oneQubit_tomography_affine_maps`), exact Binomial correct-side events Eq. (14) &
     Eqs. (68)–(72) with exact integer vs. non-integer ceiling rounding `⌈N μ_M⌉ - 1`, strict-tie
     exclusion, and endpoint behavior (`binom_correct_side_exact_events`), fidelity specialization
     Eqs. (15)–(16), (74)–(76) with exact small-`κ` asymptotic scaling
     `κ · log_{1-κ}(1 - P_CA) → ln(1 / (1 - P_CA))`
     (`fqk_concentration_avoidance_log_iff_and_asymptotic`), and dataset-level projected-kernel
     scale identities Section 3.4 Eqs. (29)–(31) (`pqk_dataset_scale_identities`).
   - Confirmed counterexample `erratum_e002_cdf_noninteger_rounding` (App. C.2 Eqs. (70), (73)
     drop `k = ⌊N μ_M⌋` whenever `N μ_M ∉ ℤ`, e.g., every odd `N` at `μ_M = 1/2`) and
     `erratum_e003_normal_approx_pqk_inversion` (Section 3.2 p. 8 inline `Ñ_CA^{PQ}` multiplies
     instead of dividing by `(E[M̂] - μ_M)^2`).

3. **Projected Quantum Kernel Variance Propagation (`c003` + `e001`)**:
   - Exact 1-qubit Schatten 2-norm identity App. C.1.2 Eqs. (50)–(51)
     (`schatten2_sq_oneQubit_diff`), correlated-sum variance bound Eq. (54)
     (`finVar_sum_le_card_mul_sum`), repaired Bernoulli variance for tomography coordinates
     `Var[ρ̂^D] = ρ^D(1 - ρ^D)/N` vs. `Var[ρ̂^{R,I}] = (1/4 - (ρ^{R,I})^2)/N`
     (`pqk_repaired_tomography_variance`), repaired first-order delta-method variance bound AND
     exact non-approximate finite-sample upward bias + global Lipschitz MSE bound for `κ̂ = exp(-γ X̂)`
     (`pqk_repaired_delta_and_exact_mse_bounds`).
   - Confirmed counterexample `erratum_e001_pqk_offdiag_variance_formula` refuting App. C.1.2
     Eq. (48) (`Var[Ẑ_i] = Z_i(1 - Z_i)/N` for off-diagonal `Re(ρ_{01}), Im(ρ_{01}) ∈ [-1/2, 1/2]`,
     which yields negative variance at `|−⟩⟨−|`, zero variance at the maximally mixed concentration
     point `I/2`, and negative radicands in Eqs. (57), (60), (65)–(67)).

4. **Noisy Circuits, Error Budgets & Noisy Concentration Avoidance (`c004` + `e004`)**:
   - Exact noisy fidelity bias decomposition & Chebyshev/Popoviciu error budget Section 3.3
     Eqs. (18)–(23) & App. D.2 Eqs. (79)–(100) (`noisy_fqk_bias_and_chebyshev_budget`),
     exact depolarizing projected kernel `κ_f = κ^{(1 - p)^2}`, exact closed-form depolarizing
     error budget, and general Frobenius `O(p)` derivative (`noisy_pqk_depolarizing_exact_budget_and_first_order`),
     and exact App. D.4 Eqs. (110)–(118) / Eq. (24) noisy Poisson-binomial expectation reduction
     to the Binomial tail with `p = E[M̂_f]` (`noisy_poisson_binomial_expected_tail_eq_binomial`).
   - Confirmed counterexample `erratum_e004_noisy_budget_sign_and_linearization` refuting both
     the missing absolute value in Section 3.3 p. 9 `Δ_f^{FQ} = 2^{-n} - κ^{FQ}` and the
     linearized depolarizing projected-kernel budget Eq. (22) / Eq. (109) at `κ = e^{-2}`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ShotEstQKern24

open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability

/-! ## Section 1: Finite Variance, Chebyshev, and Binomial Distribution (`c001`) -/

/-- Finite-distribution variance `Var_p[f] = E_p[(f - E_p[f])^2]`. -/
def finVar {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℝ) : ℝ :=
  p.expect (fun ω => (f ω - p.expect f) ^ 2)

/-- Finite-distribution covariance `Cov_p[f, g] = E_p[(f - E_p[f])(g - E_p[g])]`. -/
def finCov {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f g : Ω → ℝ) : ℝ :=
  p.expect (fun ω => (f ω - p.expect f) * (g ω - p.expect g))

/-- Variance is nonnegative. -/
theorem finVar_nonneg {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℝ) :
    0 ≤ finVar p f := by
  unfold finVar FinDist.expect
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (p.nonneg ω) (sq_nonneg _)

/-- Variance equals second moment minus squared mean: `Var[f] = E[f^2] - (E[f])^2`. -/
theorem finVar_eq_expect_sq_sub_sq_expect {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℝ) :
    finVar p f = p.expect (fun ω => (f ω) ^ 2) - (p.expect f) ^ 2 := by
  unfold finVar FinDist.expect
  set μ := ∑ ω : Ω, p.prob ω * f ω
  have h1 :
      ∑ ω : Ω, p.prob ω * (f ω - μ) ^ 2 =
        (∑ ω : Ω, p.prob ω * (f ω) ^ 2) - 2 * μ * (∑ ω : Ω, p.prob ω * f ω) +
          μ ^ 2 * (∑ ω : Ω, p.prob ω) := by
    simp_rw [sub_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun ω _ => by ring
    · refine Finset.sum_congr rfl fun ω _ => by ring
  rw [h1, p.sum_one]
  change (∑ ω : Ω, p.prob ω * (f ω) ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
    (∑ ω : Ω, p.prob ω * (f ω) ^ 2) - μ ^ 2
  ring

/-- Affine transformation of variance: `Var[a * f + b] = a^2 * Var[f]`. -/
theorem finVar_affine {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f : Ω → ℝ) (a b : ℝ) :
    finVar p (fun ω => a * f ω + b) = a ^ 2 * finVar p f := by
  have hexp : p.expect (fun ω => a * f ω + b) = a * p.expect f + b := by
    unfold FinDist.expect
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc]
    have h1 : (∑ ω : Ω, p.prob ω * a * f ω) = a * ∑ ω : Ω, p.prob ω * f ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => by ring
    have h2 : (∑ ω : Ω, p.prob ω * b) = b := by
      rw [← Finset.sum_mul, p.sum_one, one_mul]
    rw [h1, h2]
  have hmul : a ^ 2 * finVar p f = ∑ ω : Ω, p.prob ω * (a * (f ω - p.expect f)) ^ 2 := by
    unfold finVar FinDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hmul]
  unfold finVar
  rw [hexp]
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun ω _ => by ring

/-- Cauchy–Schwarz inequality for finite-distribution covariance:
`|Cov[f, g]| ≤ √(Var[f] * Var[g])`. -/
theorem abs_finCov_le_sqrt_mul {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (f g : Ω → ℝ) :
    |finCov p f g| ≤ Real.sqrt (finVar p f * finVar p g) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun ω => Real.sqrt (p.prob ω) * (f ω - p.expect f))
    (fun ω => Real.sqrt (p.prob ω) * (g ω - p.expect g))
  have hlhs :
      (∑ ω : Ω, (Real.sqrt (p.prob ω) * (f ω - p.expect f)) *
        (Real.sqrt (p.prob ω) * (g ω - p.expect g))) = finCov p f g := by
    unfold finCov FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hsq : Real.sqrt (p.prob ω) * Real.sqrt (p.prob ω) = p.prob ω :=
      Real.mul_self_sqrt (p.nonneg ω)
    calc
      (Real.sqrt (p.prob ω) * (f ω - p.expect f)) *
          (Real.sqrt (p.prob ω) * (g ω - p.expect g))
        = (Real.sqrt (p.prob ω) * Real.sqrt (p.prob ω)) *
            ((f ω - p.expect f) * (g ω - p.expect g)) := by ring
      _ = p.prob ω * ((f ω - p.expect f) * (g ω - p.expect g)) := by rw [hsq]
  have hrhs1 :
      (∑ ω : Ω, (Real.sqrt (p.prob ω) * (f ω - p.expect f)) ^ 2) = finVar p f := by
    unfold finVar FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (p.nonneg ω)]
  have hrhs2 :
      (∑ ω : Ω, (Real.sqrt (p.prob ω) * (g ω - p.expect g)) ^ 2) = finVar p g := by
    unfold finVar FinDist.expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_pow, Real.sq_sqrt (p.nonneg ω)]
  rw [hlhs, hrhs1, hrhs2] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_sq_eq_abs] at hsqrt

/-- Finite-distribution Markov inequality for nonnegative functions. -/
theorem markov_finDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (g : Ω → ℝ) (hg : ∀ ω, 0 ≤ g ω) {t : ℝ} (ht : 0 < t) :
    eventProb p (Finset.univ.filter fun ω => t ≤ g ω) ≤ p.expect g / t := by
  rw [le_div_iff₀ ht]
  unfold eventProb FinDist.expect
  rw [Finset.sum_mul]
  calc
    ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ g ω), p.prob ω * t
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ g ω), p.prob ω * g ω := by
        refine Finset.sum_le_sum fun ω hω => ?_
        have hle : t ≤ g ω := (Finset.mem_filter.mp hω).2
        exact mul_le_mul_of_nonneg_left hle (p.nonneg ω)
    _ ≤ ∑ ω : Ω, p.prob ω * g ω := by
        refine Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (p.nonneg ω) (hg ω)

/-- Finite-distribution Chebyshev inequality `Pr[|f - E[f]| ≥ t] ≤ Var[f] / t^2`. -/
theorem chebyshev_finDist {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (p : FinDist Ω) (f : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    eventProb p (Finset.univ.filter fun ω => t ≤ |f ω - p.expect f|) ≤ finVar p f / t ^ 2 := by
  have hset :
      (Finset.univ.filter fun ω => t ≤ |f ω - p.expect f|) =
        (Finset.univ.filter fun ω => t ^ 2 ≤ (f ω - p.expect f) ^ 2) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hsq : t ^ 2 ≤ |f ω - p.expect f| ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (f ω - p.expect f)]) h
      simpa [sq_abs] using hsq
    · intro h
      have hsq : t ^ 2 ≤ |f ω - p.expect f| ^ 2 := by simpa [sq_abs] using h
      exact le_of_sq_le_sq hsq (abs_nonneg _)
  rw [hset]
  exact markov_finDist p (fun ω => (f ω - p.expect f) ^ 2) (fun _ => sq_nonneg _) (sq_pos_of_pos ht)

/-- Popoviciu's inequality on `[0, 1]`: any `[0, 1]`-valued random variable satisfies
`Var[f] ≤ E[f] * (1 - E[f]) ≤ 1 / 4`. -/
theorem finVar_le_quarter_of_mem_Icc {Ω : Type*} [Fintype Ω]
    (p : FinDist Ω) (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∀ ω, f ω ≤ 1) :
    finVar p f ≤ p.expect f * (1 - p.expect f) ∧ p.expect f * (1 - p.expect f) ≤ 1 / 4 := by
  have hsq_le : p.expect (fun ω => (f ω) ^ 2) ≤ p.expect f := by
    unfold FinDist.expect
    refine Finset.sum_le_sum fun ω _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (p.nonneg ω)
    nlinarith [hf0 ω, hf1 ω]
  constructor
  · rw [finVar_eq_expect_sq_sub_sq_expect]
    linarith
  · nlinarith [sq_nonneg (p.expect f - 1 / 2)]

/-- Binomial probability mass `C(N, k) p^k (1 - p)^(N - k)` on `Fin (N + 1)`. -/
def binomPMF (N : ℕ) (p : ℝ) (k : Fin (N + 1)) : ℝ :=
  (N.choose k.val : ℝ) * p ^ k.val * (1 - p) ^ (N - k.val)

/-- Binomial PMF values are nonnegative for `p ∈ [0, 1]`. -/
theorem binomPMF_nonneg (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : Fin (N + 1)) :
    0 ≤ binomPMF N p k := by
  unfold binomPMF
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- Binomial identity `(k + 1) * C(m + 1, k + 1) = (m + 1) * C(m, k)`. -/
private theorem succ_mul_choose_succ (m k : ℕ) :
    (k + 1) * (m + 1).choose (k + 1) = (m + 1) * m.choose k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k' =>
      have : Nat.choose 1 (k' + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [this]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.choose_succ_succ (m + 1) (k' + 1), mul_add, ih (k' + 1)]
      have h1 : (k' + 1 + 1) * (m + 1).choose (k' + 1) =
          (k' + 1) * (m + 1).choose (k' + 1) + (m + 1).choose (k' + 1) := by ring
      rw [h1, ih k', Nat.choose_succ_succ m k']
      ring

/-- Binomial PMF sums to `1` over `Fin (N + 1)`. -/
theorem binomPMF_sum_eq_one (N : ℕ) (p : ℝ) :
    ∑ k : Fin (N + 1), binomPMF N p k = 1 := by
  unfold binomPMF
  rw [Fin.sum_univ_eq_sum_range (fun k => (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k))]
  have h : ∑ m ∈ Finset.range (N + 1), p ^ m * (1 - p) ^ (N - m) * (N.choose m : ℝ) = 1 := by
    have hp := (add_pow p (1 - p) N).symm
    rwa [add_sub_cancel, one_pow] at hp
  calc
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k)
      = ∑ k ∈ Finset.range (N + 1), p ^ k * (1 - p) ^ (N - k) * (N.choose k : ℝ) :=
          Finset.sum_congr rfl fun k _ => by ring
    _ = 1 := h

/-- The finite Binomial distribution `Bin(N, p)` on `Fin (N + 1)`. -/
def binomDist (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist (Fin (N + 1)) where
  prob := binomPMF N p
  nonneg := binomPMF_nonneg N hp0 hp1
  sum_one := binomPMF_sum_eq_one N p

/-- Exact Binomial mean: `E[k] = N * p`. -/
theorem binomDist_expect_val (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binomDist N p hp0 hp1).expect (fun k => (k.val : ℝ)) = (N : ℝ) * p := by
  cases N with
  | zero =>
    unfold FinDist.expect binomDist binomPMF
    simp
  | succ m =>
    unfold FinDist.expect binomDist binomPMF
    rw [Fin.sum_univ_eq_sum_range (fun k =>
      ((m + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (m + 1 - k) * (k : ℝ))]
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm :
        ∀ k ∈ Finset.range (m + 1),
          ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * (1 - p) ^ (m + 1 - (k + 1)) *
              ((k + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * p * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
      intro k _
      have hch : ((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
        exact_mod_cast succ_mul_choose_succ m k
      have hsub : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
      rw [hsub, pow_succ]
      calc
        ((m + 1).choose (k + 1) : ℝ) * (p ^ k * p) * (1 - p) ^ (m - k) * ((k + 1 : ℕ) : ℝ)
          = (((k + 1 : ℕ) : ℝ) * ((m + 1).choose (k + 1) : ℝ)) * (p ^ k * p * (1 - p) ^ (m - k)) := by
              ring
        _ = (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) * (p ^ k * p * (1 - p) ^ (m - k)) := by
              rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) := by
              ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) = 1 := by
      have h : ∑ k ∈ Finset.range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) = 1 := by
        have hp := (add_pow p (1 - p) m).symm
        rwa [add_sub_cancel, one_pow] at hp
      calc
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)
          = ∑ k ∈ Finset.range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) :=
              Finset.sum_congr rfl fun k _ => by ring
        _ = 1 := h
    rw [hsum, mul_one]

/-- Exact Binomial falling second moment: `E[k * (k - 1)] = N * (N - 1) * p^2`. -/
theorem binomDist_expect_falling_sq (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binomDist N p hp0 hp1).expect (fun k => (k.val : ℝ) * ((k.val : ℝ) - 1)) =
      (N : ℝ) * ((N : ℝ) - 1) * p ^ 2 := by
  cases N with
  | zero =>
    unfold FinDist.expect binomDist binomPMF
    simp
  | succ m =>
    cases m with
    | zero =>
      unfold FinDist.expect binomDist binomPMF
      simp [Fin.sum_univ_two]
    | succ r =>
      unfold FinDist.expect binomDist binomPMF
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        ((r + 2).choose k : ℝ) * p ^ k * (1 - p) ^ (r + 2 - k) * ((k : ℝ) * ((k : ℝ) - 1)))]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have h1zero : ((r + 2).choose 1 : ℝ) * p ^ 1 * (1 - p) ^ (r + 2 - 1) *
          (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) = 0 := by norm_num
      rw [h1zero, add_zero]
      have hterm :
          ∀ k ∈ Finset.range (r + 1),
            ((r + 2).choose (k + 2) : ℝ) * p ^ (k + 2) * (1 - p) ^ (r + 2 - (k + 2)) *
                (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) =
              ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
                ((r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k)) := by
        intro k _
        have hch1 : ((k + 2 : ℕ) : ℝ) * ((r + 2).choose (k + 2) : ℝ) =
            ((r + 2 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ) := by
          exact_mod_cast succ_mul_choose_succ (r + 1) (k + 1)
        have hch2 : ((k + 1 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ) =
            ((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ) := by
          exact_mod_cast succ_mul_choose_succ r k
        have hch :
            (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) * ((r + 2).choose (k + 2) : ℝ) =
              (((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1)) * (r.choose k : ℝ) := by
          have hk1 : (((k + 2 : ℕ) : ℝ) - 1) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
          have hr1 : (((r + 2 : ℕ) : ℝ) - 1) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hk1, hr1]
          calc
            (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) * ((r + 2).choose (k + 2) : ℝ)
              = ((k + 1 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) * ((r + 2).choose (k + 2) : ℝ)) := by ring
            _ = ((k + 1 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ)) := by
                  rw [hch1]
            _ = ((r + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((r + 1).choose (k + 1) : ℝ)) := by ring
            _ = ((r + 2 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) * (r.choose k : ℝ)) := by rw [hch2]
            _ = (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) * (r.choose k : ℝ) := by ring
        have hsub : r + 2 - (k + 2) = r - k := by omega
        rw [hsub, pow_add]
        calc
          ((r + 2).choose (k + 2) : ℝ) * (p ^ k * p ^ 2) * (1 - p) ^ (r - k) *
              (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1))
            = ((((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) * ((r + 2).choose (k + 2) : ℝ)) *
                (p ^ k * p ^ 2 * (1 - p) ^ (r - k)) := by ring
          _ = ((((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1)) * (r.choose k : ℝ)) *
                (p ^ k * p ^ 2 * (1 - p) ^ (r - k)) := by rw [hch]
          _ = ((r + 2 : ℕ) : ℝ) * (((r + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
                ((r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hsum : ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k) = 1 := by
        have h : ∑ k ∈ Finset.range (r + 1), p ^ k * (1 - p) ^ (r - k) * (r.choose k : ℝ) = 1 := by
          have hp := (add_pow p (1 - p) r).symm
          rwa [add_sub_cancel, one_pow] at hp
        calc
          ∑ k ∈ Finset.range (r + 1), (r.choose k : ℝ) * p ^ k * (1 - p) ^ (r - k)
            = ∑ k ∈ Finset.range (r + 1), p ^ k * (1 - p) ^ (r - k) * (r.choose k : ℝ) :=
                Finset.sum_congr rfl fun k _ => by ring
          _ = 1 := h
      rw [hsum, mul_one]

/-- Exact Binomial proportion mean `E[k̂ / N] = p` and variance `Var[k̂ / N] = p (1 - p) / N`
(App. C.1.1 Eq. (45)). -/
theorem binomProp_mean_and_var {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (binomDist N p hp0 hp1).expect (fun k => (k.val : ℝ) / (N : ℝ)) = p ∧
    finVar (binomDist N p hp0 hp1) (fun k => (k.val : ℝ) / (N : ℝ)) = p * (1 - p) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hmean_raw := binomDist_expect_val N hp0 hp1
  have hmean : (binomDist N p hp0 hp1).expect (fun k => (k.val : ℝ) / (N : ℝ)) = p := by
    unfold FinDist.expect
    simp_rw [div_eq_mul_inv, ← mul_assoc]
    rw [← Finset.sum_mul]
    change (binomDist N p hp0 hp1).expect (fun k => (k.val : ℝ)) * (N : ℝ)⁻¹ = p
    rw [hmean_raw]
    field_simp [hNne]
  have hvar_raw : finVar (binomDist N p hp0 hp1) (fun k => (k.val : ℝ)) = (N : ℝ) * p * (1 - p) := by
    rw [finVar_eq_expect_sq_sub_sq_expect, hmean_raw]
    have hsq :
        (binomDist N p hp0 hp1).expect (fun k => ((k.val : ℝ)) ^ 2) =
          (binomDist N p hp0 hp1).expect (fun k => (k.val : ℝ) * ((k.val : ℝ) - 1)) +
            (binomDist N p hp0 hp1).expect (fun k => (k.val : ℝ)) := by
      unfold FinDist.expect
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsq, binomDist_expect_falling_sq N hp0 hp1, hmean_raw]
    ring
  have hvar :
      finVar (binomDist N p hp0 hp1) (fun k => (k.val : ℝ) / (N : ℝ)) = p * (1 - p) / (N : ℝ) := by
    have hfun : (fun k : Fin (N + 1) => (k.val : ℝ) / (N : ℝ)) =
        (fun k : Fin (N + 1) => (N : ℝ)⁻¹ * (k.val : ℝ) + 0) := by
      ext k; ring
    rw [hfun, finVar_affine, hvar_raw]
    field_simp [hNne]
  exact ⟨hmean, hvar⟩

/-- **Section 3.1 Eq. (12) & Appendix C.1.1 Eqs. (44)–(46)** (Fidelity Quantum Kernel Chebyshev
spread bound, including zero-variance endpoints `κ ∈ {0, 1}`):
For `N ≥ 1`, `κ ∈ [0, 1]`, `ε > 0`, `Δ > 0`, `P_spread ∈ [0, 1)`:
1. Unconditional Chebyshev tail: `Pr[|κ̂ - κ| ≥ ε Δ] ≤ κ(1 - κ) / (N (ε Δ)^2)`.
2. Shot sufficiency: if `N ≥ κ(1 - κ) / ((1 - P_spread)(ε Δ)^2)`, then
   `Pr[|κ̂ - κ| ≥ ε Δ] ≤ 1 - P_spread` and `Pr[|κ̂ - κ| < ε Δ] ≥ P_spread`.
3. Zero-concentration / unit-overlap endpoints: if `κ = 0` or `κ = 1`, `Pr[|κ̂ - κ| < ε Δ] = 1`
   for every `N ≥ 1`. -/
theorem fqk_spread_chebyshev_bound {N : ℕ} (hN : 1 ≤ N)
    {κ ε Δ Pspread : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hε : 0 < ε) (hΔ : 0 < Δ) (hP1 : Pspread < 1) :
    let d := binomDist N κ hκ0 hκ1
    let κHat : Fin (N + 1) → ℝ := fun k => (k.val : ℝ) / (N : ℝ)
    eventProb d (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|) ≤
        κ * (1 - κ) / ((N : ℝ) * (ε * Δ) ^ 2) ∧
      ((N : ℝ) ≥ κ * (1 - κ) / ((1 - Pspread) * (ε * Δ) ^ 2) →
        eventProb d (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|) ≤ 1 - Pspread ∧
        Pspread ≤ eventProb d (Finset.univ.filter fun k => |κHat k - κ| < ε * Δ)) ∧
      ((κ = 0 ∨ κ = 1) →
        eventProb d (Finset.univ.filter fun k => |κHat k - κ| < ε * Δ) = 1) := by
  intro d κHat
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have ht : 0 < ε * Δ := mul_pos hε hΔ
  have ⟨hmean, hvar⟩ := binomProp_mean_and_var hN hκ0 hκ1
  have hcheb :
      eventProb d (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|) ≤
        κ * (1 - κ) / ((N : ℝ) * (ε * Δ) ^ 2) := by
    have hc := chebyshev_finDist d κHat ht
    rw [hmean, hvar, div_div] at hc
    exact hc
  have hcompl :
      (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|)ᶜ =
        (Finset.univ.filter fun k => |κHat k - κ| < ε * Δ) := by
    ext k
    simp [not_le]
  have hsum1 :
      eventProb d (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|) +
        eventProb d (Finset.univ.filter fun k => |κHat k - κ| < ε * Δ) = 1 := by
    rw [← hcompl]
    exact eventProb_add_compl d _
  refine ⟨hcheb, ?_, ?_⟩
  · intro hNge
    have h1mP : 0 < 1 - Pspread := sub_pos.mpr hP1
    have hden : 0 < (1 - Pspread) * (ε * Δ) ^ 2 := mul_pos h1mP (sq_pos_of_pos ht)
    have hmul : κ * (1 - κ) ≤ (N : ℝ) * ((1 - Pspread) * (ε * Δ) ^ 2) := by
      have := (div_le_iff₀ hden).mp hNge
      linarith
    have hbound : κ * (1 - κ) / ((N : ℝ) * (ε * Δ) ^ 2) ≤ 1 - Pspread := by
      rw [div_le_iff₀ (mul_pos hNpos (sq_pos_of_pos ht))]
      linarith
    have hbad : eventProb d (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|) ≤ 1 - Pspread :=
      le_trans hcheb hbound
    exact ⟨hbad, by linarith⟩
  · intro hκend
    have hzero : κ * (1 - κ) = 0 := by rcases hκend with rfl | rfl <;> ring
    have hbad_le : eventProb d (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|) ≤ 0 := by
      simpa [hzero] using hcheb
    have hbad_ge : 0 ≤ eventProb d (Finset.univ.filter fun k => ε * Δ ≤ |κHat k - κ|) :=
      eventProb_nonneg d _
    linarith

/-- **Section 2.4 asymptotic consistency**: For any fixed `κ ∈ [0, 1]` and `δ > 0`,
`Pr[|κ̂_N - κ| ≥ δ] → 0` as `N → ∞`. -/
theorem fqk_estimator_consistent_tendsto {κ δ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ) :
    Filter.Tendsto
      (fun N : ℕ =>
        eventProb (binomDist (N + 1) κ hκ0 hκ1)
          (Finset.univ.filter fun k => δ ≤ |(k.val : ℝ) / ((N + 1 : ℕ) : ℝ) - κ|))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero
    (g := fun N : ℕ => κ * (1 - κ) / (((N + 1 : ℕ) : ℝ) * δ ^ 2))
    (fun N => eventProb_nonneg _ _) (fun N => ?_) ?_
  · have h := (fqk_spread_chebyshev_bound (Nat.succ_pos N) hκ0 hκ1 one_pos hδ (by norm_num : (0 : ℝ) < 1)).1
    simpa [one_mul] using h
  · have h1 : Filter.Tendsto (fun N : ℕ => (κ * (1 - κ) / δ ^ 2) * (((N + 1 : ℕ) : ℝ))⁻¹)
        Filter.atTop (nhds 0) := by
      have hinv : Filter.Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
      simpa using hinv.const_mul (κ * (1 - κ) / δ ^ 2)
    refine h1.congr fun N => ?_
    ring

/-- **Section 2.4 & Section 3.4 matrix-wide confidence separation and total circuit runs**:
1. For `M` kernel entries on a joint finite probability space where each entry has failure
   probability at most `1 - P_entry`, the union bound guarantees matrix-wide simultaneous
   accuracy with probability at least `1 - M * (1 - P_entry)` (separating per-entry confidence
   from matrix-wide confidence `P_matrix`, which requires `1 - P_entry ≤ (1 - P_matrix) / M`).
2. Total circuit-run counts for an `m`-point kernel matrix:
   `N_total^{FQ} = N * (m * (m - 1) / 2)` for `m(m-1)/2` off-diagonal pairs, and
   `N_total^{PQ} = 3 * m * N` for `m` states measured in `3` Pauli bases in parallel. -/
theorem matrix_wide_confidence_vs_per_entry_and_total_runs
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : FinDist Ω)
    {M : ℕ} (bad : Fin M → Finset Ω) {Pentry : ℝ}
    (hbad : ∀ e : Fin M, eventProb p (bad e) ≤ 1 - Pentry) (m N : ℕ) :
    1 - (M : ℝ) * (1 - Pentry) ≤
        eventProb p (Finset.univ.filter fun ω => ∀ e : Fin M, ω ∉ bad e) ∧
      (∀ Pmatrix : ℝ, (M : ℝ) * (1 - Pentry) ≤ 1 - Pmatrix →
        Pmatrix ≤ eventProb p (Finset.univ.filter fun ω => ∀ e : Fin M, ω ∉ bad e)) ∧
      (2 * (N * (m * (m - 1) / 2)) = N * (m * (m - 1))) ∧
      (∑ _ : Fin m, ∑ _ : Fin 3, N = 3 * m * N) := by
  set goodSet : Finset Ω := Finset.univ.filter fun ω => ∀ e : Fin M, ω ∉ bad e
  set unionBad : Finset Ω := Finset.univ.biUnion bad
  have hcompl : goodSet = unionBadᶜ := by
    ext ω
    simp [goodSet, unionBad]
  have hunion : eventProb p unionBad ≤ ∑ e : Fin M, eventProb p (bad e) := by
    unfold eventProb unionBad
    have hbi : ∀ (s : Finset (Fin M)),
        ∑ ω ∈ s.biUnion bad, p.prob ω ≤ ∑ e ∈ s, ∑ ω ∈ bad e, p.prob ω := by
      intro s
      refine Finset.induction_on s (by simp) fun a s ha ih => ?_
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      calc
        ∑ ω ∈ bad a ∪ s.biUnion bad, p.prob ω
          ≤ (∑ ω ∈ bad a ∪ s.biUnion bad, p.prob ω) + (∑ ω ∈ bad a ∩ s.biUnion bad, p.prob ω) :=
              le_add_of_nonneg_right (Finset.sum_nonneg fun ω _ => p.nonneg ω)
        _ = (∑ ω ∈ bad a, p.prob ω) + (∑ ω ∈ s.biUnion bad, p.prob ω) :=
              Finset.sum_union_inter
        _ ≤ (∑ ω ∈ bad a, p.prob ω) + ∑ e ∈ s, ∑ ω ∈ bad e, p.prob ω := by linarith
    exact hbi Finset.univ
  have hsum_le : ∑ e : Fin M, eventProb p (bad e) ≤ (M : ℝ) * (1 - Pentry) := by
    calc
      ∑ e : Fin M, eventProb p (bad e)
        ≤ ∑ _e : Fin M, (1 - Pentry) := Finset.sum_le_sum fun e _ => hbad e
      _ = (M : ℝ) * (1 - Pentry) := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hgood : 1 - (M : ℝ) * (1 - Pentry) ≤ eventProb p goodSet := by
    rw [hcompl]
    have hc := eventProb_add_compl p unionBad
    linarith
  have heven : 2 ∣ m * (m - 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k - 1), ?_⟩; ring
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this]; ring
  refine ⟨hgood, fun Pmatrix hle => by linarith, ?_, ?_⟩
  · calc
      2 * (N * (m * (m - 1) / 2)) = N * (2 * (m * (m - 1) / 2)) := by ring
      _ = N * (m * (m - 1)) := by rw [Nat.mul_div_cancel' heven]
  · simp [Finset.sum_const, Finset.card_univ]; ring

/-- **Section 2.4 p. 5 Haar fidelity kernel moments and asymptotic standard deviation**:
For `d = 2^n`, the exact Haar pure-state fidelity variance is
`Var[κ_Haar] = 2/(d(d+1)) - 1/d^2 = 2^{-2n} (1 - 2^{-n}) / (1 + 2^{-n})`,
its standard deviation is `σ(κ_Haar) = 2^{-n} √((1 - 2^{-n})/(1 + 2^{-n}))`, and
`2^n · σ(κ_Haar) → 1` as `n → ∞`. -/
theorem haar_fidelity_std_and_limit :
    (∀ n : ℕ,
      let d : ℝ := (2 : ℝ) ^ n
      2 / (d * (d + 1)) - (1 / d) ^ 2 = (1 / d) ^ 2 * ((1 - 1 / d) / (1 + 1 / d)) ∧
      Real.sqrt (2 / (d * (d + 1)) - (1 / d) ^ 2) =
        (1 / d) * Real.sqrt ((1 - 1 / d) / (1 + 1 / d))) ∧
    Filter.Tendsto
      (fun n : ℕ => Real.sqrt ((1 - ((2 : ℝ) ^ n)⁻¹) / (1 + ((2 : ℝ) ^ n)⁻¹)))
      Filter.atTop (nhds 1) := by
  constructor
  · intro n
    set d : ℝ := (2 : ℝ) ^ n
    have hd : 0 < d := pow_pos (by norm_num) n
    have hd1 : 0 < d + 1 := by linarith
    have h1d : 0 < 1 + 1 / d := by positivity
    have hvar : 2 / (d * (d + 1)) - (1 / d) ^ 2 = (1 / d) ^ 2 * ((1 - 1 / d) / (1 + 1 / d)) := by
      field_simp [ne_of_gt hd, ne_of_gt hd1, ne_of_gt h1d]
      ring
    refine ⟨hvar, ?_⟩
    rw [hvar, Real.sqrt_mul (sq_nonneg (1 / d)), Real.sqrt_sq (by positivity)]
  · have hpow : Filter.Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
    have hnum : Filter.Tendsto (fun n : ℕ => 1 - ((2 : ℝ) ^ n)⁻¹) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hpow
    have hden : Filter.Tendsto (fun n : ℕ => 1 + ((2 : ℝ) ^ n)⁻¹) Filter.atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hpow
    have hq : Filter.Tendsto
        (fun n : ℕ => (1 - ((2 : ℝ) ^ n)⁻¹) / (1 + ((2 : ℝ) ^ n)⁻¹))
        Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
      hnum.div hden (by norm_num)
    have hq1 : Filter.Tendsto
        (fun n : ℕ => (1 - ((2 : ℝ) ^ n)⁻¹) / (1 + ((2 : ℝ) ^ n)⁻¹))
        Filter.atTop (nhds 1) := by
      simpa using hq
    simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hq1

/-! ## Section 2: Concentration Avoidance, Tomography, and Dataset Scales (`c002` + `e002`, `e003`) -/

/-- Exact 1-qubit Pauli-eigenstate projectors `|0⟩⟨0|`, `|+⟩⟨+|`, `|+i⟩⟨+i|`. -/
def projZero : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
noncomputable def projPlusI : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -Complex.I / 2; Complex.I / 2, 1 / 2]

/-- **Section 2.2.3 Eq. (5) & Appendix C.2.2 Eq. (77)** (Exact 1-qubit tomography affine maps):
For every `2 × 2` Hermitian matrix `ρ` with `Tr[ρ] = 1`:
1. `Tr[|0⟩⟨0| ρ] = (ρ 0 0).re`,
2. `Tr[|+⟩⟨+| ρ] = (ρ 0 1).re + 1/2`,
3. `Tr[|+i⟩⟨+i| ρ] = 1/2 - (ρ 0 1).im`.
Moreover, if `ρ.PosSemidef`, then `(ρ 0 0).re ∈ [0, 1]`, `(ρ 0 1).re ∈ [-1/2, 1/2]`,
`(ρ 0 1).im ∈ [-1/2, 1/2]`, and all three Born probabilities lie in `[0, 1]`. -/
theorem oneQubit_tomography_affine_maps (ρ : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : ρ.IsHermitian) (htr : Matrix.trace ρ = 1) :
    (Matrix.trace (projZero * ρ)).re = (ρ 0 0).re ∧
    (Matrix.trace (projPlus * ρ)).re = (ρ 0 1).re + 1 / 2 ∧
    (Matrix.trace (projPlusI * ρ)).re = 1 / 2 - (ρ 0 1).im ∧
    (ρ.PosSemidef →
      0 ≤ (ρ 0 0).re ∧ (ρ 0 0).re ≤ 1 ∧
      -(1 / 2 : ℝ) ≤ (ρ 0 1).re ∧ (ρ 0 1).re ≤ 1 / 2 ∧
      -(1 / 2 : ℝ) ≤ (ρ 0 1).im ∧ (ρ 0 1).im ≤ 1 / 2) := by
  have h10 : ρ 1 0 = star (ρ 0 1) := by
    have := congr_fun (congr_fun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have htr_re : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have h := congr_arg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
  have hZ : (Matrix.trace (projZero * ρ)).re = (ρ 0 0).re := by
    simp [projZero, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hX : (Matrix.trace (projPlus * ρ)).re = (ρ 0 1).re + 1 / 2 := by
    simp only [projPlus, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h10,
      Complex.star_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im, Complex.conj_re, Complex.conj_im]
    linarith
  have hY : (Matrix.trace (projPlusI * ρ)).re = 1 / 2 - (ρ 0 1).im := by
    simp only [projPlusI, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, h10,
      Complex.star_def]
    simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.neg_re,
      Complex.I_re, Complex.I_im, Complex.div_ofNat_im, Complex.neg_im, Complex.one_re,
      Complex.one_im, Complex.conj_re, Complex.conj_im]
    linarith
  refine ⟨hZ, hX, hY, fun hpsd => ?_⟩
  have hquad : ∀ v : Fin 2 → ℂ, 0 ≤ (star v ⬝ᵥ ρ.mulVec v).re := fun v => by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    exact (Complex.nonneg_iff.mp h0).1
  have h00_ge : 0 ≤ (ρ 0 0).re := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hquad ![1, 0]
  have h11_ge : 0 ≤ (ρ 1 1).re := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hquad ![0, 1]
  have hplus_ge : 0 ≤ (ρ 0 0).re + (ρ 1 1).re + 2 * (ρ 0 1).re := by
    have h := hquad ![1, 1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h10, Complex.star_def, map_one, one_mul, mul_one,
      Complex.add_re, Complex.conj_re] at h
    linarith
  have hminus_ge : 0 ≤ (ρ 0 0).re + (ρ 1 1).re - 2 * (ρ 0 1).re := by
    have h := hquad ![1, -1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h10, Complex.star_def, map_one, map_neg, one_mul,
      mul_one, mul_neg, neg_mul, Complex.add_re, Complex.neg_re, Complex.conj_re] at h
    linarith
  have hplusI_ge : 0 ≤ (ρ 0 0).re + (ρ 1 1).re - 2 * (ρ 0 1).im := by
    have h := hquad ![1, Complex.I]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h10, Complex.star_def, map_one, one_mul, mul_one,
      Complex.conj_I, neg_mul] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.add_im, Complex.mul_im, Complex.conj_im] at h
    linarith
  have hminusI_ge : 0 ≤ (ρ 0 0).re + (ρ 1 1).re + 2 * (ρ 0 1).im := by
    have h := hquad ![1, -Complex.I]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, h10, Complex.star_def, map_one, one_mul, mul_one,
      map_neg, Complex.conj_I, neg_neg, mul_neg] at h
    simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.conj_im] at h
    linarith
  refine ⟨h00_ge, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Binomial cumulative distribution function `CDF(N, p, c) = Pr[K ≤ c]`. -/
def binomCDF (N : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (c : ℕ) : ℝ :=
  eventProb (binomDist N p hp0 hp1) (Finset.univ.filter fun k => k.val ≤ c)

/-- **Section 3.2 Eq. (14) & Appendix C.2 Eqs. (68)–(72)** (Exact Binomial correct-side events,
integer vs. non-integer rounding, strict-tie exclusion, and endpoints):
1. Left event (`M < μ_M`): if `0 < N * μ`, the exact strict event `{k | (k : ℝ) < N * μ}` equals
   `{k | k ≤ ⌈N * μ⌉₊ - 1}`, whose probability is `binomCDF N M (⌈N * μ⌉₊ - 1)`.
   - When `N * μ = m` is a positive integer, `⌈N * μ⌉₊ - 1 = m - 1` and the tie `k = m` is
     strictly excluded.
   - When `N * μ` is NOT an integer (`⌊N * μ⌋₊ < N * μ`), `⌈N * μ⌉₊ - 1 = ⌊N * μ⌋₊`, NOT
     `⌊N * μ - 1⌋₊`.
   - When `N * μ ≤ 0`, the strict left event is empty (probability `0`).
2. Right event (`M > μ_M`): if `0 ≤ N * μ`, the exact strict event `{k | N * μ < (k : ℝ)}` equals
   `{k | ⌊N * μ⌋₊ < k}`, so `Pr[k > N * μ] = 1 - binomCDF N M ⌊N * μ⌋₊` (again excluding any
   integer tie `k = N * μ`).
3. Endpoint probabilities: at `M = 0` (`N * μ > 0`), `Pr[k < N * μ] = 1` and `Pr[k > N * μ] = 0`;
   at `M = 1` (`μ ≤ 1`), `Pr[k < N * μ] = 0` and `Pr[k > N * μ] = 0` when `μ = 1`. -/
theorem binom_correct_side_exact_events (N : ℕ) {M μ : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1) :
    (0 < (N : ℝ) * μ →
      eventProb (binomDist N M hM0 hM1) (Finset.univ.filter fun k => (k.val : ℝ) < (N : ℝ) * μ) =
        binomCDF N M hM0 hM1 (Nat.ceil ((N : ℝ) * μ) - 1)) ∧
    ((N : ℝ) * μ ≤ 0 →
      eventProb (binomDist N M hM0 hM1) (Finset.univ.filter fun k => (k.val : ℝ) < (N : ℝ) * μ) = 0) ∧
    (∀ m : ℕ, 1 ≤ m → (N : ℝ) * μ = (m : ℝ) → Nat.ceil ((N : ℝ) * μ) - 1 = m - 1) ∧
    (0 < (N : ℝ) * μ → ((Nat.floor ((N : ℝ) * μ) : ℝ) < (N : ℝ) * μ) →
      Nat.ceil ((N : ℝ) * μ) - 1 = Nat.floor ((N : ℝ) * μ)) ∧
    (0 ≤ (N : ℝ) * μ →
      eventProb (binomDist N M hM0 hM1) (Finset.univ.filter fun k => (N : ℝ) * μ < (k.val : ℝ)) =
        1 - binomCDF N M hM0 hM1 (Nat.floor ((N : ℝ) * μ))) ∧
    (0 < (N : ℝ) * μ →
      eventProb (binomDist N 0 le_rfl zero_le_one)
        (Finset.univ.filter fun k => (k.val : ℝ) < (N : ℝ) * μ) = 1) ∧
    (μ ≤ 1 →
      eventProb (binomDist N 1 zero_le_one le_rfl)
        (Finset.univ.filter fun k => (k.val : ℝ) < (N : ℝ) * μ) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hpos
    unfold binomCDF
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hceil_pos : 1 ≤ Nat.ceil ((N : ℝ) * μ) :=
      Nat.succ_le_of_lt (Nat.ceil_pos.mpr hpos)
    constructor
    · intro hlt
      have hlt_ceil : k.val < Nat.ceil ((N : ℝ) * μ) := by
        by_contra hge
        push Not at hge
        have h1 : (N : ℝ) * μ ≤ (Nat.ceil ((N : ℝ) * μ) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil ((N : ℝ) * μ) : ℝ) ≤ (k.val : ℝ) := Nat.cast_le.mpr hge
        linarith
      omega
    · intro hle
      have hlt_ceil : k.val < Nat.ceil ((N : ℝ) * μ) := by omega
      by_contra hge
      push Not at hge
      have := Nat.ceil_le.mpr hge
      omega
  · intro hle
    have hempty : (Finset.univ.filter fun k : Fin (N + 1) => (k.val : ℝ) < (N : ℝ) * μ) = ∅ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt]
      exact le_trans hle (Nat.cast_nonneg _)
    simp [eventProb, hempty]
  · intro m hm heq
    rw [heq, Nat.ceil_natCast]
  · intro hpos hnotint
    have hlt_succ : (N : ℝ) * μ < (Nat.floor ((N : ℝ) * μ) + 1 : ℕ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ) * μ)
    have hceil_le : Nat.ceil ((N : ℝ) * μ) ≤ Nat.floor ((N : ℝ) * μ) + 1 :=
      Nat.ceil_le.mpr (le_of_lt hlt_succ)
    have hfloor_lt_ceil : Nat.floor ((N : ℝ) * μ) < Nat.ceil ((N : ℝ) * μ) := by
      by_contra hge
      push Not at hge
      have := le_trans (Nat.le_ceil ((N : ℝ) * μ)) (Nat.cast_le.mpr hge)
      linarith
    omega
  · intro hnonneg
    have hcompl :
        (Finset.univ.filter fun k : Fin (N + 1) => (N : ℝ) * μ < (k.val : ℝ)) =
          (Finset.univ.filter fun k : Fin (N + 1) => k.val ≤ Nat.floor ((N : ℝ) * μ))ᶜ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, not_le]
      rw [Nat.floor_lt hnonneg]
    rw [hcompl]
    have hadd := eventProb_add_compl (binomDist N M hM0 hM1)
      (Finset.univ.filter fun k : Fin (N + 1) => k.val ≤ Nat.floor ((N : ℝ) * μ))
    unfold binomCDF
    linarith
  · intro hpos
    have hsub : (0 : Fin (N + 1)) ∈
        (Finset.univ.filter fun k : Fin (N + 1) => (k.val : ℝ) < (N : ℝ) * μ) := by
      simp [hpos]
    unfold eventProb binomDist binomPMF
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · simp
    · intro k _ hk
      have hkpos : k.val ≠ 0 := fun h => hk (Fin.ext h)
      simp [zero_pow hkpos]
    · intro h; exact absurd hsub h
  · intro hμ1
    unfold eventProb binomDist binomPMF
    refine Finset.sum_eq_zero fun k hk => ?_
    have hlt : (k.val : ℝ) < (N : ℝ) * μ := (Finset.mem_filter.mp hk).2
    have hkne : k.val ≠ N := by
      intro heq
      rw [heq] at hlt
      have : (N : ℝ) * μ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hμ1 (Nat.cast_nonneg N)
      linarith
    have hpos : N - k.val ≠ 0 := by omega
    simp [zero_pow hpos]

/-- **Section 3.2 Eqs. (15)–(16) & Appendix C.2.1 Eqs. (74)–(76)** (Fidelity kernel concentration
avoidance `μ_M = 0`, endpoints, and exact small-`κ` asymptotic scaling):
1. Exact probability of at least one success: `Pr[k̂ > 0] = 1 - (1 - M)^N` for all `M ∈ [0, 1]`.
2. Equivalence for `M ∈ (0, 1)` and `P_CA ∈ [0, 1)`:
   `Pr[k̂ > 0] ≥ P_CA ↔ (N : ℝ) ≥ Real.log (1 - P_CA) / Real.log (1 - M)`.
3. Endpoints: at `M = 0`, `Pr[k̂ > 0] = 0`; at `M = 1` (`N ≥ 1`), `Pr[k̂ > 0] = 1`; for `M < 1` and
   `P_CA = 1`, `Pr[k̂ > 0] < 1` for every finite `N`.
4. Exact small-`κ` asymptotic law (App. C.2.1 p. 24):
   `M * (Real.log (1 - P_CA) / Real.log (1 - M)) → Real.log (1 / (1 - P_CA))` as `M → 0^+`. -/
theorem fqk_concentration_avoidance_log_iff_and_asymptotic :
    (∀ (N : ℕ) {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1),
      eventProb (binomDist N M hM0 hM1) (Finset.univ.filter fun k => (0 : ℝ) < (k.val : ℝ)) =
        1 - (1 - M) ^ N) ∧
    (∀ (N : ℕ) {M Pca : ℝ}, 0 < M → M < 1 → Pca < 1 →
      (Pca ≤ 1 - (1 - M) ^ N ↔ Real.log (1 - Pca) / Real.log (1 - M) ≤ (N : ℝ))) ∧
    (∀ (N : ℕ), 1 ≤ N →
      (1 - (1 - (0 : ℝ)) ^ N = 0) ∧ (1 - (1 - (1 : ℝ)) ^ N = 1) ∧
      ∀ {M : ℝ}, M < 1 → 1 - (1 - M) ^ N < 1) ∧
    (∀ {Pca : ℝ}, Pca < 1 →
      Filter.Tendsto
        (fun M : ℝ => M * (Real.log (1 - Pca) / Real.log (1 - M)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 / (1 - Pca))))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N M hM0 hM1
    have h0 := (binom_correct_side_exact_events N hM0 hM1).2.2.2.2.1 (by simp : (0 : ℝ) ≤ (N : ℝ) * 0)
    simp only [mul_zero, Nat.floor_zero] at h0
    rw [h0]
    unfold binomCDF eventProb binomDist binomPMF
    have hfilt : (Finset.univ.filter fun k : Fin (N + 1) => k.val ≤ 0) = {(0 : Fin (N + 1))} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
        Fin.val_zero, Nat.le_zero]
    rw [hfilt, Finset.sum_singleton]
    simp
  · intro N M Pca hM0 hM1 hP1
    have h1mM_pos : 0 < 1 - M := sub_pos.mpr hM1
    have h1mM_lt1 : 1 - M < 1 := by linarith
    have hlog_neg : Real.log (1 - M) < 0 := Real.log_neg h1mM_pos h1mM_lt1
    have h1mP_pos : 0 < 1 - Pca := sub_pos.mpr hP1
    constructor
    · intro hge
      have hpow_le : (1 - M) ^ N ≤ 1 - Pca := by linarith
      have hlog_le : Real.log ((1 - M) ^ N) ≤ Real.log (1 - Pca) :=
        Real.log_le_log (pow_pos h1mM_pos N) hpow_le
      rw [Real.log_pow] at hlog_le
      exact (div_le_iff_of_neg hlog_neg).mpr hlog_le
    · intro hNge
      have hlog_le : (N : ℝ) * Real.log (1 - M) ≤ Real.log (1 - Pca) :=
        (div_le_iff_of_neg hlog_neg).mp hNge
      rw [← Real.log_pow] at hlog_le
      have hpow_le : (1 - M) ^ N ≤ 1 - Pca :=
        (Real.log_le_log_iff (pow_pos h1mM_pos N) h1mP_pos).mp hlog_le
      linarith
  · intro N hN
    refine ⟨by simp, by simp [zero_pow (Nat.ne_of_gt hN)], fun {M} hM1 => ?_⟩
    have : 0 < (1 - M) ^ N := pow_pos (sub_pos.mpr hM1) N
    linarith
  · intro Pca hP1
    have h1mP : 0 < 1 - Pca := sub_pos.mpr hP1
    -- `Real.log (1 - M) / M → -1` as `M → 0`
    have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun x : ℝ => 1 - x) := rfl
        rw [hfun, zero_sub] at hsub
        exact hsub
      simpa using h1.log (by norm_num : (1 - (0 : ℝ)) ≠ 0)
    have hslope : Filter.Tendsto (fun M : ℝ => Real.log (1 - M) / M)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
      have ht := hderiv.tendsto_slope_zero
      have hsub : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin (0 : ℝ) {0}ᶜ :=
        nhdsWithin_mono 0 fun x hx => ne_of_gt hx
      refine (ht.mono_left hsub).congr fun M => ?_
      simp [div_eq_mul_inv, mul_comm]
    have hquot :
        Filter.Tendsto (fun M : ℝ => Real.log (1 - Pca) / (Real.log (1 - M) / M))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (1 - Pca) / (-1))) :=
      tendsto_const_nhds.div hslope (by norm_num)
    have hlim : Real.log (1 - Pca) / (-1) = Real.log (1 / (1 - Pca)) := by
      rw [one_div, Real.log_inv]
      ring
    rw [hlim] at hquot
    refine hquot.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M hM
    have hMne : M ≠ 0 := ne_of_gt hM
    field_simp [hMne]

/-- **Section 3.4 Eqs. (29)–(31)** (Dataset-level projected quantum kernel scale identities):
Given `M_k^α(x_i) = μ + ε_k^α(x_i)` for `i ∈ Fin m`, `k ∈ Fin n`, `α ∈ Fin 3`, and
`κ^{PQ}(x_i, x_j) = exp(-γ ∑_k 2 ∑_α (ε_k^α(x_i) - ε_k^α(x_j))^2)`:
1. Pairwise identity (Eq. (29)):
   `-ln(κ^{PQ}(x_i, x_j)) / (6 γ n) = (1 / (3 n)) ∑_k ∑_α (ε_k^α(x_i) - ε_k^α(x_j))^2`.
2. Dataset double-average identity (Eq. (30)):
   `(1/m^2) ∑_{i, j} (-ln(κ^{PQ}(x_i, x_j)) / (6 γ n))`
   `= 2 * ((1/(3 m n)) ∑_{i,k,α} (ε_k^α(x_i))^2 - (1/(3 n)) ∑_{k,α} ((1/m) ∑_i ε_k^α(x_i))^2)`.
3. Exact Eq. (31) condition: the right-hand side equals `2 * (ε_R^2)^2` (so
   `ε_R^2 = √(-⟨ln κ^{PQ}⟩_K / (12 γ n))`) if and only if every coordinate is centered
   (`∀ k α, (1/m) ∑_i ε_k^α(x_i) = 0`), and in general `√(-⟨ln κ^{PQ}⟩_K / (12 γ n)) ≤ ε_R^2`. -/
theorem pqk_dataset_scale_identities {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {γ : ℝ} (hγ : 0 < γ) (ε : Fin m → Fin n → Fin 3 → ℝ) :
    let κPQ : Fin m → Fin m → ℝ := fun i j =>
      Real.exp (-γ * ∑ k : Fin n, 2 * ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2)
    let meanSq : ℝ := (∑ i : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α) ^ 2) / (3 * (m : ℝ) * (n : ℝ))
    let meanBiasSq : ℝ :=
      (∑ k : Fin n, ∑ α : Fin 3, ((∑ i : Fin m, ε i k α) / (m : ℝ)) ^ 2) / (3 * (n : ℝ))
    let avgNegLog : ℝ :=
      (∑ i : Fin m, ∑ j : Fin m, (-Real.log (κPQ i j) / (6 * γ * (n : ℝ)))) / ((m : ℝ) ^ 2)
    (∀ i j : Fin m,
      -Real.log (κPQ i j) / (6 * γ * (n : ℝ)) =
        (∑ k : Fin n, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2) / (3 * (n : ℝ))) ∧
    avgNegLog = 2 * (meanSq - meanBiasSq) ∧
    (avgNegLog / 2 ≤ meanSq) ∧
    (avgNegLog / 2 = meanSq ↔ ∀ (k : Fin n) (α : Fin 3), (∑ i : Fin m, ε i k α) / (m : ℝ) = 0) := by
  intro κPQ meanSq meanBiasSq avgNegLog
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hpair : ∀ i j : Fin m,
      -Real.log (κPQ i j) / (6 * γ * (n : ℝ)) =
        (∑ k : Fin n, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2) / (3 * (n : ℝ)) := by
    intro i j
    simp only [κPQ, Real.log_exp, ← Finset.mul_sum]
    field_simp [ne_of_gt hγ, ne_of_gt hnpos]
    ring
  have havg : avgNegLog = 2 * (meanSq - meanBiasSq) := by
    have hinner :
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2 =
          2 * (m : ℝ) * (∑ i : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α) ^ 2) -
            2 * ∑ k : Fin n, ∑ α : Fin 3, (∑ i : Fin m, ε i k α) ^ 2 := by
      have h1d : ∀ (a : Fin m → ℝ),
          ∑ i : Fin m, ∑ j : Fin m, (a i - a j) ^ 2 =
            2 * (m : ℝ) * (∑ i : Fin m, (a i) ^ 2) - 2 * (∑ i : Fin m, a i) ^ 2 := by
        intro a
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have s1 : (∑ i : Fin m, ∑ _j : Fin m, (a i) ^ 2) = (m : ℝ) * ∑ i : Fin m, (a i) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ, Finset.mul_sum]
        have s2 : (∑ _i : Fin m, ∑ j : Fin m, (a j) ^ 2) = (m : ℝ) * ∑ j : Fin m, (a j) ^ 2 := by
          simp [Finset.sum_const, Finset.card_univ]
        have s3 : (∑ i : Fin m, ∑ j : Fin m, 2 * a i * a j) = 2 * (∑ i : Fin m, a i) ^ 2 := by
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [s1, s2, s3]
        ring
      have hswap :
          (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2) =
            ∑ k : Fin n, ∑ α : Fin 3, ∑ i : Fin m, ∑ j : Fin m, (ε i k α - ε j k α) ^ 2 := by
        calc
          ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2
            = ∑ i : Fin m, ∑ k : Fin n, ∑ j : Fin m, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin m, ∑ j : Fin m, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2 :=
                Finset.sum_comm
          _ = ∑ k : Fin n, ∑ i : Fin m, ∑ α : Fin 3, ∑ j : Fin m, (ε i k α - ε j k α) ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
          _ = ∑ k : Fin n, ∑ α : Fin 3, ∑ i : Fin m, ∑ j : Fin m, (ε i k α - ε j k α) ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      have hswap_sq :
          (∑ k : Fin n, ∑ α : Fin 3, ∑ i : Fin m, (ε i k α) ^ 2) =
            ∑ i : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α) ^ 2 := by
        calc
          ∑ k : Fin n, ∑ α : Fin 3, ∑ i : Fin m, (ε i k α) ^ 2
            = ∑ k : Fin n, ∑ i : Fin m, ∑ α : Fin 3, (ε i k α) ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = ∑ i : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α) ^ 2 := Finset.sum_comm
      rw [hswap]
      simp_rw [h1d, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap_sq]
    have hsum_pair :
        ∑ i : Fin m, ∑ j : Fin m, (-Real.log (κPQ i j) / (6 * γ * (n : ℝ))) =
          (∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α - ε j k α) ^ 2) /
            (3 * (n : ℝ)) := by
      simp_rw [hpair, ← Finset.sum_div]
    change (∑ i : Fin m, ∑ j : Fin m, (-Real.log (κPQ i j) / (6 * γ * (n : ℝ)))) / ((m : ℝ) ^ 2) = _
    rw [hsum_pair, hinner]
    have hbias :
        meanBiasSq =
          (∑ k : Fin n, ∑ α : Fin 3, (∑ i : Fin m, ε i k α) ^ 2) /
            (3 * (n : ℝ) * (m : ℝ) ^ 2) := by
      change (∑ k : Fin n, ∑ α : Fin 3, ((∑ i : Fin m, ε i k α) / (m : ℝ)) ^ 2) / (3 * (n : ℝ)) = _
      simp_rw [div_pow, ← Finset.sum_div]
      rw [div_div]
      ring
    rw [hbias]
    change _ = 2 * ((∑ i : Fin m, ∑ k : Fin n, ∑ α : Fin 3, (ε i k α) ^ 2) /
      (3 * (m : ℝ) * (n : ℝ)) - _)
    field_simp [ne_of_gt hmpos, ne_of_gt hnpos]
  have hbias_nonneg : 0 ≤ meanBiasSq := by
    exact div_nonneg
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun α _ => sq_nonneg _)
      (by positivity)
  refine ⟨hpair, havg, by linarith, ?_⟩
  rw [havg]
  constructor
  · intro heq k α
    have hbias_zero : meanBiasSq = 0 := by linarith
    have hnum_zero : ∑ k : Fin n, ∑ α : Fin 3, ((∑ i : Fin m, ε i k α) / (m : ℝ)) ^ 2 = 0 := by
      have hden : (0 : ℝ) < 3 * (n : ℝ) := by positivity
      have := (div_eq_zero_iff.mp hbias_zero).resolve_right (ne_of_gt hden)
      exact this
    have hk_zero : ∑ α : Fin 3, ((∑ i : Fin m, ε i k α) / (m : ℝ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k' _ =>
        Finset.sum_nonneg fun α' _ => sq_nonneg _)).mp hnum_zero k (Finset.mem_univ k)
    have hα_zero : ((∑ i : Fin m, ε i k α) / (m : ℝ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun α' _ => sq_nonneg _)).mp hk_zero α (Finset.mem_univ α)
    exact sq_eq_zero_iff.mp hα_zero
  · intro hall
    have hbias_zero : meanBiasSq = 0 := by
      change (∑ k : Fin n, ∑ α : Fin 3, ((∑ i : Fin m, ε i k α) / (m : ℝ)) ^ 2) / (3 * (n : ℝ)) = 0
      simp [hall]
    linarith

/-- **Confirmed Erratum `e002`** (Appendix C.2 Eqs. (70) & (73), p. 23):
Rewriting `Pr[k < N μ_M]` as `CDF(k = N μ_M - 1) = Pr[K ≤ ⌊N μ_M - 1⌋]` fails whenever `N μ_M ∉ ℤ`
(in particular for EVERY odd `N` at the projected-kernel concentration value `μ_M = 1/2`):
1. At `N = 3, μ_M = 1/2, M = 1/4`: true `Pr[k < 3/2] = Pr[k ≤ 1] = 27/32`, whereas
   `CDF(3/2 - 1) = Pr[k ≤ ⌊1/2⌋] = Pr[k ≤ 0] = 27/64` (off by a factor of `2`).
2. At `N = 1, μ_M = 1/2, M = 1/4`: true `Pr[k < 1/2] = 3/4`, whereas `⌊1/2 - 1⌋ = -1` gives `0`. -/
theorem erratum_e002_cdf_noninteger_rounding :
    let hM0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
    let hM1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
    (eventProb (binomDist 3 (1 / 4) hM0 hM1)
        (Finset.univ.filter fun k => (k.val : ℝ) < (3 : ℝ) * (1 / 2)) = 27 / 32 ∧
      binomCDF 3 (1 / 4) hM0 hM1 (Nat.floor ((3 : ℝ) * (1 / 2) - 1)) = 27 / 64 ∧
      (27 / 32 : ℝ) ≠ 27 / 64) ∧
    (eventProb (binomDist 1 (1 / 4) hM0 hM1)
        (Finset.univ.filter fun k => (k.val : ℝ) < (1 : ℝ) * (1 / 2)) = 3 / 4 ∧
      Int.floor ((1 : ℝ) * (1 / 2) - 1) = -1 ∧
      eventProb (binomDist 1 (1 / 4) hM0 hM1)
        (Finset.univ.filter fun k => ((k.val : ℤ) ≤ Int.floor ((1 : ℝ) * (1 / 2) - 1))) = 0) := by
  have hM0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hM1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  have hfl3 : Nat.floor ((3 : ℝ) * (1 / 2) - 1) = 0 := by
    rw [Nat.floor_eq_zero]; norm_num
  have hfl1 : Int.floor ((1 : ℝ) * (1 / 2) - 1) = -1 := by
    rw [Int.floor_eq_iff]; norm_num
  refine ⟨⟨?_, ?_, by norm_num⟩, ⟨?_, hfl1, ?_⟩⟩
  · unfold eventProb binomDist binomPMF
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [Nat.choose]
  · rw [hfl3]
    unfold binomCDF eventProb binomDist binomPMF
    rw [Finset.sum_filter, Fin.sum_univ_four]
    norm_num [Nat.choose]
  · unfold eventProb binomDist binomPMF
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num [Nat.choose]
  · rw [hfl1]
    unfold eventProb binomDist binomPMF
    rw [Finset.sum_filter, Fin.sum_univ_two]
    norm_num

/-- **Confirmed Erratum `e003`** (Section 3.2 p. 8 inline formula immediately below Eq. (17)):
Eq. (17) states `N ≥ z^2 E[M̂](1 - E[M̂]) / (E[M̂] - μ_M)^2`, but the inline definition right below
prints `Ñ_CA^{PQ} = z^2 E[M̂](1 - E[M̂]) (E[M̂] - μ_M)^2` (multiplying instead of dividing by
`(E[M̂] - μ_M)^2`). Whenever `z > 0`, `M ∈ (0, 1)`, and `0 < |M - μ_M| < 1` (which ALWAYS holds for
`μ_M = 1/2` and `M ∈ (0, 1) \ {1/2}`), the printed `Ñ_CA^{PQ}` strictly violates Eq. (17)
(e.g., at `z = 2, M = 3/4, μ_M = 1/2`, printed `3/64 < 12 = Eq. (17)`). -/
theorem erratum_e003_normal_approx_pqk_inversion :
    (∀ {z M μ : ℝ}, 0 < z → 0 < M → M < 1 → 0 < |M - μ| → |M - μ| < 1 →
      z ^ 2 * M * (1 - M) * (M - μ) ^ 2 < z ^ 2 * M * (1 - M) / (M - μ) ^ 2) ∧
    ((2 : ℝ) ^ 2 * (3 / 4) * (1 - 3 / 4) * (3 / 4 - 1 / 2) ^ 2 = 3 / 64 ∧
      (2 : ℝ) ^ 2 * (3 / 4) * (1 - 3 / 4) / (3 / 4 - 1 / 2) ^ 2 = 12 ∧
      (3 / 64 : ℝ) < 12) := by
  refine ⟨fun {z M μ} hz hM0 hM1 hpos hlt1 => ?_, by norm_num, by norm_num, by norm_num⟩
  have hcoeff : 0 < z ^ 2 * M * (1 - M) := mul_pos (mul_pos (sq_pos_of_pos hz) hM0) (sub_pos.mpr hM1)
  have hd_pos : 0 < (M - μ) ^ 2 := by
    have : 0 < |M - μ| ^ 2 := sq_pos_of_pos hpos
    simpa [sq_abs] using this
  have hd_lt1 : (M - μ) ^ 2 < 1 := by
    have : |M - μ| ^ 2 < 1 ^ 2 := by nlinarith
    simpa [sq_abs] using this
  have h1 : (M - μ) ^ 2 < 1 / (M - μ) ^ 2 := by
    rw [lt_div_iff₀ hd_pos]
    nlinarith
  have hmul := mul_lt_mul_of_pos_left h1 hcoeff
  simpa [div_eq_mul_inv, mul_assoc] using hmul

/-! ## Section 3: Projected Quantum Kernel Variance Propagation (`c003` + `e001`) -/

/-- **Appendix C.1.2 Eqs. (50)–(51)**: Exact Schatten 2-norm squared of the difference of two
`2 × 2` Hermitian trace-1 density matrices in terms of `(ρ_{00}, Re(ρ_{01}), Im(ρ_{01}))`. -/
theorem schatten2_sq_oneQubit_diff (ρ σ : Matrix (Fin 2) (Fin 2) ℂ)
    (hρH : ρ.IsHermitian) (hσH : σ.IsHermitian)
    (hρtr : Matrix.trace ρ = 1) (hσtr : Matrix.trace σ = 1) :
    (Matrix.trace ((ρ - σ)ᴴ * (ρ - σ))).re =
      2 * (((ρ 0 0).re - (σ 0 0).re) ^ 2 +
           ((ρ 0 1).re - (σ 0 1).re) ^ 2 +
           ((ρ 0 1).im - (σ 0 1).im) ^ 2) := by
  have hρ00im : (ρ 0 0).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hρH 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hσ00im : (σ 0 0).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hσH 0) 0)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hρ11im : (ρ 1 1).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hρH 1) 1)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hσ11im : (σ 1 1).im = 0 := by
    have h := congr_arg Complex.im (congr_fun (congr_fun hσH 1) 1)
    simp [Matrix.conjTranspose_apply] at h; linarith
  have hρ10 : ρ 1 0 = star (ρ 0 1) := by
    have := congr_fun (congr_fun hρH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hσ10 : σ 1 0 = star (σ 0 1) := by
    have := congr_fun (congr_fun hσH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hρtr_re : (ρ 0 0).re + (ρ 1 1).re = 1 := by
    have h := congr_arg Complex.re hρtr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
  have hσtr_re : (σ 0 0).re + (σ 1 1).re = 1 := by
    have h := congr_arg Complex.re hσtr
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using h
  have hdiff11 : (ρ 1 1).re - (σ 1 1).re = -((ρ 0 0).re - (σ 0 0).re) := by linarith
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.sub_apply, Fin.sum_univ_two, hρ10, hσ10]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, hρ00im, hσ00im, hρ11im, hσ11im, hdiff11]
  ring

/-- **Appendix C.1.2 Eq. (54)**: For arbitrary (possibly correlated) random variables
`X_1, ..., X_n` on any finite probability space, `Var[∑_{k : Fin n} X_k] ≤ n * ∑_k Var[X_k]`. -/
theorem finVar_sum_le_card_mul_sum {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : FinDist Ω) (X : Fin n → Ω → ℝ) :
    finVar p (fun ω => ∑ k : Fin n, X k ω) ≤ (n : ℝ) * ∑ k : Fin n, finVar p (X k) := by
  have hexp : p.expect (fun ω => ∑ k : Fin n, X k ω) = ∑ k : Fin n, p.expect (X k) := by
    unfold FinDist.expect
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  unfold finVar
  rw [hexp]
  have hpt : ∀ ω : Ω,
      ((∑ k : Fin n, X k ω) - ∑ k : Fin n, p.expect (X k)) ^ 2 ≤
        (n : ℝ) * ∑ k : Fin n, (X k ω - p.expect (X k)) ^ 2 := by
    intro ω
    rw [← Finset.sum_sub_distrib]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (fun k => X k ω - p.expect (X k))
    simpa [Finset.sum_const, Finset.card_univ] using hcs
  unfold FinDist.expect
  calc
    ∑ ω : Ω, p.prob ω * ((∑ k : Fin n, X k ω) - ∑ k : Fin n, p.expect (X k)) ^ 2
      ≤ ∑ ω : Ω, p.prob ω * ((n : ℝ) * ∑ k : Fin n, (X k ω - p.expect (X k)) ^ 2) := by
          exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (p.nonneg ω)
    _ = (n : ℝ) * ∑ k : Fin n, ∑ ω : Ω, p.prob ω * (X k ω - p.expect (X k)) ^ 2 := by
          simp_rw [← mul_assoc, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr rfl fun ω _ => by ring

/-- Exact repaired single-shot variance factor `v_i(Z_i)` for the 6 tomography coordinates
`i ∈ Fin 6` (`i = 0, 3` diagonal `ρ_{00} ∈ [0, 1]`; `i = 1, 2, 4, 5` off-diagonal
`Re(ρ_{01}), Im(ρ_{01}) ∈ [-1/2, 1/2]`). -/
noncomputable def pqkCoordVarFactor (i : Fin 6) (z : ℝ) : ℝ :=
  if i.val = 0 ∨ i.val = 3 then z * (1 - z) else 1 / 4 - z ^ 2

/-- **Repaired Appendix C.1.2 Eq. (48)** (Exact tomography estimator variances):
From `N ≥ 1` Bernoulli shots estimating `M^D = ρ^D`, `M^R = ρ^R + 1/2`, `M^I = 1/2 - ρ^I`
(Eq. (5) & Eq. (77)):
1. Diagonal (`i = 0, 3`): `ρ̂^D = M̂^D` has exact mean `ρ^D` and variance `ρ^D (1 - ρ^D) / N`.
2. Real off-diagonal (`i = 1, 4`): `ρ̂^R = M̂^R - 1/2` has exact mean `ρ^R` and variance
   `(1/4 - (ρ^R)^2) / N` (NOT `ρ^R (1 - ρ^R) / N`).
3. Imaginary off-diagonal (`i = 2, 5`): `ρ̂^I = 1/2 - M̂^I` has exact mean `ρ^I` and variance
   `(1/4 - (ρ^I)^2) / N` (NOT `ρ^I (1 - ρ^I) / N`).
4. Every repaired variance factor lies in `[0, 1/4]` on physical 1-qubit density matrix entries. -/
theorem pqk_repaired_tomography_variance {N : ℕ} (hN : 1 ≤ N)
    {ρD ρR ρI : ℝ}
    (hD0 : 0 ≤ ρD) (hD1 : ρD ≤ 1)
    (hR0 : -(1 / 2 : ℝ) ≤ ρR) (hR1 : ρR ≤ 1 / 2)
    (hI0 : -(1 / 2 : ℝ) ≤ ρI) (hI1 : ρI ≤ 1 / 2) :
    have hMR0 : 0 ≤ ρR + 1 / 2 := by linarith
    have hMR1 : ρR + 1 / 2 ≤ 1 := by linarith
    have hMI0 : 0 ≤ 1 / 2 - ρI := by linarith
    have hMI1 : 1 / 2 - ρI ≤ 1 := by linarith
    (finVar (binomDist N ρD hD0 hD1) (fun k => (k.val : ℝ) / (N : ℝ)) =
        pqkCoordVarFactor 0 ρD / (N : ℝ)) ∧
    (finVar (binomDist N (ρR + 1 / 2) hMR0 hMR1) (fun k => (k.val : ℝ) / (N : ℝ) - 1 / 2) =
        pqkCoordVarFactor 1 ρR / (N : ℝ)) ∧
    (finVar (binomDist N (1 / 2 - ρI) hMI0 hMI1) (fun k => 1 / 2 - (k.val : ℝ) / (N : ℝ)) =
        pqkCoordVarFactor 2 ρI / (N : ℝ)) ∧
    (0 ≤ pqkCoordVarFactor 0 ρD ∧ pqkCoordVarFactor 0 ρD ≤ 1 / 4) ∧
    (0 ≤ pqkCoordVarFactor 1 ρR ∧ pqkCoordVarFactor 1 ρR ≤ 1 / 4) ∧
    (0 ≤ pqkCoordVarFactor 2 ρI ∧ pqkCoordVarFactor 2 ρI ≤ 1 / 4) := by
  have hMR0 : 0 ≤ ρR + 1 / 2 := by linarith
  have hMR1 : ρR + 1 / 2 ≤ 1 := by linarith
  have hMI0 : 0 ≤ 1 / 2 - ρI := by linarith
  have hMI1 : 1 / 2 - ρI ≤ 1 := by linarith
  have ⟨_, hvD⟩ := binomProp_mean_and_var hN hD0 hD1
  have ⟨_, hvR⟩ := binomProp_mean_and_var hN hMR0 hMR1
  have ⟨_, hvI⟩ := binomProp_mean_and_var hN hMI0 hMI1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [pqkCoordVarFactor, hvD]
  · have hfun : (fun k : Fin (N + 1) => (k.val : ℝ) / (N : ℝ) - 1 / 2) =
        (fun k : Fin (N + 1) => 1 * ((k.val : ℝ) / (N : ℝ)) + (-1 / 2)) := by ext k; ring
    rw [hfun, finVar_affine, hvR]
    simp only [pqkCoordVarFactor, Fin.val_one, one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte]
    ring
  · have hfun : (fun k : Fin (N + 1) => 1 / 2 - (k.val : ℝ) / (N : ℝ)) =
        (fun k : Fin (N + 1) => (-1) * ((k.val : ℝ) / (N : ℝ)) + (1 / 2)) := by ext k; ring
    rw [hfun, finVar_affine, hvI]
    simp only [pqkCoordVarFactor, Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self,
      ↓reduceIte]
    ring
  · simp only [pqkCoordVarFactor, Fin.val_zero, true_or, ↓reduceIte]
    exact ⟨mul_nonneg hD0 (sub_nonneg.mpr hD1), by nlinarith [sq_nonneg (ρD - 1 / 2)]⟩
  · simp only [pqkCoordVarFactor, Fin.val_one, one_ne_zero, OfNat.one_ne_ofNat, or_self, ↓reduceIte]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg ρR]⟩
  · simp only [pqkCoordVarFactor, Fin.val_two, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_self,
      ↓reduceIte]
    exact ⟨by nlinarith, by nlinarith [sq_nonneg ρI]⟩

/-- **Repaired Appendix C.1.2 Eqs. (55)–(67) & Exact Non-Approximate PQK Bias/MSE Bound**:
1. **Repaired first-order variance propagation**: Given `n` qubits, `6` tomography estimators
   `ZHat k i` on a joint finite probability space `p` with `E[ZHat k i] = Z k i` and repaired
   marginal variances `Var[ZHat k i] ≤ v k i / N` (`v k i ≥ 0`, allowing arbitrary correlations),
   the linearized projected kernel estimator
   `L(ω) = -γ κ ∑_k ∑_{i : Fin 6} g k i * (ZHat k i ω - Z k i)` satisfies
   `Var[L] ≤ (n * γ^2 * κ^2 / N) * ∑_k V_k^{repaired}`, where
   `V_k^{repaired} = (∑_{i : Fin 6} |g k i| * √(v k i))^2 = ∑_{i, j} |g k i| |g k j| √(v k i * v k j)`.
2. **Exact non-approximate finite-sample bias & Lipschitz Chebyshev bound**: For the true nonlinear
   estimator `XHat(ω) = ∑_k 2 ∑_{r : Fin 3} (ZHat k r ω - ZHat k (r+3) ω)^2` and
   `κHat(ω) = exp(-γ XHat(ω))` (`γ ≥ 0`):
   - `XHat` has exact nonnegative upward bias
     `E[XHat] - X = 2 * ∑_k ∑_{r : Fin 3} Var[ZHat k r - ZHat k (r+3)] ≥ 0`
     (so `κHat` is generally biased relative to `κ = exp(-γ X)`), and
   - By global Lipschitz continuity `|e^{-γ a} - e^{-γ b}| ≤ γ |a - b|` for `a, b ≥ 0`,
     for every `t > 0`, `Pr[|κHat - κ| ≥ t] ≤ γ^2 * E[(XHat - X)^2] / t^2` with NO delta-method
     approximation and NO independence assumption! -/
theorem pqk_repaired_delta_and_exact_mse_bounds
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {n : ℕ}
    (p : FinDist Ω) (ZHat : Fin n → Fin 6 → Ω → ℝ) (Z : Fin n → Fin 6 → ℝ)
    (hmean : ∀ k i, p.expect (ZHat k i) = Z k i)
    {N : ℕ} (hN : 1 ≤ N) (v : Fin n → Fin 6 → ℝ) (hv : ∀ k i, 0 ≤ v k i)
    (hvar : ∀ k i, finVar p (ZHat k i) ≤ v k i / (N : ℝ))
    (g : Fin n → Fin 6 → ℝ) {γ κ : ℝ} (hγ : 0 ≤ γ) :
    let L : Ω → ℝ := fun ω => -γ * κ * ∑ k : Fin n, ∑ i : Fin 6, g k i * (ZHat k i ω - Z k i)
    let VkRep : Fin n → ℝ := fun k => (∑ i : Fin 6, |g k i| * Real.sqrt (v k i)) ^ 2
    let XHat : Ω → ℝ := fun ω =>
      ∑ k : Fin n, 2 * ∑ r : Fin 3,
        (ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) ^ 2
    let X : ℝ :=
      ∑ k : Fin n, 2 * ∑ r : Fin 3,
        (Z k ⟨r.val, by omega⟩ - Z k ⟨r.val + 3, by omega⟩) ^ 2
    (finVar p L ≤ ((n : ℝ) * γ ^ 2 * κ ^ 2 / (N : ℝ)) * ∑ k : Fin n, VkRep k) ∧
    (∀ k : Fin n, VkRep k = ∑ i : Fin 6, ∑ j : Fin 6, |g k i| * |g k j| * Real.sqrt (v k i * v k j)) ∧
    (p.expect XHat - X =
      2 * ∑ k : Fin n, ∑ r : Fin 3,
        finVar p (fun ω => ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω)) ∧
    (0 ≤ p.expect XHat - X) ∧
    (∀ {t : ℝ}, 0 < t →
      eventProb p (Finset.univ.filter fun ω => t ≤ |Real.exp (-γ * XHat ω) - Real.exp (-γ * X)|) ≤
        γ ^ 2 * p.expect (fun ω => (XHat ω - X) ^ 2) / t ^ 2) := by
  intro L VkRep XHat X
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  -- Helper: single-qubit linear combination variance bound via Cauchy-Schwarz
  have hqubit_var : ∀ k : Fin n,
      finVar p (fun ω => ∑ i : Fin 6, g k i * (ZHat k i ω - Z k i)) ≤ VkRep k / (N : ℝ) := by
    intro k
    set fk : Ω → ℝ := fun ω => ∑ i : Fin 6, g k i * (ZHat k i ω - Z k i)
    have hfk_mean : p.expect fk = 0 := by
      unfold FinDist.expect fk
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ∑ ω : Ω, p.prob ω * (ZHat k i ω - Z k i) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.sum_one, one_mul]
        have := hmean k i
        unfold FinDist.expect at this
        linarith
      calc
        ∑ ω : Ω, p.prob ω * (g k i * (ZHat k i ω - Z k i))
          = g k i * ∑ ω : Ω, p.prob ω * (ZHat k i ω - Z k i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
        _ = 0 := by rw [hi, mul_zero]
    have hvar_eq :
        finVar p fk = ∑ i : Fin 6, ∑ j : Fin 6, g k i * g k j * finCov p (ZHat k i) (ZHat k j) := by
      unfold finVar finCov
      rw [hfk_mean]
      unfold FinDist.expect
      simp only [sub_zero, fk, sq, Finset.sum_mul, Finset.mul_sum]
      calc
        ∑ ω : Ω, ∑ j : Fin 6, ∑ i : Fin 6,
            p.prob ω * (g k i * (ZHat k i ω - Z k i) * (g k j * (ZHat k j ω - Z k j)))
          = ∑ j : Fin 6, ∑ ω : Ω, ∑ i : Fin 6,
              p.prob ω * (g k i * (ZHat k i ω - Z k i) * (g k j * (ZHat k j ω - Z k j))) :=
              Finset.sum_comm
        _ = ∑ j : Fin 6, ∑ i : Fin 6, ∑ ω : Ω,
              p.prob ω * (g k i * (ZHat k i ω - Z k i) * (g k j * (ZHat k j ω - Z k j))) := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ ω : Ω,
              p.prob ω * (g k i * (ZHat k i ω - Z k i) * (g k j * (ZHat k j ω - Z k j))) :=
              Finset.sum_comm
        _ = ∑ i : Fin 6, ∑ j : Fin 6, ∑ ω : Ω,
              g k i * g k j * (p.prob ω * ((ZHat k i ω - p.expect (ZHat k i)) *
                (ZHat k j ω - p.expect (ZHat k j)))) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
                Finset.sum_congr rfl fun ω _ => ?_
              rw [hmean k i, hmean k j]; ring
    rw [hvar_eq]
    have hterm_le : ∀ i j : Fin 6,
        g k i * g k j * finCov p (ZHat k i) (ZHat k j) ≤
          (|g k i| * Real.sqrt (v k i)) * (|g k j| * Real.sqrt (v k j)) / (N : ℝ) := by
      intro i j
      have hcov := abs_finCov_le_sqrt_mul p (ZHat k i) (ZHat k j)
      have hprod :
          finVar p (ZHat k i) * finVar p (ZHat k j) ≤
            (v k i / (N : ℝ)) * (v k j / (N : ℝ)) :=
        mul_le_mul (hvar k i) (hvar k j) (finVar_nonneg _ _) (div_nonneg (hv k i) (le_of_lt hNpos))
      have hsq : Real.sqrt (finVar p (ZHat k i) * finVar p (ZHat k j)) ≤
          Real.sqrt (v k i) * Real.sqrt (v k j) / (N : ℝ) := by
        calc
          Real.sqrt (finVar p (ZHat k i) * finVar p (ZHat k j))
            ≤ Real.sqrt ((v k i / (N : ℝ)) * (v k j / (N : ℝ))) := Real.sqrt_le_sqrt hprod
          _ = Real.sqrt (v k i / (N : ℝ)) * Real.sqrt (v k j / (N : ℝ)) :=
                Real.sqrt_mul (div_nonneg (hv k i) (le_of_lt hNpos)) _
          _ = (Real.sqrt (v k i) / Real.sqrt (N : ℝ)) * (Real.sqrt (v k j) / Real.sqrt (N : ℝ)) := by
                rw [Real.sqrt_div (hv k i), Real.sqrt_div (hv k j)]
          _ = Real.sqrt (v k i) * Real.sqrt (v k j) / (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
                ring
          _ = Real.sqrt (v k i) * Real.sqrt (v k j) / (N : ℝ) := by
                rw [Real.mul_self_sqrt (le_of_lt hNpos)]
      calc
        g k i * g k j * finCov p (ZHat k i) (ZHat k j)
          ≤ |g k i * g k j * finCov p (ZHat k i) (ZHat k j)| := le_abs_self _
        _ = |g k i| * |g k j| * |finCov p (ZHat k i) (ZHat k j)| := by
              rw [abs_mul, abs_mul]
        _ ≤ |g k i| * |g k j| * (Real.sqrt (v k i) * Real.sqrt (v k j) / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (le_trans hcov hsq) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (|g k i| * Real.sqrt (v k i)) * (|g k j| * Real.sqrt (v k j)) / (N : ℝ) := by ring
    calc
      ∑ i : Fin 6, ∑ j : Fin 6, g k i * g k j * finCov p (ZHat k i) (ZHat k j)
        ≤ ∑ i : Fin 6, ∑ j : Fin 6,
            (|g k i| * Real.sqrt (v k i)) * (|g k j| * Real.sqrt (v k j)) / (N : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
      _ = VkRep k / (N : ℝ) := by
            simp_rw [← Finset.sum_div]
            congr 1
            change (∑ i : Fin 6, ∑ j : Fin 6,
                (|g k i| * Real.sqrt (v k i)) * (|g k j| * Real.sqrt (v k j))) =
              (∑ i : Fin 6, |g k i| * Real.sqrt (v k i)) ^ 2
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
  have hL_var : finVar p L ≤ ((n : ℝ) * γ ^ 2 * κ ^ 2 / (N : ℝ)) * ∑ k : Fin n, VkRep k := by
    have hLfun : L = fun ω => (-γ * κ) * (∑ k : Fin n, ∑ i : Fin 6, g k i * (ZHat k i ω - Z k i)) + 0 := by
      ext ω; simp [L]
    rw [hLfun, finVar_affine]
    have hsum_var := finVar_sum_le_card_mul_sum p (fun k ω => ∑ i : Fin 6, g k i * (ZHat k i ω - Z k i))
    have hle_sum :
        (n : ℝ) * ∑ k : Fin n, finVar p (fun ω => ∑ i : Fin 6, g k i * (ZHat k i ω - Z k i)) ≤
          (n : ℝ) * ∑ k : Fin n, VkRep k / (N : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hqubit_var k) (Nat.cast_nonneg n)
    have hcomb := mul_le_mul_of_nonneg_left (le_trans hsum_var hle_sum) (sq_nonneg (-γ * κ))
    calc
      (-γ * κ) ^ 2 * finVar p (fun ω => ∑ k : Fin n, ∑ i : Fin 6, g k i * (ZHat k i ω - Z k i))
        ≤ (-γ * κ) ^ 2 * ((n : ℝ) * ∑ k : Fin n, VkRep k / (N : ℝ)) := hcomb
      _ = ((n : ℝ) * γ ^ 2 * κ ^ 2 / (N : ℝ)) * ∑ k : Fin n, VkRep k := by
            rw [← Finset.sum_div]; ring
  have hVk_expand : ∀ k : Fin n,
      VkRep k = ∑ i : Fin 6, ∑ j : Fin 6, |g k i| * |g k j| * Real.sqrt (v k i * v k j) := by
    intro k
    change (∑ i : Fin 6, |g k i| * Real.sqrt (v k i)) ^ 2 = _
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.sqrt_mul (hv k i)]; ring
  -- Part 2: Exact upward bias of XHat
  have hbias :
      p.expect XHat - X =
        2 * ∑ k : Fin n, ∑ r : Fin 3,
          finVar p (fun ω => ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) := by
    have hXHat_exp :
        p.expect XHat =
          2 * ∑ k : Fin n, ∑ r : Fin 3,
            p.expect (fun ω => (ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) ^ 2) := by
      unfold XHat FinDist.expect
      calc
        ∑ ω : Ω, p.prob ω * ∑ k : Fin n, 2 * ∑ r : Fin 3,
            (ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) ^ 2
          = ∑ ω : Ω, ∑ k : Fin n, ∑ r : Fin 3,
              2 * (p.prob ω * (ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) ^ 2) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ k : Fin n, ∑ ω : Ω, ∑ r : Fin 3,
              2 * (p.prob ω * (ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) ^ 2) :=
              Finset.sum_comm
        _ = ∑ k : Fin n, ∑ r : Fin 3, ∑ ω : Ω,
              2 * (p.prob ω * (ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) ^ 2) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = 2 * ∑ k : Fin n, ∑ r : Fin 3, ∑ ω : Ω,
              p.prob ω * (ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) ^ 2 := by
              simp_rw [← Finset.mul_sum]
    have hX_eq :
        X = 2 * ∑ k : Fin n, ∑ r : Fin 3,
            (p.expect (fun ω => ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω)) ^ 2 := by
      unfold X
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsub_exp :
          p.expect (fun ω => ZHat k ⟨r.val, by omega⟩ ω - ZHat k ⟨r.val + 3, by omega⟩ ω) =
            Z k ⟨r.val, by omega⟩ - Z k ⟨r.val + 3, by omega⟩ := by
        unfold FinDist.expect
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 := hmean k ⟨r.val, by omega⟩
        have h2 := hmean k ⟨r.val + 3, by omega⟩
        unfold FinDist.expect at h1 h2
        linarith
      rw [hsub_exp]
    rw [hXHat_exp, hX_eq, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [finVar_eq_expect_sq_sub_sq_expect]
  have hbias_nonneg : 0 ≤ p.expect XHat - X := by
    rw [hbias]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ => finVar_nonneg _ _)
  -- Part 3: Global 1-Lipschitz bound on exp(-u) for u ≥ 0
  have hexp_lip : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    intro a b ha hb
    have hle : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → Real.exp (-u) - Real.exp (-v) ≤ v - u := by
      intro u v hu huv
      have h1 : 1 - (v - u) ≤ Real.exp (-(v - u)) := by linarith [Real.add_one_le_exp (-(v - u))]
      have h2 : Real.exp (-u) * (1 - (v - u)) ≤ Real.exp (-v) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (-u)))
        have hexp_add : Real.exp (-u) * Real.exp (-(v - u)) = Real.exp (-v) := by
          rw [← Real.exp_add]; congr 1; ring
        rwa [hexp_add] at hmul
      have h3 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h4 : (v - u) * Real.exp (-u) ≤ v - u := by nlinarith
      linarith
    rcases le_total a b with hab | hba
    · have hge : 0 ≤ Real.exp (-a) - Real.exp (-b) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
      rw [abs_of_nonneg hge, abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith [hle ha hab]
    · have hle0 : Real.exp (-a) - Real.exp (-b) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))
      rw [abs_of_nonpos hle0, abs_of_nonneg (sub_nonneg.mpr hba)]
      linarith [hle hb hba]
  have hXHat_nn : ∀ ω, 0 ≤ XHat ω := fun ω =>
    Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => sq_nonneg _)
  have hX_nn : 0 ≤ X :=
    Finset.sum_nonneg fun k _ => mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ => sq_nonneg _)
  refine ⟨hL_var, hVk_expand, hbias, hbias_nonneg, fun {t} ht => ?_⟩
  have hsub_ev :
      (Finset.univ.filter fun ω => t ≤ |Real.exp (-γ * XHat ω) - Real.exp (-γ * X)|) ⊆
        (Finset.univ.filter fun ω => t ^ 2 ≤ γ ^ 2 * (XHat ω - X) ^ 2) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    have hlip := hexp_lip (mul_nonneg hγ (hXHat_nn ω)) (mul_nonneg hγ hX_nn)
    have hrew : |γ * XHat ω - γ * X| = γ * |XHat ω - X| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hγ]
    have hle_t : t ≤ γ * |XHat ω - X| := by
      have h1 : |Real.exp (-(γ * XHat ω)) - Real.exp (-(γ * X))| ≤ γ * |XHat ω - X| := by
        simpa [hrew] using hlip
      have h2 : |Real.exp (-γ * XHat ω) - Real.exp (-γ * X)| =
          |Real.exp (-(γ * XHat ω)) - Real.exp (-(γ * X))| := by
        simp [neg_mul]
      linarith
    have hsq : t ^ 2 ≤ (γ * |XHat ω - X|) ^ 2 :=
      sq_le_sq' (by linarith [mul_nonneg hγ (abs_nonneg (XHat ω - X))]) hle_t
    simpa [mul_pow, sq_abs] using hsq
  have hmono :
      eventProb p (Finset.univ.filter fun ω => t ≤ |Real.exp (-γ * XHat ω) - Real.exp (-γ * X)|) ≤
        eventProb p (Finset.univ.filter fun ω => t ^ 2 ≤ γ ^ 2 * (XHat ω - X) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_ev fun ω _ _ => p.nonneg ω
  have hmarkov := markov_finDist p (fun ω => γ ^ 2 * (XHat ω - X) ^ 2)
    (fun ω => mul_nonneg (sq_nonneg γ) (sq_nonneg _)) (sq_pos_of_pos ht)
  have hexp_pull :
      p.expect (fun ω => γ ^ 2 * (XHat ω - X) ^ 2) = γ ^ 2 * p.expect (fun ω => (XHat ω - X) ^ 2) := by
    unfold FinDist.expect
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by ring
  rw [hexp_pull] at hmarkov
  exact le_trans hmono hmarkov

/-- **Confirmed Erratum `e001`** (Appendix C.1.2 Eq. (48), propagating to Eqs. (57), (60), (65)–(67)
and Section 3.1 Eq. (12) `G^{PQ}`):
Eq. (48) writes `Var[Ẑ_i^(k)] = (1/N) Z_i^(k) (1 - Z_i^(k))` for ALL 6 coordinates
`Ẑ_i^(k) ∈ {ρ̂_{00}(x), Re(ρ̂_{01}(x)), Im(ρ̂_{01}(x)), ρ̂_{00}(y), Re(ρ̂_{01}(y)), Im(ρ̂_{01}(y))}`.
Because off-diagonal entries lie in `[-1/2, 1/2]` and satisfy `M^R = Z^R + 1/2`, `M^I = 1/2 - Z^I`,
their true variance is `(1/N)(1/4 - Z_i^2)`, refuting Eq. (48) on valid 1-qubit density matrices:
1. Pure state `|−⟩⟨−|` (`Z_2 = -1/2`): printed Eq. (48) yields NEGATIVE variance `-3/(4N) < 0`,
   whereas true variance is `0`.
2. Maximally mixed state `I/2` (the concentration point, `Z_2 = 0`): printed Eq. (48) yields `0`,
   whereas true variance is maximal `1/(4N) > 0`.
3. Valid pair `ρ(x) = [[1/2, -1/4], [-1/4, 1/2]]` (`Z_2 = -1/4`) and
   `ρ(y) = [[1/2, 1/4], [1/4, 1/2]]` (`Z_5 = 1/4`): the radicand `Z_2(1 - Z_2) Z_5(1 - Z_5)`
   inside `√(·)` in Eqs. (57), (60), (65)–(67) is strictly NEGATIVE (`-15/256 < 0`), while the
   repaired radicand `(1/4 - Z_2^2)(1/4 - Z_5^2) = 9/256 > 0`! -/
theorem erratum_e001_pqk_offdiag_variance_formula {N : ℕ} (hN : 1 ≤ N) :
    let rhoMinus : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2]
    let rhoMaxMix : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 0; 0, 1 / 2]
    let rhoNegQ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -1 / 4; -1 / 4, 1 / 2]
    let rhoPosQ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2]
    (rhoMinus.PosSemidef ∧ Matrix.trace rhoMinus = 1 ∧
      let z2 := (rhoMinus 0 1).re
      z2 * (1 - z2) / (N : ℝ) < 0 ∧ pqkCoordVarFactor 1 z2 / (N : ℝ) = 0) ∧
    (rhoMaxMix.PosSemidef ∧ Matrix.trace rhoMaxMix = 1 ∧
      let z2 := (rhoMaxMix 0 1).re
      z2 * (1 - z2) / (N : ℝ) = 0 ∧ pqkCoordVarFactor 1 z2 / (N : ℝ) = 1 / (4 * (N : ℝ)) ∧
      0 < pqkCoordVarFactor 1 z2 / (N : ℝ)) ∧
    (rhoNegQ.PosSemidef ∧ Matrix.trace rhoNegQ = 1 ∧
      rhoPosQ.PosSemidef ∧ Matrix.trace rhoPosQ = 1 ∧
      let z2 := (rhoNegQ 0 1).re
      let z5 := (rhoPosQ 0 1).re
      z2 * (1 - z2) * (z5 * (1 - z5)) = -(15 / 256 : ℝ) ∧
      z2 * (1 - z2) * (z5 * (1 - z5)) < 0 ∧
      pqkCoordVarFactor 1 z2 * pqkCoordVarFactor 4 z5 = 9 / 256) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hpsd_real : ∀ (r : ℝ), -(1 / 2 : ℝ) ≤ r → r ≤ 1 / 2 →
      (!![(1 / 2 : ℂ), (r : ℂ); (r : ℂ), 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    intro r hr0 hr1
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · rw [Complex.nonneg_iff]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      have hre_simple :
          (star (v 0) * ((1 / 2 : ℂ) * v 0 + (r : ℂ) * v 1) +
            star (v 1) * ((r : ℂ) * v 0 + (1 / 2 : ℂ) * v 1)).re =
            (1 / 4 + r / 2) * (((v 0).re + (v 1).re) ^ 2 + ((v 0).im + (v 1).im) ^ 2) +
            (1 / 4 - r / 2) * (((v 0).re - (v 1).re) ^ 2 + ((v 0).im - (v 1).im) ^ 2) := by
        simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
          Complex.one_re, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      have him_zero :
          0 = (star (v 0) * ((1 / 2 : ℂ) * v 0 + (r : ℂ) * v 1) +
            star (v 1) * ((r : ℂ) * v 0 + (1 / 2 : ℂ) * v 1)).im := by
        simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
          Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
          Complex.one_re, Complex.div_ofNat_im, Complex.one_im, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
      refine ⟨?_, him_zero⟩
      rw [hre_simple]
      nlinarith [sq_nonneg ((v 0).re + (v 1).re), sq_nonneg ((v 0).im + (v 1).im),
        sq_nonneg ((v 0).re - (v 1).re), sq_nonneg ((v 0).im - (v 1).im)]
  have htr_real : ∀ (r : ℂ),
      Matrix.trace (!![(1 / 2 : ℂ), r; r, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun r => by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa using hpsd_real (-1 / 2) (by norm_num) (by norm_num)
  · exact htr_real (-1 / 2)
  · have hval : ((!![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = -1 / 2 := by
      simp
    rw [hval]
    exact div_neg_of_neg_of_pos (by norm_num) hNpos
  · have hval : ((!![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = -1 / 2 := by
      simp
    rw [hval]
    simp [pqkCoordVarFactor]; norm_num
  · simpa using hpsd_real 0 (by norm_num) (by norm_num)
  · exact htr_real 0
  · simp
  · simp [pqkCoordVarFactor]; ring
  · simp [pqkCoordVarFactor]; positivity
  · simpa using hpsd_real (-1 / 4) (by norm_num) (by norm_num)
  · exact htr_real (-1 / 4)
  · simpa using hpsd_real (1 / 4) (by norm_num) (by norm_num)
  · exact htr_real (1 / 4)
  · have h1 : ((!![(1 / 2 : ℂ), -1 / 4; -1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = -1 / 4 := by
      simp
    have h2 : ((!![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = 1 / 4 := by
      simp
    rw [h1, h2]; norm_num
  · have h1 : ((!![(1 / 2 : ℂ), -1 / 4; -1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = -1 / 4 := by
      simp
    have h2 : ((!![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = 1 / 4 := by
      simp
    rw [h1, h2]; norm_num
  · have h1 : ((!![(1 / 2 : ℂ), -1 / 4; -1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = -1 / 4 := by
      simp
    have h2 : ((!![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2] : Matrix (Fin 2) (Fin 2) ℂ) 0 1).re = 1 / 4 := by
      simp
    rw [h1, h2]; simp [pqkCoordVarFactor]; norm_num

/-! ## Section 4: Noisy Circuits, Error Budgets & Concentration Avoidance (`c004` + `e004`) -/

/-- **Section 3.3 Eqs. (18)–(23) & Appendix D.2 Eqs. (79)–(100)** (Noisy fidelity quantum kernel
error budget and Popoviciu-sharpened Chebyshev shot bound):
Under `ρ_f = (1 - p) ρ + p ρ̃` (`κ = Tr[|0⟩⟨0| ρ]`, `κ_e = Tr[|0⟩⟨0| ρ̃]`, `κ_f = (1 - p) κ + p κ_e`):
1. Exact bias: `κ_f - κ = p * (κ_e - κ)`, so for `p ≥ 0`, `Δ > 0`, `κ_e ≠ κ`,
   `|κ_f - κ| ≤ Δ / 2 ↔ p ≤ Δ / (2 * |κ_e - κ|)` (Eqs. (22), (92), (99), with absolute value).
2. For any `[0, 1]`-valued noisy sample estimator `κ̂_f` with `E[κ̂_f] = κ_f` and `Var[κ̂_f] ≤ 1 / N`
   (and sharper Popoviciu bound `Var[κ̂_f] ≤ 1 / (4 N)` for `N` independent `[0, 1]` shots),
   whenever `|κ_f - κ| ≤ Δ / 2` and `N ≥ 4 / ((1 - P_target) * Δ^2)` (Eqs. (23), (100)),
   `Pr[|κ̂_f - κ| ≤ Δ] ≥ P_target`! -/
theorem noisy_fqk_bias_and_chebyshev_budget
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (dist : FinDist Ω)
    (κHatF : Ω → ℝ) {p κ κe Δ Ptarget : ℝ}
    (hp0 : 0 ≤ p) (hΔ : 0 < Δ) (hP1 : Ptarget < 1)
    (hmeanF : dist.expect κHatF = (1 - p) * κ + p * κe)
    {N : ℕ} (hN : 1 ≤ N) (hvarF : finVar dist κHatF ≤ 1 / (N : ℝ)) :
    let κf := (1 - p) * κ + p * κe
    (κf - κ = p * (κe - κ)) ∧
    (κe ≠ κ → (|κf - κ| ≤ Δ / 2 ↔ p ≤ Δ / (2 * |κe - κ|))) ∧
    (|κf - κ| ≤ Δ / 2 → (N : ℝ) ≥ 4 / ((1 - Ptarget) * Δ ^ 2) →
      Ptarget ≤ eventProb dist (Finset.univ.filter fun ω => |κHatF ω - κ| ≤ Δ)) := by
  intro κf
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hbias : κf - κ = p * (κe - κ) := by change (1 - p) * κ + p * κe - κ = _; ring
  refine ⟨hbias, ?_, ?_⟩
  · intro hne
    have habs : 0 < |κe - κ| := abs_pos.mpr (sub_ne_zero.mpr hne)
    rw [hbias, abs_mul, abs_of_nonneg hp0, le_div_iff₀ (by positivity : (0 : ℝ) < 2),
      le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |κe - κ|)]
    constructor <;> intro h <;> linarith
  · intro hbias_le hNge
    have hsub :
        (Finset.univ.filter fun ω => Δ < |κHatF ω - κ|) ⊆
          (Finset.univ.filter fun ω => Δ / 2 ≤ |κHatF ω - κf|) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
      have htri : |κHatF ω - κ| ≤ |κHatF ω - κf| + |κf - κ| := by
        simpa [sub_add_sub_cancel] using abs_add_le (κHatF ω - κf) (κf - κ)
      linarith
    have hcheb := chebyshev_finDist dist κHatF (half_pos hΔ)
    rw [hmeanF] at hcheb
    have h1mP : 0 < 1 - Ptarget := sub_pos.mpr hP1
    have hbound : finVar dist κHatF / (Δ / 2) ^ 2 ≤ 1 - Ptarget := by
      calc
        finVar dist κHatF / (Δ / 2) ^ 2
          ≤ (1 / (N : ℝ)) / (Δ / 2) ^ 2 :=
              div_le_div_of_nonneg_right hvarF (sq_nonneg _)
        _ = 4 / ((N : ℝ) * Δ ^ 2) := by field_simp [ne_of_gt hNpos, ne_of_gt hΔ]; ring
        _ ≤ 1 - Ptarget := by
              rw [div_le_iff₀ (mul_pos hNpos (sq_pos_of_pos hΔ))]
              have hmul := (div_le_iff₀ (mul_pos h1mP (sq_pos_of_pos hΔ))).mp hNge
              linarith
    have hbad : eventProb dist (Finset.univ.filter fun ω => Δ < |κHatF ω - κ|) ≤ 1 - Ptarget :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => dist.nonneg ω)
        (le_trans hcheb hbound)
    have hcompl :
        (Finset.univ.filter fun ω => |κHatF ω - κ| ≤ Δ) =
          (Finset.univ.filter fun ω => Δ < |κHatF ω - κ|)ᶜ := by
      ext ω; simp [not_lt]
    rw [hcompl]
    have hadd := eventProb_add_compl dist (Finset.univ.filter fun ω => Δ < |κHatF ω - κ|)
    linarith

/-- **Section 3.3 Eq. (22) & Appendix D.3 Eqs. (103)–(109)** (Exact depolarizing noisy projected
kernel, exact closed-form error budget, and general Frobenius `O(p)` derivative):
1. General Frobenius expansion (Eq. (104)): for Hermitian matrices `A, B` and real `p`,
   `Tr(((1-p) A + p B)^2).re = (1-p)^2 Tr(A^2).re + p^2 Tr(B^2).re + 2 p (1-p) Tr(A B).re`.
2. Exact depolarizing projected kernel: if `κ = exp(-γ S)` (`S ≥ 0`, `γ > 0`) and depolarizing
   noise scales every difference `∆ρ_{f,k} = (1 - p) ∆ρ_k`, then
   `κ_f(p) = exp(-γ (1 - p)^2 S) = κ ^ ((1 - p)^2)`.
3. Exact first-order derivative at `p = 0`:
   `HasDerivAt (fun p => κ ^ ((1 - p)^2)) (-2 * κ * Real.log κ) 0` (matching Eq. (106)/(109)).
4. **Exact non-approximate depolarizing error budget**: For `κ ∈ (0, 1)`, `p ∈ [0, 1]`, and
   `0 < Δ / 2 < 1 - κ`, we have `κ ≤ κ ^ ((1 - p)^2)` and
   `|κ ^ ((1 - p)^2) - κ| ≤ Δ / 2 ↔ p ≤ 1 - Real.sqrt (1 + Real.log (1 + Δ / (2 * κ)) / Real.log κ)`. -/
theorem noisy_pqk_depolarizing_exact_budget_and_first_order :
    (∀ {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (p : ℝ),
      let M := ((1 - p : ℝ) : ℂ) • A + (p : ℂ) • B
      (Matrix.trace (M * M)).re =
        (1 - p) ^ 2 * (Matrix.trace (A * A)).re + p ^ 2 * (Matrix.trace (B * B)).re +
          2 * p * (1 - p) * (Matrix.trace (A * B)).re) ∧
    (∀ {γ S : ℝ} (p : ℝ),
      Real.exp (-γ * ((1 - p) ^ 2 * S)) = (Real.exp (-γ * S)) ^ ((1 - p) ^ 2)) ∧
    (∀ {κ : ℝ}, 0 < κ →
      HasDerivAt (fun p : ℝ => κ ^ ((1 - p) ^ 2)) (-2 * κ * Real.log κ) 0) ∧
    (∀ {κ p Δ : ℝ}, 0 < κ → κ < 1 → 0 ≤ p → p ≤ 1 → 0 < Δ → Δ / 2 < 1 - κ →
      κ ≤ κ ^ ((1 - p) ^ 2) ∧
      (|κ ^ ((1 - p) ^ 2) - κ| ≤ Δ / 2 ↔
        p ≤ 1 - Real.sqrt (1 + Real.log (1 + Δ / (2 * κ)) / Real.log κ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ι _ A B p M
    have hAB : Matrix.trace (B * A) = Matrix.trace (A * B) := Matrix.trace_mul_comm B A
    have hmul :
        M * M =
          (((1 - p) ^ 2 : ℝ) : ℂ) • (A * A) + ((p ^ 2 : ℝ) : ℂ) • (B * B) +
            ((p * (1 - p) : ℝ) : ℂ) • (A * B) + ((p * (1 - p) : ℝ) : ℂ) • (B * A) := by
      ext i j
      simp only [M, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hmul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, hAB]
    simp only [smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    ring
  · intro γ S p
    rw [← Real.exp_mul]
    congr 1; ring
  · intro κ hκ
    have h1 : HasDerivAt (fun p : ℝ => (1 - p) ^ 2) (-2) 0 := by
      have ha : HasDerivAt (fun p : ℝ => 1 - p) (-1) 0 := by
        have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
        have hfun : ((fun _ : ℝ => (1 : ℝ)) - id) = (fun p : ℝ => 1 - p) := rfl
        rw [hfun, zero_sub] at hsub
        exact hsub
      have hb := ha.pow 2
      have hfun : ((fun p : ℝ => 1 - p) ^ 2) = (fun p : ℝ => (1 - p) ^ 2) := rfl
      rw [hfun] at hb
      convert hb using 1
      norm_num
    have h2 : HasDerivAt (fun p : ℝ => Real.exp (Real.log κ * (1 - p) ^ 2))
        (Real.exp (Real.log κ * (1 - 0) ^ 2) * (Real.log κ * (-2))) 0 :=
      (h1.const_mul (Real.log κ)).exp
    have hfun : (fun p : ℝ => κ ^ ((1 - p) ^ 2)) =
        (fun p : ℝ => Real.exp (Real.log κ * (1 - p) ^ 2)) := by
      ext p
      rw [Real.rpow_def_of_pos hκ]
    rw [hfun]
    convert h2 using 1
    simp only [sub_zero, one_pow, mul_one, Real.exp_log hκ]
    ring
  · intro κ p Δ hκ0 hκ1 hp0 hp1 hΔ hΔlt
    have hlog_neg : Real.log κ < 0 := Real.log_neg hκ0 hκ1
    have h1mp_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1mp_sq_le : (1 - p) ^ 2 ≤ 1 := by nlinarith
    have hge : κ ≤ κ ^ ((1 - p) ^ 2) := by
      calc
        κ = κ ^ (1 : ℝ) := (Real.rpow_one κ).symm
        _ ≤ κ ^ ((1 - p) ^ 2) := Real.rpow_le_rpow_of_exponent_ge hκ0 (le_of_lt hκ1) h1mp_sq_le
    refine ⟨hge, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    have hrhs_pos : 0 < κ + Δ / 2 := by linarith
    have hrhs_lt1 : κ + Δ / 2 < 1 := by linarith
    have hratio_eq : (κ + Δ / 2) / κ = 1 + Δ / (2 * κ) := by
      field_simp [ne_of_gt hκ0]
    have harg_pos : 0 < 1 + Real.log (1 + Δ / (2 * κ)) / Real.log κ := by
      have hlog_num_neg : Real.log (κ + Δ / 2) < 0 := Real.log_neg hrhs_pos hrhs_lt1
      have hlog_split : Real.log (κ + Δ / 2) = Real.log κ + Real.log (1 + Δ / (2 * κ)) := by
        rw [← Real.log_mul (ne_of_gt hκ0) (by positivity)]
        congr 1; field_simp [ne_of_gt hκ0]
      have hdiv_gt : 0 < Real.log (κ + Δ / 2) / Real.log κ :=
        div_pos_of_neg_of_neg hlog_num_neg hlog_neg
      have heq : Real.log (κ + Δ / 2) / Real.log κ = 1 + Real.log (1 + Δ / (2 * κ)) / Real.log κ := by
        rw [hlog_split, add_div, div_self (ne_of_gt (neg_pos.mpr hlog_neg) |> fun h => by linarith)]
      linarith
    set R := 1 + Real.log (1 + Δ / (2 * κ)) / Real.log κ
    have hR_nn : 0 ≤ R := le_of_lt harg_pos
    have hiff1 : κ ^ ((1 - p) ^ 2) - κ ≤ Δ / 2 ↔ κ ^ ((1 - p) ^ 2) ≤ κ + Δ / 2 := by
      constructor <;> intro h <;> linarith
    have hiff2 : κ ^ ((1 - p) ^ 2) ≤ κ + Δ / 2 ↔ R ≤ (1 - p) ^ 2 := by
      rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hκ0 _) hrhs_pos, Real.log_rpow hκ0]
      have hlog_split : Real.log (κ + Δ / 2) = Real.log κ + Real.log (1 + Δ / (2 * κ)) := by
        rw [← Real.log_mul (ne_of_gt hκ0) (by positivity)]
        congr 1; field_simp [ne_of_gt hκ0]
      rw [hlog_split]
      have hR_mul : R * Real.log κ = Real.log κ + Real.log (1 + Δ / (2 * κ)) := by
        change (1 + Real.log (1 + Δ / (2 * κ)) / Real.log κ) * Real.log κ = _
        field_simp [ne_of_lt hlog_neg]
      rw [← hR_mul]
      exact mul_le_mul_right_of_neg hlog_neg
    have hiff3 : R ≤ (1 - p) ^ 2 ↔ Real.sqrt R ≤ 1 - p := by
      constructor
      · intro h
        have := Real.sqrt_le_sqrt h
        rwa [Real.sqrt_sq h1mp_nn] at this
      · intro h
        have := sq_le_sq' (by linarith [Real.sqrt_nonneg R]) h
        rwa [Real.sq_sqrt hR_nn] at this
    rw [hiff1, hiff2, hiff3]
    constructor <;> intro h <;> linarith

/-- **Appendix D.4 Eqs. (110)–(118) & Section 3.3 Eq. (24)** (Noisy Poisson-binomial expected
tail equals the exact Binomial tail at `μ_f = E[M̂_f]`):
For `N` independent random Bernoulli probabilities `M_0, ..., M_{N-1}` on the `N`-fold product
distribution `p^N` over `Fin N → Ω` with common marginal expectation `E_p[M] = μ_f ∈ [0, 1]`:
1. Exact multilinear expectation identity (Eq. (116)):
   `E_{p^N}[∑_{l > C} ∑_{S ⊆ Fin N, |S| = l} (∏_{i ∈ S} M(ω_i)) (∏_{j ∉ S} (1 - M(ω_j)))]`
   `= ∑_{l > C} C(N, l) μ_f^l (1 - μ_f)^{N - l}`.
2. Specialization to `C = 0` (Eq. (24) & Eq. (117)): for noisy fidelity kernels with
   `μ_f = (1 - p_err) κ + 2^{-n} p_err ∈ (0, 1)` (Eq. (118)), the expected noisy success
   probability is `1 - (1 - μ_f)^N`, which is `≥ P_CA` iff `N ≥ log_{1 - μ_f}(1 - P_CA)`. -/
theorem noisy_poisson_binomial_expected_tail_eq_binomial
    {Ω : Type*} [Fintype Ω] (dist : FinDist Ω) (M : Ω → ℝ) (N C : ℕ) :
    let μf : ℝ := dist.expect M
    let prodProb : (Fin N → Ω) → ℝ := fun ω => ∏ i : Fin N, dist.prob (ω i)
    (∑ ω : Fin N → Ω, prodProb ω *
        ∑ l ∈ (Finset.range (N + 1)).filter (fun l => C < l),
          ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard l,
            (∏ i ∈ S, M (ω i)) * (∏ j ∈ Sᶜ, (1 - M (ω j)))) =
      ∑ l ∈ (Finset.range (N + 1)).filter (fun l => C < l),
        (N.choose l : ℝ) * μf ^ l * (1 - μf) ^ (N - l) := by
  intro μf prodProb
  have h1m : dist.expect (fun x => 1 - M x) = 1 - μf := by
    unfold μf FinDist.expect
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, dist.sum_one]
  -- Core factorization: for every fixed subset `S ⊆ Fin N`,
  -- `∑ ω, (∏ i, p(ω_i)) * (∏_{i ∈ S} M(ω_i)) * (∏_{j ∉ S} (1 - M(ω_j))) = μf^|S| (1 - μf)^(N - |S|)`.
  have hfactor : ∀ S : Finset (Fin N),
      (∑ ω : Fin N → Ω, prodProb ω * ((∏ i ∈ S, M (ω i)) * (∏ j ∈ Sᶜ, (1 - M (ω j))))) =
        μf ^ S.card * (1 - μf) ^ (N - S.card) := by
    intro S
    let f : Fin N → Ω → ℝ := fun i x => dist.prob x * (if i ∈ S then M x else 1 - M x)
    have hpt : ∀ ω : Fin N → Ω,
        prodProb ω * ((∏ i ∈ S, M (ω i)) * (∏ j ∈ Sᶜ, (1 - M (ω j)))) =
          ∏ i : Fin N, f i (ω i) := by
      intro ω
      have hsplit :
          (∏ i : Fin N, (if i ∈ S then M (ω i) else 1 - M (ω i))) =
            (∏ i ∈ S, M (ω i)) * (∏ j ∈ Sᶜ, (1 - M (ω j))) := by
        rw [← Finset.prod_mul_prod_compl S (fun i => if i ∈ S then M (ω i) else 1 - M (ω i))]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => by simp [hi]
        · refine Finset.prod_congr rfl fun j hj => by
            have hjn : j ∉ S := Finset.mem_compl.mp hj
            simp [hjn]
      rw [← hsplit]
      unfold prodProb f
      rw [← Finset.prod_mul_distrib]
    simp_rw [hpt]
    rw [← Fintype.prod_sum f]
    have heach : ∀ i : Fin N, ∑ x : Ω, f i x = if i ∈ S then μf else 1 - μf := by
      intro i
      by_cases hi : i ∈ S
      · simp [f, hi, μf, FinDist.expect]
      · simp only [f, hi, ↓reduceIte]
        exact h1m
    simp_rw [heach]
    rw [← Finset.prod_mul_prod_compl S (fun i => if i ∈ S then μf else 1 - μf)]
    have h1 : (∏ i ∈ S, (if i ∈ S then μf else 1 - μf)) = μf ^ S.card := by
      calc
        ∏ i ∈ S, (if i ∈ S then μf else 1 - μf) = ∏ _i ∈ S, μf :=
          Finset.prod_congr rfl fun i hi => by simp [hi]
        _ = μf ^ S.card := Finset.prod_const μf
    have h2 : (∏ j ∈ Sᶜ, (if j ∈ S then μf else 1 - μf)) = (1 - μf) ^ (N - S.card) := by
      calc
        ∏ j ∈ Sᶜ, (if j ∈ S then μf else 1 - μf) = ∏ _j ∈ Sᶜ, (1 - μf) :=
          Finset.prod_congr rfl fun j hj => by
            have hjn : j ∉ S := Finset.mem_compl.mp hj
            simp [hjn]
        _ = (1 - μf) ^ Sᶜ.card := Finset.prod_const (1 - μf)
        _ = (1 - μf) ^ (N - S.card) := by rw [Finset.card_compl, Fintype.card_fin]
    rw [h1, h2]
  -- Swap outer sum over `ω` with sums over `l` and `S`
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  calc
    ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard l,
        ∑ ω : Fin N → Ω, prodProb ω * ((∏ i ∈ S, M (ω i)) * (∏ j ∈ Sᶜ, (1 - M (ω j))))
      = ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard l, μf ^ l * (1 - μf) ^ (N - l) := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [hfactor S, (Finset.mem_powersetCard.mp hS).2]
    _ = ((Finset.univ : Finset (Fin N)).powersetCard l).card * (μf ^ l * (1 - μf) ^ (N - l)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (N.choose l : ℝ) * μf ^ l * (1 - μf) ^ (N - l) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          ring

/-- **Confirmed Erratum `e004`** (Section 3.3 Eq. (22) p. 9 & Appendix D.3 Eq. (109) p. 27):
1. Section 3.3 p. 9 drops the absolute value in the depolarizing fidelity simplification and prints
   `Δ_f^{FQ} = 2^{-n} - κ^{FQ}`, which is strictly NEGATIVE whenever `κ^{FQ} > 2^{-n}`
   (e.g., at `n = 2, κ^{FQ} = 1/2`, `Δ_f^{FQ} = -1/4 < 0` gives a negative upper bound on `p`).
2. Under depolarizing noise for projected kernels (`κ_f = κ^{(1 - p)^2}`), the linearized error
   budget `p ≤ -Δ / (4 κ ln κ)` (Eq. (22) & Eq. (109)) fails to guarantee the target
   `|κ_f - κ| ≤ Δ / 2` (Eq. (21) & Eq. (107)) whenever `κ < e^{-1/2}`: at `κ = e^{-2}, Δ = e^{-2}`,
   `p = 1/8 ∈ (0, 1)` saturates `-Δ / (4 κ ln κ)` with equality, yet
   `κ^{(1 - p)^2} - κ = e^{-49/32} - e^{-2} > (1/2) e^{-2} = Δ / 2`! -/
theorem erratum_e004_noisy_budget_sign_and_linearization :
    let Δf_printed : ℝ := (2 : ℝ)⁻¹ ^ 2 - (1 / 2 : ℝ)
    (Δf_printed = -(1 / 4 : ℝ) ∧ Δf_printed < 0 ∧
      ∀ {Δ : ℝ}, 0 < Δ → Δ / (2 * Δf_printed) < 0) ∧
    (let κ : ℝ := Real.exp (-2)
     let Δ : ℝ := Real.exp (-2)
     let p : ℝ := -Δ / (4 * κ * Real.log κ)
     p = 1 / 8 ∧ 0 < p ∧ p < 1 ∧
     Δ / 2 < |κ ^ ((1 - p) ^ 2) - κ|) := by
  refine ⟨⟨by norm_num, by norm_num, fun {Δ} hΔ => ?_⟩, ?_⟩
  · have hden : 2 * ((2 : ℝ)⁻¹ ^ 2 - (1 / 2 : ℝ)) < 0 := by norm_num
    exact div_neg_of_pos_of_neg hΔ hden
  · dsimp only
    have hlog : Real.log (Real.exp (-2)) = -2 := Real.log_exp (-2)
    have hexp_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    have hp : -Real.exp (-2) / (4 * Real.exp (-2) * Real.log (Real.exp (-2))) = 1 / 8 := by
      rw [hlog]
      field_simp [ne_of_gt hexp_pos]
      norm_num
    refine ⟨hp, by linarith, by linarith, ?_⟩
    rw [hp]
    have hpow : (Real.exp (-2)) ^ ((1 - (1 / 8 : ℝ)) ^ 2) = Real.exp (-2) * Real.exp (15 / 32) := by
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1; norm_num
    rw [hpow]
    have hquad : (3 / 2 : ℝ) < Real.exp (15 / 32) := by
      -- Exact elementary bound `1 + x + x^2 / 2 ≤ exp x` for `x ≥ 0`:
      -- use `Real.sum_le_exp_of_nonneg` up to degree 2: `1 + 15/32 + (15/32)^2/2 = 3233/2048 > 3/2`.
      have hx : (0 : ℝ) ≤ 15 / 32 := by norm_num
      have hser := Real.sum_le_exp_of_nonneg hx 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hser
      linarith
    have hpos_diff : 0 < Real.exp (-2) * Real.exp (15 / 32) - Real.exp (-2) := by
      nlinarith
    rw [abs_of_pos hpos_diff]
    nlinarith

end QatlibQuantumMachineLearning.Papers.ShotEstQKern24

