module

public import QatlibQuantumMachineLearning.Papers.RFReservoir24.ShotReadout
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Infinite-shot convergence, ridge optimality, SVD truncation, and temporal filtering

Formalizes claims `c006` and `c007` of Ahmed, Tennie, and Magri (arXiv:2409.01394v1):
1. **Eq. (13) infinite-shot limit (`c006`)**: exact finite-shot mean-squared error,
   Chebyshev deviation probabilities, dimension-free matrix Frobenius MSE `≤ N_tr / S`,
   leaky-integration exponential-smoothing variance factor `≤ ε / (4 (2 - ε) S)` uniform
   in time horizon `n`, and convergence in `L^2` and in probability as `S → ∞`.
2. **Eq. (3) ridge regression optimality & Eq. (18) denoising (`c007`)**:
   - Positive-definiteness and invertibility of `R Rᵀ + β I` (`β > 0`) and exact global
     uniqueness of the ridge minimizer `W_out`.
   - Exact Frobenius residual of rank-`r` truncated SVD `R_r`, orthogonal-projection noise
     energy reduction `E[‖P E‖_F²] ≤ E[‖E‖_F²]`, bias–variance MSE decomposition, and
     monotonic SNR improvement on signal subspaces.
   - Section IV.B linear temporal filtering and Savitzky–Golay polynomial-exact denoising:
     exact bias–variance decomposition, `1 / (4 L S)` moving-average variance reduction,
     and zero-bias SNR improvement for polynomial-exact filters.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.RFReservoir24

open Matrix Finset Filter
open Qatlib.Foundations.FiniteStats.BornEstimator
open Qatlib.Foundations.PureStateMath

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-! ## Part 1: Infinite-shot convergence (Eq. (13), claim `c006`) -/

/-- For any normalized state `ψ`, each diagonal multinomial variance satisfies
`0 ≤ p_i (1 - p_i) ≤ 1 / 4`. -/
theorem multinomial_diag_bounds {ψ : QState Ω} (hψ : Normalized ψ) (i : Ω) :
    0 ≤ multinomial ψ i i ∧ multinomial ψ i i ≤ 1 / 4 := by
  have hp0 : 0 ≤ BornProb ψ i := bornProb_nonneg ψ i
  have hp1 : BornProb ψ i ≤ 1 := by
    rw [← bornProb_sum_eq_one hψ]
    exact Finset.single_le_sum (fun x _ => bornProb_nonneg ψ x) (Finset.mem_univ i)
  have hmul : multinomial ψ i i = BornProb ψ i * (1 - BornProb ψ i) := by
    unfold multinomial
    simp only [ite_true]
    ring
  rw [hmul]
  constructor
  · exact mul_nonneg hp0 (sub_nonneg.mpr hp1)
  · nlinarith [sq_nonneg (BornProb ψ i - 1 / 2)]

/-- Dimension-free total single-step multinomial variance: summing over all `|Ω| = 2^n`
computational basis neurons gives `1 - ∑_i p_i² ≤ 1`, independent of register width. -/
theorem sum_multinomial_diag_le_one {ψ : QState Ω} (hψ : Normalized ψ) :
    ∑ i : Ω, multinomial ψ i i = 1 - ∑ i : Ω, BornProb ψ i ^ 2 ∧
    ∑ i : Ω, multinomial ψ i i ≤ 1 := by
  have hsum : ∑ i : Ω, multinomial ψ i i = 1 - ∑ i : Ω, BornProb ψ i ^ 2 := by
    have h (i : Ω) : multinomial ψ i i = BornProb ψ i - BornProb ψ i ^ 2 := by
      unfold multinomial
      simp only [ite_true, sq]
    simp_rw [h, Finset.sum_sub_distrib, bornProb_sum_eq_one hψ]
  refine ⟨hsum, ?_⟩
  rw [hsum]
  have hsq : 0 ≤ ∑ i : Ω, BornProb ψ i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- For any normalized finite probability law `p`, the mean squared deviation from the mean
equals the variance `covariance p f f`. -/
theorem mean_sq_sub_mean_eq_variance {α : Type} [Fintype α] {p : α → ℝ}
    (hp : ∑ x, p x = 1) (f : α → ℝ) :
    mean p (fun x => (f x - mean p f) ^ 2) = covariance p f f := by
  unfold covariance mean
  have hexp (x : α) :
      p x * (f x - ∑ y, p y * f y) ^ 2 =
        p x * (f x * f x) - 2 * (∑ y, p y * f y) * (p x * f x) +
          (∑ y, p y * f y) ^ 2 * p x := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
  ring

/-- Finite-space Chebyshev inequality for any normalized nonnegative law `p`:
the tail mass `{x | δ ≤ |f x - mean p f|}` is at most `covariance p f f / δ²`. -/
theorem chebyshev_finite_law {α : Type} [Fintype α] {p : α → ℝ}
    (hnn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) (f : α → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∑ x ∈ Finset.univ.filter (fun x => δ ≤ |f x - mean p f|), p x) ≤
      covariance p f f / δ ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hδ), ← mean_sq_sub_mean_eq_variance hp f]
  unfold mean
  rw [Finset.sum_mul]
  calc ∑ x ∈ Finset.univ.filter (fun x => δ ≤ |f x - mean p f|), p x * δ ^ 2
      ≤ ∑ x ∈ Finset.univ.filter (fun x => δ ≤ |f x - mean p f|), p x * (f x - mean p f) ^ 2 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hge : δ ≤ |f x - mean p f| := (Finset.mem_filter.mp hx).2
        have hsq : δ ^ 2 ≤ (f x - mean p f) ^ 2 := by
          rw [← sq_abs (f x - mean p f)]
          exact pow_le_pow_left₀ hδ.le hge 2
        exact mul_le_mul_of_nonneg_left hsq (hnn x)
    _ ≤ ∑ x : α, p x * (f x - mean p f) ^ 2 := by
        refine Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (hnn x) (sq_nonneg _)

private theorem tendsto_const_div_nat_succ (c : ℝ) :
    Tendsto (fun S : ℕ => c / ((S + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
  have h1 : Tendsto (fun S : ℕ => (((S + 1 : ℕ) : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 := h1.const_mul c
  rw [mul_zero] at h2
  refine h2.congr fun S => by rw [div_eq_mul_inv]

/-- Exact finite-shot MSE and `1 / (4 S)` bound for a raw computational-basis frequency. -/
theorem frequency_mse_bound {ψ : QState Ω} (hψ : Normalized ψ) {S : ℕ} (hS : 0 < S) (i : Ω) :
    mean (shotLaw (BornProb ψ) S) (fun z => (frequency i S z - BornProb ψ i) ^ 2) =
      multinomial ψ i i / S ∧
    mean (shotLaw (BornProb ψ) S) (fun z => (frequency i S z - BornProb ψ i) ^ 2) ≤
      1 / (4 * (S : ℝ)) := by
  have hnorm := shotLaw_normalized _ (bornProb_sum_eq_one hψ) S
  have hmean := frequency_mean hψ hS i
  have hmse :
      mean (shotLaw (BornProb ψ) S) (fun z => (frequency i S z - BornProb ψ i) ^ 2) =
        multinomial ψ i i / S := by
    rw [← hmean, mean_sq_sub_mean_eq_variance hnorm, frequency_covariance hψ hS i i]
  refine ⟨hmse, ?_⟩
  rw [hmse]
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hq := (multinomial_diag_bounds hψ i).2
  rw [div_le_div_iff₀ hSpos (by positivity)]
  nlinarith

/-- Eq. (13) `L^2` convergence for raw computational-basis frequencies as `S → ∞`. -/
theorem frequency_mse_tendsto_zero {ψ : QState Ω} (hψ : Normalized ψ) (i : Ω) :
    Tendsto
      (fun S : ℕ =>
        mean (shotLaw (BornProb ψ) (S + 1)) (fun z => (frequency i (S + 1) z - BornProb ψ i) ^ 2))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun S : ℕ => (1 : ℝ) / (4 * ((S + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
    (tendsto_const_div_nat_succ (1 / 4)).congr fun S => by field_simp
  refine squeeze_zero (fun S => ?_) (fun S => (frequency_mse_bound hψ (Nat.succ_pos S) i).2) hupper
  unfold mean
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (shotLaw_nonneg _ (bornProb_nonneg ψ) (S + 1) z) (sq_nonneg _)

/-- Eq. (13) convergence in probability for raw computational-basis frequencies as `S → ∞`. -/
theorem frequency_tendsto_in_prob {ψ : QState Ω} (hψ : Normalized ψ) (i : Ω)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun S : ℕ =>
        ∑ z ∈ Finset.univ.filter (fun z : Shots Ω (S + 1) => δ ≤ |frequency i (S + 1) z - BornProb ψ i|),
          shotLaw (BornProb ψ) (S + 1) z)
      atTop (nhds 0) := by
  have hupper : Tendsto (fun S : ℕ => (1 : ℝ) / (4 * ((S + 1 : ℕ) : ℝ) * δ ^ 2)) atTop (nhds 0) :=
    (tendsto_const_div_nat_succ (1 / (4 * δ ^ 2))).congr fun S => by field_simp
  refine squeeze_zero
    (fun S => Finset.sum_nonneg fun z _ => shotLaw_nonneg _ (bornProb_nonneg ψ) (S + 1) z)
    (fun S => ?_) hupper
  have hcheb := chebyshev_finite_law
    (shotLaw_nonneg _ (bornProb_nonneg ψ) (S + 1))
    (shotLaw_normalized _ (bornProb_sum_eq_one hψ) (S + 1))
    (frequency i (S + 1)) hδ
  rw [frequency_mean hψ (Nat.succ_pos S) i, frequency_covariance hψ (Nat.succ_pos S) i i] at hcheb
  refine hcheb.trans ?_
  have hSpos : (0 : ℝ) < (S + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos S)
  have hq := (multinomial_diag_bounds hψ i).2
  rw [div_div, mul_comm ((S + 1 : ℕ) : ℝ) (δ ^ 2)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : (0 : ℝ) < ((S + 1 : ℕ) : ℝ) * δ ^ 2 := by positivity
  nlinarith

/-- Exponential-smoothing variance reduction of leaky integration (Sections II.A and VI):
for `0 < ε ≤ 1`, the squared geometric weight sum is at most `ε / (2 - ε) ≤ 1` for every
time horizon `n`. -/
theorem leaky_variance_factor_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) * ε ^ 2 ≤ ε / (2 - ε) ∧
    ε / (2 - ε) ≤ 1 := by
  have hden : 0 < 2 - ε := by linarith
  have hgeom :
      (1 - (1 - ε) ^ 2) * ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) = 1 - ((1 - ε) ^ 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_add, mul_one]
      have hshift :
          ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - t) =
            (1 - ε) ^ 2 * ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        have htn : t < n := Finset.mem_range.mp ht
        rw [← pow_succ', show n - 1 - t + 1 = n - t by omega]
      rw [hshift, show (1 - (1 - ε) ^ 2) * ((1 - ε) ^ 2 * ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t)) =
          (1 - ε) ^ 2 * ((1 - (1 - ε) ^ 2) * ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t)) by ring,
          ih, pow_succ']
      ring
  have hfac : 1 - (1 - ε) ^ 2 = ε * (2 - ε) := by ring
  have hpow_nn : 0 ≤ ((1 - ε) ^ 2) ^ n := pow_nonneg (sq_nonneg _) n
  have h1 : ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) * ε ^ 2 ≤ ε / (2 - ε) := by
    rw [← Finset.sum_mul, le_div_iff₀ hden]
    have hle : ε * (2 - ε) * ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) ≤ 1 := by
      rw [← hfac, hgeom]; linarith
    nlinarith
  have h2 : ε / (2 - ε) ≤ 1 := by
    rw [div_le_one hden]; linarith
  exact ⟨h1, h2⟩

/-- Uniform finite-shot MSE bound for leaky-integrated RF-QRC readouts:
for `0 < ε ≤ 1`, the MSE against the ideal Eq. (12) readout is bounded uniformly in `n`
by `ε / (4 * (2 - ε) * S) ≤ 1 / (4 * S)`. -/
theorem readout_mse_le_uniform {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S : ℕ} (hS : 0 < S) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (init : ℝ) (i : Ω) (n : ℕ) :
    let ideal := integrate (1 - ε) ε init (fun t => BornProb (ψ t) i) n
    mean (historyLaw ψ S n) (fun z => (readout ε init i S n z - ideal) ^ 2) ≤
      ε / (4 * (2 - ε) * (S : ℝ)) ∧
    ε / (4 * (2 - ε) * (S : ℝ)) ≤ 1 / (4 * (S : ℝ)) := by
  dsimp only
  have hnorm := history_normalized hψ S n
  have hmean := readout_mean hψ hS ε init i n
  have hcov := readout_covariance hψ hS ε init init i i n
  have hmse :
      mean (historyLaw ψ S n)
          (fun z => (readout ε init i S n z - integrate (1 - ε) ε init (fun t => BornProb (ψ t) i) n) ^ 2) =
        ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) * (ε ^ 2 * (multinomial (ψ t) i i / S)) := by
    rw [← hmean, mean_sq_sub_mean_eq_variance hnorm, hcov, integrate_expansion]
    ring
  rw [hmse]
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hden : 0 < 2 - ε := by linarith
  obtain ⟨hgeom, hle1⟩ := leaky_variance_factor_le hε0 hε1 n
  have hstep :
      ∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) * (ε ^ 2 * (multinomial (ψ t) i i / S)) ≤
        (∑ t ∈ range n, ((1 - ε) ^ 2) ^ (n - 1 - t) * ε ^ 2) / (4 * (S : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun t _ => ?_
    have hm := (multinomial_diag_bounds (hψ t) i).2
    have hcoeff : 0 ≤ ((1 - ε) ^ 2) ^ (n - 1 - t) * ε ^ 2 := by positivity
    have hdiv : multinomial (ψ t) i i / (S : ℝ) ≤ 1 / (4 * (S : ℝ)) := by
      rw [div_le_div_iff₀ hSpos (by positivity)]; nlinarith
    calc ((1 - ε) ^ 2) ^ (n - 1 - t) * (ε ^ 2 * (multinomial (ψ t) i i / S))
        = (((1 - ε) ^ 2) ^ (n - 1 - t) * ε ^ 2) * (multinomial (ψ t) i i / S) := by ring
      _ ≤ (((1 - ε) ^ 2) ^ (n - 1 - t) * ε ^ 2) * (1 / (4 * (S : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv hcoeff
      _ = ((1 - ε) ^ 2) ^ (n - 1 - t) * ε ^ 2 / (4 * (S : ℝ)) := by ring
  constructor
  · refine hstep.trans ?_
    rw [show ε / (4 * (2 - ε) * (S : ℝ)) = (ε / (2 - ε)) / (4 * (S : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_right hgeom (by positivity)
  · rw [show ε / (4 * (2 - ε) * (S : ℝ)) = (ε / (2 - ε)) / (4 * (S : ℝ)) by field_simp]
    exact div_le_div_of_nonneg_right hle1 (by positivity)

/-- Eq. (13) `L^2` convergence of leaky-integrated RF-QRC coordinates to ideal coordinates
as `S → ∞`. -/
theorem readout_mse_tendsto_zero {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (init : ℝ) (i : Ω) (n : ℕ) :
    Tendsto
      (fun S : ℕ =>
        mean (historyLaw ψ (S + 1) n)
          (fun z => (readout ε init i (S + 1) n z -
            integrate (1 - ε) ε init (fun t => BornProb (ψ t) i) n) ^ 2))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun S : ℕ => (1 : ℝ) / (4 * ((S + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
    (tendsto_const_div_nat_succ (1 / 4)).congr fun S => by field_simp
  refine squeeze_zero
    (fun S => Finset.sum_nonneg fun z _ => mul_nonneg (history_nonneg ψ (S + 1) n z) (sq_nonneg _))
    (fun S => by
      obtain ⟨h1, h2⟩ := readout_mse_le_uniform hψ (Nat.succ_pos S) hε0 hε1 init i n
      exact h1.trans h2)
    hupper

/-- Eq. (13) convergence in probability of leaky-integrated RF-QRC coordinates as `S → ∞`. -/
theorem readout_tendsto_in_prob {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (init : ℝ) (i : Ω) (n : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto
      (fun S : ℕ =>
        ∑ z ∈ Finset.univ.filter (fun z : Shots (Shots Ω (S + 1)) n =>
            δ ≤ |readout ε init i (S + 1) n z -
              integrate (1 - ε) ε init (fun t => BornProb (ψ t) i) n|),
          historyLaw ψ (S + 1) n z)
      atTop (nhds 0) := by
  have hupper : Tendsto (fun S : ℕ => (1 : ℝ) / (4 * ((S + 1 : ℕ) : ℝ) * δ ^ 2)) atTop (nhds 0) :=
    (tendsto_const_div_nat_succ (1 / (4 * δ ^ 2))).congr fun S => by field_simp
  refine squeeze_zero
    (fun S => Finset.sum_nonneg fun z _ => history_nonneg ψ (S + 1) n z)
    (fun S => ?_) hupper
  have hcheb := chebyshev_finite_law (history_nonneg ψ (S + 1) n)
    (history_normalized hψ (S + 1) n) (readout ε init i (S + 1) n) hδ
  rw [readout_mean hψ (Nat.succ_pos S) ε init i n] at hcheb
  have hvar :
      covariance (historyLaw ψ (S + 1) n) (readout ε init i (S + 1) n) (readout ε init i (S + 1) n) ≤
        1 / (4 * ((S + 1 : ℕ) : ℝ)) := by
    rw [← mean_sq_sub_mean_eq_variance (history_normalized hψ (S + 1) n),
        readout_mean hψ (Nat.succ_pos S) ε init i n]
    obtain ⟨h1, h2⟩ := readout_mse_le_uniform hψ (Nat.succ_pos S) hε0 hε1 init i n
    exact h1.trans h2
  refine hcheb.trans ?_
  calc covariance (historyLaw ψ (S + 1) n) (readout ε init i (S + 1) n) (readout ε init i (S + 1) n) / δ ^ 2
      ≤ (1 / (4 * ((S + 1 : ℕ) : ℝ))) / δ ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg δ)
    _ = 1 / (4 * ((S + 1 : ℕ) : ℝ) * δ ^ 2) := by ring

/-- Dimension-free expected Frobenius squared error of the full `|Ω| × N_tr` raw reservoir
matrix `R_S` (Eq. (15)): at most `N_tr / S`, tending to `0` as `S → ∞`. -/
theorem raw_reservoir_frobenius_mse_le {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S : ℕ} (hS : 0 < S) (N_tr : ℕ) :
    ∑ t ∈ range N_tr, ∑ i : Ω,
      mean (shotLaw (BornProb (ψ t)) S) (fun z => (frequency i S z - BornProb (ψ t) i) ^ 2) ≤
      (N_tr : ℝ) / S := by
  have hstep (t : ℕ) :
      ∑ i : Ω, mean (shotLaw (BornProb (ψ t)) S)
          (fun z => (frequency i S z - BornProb (ψ t) i) ^ 2) ≤ 1 / (S : ℝ) := by
    have h (i : Ω) := (frequency_mse_bound (hψ t) hS i).1
    simp_rw [h, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (sum_multinomial_diag_le_one (hψ t)).2 (Nat.cast_nonneg S)
  calc ∑ t ∈ range N_tr, ∑ i : Ω,
        mean (shotLaw (BornProb (ψ t)) S) (fun z => (frequency i S z - BornProb (ψ t) i) ^ 2)
      ≤ ∑ _t ∈ range N_tr, (1 / (S : ℝ)) := Finset.sum_le_sum fun t _ => hstep t
    _ = (N_tr : ℝ) / S := by simp [div_eq_mul_inv]

/-! ## Part 2: Ridge regression optimality (Eq. (3)) and SVD / filter denoising (`c007`) -/

/-- Squared Frobenius norm of a real matrix `A : Matrix I J ℝ`. -/
def frobNormSq {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, A i j ^ 2

/-- Frobenius inner product `Tr(Aᵀ B) = ∑_{i, j} A_{i,j} B_{i,j}`. -/
def frobInner {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) : ℝ :=
  ∑ i : I, ∑ j : J, A i j * B i j

private theorem frobNormSq_eq_trace {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    frobNormSq A = (Aᵀ * A).trace := by
  unfold frobNormSq Matrix.trace Matrix.diag
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]

private theorem frobInner_eq_trace {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    frobInner A B = (Aᵀ * B).trace := by
  unfold frobInner Matrix.trace Matrix.diag
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

/-- Tikhonov-regularized ridge regression objective (Eq. (3)):
`L(W) = ‖Rᵀ W - U_dᵀ‖_F² + β ‖W‖_F²`. -/
def ridgeLoss {I T D : Type*} [Fintype I] [Fintype T] [Fintype D]
    (R : Matrix I T ℝ) (U_d : Matrix D T ℝ) (β : ℝ) (W : Matrix I D ℝ) : ℝ :=
  frobNormSq (Rᵀ * W - U_dᵀ) + β * frobNormSq W

/-- Exact quadratic expansion around any solution `W_star` to the ridge normal equations
`(R Rᵀ + β I) W_star = R U_dᵀ` (Eq. (3)): proves `W_star` is the unique global minimizer
for every `β > 0`. -/
theorem ridge_normal_eq_global_min {I T D : Type*} [Fintype I] [Fintype T] [Fintype D]
    [DecidableEq I] (R : Matrix I T ℝ) (U_d : Matrix D T ℝ) {β : ℝ} (hβ : 0 < β)
    (W_star : Matrix I D ℝ) (hnorm : (R * Rᵀ + β • (1 : Matrix I I ℝ)) * W_star = R * U_dᵀ)
    (W : Matrix I D ℝ) :
    ridgeLoss R U_d β W =
      ridgeLoss R U_d β W_star + frobNormSq (Rᵀ * (W - W_star)) + β * frobNormSq (W - W_star) ∧
    ridgeLoss R U_d β W_star ≤ ridgeLoss R U_d β W ∧
    (ridgeLoss R U_d β W = ridgeLoss R U_d β W_star ↔ W = W_star) := by
  let Δ : Matrix I D ℝ := W - W_star
  have hW : W = W_star + Δ := by simp [Δ]
  have hcross : frobInner (Rᵀ * W_star - U_dᵀ) (Rᵀ * Δ) + β * frobInner W_star Δ = 0 := by
    rw [frobInner_eq_trace, frobInner_eq_trace]
    have htr1 : ((Rᵀ * W_star - U_dᵀ)ᵀ * (Rᵀ * Δ)).trace =
        (((R * Rᵀ) * W_star - R * U_dᵀ)ᵀ * Δ).trace := by
      have h1 : (Rᵀ * W_star - U_dᵀ)ᵀ * (Rᵀ * Δ) =
          (W_starᵀ * R - U_d) * (Rᵀ * Δ) := by
        simp [Matrix.transpose_sub, Matrix.transpose_mul]
      have h2 : (((R * Rᵀ) * W_star - R * U_dᵀ)ᵀ * Δ) =
          (W_starᵀ * (R * Rᵀ) - U_d * Rᵀ) * Δ := by
        simp [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [h1, h2, Matrix.sub_mul, Matrix.sub_mul]
      simp [Matrix.mul_assoc]
    rw [htr1]
    have hsum :
        (((R * Rᵀ) * W_star - R * U_dᵀ)ᵀ * Δ).trace + β * (W_starᵀ * Δ).trace =
          ((((R * Rᵀ + β • (1 : Matrix I I ℝ)) * W_star - R * U_dᵀ)ᵀ) * Δ).trace := by
      have hlin :
          ((R * Rᵀ + β • (1 : Matrix I I ℝ)) * W_star - R * U_dᵀ)ᵀ * Δ =
            ((R * Rᵀ) * W_star - R * U_dᵀ)ᵀ * Δ + β • (W_starᵀ * Δ) := by
        simp [Matrix.add_mul, Matrix.smul_mul, Matrix.transpose_add, Matrix.transpose_sub,
          Matrix.transpose_smul, Matrix.sub_mul, add_sub_right_comm]
      rw [hlin, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    rw [hsum, hnorm, sub_self, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
  have hexp :
      ridgeLoss R U_d β W =
        ridgeLoss R U_d β W_star + frobNormSq (Rᵀ * Δ) + β * frobNormSq Δ := by
    unfold ridgeLoss
    have h1 : Rᵀ * W - U_dᵀ = (Rᵀ * W_star - U_dᵀ) + Rᵀ * Δ := by
      rw [hW, Matrix.mul_add]; abel
    have hsq1 :
        frobNormSq ((Rᵀ * W_star - U_dᵀ) + Rᵀ * Δ) =
          frobNormSq (Rᵀ * W_star - U_dᵀ) + 2 * frobInner (Rᵀ * W_star - U_dᵀ) (Rᵀ * Δ) +
            frobNormSq (Rᵀ * Δ) := by
      unfold frobNormSq frobInner
      have hpt (t : T) (d : D) :
          ((Rᵀ * W_star - U_dᵀ) t d + (Rᵀ * Δ) t d) ^ 2 =
            (Rᵀ * W_star - U_dᵀ) t d ^ 2 + 2 * ((Rᵀ * W_star - U_dᵀ) t d * (Rᵀ * Δ) t d) +
              (Rᵀ * Δ) t d ^ 2 := by ring
      simp_rw [Matrix.add_apply, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsq2 :
        frobNormSq (W_star + Δ) = frobNormSq W_star + 2 * frobInner W_star Δ + frobNormSq Δ := by
      unfold frobNormSq frobInner
      have hpt (i : I) (d : D) :
          (W_star i d + Δ i d) ^ 2 = W_star i d ^ 2 + 2 * (W_star i d * Δ i d) + Δ i d ^ 2 := by ring
      simp_rw [Matrix.add_apply, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1, hsq1, hW, hsq2]
    linarith [hcross]
  have hnn1 : 0 ≤ frobNormSq (Rᵀ * Δ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ frobNormSq Δ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨hexp, by nlinarith, ?_⟩
  constructor
  · intro heq
    have hΔ0 : frobNormSq Δ = 0 := by nlinarith
    ext i d
    have hsum0 : ∑ k : I, ∑ j : D, Δ k j ^ 2 = 0 := hΔ0
    have hi0 : ∑ j : D, Δ i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
    have hid0 : Δ i d ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hi0 d (Finset.mem_univ d)
    have : Δ i d = 0 := sq_eq_zero_iff.mp hid0
    exact sub_eq_zero.mp this
  · rintro rfl; rfl

/-- For every `β > 0`, the ridge normal matrix `R Rᵀ + β I` is symmetric positive definite
and invertible, so Eq. (3) admits a unique closed-form solution `W_out`. -/
theorem ridge_gram_posDef_and_unique {I T D : Type*} [Fintype I] [Fintype T] [Fintype D]
    [DecidableEq I] (R : Matrix I T ℝ) (U_d : Matrix D T ℝ) {β : ℝ} (hβ : 0 < β) :
    (R * Rᵀ + β • (1 : Matrix I I ℝ)).PosDef ∧
    ∃! W : Matrix I D ℝ, (R * Rᵀ + β • (1 : Matrix I I ℝ)) * W = R * U_dᵀ := by
  let A : Matrix I I ℝ := R * Rᵀ + β • (1 : Matrix I I ℝ)
  have hHerm : A.IsHermitian := by
    change Aᴴ = A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    simp [A]
  have hPos : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x hx => ?_⟩
    have hquad : star x ⬝ᵥ A.mulVec x =
        (∑ t : T, (Rᵀ.mulVec x t) ^ 2) + β * ∑ i : I, x i ^ 2 := by
      simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, star_trivial]
      congr 1
      · have hvec : x ᵥ* R = Rᵀ.mulVec x := by
          ext t
          simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
        calc x ⬝ᵥ (R * Rᵀ).mulVec x
            = x ⬝ᵥ R.mulVec (Rᵀ.mulVec x) := by rw [Matrix.mulVec_mulVec]
          _ = Rᵀ.mulVec x ⬝ᵥ Rᵀ.mulVec x := by
              rw [Matrix.dotProduct_mulVec, hvec]
          _ = ∑ t : T, (Rᵀ.mulVec x t) ^ 2 := by
              simp [dotProduct, sq]
      · simp [dotProduct, sq]
    rw [hquad]
    have h1 : 0 ≤ ∑ t : T, (Rᵀ.mulVec x t) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 < ∑ i : I, x i ^ 2 := by
      have hex : ∃ i : I, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi0)
        (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i0))
    nlinarith
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (ne_of_gt hPos.det_pos)
  refine ⟨hPos, A⁻¹ * (R * U_dᵀ), ?_, ?_⟩
  · dsimp only
    change A * (A⁻¹ * (R * U_dᵀ)) = R * U_dᵀ
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hunit, Matrix.one_mul]
  · intro W hW
    calc W = 1 * W := (Matrix.one_mul W).symm
      _ = (A⁻¹ * A) * W := by rw [Matrix.nonsing_inv_mul A hunit]
      _ = A⁻¹ * (A * W) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * (R * U_dᵀ) := by rw [hW]

/-- Witness of a real singular-value decomposition `R = U · diag(σ) · Vᵀ` (Eq. (18))
with orthonormal columns `Uᵀ U = I` and `Vᵀ V = I`. -/
structure HasSVD {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    (R : Matrix I T ℝ) (m : ℕ) where
  U : Matrix I (Fin m) ℝ
  σ : Fin m → ℝ
  V : Matrix T (Fin m) ℝ
  hU : Uᵀ * U = 1
  hV : Vᵀ * V = 1
  hσ : ∀ k, 0 ≤ σ k
  hEq : R = U * Matrix.diagonal σ * Vᵀ

/-- Rank-`r` truncated SVD denoised reservoir matrix `R_r` (Section IV.A, Eq. (18)):
retains singular modes `k < r` and zeroes out noise modes `k ≥ r`. -/
def svdTruncate {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I] [DecidableEq T]
    {R : Matrix I T ℝ} {m : ℕ} (svd : HasSVD R m) (r : ℕ) : Matrix I T ℝ :=
  svd.U * Matrix.diagonal (fun k => if k.val < r then svd.σ k else 0) * svd.Vᵀ

/-- Exact Frobenius energy identity for truncated SVD (Eq. (18)):
`‖R - R_r‖_F² = ∑_{k ≥ r} σ_k²` and `‖R_r‖_F² = ∑_{k < r} σ_k²`, with Pythagorean
orthogonality `‖R‖_F² = ‖R_r‖_F² + ‖R - R_r‖_F²`. -/
theorem svdTruncate_frob_error {I T : Type*} [Fintype I] [Fintype T]
    [DecidableEq I] [DecidableEq T] {R : Matrix I T ℝ} {m : ℕ}
    (svd : HasSVD R m) (r : ℕ) :
    frobNormSq (R - svdTruncate svd r) = ∑ k : Fin m, (if r ≤ k.val then svd.σ k ^ 2 else 0) ∧
    frobNormSq (svdTruncate svd r) = ∑ k : Fin m, (if k.val < r then svd.σ k ^ 2 else 0) ∧
    frobNormSq R = frobNormSq (svdTruncate svd r) + frobNormSq (R - svdTruncate svd r) := by
  have hdiag (d : Fin m → ℝ) :
      frobNormSq (svd.U * Matrix.diagonal d * svd.Vᵀ) = ∑ k : Fin m, d k ^ 2 := by
    rw [frobNormSq_eq_trace]
    have hprod :
        (svd.U * Matrix.diagonal d * svd.Vᵀ)ᵀ * (svd.U * Matrix.diagonal d * svd.Vᵀ) =
          svd.V * (Matrix.diagonal d * Matrix.diagonal d) * svd.Vᵀ := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
      calc svd.V * (Matrix.diagonal d * svd.Uᵀ) * (svd.U * Matrix.diagonal d * svd.Vᵀ)
          = svd.V * Matrix.diagonal d * (svd.Uᵀ * svd.U) * Matrix.diagonal d * svd.Vᵀ := by
              simp [Matrix.mul_assoc]
        _ = svd.V * (Matrix.diagonal d * Matrix.diagonal d) * svd.Vᵀ := by
              rw [svd.hU]; simp [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_cycle, svd.hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
        Matrix.trace_diagonal]
    simp [sq]
  have hsub :
      R - svdTruncate svd r =
        svd.U * Matrix.diagonal (fun k => if r ≤ k.val then svd.σ k else 0) * svd.Vᵀ := by
    calc R - svdTruncate svd r
        = svd.U * Matrix.diagonal svd.σ * svd.Vᵀ -
            svd.U * Matrix.diagonal (fun k => if k.val < r then svd.σ k else 0) * svd.Vᵀ := by
          unfold svdTruncate
          exact congrArg (fun M => M - _) svd.hEq
      _ = svd.U * Matrix.diagonal (fun k => if r ≤ k.val then svd.σ k else 0) * svd.Vᵀ := by
          rw [← Matrix.sub_mul, ← Matrix.mul_sub]
          congr 2
          ext i j
          simp only [Matrix.sub_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij
            by_cases hk : i.val < r
            · have hnot : ¬ r ≤ i.val := Nat.not_le.mpr hk
              simp [hk, hnot]
            · have hge : r ≤ i.val := Nat.le_of_not_lt hk
              simp [hk, hge]
          · simp [hij]
  have herr : frobNormSq (R - svdTruncate svd r) =
      ∑ k : Fin m, (if r ≤ k.val then svd.σ k ^ 2 else 0) := by
    rw [hsub, hdiag]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hkeep : frobNormSq (svdTruncate svd r) =
      ∑ k : Fin m, (if k.val < r then svd.σ k ^ 2 else 0) := by
    unfold svdTruncate
    rw [hdiag]
    refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  have hfull : frobNormSq R = ∑ k : Fin m, svd.σ k ^ 2 := by
    calc frobNormSq R = frobNormSq (svd.U * Matrix.diagonal svd.σ * svd.Vᵀ) :=
          congrArg frobNormSq svd.hEq
      _ = ∑ k : Fin m, svd.σ k ^ 2 := hdiag svd.σ
  refine ⟨herr, hkeep, ?_⟩
  rw [hfull, hkeep, herr, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k.val < r
  · have hnot : ¬ r ≤ k.val := Nat.not_le.mpr hk
    simp [hk, hnot]
  · have hge : r ≤ k.val := Nat.le_of_not_lt hk
    simp [hk, hge]

/-- Pythagorean Frobenius decomposition for any symmetric orthogonal projection `P`
(`Pᵀ = P`, `P² = P`): projecting any error matrix `E` onto the retained active subspace
never increases Frobenius energy (`‖P E‖_F² ≤ ‖E‖_F²`). -/
theorem orth_proj_frob_pythagorean {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]
    (P : Matrix I I ℝ) (hPsym : Pᵀ = P) (hPid : P * P = P) (E : Matrix I T ℝ) :
    frobNormSq E = frobNormSq (P * E) + frobNormSq ((1 - P) * E) ∧
    frobNormSq (P * E) ≤ frobNormSq E := by
  have h1 : E = P * E + (1 - P) * E := by
    rw [Matrix.sub_mul, Matrix.one_mul]; abel
  have hcross : frobInner (P * E) ((1 - P) * E) = 0 := by
    rw [frobInner_eq_trace, Matrix.transpose_mul, hPsym]
    have hprod : Eᵀ * P * ((1 - P) * E) = 0 := by
      calc Eᵀ * P * ((1 - P) * E)
          = Eᵀ * (P * (1 - P)) * E := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPid, sub_self, Matrix.mul_zero, Matrix.zero_mul]
    rw [hprod, Matrix.trace_zero]
  have hpyth : frobNormSq E = frobNormSq (P * E) + frobNormSq ((1 - P) * E) := by
    let Q : Matrix I I ℝ := 1 - P
    change frobNormSq E = frobNormSq (P * E) + frobNormSq (Q * E)
    have h1' : E = P * E + Q * E := h1
    conv_lhs => rw [h1']
    unfold frobNormSq
    have hpt (i : I) (t : T) :
        ((P * E) i t + (Q * E) i t) ^ 2 =
          (P * E) i t ^ 2 + 2 * ((P * E) i t * (Q * E) i t) + (Q * E) i t ^ 2 := by ring
    simp_rw [Matrix.add_apply, hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    change frobNormSq (P * E) + 2 * frobInner (P * E) (Q * E) + frobNormSq (Q * E) =
      frobNormSq (P * E) + frobNormSq (Q * E)
    rw [hcross]
    ring
  have hnn : 0 ≤ frobNormSq ((1 - P) * E) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨hpyth, by linarith⟩

/-- Bias–variance MSE decomposition and SNR monotonicity for orthogonal subspace denoising
`P` applied to a noisy reservoir matrix `R_S = R_ideal + E` under any normalized finite
probability law `p` with zero-mean noise `E[E] = 0` (Section IV.A):
1. `E[‖P (R_ideal + E) - R_ideal‖_F²] = ‖(I - P) R_ideal‖_F² + E[‖P E‖_F²]`
   (capturing both Fig. 6(a) over-truncation bias and Fig. 6(b) active-subspace noise suppression),
2. `E[‖P E‖_F²] ≤ E[‖E‖_F²]`,
3. When `P R_ideal = R_ideal` (signal contained in retained subspace), SNR improves monotonically:
   `‖R_ideal‖_F² / E[‖E‖_F²] ≤ ‖R_ideal‖_F² / E[‖P E‖_F²]`. -/
theorem subspace_denoising_mse_and_snr {α I T : Type*} [Fintype α] [Fintype I] [Fintype T]
    [DecidableEq I] {p : α → ℝ} (hnn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1)
    (P : Matrix I I ℝ) (hPsym : Pᵀ = P) (hPid : P * P = P)
    (R_ideal : Matrix I T ℝ) (E : α → Matrix I T ℝ)
    (hzero : ∀ i t, mean p (fun x => E x i t) = 0) :
    mean p (fun x => frobNormSq (P * (R_ideal + E x) - R_ideal)) =
      frobNormSq ((1 - P) * R_ideal) + mean p (fun x => frobNormSq (P * E x)) ∧
    mean p (fun x => frobNormSq (P * E x)) ≤ mean p (fun x => frobNormSq (E x)) ∧
    (P * R_ideal = R_ideal → 0 < mean p (fun x => frobNormSq (P * E x)) →
      frobNormSq R_ideal / mean p (fun x => frobNormSq (E x)) ≤
        frobNormSq R_ideal / mean p (fun x => frobNormSq (P * E x))) := by
  have hPzero (i : I) (t : T) : mean p (fun x => (P * E x) i t) = 0 := by
    unfold mean
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hfactor : ∑ x : α, p x * (P i k * E x k t) = P i k * mean p (fun x => E x k t) := by
      unfold mean
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hfactor, hzero k t, mul_zero]
  have hmse :
      mean p (fun x => frobNormSq (P * (R_ideal + E x) - R_ideal)) =
        frobNormSq ((1 - P) * R_ideal) + mean p (fun x => frobNormSq (P * E x)) := by
    let B : Matrix I T ℝ := (1 - P) * R_ideal
    change mean p (fun x => frobNormSq (P * (R_ideal + E x) - R_ideal)) =
      frobNormSq B + mean p (fun x => frobNormSq (P * E x))
    have hrew (x : α) : P * (R_ideal + E x) - R_ideal = P * E x - B := by
      dsimp only [B]
      rw [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul]; abel
    simp_rw [hrew]
    unfold mean frobNormSq
    have hsplit :
        ∑ x : α, p x * ∑ i : I, ∑ t : T, (P * E x - B) i t ^ 2 =
          (∑ x : α, ∑ i : I, ∑ t : T, p x * B i t ^ 2) -
          (∑ x : α, ∑ i : I, ∑ t : T, p x * (2 * B i t * (P * E x) i t)) +
          (∑ x : α, p x * ∑ i : I, ∑ t : T, (P * E x) i t ^ 2) := by
      have hinner (x : α) :
          p x * ∑ i : I, ∑ t : T, (P * E x - B) i t ^ 2 =
            (∑ i : I, ∑ t : T, p x * B i t ^ 2) -
            (∑ i : I, ∑ t : T, p x * (2 * B i t * (P * E x) i t)) +
            p x * ∑ i : I, ∑ t : T, (P * E x) i t ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
        change p x * ((P * E x) i t - B i t) ^ 2 = _
        ring
      simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit]
    have hconst :
        ∑ x : α, ∑ i : I, ∑ t : T, p x * B i t ^ 2 =
          ∑ i : I, ∑ t : T, B i t ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, hp, one_mul]
    have hcross :
        ∑ x : α, ∑ i : I, ∑ t : T, p x * (2 * B i t * (P * E x) i t) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hf :
          ∑ x : α, p x * (2 * B i t * (P * E x) i t) =
            2 * B i t * mean p (fun x => (P * E x) i t) := by
        unfold mean
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hf, hPzero i t, mul_zero]
    rw [hconst, hcross, sub_zero]
  have hle : mean p (fun x => frobNormSq (P * E x)) ≤ mean p (fun x => frobNormSq (E x)) := by
    unfold mean
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (orth_proj_frob_pythagorean P hPsym hPid (E x)).2 (hnn x)
  refine ⟨hmse, hle, fun _ hpos => ?_⟩
  have hsig_nn : 0 ≤ frobNormSq R_ideal :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact div_le_div_of_nonneg_left hsig_nn hpos hle

/-- Linear temporal filter `∑_{t < N} w t * f_i(t)` applied to a neuron's raw finite-shot
frequency sequence over `N` independent RF-QRC steps (Section IV.B). -/
def linearFilterFreq (w : ℕ → ℝ) (i : Ω) (S : ℕ) :
    (N : ℕ) → Shots (Shots Ω S) N → ℝ
  | 0, _ => 0
  | N + 1, z => w N * frequency i S z.1 + linearFilterFreq w i S N z.2

/-- Exact mean and variance of any linear temporal filter applied to independent raw
RF-QRC shot frequencies (Section IV.B):
`E[F_w(f_i)] = ∑_{t < N} w_t p_i(t)` and
`Var[F_w(f_i)] = (∑_{t < N} w_t² p_i(t) (1 - p_i(t))) / S`. -/
theorem linearFilterFreq_mean_and_var {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S : ℕ} (hS : 0 < S) (w : ℕ → ℝ) (i : Ω) (N : ℕ) :
    mean (historyLaw ψ S N) (linearFilterFreq w i S N) =
      ∑ t ∈ range N, w t * BornProb (ψ t) i ∧
    covariance (historyLaw ψ S N) (linearFilterFreq w i S N) (linearFilterFreq w i S N) =
      (∑ t ∈ range N, w t ^ 2 * multinomial (ψ t) i i) / S := by
  induction N with
  | zero =>
    constructor
    · change mean (fun _ : PUnit => 1) (fun _ => 0) = 0; simp [mean]
    · simp only [Finset.range_zero, Finset.sum_empty, zero_div]
      change covariance (fun _ : PUnit => 1) (fun _ => 0) (fun _ => 0) = 0
      simp [covariance, mean]
  | succ N ih =>
    let p := shotLaw (BornProb (ψ N)) S
    have hp := shotLaw_normalized _ (bornProb_sum_eq_one (hψ N)) S
    have hhist := history_normalized hψ S N
    have hmean_step :
        mean (historyLaw ψ S (N + 1)) (linearFilterFreq w i S (N + 1)) =
          w N * BornProb (ψ N) i + mean (historyLaw ψ S N) (linearFilterFreq w i S N) := by
      change mean (fun z : Shots Ω S × Shots (Shots Ω S) N => p z.1 * historyLaw ψ S N z.2)
          (fun z => w N * frequency i S z.1 + linearFilterFreq w i S N z.2) = _
      rw [product_mean_add p _ hp hhist (fun x => w N * frequency i S x)
            (linearFilterFreq w i S N), mean_scale,
          show mean p (frequency i S) = BornProb (ψ N) i from frequency_mean (hψ N) hS i]
    have hcov_step :
        covariance (historyLaw ψ S (N + 1))
            (linearFilterFreq w i S (N + 1)) (linearFilterFreq w i S (N + 1)) =
          w N ^ 2 * (multinomial (ψ N) i i / S) +
            covariance (historyLaw ψ S N) (linearFilterFreq w i S N) (linearFilterFreq w i S N) := by
      have hprod :
          covariance (fun z : Shots Ω S × Shots (Shots Ω S) N => p z.1 * historyLaw ψ S N z.2)
              (fun z => w N * frequency i S z.1 + linearFilterFreq w i S N z.2)
              (fun z => w N * frequency i S z.1 + linearFilterFreq w i S N z.2) =
            covariance p (fun x => w N * frequency i S x) (fun x => w N * frequency i S x) +
              covariance (historyLaw ψ S N) (linearFilterFreq w i S N) (linearFilterFreq w i S N) := by
        unfold covariance
        have hpm := product_mean_add p (historyLaw ψ S N) hp hhist
          (fun x => w N * frequency i S x) (linearFilterFreq w i S N)
        rw [hpm]
        unfold mean
        rw [Fintype.sum_prod_type]
        have h (x : Shots Ω S) (y : Shots (Shots Ω S) N) :
            p x * historyLaw ψ S N y *
                ((w N * frequency i S x + linearFilterFreq w i S N y) *
                  (w N * frequency i S x + linearFilterFreq w i S N y)) =
              p x * (w N * frequency i S x * (w N * frequency i S x)) * historyLaw ψ S N y +
              2 * (p x * (w N * frequency i S x)) * (historyLaw ψ S N y * linearFilterFreq w i S N y) +
              p x * (historyLaw ψ S N y * (linearFilterFreq w i S N y * linearFilterFreq w i S N y)) := by
          ring
        simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hhist, mul_one]
        rw [← Finset.sum_mul, ← Finset.sum_mul, hp, one_mul, ← Finset.mul_sum]
        ring
      change covariance (fun z : Shots Ω S × Shots (Shots Ω S) N => p z.1 * historyLaw ψ S N z.2)
          (fun z => w N * frequency i S z.1 + linearFilterFreq w i S N z.2)
          (fun z => w N * frequency i S z.1 + linearFilterFreq w i S N z.2) = _
      rw [hprod]
      have hsc :
          covariance p (fun x => w N * frequency i S x) (fun x => w N * frequency i S x) =
            w N ^ 2 * covariance p (frequency i S) (frequency i S) := by
        unfold covariance
        have hsq (x : Shots Ω S) :
            w N * frequency i S x * (w N * frequency i S x) =
              w N ^ 2 * (frequency i S x * frequency i S x) := by ring
        simp only [hsq, mean_scale]
        ring
      rw [hsc, show covariance p (frequency i S) (frequency i S) = multinomial (ψ N) i i / S from
        frequency_covariance (hψ N) hS i i]
    constructor
    · rw [hmean_step, ih.1, Finset.sum_range_succ, add_comm]
    · rw [hcov_step, ih.2, Finset.sum_range_succ, add_div]
      ring

/-- Bias–variance MSE decomposition and uniform variance bound for temporal signal filtering
(Section IV.B):
1. `E[(F_w(f_i) - target)²] = (∑ w_t p_i(t) - target)² + (∑ w_t² p_i(t)(1 - p_i(t))) / S`.
2. Variance is bounded by `(∑ w_t²) / (4 S)`.
3. For a uniform moving average of window length `L > 0` (`w_t = 1 / L`), noise variance is
   at most `1 / (4 L S)` (exact `1 / L` variance suppression).
4. For any polynomial-exact (Savitzky–Golay) filter satisfying `∑ w_t p_i(t) = target`, bias
   vanishes identically and MSE equals `(∑ w_t² p_i(t)(1 - p_i(t))) / S ≤ (∑ w_t²) / (4 S)`. -/
theorem linearFilter_mse_and_moving_average {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S : ℕ} (hS : 0 < S) (w : ℕ → ℝ) (i : Ω) (N : ℕ) (target : ℝ) :
    mean (historyLaw ψ S N) (fun z => (linearFilterFreq w i S N z - target) ^ 2) =
      ((∑ t ∈ range N, w t * BornProb (ψ t) i) - target) ^ 2 +
        (∑ t ∈ range N, w t ^ 2 * multinomial (ψ t) i i) / S ∧
    (∑ t ∈ range N, w t ^ 2 * multinomial (ψ t) i i) / S ≤
      (∑ t ∈ range N, w t ^ 2) / (4 * (S : ℝ)) := by
  have hnorm := history_normalized hψ S N
  obtain ⟨hmean, hvar⟩ := linearFilterFreq_mean_and_var hψ hS w i N
  let μ : ℝ := ∑ t ∈ range N, w t * BornProb (ψ t) i
  have hmse :
      mean (historyLaw ψ S N) (fun z => (linearFilterFreq w i S N z - target) ^ 2) =
        (μ - target) ^ 2 +
          mean (historyLaw ψ S N) (fun z => (linearFilterFreq w i S N z - μ) ^ 2) := by
    have hpt (z : Shots (Shots Ω S) N) :
        (linearFilterFreq w i S N z - target) ^ 2 =
          (μ - target) ^ 2 + 2 * (μ - target) * (linearFilterFreq w i S N z - μ) +
            (linearFilterFreq w i S N z - μ) ^ 2 := by ring
    unfold mean
    simp_rw [hpt, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ z : Shots (Shots Ω S) N, historyLaw ψ S N z * (μ - target) ^ 2 =
        (μ - target) ^ 2 := by rw [← Finset.sum_mul, hnorm, one_mul]
    have h2 : ∑ z : Shots (Shots Ω S) N,
        historyLaw ψ S N z * (2 * (μ - target) * (linearFilterFreq w i S N z - μ)) = 0 := by
      have hf (z : Shots (Shots Ω S) N) :
          historyLaw ψ S N z * (2 * (μ - target) * (linearFilterFreq w i S N z - μ)) =
            2 * (μ - target) * (historyLaw ψ S N z * linearFilterFreq w i S N z -
              μ * historyLaw ψ S N z) := by ring
      simp_rw [hf, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hnorm, mul_one]
      have hm : ∑ z : Shots (Shots Ω S) N, historyLaw ψ S N z * linearFilterFreq w i S N z = μ := hmean
      rw [hm, sub_self, mul_zero]
    rw [h1, h2, add_zero]
  have hvar' :
      mean (historyLaw ψ S N) (fun z => (linearFilterFreq w i S N z - μ) ^ 2) =
        (∑ t ∈ range N, w t ^ 2 * multinomial (ψ t) i i) / S := by
    have h1 : (fun z => (linearFilterFreq w i S N z - μ) ^ 2) =
        fun z => (linearFilterFreq w i S N z - mean (historyLaw ψ S N) (linearFilterFreq w i S N)) ^ 2 := by
      rw [hmean]
    rw [h1, mean_sq_sub_mean_eq_variance hnorm, hvar]
  rw [hmse, hvar']
  refine ⟨rfl, ?_⟩
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [div_le_div_iff₀ hSpos (by positivity)]
  have hsum : ∑ t ∈ range N, w t ^ 2 * multinomial (ψ t) i i ≤
      (1 / 4 : ℝ) * ∑ t ∈ range N, w t ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hm := (multinomial_diag_bounds (hψ t) i).2
    nlinarith [sq_nonneg (w t)]
  nlinarith

/-- Uniform moving-average variance shrinkage (Section IV.B): averaging over a window of
`L > 0` independent RF-QRC steps reduces shot-noise variance by an exact factor `1 / L`
to at most `1 / (4 L S)`. -/
theorem movingAverage_var_le {ψ : ℕ → QState Ω} (hψ : ∀ t, Normalized (ψ t))
    {S L : ℕ} (hS : 0 < S) (hL : 0 < L) (i : Ω) :
    covariance (historyLaw ψ S L)
        (linearFilterFreq (fun _ => 1 / (L : ℝ)) i S L)
        (linearFilterFreq (fun _ => 1 / (L : ℝ)) i S L) ≤
      1 / (4 * (L : ℝ) * (S : ℝ)) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [(linearFilterFreq_mean_and_var hψ hS (fun _ => 1 / (L : ℝ)) i L).2]
  refine (linearFilter_mse_and_moving_average hψ hS (fun _ => 1 / (L : ℝ)) i L 0).2.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

end QatlibQuantumMachineLearning.Papers.RFReservoir24
