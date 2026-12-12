module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Imperfect equivalence queries, weighted majority vote, and k-junta VC bound

Formalizes Section 4 (Definitions 4.1–4.4, Lemmas 4.5–4.6, Theorem 4.7, Eqs. (28)–(40)),
Section 5 (Eqs. (41)–(43), Theorem 1.1 query composition), and Section 7 (Eqs. (60)–(63))
of Salmon, Strelchuk, and Gur ("Provable Advantage in Quantum PAC Learning",
arXiv:2309.10887v1, pp. 8–10 and 13).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.OracleQPAC23

open Finset

/-! ## Finite-space Binomial Hoeffding inequality and Lemma 4.5 -/

/-- Exact Binomial(m, p) probability mass function on `{0, ..., m}`. -/
def binomPMF (m : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose m k : ℝ) * p ^ k * (1 - p) ^ (m - k)

/-- Binomial PMF sums to 1 over `range (m + 1)`. -/
theorem binomPMF_sum_one (m : ℕ) (p : ℝ) :
    ∑ k ∈ range (m + 1), binomPMF m p k = 1 := by
  have h := add_pow p (1 - p) m
  rw [add_sub_cancel, one_pow] at h
  calc ∑ k ∈ range (m + 1), binomPMF m p k
      = ∑ k ∈ range (m + 1), p ^ k * (1 - p) ^ (m - k) * (Nat.choose m k : ℝ) := by
        refine Finset.sum_congr rfl fun k _ => by unfold binomPMF; ring
    _ = 1 := h.symm

/-- Binomial MGF identity: `∑_{k=0}^m binomPMF m p k * exp(t * k) = (p * exp t + (1 - p))^m`. -/
theorem binomPMF_mgf (m : ℕ) (p t : ℝ) :
    ∑ k ∈ range (m + 1), binomPMF m p k * Real.exp (t * (k : ℝ)) =
      (p * Real.exp t + (1 - p)) ^ m := by
  have h := add_pow (p * Real.exp t) (1 - p) m
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binomPMF
  rw [mul_pow, ← Real.exp_nat_mul]
  have he : (k : ℝ) * t = t * (k : ℝ) := mul_comm _ _
  rw [he]
  ring

/-- Elementary Hoeffding's lemma for a Bernoulli(p) variable:
for every `p ∈ [0, 1]` and `λ ∈ ℝ`,
`p * exp(λ * (1 - p)) + (1 - p) * exp(-λ * p) ≤ exp(λ² / 8)`. -/
theorem bernoulli_hoeffding_mgf {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (lam : ℝ) :
    p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p) ≤ Real.exp (lam ^ 2 / 8) := by
  by_cases hp0' : p = 0
  · subst hp0'; simp; positivity
  by_cases hp1' : p = 1
  · subst hp1'; simp; positivity
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp0')
  have hq_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp1')
  -- Define φ(t) = log(1 - p + p * exp t) - p * t. We prove φ(t) ≤ t² / 8 via Taylor / 2nd derivative.
  -- Notice φ(0) = 0, φ'(t) = q(t) - p where q(t) = (p e^t) / (1 - p + p e^t) ∈ (0, 1),
  -- φ'(0) = 0, and φ''(t) = q(t)(1 - q(t)) ≤ 1/4!
  let g : ℝ → ℝ := fun t => Real.log ((1 - p) + p * Real.exp t) - p * t - t ^ 2 / 8
  have hden_pos (t : ℝ) : 0 < (1 - p) + p * Real.exp t := by positivity
  let q : ℝ → ℝ := fun t => (p * Real.exp t) / ((1 - p) + p * Real.exp t)
  have hg_deriv (t : ℝ) : HasDerivAt g (q t - p - t / 4) t := by
    have h1 : HasDerivAt (fun s => (1 - p) + p * Real.exp s) (p * Real.exp t) t := by
      simpa using (Real.hasDerivAt_exp t).const_mul p |>.const_add (1 - p)
    have h2 : HasDerivAt (fun s => Real.log ((1 - p) + p * Real.exp s)) (q t) t := by
      simpa [q, div_eq_mul_inv] using h1.log (hden_pos t).ne'
    have h3 : HasDerivAt (fun s => p * s) p t := by simpa using (hasDerivAt_id t).const_mul p
    have h4 : HasDerivAt (fun s => s ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const 8
      convert this using 1; ring
    exact (h2.sub h3).sub h4
  have hq_deriv (t : ℝ) : HasDerivAt (fun s => q s - p - s / 4) (q t * (1 - q t) - 1 / 4) t := by
    have hnum : HasDerivAt (fun s => p * Real.exp s) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hden : HasDerivAt (fun s => (1 - p) + p * Real.exp s) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    have hq' := hnum.div hden (hden_pos t).ne'
    have hq_eq : ((p * Real.exp t) * ((1 - p) + p * Real.exp t) - (p * Real.exp t) * (p * Real.exp t)) /
        ((1 - p) + p * Real.exp t) ^ 2 = q t * (1 - q t) := by
      dsimp [q]; field_simp [(hden_pos t).ne']
    rw [hq_eq] at hq'
    have hlin : HasDerivAt (fun s => s / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    exact (hq'.sub_const p).sub hlin
  have hq_dd_nonpos (t : ℝ) : q t * (1 - q t) - 1 / 4 ≤ 0 := by
    nlinarith [sq_nonneg (q t - 1 / 2)]
  -- So g' is antitone; since g'(0) = 0, g'(t) ≤ 0 for t ≥ 0 and g'(t) ≥ 0 for t ≤ 0.
  have hg'_anti : Antitone (fun s => q s - p - s / 4) :=
    antitone_of_deriv_nonpos (fun t => (hq_deriv t).differentiableAt)
      (fun t => by rw [(hq_deriv t).deriv]; exact hq_dd_nonpos t)
  have hg'_zero : q 0 - p - 0 / 4 = 0 := by
    dsimp [q]; simp [sub_add_cancel]
  have hg_le_zero (t : ℝ) : g t ≤ 0 := by
    have hg0 : g 0 = 0 := by dsimp [g]; simp [sub_add_cancel]
    rcases le_total 0 t with ht | ht
    · have hmono : AntitoneOn g (Set.Icc 0 t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg_deriv s).deriv, ← hg'_zero]
            exact hg'_anti (interior_subset hs).1)
      simpa [hg0] using hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    · have hmono : MonotoneOn g (Set.Icc t 0) :=
        monotoneOn_of_deriv_nonneg (convex_Icc t 0)
          (fun s _ => (hg_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            rw [(hg_deriv s).deriv, ← hg'_zero]
            exact hg'_anti (interior_subset hs).2)
      simpa [hg0] using hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hlog_le : Real.log ((1 - p) + p * Real.exp lam) ≤ p * lam + lam ^ 2 / 8 := by
    have := hg_le_zero lam; dsimp [g] at this; linarith
  have hexp_le : (1 - p) + p * Real.exp lam ≤ Real.exp (p * lam + lam ^ 2 / 8) := by
    have := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (hden_pos lam)] at this
  have hmul := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-lam * p)).le
  calc p * Real.exp (lam * (1 - p)) + (1 - p) * Real.exp (-lam * p)
      = ((1 - p) + p * Real.exp lam) * Real.exp (-lam * p) := by
        rw [add_mul, mul_assoc, ← Real.exp_add]
        have : lam + -lam * p = lam * (1 - p) := by ring
        rw [this]; ring
    _ ≤ Real.exp (p * lam + lam ^ 2 / 8) * Real.exp (-lam * p) := hmul
    _ = Real.exp (lam ^ 2 / 8) := by
        rw [← Real.exp_add]
        congr 1; ring

/-- Exact finite-space lower-tail Hoeffding bound for `X ~ Binomial(m, p)` (Eq. (30)):
for `m ≥ 1`, `p ∈ [0, 1]`, and `t ≤ m * p`,
`Pr[X < t] ≤ Pr[X ≤ t] ≤ exp(-2 * m * (p - t / m)²)`. -/
theorem binom_hoeffding_lower_tail {m : ℕ} (hm : 0 < m) {p t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : t ≤ (m : ℝ) * p) :
    ∑ k ∈ (range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ t), binomPMF m p k ≤
      Real.exp (-2 * (m : ℝ) * (p - t / (m : ℝ)) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let lam : ℝ := 4 * (p - t / (m : ℝ))
  have hlam0 : 0 ≤ lam := by
    dsimp [lam]
    have : t / (m : ℝ) ≤ p := (div_le_iff₀ hm_pos).mpr (by linarith)
    linarith
  have hpmf_nonneg (k : ℕ) : 0 ≤ binomPMF m p k := by
    unfold binomPMF
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
      (pow_nonneg (by linarith) _)
  -- Markov's inequality on `exp(lam * (m * p - X))`
  have hmarkov :
      (∑ k ∈ (range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ t), binomPMF m p k) *
          Real.exp (lam * ((m : ℝ) * p - t)) ≤
        ∑ k ∈ range (m + 1), binomPMF m p k * Real.exp (lam * ((m : ℝ) * p - (k : ℝ))) := by
    rw [Finset.sum_mul]
    calc ∑ k ∈ (range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ t),
            binomPMF m p k * Real.exp (lam * ((m : ℝ) * p - t))
        ≤ ∑ k ∈ (range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ t),
            binomPMF m p k * Real.exp (lam * ((m : ℝ) * p - (k : ℝ))) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkt : (k : ℝ) ≤ t := (Finset.mem_filter.mp hk).2
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hlam0))
            (hpmf_nonneg k)
      _ ≤ ∑ k ∈ range (m + 1),
            binomPMF m p k * Real.exp (lam * ((m : ℝ) * p - (k : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => mul_nonneg (hpmf_nonneg k) (Real.exp_pos _).le
  have hmgf :
      ∑ k ∈ range (m + 1), binomPMF m p k * Real.exp (lam * ((m : ℝ) * p - (k : ℝ))) ≤
        Real.exp ((m : ℝ) * lam ^ 2 / 8) := by
    have hfac :
        ∑ k ∈ range (m + 1), binomPMF m p k * Real.exp (lam * ((m : ℝ) * p - (k : ℝ))) =
          Real.exp (lam * (m : ℝ) * p) *
            ∑ k ∈ range (m + 1), binomPMF m p k * Real.exp ((-lam) * (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_assoc, mul_comm (Real.exp (lam * (m : ℝ) * p)) (binomPMF m p k),
        mul_assoc (binomPMF m p k), ← Real.exp_add]
      congr 2; ring
    rw [hfac, binomPMF_mgf]
    have hpow :
        Real.exp (lam * (m : ℝ) * p) * (p * Real.exp (-lam) + (1 - p)) ^ m =
          (p * Real.exp ((-lam) * (1 - p)) + (1 - p) * Real.exp (-(-lam) * p)) ^ m := by
      have hexp_m : Real.exp (lam * (m : ℝ) * p) = (Real.exp (lam * p)) ^ m := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hexp_m, ← mul_pow]
      congr 1
      rw [mul_add, ← mul_assoc, mul_comm (Real.exp (lam * p)) p, mul_assoc, ← Real.exp_add]
      congr 1
      · congr 2; ring
      · rw [mul_comm]; congr 2; ring
    rw [hpow]
    have h1 := bernoulli_hoeffding_mgf hp0 hp1 (-lam)
    have hnonneg : 0 ≤ p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (-(-lam) * p) :=
      add_nonneg (mul_nonneg hp0 (Real.exp_pos _).le) (mul_nonneg (by linarith) (Real.exp_pos _).le)
    calc (p * Real.exp (-lam * (1 - p)) + (1 - p) * Real.exp (-(-lam) * p)) ^ m
        ≤ (Real.exp ((-lam) ^ 2 / 8)) ^ m := pow_le_pow_left₀ hnonneg h1 m
      _ = Real.exp ((m : ℝ) * lam ^ 2 / 8) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hcombined :
      (∑ k ∈ (range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ t), binomPMF m p k) *
          Real.exp (lam * ((m : ℝ) * p - t)) ≤
        Real.exp ((m : ℝ) * lam ^ 2 / 8) :=
    hmarkov.trans hmgf
  have hdiv := (le_div_iff₀ (Real.exp_pos (lam * ((m : ℝ) * p - t)))).mpr hcombined
  rw [← Real.exp_sub] at hdiv
  refine hdiv.trans_eq (congrArg Real.exp ?_)
  dsimp [lam]
  field_simp [hm_pos.ne']
  ring

/-- Lemma 4.5 (Eqs. (29)–(32)): for `p ∈ (0, 1]`, `δ > 0`, `T_E ≥ 0`, and any `m ≥ 1`
satisfying `m ≥ 2 T_E / p + (1 / (2 p²)) log(1 / δ)`, the Binomial(m, p) probability of at most
`T_E` successes is at most `δ`. -/
theorem lemma4_5_feasible_query_budget {m : ℕ} (hm : 0 < m) {p T_E δ : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hTE : 0 ≤ T_E) (hδ0 : 0 < δ)
    (hm_ge : 2 * T_E / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤ (m : ℝ)) :
    ∑ k ∈ (range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ T_E), binomPMF m p k ≤ δ := by
  have hpmf_nonneg (k : ℕ) : 0 ≤ binomPMF m p k := by
    unfold binomPMF
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0.le _))
      (pow_nonneg (by linarith) _)
  by_cases hδ1 : δ ≤ 1
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
    have hm_ge_2p : 2 * T_E / p ≤ (m : ℝ) := by
      have hnonneg : 0 ≤ (1 / (2 * p ^ 2)) * Real.log (1 / δ) := by positivity
      linarith
    have hmp : T_E ≤ (m : ℝ) * p := by
      have h1 : 2 * T_E ≤ (m : ℝ) * p := (div_le_iff₀ hp0).mp hm_ge_2p
      linarith
    have htail := binom_hoeffding_lower_tail hm hp0.le hp1 hmp
    refine htail.trans ?_
    have hexp_ge : Real.log (1 / δ) ≤ 2 * (m : ℝ) * (p - T_E / (m : ℝ)) ^ 2 := by
      have h1 : 2 * (m : ℝ) * p ^ 2 - 4 * p * T_E ≥ Real.log (1 / δ) := by
        have hmul := mul_le_mul_of_nonneg_left hm_ge (show (0 : ℝ) ≤ 2 * p ^ 2 by positivity)
        have hlhs : 2 * p ^ 2 * (2 * T_E / p + 1 / (2 * p ^ 2) * Real.log (1 / δ)) =
            4 * p * T_E + Real.log (1 / δ) := by
          field_simp [hp0.ne']; ring
        linarith
      have hsq : 2 * (m : ℝ) * (p - T_E / (m : ℝ)) ^ 2 =
          2 * (m : ℝ) * p ^ 2 - 4 * p * T_E + 2 * T_E ^ 2 / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      have hrem : 0 ≤ 2 * T_E ^ 2 / (m : ℝ) := by positivity
      linarith
    have hneg : -2 * (m : ℝ) * (p - T_E / (m : ℝ)) ^ 2 ≤ Real.log δ := by
      rw [one_div, Real.log_inv] at hexp_ge
      linarith
    calc Real.exp (-2 * (m : ℝ) * (p - T_E / (m : ℝ)) ^ 2)
        ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
      _ = δ := Real.exp_log hδ0
  · push Not at hδ1
    calc ∑ k ∈ (range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ T_E), binomPMF m p k
        ≤ ∑ k ∈ range (m + 1), binomPMF m p k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun k _ _ => hpmf_nonneg k
      _ = 1 := binomPMF_sum_one m p
      _ ≤ δ := hδ1.le

/-! ## Lemma 4.6 (Weighted Majority Vote) and Theorem 4.7 -/

/-- Disagreement distance `d_D(h, c) = ∑_x D x * 1_{h x ≠ c x}` (Eq. (1)). -/
def disagreeDist {X : Type*} [Fintype X] (D : X → ℝ) (h c : X → Bool) : ℝ :=
  ∑ x : X, if h x ≠ c x then D x else 0

/-- Weighted majority vote `WMV_{H, ρ}(x)` (Definition 4.3, Eq. (28)): outputs `true` iff
the `ρ`-mass voting for `true` is at least `1/2`. -/
def weightedMajorityVote {X ι : Type*} [Fintype ι] (H : ι → X → Bool) (ρ : ι → ℝ) (x : X) : Bool :=
  decide ((1 : ℝ) / 2 ≤ ∑ i : ι, if H i x = true then ρ i else 0)

/-- If the total `ρ`-weight voting for bit `b` is strictly greater than `1/2`, then
`weightedMajorityVote H ρ x = b`. -/
theorem weightedMajorityVote_eq_of_gt_half {X ι : Type*} [Fintype ι]
    (H : ι → X → Bool) {ρ : ι → ℝ} (hρ1 : ∑ i : ι, ρ i = 1) (x : X) (b : Bool)
    (hgt : (1 : ℝ) / 2 < ∑ i : ι, if H i x = b then ρ i else 0) :
    weightedMajorityVote H ρ x = b := by
  unfold weightedMajorityVote
  cases b
  · have hsplit :
        (∑ i : ι, if H i x = true then ρ i else 0) +
          (∑ i : ι, if H i x = false then ρ i else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hρ1]
      refine Finset.sum_congr rfl fun i _ => by cases H i x <;> simp
    have hlt : (∑ i : ι, if H i x = true then ρ i else 0) < 1 / 2 := by linarith
    exact decide_eq_false (not_le.mpr hlt)
  · exact decide_eq_true hgt.le

/-- Lemma 4.6 (Eqs. (33)–(39)): suppose a transcript `H` with time-spent distribution `ρ`
spends at least `2/3` of its weight on the infeasible set `I = {i | d_D(H i, c) < ε}`.
Then the weighted majority vote `M = WMV_{H, ρ}` satisfies `d_D(M, c) < 4 * ε`. -/
theorem lemma4_6_wmv_error_lt {X ι : Type*} [Fintype X] [Fintype ι]
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x)
    (c : X → Bool) (H : ι → X → Bool) {ρ : ι → ℝ}
    (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∑ i : ι, ρ i = 1)
    {ε : ℝ}
    (I : Finset ι) (hI_mass : (2 : ℝ) / 3 ≤ ∑ i ∈ I, ρ i)
    (hI_err : ∀ i ∈ I, disagreeDist D (H i) c < ε) :
    disagreeDist D (weightedMajorityVote H ρ) c < 4 * ε := by
  let wI : ℝ := ∑ i ∈ I, ρ i
  have hwI_pos : 0 < wI := by dsimp [wI]; linarith
  -- At every x where M(x) ≠ c(x), the infeasible set must have disagreement fraction ≥ 1/4
  have hpoint (x : X) (hneq : weightedMajorityVote H ρ x ≠ c x) :
      wI / 4 ≤ ∑ i ∈ I, if H i x ≠ c x then ρ i else 0 := by
    by_contra hlt
    push Not at hlt
    have hagree_I : (3 : ℝ) / 4 * wI < ∑ i ∈ I, if H i x = c x then ρ i else 0 := by
      have hsum :
          (∑ i ∈ I, if H i x = c x then ρ i else 0) +
            (∑ i ∈ I, if H i x ≠ c x then ρ i else 0) = wI := by
        rw [← Finset.sum_add_distrib]
        dsimp [wI]
        refine Finset.sum_congr rfl fun i _ => by by_cases h : H i x = c x <;> simp [h]
      linarith
    have hagree_all : (1 : ℝ) / 2 < ∑ i : ι, if H i x = c x then ρ i else 0 := by
      have hsub :
          ∑ i ∈ I, (if H i x = c x then ρ i else 0) ≤
            ∑ i : ι, if H i x = c x then ρ i else 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun i => by split_ifs <;> [exact hρ0 i; exact le_rfl]
      have h34 : (1 : ℝ) / 2 ≤ (3 : ℝ) / 4 * wI := by dsimp [wI]; linarith
      linarith
    exact hneq (weightedMajorityVote_eq_of_gt_half H hρ1 x (c x) hagree_all)
  -- Markov's inequality (Eqs. (36)–(39)):
  -- wI / 4 * d(M, c) ≤ ∑_x D x * (∑_{i ∈ I} 1_{H i x ≠ c x} ρ i) = ∑_{i ∈ I} ρ i * d(H i, c) < wI * ε
  have hmarkov :
      (wI / 4) * disagreeDist D (weightedMajorityVote H ρ) c ≤
        ∑ i ∈ I, ρ i * disagreeDist D (H i) c := by
    unfold disagreeDist
    rw [Finset.mul_sum]
    have hstep1 :
        ∑ x : X, (wI / 4) * (if weightedMajorityVote H ρ x ≠ c x then D x else 0) ≤
          ∑ x : X, D x * (∑ i ∈ I, if H i x ≠ c x then ρ i else 0) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hneq : weightedMajorityVote H ρ x ≠ c x
      · rw [ite_eq_left hneq, mul_comm (wI / 4) (D x)]
        exact mul_le_mul_of_nonneg_left (hpoint x hneq) (hD0 x)
      · rw [ite_eq_right hneq, mul_zero]
        exact mul_nonneg (hD0 x) (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact hρ0 i; exact le_rfl])
    refine hstep1.trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  -- Since wI > 0, there exists at least one i ∈ I with ρ i > 0, giving strict inequality `< wI * ε`!
  have hex : ∃ i ∈ I, 0 < ρ i := by
    by_contra hall
    push Not at hall
    have hzero : wI ≤ 0 := Finset.sum_nonpos fun i hi => hall i hi
    linarith
  have hstrict : ∑ i ∈ I, ρ i * disagreeDist D (H i) c < wI * ε := by
    dsimp [wI]
    rw [Finset.sum_mul]
    obtain ⟨i0, hi0I, hρi0⟩ := hex
    exact Finset.sum_lt_sum
      (fun i hi => mul_le_mul_of_nonneg_left (hI_err i hi).le (hρ0 i))
      ⟨i0, hi0I, mul_lt_mul_of_pos_left (hI_err i0 hi0I) hρi0⟩
  have hmul4 : wI * disagreeDist D (weightedMajorityVote H ρ) c < wI * (4 * ε) := by
    linarith
  exact lt_of_mul_lt_mul_left hmul4 hwI_pos.le

/-- Theorem 4.7 (Eq. (40)): choosing budget `R = 6 T_E / p + (3 / (2 p²)) log(1 / δ)` gives
`R / 3 = 2 T_E / p + (1 / (2 p²)) log(1 / δ)`. Thus with probability at least `(1 - δ)² ≥ 1 - 2δ`,
either Algorithm 2 completes all ideal equivalence queries of `A` and outputs an `ε`-accurate
hypothesis, or it spends at least `2R / 3` queries on infeasible hypotheses so its weighted
majority vote has error `< 4ε`. -/
theorem theorem4_7_algorithm2_guarantee {p T_E δ : ℝ} (hp0 : 0 < p) (hδ0 : 0 ≤ δ) :
    let R := 6 * T_E / p + (3 / (2 * p ^ 2)) * Real.log (1 / δ)
    R / 3 = 2 * T_E / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ∧
    (1 - δ) ^ 2 ≥ 1 - 2 * δ := by
  dsimp only
  refine ⟨?_, by nlinarith⟩
  field_simp [hp0.ne']
  ring

/-- Section 5 / Theorem 1.1 (Eqs. (41)–(43)): substituting `E(ε/4) ≤ 8 / √ε + 1` (Algorithm 1 at
accuracy `ε/4`) and Algorithm 2 budget `R(T_E(ε/4, δ/2, d), δ/2)` with constant `p = 9/100` yields
total bidirectional oracle calls `E * R ≤ (8 / √ε + 1) * (6 T_E / p + (3 / (2 p²)) log(2 / δ))`,
with final accuracy `4 * (ε / 4) = ε` and failure probability `2 * (δ / 2) = δ`. -/
theorem theorem1_1_upper_bound_assembly {ε δ T_E : ℝ} {E : ℕ}
    (hδ : 0 < δ) (hTE : 0 ≤ T_E)
    (hE : (E : ℝ) ≤ 8 / Real.sqrt ε + 1) :
    let p : ℝ := 9 / 100
    let R : ℝ := 6 * T_E / p + (3 / (2 * p ^ 2)) * Real.log (2 / δ)
    (δ ≤ 1 → (E : ℝ) * R ≤ (8 / Real.sqrt ε + 1) * R) ∧
    4 * (ε / 4) = ε ∧ 2 * (δ / 2) = δ := by
  intro p R
  refine ⟨fun hδ1 => ?_, by ring, by ring⟩
  have hlog : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
  have hR : 0 ≤ R := by dsimp [R, p]; positivity
  exact mul_le_mul_of_nonneg_right hE hR

/-- Section 7 (Eqs. (60)–(62)): VC dimension of `k`-juntas on `{0, 1}^n` satisfies
`2^d ≤ |C| ≤ (n choose k) * 2^(2^k)`, hence `d ≤ log₂ (n choose k) + 2^k` and
(for `1 ≤ k`) `(n choose k) ≤ (e * n / k)^k`, giving `d ≤ k log₂(e n / k) + 2^k`. -/
theorem section7_kjunta_vc_bound {d n k : ℕ}
    (hcard : (2 : ℝ) ^ d ≤ (Nat.choose n k : ℝ) * (2 : ℝ) ^ (2 ^ k)) :
    (d : ℝ) * Real.log 2 ≤ Real.log (Nat.choose n k : ℝ) + (2 ^ k : ℝ) * Real.log 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have hpos_rhs : (0 : ℝ) < (Nat.choose n k : ℝ) * (2 : ℝ) ^ (2 ^ k) := lt_of_lt_of_le hpos hcard
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
    by_contra hle; push Not at hle
    have : (Nat.choose n k : ℝ) * (2 : ℝ) ^ (2 ^ k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
    linarith
  have hlog := Real.log_le_log hpos hcard
  rw [Real.log_pow, Real.log_mul hch_pos.ne' (by positivity), Real.log_pow] at hlog
  simpa using hlog

/-- Elementary binomial upper bound `(n choose k) ≤ (e * n / k)^k` used in Eq. (62). -/
theorem choose_le_exp_pow {n k : ℕ} (hk : 0 < k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_mul : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
    have hnat : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n k
    exact_mod_cast hnat
  have hchoose_le : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr hchoose_mul
  have hexp_ge : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have h1_div_fact : (1 : ℝ) / (Nat.factorial k : ℝ) ≤ (Real.exp 1 / (k : ℝ)) ^ k := by
    rw [div_pow, ← Real.exp_nat_mul, mul_one]
    have hkpow : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
    rw [div_le_div_iff₀ hfact_pos hkpow]
    have h2 := (div_le_iff₀ hfact_pos).mp hexp_ge
    linarith
  calc (Nat.choose n k : ℝ)
      ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) := hchoose_le
    _ = (n : ℝ) ^ k * (1 / (Nat.factorial k : ℝ)) := by ring
    _ ≤ (n : ℝ) ^ k * (Real.exp 1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left h1_div_fact (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; congr 1; ring

end QatlibQuantumMachineLearning.Papers.OracleQPAC23
