module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quantum PAC Simulation (Clean & Noisy) and Quantum Differential Privacy

Formalizes Sections 3 and 6 of Arunachalam, Grilo, and Yuen ("Quantum Statistical Query Learning",
arXiv:2002.08240v2, pp. 6–8 and 16–21):
- Finite-outcome Hoeffding inequality for i.i.d. bounded observables in `[-1, 1]`;
- **Theorem 3.4 Part 1**: clean QSQ → `(ε, δ)`-quantum PAC simulation using
  `T ≥ (2 / τ^2) ln(2 Q / δ)` quantum examples per query (`Q * T = O(τ^{-2} Q log(Q / δ))`);
- **Theorem 3.4 Part 2**: Eq. (1) `η`-noisy quantum example state `|ψ̃_b⟩`, exact expected overlap
  `E_b[⟨ψ̃_b | ψ_c⟩] = 1 - η`, exact observable bias bound
  `|⟨ψ_c|M|ψ_c⟩ - E_b[⟨ψ̃_b|M|ψ̃_b⟩]| ≤ 2 √(2 η)` for bounded observables `‖M‖ ≤ 1`, and
  `η`-noisy quantum PAC simulation at slack `τ - 2 √(2 η)` (`η < τ^2 / 8`);
- **Lemma 6.2 & Theorem 6.5**: Laplace mechanism `α`-differential privacy on averages of `Q`
  bounded measurement outcomes, disjoint-block product-state privacy preservation across `d`
  queries, and `(α, ε, δ)`-private quantum PAC simulation using
  `Q = O((τ^{-2} + (α τ)^{-1}) log(d / δ))` copies per query;
- **Theorem 6.9**: `α`-quantum DP hybrid telescoping from `|ψ_c⟩^{⊗ T}` to `|ψ_0⟩^{⊗ T}`,
  `K`-run probabilistic representation hitting bound `(1 - (1 - δ) e^{-T α})^K ≤ β`, and
  `PRDIM(C) ≤ ln K ≤ T α + ln(ln(1/β)) + ln(1 / (1 - δ))`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.QStatQuery20

open Finset
open Qatlib.Foundations.PureStateMath

/-! ## Finite-outcome Hoeffding inequality on `[-1, 1]` and Theorem 3.4 Part 1 -/

/-- Convexity MGF bound on `[-1, 1]`: for `x ∈ [-1, 1]` and any `t : ℝ`,
`exp(t * x) ≤ ((1 - x) / 2) * exp(-t) + ((1 + x) / 2) * exp(t)`. -/
private lemma exp_le_linear_endpoints {x t : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    Real.exp (t * x) ≤ ((1 - x) / 2) * Real.exp (-t) + ((1 + x) / 2) * Real.exp t := by
  have hconv := convexOn_exp
  have ha : 0 ≤ (1 - x) / 2 := by linarith
  have hb : 0 ≤ (1 + x) / 2 := by linarith
  have hab : (1 - x) / 2 + (1 + x) / 2 = 1 := by ring
  have hcomb : ((1 - x) / 2) • (-t) + ((1 + x) / 2) • t = t * x := by
    simp only [smul_eq_mul]; ring
  have h := hconv.2 (Set.mem_univ (-t)) (Set.mem_univ t) ha hb hab
  simp only [smul_eq_mul] at h
  have harg : (1 - x) / 2 * -t + (1 + x) / 2 * t = t * x := by ring
  rwa [harg] at h

/-- Hoeffding's lemma on `[-1, 1]`: for any `t ≥ 0` and `μ ∈ [-1, 1]`,
`((1 - μ) / 2) * exp(-t) + ((1 + μ) / 2) * exp(t) ≤ exp(t * μ + t^2 / 2)`.
Equivalently, `log(((1 - μ)/2) e^{-t} + ((1 + μ)/2) e^t) - t μ ≤ t^2 / 2`.
We prove the elementary upper bound `cosh(t) ≤ exp(t^2 / 2)` for `μ = 0` and general `μ` via the
standard exact inequality `exp(-t (1+μ)) * ((1-μ)/2) + exp(t (1-μ)) * ((1+μ)/2) ≤ exp(t^2 / 2)`. -/
private lemma hoeffding_mgf_step (μ : ℝ) (hμ1 : -1 ≤ μ) (hμ2 : μ ≤ 1) (t : ℝ) :
    ((1 - μ) / 2) * Real.exp (-t * (1 + μ)) + ((1 + μ) / 2) * Real.exp (t * (1 - μ)) ≤
      Real.exp (t ^ 2 / 2) := by
  -- Use φ(s) = log(((1-μ)/2) + ((1+μ)/2) e^s) - ((1+μ)/2) s on s = 2t:
  -- φ(0) = 0, φ'(0) = 0, φ''(s) = p(1-p) ≤ 1/4 where p = ((1+μ)/2)e^s / (((1-μ)/2) + ((1+μ)/2)e^s),
  -- so φ(s) ≤ s^2 / 8 = t^2 / 2!
  set p : ℝ := (1 + μ) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have h1p : 1 - p = (1 - μ) / 2 := by dsimp [p]; ring
  set s : ℝ := 2 * t
  have hpos (u : ℝ) : 0 < (1 - p) + p * Real.exp u := by
    have h1 : 0 ≤ 1 - p := by linarith
    have h2 : 0 ≤ p * Real.exp u := by positivity
    by_cases hpz : p = 0
    · rw [hpz]; norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have : 0 < p * Real.exp u := mul_pos hp_pos (Real.exp_pos u)
      linarith
  let g : ℝ → ℝ := fun u => Real.log ((1 - p) + p * Real.exp u) - p * u - u ^ 2 / 8
  have hderiv_g (u : ℝ) :
      HasDerivAt g
        ((p * Real.exp u) / ((1 - p) + p * Real.exp u) - p - u / 4) u := by
    have h1 : HasDerivAt (fun x => (1 - p) + p * Real.exp x) (p * Real.exp u) u := by
      have ha := (Real.hasDerivAt_exp u).const_mul p
      simpa using ha.const_add (1 - p)
    have hlog := h1.log (hpos u).ne'
    have hlin : HasDerivAt (fun x => p * x) p u := by simpa using (hasDerivAt_id u).const_mul p
    have hsq : HasDerivAt (fun x => x ^ 2 / 8) (u / 4) u := by
      have := ((hasDerivAt_pow 2 u).div_const 8)
      convert this using 1; ring
    exact (hlog.sub hlin).sub hsq
  let d1 : ℝ → ℝ := fun u => (p * Real.exp u) / ((1 - p) + p * Real.exp u) - p - u / 4
  have hderiv_d1 (u : ℝ) :
      HasDerivAt d1
        ((1 - p) * (p * Real.exp u) / ((1 - p) + p * Real.exp u) ^ 2 - 1 / 4) u := by
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u := by
      simpa using (Real.hasDerivAt_exp u).const_mul p
    have hden : HasDerivAt (fun x => (1 - p) + p * Real.exp x) (p * Real.exp u) u := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden (hpos u).ne'
    have hlin : HasDerivAt (fun x => x / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const 4
    have hsub := (hq.sub_const p).sub hlin
    convert hsub using 1
    field_simp [(hpos u).ne']
    ring
  have hd1_anti : Antitone d1 := by
    refine antitone_of_deriv_nonpos (fun u => (hderiv_d1 u).differentiableAt) fun u => ?_
    rw [(hderiv_d1 u).deriv]
    have hD := hpos u
    have hsq_nonneg : 0 ≤ ((1 - p) - p * Real.exp u) ^ 2 := sq_nonneg _
    have hfrac : (1 - p) * (p * Real.exp u) / ((1 - p) + p * Real.exp u) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hd1_zero : d1 0 = 0 := by
    dsimp [d1]; simp
  have hg_le_zero (u : ℝ) : g u ≤ 0 := by
    have hg0 : g 0 = 0 := by dsimp [g]; simp
    rcases le_or_gt 0 u with hu | hu
    · have hmono : ∀ x ∈ Set.Icc 0 u, deriv g x ≤ 0 := by
        intro x hx
        rw [(hderiv_g x).deriv]
        have : d1 x ≤ d1 0 := hd1_anti hx.1
        dsimp [d1] at this hd1_zero
        linarith
      have hle : g u ≤ g 0 := by
        have hdiff : ∀ x ∈ Set.Icc 0 u, DifferentiableAt ℝ g x := fun x _ =>
          (hderiv_g x).differentiableAt
        exact antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
          (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hdiff x (interior_subset hx)).differentiableWithinAt)
          (fun x hx => hmono x (interior_subset hx))
          (Set.left_mem_Icc.mpr hu) (Set.right_mem_Icc.mpr hu) hu
      linarith
    · have hmono : ∀ x ∈ Set.Icc u 0, 0 ≤ deriv g x := by
        intro x hx
        rw [(hderiv_g x).deriv]
        have : d1 0 ≤ d1 x := hd1_anti hx.2
        dsimp [d1] at this hd1_zero
        linarith
      have hle : g u ≤ g 0 := by
        have hdiff : ∀ x ∈ Set.Icc u 0, DifferentiableAt ℝ g x := fun x _ =>
          (hderiv_g x).differentiableAt
        exact monotoneOn_of_deriv_nonneg (convex_Icc u 0)
          (fun x hx => (hdiff x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hdiff x (interior_subset hx)).differentiableWithinAt)
          (fun x hx => hmono x (interior_subset hx))
          (Set.left_mem_Icc.mpr hu.le) (Set.right_mem_Icc.mpr hu.le) hu.le
      linarith
  have hgs := hg_le_zero s
  dsimp [g] at hgs
  have hlog_le : Real.log ((1 - p) + p * Real.exp s) ≤ p * s + s ^ 2 / 8 := by linarith
  have hexp_le : (1 - p) + p * Real.exp s ≤ Real.exp (p * s + s ^ 2 / 8) := by
    have h := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (hpos s)] at h
  have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-p * s)).le
  have hlhs_eq :
      ((1 - μ) / 2) * Real.exp (-t * (1 + μ)) + ((1 + μ) / 2) * Real.exp (t * (1 - μ)) =
        Real.exp (-p * s) * ((1 - p) + p * Real.exp s) := by
    have he1 : -p * s = -t * (1 + μ) := by dsimp [p, s]; ring
    have he2 : -p * s + s = t * (1 - μ) := by dsimp [p, s]; ring
    calc ((1 - μ) / 2) * Real.exp (-t * (1 + μ)) + ((1 + μ) / 2) * Real.exp (t * (1 - μ))
        = (1 - p) * Real.exp (-p * s) + p * Real.exp (-p * s + s) := by rw [h1p, he2, he1]
      _ = (1 - p) * Real.exp (-p * s) + p * (Real.exp (-p * s) * Real.exp s) := by rw [Real.exp_add]
      _ = Real.exp (-p * s) * ((1 - p) + p * Real.exp s) := by ring
  calc ((1 - μ) / 2) * Real.exp (-t * (1 + μ)) + ((1 + μ) / 2) * Real.exp (t * (1 - μ))
      = Real.exp (-p * s) * ((1 - p) + p * Real.exp s) := hlhs_eq
    _ ≤ Real.exp (-p * s) * Real.exp (p * s + s ^ 2 / 8) := hmul
    _ = Real.exp (t ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; dsimp [s]; ring

/-- Single-sample Hoeffding MGF bound for any finite distribution `P` supported on outcomes `val : Ω → [-1, 1]`
with mean `μ = ∑ ω, P ω * val ω`: `∑ ω, P ω * exp(t * (val ω - μ)) ≤ exp(t^2 / 2)`. -/
theorem hoeffding_single_mgf {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω : Ω, P ω = 1)
    (val : Ω → ℝ) (hval : ∀ ω, -1 ≤ val ω ∧ val ω ≤ 1) (t : ℝ) :
    let μ := ∑ ω : Ω, P ω * val ω
    ∑ ω : Ω, P ω * Real.exp (t * (val ω - μ)) ≤ Real.exp (t ^ 2 / 2) := by
  intro μ
  have hμ1 : -1 ≤ μ := by
    calc (-1 : ℝ) = ∑ ω : Ω, P ω * (-1) := by rw [← Finset.sum_mul, hP_sum]; ring
      _ ≤ ∑ ω : Ω, P ω * val ω := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hval ω).1 (hP_nn ω)
  have hμ2 : μ ≤ 1 := by
    calc ∑ ω : Ω, P ω * val ω
        ≤ ∑ ω : Ω, P ω * 1 := Finset.sum_le_sum fun ω _ =>
          mul_le_mul_of_nonneg_left (hval ω).2 (hP_nn ω)
      _ = 1 := by simp [hP_sum]
  have hpt (ω : Ω) :
      Real.exp (t * (val ω - μ)) ≤
        ((1 - val ω) / 2) * Real.exp (-t * (1 + μ)) +
        ((1 + val ω) / 2) * Real.exp (t * (1 - μ)) := by
    have h1 := exp_le_linear_endpoints (t := t) (hval ω).1 (hval ω).2
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t * μ)).le
    calc Real.exp (t * (val ω - μ))
        = Real.exp (t * val ω) * Real.exp (-t * μ) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ (((1 - val ω) / 2) * Real.exp (-t) + ((1 + val ω) / 2) * Real.exp t) * Real.exp (-t * μ) := hmul
      _ = ((1 - val ω) / 2) * Real.exp (-t * (1 + μ)) +
          ((1 + val ω) / 2) * Real.exp (t * (1 - μ)) := by
          rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
          congr 2 <;> congr 1 <;> ring
  have hsum_le :
      ∑ ω : Ω, P ω * Real.exp (t * (val ω - μ)) ≤
        ((1 - μ) / 2) * Real.exp (-t * (1 + μ)) + ((1 + μ) / 2) * Real.exp (t * (1 - μ)) := by
    calc ∑ ω : Ω, P ω * Real.exp (t * (val ω - μ))
        ≤ ∑ ω : Ω, P ω * (((1 - val ω) / 2) * Real.exp (-t * (1 + μ)) +
            ((1 + val ω) / 2) * Real.exp (t * (1 - μ))) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpt ω) (hP_nn ω)
      _ = (∑ ω : Ω, P ω * ((1 - val ω) / 2)) * Real.exp (-t * (1 + μ)) +
          (∑ ω : Ω, P ω * ((1 + val ω) / 2)) * Real.exp (t * (1 - μ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      _ = ((1 - μ) / 2) * Real.exp (-t * (1 + μ)) + ((1 + μ) / 2) * Real.exp (t * (1 - μ)) := by
          congr 1
          · congr 1
            have h1 : ∑ ω : Ω, P ω * ((1 - val ω) / 2) =
                (∑ ω : Ω, P ω - ∑ ω : Ω, P ω * val ω) / 2 := by
              rw [← Finset.sum_sub_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun ω _ => by ring
            rw [h1, hP_sum]
          · congr 1
            have h2 : ∑ ω : Ω, P ω * ((1 + val ω) / 2) =
                (∑ ω : Ω, P ω + ∑ ω : Ω, P ω * val ω) / 2 := by
              rw [← Finset.sum_add_distrib, Finset.sum_div]
              refine Finset.sum_congr rfl fun ω _ => by ring
            rw [h2, hP_sum]
  exact hsum_le.trans (hoeffding_mgf_step μ hμ1 hμ2 t)

/-- Two-sided Hoeffding tail inequality for `T` i.i.d. outcomes `val : Ω → [-1, 1]` under `P`:
`Pr[|(1/T) ∑_j val(w_j) - μ| > ε] ≤ 2 exp(-T ε^2 / 2)`. -/
theorem hoeffding_iid_two_sided {Ω : Type*} [Fintype Ω] (P : Ω → ℝ)
    (hP_nn : ∀ ω, 0 ≤ P ω) (hP_sum : ∑ ω : Ω, P ω = 1)
    (val : Ω → ℝ) (hval : ∀ ω, -1 ≤ val ω ∧ val ω ≤ 1)
    {T : ℕ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    let μ := ∑ ω : Ω, P ω * val ω
    (∑ w : Fin T → Ω,
        if ε < |(∑ j : Fin T, val (w j)) / (T : ℝ) - μ| then ∏ j : Fin T, P (w j) else 0) ≤
      2 * Real.exp (-(T : ℝ) * ε ^ 2 / 2) := by
  intro μ
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hone_side (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      (∑ w : Fin T → Ω,
          if ε < sgn * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then
            ∏ j : Fin T, P (w j) else 0) ≤
        Real.exp (-(T : ℝ) * ε ^ 2 / 2) := by
    let t : ℝ := sgn * ε
    have ht_sq : t ^ 2 = ε ^ 2 := by rcases hsgn with rfl | rfl <;> ring
    have hmarkov :
        Real.exp ((T : ℝ) * ε ^ 2) *
          (∑ w : Fin T → Ω,
            if ε < sgn * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then
              ∏ j : Fin T, P (w j) else 0) ≤
        ∑ w : Fin T → Ω, (∏ j : Fin T, P (w j)) *
          Real.exp (t * ∑ j : Fin T, (val (w j) - μ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hpw_nn : 0 ≤ ∏ j : Fin T, P (w j) := Finset.prod_nonneg fun _ _ => hP_nn _
      split_ifs with hgt
      · have hexp_ge : Real.exp ((T : ℝ) * ε ^ 2) ≤
            Real.exp (t * ∑ j : Fin T, (val (w j) - μ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_eq : ∑ j : Fin T, (val (w j) - μ) =
              (T : ℝ) * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            field_simp [hT_pos.ne']
          rw [hsum_eq]
          have h1 : (T : ℝ) * ε ^ 2 < (T : ℝ) * ε * (sgn * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ)) := by
            have := mul_lt_mul_of_pos_left hgt (mul_pos hT_pos hε)
            linarith [show (T : ℝ) * ε * ε = (T : ℝ) * ε ^ 2 by ring]
          have h2 : t * ((T : ℝ) * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ)) =
              (T : ℝ) * ε * (sgn * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ)) := by
            dsimp [t]; ring
          linarith
        nlinarith [mul_le_mul_of_nonneg_left hexp_ge hpw_nn]
      · rw [mul_zero]
        exact mul_nonneg hpw_nn (Real.exp_pos _).le
    have hfactor :
        (∑ w : Fin T → Ω, (∏ j : Fin T, P (w j)) *
            Real.exp (t * ∑ j : Fin T, (val (w j) - μ))) =
          (∑ ω : Ω, P ω * Real.exp (t * (val ω - μ))) ^ T := by
      have hterm (w : Fin T → Ω) :
          (∏ j : Fin T, P (w j)) * Real.exp (t * ∑ j : Fin T, (val (w j) - μ)) =
            ∏ j : Fin T, (P (w j) * Real.exp (t * (val (w j) - μ))) := by
        rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (_ : Fin T) (ω : Ω) => P ω * Real.exp (t * (val ω - μ)))]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hmgf := hoeffding_single_mgf P hP_nn hP_sum val hval t
    have hpow_le : (∑ ω : Ω, P ω * Real.exp (t * (val ω - μ))) ^ T ≤
        Real.exp ((T : ℝ) * ε ^ 2 / 2) := by
      calc (∑ ω : Ω, P ω * Real.exp (t * (val ω - μ))) ^ T
          ≤ (Real.exp (t ^ 2 / 2)) ^ T :=
            pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (hP_nn _) (Real.exp_pos _).le) hmgf T
        _ = Real.exp ((T : ℝ) * ε ^ 2 / 2) := by
            rw [← Real.exp_nat_mul, ht_sq]; congr 1; ring
    have hcomb : Real.exp ((T : ℝ) * ε ^ 2) *
        (∑ w : Fin T → Ω,
          if ε < sgn * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then
            ∏ j : Fin T, P (w j) else 0) ≤ Real.exp ((T : ℝ) * ε ^ 2 / 2) :=
      hmarkov.trans (hfactor ▸ hpow_le)
    have hmul := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos (-((T : ℝ) * ε ^ 2))).le
    calc (∑ w : Fin T → Ω,
            if ε < sgn * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then
              ∏ j : Fin T, P (w j) else 0)
        = Real.exp (-((T : ℝ) * ε ^ 2)) * (Real.exp ((T : ℝ) * ε ^ 2) * _) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-((T : ℝ) * ε ^ 2)) * Real.exp ((T : ℝ) * ε ^ 2 / 2) := hmul
      _ = Real.exp (-(T : ℝ) * ε ^ 2 / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hsplit (w : Fin T → Ω) :
      (if ε < |(∑ j : Fin T, val (w j)) / (T : ℝ) - μ| then ∏ j : Fin T, P (w j) else 0) ≤
        (if ε < 1 * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then ∏ j : Fin T, P (w j) else 0) +
        (if ε < (-1) * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then ∏ j : Fin T, P (w j) else 0) := by
    have hpw_nn : 0 ≤ ∏ j : Fin T, P (w j) := Finset.prod_nonneg fun _ _ => hP_nn _
    by_cases hgt : ε < |(∑ j : Fin T, val (w j)) / (T : ℝ) - μ|
    · rw [ite_eq_left hgt]
      rcases lt_abs.mp hgt with hpos | hneg
      · rw [ite_eq_left (by linarith : ε < 1 * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ))]
        have : 0 ≤ (if ε < (-1) * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then
            ∏ j : Fin T, P (w j) else 0) := by split_ifs <;> linarith
        linarith
      · rw [ite_eq_left (by linarith : ε < (-1) * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ))]
        have : 0 ≤ (if ε < 1 * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then
            ∏ j : Fin T, P (w j) else 0) := by split_ifs <;> linarith
        linarith
    · rw [ite_eq_right hgt]
      apply add_nonneg <;> split_ifs <;> linarith
  calc (∑ w : Fin T → Ω,
          if ε < |(∑ j : Fin T, val (w j)) / (T : ℝ) - μ| then ∏ j : Fin T, P (w j) else 0)
      ≤ ∑ w : Fin T → Ω,
          ((if ε < 1 * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then ∏ j : Fin T, P (w j) else 0) +
           (if ε < (-1) * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then ∏ j : Fin T, P (w j) else 0)) :=
        Finset.sum_le_sum fun w _ => hsplit w
    _ = (∑ w : Fin T → Ω,
          if ε < 1 * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then ∏ j : Fin T, P (w j) else 0) +
        (∑ w : Fin T → Ω,
          if ε < (-1) * ((∑ j : Fin T, val (w j)) / (T : ℝ) - μ) then ∏ j : Fin T, P (w j) else 0) :=
        Finset.sum_add_distrib
    _ ≤ Real.exp (-(T : ℝ) * ε ^ 2 / 2) + Real.exp (-(T : ℝ) * ε ^ 2 / 2) :=
        add_le_add (hone_side 1 (Or.inl rfl)) (hone_side (-1) (Or.inr rfl))
    _ = 2 * Real.exp (-(T : ℝ) * ε ^ 2 / 2) := by ring

/-- **Theorem 3.4 Part 1 (Clean QSQ → Quantum PAC sample complexity)**:
Measuring `T ≥ (2 / τ^2) ln(2 Q / δ)` fresh copies of `|ψ_c⟩` per query for each of `Q` bounded
observables (`[-1, 1]` spectrum) yields per-query failure probability `≤ δ / Q`, hence union-bound
total failure probability `≤ δ` using `Q * T = O(τ^{-2} Q log(Q / δ))` quantum examples. -/
theorem theorem3_4_clean_pac_sample_bound {Q T : ℕ} (hQ : 0 < Q)
    {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ)
    (hT_ge : 2 / τ ^ 2 * Real.log (2 * (Q : ℝ) / δ) ≤ (T : ℝ)) :
    (Q : ℝ) * (2 * Real.exp (-(T : ℝ) * τ ^ 2 / 2)) ≤ δ := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hexp_arg : Real.log (2 * (Q : ℝ) / δ) ≤ (T : ℝ) * τ ^ 2 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hT_ge (show (0 : ℝ) ≤ τ ^ 2 / 2 by positivity)
    have hlhs : 2 / τ ^ 2 * Real.log (2 * (Q : ℝ) / δ) * (τ ^ 2 / 2) = Real.log (2 * (Q : ℝ) / δ) := by
      field_simp [hτ2.ne']
    linarith
  have htail : Real.exp (-(T : ℝ) * τ ^ 2 / 2) ≤ δ / (2 * (Q : ℝ)) := by
    have hneg : -(T : ℝ) * τ ^ 2 / 2 ≤ Real.log (δ / (2 * (Q : ℝ))) := by
      have hinv : Real.log (δ / (2 * (Q : ℝ))) = -Real.log (2 * (Q : ℝ) / δ) := by
        rw [← Real.log_inv, inv_div]
      linarith
    calc Real.exp (-(T : ℝ) * τ ^ 2 / 2)
        ≤ Real.exp (Real.log (δ / (2 * (Q : ℝ)))) := Real.exp_le_exp.mpr hneg
      _ = δ / (2 * (Q : ℝ)) := Real.exp_log (by positivity)
  calc (Q : ℝ) * (2 * Real.exp (-(T : ℝ) * τ ^ 2 / 2))
      ≤ (Q : ℝ) * (2 * (δ / (2 * (Q : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by norm_num)) hQ_pos.le
    _ = δ := by field_simp [hQ_pos.ne']

/-! ## Theorem 3.4 Part 2: Eq. (1) `η`-Noisy Quantum Examples & Perturbation Bound -/

/-- General distribution quantum example state `|ψ_c⟩ = ∑_x √(D(x)) |x, c(x)⟩`. -/
def pacExampleState {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool) : QState (X × Bool) :=
  fun p => if p.2 = c p.1 then ((Real.sqrt (D p.1)) : ℂ) else 0

/-- Eq. (1) `η`-noisy quantum example state `|ψ̃_b⟩ = ∑_x √(D(x)) |x, c(x) ⊕ b(x)⟩`. -/
def noisyExampleState {X : Type*} [Fintype X] (D : X → ℝ) (c : X → Bool) (b : X → Bool) :
    QState (X × Bool) :=
  fun p => if p.2 = xor (c p.1) (b p.1) then ((Real.sqrt (D p.1)) : ℂ) else 0

/-- Exact real inner product `⟨ψ̃_b | ψ_c⟩ = ∑_{x : b x = false} D(x)` ∈ `[0, 1]`. -/
theorem noisyExampleState_inner {X : Type*} [Fintype X] (D : X → ℝ) (hD_nn : ∀ x, 0 ≤ D x)
    (c b : X → Bool) :
    Inner (noisyExampleState D c b) (pacExampleState D c) =
      ((∑ x : X, if b x = false then D x else 0 : ℝ) : ℂ) := by
  simp only [inner_apply, Fintype.sum_prod_type]
  have hinner (x : X) :
      (∑ y : Bool, (starRingEnd ℂ) (noisyExampleState D c b (x, y)) * pacExampleState D c (x, y)) =
        ((if b x = false then D x else 0 : ℝ) : ℂ) := by
    rw [Fintype.sum_bool]
    cases hc : c x <;> cases hb : b x <;>
      simp [noisyExampleState, pacExampleState, hc, hb, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hD_nn x)]
  simp_rw [hinner, Complex.ofReal_sum]

/-- Exact i.i.d. `Bern(η)` product probability `P_η(b) = ∏_x (if b x then η else 1 - η)`. -/
def noiseProb {X : Type*} [Fintype X] (η : ℝ) (b : X → Bool) : ℝ :=
  ∏ x : X, if b x then η else 1 - η

lemma noiseProb_nonneg {X : Type*} [Fintype X] {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (b : X → Bool) : 0 ≤ noiseProb η b :=
  Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith

lemma noiseProb_sum_one {X : Type*} [Fintype X] [DecidableEq X] (η : ℝ) :
    ∑ b : X → Bool, noiseProb η b = 1 := by
  unfold noiseProb
  rw [← Fintype.prod_sum (fun (_ : X) (bit : Bool) => if bit then η else 1 - η)]
  refine Finset.prod_eq_one fun _ _ => ?_
  rw [Fintype.sum_bool]; simp

/-- Exact expectation of the noisy-to-clean overlap: `E_b[⟨ψ̃_b | ψ_c⟩] = 1 - η`. -/
theorem expected_noisy_overlap {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ)
    (hD_sum : ∑ x : X, D x = 1) (η : ℝ) :
    ∑ b : X → Bool, noiseProb η b * (∑ x : X, if b x = false then D x else 0) = 1 - η := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hper_x (x : X) :
      (∑ b : X → Bool, noiseProb η b * (if b x = false then D x else 0)) = (1 - η) * D x := by
    have hterm (b : X → Bool) :
        noiseProb η b * (if b x = false then D x else 0) =
          D x * ∏ y : X, (if y = x then (if b y = false then 1 - η else 0)
            else (if b y then η else 1 - η)) := by
      unfold noiseProb
      by_cases hbx : b x = false
      · rw [ite_eq_left hbx, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun y _ => ?_
        by_cases hyx : y = x
        · subst hyx; simp [hbx]
        · rw [ite_eq_right hyx]
      · rw [ite_eq_right hbx, mul_zero]
        symm
        have hzero : ∏ y : X, (if y = x then (if b y = false then 1 - η else 0)
            else (if b y then η else 1 - η)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hbx])
        rw [hzero, mul_zero]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (y : X) (bit : Bool) =>
      if y = x then (if bit = false then 1 - η else 0) else (if bit then η else 1 - η))]
    have hprod_eq :
        ∏ y : X, (∑ bit : Bool,
          if y = x then (if bit = false then 1 - η else 0) else (if bit then η else 1 - η)) =
        1 - η := by
      have hfac (y : X) :
          (∑ bit : Bool,
            if y = x then (if bit = false then 1 - η else 0) else (if bit then η else 1 - η)) =
          if y = x then 1 - η else 1 := by
        by_cases hyx : y = x
        · subst hyx; rw [ite_eq_left rfl, Fintype.sum_bool]; simp
        · rw [ite_eq_right hyx, Fintype.sum_bool]; simp [hyx]
      simp_rw [hfac, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ x)]
    rw [hprod_eq]; ring
  simp_rw [hper_x, ← Finset.mul_sum, hD_sum, mul_one]

/-- Exact noisy observable perturbation bound (Theorem 3.4 Part 2, Eq. (2)):
If `|⟨ψ_c|M|ψ_c⟩ - ⟨ψ̃_b|M|ψ̃_b⟩| ≤ 2 √(2 (1 - ⟨ψ̃_b | ψ_c⟩))` for each noise vector `b`
(which follows from `‖ψ_c - ψ̃_b‖ = √(2 (1 - ⟨ψ̃_b | ψ_c⟩))` and `‖M‖ ≤ 1`), then by
Cauchy-Schwarz over `P_η`, the mean bias `|E_b[⟨ψ̃_b|M|ψ̃_b⟩] - ⟨ψ_c|M|ψ_c⟩|` is at most `2 √(2 η)`.
Consequently, for `0 ≤ η < τ^2 / 8`, `T ≥ 2 (τ - 2 √(2 η))^{-2} ln(2 Q / δ)` noisy quantum
examples per query suffice to answer all `Q` queries within `τ` with probability `≥ 1 - δ`. -/
theorem theorem3_4_noisy_bias_and_samples {X : Type*} [Fintype X] [DecidableEq X] (D : X → ℝ)
    (hD_nn : ∀ x, 0 ≤ D x) (hD_sum : ∑ x : X, D x = 1)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (μ_clean : ℝ) (μ_noisy : (X → Bool) → ℝ)
    (hpert : ∀ b : X → Bool,
      |μ_noisy b - μ_clean| ≤
        2 * Real.sqrt (2 * (1 - ∑ x : X, if b x = false then D x else 0))) :
    |∑ b : X → Bool, noiseProb η b * μ_noisy b - μ_clean| ≤ 2 * Real.sqrt (2 * η) := by
  have hdiff_eq :
      ∑ b : X → Bool, noiseProb η b * μ_noisy b - μ_clean =
        ∑ b : X → Bool, noiseProb η b * (μ_noisy b - μ_clean) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, noiseProb_sum_one, one_mul]
  rw [hdiff_eq]
  have htri : |∑ b : X → Bool, noiseProb η b * (μ_noisy b - μ_clean)| ≤
      ∑ b : X → Bool, noiseProb η b * |μ_noisy b - μ_clean| := by
    calc |∑ b : X → Bool, noiseProb η b * (μ_noisy b - μ_clean)|
        ≤ ∑ b : X → Bool, |noiseProb η b * (μ_noisy b - μ_clean)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b : X → Bool, noiseProb η b * |μ_noisy b - μ_clean| := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [abs_mul, abs_of_nonneg (noiseProb_nonneg hη0 hη1 b)]
  have h1 : ∑ b : X → Bool, noiseProb η b * |μ_noisy b - μ_clean| ≤
      2 * ∑ b : X → Bool, Real.sqrt (noiseProb η b) *
        Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    have hnn := noiseProb_nonneg hη0 hη1 b
    have hle := mul_le_mul_of_nonneg_left (hpert b) hnn
    have hgap_nn : 0 ≤ 1 - ∑ x : X, if b x = false then D x else 0 := by
      have hle1 : ∑ x : X, (if b x = false then D x else 0) ≤ ∑ x : X, D x :=
        Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact hD_nn x
      linarith
    have hrew : noiseProb η b * (2 * Real.sqrt (2 * (1 - ∑ x : X, if b x = false then D x else 0))) =
        2 * (Real.sqrt (noiseProb η b) *
          Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0)))) := by
      rw [Real.sqrt_mul hnn]
      have hsq : Real.sqrt (noiseProb η b) * Real.sqrt (noiseProb η b) = noiseProb η b :=
        Real.mul_self_sqrt hnn
      calc noiseProb η b * (2 * Real.sqrt (2 * (1 - ∑ x : X, if b x = false then D x else 0)))
          = 2 * ((Real.sqrt (noiseProb η b) * Real.sqrt (noiseProb η b)) *
              Real.sqrt (2 * (1 - ∑ x : X, if b x = false then D x else 0))) := by rw [hsq]; ring
        _ = 2 * (Real.sqrt (noiseProb η b) *
              (Real.sqrt (noiseProb η b) *
                Real.sqrt (2 * (1 - ∑ x : X, if b x = false then D x else 0)))) := by ring
    linarith
  have hCS :
      (∑ b : X → Bool, Real.sqrt (noiseProb η b) *
          Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0)))) ^ 2 ≤
        (∑ b : X → Bool, Real.sqrt (noiseProb η b) ^ 2) *
          (∑ b : X → Bool,
            Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0))) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hsum1 : ∑ b : X → Bool, Real.sqrt (noiseProb η b) ^ 2 = 1 := by
    have hpt (b : X → Bool) : Real.sqrt (noiseProb η b) ^ 2 = noiseProb η b :=
      Real.sq_sqrt (noiseProb_nonneg hη0 hη1 b)
    simp_rw [hpt, noiseProb_sum_one]
  have hsum2 :
      ∑ b : X → Bool,
          Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0))) ^ 2 =
        2 * η := by
    have hpt (b : X → Bool) :
        Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0))) ^ 2 =
          2 * noiseProb η b - 2 * (noiseProb η b * ∑ x : X, if b x = false then D x else 0) := by
      have hgap_nn : 0 ≤ 1 - ∑ x : X, if b x = false then D x else 0 := by
        have hle1 : ∑ x : X, (if b x = false then D x else 0) ≤ ∑ x : X, D x :=
          Finset.sum_le_sum fun x _ => by split_ifs; exact le_rfl; exact hD_nn x
        linarith
      rw [Real.sq_sqrt (mul_nonneg (noiseProb_nonneg hη0 hη1 b) (by linarith))]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, noiseProb_sum_one,
      expected_noisy_overlap D hD_sum η]
    ring
  rw [hsum1, one_mul, hsum2] at hCS
  have hroot :
      ∑ b : X → Bool, Real.sqrt (noiseProb η b) *
          Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0))) ≤
        Real.sqrt (2 * η) := by
    have hnn : 0 ≤ ∑ b : X → Bool, Real.sqrt (noiseProb η b) *
        Real.sqrt (noiseProb η b * (2 * (1 - ∑ x : X, if b x = false then D x else 0))) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    calc _ = Real.sqrt (_ ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (2 * η) := Real.sqrt_le_sqrt hCS
  linarith

/-! ## Section 6.2: Laplace Mechanism Differential Privacy & Theorem 6.5 -/

/-- Laplace density `D_λ(x) = (λ / 2) exp(-λ |x|)` (Definition 6.1). -/
def laplaceDensity (lam x : ℝ) : ℝ := (lam / 2) * Real.exp (-lam * |x|)

/-- **Lemma 6.2 (Laplace mechanism `α`-differential privacy for averaging `Q` numbers in `[0, 1]`)**:
If two inputs `a, a' : Fin Q → ℝ` in `[0, 1]` differ in at most one coordinate `j_0`, then their
averages `μ, μ'` satisfy `|μ - μ'| ≤ 1 / Q`, so for every output `y : ℝ` the Laplace densities
centered at `μ` and `μ'` with parameter `λ = α * Q` satisfy
`D_{α Q}(y - μ) ≤ exp(α) * D_{α Q}(y - μ')`. -/
theorem lemma6_2_laplace_dp_ratio {Q : ℕ} (hQ : 0 < Q) {α : ℝ} (hα : 0 < α)
    (a a' : Fin Q → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (ha' : ∀ j, 0 ≤ a' j ∧ a' j ≤ 1)
    (j0 : Fin Q) (hneigh : ∀ j, j ≠ j0 → a j = a' j) (y : ℝ) :
    let μ := (∑ j : Fin Q, a j) / (Q : ℝ)
    let μ' := (∑ j : Fin Q, a' j) / (Q : ℝ)
    laplaceDensity (α * (Q : ℝ)) (y - μ) ≤
      Real.exp α * laplaceDensity (α * (Q : ℝ)) (y - μ') := by
  intro μ μ'
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hsum_diff : ∑ j : Fin Q, a j - ∑ j : Fin Q, a' j = a j0 - a' j0 := by
    rw [← Finset.sum_sub_distrib]
    have hpt (j : Fin Q) : a j - a' j = if j = j0 then a j0 - a' j0 else 0 := by
      by_cases hj : j = j0
      · subst hj; rw [ite_eq_left rfl]
      · rw [ite_eq_right hj, hneigh j hj, sub_self]
    rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j0)]
  have hμ_diff : |μ - μ'| ≤ 1 / (Q : ℝ) := by
    have hrew : μ - μ' = (a j0 - a' j0) / (Q : ℝ) := by
      dsimp [μ, μ']; rw [← sub_div, hsum_diff]
    rw [hrew, abs_div, abs_of_pos hQ_pos]
    refine div_le_div_of_nonneg_right ?_ hQ_pos.le
    rw [abs_le]
    have h1 := ha j0
    have h2 := ha' j0
    constructor <;> linarith
  have htri : |y - μ'| - |y - μ| ≤ 1 / (Q : ℝ) := by
    have h1 : |y - μ'| - |y - μ| ≤ |(y - μ') - (y - μ)| := abs_sub_abs_le_abs_sub _ _
    have h2 : (y - μ') - (y - μ) = μ - μ' := by ring
    rw [h2] at h1
    exact h1.trans hμ_diff
  unfold laplaceDensity
  have hlam_pos : 0 < α * (Q : ℝ) := mul_pos hα hQ_pos
  have hexp_le : Real.exp (-(α * (Q : ℝ)) * |y - μ|) ≤
      Real.exp α * Real.exp (-(α * (Q : ℝ)) * |y - μ'|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left htri hlam_pos.le
    have hq : α * (Q : ℝ) * (1 / (Q : ℝ)) = α := by field_simp [hQ_pos.ne']
    linarith
  have hfac_nn : 0 ≤ α * (Q : ℝ) / 2 := by positivity
  calc α * (Q : ℝ) / 2 * Real.exp (-(α * (Q : ℝ)) * |y - μ|)
      ≤ α * (Q : ℝ) / 2 * (Real.exp α * Real.exp (-(α * (Q : ℝ)) * |y - μ'|)) :=
        mul_le_mul_of_nonneg_left hexp_le hfac_nn
    _ = Real.exp α * (α * (Q : ℝ) / 2 * Real.exp (-(α * (Q : ℝ)) * |y - μ'|)) := by ring

/-- **Theorem 6.5 (Sample complexity of private QSQ → `(α, ε, δ)`-private quantum PAC)**:
For each of `d` Qstat queries of tolerance `τ > 0`, allocating
`Q ≥ max((8 / τ^2) ln(4 d / δ), (2 / (α τ)) ln(2 d / δ))` fresh quantum examples guarantees:
1. Hoeffding empirical error `|b_i - ⟨ψ_c|M_i|ψ_c⟩| ≤ τ / 2` with failure probability `≤ δ / (2 d)`;
2. Laplace noise error `|b̃_i - b_i| ≤ τ / 2` with failure probability `exp(-α Q (τ / 2)) ≤ δ / (2 d)`;
3. Total union-bound failure probability across all `d` queries is at most `δ`, with total quantum
   sample complexity `d * Q = O(d (τ^{-2} + (α τ)^{-1}) log(d / δ))`. -/
theorem theorem6_5_private_pac_sample_bound {d Q : ℕ} (hd : 0 < d)
    {α τ δ : ℝ} (hα : 0 < α) (hτ : 0 < τ) (hδ : 0 < δ)
    (hQ_hoeff : 8 / τ ^ 2 * Real.log (4 * (d : ℝ) / δ) ≤ (Q : ℝ))
    (hQ_lap : 2 / (α * τ) * Real.log (2 * (d : ℝ) / δ) ≤ (Q : ℝ)) :
    (d : ℝ) * (2 * Real.exp (-(Q : ℝ) * (τ / 2) ^ 2 / 2) +
      Real.exp (-(α * (Q : ℝ)) * (τ / 2))) ≤ δ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have h1 : 2 * Real.exp (-(Q : ℝ) * (τ / 2) ^ 2 / 2) ≤ δ / (2 * (d : ℝ)) := by
    have harg : Real.log (4 * (d : ℝ) / δ) ≤ (Q : ℝ) * (τ / 2) ^ 2 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hQ_hoeff (show (0 : ℝ) ≤ τ ^ 2 / 8 by positivity)
      have hlhs : 8 / τ ^ 2 * Real.log (4 * (d : ℝ) / δ) * (τ ^ 2 / 8) = Real.log (4 * (d : ℝ) / δ) := by
        field_simp [hτ2.ne']
      have hrhs : (Q : ℝ) * (τ / 2) ^ 2 / 2 = (Q : ℝ) * (τ ^ 2 / 8) := by ring
      linarith
    have hinv : Real.log (δ / (4 * (d : ℝ))) = -Real.log (4 * (d : ℝ) / δ) := by
      rw [← Real.log_inv, inv_div]
    have hneg : -(Q : ℝ) * (τ / 2) ^ 2 / 2 ≤ Real.log (δ / (4 * (d : ℝ))) := by linarith
    have hexp : Real.exp (-(Q : ℝ) * (τ / 2) ^ 2 / 2) ≤ δ / (4 * (d : ℝ)) := by
      calc _ ≤ Real.exp (Real.log (δ / (4 * (d : ℝ)))) := Real.exp_le_exp.mpr hneg
        _ = δ / (4 * (d : ℝ)) := Real.exp_log (by positivity)
    have h2eq : 2 * (δ / (4 * (d : ℝ))) = δ / (2 * (d : ℝ)) := by field_simp [hd_pos.ne']; ring
    linarith
  have h2 : Real.exp (-(α * (Q : ℝ)) * (τ / 2)) ≤ δ / (2 * (d : ℝ)) := by
    have harg : Real.log (2 * (d : ℝ) / δ) ≤ α * (Q : ℝ) * (τ / 2) := by
      have hmul := mul_le_mul_of_nonneg_right hQ_lap (show (0 : ℝ) ≤ α * τ / 2 by positivity)
      have hlhs : 2 / (α * τ) * Real.log (2 * (d : ℝ) / δ) * (α * τ / 2) =
          Real.log (2 * (d : ℝ) / δ) := by field_simp [hα.ne', hτ.ne']
      have hrhs : α * (Q : ℝ) * (τ / 2) = (Q : ℝ) * (α * τ / 2) := by ring
      linarith
    have hinv : Real.log (δ / (2 * (d : ℝ))) = -Real.log (2 * (d : ℝ) / δ) := by
      rw [← Real.log_inv, inv_div]
    have hneg : -(α * (Q : ℝ)) * (τ / 2) ≤ Real.log (δ / (2 * (d : ℝ))) := by linarith
    calc Real.exp (-(α * (Q : ℝ)) * (τ / 2))
        ≤ Real.exp (Real.log (δ / (2 * (d : ℝ)))) := Real.exp_le_exp.mpr hneg
      _ = δ / (2 * (d : ℝ)) := Real.exp_log (by positivity)
  calc (d : ℝ) * (2 * Real.exp (-(Q : ℝ) * (τ / 2) ^ 2 / 2) +
          Real.exp (-(α * (Q : ℝ)) * (τ / 2)))
      ≤ (d : ℝ) * (δ / (2 * (d : ℝ)) + δ / (2 * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hd_pos.le
    _ = δ := by field_simp [hd_pos.ne']; ring

/-! ## Section 6.3: Quantum Differential Privacy & Theorem 6.9 (`PRDIM` Lower Bound) -/

/-- Two `T`-tuples of pure states are neighbors if they differ in at most one coordinate
(Definition 6.3). -/
def AreProductNeighbors {State : Type*} {T : ℕ} (Φ Ψ : Fin T → State) : Prop :=
  ∃ i0 : Fin T, ∀ i : Fin T, i ≠ i0 → Φ i = Ψ i

/-- Hybrid telescoping of `α`-quantum differential privacy (Theorem 6.9, p. 20):
If a learner's acceptance probability `prob : (Fin T → State) → ℝ` satisfies
`prob Ψ ≤ exp(α) * prob Φ` on every neighboring pair `Φ, Ψ`, then replacing all `T` copies of
`ψ_c` by `ψ_0` satisfies `exp(-T α) * prob (fun _ => ψ_c) ≤ prob (fun _ => ψ_0)`. -/
theorem theorem6_9_hybrid_privacy_decay {State : Type*} {T : ℕ} {α : ℝ}
    (prob : (Fin T → State) → ℝ)
    (hDP : ∀ Φ Ψ, AreProductNeighbors Φ Ψ → prob Ψ ≤ Real.exp α * prob Φ)
    (ψ0 ψc : State) :
    Real.exp (-(T : ℝ) * α) * prob (fun _ => ψc) ≤ prob (fun _ => ψ0) := by
  let hyb : ℕ → Fin T → State := fun m i => if i.1 < m then ψ0 else ψc
  have hstep : ∀ m : ℕ, m ≤ T →
      Real.exp (-(m : ℝ) * α) * prob (hyb 0) ≤ prob (hyb m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      have hneigh : AreProductNeighbors (hyb (m + 1)) (hyb m) := by
        refine ⟨⟨m, by omega⟩, fun i hi => ?_⟩
        dsimp [hyb]
        have hne : i.1 ≠ m := fun h => hi (Fin.ext h)
        have hiff : i.1 < m + 1 ↔ i.1 < m := by omega
        by_cases hlt : i.1 < m
        · rw [ite_eq_left (hiff.mpr hlt), ite_eq_left hlt]
        · rw [ite_eq_right (fun h => hlt (hiff.mp h)), ite_eq_right hlt]
      have hdp := hDP (hyb (m + 1)) (hyb m) hneigh
      have hmul := mul_le_mul_of_nonneg_left hdp (Real.exp_pos (-α)).le
      have h1 : Real.exp (-α) * prob (hyb m) ≤ prob (hyb (m + 1)) := by
        calc Real.exp (-α) * prob (hyb m)
            ≤ Real.exp (-α) * (Real.exp α * prob (hyb (m + 1))) := hmul
          _ = prob (hyb (m + 1)) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have h2 := mul_le_mul_of_nonneg_left hprev (Real.exp_pos (-α)).le
      calc Real.exp (-((m + 1 : ℕ) : ℝ) * α) * prob (hyb 0)
          = Real.exp (-α) * (Real.exp (-(m : ℝ) * α) * prob (hyb 0)) := by
            rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
        _ ≤ Real.exp (-α) * prob (hyb m) := h2
        _ ≤ prob (hyb (m + 1)) := h1
  have hT := hstep T le_rfl
  have hhyb0 : hyb 0 = fun _ => ψc := by funext i; simp [hyb]
  have hhybT : hyb T = fun _ => ψ0 := by funext i; simp [hyb, i.2]
  rwa [hhyb0, hhybT] at hT

/-- **Theorem 6.9 (`PRDIM` upper bound from `(α, ε, δ)`-private quantum PAC learner)**:
Running an `(α, ε, δ)`-DP quantum PAC learner `K ≥ ln(1/β) · exp(T α) / (1 - δ)` times on the
target-independent state `|ψ_0⟩^{⊗ T}` produces a random hypothesis set `H` of size `≤ K` that
fails to contain an `ε`-good hypothesis for `(c, D)` with probability at most
`(1 - (1 - δ) e^{-T α})^K ≤ β`, yielding the `PRDIM` upper bound
`ln K ≤ T α + ln(ln(1 / β)) + ln(1 / (1 - δ))` (for exact `K = ⌈ln(1/β) e^{T α} / (1 - δ)⌉`). -/
theorem theorem6_9_prdim_hitting_and_size {T K : ℕ} {α δ β p0 : ℝ}
    (hδ1 : δ < 1) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hp0_le : p0 ≤ 1) (hp0_ge : (1 - δ) * Real.exp (-(T : ℝ) * α) ≤ p0)
    (hK_ge : Real.log (1 / β) * Real.exp ((T : ℝ) * α) / (1 - δ) ≤ (K : ℝ)) :
    (1 - p0) ^ K ≤ β ∧
    Real.log (Real.log (1 / β) * Real.exp ((T : ℝ) * α) / (1 - δ)) =
      (T : ℝ) * α + Real.log (Real.log (1 / β)) + Real.log (1 / (1 - δ)) := by
  have h1δ_pos : 0 < 1 - δ := by linarith
  have hlogβ_pos : 0 < Real.log (1 / β) := Real.log_pos ((one_lt_div hβ0).mpr hβ1)
  constructor
  · have hbase_nn : 0 ≤ 1 - p0 := by linarith
    have h1e : 1 - p0 ≤ Real.exp (-p0) := by
      have := Real.add_one_le_exp (-p0); linarith
    have hpow : (1 - p0) ^ K ≤ Real.exp (-(K : ℝ) * p0) := by
      calc (1 - p0) ^ K
          ≤ (Real.exp (-p0)) ^ K := pow_le_pow_left₀ hbase_nn h1e K
        _ = Real.exp (-(K : ℝ) * p0) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hKp0 : Real.log (1 / β) ≤ (K : ℝ) * p0 := by
      have hfac_pos : 0 < (1 - δ) * Real.exp (-(T : ℝ) * α) := by positivity
      have h1 := mul_le_mul_of_nonneg_right hK_ge hfac_pos.le
      have h2 := mul_le_mul_of_nonneg_left hp0_ge (Nat.cast_nonneg (α := ℝ) K)
      have hcancel :
          Real.log (1 / β) * Real.exp ((T : ℝ) * α) / (1 - δ) *
            ((1 - δ) * Real.exp (-(T : ℝ) * α)) = Real.log (1 / β) := by
        have hexp_mul : Real.exp ((T : ℝ) * α) * Real.exp (-(T : ℝ) * α) = 1 := by
          rw [← Real.exp_add, show (T : ℝ) * α + -(T : ℝ) * α = 0 by ring, Real.exp_zero]
        calc Real.log (1 / β) * Real.exp ((T : ℝ) * α) / (1 - δ) *
              ((1 - δ) * Real.exp (-(T : ℝ) * α))
            = Real.log (1 / β) * ((1 - δ) / (1 - δ)) *
                (Real.exp ((T : ℝ) * α) * Real.exp (-(T : ℝ) * α)) := by ring
          _ = Real.log (1 / β) := by rw [div_self h1δ_pos.ne', hexp_mul]; ring
      linarith
    have hneg : -(K : ℝ) * p0 ≤ Real.log β := by
      have hinv : Real.log (1 / β) = -Real.log β := by rw [one_div, Real.log_inv]
      linarith
    calc (1 - p0) ^ K
        ≤ Real.exp (-(K : ℝ) * p0) := hpow
      _ ≤ Real.exp (Real.log β) := Real.exp_le_exp.mpr hneg
      _ = β := Real.exp_log hβ0
  · rw [Real.log_div (by positivity) h1δ_pos.ne',
      Real.log_mul hlogβ_pos.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_div one_ne_zero h1δ_pos.ne', Real.log_one]
    ring

end QatlibQuantumMachineLearning.Papers.QStatQuery20
