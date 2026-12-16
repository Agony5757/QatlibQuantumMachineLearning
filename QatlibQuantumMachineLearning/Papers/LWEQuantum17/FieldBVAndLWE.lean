module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Field Bernstein-Vazirani, Noisy LWE, Candidate Testing, and LWR

Formalizes Section IV (IV.A noiseless Field BV, IV.B Theorem IV.1 & Lemma IV.2), Appendix B
(Theorem B.1 & Theorem IV.3), and Appendix C.3 (Corollary C.2 Learning with Rounding) of
Grilo, Kerenidis, and Zijlstra ("Learning with Errors is easy with quantum samples",
arXiv:1702.08255v2, pp. 4–5 and 7–9).

Also formalizes confirmed erratum `e001` on Theorem IV.1: the printed statement omits a small-noise
condition relative to `q` (and prints `R(ω^{e_a j*}) ≤ cos(2πγ)` instead of `≥` on p. 5). For
prime `q = 3, n = 1, k = 1, v = 3`, `s = 0`, `e = (0, 1, -1)` satisfies `|e_a| ≤ k`, yet
`Field Bernstein-Vazirani` outputs `s` with probability `0 < v / (20 k q^n) = 1 / 20`. Under the
exact regime `8 k ≤ q` (`k ≥ 1`), we prove `P(out = s) ≥ v / (16 k q^n) ≥ v / (20 k q^n)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.LWEQuantum17

open Finset Complex
open Qatlib.Foundations.PureStateMath

/-! ## Roots of unity and `ZMod q` QFT -/

/-- Primitive `q`-th root of unity `ω_q(m) = exp(2 π i m / q)` for `m : ℤ`. -/
def omega (q : ℕ) (m : ℤ) : ℂ :=
  Complex.exp ((2 * Real.pi * (m : ℝ) / (q : ℝ) : ℝ) * Complex.I)

lemma omega_add (q : ℕ) (a b : ℤ) : omega q (a + b) = omega q a * omega q b := by
  unfold omega
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma omega_zero (q : ℕ) : omega q 0 = 1 := by
  unfold omega; simp

lemma omega_periodic (q : ℕ) (hq : 0 < q) (a r : ℤ) : omega q (a + r * (q : ℤ)) = omega q a := by
  have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  rw [omega_add]
  have h1 : omega q (r * (q : ℤ)) = 1 := by
    unfold omega
    have hmul : (2 * Real.pi * ((r * (q : ℤ) : ℤ) : ℝ) / (q : ℝ) : ℝ) = (r : ℝ) * (2 * Real.pi) := by
      push_cast
      field_simp [hq_ne]
    rw [hmul, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_assoc, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, mul_one]

lemma omega_eq_of_modEq {q : ℕ} (hq : 0 < q) {a b : ℤ} (h : (a : ZMod q) = (b : ZMod q)) :
    omega q a = omega q b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  rcases h with ⟨r, hr⟩
  have hb : b = a + r * (q : ℤ) := by linarith
  rw [hb, omega_periodic q hq]

/-- Well-defined `ZMod q` character `charZMod q x = ω_q(x.val)`. -/
def charZMod (q : ℕ) [NeZero q] (x : ZMod q) : ℂ :=
  omega q (x.val : ℤ)

lemma charZMod_intCast {q : ℕ} [NeZero q] (a : ℤ) :
    charZMod q (a : ZMod q) = omega q a := by
  have hq : 0 < q := NeZero.pos q
  unfold charZMod
  apply omega_eq_of_modEq hq
  simp

lemma charZMod_add {q : ℕ} [NeZero q] (x y : ZMod q) :
    charZMod q (x + y) = charZMod q x * charZMod q y := by
  have hq : 0 < q := NeZero.pos q
  unfold charZMod
  rw [← omega_add]
  apply omega_eq_of_modEq hq
  simp

lemma charZMod_zero {q : ℕ} [NeZero q] : charZMod q 0 = 1 := by
  unfold charZMod; simp [omega_zero]

lemma charZMod_re (q : ℕ) (m : ℤ) :
    (omega q m).re = Real.cos (2 * Real.pi * (m : ℝ) / (q : ℝ)) := by
  unfold omega
  rw [Complex.exp_ofReal_mul_I_re]

/-- Character orthogonality over `ZMod q`: `∑_{x : ZMod q} charZMod q (c * x) = q` if `c = 0`,
else `0` (for prime `q`). -/
theorem sum_charZMod_mul {q : ℕ} [Fact (Nat.Prime q)] (c : ZMod q) :
    ∑ x : ZMod q, charZMod q (c * x) = if c = 0 then (q : ℂ) else 0 := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  by_cases hc : c = 0
  · subst hc
    rw [ite_eq_left rfl]
    simp [charZMod_zero]
  · rw [ite_eq_right hc]
    have hshift : ∑ x : ZMod q, charZMod q (c * x) =
        charZMod q c * ∑ x : ZMod q, charZMod q (c * x) := by
      rw [Finset.mul_sum]
      have hterm (x : ZMod q) : charZMod q c * charZMod q (c * x) = charZMod q (c * (x + 1)) := by
        rw [← charZMod_add]; congr 1; ring
      simp_rw [hterm]
      exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod q))
        (fun x : ZMod q => charZMod q (c * x))).symm
    have hne1 : charZMod q c ≠ 1 := by
      intro h1
      unfold charZMod omega at h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have hre : 2 * Real.pi * (c.val : ℝ) / (q : ℝ) = (k : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
          Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
        exact him
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hq_ne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq_pos).ne'
      have hval_eq : (c.val : ℝ) = (k : ℝ) * (q : ℝ) := by
        have hmul_eq : 2 * Real.pi * ((c.val : ℝ) / (q : ℝ)) = 2 * Real.pi * (k : ℝ) := by
          rw [← mul_div_assoc, hre]; ring
        have hdiv_eq : (c.val : ℝ) / (q : ℝ) = (k : ℝ) := mul_left_cancel₀ hpi hmul_eq
        exact (div_eq_iff hq_ne).mp hdiv_eq
      have hlt : c.val < q := c.val_lt
      have hpos : 0 < c.val := Nat.pos_of_ne_zero fun h0 => hc ((ZMod.val_eq_zero c).mp h0)
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        nlinarith [Nat.cast_pos (α := ℝ).mpr hpos, Nat.cast_pos (α := ℝ).mpr hq_pos]
      have hk1 : (1 : ℤ) ≤ k := by
        by_contra hle
        have : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
        linarith
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hltR : (c.val : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hlt
      nlinarith
    have hmul0 : (1 - charZMod q c) * ∑ x : ZMod q, charZMod q (c * x) = 0 := by
      have : (1 - charZMod q c) * ∑ x : ZMod q, charZMod q (c * x) =
          (∑ x : ZMod q, charZMod q (c * x)) - charZMod q c * ∑ x : ZMod q, charZMod q (c * x) := by
        ring
      rw [this, ← hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1.symm)

/-- Dot product `a · b = ∑_i a_i b_i` in `(ZMod q)^n`. -/
def zmodDot {n q : ℕ} (a b : Fin n → ZMod q) : ZMod q :=
  ∑ i : Fin n, a i * b i

/-- Vector character orthogonality over `(ZMod q)^n`:
`∑_{a : (ZMod q)^n} charZMod q (zmodDot a u) = q^n` if `u = 0`, else `0`. -/
theorem sum_charZMod_dot {n q : ℕ} [Fact (Nat.Prime q)] (u : Fin n → ZMod q) :
    ∑ a : Fin n → ZMod q, charZMod q (zmodDot a u) = if u = 0 then ((q : ℂ) ^ n) else 0 := by
  have hprod (a : Fin n → ZMod q) :
      charZMod q (zmodDot a u) = ∏ i : Fin n, charZMod q (u i * a i) := by
    unfold zmodDot
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp [charZMod_zero]
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.prod_cons, charZMod_add, ih, mul_comm (a i) (u i)]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : ZMod q) => charZMod q (u i * x))]
  simp_rw [sum_charZMod_mul]
  by_cases hu : u = 0
  · subst hu
    simp
  · rw [ite_eq_right hu]
    have hex : ∃ i : Fin n, u i ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hu (funext hnone)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-! ## Section IV.A: Noiseless Field Bernstein-Vazirani -/

/-- Noiseless quantum sample state `|ψ⟩ = q^{-n/2} ∑_{a ∈ F_q^n} |a, a · s⟩`. -/
def noiselessLWEState {n q : ℕ} (s : Fin n → ZMod q) : QState ((Fin n → ZMod q) × ZMod q) :=
  fun p => if p.2 = zmodDot p.1 s then ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) else 0

/-- `noiselessLWEState s` is a normalized quantum state for every prime `q`. -/
theorem noiselessLWEState_normalized {n q : ℕ} [Fact (Nat.Prime q)] (s : Fin n → ZMod q) :
    Normalized (noiselessLWEState s) := by
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos) n
  change ∑ p : (Fin n → ZMod q) × ZMod q, ‖noiselessLWEState s p‖ ^ 2 = 1
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin n → ZMod q) :
      ∑ y : ZMod q, ‖noiselessLWEState s (a, y)‖ ^ 2 = ((q : ℝ) ^ n)⁻¹ := by
    have hpt (y : ZMod q) :
        ‖noiselessLWEState s (a, y)‖ ^ 2 = if y = zmodDot a s then ((q : ℝ) ^ n)⁻¹ else 0 := by
      unfold noiselessLWEState
      by_cases hy : y = zmodDot a s
      · rw [ite_eq_left hy, ite_eq_left hy, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          inv_pow, sq_abs, Real.sq_sqrt hqn_pos.le]
      · rw [ite_eq_right hy, ite_eq_right hy, norm_zero, zero_pow two_ne_zero]
    simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (zmodDot a s))]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ hqn_pos.ne'

/-- Action of `QFT^{⊗(n+1)}` over `ZMod q` on a state over `(ZMod q)^n × ZMod q`. -/
def qftAction {n q : ℕ} [NeZero q] (ψ : QState ((Fin n → ZMod q) × ZMod q)) :
    QState ((Fin n → ZMod q) × ZMod q) :=
  fun out =>
    ((Real.sqrt ((q : ℝ) ^ (n + 1)))⁻¹ : ℂ) *
      ∑ p : (Fin n → ZMod q) × ZMod q,
        charZMod q (zmodDot p.1 out.1 + p.2 * out.2) * ψ p

/-- **Section IV.A (Noiseless Field Bernstein-Vazirani)**:
After applying `QFT^{⊗(n+1)}` to the noiseless quantum sample `|ψ⟩`, the exact probability of
measuring `(j, j*)` with `j* ≠ 0` and `j = -j* s` (hence outputting `-(j*)⁻¹ j = s`) is
`(q - 1) / q`. -/
theorem noiseless_fieldBV_success_prob {n q : ℕ} [Fact (Nat.Prime q)] (s : Fin n → ZMod q) :
    (∑ jstar ∈ Finset.univ.filter (fun x : ZMod q => x ≠ 0),
        ‖qftAction (noiselessLWEState s) (fun i => -(jstar * s i), jstar)‖ ^ 2) =
      ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hqn_pos : (0 : ℝ) < (q : ℝ) ^ n := by positivity
  have hterm (jstar : ZMod q) :
      ‖qftAction (noiselessLWEState s) (fun i => -(jstar * s i), jstar)‖ ^ 2 = (q : ℝ)⁻¹ := by
    unfold qftAction
    rw [Fintype.sum_prod_type]
    have hinner (a : Fin n → ZMod q) :
        ∑ y : ZMod q, charZMod q (zmodDot a (fun i => -(jstar * s i)) + y * jstar) *
            noiselessLWEState s (a, y) =
          ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ) := by
      have hpt (y : ZMod q) :
          charZMod q (zmodDot a (fun i => -(jstar * s i)) + y * jstar) *
              noiselessLWEState s (a, y) =
            if y = zmodDot a s then
              charZMod q (zmodDot a (fun i => -(jstar * s i)) + zmodDot a s * jstar) *
                ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)
            else 0 := by
        unfold noiselessLWEState
        by_cases hy : y = zmodDot a s
        · subst hy; simp
        · simp [hy]
      simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ (zmodDot a s))]
      have hzero : zmodDot a (fun i => -(jstar * s i)) + zmodDot a s * jstar = 0 := by
        unfold zmodDot
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun i _ => by ring
      rw [hzero, charZMod_zero, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hamp :
        ((Real.sqrt ((q : ℝ) ^ (n + 1)))⁻¹ : ℂ) *
            ((q ^ n : ℕ) * ((Real.sqrt ((q : ℝ) ^ n))⁻¹ : ℂ)) =
          ((Real.sqrt (q : ℝ))⁻¹ : ℂ) := by
      have hreal : (Real.sqrt ((q : ℝ) ^ (n + 1)))⁻¹ * ((q ^ n : ℕ) * (Real.sqrt ((q : ℝ) ^ n))⁻¹) =
          (Real.sqrt (q : ℝ))⁻¹ := by
        rw [Nat.cast_pow, pow_succ, Real.sqrt_mul hqn_pos.le, mul_inv]
        have hsq : (Real.sqrt ((q : ℝ) ^ n))⁻¹ * (Real.sqrt ((q : ℝ) ^ n))⁻¹ = ((q : ℝ) ^ n)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hqn_pos.le]
        calc (Real.sqrt ((q : ℝ) ^ n))⁻¹ * (Real.sqrt (q : ℝ))⁻¹ *
              ((q : ℝ) ^ n * (Real.sqrt ((q : ℝ) ^ n))⁻¹)
            = (Real.sqrt (q : ℝ))⁻¹ *
                (((Real.sqrt ((q : ℝ) ^ n))⁻¹ * (Real.sqrt ((q : ℝ) ^ n))⁻¹) * (q : ℝ) ^ n) := by ring
          _ = (Real.sqrt (q : ℝ))⁻¹ * (((q : ℝ) ^ n)⁻¹ * (q : ℝ) ^ n) := by rw [hsq]
          _ = (Real.sqrt (q : ℝ))⁻¹ := by rw [inv_mul_cancel₀ hqn_pos.ne', mul_one]
      have hc := congrArg (fun r : ℝ => (r : ℂ)) hreal
      simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast] using hc
    rw [hamp, norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt hqR_pos.le]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun x : ZMod q => x ≠ 0).card = q - 1 := by
    have h1 : Finset.univ.filter (fun x : ZMod q => x ≠ 0) = Finset.univ.erase (0 : ZMod q) := by
      ext x; simp [Finset.mem_erase]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [hcard, div_eq_mul_inv]

/-! ## Section IV.B: Noisy Field BV (Theorem IV.1) and Confirmed Erratum `e001` -/

/-- Noisy subset quantum sample `|ψ⟩ = v^{-1/2} ∑_{a ∈ V} |a, a · s + e_a⟩` (Theorem IV.1). -/
def noisySubsetLWEState {n q : ℕ} (V : Finset (Fin n → ZMod q))
    (s : Fin n → ZMod q) (e : (Fin n → ZMod q) → ℤ) : QState ((Fin n → ZMod q) × ZMod q) :=
  fun p => if p.1 ∈ V ∧ p.2 = zmodDot p.1 s + (e p.1 : ZMod q) then
    ((Real.sqrt (V.card : ℝ))⁻¹ : ℂ) else 0

/-- `noisySubsetLWEState V s e` is a normalized quantum state for every nonempty `V`. -/
theorem noisySubsetLWEState_normalized {n q : ℕ} [Fact (Nat.Prime q)]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty)
    (s : Fin n → ZMod q) (e : (Fin n → ZMod q) → ℤ) :
    Normalized (noisySubsetLWEState V s e) := by
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  change ∑ p : (Fin n → ZMod q) × ZMod q, ‖noisySubsetLWEState V s e p‖ ^ 2 = 1
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin n → ZMod q) :
      ∑ y : ZMod q, ‖noisySubsetLWEState V s e (a, y)‖ ^ 2 =
        if a ∈ V then (V.card : ℝ)⁻¹ else 0 := by
    by_cases haV : a ∈ V
    · rw [ite_eq_left haV]
      have hpt (y : ZMod q) :
          ‖noisySubsetLWEState V s e (a, y)‖ ^ 2 =
            if y = zmodDot a s + (e a : ZMod q) then (V.card : ℝ)⁻¹ else 0 := by
        unfold noisySubsetLWEState
        by_cases hy : y = zmodDot a s + (e a : ZMod q)
        · rw [ite_eq_left ⟨haV, hy⟩, ite_eq_left hy, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            inv_pow, sq_abs, Real.sq_sqrt hV_pos.le]
        · rw [ite_eq_right (fun h => hy h.2), ite_eq_right hy, norm_zero, zero_pow two_ne_zero]
      simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    · rw [ite_eq_right haV]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [noisySubsetLWEState, haV]
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hV_pos.ne'

/-- Exact post-QFT success probability of `Field Bernstein-Vazirani` on `noisySubsetLWEState V s e`:
`P(out = s) = (1 / (q^{n+1} |V|)) ∑_{j* ≠ 0} ‖∑_{a ∈ V} ω^{e_a j*}‖²`. -/
theorem noisy_fieldBV_success_prob_eq {n q : ℕ} [Fact (Nat.Prime q)]
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty)
    (s : Fin n → ZMod q) (e : (Fin n → ZMod q) → ℤ) :
    (∑ jstar ∈ Finset.univ.filter (fun x : ZMod q => x ≠ 0),
        ‖qftAction (noisySubsetLWEState V s e) (fun i => -(jstar * s i), jstar)‖ ^ 2) =
      ((q : ℝ) ^ (n + 1) * (V.card : ℝ))⁻¹ *
        ∑ jstar ∈ Finset.univ.filter (fun x : ZMod q => x ≠ 0),
          ‖∑ a ∈ V, omega q (e a * (jstar.val : ℤ))‖ ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  have hqn1_pos : (0 : ℝ) < (q : ℝ) ^ (n + 1) := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun jstar _ => ?_
  unfold qftAction
  rw [Fintype.sum_prod_type]
  have hinner (a : Fin n → ZMod q) :
      ∑ y : ZMod q, charZMod q (zmodDot a (fun i => -(jstar * s i)) + y * jstar) *
          noisySubsetLWEState V s e (a, y) =
        if a ∈ V then omega q (e a * (jstar.val : ℤ)) * ((Real.sqrt (V.card : ℝ))⁻¹ : ℂ) else 0 := by
    by_cases haV : a ∈ V
    · rw [ite_eq_left haV]
      have hpt (y : ZMod q) :
          charZMod q (zmodDot a (fun i => -(jstar * s i)) + y * jstar) *
              noisySubsetLWEState V s e (a, y) =
            if y = zmodDot a s + (e a : ZMod q) then
              charZMod q (zmodDot a (fun i => -(jstar * s i)) + (zmodDot a s + (e a : ZMod q)) * jstar) *
                ((Real.sqrt (V.card : ℝ))⁻¹ : ℂ)
            else 0 := by
        unfold noisySubsetLWEState
        by_cases hy : y = zmodDot a s + (e a : ZMod q)
        · subst hy; simp [haV]
        · simp [haV, hy]
      simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      congr 1
      have harg : zmodDot a (fun i => -(jstar * s i)) + (zmodDot a s + (e a : ZMod q)) * jstar =
          ((e a * (jstar.val : ℤ) : ℤ) : ZMod q) := by
        have hcancel : zmodDot a (fun i => -(jstar * s i)) + zmodDot a s * jstar = 0 := by
          unfold zmodDot
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun i _ => by ring
        calc zmodDot a (fun i => -(jstar * s i)) + (zmodDot a s + (e a : ZMod q)) * jstar
            = (zmodDot a (fun i => -(jstar * s i)) + zmodDot a s * jstar) + (e a : ZMod q) * jstar := by ring
          _ = (e a : ZMod q) * jstar := by rw [hcancel, zero_add]
          _ = ((e a * (jstar.val : ℤ) : ℤ) : ZMod q) := by push_cast; simp
      rw [harg, charZMod_intCast]
    · rw [ite_eq_right haV]
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [noisySubsetLWEState, haV]
  simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_mul]
  rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, inv_pow, inv_pow, sq_abs, sq_abs,
    Real.sq_sqrt hqn1_pos.le, Real.sq_sqrt hV_pos.le, mul_inv]
  ring

/-- **Confirmed Erratum `e001` (Theorem IV.1 boundary counterexample)**:
Theorem IV.1 omits a lower bound on `q / k` (and prints `R(ω^{e_a j*}) ≤ cos(2πγ)` instead of `≥`).
For prime `q = 3, n = 1, k = 1, V = univ` (`|V| = 3`), `s = 0`, and errors `e = (0, 1, -1)`
(all `|e_a| ≤ 1 = k`), `Field Bernstein-Vazirani` outputs `s` with probability `0`, strictly below
the claimed lower bound `v / (20 k q^n) = 1 / 20`. -/
theorem erratum_e001_theoremIV_1_counterexample :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let s : Fin 1 → ZMod 3 := 0
    let e : (Fin 1 → ZMod 3) → ℤ := fun a =>
      if a 0 = 0 then 0 else if a 0 = 1 then 1 else -1
    (∀ a, |e a| ≤ 1) ∧
    (∑ jstar ∈ Finset.univ.filter (fun x : ZMod 3 => x ≠ 0),
        ‖qftAction (noisySubsetLWEState Finset.univ s e) (fun i => -(jstar * s i), jstar)‖ ^ 2) = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  dsimp only
  constructor
  · intro a
    split_ifs <;> norm_num
  · rw [noisy_fieldBV_success_prob_eq Finset.univ_nonempty]
    suffices h0 : ∀ jstar ∈ Finset.univ.filter (fun x : ZMod 3 => x ≠ 0),
        ∑ a : Fin 1 → ZMod 3, omega 3 ((if a 0 = 0 then (0 : ℤ) else if a 0 = 1 then 1 else -1) *
          (jstar.val : ℤ)) = 0 by
      have hsum0 : ∑ jstar ∈ Finset.univ.filter (fun x : ZMod 3 => x ≠ 0),
          ‖∑ a : Fin 1 → ZMod 3, omega 3 ((if a 0 = 0 then (0 : ℤ) else if a 0 = 1 then 1 else -1) *
            (jstar.val : ℤ))‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by rw [h0 j hj, norm_zero, zero_pow two_ne_zero]
      rw [hsum0, mul_zero]
    intro jstar hj
    have hj_ne : jstar ≠ 0 := (Finset.mem_filter.mp hj).2
    have hbij :
        (∑ a : Fin 1 → ZMod 3,
            omega 3 ((if a 0 = 0 then (0 : ℤ) else if a 0 = 1 then 1 else -1) * (jstar.val : ℤ))) =
          ∑ x : ZMod 3, charZMod 3 (jstar * x) := by
      let ev : (Fin 1 → ZMod 3) ≃ ZMod 3 := Equiv.funUnique (Fin 1) (ZMod 3)
      refine Fintype.sum_equiv ev _ _ fun a => ?_
      have heq : (((if a 0 = 0 then (0 : ℤ) else if a 0 = 1 then 1 else -1) * (jstar.val : ℤ) : ℤ) : ZMod 3) =
          jstar * a 0 := by
        have hx : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = 2 := by
          have := (a 0).val_lt
          have hval : a 0 = ((a 0).val : ZMod 3) := by simp
          rcases (show (a 0).val = 0 ∨ (a 0).val = 1 ∨ (a 0).val = 2 by omega) with h | h | h
          · left; rw [hval, h]; rfl
          · right; left; rw [hval, h]; rfl
          · right; right; rw [hval, h]; rfl
        rcases hx with h | h | h
        · rw [h]; simp
        · rw [h]; simp
        · rw [h]
          have h20 : (2 : ZMod 3) ≠ 0 := by decide +revert
          have h21 : (2 : ZMod 3) ≠ 1 := by decide +revert
          rw [ite_eq_right h20, ite_eq_right h21]
          push_cast; simp
          have hneg : (-1 : ZMod 3) = 2 := by decide +revert
          calc -jstar = jstar * (-1 : ZMod 3) := by ring
            _ = jstar * 2 := by rw [hneg]
      rw [← charZMod_intCast, heq]; rfl
    rw [hbij, sum_charZMod_mul, ite_eq_right hj_ne]

/-- **Repaired Theorem IV.1 (Noisy Field Bernstein-Vazirani success lower bound)**:
For prime `q`, `k ≥ 1` with `8 * k ≤ q`, nonempty subset `V ⊆ (ZMod q)^n` of size `v = |V|`,
and bounded noise `|e_a| ≤ k` for all `a ∈ V`, `Field Bernstein-Vazirani` outputs `s` with
probability at least `v / (16 k q^n) ≥ v / (20 k q^n)`. -/
theorem theoremIV_1_noisy_fieldBV_lower_bound {n q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 0 < k) (hqk : 8 * k ≤ q)
    {V : Finset (Fin n → ZMod q)} (hV : V.Nonempty)
    (s : Fin n → ZMod q) (e : (Fin n → ZMod q) → ℤ)
    (he : ∀ a ∈ V, |e a| ≤ (k : ℤ)) :
    (V.card : ℝ) / (20 * (k : ℝ) * (q : ℝ) ^ n) ≤
      ∑ jstar ∈ Finset.univ.filter (fun x : ZMod q => x ≠ 0),
        ‖qftAction (noisySubsetLWEState V s e) (fun i => -(jstar * s i), jstar)‖ ^ 2 := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hVR : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hV.card_pos
  rw [noisy_fieldBV_success_prob_eq hV]
  -- Choose m = q / (8 * k) ≥ 1; consider symmetric good set G = {jstar : 1 ≤ jstar.val ≤ m ∨ q - m ≤ jstar.val}
  let m : ℕ := q / (8 * k)
  have hm_pos : 1 ≤ m := Nat.div_pos hqk (by omega)
  have h8km : 8 * k * m ≤ q := Nat.mul_div_le q (8 * k)
  have h2m_lt_q : 2 * m < q := by nlinarith
  let Gpos : Finset (ZMod q) := Finset.univ.filter fun j : ZMod q => 1 ≤ j.val ∧ j.val ≤ m
  let Gneg : Finset (ZMod q) := Finset.univ.filter fun j : ZMod q => q - m ≤ j.val
  have hdisj : Disjoint Gpos Gneg := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hsub : Gpos ∪ Gneg ⊆ Finset.univ.filter (fun x : ZMod q => x ≠ 0) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 => ?_⟩
    subst h0
    rcases Finset.mem_union.mp hj with h1 | h2
    · have := (Finset.mem_filter.mp h1).2.1; simp at this
    · have := (Finset.mem_filter.mp h2).2; simp at this; omega
  -- On every j ∈ Gpos ∪ Gneg and a ∈ V, Re(ω^{e_a j}) ≥ cos(π/4) = √2 / 2
  have hre_ge (j : ZMod q) (hj : j ∈ Gpos ∪ Gneg) (a : Fin n → ZMod q) (ha : a ∈ V) :
      Real.cos (Real.pi / 4) ≤ (omega q (e a * (j.val : ℤ))).re := by
    have hea : |(e a : ℝ)| ≤ (k : ℝ) := by exact_mod_cast he a ha
    have hkm : (k : ℝ) * (m : ℝ) ≤ (q : ℝ) / 8 := by
      have : (8 : ℝ) * (k : ℝ) * (m : ℝ) ≤ (q : ℝ) := by exact_mod_cast h8km
      linarith
    rcases Finset.mem_union.mp hj with h1 | h2
    · have hj_le : (j.val : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp h1).2.2
      rw [charZMod_re]
      have hangle : |2 * Real.pi * ((e a * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ)| ≤ Real.pi / 4 := by
        rw [Int.cast_mul, Int.cast_natCast, abs_div, abs_of_pos hqR, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.val), div_le_iff₀ hqR]
        have hprod : |(e a : ℝ)| * (j.val : ℝ) ≤ (k : ℝ) * (m : ℝ) :=
          mul_le_mul hea hj_le (Nat.cast_nonneg _) hkR.le
        nlinarith [Real.pi_pos]
      rw [← Real.cos_abs (2 * Real.pi * ((e a * (j.val : ℤ) : ℤ) : ℝ) / (q : ℝ))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle
    · have hj_ge : q - m ≤ j.val := (Finset.mem_filter.mp h2).2
      have hshift : omega q (e a * (j.val : ℤ)) = omega q (e a * ((j.val : ℤ) - (q : ℤ))) := by
        have hrew : e a * (j.val : ℤ) = e a * ((j.val : ℤ) - (q : ℤ)) + e a * (q : ℤ) := by ring
        rw [hrew, omega_periodic q hq_pos]
      rw [hshift, charZMod_re]
      have hdiff_le : |(j.val : ℝ) - (q : ℝ)| ≤ (m : ℝ) := by
        have hlt : j.val < q := j.val_lt
        have h1 : (q : ℝ) - (m : ℝ) ≤ (j.val : ℝ) := by
          have : ((q - m : ℕ) : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr hj_ge
          rwa [Nat.cast_sub (by omega)] at this
        have h2 : (j.val : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hlt.le
        rw [abs_le]; constructor <;> linarith
      have hangle : |2 * Real.pi * ((e a * ((j.val : ℤ) - (q : ℤ)) : ℤ) : ℝ) / (q : ℝ)| ≤ Real.pi / 4 := by
        push_cast
        rw [abs_div, abs_of_pos hqR, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, div_le_iff₀ hqR]
        have hprod : |(e a : ℝ)| * |(j.val : ℝ) - (q : ℝ)| ≤ (k : ℝ) * (m : ℝ) :=
          mul_le_mul hea hdiff_le (abs_nonneg _) hkR.le
        nlinarith [Real.pi_pos]
      rw [← Real.cos_abs (2 * Real.pi * ((e a * ((j.val : ℤ) - (q : ℤ)) : ℤ) : ℝ) / (q : ℝ))]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle
  -- Bound norm squared for each j ∈ Gpos ∪ Gneg: ‖∑ ω‖² ≥ (Re ∑ ω)² ≥ (v cos(π/4))² = v² / 2
  have hnorm_ge (j : ZMod q) (hj : j ∈ Gpos ∪ Gneg) :
      (V.card : ℝ) ^ 2 / 2 ≤ ‖∑ a ∈ V, omega q (e a * (j.val : ℤ))‖ ^ 2 := by
    have hre_sum : (V.card : ℝ) * Real.cos (Real.pi / 4) ≤
        (∑ a ∈ V, omega q (e a * (j.val : ℤ))).re := by
      rw [Complex.re_sum]
      calc (V.card : ℝ) * Real.cos (Real.pi / 4)
          = ∑ _a ∈ V, Real.cos (Real.pi / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ V, (omega q (e a * (j.val : ℤ))).re := Finset.sum_le_sum fun a ha => hre_ge j hj a ha
    have hcos_pos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have hle_norm : (V.card : ℝ) * Real.cos (Real.pi / 4) ≤
        ‖∑ a ∈ V, omega q (e a * (j.val : ℤ))‖ :=
      hre_sum.trans (Complex.re_le_norm _)
    have hsq := pow_le_pow_left₀ (mul_nonneg hVR.le hcos_pos.le) hle_norm 2
    rw [mul_pow, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
    linarith
  -- Cardinalities: |Gpos| = m and |Gneg| = m, so |Gpos ∪ Gneg| = 2m
  have hGpos_card : Gpos.card = m := by
    rw [← Finset.card_range m]
    refine Finset.card_bij (fun (j : ZMod q) _ => j.val - 1) ?_ ?_ ?_
    · intro j hj
      have := (Finset.mem_filter.mp hj).2
      exact Finset.mem_range.mpr (by omega)
    · intro j1 h1 j2 h2 heq
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      exact ZMod.val_injective q (by omega)
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      refine ⟨((r + 1 : ℕ) : ZMod q), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · rw [ZMod.val_natCast_of_lt (by omega)]; omega
  have hGneg_card : Gneg.card = m := by
    rw [← Finset.card_range m]
    refine Finset.card_bij (fun (j : ZMod q) _ => j.val - (q - m)) ?_ ?_ ?_
    · intro j hj
      have a1 := (Finset.mem_filter.mp hj).2
      have a2 := j.val_lt
      exact Finset.mem_range.mpr (by omega)
    · intro j1 h1 j2 h2 heq
      have a1 := (Finset.mem_filter.mp h1).2
      have a2 := (Finset.mem_filter.mp h2).2
      exact ZMod.val_injective q (by omega)
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      refine ⟨(((q - m) + r : ℕ) : ZMod q), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · rw [ZMod.val_natCast_of_lt (by omega)]; omega
  have hG_card : (Gpos ∪ Gneg).card = 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj, hGpos_card, hGneg_card]; omega
  -- m = q / (8k) ≥ q / (16k) since q / (8k) ≥ 1 implies q < 8k (m + 1) ≤ 16k m
  have hm_ge : (q : ℝ) / (16 * (k : ℝ)) ≤ (m : ℝ) := by
    have hlt : q < 8 * k * (m + 1) := by
      have hdiv : 8 * k * m + q % (8 * k) = q := Nat.div_add_mod q (8 * k)
      have hmod : q % (8 * k) < 8 * k := Nat.mod_lt q (show 0 < 8 * k by omega)
      nlinarith
    have hle : q ≤ 16 * k * m := by nlinarith
    have hleR : (q : ℝ) ≤ 16 * (k : ℝ) * (m : ℝ) := by exact_mod_cast hle
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsum_ge :
      (2 * (m : ℝ)) * ((V.card : ℝ) ^ 2 / 2) ≤
        ∑ jstar ∈ Finset.univ.filter (fun x : ZMod q => x ≠ 0),
          ‖∑ a ∈ V, omega q (e a * (jstar.val : ℤ))‖ ^ 2 := by
    calc (2 * (m : ℝ)) * ((V.card : ℝ) ^ 2 / 2)
        = ((Gpos ∪ Gneg).card : ℝ) * ((V.card : ℝ) ^ 2 / 2) := by rw [hG_card]; push_cast; rfl
      _ = ∑ _j ∈ Gpos ∪ Gneg, ((V.card : ℝ) ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Gpos ∪ Gneg, ‖∑ a ∈ V, omega q (e a * (j.val : ℤ))‖ ^ 2 :=
          Finset.sum_le_sum fun j hj => hnorm_ge j hj
      _ ≤ ∑ jstar ∈ Finset.univ.filter (fun x : ZMod q => x ≠ 0),
            ‖∑ a ∈ V, omega q (e a * (jstar.val : ℤ))‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have h16 : (V.card : ℝ) / (16 * (k : ℝ) * (q : ℝ) ^ n) ≤
      ((q : ℝ) ^ (n + 1) * (V.card : ℝ))⁻¹ * ((2 * (m : ℝ)) * ((V.card : ℝ) ^ 2 / 2)) := by
    have hsimp : ((q : ℝ) ^ (n + 1) * (V.card : ℝ))⁻¹ * ((2 * (m : ℝ)) * ((V.card : ℝ) ^ 2 / 2)) =
        (m : ℝ) * (V.card : ℝ) / (q : ℝ) ^ (n + 1) := by
      field_simp [hqR.ne', hVR.ne']
    rw [hsimp, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    have hq_le : (q : ℝ) ≤ 16 * (k : ℝ) * (m : ℝ) := by
      have h := (div_le_iff₀ (show (0 : ℝ) < 16 * (k : ℝ) by positivity)).mp hm_ge
      linarith
    have h1 := mul_le_mul_of_nonneg_right hq_le (mul_nonneg hVR.le (pow_pos hqR n).le)
    linarith
  have h20 : (V.card : ℝ) / (20 * (k : ℝ) * (q : ℝ) ^ n) ≤
      (V.card : ℝ) / (16 * (k : ℝ) * (q : ℝ) ^ n) :=
    div_le_div_of_nonneg_left hVR.le (by positivity) (by nlinarith [pow_pos hqR n])
  have hfinal := mul_le_mul_of_nonneg_left hsum_ge
    (show (0 : ℝ) ≤ ((q : ℝ) ^ (n + 1) * (V.card : ℝ))⁻¹ by positivity)
  linarith

/-! ## Section IV.B: Lemma IV.2 (Candidate Testing) and Appendix B (Theorems B.1 & IV.3) -/

/-- Centered-interval membership test in `ZMod q`: `x ∈ [-k, k] (mod q)` iff `x` equals the cast
of some integer `r ∈ [-k, k]`. -/
def inSmallInterval (q k : ℕ) (x : ZMod q) : Prop :=
  ∃ r : ℤ, |r| ≤ (k : ℤ) ∧ (r : ZMod q) = x

/-- **Lemma IV.2 Part 1 (Completeness)**:
When `s̃ = s` and `|e| ≤ k`, `Test Candidate(s̃, M)` accepts every sample (`inSmallInterval q k`). -/
theorem lemmaIV_2_completeness {n q k : ℕ} (s a : Fin n → ZMod q) (e : ℤ) (he : |e| ≤ (k : ℤ)) :
    inSmallInterval q k (zmodDot a s + (e : ZMod q) - zmodDot a s) :=
  ⟨e, he, by ring⟩

/-- **Lemma IV.2 Part 2 (Soundness on prime `q`)**:
For `s̃ ≠ s` and any fixed noise value `e : ZMod q`, the number of `a ∈ (ZMod q)^n` such that
`a · (s - s̃) + e` lies in `[-k, k] (mod q)` is at most `(2 k + 1) * q^{n-1}`.
Hence for `M` independent uniform samples, the false-acceptance probability is at most
`((2 k + 1) / q)^M`. -/
theorem lemmaIV_2_soundness_count {n q k : ℕ} [Fact (Nat.Prime q)]
    {s stilde : Fin n → ZMod q} (hne : stilde ≠ s) (e : ZMod q) :
    ((Finset.univ.filter fun a : Fin n → ZMod q =>
        ∃ r ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (r : ZMod q) = zmodDot a s + e - zmodDot a stilde).card : ℝ) /
      ((q : ℝ) ^ n) ≤ (2 * (k : ℝ) + 1) / (q : ℝ) := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hex : ∃ i0 : Fin n, s i0 - stilde i0 ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hne
    funext i
    have := hnone i
    exact (sub_eq_zero.mp this).symm
  rcases hex with ⟨i0, hi0⟩
  have hdiff_eq (a : Fin n → ZMod q) :
      zmodDot a s + e - zmodDot a stilde = zmodDot a (fun i => s i - stilde i) + e := by
    unfold zmodDot
    have : ∑ i : Fin n, a i * s i - ∑ i : Fin n, a i * stilde i =
        ∑ i : Fin n, a i * (s i - stilde i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linear_combination this
  -- For each fixed r ∈ [-k, k], the linear equation zmodDot a (s - stilde) + e = r has exact size q^{n-1}
  have hfiber (r : ℤ) :
      (Finset.univ.filter fun a : Fin n → ZMod q =>
        (r : ZMod q) = zmodDot a s + e - zmodDot a stilde).card = q ^ (n - 1) := by
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i0)
    let others := {i : Fin n // i ≠ i0}
    have hcard_others : Fintype.card (others → ZMod q) = q ^ (n - 1) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
        Fintype.card_unique]
    rw [← hcard_others]
    refine Finset.card_bij (fun (a : Fin n → ZMod q) _ (j : others) => a j.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a1 h1 a2 h2 heq
      have he1 := (Finset.mem_filter.mp h1).2
      have he2 := (Finset.mem_filter.mp h2).2
      rw [hdiff_eq] at he1 he2
      have hrest : ∑ i ∈ Finset.univ.erase i0, a1 i * (s i - stilde i) =
          ∑ i ∈ Finset.univ.erase i0, a2 i * (s i - stilde i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne_i : i ≠ i0 := (Finset.mem_erase.mp hi).1
        rw [congrFun heq ⟨i, hne_i⟩]
      have hs1 := Finset.add_sum_erase Finset.univ (fun i => a1 i * (s i - stilde i)) (Finset.mem_univ i0)
      have hs2 := Finset.add_sum_erase Finset.univ (fun i => a2 i * (s i - stilde i)) (Finset.mem_univ i0)
      have hterm_eq : a1 i0 * (s i0 - stilde i0) = a2 i0 * (s i0 - stilde i0) := by
        unfold zmodDot at he1 he2
        rw [← hs1] at he1
        rw [← hs2] at he2
        rw [hrest] at he1
        have : a1 i0 * (s i0 - stilde i0) + ∑ x ∈ Finset.univ.erase i0, a2 x * (s x - stilde x) + e =
            a2 i0 * (s i0 - stilde i0) + ∑ x ∈ Finset.univ.erase i0, a2 x * (s x - stilde x) + e :=
          he1.symm.trans he2
        exact add_right_cancel (add_right_cancel this)
      have hi0_eq : a1 i0 = a2 i0 := mul_right_cancel₀ hi0 hterm_eq
      funext i
      by_cases hi : i = i0
      · subst hi; exact hi0_eq
      · exact congrFun heq ⟨i, hi⟩
    · intro b _
      let restSum : ZMod q :=
        ∑ i ∈ Finset.univ.erase i0,
          (if h : i = i0 then 0 else b ⟨i, h⟩) * (s i - stilde i)
      let val0 : ZMod q := ((r : ZMod q) - e - restSum) * (s i0 - stilde i0)⁻¹
      let a : Fin n → ZMod q := fun i => if h : i = i0 then val0 else b ⟨i, h⟩
      refine ⟨a, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
        rw [hdiff_eq]
        unfold zmodDot
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
        have ha0 : a i0 = val0 := by simp [a]
        have hsum_eq : ∑ x ∈ Finset.univ.erase i0, a x * (s x - stilde x) = restSum := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne_x : x ≠ i0 := (Finset.mem_erase.mp hx).1
          simp [a, hne_x]
        rw [ha0, hsum_eq]
        dsimp only [val0]
        rw [mul_assoc, inv_mul_cancel₀ hi0, mul_one]
        ring
      · funext ⟨i, hi⟩; simp [a, hi]
  have hcov :
      (Finset.univ.filter fun a : Fin n → ZMod q =>
          ∃ r ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (r : ZMod q) = zmodDot a s + e - zmodDot a stilde) ⊆
        (Finset.Icc (-(k : ℤ)) (k : ℤ)).biUnion fun r =>
          Finset.univ.filter fun a : Fin n → ZMod q =>
            (r : ZMod q) = zmodDot a s + e - zmodDot a stilde := by
    intro a ha
    rcases (Finset.mem_filter.mp ha).2 with ⟨r, hr, heq⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ a, heq⟩⟩
  have hcard_le :
      (Finset.univ.filter fun a : Fin n → ZMod q =>
          ∃ r ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (r : ZMod q) = zmodDot a s + e - zmodDot a stilde).card ≤
        (2 * k + 1) * q ^ (n - 1) := by
    have h1 := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    simp_rw [hfiber, Finset.sum_const, smul_eq_mul] at h1
    have hIcc : (Finset.Icc (-(k : ℤ)) (k : ℤ)).card = 2 * k + 1 := by
      rw [Int.card_Icc]; omega
    rwa [hIcc] at h1
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i0)
  have hqn_split : (q : ℝ) ^ n = (q : ℝ) ^ (n - 1) * (q : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  have hleR : ((Finset.univ.filter fun a : Fin n → ZMod q =>
        ∃ r ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), (r : ZMod q) = zmodDot a s + e - zmodDot a stilde).card : ℝ) ≤
      (2 * (k : ℝ) + 1) * (q : ℝ) ^ (n - 1) := by exact_mod_cast hcard_le
  rw [hqn_split, div_le_div_iff₀ (by positivity) hqR]
  nlinarith

/-- **Theorem B.1 & Theorem IV.3 (End-to-end LWE Algorithm failure and sample complexity)**:
For `L` repetitions of Field BV (`p_succ ≥ v / (20 k q^n)`) paired with `Test Candidate(·, M)`
(false-accept probability `≤ ((2 k + 1) / q)^M ≤ (3 k / q)^M` for `k ≥ 1`), the total failure
probability is at most `(1 - v / (20 k q^n))^L + L (3 k / q)^M`.
When `v = q^n`, `L ≥ 20 k ln(2 / η)`, and `L (3 k / q)^M ≤ η / 2`, the failure probability is at
most `η` using `L * (M + 1)` quantum samples. -/
theorem theoremB_1_and_IV_3_lwe_bound {k L M : ℕ} (hk : 1 ≤ k) {q η : ℝ}
    (hq : 0 < q) (hη : 0 < η)
    (hL : 20 * (k : ℝ) * Real.log (2 / η) ≤ (L : ℝ))
    (hM : (L : ℝ) * (3 * (k : ℝ) / q) ^ M ≤ η / 2) :
    (1 - 1 / (20 * (k : ℝ))) ^ L + (L : ℝ) * ((2 * (k : ℝ) + 1) / q) ^ M ≤ η := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have h2k : (2 * (k : ℝ) + 1) / q ≤ 3 * (k : ℝ) / q :=
    div_le_div_of_nonneg_right (by linarith) hq.le
  have hfalse : (L : ℝ) * ((2 * (k : ℝ) + 1) / q) ^ M ≤ η / 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) h2k M
    have hmul := mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) L)
    exact hmul.trans hM
  have hbase_nn : 0 ≤ 1 - 1 / (20 * (k : ℝ)) := by
    have : 1 / (20 * (k : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have h1e : 1 - 1 / (20 * (k : ℝ)) ≤ Real.exp (-(1 / (20 * (k : ℝ)))) := by
    have := Real.add_one_le_exp (-(1 / (20 * (k : ℝ)))); linarith
  have hmiss : (1 - 1 / (20 * (k : ℝ))) ^ L ≤ η / 2 := by
    have hpow : (1 - 1 / (20 * (k : ℝ))) ^ L ≤ Real.exp (-((L : ℝ) / (20 * (k : ℝ)))) := by
      calc (1 - 1 / (20 * (k : ℝ))) ^ L
          ≤ (Real.exp (-(1 / (20 * (k : ℝ))))) ^ L := pow_le_pow_left₀ hbase_nn h1e L
        _ = Real.exp (-((L : ℝ) / (20 * (k : ℝ)))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : Real.log (2 / η) ≤ (L : ℝ) / (20 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hneg : -((L : ℝ) / (20 * (k : ℝ))) ≤ Real.log (η / 2) := by
      have hinv : Real.log (η / 2) = -Real.log (2 / η) := by rw [← Real.log_inv, inv_div]
      linarith
    calc (1 - 1 / (20 * (k : ℝ))) ^ L
        ≤ Real.exp (-((L : ℝ) / (20 * (k : ℝ)))) := hpow
      _ ≤ Real.exp (Real.log (η / 2)) := Real.exp_le_exp.mpr hneg
      _ = η / 2 := Real.exp_log (by positivity)
  linarith

/-! ## Appendix C.3: Corollary C.2 (Learning with Rounding, LWR) -/

/-- **Corollary C.2 (LWR reduction to Theorem IV.1)**:
When rounding error satisfies `|e_a| ≤ k` with `k ≥ 1` and `8 * k ≤ q` (e.g., `k = ⌈q / (2 p)⌉`
for LWR modulus `p ≥ 5` with `q ≥ 8 k`), running `Field Bernstein-Vazirani` on the rescaled LWR
superposition over `V = univ` recovers `s` with probability at least `1 / (20 k) = Ω(p / q)`. -/
theorem corollaryC_2_lwr_reduction {n q k : ℕ} [Fact (Nat.Prime q)]
    (hk : 0 < k) (hqk : 8 * k ≤ q)
    (s : Fin n → ZMod q) (e : (Fin n → ZMod q) → ℤ)
    (he : ∀ a, |e a| ≤ (k : ℤ)) :
    1 / (20 * (k : ℝ)) ≤
      ∑ jstar ∈ Finset.univ.filter (fun x : ZMod q => x ≠ 0),
        ‖qftAction (noisySubsetLWEState Finset.univ s e) (fun i => -(jstar * s i), jstar)‖ ^ 2 := by
  have h := theoremIV_1_noisy_fieldBV_lower_bound hk hqk Finset.univ_nonempty s e (fun a _ => he a)
  have hcard : (Finset.univ : Finset (Fin n → ZMod q)).card = q ^ n := by
    simp [Fintype.card_pi, ZMod.card]
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime q).pos
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [hcard, Nat.cast_pow] at h
  have hsimp : (q : ℝ) ^ n / (20 * (k : ℝ) * (q : ℝ) ^ n) = 1 / (20 * (k : ℝ)) := by
    field_simp [hkR.ne', (pow_pos hqR n).ne']
  rwa [hsimp] at h

end QatlibQuantumMachineLearning.Papers.LWEQuantum17
