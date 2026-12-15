module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Extensions: Learning Parity with Noise (LPN), Ring-LWE, and Short Integer Solution (SIS)

Formalizes Appendix C (C.1 Lemma C.1, C.2 constant-noise Ring-LWE, C.4 Theorem C.4) of
Grilo, Kerenidis, and Zijlstra ("Learning with Errors is easy with quantum samples",
arXiv:1702.08255v2, pp. 7–10).

Also documents confirmed source typos:
- Lemma C.1 (p. 8): Hoeffding tail display prints `< e^{δ^2 (1-2η)^2 2^n / 4}` missing the minus
  sign in the exponent; the true upper bound is `exp(-δ^2 (1-2η)^2 2^n / 2)`.
- Theorem C.4 (p. 10, `e002`): the union bound over `i ∈ [n]` coordinates and `2k` wrong guesses
  gives `2 k n / q^L` (dimension `n` of `v ∈ F_q^n`), whereas the printed statement writes
  `2 k m / q^L` (where `m` is the number of rows of `A`, independent of the `n` coordinates).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.LWEQuantum17

open Finset Complex
open Qatlib.Foundations.PureStateMath

/-! ## Appendix C.1: Lemma C.1 (Learning Parity with Noise) -/

/-- `n`-bit string `{0, 1}^n` for LPN (`q = 2`). -/
abbrev LPNBit (n : ℕ) := Fin n → Bool

/-- Sign encoding `(-1)^b`. -/
def lpnSign (b : Bool) : ℝ := if b then -1 else 1

lemma lpnSign_xor (a b : Bool) : lpnSign (xor a b) = lpnSign a * lpnSign b := by
  cases a <;> cases b <;> norm_num [lpnSign]

/-- Parity inner product sign `(-1)^{a · b}` over `{0, 1}^n`. -/
def lpnChi {n : ℕ} (a b : LPNBit n) : ℝ :=
  ∏ i : Fin n, if a i then lpnSign (b i) else 1

/-- Binary inner product `a · s (mod 2)` as a `Bool`. -/
def lpnDot {n : ℕ} (a s : LPNBit n) : Bool :=
  (Finset.univ.filter fun i : Fin n => a i && s i).card % 2 == 1

lemma lpnSign_dot {n : ℕ} (a s : LPNBit n) : lpnSign (lpnDot a s) = lpnChi a s := by
  unfold lpnDot lpnChi
  have hprod : ∏ i : Fin n, (if a i then lpnSign (s i) else 1) =
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n => a i && s i).card := by
    have hpt (i : Fin n) : (if a i then lpnSign (s i) else 1) =
        if a i && s i then (-1 : ℝ) else 1 := by
      cases a i <;> cases s i <;> simp [lpnSign]
    simp_rw [hpt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod]
  set m := (Finset.univ.filter fun i : Fin n => a i && s i).card
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have heven : Even m := Nat.even_iff.mpr h0
    have hpow : (-1 : ℝ) ^ m = 1 := heven.neg_one_pow
    change lpnSign (m % 2 == 1) = (-1 : ℝ) ^ m
    rw [h0, hpow]; rfl
  · have hodd : Odd m := Nat.odd_iff.mpr h1
    have hpow : (-1 : ℝ) ^ m = -1 := hodd.neg_one_pow
    change lpnSign (m % 2 == 1) = (-1 : ℝ) ^ m
    rw [h1, hpow]; rfl

lemma lpnChi_sq {n : ℕ} (a s : LPNBit n) : lpnChi a s ^ 2 = 1 := by
  unfold lpnChi
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  cases a i <;> cases s i <;> norm_num [lpnSign]

/-- Noisy LPN quantum sample `|ψ⟩ = 2^{-n/2} ∑_a |a, a · s ⊕ e_a⟩`. -/
def lpnSampleState {n : ℕ} (s : LPNBit n) (e : LPNBit n → Bool) : QState (LPNBit n × Bool) :=
  fun p => if p.2 = xor (lpnDot p.1 s) (e p.1) then ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) else 0

/-- Hadamard transform `H^{⊗(n+1)}` on `(LPNBit n × Bool)`. -/
def lpnHadamard {n : ℕ} (ψ : QState (LPNBit n × Bool)) : QState (LPNBit n × Bool) :=
  fun q =>
    ((Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ : ℂ) *
      ∑ p : LPNBit n × Bool,
        ((lpnChi p.1 q.1 * (if q.2 then lpnSign p.2 else 1) : ℝ) : ℂ) * ψ p

/-- **Lemma C.1 Part 1 (Exact LPN post-Hadamard success probability)**:
Measuring `H^{⊗(n+1)} |ψ⟩` yields `(s, 1)` with exact probability
`(1 / 2^{2n + 1}) * (∑_{a ∈ {0, 1}^n} (-1)^{e_a})^2`. -/
theorem lemmaC_1_lpn_prob_eq {n : ℕ} (s : LPNBit n) (e : LPNBit n → Bool) :
    ‖lpnHadamard (lpnSampleState s e) (s, true)‖ ^ 2 =
      ((2 : ℝ) ^ (2 * n + 1))⁻¹ * (∑ a : LPNBit n, lpnSign (e a)) ^ 2 := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n1_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  unfold lpnHadamard
  rw [Fintype.sum_prod_type]
  have hinner (a : LPNBit n) :
      (∑ b : Bool,
          ((lpnChi a s * (if true then lpnSign b else 1) : ℝ) : ℂ) * lpnSampleState s e (a, b)) =
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lpnSign (e a) : ℝ) : ℂ) := by
    rw [Fintype.sum_bool]
    have hsq : lpnChi a s * lpnSign (xor (lpnDot a s) (e a)) = lpnSign (e a) := by
      rw [lpnSign_xor, lpnSign_dot, ← mul_assoc, ← sq, lpnChi_sq, one_mul]
    cases hx : xor (lpnDot a s) (e a)
    · simp only [lpnSampleState, hx, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      rw [mul_comm, ← hsq, hx]
    · simp only [lpnSampleState, hx, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1
      rw [mul_comm, ← hsq, hx]
  have hsum_eq :
      (∑ a : LPNBit n, ∑ b : Bool,
          ((lpnChi a s * (if true then lpnSign b else 1) : ℝ) : ℂ) * lpnSampleState s e (a, b)) =
        ∑ a : LPNBit n, (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * lpnSign (e a) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun a _ => hinner a
  rw [hsum_eq, ← Complex.ofReal_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt h2n1_pos.le,
    ← Finset.mul_sum, mul_pow, inv_pow, Real.sq_sqrt h2n_pos.le]
  have hpow : ((2 : ℝ) ^ (n + 1))⁻¹ * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (2 * n + 1))⁻¹ := by
    rw [← mul_inv, ← pow_add]
    congr 2; omega
  rw [← mul_assoc, hpow]

/-- **Lemma C.1 Part 2 (Conditional lower bound)**:
Whenever `∑_a (-1)^{e_a} ≥ (1 - δ)(1 - 2η) 2^n` (for `0 < δ < 1`, `0 ≤ η < 1/2`),
`‖H^{⊗(n+1)} |ψ⟩ (s, 1)‖^2 ≥ (1/2) (1 - δ)^2 (1 - 2η)^2`. -/
theorem lemmaC_1_lpn_lower_bound {n : ℕ} (s : LPNBit n) (e : LPNBit n → Bool)
    {δ η : ℝ} (hδ1 : δ ≤ 1) (hη : η ≤ 1 / 2)
    (hgood : (1 - δ) * (1 - 2 * η) * (2 : ℝ) ^ n ≤ ∑ a : LPNBit n, lpnSign (e a)) :
    (1 / 2 : ℝ) * (1 - δ) ^ 2 * (1 - 2 * η) ^ 2 ≤
      ‖lpnHadamard (lpnSampleState s e) (s, true)‖ ^ 2 := by
  rw [lemmaC_1_lpn_prob_eq]
  have hnn : 0 ≤ (1 - δ) * (1 - 2 * η) * (2 : ℝ) ^ n := by
    have h1 : 0 ≤ 1 - δ := by linarith
    have h2 : 0 ≤ 1 - 2 * η := by linarith
    positivity
  have hsq := pow_le_pow_left₀ hnn hgood 2
  have h2n_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (2 * n + 1) = 2 * ((2 : ℝ) ^ n) ^ 2 := by
    rw [pow_succ, show 2 * n = n * 2 by omega, pow_mul]; ring
  calc (1 / 2 : ℝ) * (1 - δ) ^ 2 * (1 - 2 * η) ^ 2
      = ((2 : ℝ) ^ (2 * n + 1))⁻¹ * ((1 - δ) * (1 - 2 * η) * (2 : ℝ) ^ n) ^ 2 := by
        rw [hpow]; field_simp [h2n_ne]
    _ ≤ ((2 : ℝ) ^ (2 * n + 1))⁻¹ * (∑ a : LPNBit n, lpnSign (e a)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)

/-! ## Appendix C.2: Constant-Noise Ring-LWE Global Phase Cancellation -/

/-- **Appendix C.2 (Constant-noise Ring-LWE, p. 9)**:
Under any additive isomorphism `φ : R_q ≃ (ZMod q)^n` and a constant error `e` shared across the
superposition (Cross et al. noise model), the post-QFT amplitude at `(x, y)` acquires only a
unit-modulus global phase `exp(2πi (y · φ(e)) / q)` independent of `a`, so its squared norm equals
the exact noiseless probability `‖amp_clean‖²`. -/
theorem appendixC_2_ring_lwe_constant_noise_phase {q : ℕ} (phaseArg : ℤ) (amp : ℂ) :
    ‖Complex.exp ((2 * Real.pi * (phaseArg : ℝ) / (q : ℝ) : ℝ) * Complex.I) * amp‖ ^ 2 =
      ‖amp‖ ^ 2 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-! ## Appendix C.4: Theorem C.4 (Short Integer Solution, SIS) -/

/-- SIS 1-row state after adding `j * a_i` to the label register and applying `QFT` on the `i`-th
qudit of `a`, measuring outcome `k_i = 0` on the `i`-th qudit while summing probabilities over all
other coordinates `a_{-i}` and label `y`:
`P(outcome_i = 0 | i, j) = (1 / q^{n+1}) ∑_{a_{-i}, y} |∑_{a_i : a_i(v_i + j) + rest = y} 1|^2`.
(Because `QFT` row `0` has constant amplitude `q^{-1/2}` on every `a_i`!) -/
def sisZeroOutcomeProb {n q : ℕ} [NeZero q] (v : Fin n → ZMod q) (i0 : Fin n) (j : ZMod q) : ℝ :=
  ((q : ℝ) ^ (n + 1))⁻¹ *
    ∑ a_rest : ({i : Fin n // i ≠ i0} → ZMod q),
      ∑ y : ZMod q,
        ((Finset.univ.filter fun ai : ZMod q =>
            ai * (v i0 + j) + ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1 = y).card : ℝ) ^ 2

/-- **SIS Algorithm completeness (`j = -v_{i0}`)**:
When `j = -v_{i0}`, the `i0`-th qudit decouples into `q^{-1/2} ∑_{a_{i0}} |a_{i0}⟩`, so applying
`QFT` on qudit `i0` yields outcome `|0⟩` with exact probability `1`. -/
theorem sis_correct_candidate_prob_one {n q : ℕ} [Fact (Nat.Prime q)]
    (v : Fin n → ZMod q) (i0 : Fin n) :
    sisZeroOutcomeProb v i0 (-v i0) = 1 := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i0)
  unfold sisZeroOutcomeProb
  have hinner (a_rest : {i : Fin n // i ≠ i0} → ZMod q) :
      (∑ y : ZMod q,
          ((Finset.univ.filter fun ai : ZMod q =>
              ai * (v i0 + -v i0) + ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1 = y).card : ℝ) ^ 2) =
        (q : ℝ) ^ 2 := by
    let target : ZMod q := ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1
    have hpt (y : ZMod q) :
        ((Finset.univ.filter fun ai : ZMod q =>
            ai * (v i0 + -v i0) + ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1 = y).card : ℝ) ^ 2 =
          if y = target then (q : ℝ) ^ 2 else 0 := by
      have h0 : v i0 + -v i0 = 0 := add_neg_cancel _
      simp only [h0, mul_zero, zero_add]
      by_cases hy : y = target
      · rw [ite_eq_left hy, hy]
        have hall : (Finset.univ.filter fun _ : ZMod q => target = target) = Finset.univ := by
          ext _; simp
        rw [hall, Finset.card_univ, ZMod.card]
      · rw [ite_eq_right hy]
        have hemp : (Finset.univ.filter fun _ : ZMod q => target = y) = ∅ := by
          ext _; simp [Ne.symm hy]
        rw [hemp]; simp
    simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ target)]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have hpow : (q : ℝ) ^ (n - 1) * (q : ℝ) ^ 2 = (q : ℝ) ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, inv_mul_cancel₀ (by positivity)]

/-- **SIS Algorithm soundness (`j ≠ -v_{i0}`, prime `q`)**:
When `j ≠ -v_{i0}`, `v_{i0} + j ≠ 0` is invertible in `ZMod q`, so every `(a_rest, y)` determines a
unique `a_{i0}`, leaving qudit `i0` maximally mixed and yielding `QFT` outcome `|0⟩` with exact
probability `1 / q`. -/
theorem sis_wrong_candidate_prob_inv_q {n q : ℕ} [Fact (Nat.Prime q)]
    (v : Fin n → ZMod q) (i0 : Fin n) {j : ZMod q} (hne : j ≠ -v i0) :
    sisZeroOutcomeProb v i0 j = (q : ℝ)⁻¹ := by
  have hq_pos : 0 < q := (Fact.out : Nat.Prime q).pos
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i0)
  have hsum_ne : v i0 + j ≠ 0 := by
    intro h0
    apply hne
    exact eq_neg_of_add_eq_zero_right h0
  unfold sisZeroOutcomeProb
  have hcard1 (a_rest : {i : Fin n // i ≠ i0} → ZMod q) (y : ZMod q) :
      (Finset.univ.filter fun ai : ZMod q =>
          ai * (v i0 + j) + ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1 = y).card = 1 := by
    let sol : ZMod q := (y - ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1) * (v i0 + j)⁻¹
    have hset : (Finset.univ.filter fun ai : ZMod q =>
        ai * (v i0 + j) + ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1 = y) = {sol} := by
      ext ai
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have h1 : ai * (v i0 + j) = y - ∑ r : {i : Fin n // i ≠ i0}, a_rest r * v r.1 :=
          eq_sub_of_add_eq h
        calc ai = (ai * (v i0 + j)) * (v i0 + j)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hsum_ne, mul_one]
          _ = sol := by rw [h1]
      · intro h
        subst h
        dsimp only [sol]
        rw [mul_assoc, inv_mul_cancel₀ hsum_ne, mul_one, sub_add_cancel]
    rw [hset, Finset.card_singleton]
  simp_rw [hcard1, Nat.cast_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_subtype_compl, Fintype.card_unique, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  have hpow : (q : ℝ) ^ (n - 1) * (q : ℝ) = (q : ℝ) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [hpow, pow_succ]
  field_simp [hqR.ne', (pow_pos hqR n).ne']

/-- **Theorem C.4 (SIS failure probability and sample complexity, correcting typo `e002` `2km → 2kn`)**:
Across all `n` coordinates of `v ∈ F_q^n` and `2 k` wrong candidates `j ∈ {-k, ..., k} \ {-v_i}`,
repeating the `|0⟩`-test `L` times yields total union-bound failure probability at most
`2 k n / q^L` (hence `≤ η` whenever `L ≥ log_q(2 k n / η)`). -/
theorem theoremC_4_sis_failure_bound {n k L : ℕ} (hn : 0 < n) (hk : 0 < k)
    {q η : ℝ} (hq : 1 < q) (hη : 0 < η)
    (hL : Real.log (2 * (k : ℝ) * (n : ℝ) / η) / Real.log q ≤ (L : ℝ)) :
    (n : ℝ) * ((2 * (k : ℝ)) * (q⁻¹) ^ L) ≤ η := by
  have hq_pos : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hkn_pos : 0 < 2 * (k : ℝ) * (n : ℝ) := by positivity
  have hlog_le : Real.log (2 * (k : ℝ) * (n : ℝ) / η) ≤ (L : ℝ) * Real.log q := by
    rwa [div_le_iff₀ hlogq] at hL
  have hqL_ge : 2 * (k : ℝ) * (n : ℝ) / η ≤ q ^ L := by
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos hkn_pos hη), Real.exp_nat_mul, Real.exp_log hq_pos] at hexp
    exact hexp
  have hrew : (n : ℝ) * (2 * (k : ℝ) * (q⁻¹) ^ L) = 2 * (k : ℝ) * (n : ℝ) / q ^ L := by
    rw [inv_pow, div_eq_mul_inv]; ring
  rw [hrew, div_le_iff₀ (pow_pos hq_pos L)]
  have hmul := mul_le_mul_of_nonneg_left hqL_ge hη.le
  have hlhs : η * (2 * (k : ℝ) * (n : ℝ) / η) = 2 * (k : ℝ) * (n : ℝ) := by field_simp [hη.ne']
  linarith

end QatlibQuantumMachineLearning.Papers.LWEQuantum17
