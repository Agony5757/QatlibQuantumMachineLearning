/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.Trainability23.VarianceScaling.Bodyness
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The binomial tail in MMD truncation

The discarded Pauli layers in Proposition 4 contribute four times a
binomial tail. A factorial moment bounds that tail directly. The actual
bandwidth parameter then gives a decay bound with exponent `k+1`.

## References

* [RudolphEtAl2024]
-/

@[expose] public section

open scoped BigOperators
open Qatlib.Papers.Trainability23.VarianceScaling.Bodyness

namespace Qatlib.Papers.Trainability23

/-- The `r`th binomial factorial moment, with the factorial divided out. -/
theorem binomial_choose_moment (n r : ℕ) (p : ℝ) :
    (∑ l ∈ Finset.range (n + 1), binomWeight n p l * (l.choose r : ℝ)) =
      (n.choose r : ℝ) * p ^ r := by
  induction n generalizing r with
  | zero =>
      cases r <;> simp [binomWeight]
  | succ n ih =>
      cases r with
      | zero => simp [binom_sum]
      | succ r =>
          have hshift :
              (∑ l ∈ Finset.range (n + 1), binomWeight n p l * ((l + 1).choose (r + 1) : ℝ)) =
              (n.choose r : ℝ) * p ^ r + (n.choose (r + 1) : ℝ) * p ^ (r + 1) := by
            simp only [Nat.choose_succ_succ, Nat.cast_add, mul_add, Finset.sum_add_distrib, ih]
          rw [binom_recur n p (fun l => (l.choose (r + 1) : ℝ)), ih, hshift,
            Nat.choose_succ_succ, Nat.cast_add, pow_succ]
          ring

/-- A discarded layer contains at least one subset of size `k+1`.
The factorial moment therefore bounds the exact tail from equation (189). -/
theorem truncErr_le_choose_moment (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    truncErr n p k ≤ 4 * (n.choose (k + 1) : ℝ) * p ^ (k + 1) := by
  rw [truncErr, mul_assoc, ← binomial_choose_moment]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro l _
  have hw := binom_nonneg n p hp0 hp1 l
  by_cases hl : k < l
  · rw [ite_eq_left hl]
    have hc : (1 : ℝ) ≤ (l.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (show k + 1 ≤ l by omega)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hw
  · rw [ite_eq_right hl]
    exact mul_nonneg hw (Nat.cast_nonneg _)

private theorem choose_pow_le_exp (n r : ℕ) (hr : 0 < r) (p : ℝ) (hp : 0 ≤ p) :
    (n.choose r : ℝ) * p ^ r ≤ (Real.exp 1 * ((n : ℝ) * p) / r) ^ r := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hM : ((r : ℝ) ^ r) / (r.factorial : ℝ) ≤ Real.exp 1 ^ r := by
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.pow_div_factorial_le_exp (r : ℝ) hr'.le r
  have hn : (n.choose r : ℝ) ≤ (n : ℝ) ^ r / (r.factorial : ℝ) :=
    Nat.choose_le_pow_div r n
  calc
    _ ≤ ((n : ℝ) ^ r / (r.factorial : ℝ)) * p ^ r :=
      mul_le_mul_of_nonneg_right hn (pow_nonneg hp _)
    _ = ((n : ℝ) * p) ^ r / (r.factorial : ℝ) := by rw [mul_pow]; ring
    _ ≤ (Real.exp 1 * ((n : ℝ) * p) / r) ^ r := by
      rw [div_pow, le_div_iff₀ (pow_pos hr' _), mul_pow (Real.exp 1)]
      calc
        _ = ((n : ℝ) * p) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by ring
        _ ≤ ((n : ℝ) * p) ^ r * Real.exp 1 ^ r :=
          mul_le_mul_of_nonneg_left hM (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) _)
        _ = _ := mul_comm _ _

/-- At bandwidth at least `β*n`, the source binomial tail has an
explicit bound with no prefactor growing in the number of qubits. -/
theorem truncErr_linear_bandwidth (n k : ℕ) (hn : 0 < n) {σ β : ℝ}
    (hβ : 0 < β) (hσ : β * n ≤ σ) :
    truncErr n (pSigmaVal σ) k ≤
      4 * (Real.exp 1 / (4 * β * (↑(k + 1) : ℝ))) ^ (k + 1) := by
  have hσpos : 0 < σ := (mul_pos hβ (by exact_mod_cast hn)).trans_le hσ
  have hq0 : 0 ≤ pSigmaVal σ := by
    have h := Real.exp_le_one_iff.mpr
      (show -(1 / (2 * σ)) ≤ 0 from neg_nonpos.mpr (by positivity))
    unfold pSigmaVal
    linarith
  have hq1 : pSigmaVal σ ≤ 1 := by
    unfold pSigmaVal
    linarith [Real.exp_pos (-(1 / (2 * σ)))]
  have hp : pSigmaVal σ ≤ 1 / (4 * σ) := by
    have h := Real.one_sub_le_exp_neg (1 / (2 * σ))
    unfold pSigmaVal
    have hid : 1 / (2 * σ) / 2 = 1 / (4 * σ) := by ring
    linarith only [h, hid]
  have hμ : (n : ℝ) * pSigmaVal σ ≤ 1 / (4 * β) := by
    calc
      _ ≤ (n : ℝ) * (1 / (4 * σ)) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
      _ = (n : ℝ) / (4 * σ) := by ring
      _ ≤ _ := (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith only [hσ])
  have hb :
      (Real.exp 1 * ((n : ℝ) * pSigmaVal σ) / (↑(k + 1) : ℝ)) ≤
        Real.exp 1 / (4 * β * (↑(k + 1) : ℝ)) := by
    calc
      _ ≤ (Real.exp 1 * (1 / (4 * β))) / (↑(k + 1) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hμ (Real.exp_pos _).le) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ 4 * ((n.choose (k + 1) : ℝ) * pSigmaVal σ ^ (k + 1)) := by
      simpa only [mul_assoc] using truncErr_le_choose_moment n k _ hq0 hq1
    _ ≤ 4 * (Real.exp 1 * ((n : ℝ) * pSigmaVal σ) / (↑(k + 1) : ℝ)) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (choose_pow_le_exp n (k + 1) (Nat.succ_pos k) _ hq0) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (by norm_num)

end Qatlib.Papers.Trainability23
