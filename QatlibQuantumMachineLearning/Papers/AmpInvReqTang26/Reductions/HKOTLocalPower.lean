/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Operator.Norms.OperatorErrors.OperatorError
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Local stability of unitary roots

The successful update in Algorithm 1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
needs a converse to the usual telescoping estimate for powers.
For two unitaries close to the identity, we subtract the linear
term of their power difference and bound the remaining error.
This gives a quantitative inverse bound without assuming the two
matrices commute.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The degree-one approximation to the difference of powers of two nearby unitaries
has error at most the squared power degree times their distance from the identity. -/
theorem unitary_power_linear_remainder (X Y : Matrix I I ℂ)
    (hX : X ∈ Matrix.unitaryGroup I ℂ) (hY : Y ∈ Matrix.unitaryGroup I ℂ)
    (r : ℝ) (hr : 0 ≤ r) (hXr : ‖X - 1‖ ≤ r) (hYr : ‖Y - 1‖ ≤ r) (n : ℕ) :
    ‖X ^ n - Y ^ n - (n : ℂ) • (X - Y)‖ ≤ (n : ℝ) ^ 2 * r * ‖X - Y‖ := by
  let Δ := X - Y
  let E (k : ℕ) := X ^ k - Y ^ k - (k : ℂ) • Δ
  have hstep (k : ℕ) :
      E (k + 1) = X * E k + (k : ℂ) • ((X - 1) * Δ) + Δ * (Y ^ k - 1) := by
    dsimp only [E]
    rw [pow_succ' X, pow_succ' Y, Nat.cast_succ, add_smul, one_smul]
    simp only [mul_sub, sub_mul, Matrix.mul_smul, smul_sub, one_mul, mul_one]
    dsimp only [Δ]
    noncomm_ring
  have hYpow (k : ℕ) : ‖Y ^ k - 1‖ ≤ (k : ℝ) * r := by
    have h := l2_norm_pow_sub_pow_le Y 1 (l2_norm_unitary_le_one hY)
      (l2_norm_unitary_le_one ((Matrix.unitaryGroup I ℂ).one_mem)) k
    rw [one_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hYr (Nat.cast_nonneg _))
  change ‖E n‖ ≤ (n : ℝ) ^ 2 * r * ‖Δ‖
  induction n with
  | zero => simp [E]
  | succ n ih =>
    have hA : ‖(n : ℂ) • ((X - 1) * Δ)‖ ≤ (n : ℝ) * (r * ‖Δ‖) := by
      rw [norm_smul, Complex.norm_natCast]
      gcongr
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hXr (norm_nonneg Δ))
    have hB : ‖Δ * (Y ^ n - 1)‖ ≤ ‖Δ‖ * ((n : ℝ) * r) :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hYpow n) (norm_nonneg Δ))
    rw [hstep, Nat.cast_succ]
    calc
      _ ≤ ‖X * E n + (n : ℂ) • ((X - 1) * Δ)‖ + ‖Δ * (Y ^ n - 1)‖ := norm_add_le _ _
      _ ≤ (‖X * E n‖ + ‖(n : ℂ) • ((X - 1) * Δ)‖) + ‖Δ * (Y ^ n - 1)‖ :=
        add_le_add (norm_add_le _ _) (le_refl _)
      _ ≤ (n : ℝ) ^ 2 * r * ‖Δ‖ + (n : ℝ) * (r * ‖Δ‖) + ‖Δ‖ * ((n : ℝ) * r) := by
        rw [CStarRing.norm_mem_unitary_mul _ hX]
        exact add_le_add (add_le_add ih hA) hB
      _ ≤ _ := by
        have h := mul_nonneg hr (norm_nonneg Δ)
        nlinarith only [h]

/-- For unitaries in the operator ball of radius 1/(2n), the power map separates the
inputs by at least n/2 times their original distance. -/
theorem unitary_power_local_lower (X Y : Matrix I I ℂ)
    (hX : X ∈ Matrix.unitaryGroup I ℂ) (hY : Y ∈ Matrix.unitaryGroup I ℂ)
    (n : ℕ) (hn : 0 < n)
    (hXr : ‖X - 1‖ ≤ 1 / (2 * (n : ℝ))) (hYr : ‖Y - 1‖ ≤ 1 / (2 * (n : ℝ))) :
    (n : ℝ) / 2 * ‖X - Y‖ ≤ ‖X ^ n - Y ^ n‖ := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hremainder := unitary_power_linear_remainder X Y hX hY _
    (by positivity : 0 ≤ 1 / (2 * (n : ℝ))) hXr hYr n
  have hcoef : (n : ℝ) ^ 2 * (1 / (2 * (n : ℝ))) = (n : ℝ) / 2 := by
    field_simp
  rw [hcoef] at hremainder
  have htriangle := norm_sub_norm_le ((n : ℂ) • (X - Y)) (X ^ n - Y ^ n)
  rw [norm_smul, Complex.norm_natCast,
    norm_sub_rev ((n : ℂ) • (X - Y)) (X ^ n - Y ^ n)] at htriangle
  linarith only [hremainder, htriangle]

end Qatlib.Papers.AmpInvReqTang26.Reductions
