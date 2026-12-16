/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PrincipalReadout
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityEnsembles
import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingObs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Flag-conditioned blind observable readout

In [PurifyLearn24], Eq. (5) and Box 2, the two system vectors are the
outputs of the same unitary on the two initially entangled basis states.
The receiver sees their equal mixture. Keeping a reported result only
on flag zero gives the target expectation, and a retry repeats the full
preparation, transmission and measurement.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open scoped BigOperators Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- Amplitudes of the flag-entangled pair after the same system unitary
has acted on the two branches. The flag is retained by the sender. -/
noncomputable def blindAmp {A : Type} (u v : A → ℂ) : Matrix A Bool ℂ :=
  fun i b => (Real.sqrt (1 / 2 : ℝ) : ℂ) * if b then v i else u i

/-- Applying the sender's single system gate to the prepared pair acts
on both columns and retains the original flag. -/
theorem blind_apply_gate {A : Type} [Fintype A] [DecidableEq A] (U : Matrix A A ℂ) (i j : A) :
    U * blindAmp (Ket i) (Ket j) =
      blindAmp (ApplyGate U (Ket i)) (ApplyGate U (Ket j)) := by
  ext a b
  cases b <;>
    simp [Matrix.mul_apply, blindAmp, ApplyGate, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

private theorem blind_root :
    (Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]

/-- The system marginal sent to the receiver contains the two branches
with equal weight, as in Eq. (5). -/
theorem blind_sent_mixture {A : Type} [Fintype A] [DecidableEq A] (u v : A → ℂ) :
    traceSecond (pureState (blindAmp u v)) = purityMixture (1 / 2) u v := by
  ext i j
  have hh : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  simp only [purityMixture, hh, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, outerProduct_apply]
  simp only [traceSecond, pureState, blindAmp, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
    star_mul, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((Real.sqrt (1 / 2 : ℝ) : ℂ) * (Real.sqrt (1 / 2 : ℝ) : ℂ)) *
      (u i * (starRingEnd ℂ) (u j) + v i * (starRingEnd ℂ) (v j)) := by ring
    _ = _ := by rw [blind_root]; ring

/-- Flag zero selects the original target ray with its physical mass of
one half. This is the unnormalized conditional operator. -/
theorem blind_zero_branch {A : Type} [Fintype A] [DecidableEq A] (u v : A → ℂ) :
    traceSecond (pureState (blindAmp u v) *
      ((1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec (Ket false) (fun b => star (Ket false b)))) =
      ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec u (fun a => star (u a)) := by
  apply schmidt_branch (blindAmp u v) u (Ket false) (by norm_num : 0 ≤ (1 / 2 : ℝ))
  funext a
  simp [Matrix.mulVec, dotProduct, blindAmp, Ket]

/-- The weight of observing flag zero jointly with any system effect is
half the expectation of that same effect in the target pure state.
With the identity effect, a normalized target gives success mass one half. -/
theorem blind_zero_score {A : Type} [Fintype A] [DecidableEq A] (u v : A → ℂ) (O : Matrix A A ℂ) :
    (pureState (blindAmp u v) *
      (O ⊗ₖ Matrix.vecMulVec (Ket false) (fun b => star (Ket false b)))).trace =
      ((1 / 2 : ℝ) : ℂ) * (Matrix.vecMulVec u (fun a => star (u a)) * O).trace := by
  rw [bipartite_obs, blind_zero_branch, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- With a normalized target state the retained branch occurs with
probability exactly one half, including for the actual unitary output. -/
theorem blind_zero_success {A : Type} [Fintype A] [DecidableEq A] (u v : A → ℂ)
    (hu : Normalized u) :
    (pureState (blindAmp u v) *
      ((1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec (Ket false) (fun b => star (Ket false b)))).trace =
      ((1 / 2 : ℝ) : ℂ) := by
  rw [blind_zero_score, Matrix.mul_one]
  have ht : (Matrix.vecMulVec u (fun a => star (u a))).trace = 1 := by
    change (∑ i, ‖u i‖ ^ 2) = 1 at hu
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum, hu, Complex.ofReal_one]
  rw [ht, mul_one]

/-- The mass of reporting a fixed outcome after at most a given number of
fresh attempts. Each attempted copy reports that outcome jointly with
flag zero at half its target-state probability. -/
noncomputable def blindRetryOutcome (q : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => q / 2 + blindRetryOutcome q n / 2

/-- Expected number of calls to the full preparation and measurement
cycle when stopping at the first zero flag or at the specified cap. -/
noncomputable def blindRetryCalls : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + blindRetryCalls n / 2

/-- Capping the retry preserves the accepted outcome law up to the exact
success factor. Its expected number of full calls is less than or equal
to two, including the discarded flags. -/
theorem blind_retry_cost (q : ℝ) (n : ℕ) :
    blindRetryOutcome q n = (1 - (1 / 2 : ℝ) ^ n) * q ∧
      blindRetryCalls n = 2 * (1 - (1 / 2 : ℝ) ^ n) ∧ blindRetryCalls n ≤ 2 := by
  induction n with
  | zero => simp [blindRetryOutcome, blindRetryCalls]
  | succ n ih =>
    rw [blindRetryOutcome, blindRetryCalls, ih.1, ih.2.1, pow_succ]
    constructor
    · ring
    constructor
    · ring
    · linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

end Qatlib.Papers.PurifyLearn24.MainResults
