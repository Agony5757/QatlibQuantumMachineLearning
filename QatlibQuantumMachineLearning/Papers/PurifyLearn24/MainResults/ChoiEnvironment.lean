/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityReadout
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Choi moments from a single environment register

For [PurifyLearn24], Observation 5, applying the dilation to the
maximally mixed input and keeping the environment has the same positive
trace moments as the channel's normalized Choi state. The argument
pairs two marginals of the shared pure state from a maximally entangled
input, and applies to the supplied dilation in its original basis.
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A S E : Type} [Fintype A] [Fintype S] [Fintype E]
  [DecidableEq A] [DecidableEq S] [DecidableEq E]

/-- Amplitudes after applying the dilation to half of a normalized
maximally entangled input. The first register contains input reference
and system output in that order. -/
noncomputable def choiAmp (V : Matrix (S × E) A ℂ) : Matrix (A × S) E ℂ :=
  fun as e => ((Real.sqrt (Fintype.card A : ℝ) : ℂ)⁻¹) * V (as.2, e) as.1

omit [DecidableEq A] in
private theorem choi_scale :
    let s := (Real.sqrt (Fintype.card A : ℝ) : ℂ)⁻¹
    s * star s = (Fintype.card A : ℂ)⁻¹ := by
  dsimp only
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by positivity)]
  rw [Complex.ofReal_natCast]

omit [Fintype S] [DecidableEq S] [DecidableEq E] in
/-- The system/reference marginal is the normalized Choi matrix of the
map induced by the dilation, as checked on every input matrix unit. -/
theorem choi_channel (V : Matrix (S × E) A ℂ) (i j : A) (x y : S) :
    traceSecond (pureState (choiAmp V)) (i, x) (j, y) =
      (Fintype.card A : ℂ)⁻¹ * (traceSecond (V * Matrix.single i j (1 : ℂ) * Vᴴ)) x y := by
  have hterm (e : E) : (V * Matrix.single i j (1 : ℂ) * Vᴴ) (x, e) (y, e) =
      V (x, e) i * star (V (y, e) j) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Matrix.mul_single_apply_same, mul_one, Matrix.conjTranspose_apply]
    · intro k _ hkj
      rw [Matrix.mul_single_apply_of_ne 1 i j (x, e) k hkj, zero_mul]
    · simp
  simp only [traceSecond, pureState, choiAmp, hterm, Finset.mul_sum, star_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [← choi_scale (A := A)]
  ring

omit [Fintype E] [DecidableEq S] [DecidableEq E] in
/-- The environment marginal of the Choi purification equals the actual
environment output of the same dilation at the maximally mixed input. -/
theorem choi_environment (V : Matrix (S × E) A ℂ) :
    traceFirst (pureState (choiAmp V)) =
      traceFirst (V * ((Fintype.card A : ℂ)⁻¹ • (1 : Matrix A A ℂ)) * Vᴴ) := by
  ext e f
  simp only [traceFirst, pureState, choiAmp, Fintype.sum_prod_type, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [← choi_scale (A := A)]
  ring

/-- All positive Choi trace moments, including unitarity at exponent two,
are obtainable from the small environment state. -/
theorem channel_moments (V : Matrix (S × E) A ℂ) (t : ℕ) :
    ((traceSecond (pureState (choiAmp V))) ^ (t + 1)).trace =
      ((traceFirst (V * ((Fintype.card A : ℂ)⁻¹ • (1 : Matrix A A ℂ)) * Vᴴ)) ^ (t + 1)).trace := by
  rw [← choi_environment]
  exact trace_moments (choiAmp V) t

end Qatlib.Papers.PurifyLearn24.MainResults
