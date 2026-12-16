/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingObs
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Single-copy confidence for the cooling observable

[PurifyLearn24], Appendix B.2 reads the eigenvalue after measuring the
product observable. The finite product law charges one purification for
each eigenvalue record, with a bound determined by the observable values
and the precision.
-/

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The sample count sufficient for a real measurement statistic bounded
in magnitude by `C`, precision `ε`, and failure probability `η`. -/
noncomputable def coolingShots (C ε η : ℝ) : ℕ := max 1 ⌈C ^ 2 / (η * ε ^ 2)⌉₊

/-- A finite sample mean of a bounded readout attains the shot budget
used by the single-copy cooling protocols. -/
theorem cooling_read_samples {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (score : X → ℝ) {C ε η : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η)
    (hscore : ∀ i, |score i| ≤ C) :
    p.probEvent (L := coolingShots C ε η)
      (fun ω => ε < |FinDist.avg score ω - p.expect score|) ≤ η := by
  have hvar : p.variance score ≤ C ^ 2 := by
    rw [FinDist.variance_eq_expect_sq_sub p score]
    apply (sub_le_self _ (sq_nonneg _)).trans
    change (∑ i, p.prob i * score i ^ 2) ≤ C ^ 2
    calc
      _ ≤ ∑ i, p.prob i * C ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
        exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hC] using hscore i)
      _ = C ^ 2 := by rw [← Finset.sum_mul, p.sum_one, one_mul]
  let L := coolingShots C ε η
  have hL : 0 < L := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hceil : ⌈C ^ 2 / (η * ε ^ 2)⌉₊ ≤ L := le_max_right _ _
  have hbudget : C ^ 2 / (η * ε ^ 2) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
  have hscale : 0 < (L : ℝ) * ε ^ 2 := by positivity
  have hbudget' : C ^ 2 ≤ η * ((L : ℝ) * ε ^ 2) := by
    have h := (div_le_iff₀ (by positivity : 0 < η * ε ^ 2)).mp hbudget
    nlinarith
  exact (FinDist.chebyshev_avg p score hL ε hε).trans
    ((div_le_div_of_nonneg_right hvar hscale.le).trans ((div_le_iff₀ hscale).mpr hbudget'))

/-- If `p` is the single-copy measurement law of the computed cooling
observable, sampling its bounded eigenvalues estimates the large-register
moment with the stated precision. The copy count depends only on the
eigenvalue bound and estimation parameters. -/
theorem cooling_shots {A B : Type*} {X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq B] [DecidableEq X]
    (ψ : Matrix A B ℂ) (O : Matrix A A ℂ) (t : ℕ)
    (p : FinDist X) (score : X → ℝ) {C ε η : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η)
    (hscore : ∀ i, |score i| ≤ C)
    (hmean : p.expect score = (Matrix.trace
      (pureState ψ * (O ⊗ₖ (traceFirst (pureState ψ) ^ t)))).re) :
    p.probEvent (L := coolingShots C ε η)
      (fun ω => ε < |FinDist.avg score ω -
        (Matrix.trace (O * traceSecond (pureState ψ) ^ (t + 1))).re|) ≤ η := by
  rw [← cooling_readout, ← hmean]
  exact cooling_read_samples p score hC hε hη hscore

end Qatlib.Papers.PurifyLearn24.MainResults
