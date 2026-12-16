/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingMeasurement
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingBias
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Cooling confidence with a reconstructed small marginal

The local product measurement of [PurifyLearn24], Appendix B.2 can use
a reconstructed marginal to generate its small-register score. An
error budget for that reconstruction and a separate readout budget give
one probability guarantee against the ideal large-register trace.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- Conditional on obtaining a small marginal within the two indicated
norm errors, the actual spectral readouts of one purification at a
time estimate the ideal trace with sampling tolerance plus bias. The
shot count charges only these readouts. -/
theorem cooling_est_shots (ψ : Matrix A B ℂ) (hψ : (pureState ψ).trace = 1)
    (O : Matrix A A ℂ) (est : Matrix B B ℂ) (t : ℕ) (hO : O.IsHermitian)
    (he : (est ^ t).IsHermitian)
    {ε ρ C η : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hη : 0 < η)
    (htrue : ‖traceFirst (pureState ψ)‖ ≤ 1)
    (hop : ‖est - traceFirst (pureState ψ)‖ ≤ ρ)
    (htr : (est - traceFirst (pureState ψ)).traceNorm ≤ ρ)
    (hscore : ∀ i : A × B, |hO.eigenvalues i.1 * he.eigenvalues i.2| ≤ C) :
    let bias := ((1 + ρ) ^ t - 1) * ‖(ψᴴ * O * ψ)ᵀ‖
    (coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary).probEvent
      (L := coolingShots C ε η) (fun ω => ε + bias < |FinDist.avg
        (fun i : A × B => hO.eigenvalues i.1 * he.eigenvalues i.2) ω -
          (O * traceSecond (pureState ψ) ^ (t + 1)).trace.re|) ≤ η := by
  let p := coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary
  let f : A × B → ℝ := fun i => hO.eigenvalues i.1 * he.eigenvalues i.2
  let bias := ((1 + ρ) ^ t - 1) * ‖(ψᴴ * O * ψ)ᵀ‖
  let target := (O * traceSecond (pureState ψ) ^ (t + 1)).trace.re
  change p.probEvent (fun ω => ε + bias < |FinDist.avg f ω - target|) ≤ η
  have hmean : p.expect f = (pureState ψ * (O ⊗ₖ (est ^ t))).trace.re :=
    cooling_law_mean ψ hψ _ _ _ _ _ _ hO.spectral_theorem he.spectral_theorem
  have hb : |p.expect f - target| ≤ bias := by
    rw [hmean]
    change |(pureState ψ * (O ⊗ₖ (est ^ t))).trace.re -
      (O * traceSecond (pureState ψ) ^ (t + 1)).trace.re| ≤ bias
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (cooling_bias ψ O est hρ htrue hop htr t)
  have himp (ω : Fin (coolingShots C ε η) → A × B)
      (h : ε + bias < |FinDist.avg f ω - target|) : ε < |FinDist.avg f ω - p.expect f| := by
    have hh : |FinDist.avg f ω - target| ≤
        |FinDist.avg f ω - p.expect f| + |p.expect f - target| := by
      simpa only [Real.norm_eq_abs, dist_eq_norm] using
        dist_triangle (FinDist.avg f ω) (p.expect f) target
    linarith
  apply le_trans _ (cooling_read_samples p f hC hε hη hscore)
  unfold FinDist.probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun ω _ _ => Finset.prod_nonneg fun i _ => p.nonneg (ω i))
  intro ω hω
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, himp ω (Finset.mem_filter.mp hω).2⟩

end Qatlib.Papers.PurifyLearn24.MainResults
