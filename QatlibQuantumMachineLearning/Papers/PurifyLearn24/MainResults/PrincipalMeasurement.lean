/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingBias
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingMeasurement
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PrincipalReadout
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Principal-component measurement with a reconstructed projector

The readout of [PurifyLearn24], Theorem 5 and Appendix B.3 measures a
local product observable. Its small-register factor is the estimated
principal projector divided by the estimated eigenvalue. The ideal
factor recovers the large-register principal-component expectation.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Kronecker Matrix.Norms.L2Operator

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The ideal local product readout of the principal component has the
desired mean, since dividing by the selected Schmidt weight cancels it. -/
theorem principal_mean (ψ : Matrix A B ℂ) (O : Matrix A A ℂ) (u : A → ℂ) (v : B → ℂ)
    {z : ℝ} (hz : 0 < z) (hpair : (ψ *ᵥ fun b => star (v b)) = (Real.sqrt z : ℂ) • u) :
    (pureState ψ * (O ⊗ₖ ((z : ℂ)⁻¹ • Matrix.vecMulVec v (fun b => star (v b))))).trace =
      (O * Matrix.vecMulVec u (fun a => star (u a))).trace := by
  let P := Matrix.vecMulVec v (fun b => star (v b))
  let Q := Matrix.vecMulVec u (fun a => star (u a))
  let M := (ψᴴ * O * ψ)ᵀ
  have hbase : (P * M).trace = (z : ℂ) * (Q * O).trace := by
    rw [← small_obs_pair, bipartite_obs, schmidt_branch ψ u v hz.le hpair,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [small_obs_pair]
  change (((z : ℂ)⁻¹ • P) * M).trace = (O * Q).trace
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hbase, ← mul_assoc,
    inv_mul_cancel₀ hzC, one_mul, Matrix.trace_mul_comm]

/-- The bias from a reconstructed scaled projector is controlled by its
trace norm discrepancy multiplied by the norm of the small-register pairing. -/
theorem principal_bias (ψ : Matrix A B ℂ) (O : Matrix A A ℂ) (u : A → ℂ) (v : B → ℂ)
    (est : Matrix B B ℂ) {z : ℝ} (hz : 0 < z)
    (hpair : (ψ *ᵥ fun b => star (v b)) = (Real.sqrt z : ℂ) • u) :
    ‖(pureState ψ * (O ⊗ₖ est)).trace - (O * Matrix.vecMulVec u (fun a => star (u a))).trace‖ ≤
      (est - (z : ℂ)⁻¹ • Matrix.vecMulVec v (fun b => star (v b))).traceNorm * ‖(ψᴴ * O * ψ)ᵀ‖ := by
  rw [← principal_mean ψ O u v hz hpair, small_obs_pair, small_obs_pair,
    ← Matrix.trace_sub, ← Matrix.sub_mul]
  exact (Matrix.abs_trace_le_traceNorm _).trans (Matrix.traceNorm_mul_le_traceNorm_opNorm _ _)

/-- Independent local spectral measurements of the estimated scaled
projector have shot tolerance plus reconstruction bias relative to the
principal component in [PurifyLearn24], Theorem 5. -/
theorem principal_conf (ψ : Matrix A B ℂ) (hψ : (pureState ψ).trace = 1)
    (O : Matrix A A ℂ) (u : A → ℂ) (v : B → ℂ) (est : Matrix B B ℂ)
    (hO : O.IsHermitian) (he : est.IsHermitian) {z C ε η : ℝ} (hz : 0 < z)
    (hpair : (ψ *ᵥ fun b => star (v b)) = (Real.sqrt z : ℂ) • u)
    (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η)
    (hscore : ∀ i : A × B, |hO.eigenvalues i.1 * he.eigenvalues i.2| ≤ C) :
    let bias := (est - (z : ℂ)⁻¹ • Matrix.vecMulVec v (fun b => star (v b))).traceNorm * ‖(ψᴴ * O * ψ)ᵀ‖
    (coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary).probEvent
      (L := coolingShots C ε η) (fun ω => ε + bias < |FinDist.avg
        (fun i : A × B => hO.eigenvalues i.1 * he.eigenvalues i.2) ω -
          (O * Matrix.vecMulVec u (fun a => star (u a))).trace.re|) ≤ η := by
  let p := coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary
  let f : A × B → ℝ := fun i => hO.eigenvalues i.1 * he.eigenvalues i.2
  let bias := (est - (z : ℂ)⁻¹ • Matrix.vecMulVec v (fun b => star (v b))).traceNorm * ‖(ψᴴ * O * ψ)ᵀ‖
  let target := (O * Matrix.vecMulVec u (fun a => star (u a))).trace.re
  change p.probEvent (fun ω => ε + bias < |FinDist.avg f ω - target|) ≤ η
  have hmean : p.expect f = (pureState ψ * (O ⊗ₖ est)).trace.re :=
    cooling_law_mean ψ hψ _ _ _ _ _ _ hO.spectral_theorem he.spectral_theorem
  have hb : |p.expect f - target| ≤ bias := by
    rw [hmean, show target = (O * Matrix.vecMulVec u (fun a => star (u a))).trace.re from rfl,
      ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (principal_bias ψ O u v est hz hpair)
  apply le_trans _ (cooling_read_samples p f hC hε hη hscore)
  unfold FinDist.probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun ω _ _ => Finset.prod_nonneg fun i _ => p.nonneg (ω i))
  intro ω hω
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have htriangle : |FinDist.avg f ω - target| ≤
      |FinDist.avg f ω - p.expect f| + |p.expect f - target| := by
    simpa only [Real.norm_eq_abs, dist_eq_norm] using dist_triangle (FinDist.avg f ω) (p.expect f) target
  linarith [(Finset.mem_filter.mp hω).2]

end Qatlib.Papers.PurifyLearn24.MainResults
