/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PuritySamples
public import QatlibQuantumMachineLearning.Papers.ManyBodyLearn21.GroundLearning.BornTraceConfidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Reconstructing the small marginal of a purification

The cooling procedure in [PurifyLearn24], Appendix B.2 uses an estimate
of the small marginal. Measuring only that register gives the paired
tensor Pauli record law. Its empirical snapshot mean is Hermitian and
the shot budget controls the operator and trace norms simultaneously.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ManyBodyLearn21.GroundLearning
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The empirical mean of the local Pauli snapshots on the purifying register. -/
noncomputable def smallEstimate (k : ℕ) {T : ℕ} (z : Fin T → Fin k → Fin 3 × Bool) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ :=
  (T : ℝ)⁻¹ • ∑ t, tensorPauliSnapshot k (z t)

/-- The estimated marginal is Hermitian even on records with large error. -/
theorem small_est_herm (k : ℕ) {T : ℕ} (z : Fin T → Fin k → Fin 3 × Bool) :
    (smallEstimate k z).IsHermitian := by
  change (smallEstimate k z)ᴴ = smallEstimate k z
  simp only [smallEstimate, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    star_trivial, tensor_snapshot_self_adjoint]

/-- A sufficient tomography copy count from the physical Pauli operator-tail
bound at tolerance `ρ / 2^k`. Only the small-register width, accuracy,
and failure budget occur in this schedule. -/
noncomputable def smallTomoShots (k : ℕ) (ρ η : ℝ) : ℕ :=
  max 1 ⌈8 * (3 : ℝ) ^ k * Real.log ((2 : ℝ) ^ (k + 1) / η) /
    (3 * (ρ / (2 : ℝ) ^ k) ^ 2)⌉₊

/-- Reconstruction of the small marginal of a normalized purification uses
`smallTomoShots` copies. Both of the errors required by the reconstructed
cooling readout are at most `ρ` outside one failure event of mass at most
`η`. The Born probabilities are those of the small-register measurements
on the purification. -/
theorem small_tomo_conf {A : Type} [Fintype A]
    (k : ℕ) (hk : 0 < k) (ψ : Matrix A (Fin (2 ^ k)) ℂ) (hψ : (pureState ψ).trace = 1)
    {ρ η : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hη : 0 < η) :
    let μ := traceFirst (pureState ψ)
    let T := smallTomoShots k ρ η
    (tensorPauliLaw k μ (purify_small_density k ψ hψ)).probEvent
      (fun z : Fin T → Fin k → Fin 3 × Bool =>
        ρ < ‖smallEstimate k z - μ‖ ∨ ρ < (smallEstimate k z - μ).traceNorm) ≤ η := by
  let μ := traceFirst (pureState ψ)
  let T := smallTomoShots k ρ η
  let p := tensorPauliLaw k μ (purify_small_density k ψ hψ)
  let d : ℝ := (2 : ℝ) ^ k
  let α := ρ / d
  let c : ℝ := (2 : ℝ) ^ (k + 1)
  have hd : 0 < d := by positivity
  have hd₁ : 1 ≤ d := one_le_pow₀ (by norm_num)
  have hα : 0 < α := div_pos hρ hd
  have hα₁ : α ≤ 1 := (div_le_one hd).mpr (hρ₁.trans hd₁)
  have hαρ : α ≤ ρ := (div_le_iff₀ hd).mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hd₁ hρ.le)
  have hT : 0 < T := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hraw : 8 * (3 : ℝ) ^ k * Real.log (c / η) / (3 * α ^ 2) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  have hexp : Real.log (c / η) ≤ 3 * (T : ℝ) * α ^ 2 / (8 * (3 : ℝ) ^ k) := by
    have h := (div_le_iff₀ (show 0 < 3 * α ^ 2 by positivity)).mp hraw
    apply (le_div_iff₀ (show 0 < 8 * (3 : ℝ) ^ k by positivity)).mpr
    linarith
  have hfinish :
      c * Real.exp (-(3 * (T : ℝ) * α ^ 2 / (8 * (3 : ℝ) ^ k))) ≤ η := by
    calc
      _ ≤ c * Real.exp (-Real.log (c / η)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp)) (by positivity)
      _ = η := by
        rw [Real.exp_neg, Real.exp_log (div_pos (by positivity) hη), inv_div, ← mul_div_assoc,
          mul_div_cancel_left₀ _ (by positivity : c ≠ 0)]
  have hb := tensor_born_operator_tail k hk μ (purify_small_density k ψ hψ) T hT α hα hα₁
  change p.probEvent (fun z : Fin T → Fin k → Fin 3 × Bool =>
    ρ < ‖smallEstimate k z - μ‖ ∨ ρ < (smallEstimate k z - μ).traceNorm) ≤ η
  apply le_trans _ (hb.trans hfinish)
  unfold FinDist.probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun z _ _ => Finset.prod_nonneg fun i _ => p.nonneg (z i))
  intro z hz
  have he : tensorShadowMeanError k μ z = smallEstimate k z - μ :=
    tensor_shadow_mean_error_eq k μ hT z
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [he]
  rcases (Finset.mem_filter.mp hz).2 with h | h
  · exact hαρ.trans h.le
  · simpa only [α, d, Nat.cast_pow, Nat.cast_ofNat] using
      trace_failure_operator_threshold (Nat.two_pow_pos k) _ ρ h.le

end Qatlib.Papers.PurifyLearn24.MainResults
