/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.SmallRegisterTomography
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CoolingReconstruction
import Qatlib.Papers.QGradient20.PhaseOracle.ActualRun
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two-stage purification-assisted cooling

The virtual cooling procedure of [PurifyLearn24], Theorem 4 and
Appendix B.2 first reconstructs the small marginal and then observes
a product of local spectral readouts on fresh purifications. The
copy budget counts both tapes and depends on the small register,
moment order, observable norm, and accuracy.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ReferenceError.RefTraceError
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Papers.ManyBodyLearn21.GroundLearning (density_operator_norm_le_one)
open Qatlib.Papers.QGradient20.PhaseOracle.ActualRun (eigenvalue_abs_le_norm)
open scoped BigOperators Matrix.Norms.L2Operator

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem transpose_norm_le {A : Type} [Fintype A] [DecidableEq A]
    (O : Matrix A A ℂ) (hO : O.IsHermitian) : ‖Oᵀ‖ ≤ ‖O‖ := by
  have hn (v : QState A) : ‖toEuclidean_fromVec (fun i => star (v i))‖ = ‖toEuclidean_fromVec v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_toEuclidean_fromVec_sq, norm_star]
  apply l2_opNorm_le_of_mulVec_le (norm_nonneg _)
  intro v
  have h : Oᵀ *ᵥ v = fun i => star ((O *ᵥ fun j => star (v j)) i) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, star_sum, star_mul, star_star, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he : O j i = star (O i j) := (congrFun (congrFun hO.eq j) i).symm
    rw [he, mul_comm]
  rw [h, hn, ← hn v]
  exact l2_norm_mulVec_fromVec_le O _

private theorem effective_norm_le {A : Type} [Fintype A] [DecidableEq A]
    (k : ℕ) (ψ : Matrix A (Fin (2 ^ k)) ℂ) (hψ : (pureState ψ).trace = 1)
    (O : Matrix A A ℂ) (hO : O.IsHermitian) :
    ‖(ψᴴ * O * ψ)ᵀ‖ ≤ ‖O‖ := by
  have hsmall := density_operator_norm_le_one (Nat.two_pow_pos k) _
    (purify_small_density k ψ hψ)
  have ht : (ψᴴ)ᵀ = (ψᵀ)ᴴ := by ext i j; rfl
  have hGram : ψᵀ * (ψᵀ)ᴴ = traceFirst (pureState ψ) := by
    rw [traceFirst_pure, Matrix.transpose_mul, ht]
  have hP : ‖ψᵀ‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    calc
      _ = ‖((ψᵀ)ᴴ)ᴴ * (ψᵀ)ᴴ‖ := by
        simpa only [Matrix.l2_opNorm_conjTranspose, pow_two] using
          (Matrix.l2_opNorm_conjTranspose_mul_self (ψᵀ)ᴴ).symm
      _ ≤ _ := by rw [Matrix.conjTranspose_conjTranspose, hGram]; exact hsmall
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ht]
  calc
    _ ≤ ‖ψᵀ‖ * (‖Oᵀ‖ * ‖(ψᵀ)ᴴ‖) := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * (‖O‖ * 1) := mul_le_mul hP
      (mul_le_mul (transpose_norm_le O hO) (by simpa only [Matrix.l2_opNorm_conjTranspose] using hP)
        (norm_nonneg _) (norm_nonneg _)) (by positivity) zero_le_one
    _ = _ := by simp

/-- The sum of the purification calls used by tomography and by the
fresh local spectral measurements. -/
noncomputable def coolingProtocolShots (k t : ℕ) (R ρ ε ηt ηr : ℝ) : ℕ :=
  smallTomoShots k ρ ηt + coolingShots (R * (1 + ρ) ^ t) ε ηr

/-- The failure probability of the actual two-tape estimator is at most
the sum of the budgets for tomography and readout. The observable has
operator norm at most `R`. The first tape uses local Pauli measurements
of the small marginal. Its empirical mean generates the local spectral
measurement in the second tape. -/
theorem cooling_protocol_conf {A : Type} [Fintype A] [DecidableEq A]
    (k t : ℕ) (hk : 0 < k) (ψ : Matrix A (Fin (2 ^ k)) ℂ) (hψ : (pureState ψ).trace = 1)
    (O : Matrix A A ℂ) (hO : O.IsHermitian) {R ρ ε ηt ηr : ℝ}
    (hR : ‖O‖ ≤ R) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hε : 0 < ε)
    (hηt : 0 < ηt) (hηr : 0 < ηr) :
    let μ := traceFirst (pureState ψ)
    let T := smallTomoShots k ρ ηt
    let C := R * (1 + ρ) ^ t
    let bias := ((1 + ρ) ^ t - 1) * R
    (∑ z : Fin T → Fin k → Fin 3 × Bool,
      (tensorPauliLaw k μ (purify_small_density k ψ hψ)).probOf z *
        (let he := (small_est_herm k z).pow t
         (coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary).probEvent
           (L := coolingShots C ε ηr) (fun w =>
             ε + bias < |FinDist.avg (fun i => hO.eigenvalues i.1 * he.eigenvalues i.2) w -
               (O * traceSecond (pureState ψ) ^ (t + 1)).trace.re|))) ≤ ηt + ηr := by
  classical
  let μ := traceFirst (pureState ψ)
  let T := smallTomoShots k ρ ηt
  let p := tensorPauliLaw k μ (purify_small_density k ψ hψ)
  let C := R * (1 + ρ) ^ t
  let δ := (1 + ρ) ^ t - 1
  let bias := δ * R
  let target := (O * traceSecond (pureState ψ) ^ (t + 1)).trace.re
  let Bad (z : Fin T → Fin k → Fin 3 × Bool) : Prop :=
    ρ < ‖smallEstimate k z - μ‖ ∨ ρ < (smallEstimate k z - μ).traceNorm
  let r (z : Fin T → Fin k → Fin 3 × Bool) : ℝ :=
    let he := (small_est_herm k z).pow t
    (coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary).probEvent
      (L := coolingShots C ε ηr) (fun w =>
        ε + bias < |FinDist.avg (fun i => hO.eigenvalues i.1 * he.eigenvalues i.2) w - target|)
  have hR₀ := (norm_nonneg _).trans hR
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hδ : 0 ≤ δ := sub_nonneg.mpr (one_le_pow₀ (by linarith [hρ.le]))
  have hμ : ‖μ‖ ≤ 1 := density_operator_norm_le_one (Nat.two_pow_pos k) _ (purify_small_density k ψ hψ)
  change (∑ z, p.probOf z * r z) ≤ ηt + ηr
  have hr (z : Fin T → Fin k → Fin 3 × Bool) : r z ≤ (if Bad z then 1 else 0) + ηr := by
    let E := smallEstimate k z
    let he := (small_est_herm k z).pow t
    let q := coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary
    let f : A × Fin (2 ^ k) → ℝ := fun i => hO.eigenvalues i.1 * he.eigenvalues i.2
    change q.probEvent (fun w => ε + bias < |FinDist.avg f w - target|) ≤ _
    by_cases hb : Bad z
    · rw [ite_eq_left hb]
      refine le_trans ?_ (le_add_of_nonneg_right hηr.le)
      rw [← q.sum_probOf (coolingShots C ε ηr)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun w _ _ => Finset.prod_nonneg fun i _ => q.nonneg (w i))
    · rw [ite_eq_right hb, zero_add]
      have hg := not_or.mp hb
      have hop : ‖E - μ‖ ≤ ρ := le_of_not_gt hg.1
      have htr : (E - μ).traceNorm ≤ ρ := le_of_not_gt hg.2
      have hEn : ‖E‖ ≤ 1 + ρ := by
        rw [← sub_add_cancel E μ]
        exact (norm_add_le _ _).trans ((add_le_add hop hμ).trans_eq (add_comm _ _))
      have hpow : ‖E ^ t‖ ≤ (1 + ρ) ^ t :=
        (norm_pow_le E t).trans (pow_le_pow_left₀ (norm_nonneg _) hEn t)
      have hval (i : A × Fin (2 ^ k)) : |f i| ≤ C := by
        simp only [f, abs_mul]
        exact mul_le_mul ((eigenvalue_abs_le_norm O hO i.1).trans hR)
          ((eigenvalue_abs_le_norm (E ^ t) he i.2).trans hpow) (abs_nonneg _) hR₀
      have hh := cooling_est_shots ψ hψ O E t hO he hε hρ.le hC hηr hμ hop htr hval
      have hbi : δ * ‖(ψᴴ * O * ψ)ᵀ‖ ≤ bias :=
        mul_le_mul_of_nonneg_left ((effective_norm_le k ψ hψ O hO).trans hR) hδ
      apply le_trans _ hh
      unfold FinDist.probEvent
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        (fun w _ _ => Finset.prod_nonneg fun i _ => q.nonneg (w i))
      intro w hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (add_le_add (le_refl ε) hbi).trans_lt (Finset.mem_filter.mp hw).2⟩
  calc
    _ ≤ ∑ z, p.probOf z * ((if Bad z then 1 else 0) + ηr) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hr z)
        (Finset.prod_nonneg fun i _ => p.nonneg (z i))
    _ = p.probEvent Bad + ηr := by
      simp only [mul_add, Finset.sum_add_distrib, FinDist.probEvent, Finset.sum_filter, mul_ite,
        mul_one, mul_zero, ← Finset.sum_mul, p.sum_probOf, one_mul]
    _ ≤ _ := add_le_add (small_tomo_conf k hk ψ hψ hρ hρ₁ hηt) (le_refl ηr)

private theorem pow_bias_linear {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) (t : ℕ) :
    (1 + x) ^ t - 1 ≤ ((2 : ℝ) ^ t - 1) * x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hβ : 0 ≤ (2 : ℝ) ^ t - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    calc
      _ = (1 + x) * ((1 + x) ^ t - 1) + x := by rw [pow_succ]; ring
      _ ≤ (1 + x) * (((2 : ℝ) ^ t - 1) * x) + x :=
        add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl
      _ ≤ 2 * (((2 : ℝ) ^ t - 1) * x) + x :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hβ hx)) le_rfl
      _ = _ := by rw [pow_succ]; ring

/-- A small-register reconstruction tolerance that spends at most half
of the prescribed cooling accuracy on bias. -/
noncomputable def coolingTolerance (t : ℕ) (R ε : ℝ) : ℝ :=
  min 1 (ε / (2 * ((2 : ℝ) ^ t * (1 + R))))

/-- The fixed-precision, two-stage readout has failure probability at
most `η`. The estimator uses the tomography and readout counts in
`coolingProtocolShots k t R (coolingTolerance t R ε) (ε/2) (η/2) (η/2)`.
In particular the copy schedule does not depend on the dimension of the
large register for fixed input parameters. -/
theorem cooling_fixed_conf {A : Type} [Fintype A] [DecidableEq A]
    (k t : ℕ) (hk : 0 < k) (ψ : Matrix A (Fin (2 ^ k)) ℂ) (hψ : (pureState ψ).trace = 1)
    (O : Matrix A A ℂ) (hO : O.IsHermitian) {R ε η : ℝ}
    (hR : ‖O‖ ≤ R) (hε : 0 < ε) (hη : 0 < η) :
    let ρ := coolingTolerance t R ε
    let μ := traceFirst (pureState ψ)
    let T := smallTomoShots k ρ (η / 2)
    let C := R * (1 + ρ) ^ t
    (∑ z : Fin T → Fin k → Fin 3 × Bool,
      (tensorPauliLaw k μ (purify_small_density k ψ hψ)).probOf z *
        (let he := (small_est_herm k z).pow t
         (coolingLaw ψ hψ hO.eigenvectorUnitary he.eigenvectorUnitary).probEvent
           (L := coolingShots C (ε / 2) (η / 2)) (fun w =>
             ε < |FinDist.avg (fun i => hO.eigenvalues i.1 * he.eigenvalues i.2) w -
               (O * traceSecond (pureState ψ) ^ (t + 1)).trace.re|))) ≤ η := by
  classical
  let ρ := coolingTolerance t R ε
  have hR₀ := (norm_nonneg _).trans hR
  have hd : 0 < (2 : ℝ) ^ t * (1 + R) := by positivity
  have hρ : 0 < ρ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hρ₁ : ρ ≤ 1 := min_le_left _ _
  have hr : ρ ≤ (ε / 2) / ((2 : ℝ) ^ t * (1 + R)) := by
    change min 1 (ε / (2 * ((2 : ℝ) ^ t * (1 + R)))) ≤ _
    rw [div_div]
    exact min_le_right _ _
  have hb : ((1 + ρ) ^ t - 1) * R ≤ ε / 2 := by
    calc
      _ ≤ (((2 : ℝ) ^ t - 1) * ρ) * R :=
        mul_le_mul_of_nonneg_right (pow_bias_linear hρ.le hρ₁ t) hR₀
      _ ≤ ρ * ((2 : ℝ) ^ t * (1 + R)) := by
        have ht : ((2 : ℝ) ^ t - 1) * R ≤ (2 : ℝ) ^ t * (1 + R) := by
          rw [sub_mul, mul_add, mul_one]
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) t]
        rw [mul_comm ((2 : ℝ) ^ t - 1), mul_assoc]
        exact mul_le_mul_of_nonneg_left ht hρ.le
      _ ≤ ε / 2 := (le_div_iff₀ hd).mp hr
  have h := cooling_protocol_conf k t hk ψ hψ O hO hR hρ hρ₁
    (show 0 < ε / 2 by positivity) (show 0 < η / 2 by positivity) (show 0 < η / 2 by positivity)
  rw [show η / 2 + η / 2 = η by ring] at h
  apply le_trans _ h
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun i _ => (tensorPauliLaw k _ (purify_small_density k ψ hψ)).nonneg (z i))
  unfold FinDist.probEvent
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => FinDist.nonneg _ _)
  intro w hw
  have hle : ε / 2 + (((1 + ρ) ^ t - 1) * R) ≤ ε := by linarith
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans_lt (Finset.mem_filter.mp hw).2⟩

end Qatlib.Papers.PurifyLearn24.MainResults
