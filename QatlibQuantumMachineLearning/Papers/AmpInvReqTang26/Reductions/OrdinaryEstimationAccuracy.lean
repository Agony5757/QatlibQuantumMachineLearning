/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.SortedMedianGeneralDelta
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.AccessModel.ActualAccess
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Reading the amplitude from prepared phase estimation

The [BrassardEtAl2002] readout estimates good probability. Taking its
nonnegative square root and using the amplitude-dependent error yields
the additive amplitude guarantee in [TangWright2025], Problem 1.1.
A fixed number of independent samples and their sorted median reach
the source confidence. The sample law is the product of actual
counter-label Born laws.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.AmplitudeCore.PayoffMedian.SignedMean (mass mass_complement mass_mono)
open Qatlib.Concepts.LchsSimulation.StaticLchs (preparedAAState)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The source preparation amplitude is the square root of the prepared
phase-estimation good probability for the same marked basis coordinates. -/
theorem prepared_ae_source_amplitude (start : I) (good : I → Bool) (X : Matrix I I ℂ) :
    Real.sqrt (MeasureProb (preparedAAState X start) (Finset.univ.filter (fun i => good i))) =
      preparationAmplitude start good X := by
  have hv : Ket start = Pi.single start (1 : ℂ) := by
    funext i
    simp [Qatlib.Foundations.PureStateMath.Ket, Pi.single_apply]
  unfold preparationAmplitude preparationGoodMass MeasureProb BornProb preparedAAState ApplyGate
  rw [hv, Matrix.mulVec_single_one, Finset.sum_filter]
  rfl

/-- A BHMT probability estimate with its amplitude-dependent error bar
gives an amplitude estimate with error at most three times the phase
resolution. -/
theorem sqrt_error_from_bhmt {p q t : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) (ht : 0 ≤ t)
    (h : |q - p| ≤ 2 * t * Real.sqrt (p * (1 - p)) + t ^ 2) :
    |Real.sqrt q - Real.sqrt p| ≤ 3 * t := by
  let a := Real.sqrt p
  let b := Real.sqrt q
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = p := Real.sq_sqrt hp
  have hb2 : b ^ 2 = q := Real.sq_sqrt hq
  have hprod : p * (1 - p) ≤ p := by nlinarith [sq_nonneg p]
  have he : |q - p| ≤ 2 * t * a + t ^ 2 :=
    h.trans (add_le_add
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) (by positivity : 0 ≤ 2 * t))
      (le_refl _))
  have hu : b - a ≤ t := by
    have hs : b ^ 2 ≤ (a + t) ^ 2 := by rw [hb2]; nlinarith [(abs_le.mp he).2]
    have := (sq_le_sq₀ hb (add_nonneg ha ht)).mp hs
    linarith
  have hl : a - b ≤ 3 * t := by
    by_contra! hf
    have hta : t < a := by linarith
    have haPos : 0 < a := ht.trans_lt hta
    have hcharge := mul_lt_mul_of_pos_right hf haPos
    have hnon1 := mul_nonneg (sub_nonneg.mpr (show b ≤ a by linarith)) hb
    have hnon2 := mul_nonneg ht (sub_nonneg.mpr hta.le)
    nlinarith [(abs_le.mp he).1]
  change |b - a| ≤ 3 * t
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- A single execution of the locked prepared phase-estimation circuit
has amplitude-error mass at most one third beyond radius `3π/M`. -/
theorem prepared_ae_single_amplitude_failure (M : ℕ) (hM : 2 ≤ M)
    (X : Matrix I I ℂ) (j : I) (S : Finset I) (hX : X ∈ Matrix.unitaryGroup I ℂ) :
    mass (aeLaw M X j S hX hM) (fun z =>
      3 * Real.pi / (M : ℝ) <
        |Real.sqrt (aeEstimate M z) - Real.sqrt (MeasureProb (preparedAAState X j) S)|) ≤ 1 / 3 := by
  let p := MeasureProb (preparedAAState X j) S
  let t := Real.pi / (M : ℝ)
  let law := aeLaw M X j S hX hM
  let good := fun z => |aeEstimate M z - p| ≤
    2 * Real.pi * Real.sqrt (p * (1 - p)) / (M : ℝ) + Real.pi ^ 2 / (M : ℝ) ^ 2
  have hp : 0 ≤ p := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hsuccess : 8 / Real.pi ^ 2 ≤ mass law good :=
    (prepared_ae_bhmt_error_and_endpoints M hM X j S hX).1
  have hconst : (2 / 3 : ℝ) ≤ 8 / Real.pi ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
    nlinarith [pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 2]
  have hbad := mass_complement law good
  have hone : mass law (fun z => ¬ good z) ≤ 1 / 3 := by linarith [hconst.trans hsuccess]
  apply le_trans _ hone
  apply mass_mono law
  intro z hfail hg
  have hq : 0 ≤ aeEstimate M z := sq_nonneg _
  have hd : |aeEstimate M z - p| ≤ 2 * t * Real.sqrt (p * (1 - p)) + t ^ 2 :=
    hg.trans (le_of_eq (by dsimp [t]; ring))
  have hclose := sqrt_error_from_bhmt hp hq (div_nonneg Real.pi_pos.le hm.le) hd
  change 3 * Real.pi / (M : ℝ) < |Real.sqrt (aeEstimate M z) - Real.sqrt p| at hfail
  exact not_lt_of_ge (by rw [mul_div_assoc]; exact hclose) hfail

/-- The median of 101 independent copies of the actual counter law has
failure mass at most 0.01. If the phase-resolution radius is strictly
less than `eps`, this is failure for the strict source amplitude target. -/
theorem prepared_ae_median_amplitude_failure (M : ℕ) (hM : 2 ≤ M)
    (X : Matrix I I ℂ) (j : I) (S : Finset I) (hX : X ∈ Matrix.unitaryGroup I ℂ)
    (eps : ℝ) (heps : 3 * Real.pi / (M : ℝ) < eps) :
    (aeLaw M X j S hX hM).probEvent (fun ω : Fin (2 * 50 + 1) → Fin M =>
      eps ≤ |sortedBlockMedian 50 (fun k => Real.sqrt (aeEstimate M (ω k))) -
        Real.sqrt (MeasureProb (preparedAAState X j) S)|) ≤ 1 / 100 := by
  let law := aeLaw M X j S hX hM
  let radius := 3 * Real.pi / (M : ℝ)
  have hr : 0 ≤ radius := by dsimp [radius]; positivity
  have hb := sorted_median_failure_general_delta law (fun z => Real.sqrt (aeEstimate M z)) 50
    (Real.sqrt (MeasureProb (preparedAAState X j) S)) radius (1 / 3)
    hr (by norm_num) (by norm_num) (prepared_ae_single_amplitude_failure M hM X j S hX)
  have hbase : 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) ≤ 19 / 20 := by
    have hroot := Real.sqrt_le_sqrt (show (1 / 3 : ℝ) * (1 - 1 / 3) ≤ (19 / 40) ^ 2 by norm_num)
    rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 19 / 40)] at hroot
    linarith
  refine le_trans ?_ (hb.trans ?_)
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ω hω
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heps.trans_le (Finset.mem_filter.mp hω).2⟩
    · intro ω _ _
      exact Finset.prod_nonneg (fun k _ => law.nonneg (ω k))
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase (2 * 50 + 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by norm_num)

/-- Choosing a phase counter for positive tolerance at most one needs
size at most `14/eps` and gives a radius strictly below `eps`. -/
theorem prepared_ae_counter_size (eps : ℝ) (heps : 0 < eps) (hOne : eps ≤ 1) :
    ∃ M : ℕ, 2 ≤ M ∧ 3 * Real.pi / (M : ℝ) < eps ∧ (M : ℝ) ≤ 14 / eps := by
  let N := ⌈12 / eps⌉₊
  let M := N + 1
  have hN : 12 / eps ≤ (N : ℝ) := Nat.le_ceil _
  have hN' : (N : ℝ) < 12 / eps + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNM : (M : ℝ) = (N : ℝ) + 1 := by simp [M]
  have hquot : (1 : ℝ) ≤ 12 / eps := (le_div_iff₀ heps).mpr (by linarith)
  have hM1 : (2 : ℝ) ≤ M := by linarith
  have hMp : (0 : ℝ) < M := by linarith
  have hstep : 12 < (M : ℝ) * eps := by
    apply (div_lt_iff₀ heps).mp
    linarith
  refine ⟨M, by exact_mod_cast hM1, (div_lt_iff₀ hMp).mpr ?_, (le_div_iff₀ heps).mpr ?_⟩
  · linarith [Real.pi_lt_four]
  · have hupper : (M : ℝ) < 12 / eps + 2 := by linarith
    nlinarith [(lt_div_iff₀ heps).mp (show (M : ℝ) - 2 < 12 / eps by linarith)]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
