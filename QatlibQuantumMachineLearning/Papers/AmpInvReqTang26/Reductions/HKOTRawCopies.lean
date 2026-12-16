/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTMatrixTail
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTTopVector

@[expose] public section

/-!
# Copy budget and pure-state accuracy for the raw Haar tomography estimate

For Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
an explicit linear-in-dimension copy count yields the source's
infidelity and exponential failure targets. The estimate consumes one
copy for each physical Haar basis observation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

/-- The integer number of independent copies used in the raw pure tomography construction. -/
noncomputable def hkotRawCopyCount (D : ℕ) (ε : ℝ) : ℕ :=
  Nat.ceil (311296 * (D : ℝ) / ε)

/-- An explicit raw tomography copy count is positive and bounded by a universal constant times
D divided by the infidelity tolerance. -/
theorem hkot_raw_copy_count_bounds (D : ℕ) (hD : 0 < D) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    0 < hkotRawCopyCount D ε ∧
    311296 * (D : ℝ) / ε ≤ hkotRawCopyCount D ε ∧
    (hkotRawCopyCount D ε : ℝ) ≤ 311297 * (D : ℝ) / ε := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  let R := 311296 * (D : ℝ) / ε
  have hR : 0 < R := by dsimp [R]; positivity
  have hl : R ≤ (hkotRawCopyCount D ε : ℝ) := Nat.le_ceil R
  have hu : (hkotRawCopyCount D ε : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
  have hone : 1 ≤ (D : ℝ) / ε := (le_div_iff₀ hε).mpr (by linarith)
  refine ⟨by exact_mod_cast hR.trans_le hl, hl, hu.le.trans ?_⟩
  calc
    R + 1 ≤ R + (D : ℝ) / ε := add_le_add (le_refl _) hone
    _ = 311297 * (D : ℝ) / ε := by dsimp [R]; ring

/-- With that copy count, the genuine Haar sample estimate has operator error at most
sqrt ε / 2 except on an event of probability exp(−5D). -/
theorem hkot_raw_operator_failure (D : ℕ) (k : Fin D) (ψ : QState (Fin D))
    (hψ : Normalized ψ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let N := hkotRawCopyCount D ε
    (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)).real
      {r : Fin N → QState (Fin D) | Real.sqrt ε / 2 <
        ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖} ≤
      Real.exp (-5 * (D : ℝ)) := by
  intro N
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨hN, hcount, _⟩ := hkot_raw_copy_count_bounds D hD hε hε'
  have hb : 38 * (D : ℝ) ≤ (N : ℝ) * ε / 8192 := by
    have hmult := (div_le_iff₀ hε).mp hcount
    change 311296 * (D : ℝ) ≤ (N : ℝ) * ε at hmult
    linarith
  have hτ : Real.sqrt ε / 2 ≤ 1 := by
    have h := Real.sqrt_le_sqrt hε'
    rw [Real.sqrt_one] at h
    linarith
  refine (gkkt_haar_operator_failure_tail k ψ hψ hN (by positivity) hτ).trans ?_
  have he : (Real.sqrt ε / 2) ^ 2 = ε / 4 := by rw [div_pow, Real.sq_sqrt hε.le]; norm_num
  rw [he, show (17 : ℝ) ^ (2 * D) = Real.exp (↑(2 * D : ℕ) * Real.log 17) by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)],
    show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)],
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog₁₇ : Real.log 17 ≤ 16 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (17 : ℝ) by norm_num)
    linarith
  have hlog₂ : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ) by norm_num)
    linarith
  have h17 := mul_le_mul_of_nonneg_left hlog₁₇ (show 0 ≤ (2 : ℝ) * ↑D by positivity)
  push_cast
  nlinarith

/-- The operator-norm error of the estimator is a continuous real function of the observed
finite record. In particular its accuracy events are measurable. -/
theorem hkot_raw_operator_error_continuous {D N : ℕ} (ψ : QState (Fin D)) :
    Continuous (fun r : Fin N → QState (Fin D) =>
      ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖) := by
  have hLp : Continuous (fun v : QState (Fin D) => (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin D))) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin D => ℂ)).symm.continuous
  have hrank : Continuous (fun v : QState (Fin D) =>
      rankOne ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 v)) := by
    simpa only [Function.comp_apply, toSpanSingletonLIE_apply, rankOne_def'] using
      (((toSpanSingletonLIE ℂ (EuclideanSpace ℂ (Fin D))).continuous.comp hLp).clm_comp
        ((innerSL ℂ).continuous.comp hLp))
  have hterm : Continuous (gkktSampleTerm (D := D)) := by
    unfold gkktSampleTerm
    exact (hrank.const_smul (↑((D : ℝ) + 1) : ℂ)).sub continuous_const
  have hsum : Continuous (fun r : Fin N → QState (Fin D) => ∑ i, gkktSampleTerm (r i)) :=
    continuous_finsetSum _ (fun i _ => hterm.comp (continuous_apply i))
  change Continuous (fun r : Fin N → QState (Fin D) =>
    ‖(↑((N : ℝ)⁻¹) : ℂ) • (∑ i, gkktSampleTerm (r i)) -
      rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖)
  exact ((hsum.const_smul (↑((N : ℝ)⁻¹) : ℂ)).sub continuous_const).norm

/-- The raw operator-accuracy event has probability at least one minus exp(−5D)
under the actual physical Haar-record measure. -/
theorem hkot_raw_operator_good_mass (D : ℕ) (k : Fin D) (ψ : QState (Fin D))
    (hψ : Normalized ψ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    let N := hkotRawCopyCount D ε
    1 - Real.exp (-5 * (D : ℝ)) ≤
      (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)).real
        {r : Fin N → QState (Fin D) |
          ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖ ≤ Real.sqrt ε / 2} := by
  intro N
  let μ := gkktHaarMeasurementLaw ψ
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  let ν := Measure.pi (fun _ : Fin N => μ)
  let Err (r : Fin N → QState (Fin D)) :=
    ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖
  let B := {r | Real.sqrt ε / 2 < Err r}
  have hm : MeasurableSet B := measurableSet_lt measurable_const
    (hkot_raw_operator_error_continuous ψ).measurable
  have hcompl : {r | Err r ≤ Real.sqrt ε / 2} = Bᶜ := by
    ext r
    simp [B, not_lt]
  have hfail : ν.real B ≤ Real.exp (-5 * (D : ℝ)) :=
    hkot_raw_operator_failure D k ψ hψ hε hε'
  change _ ≤ ν.real {r | Err r ≤ Real.sqrt ε / 2}
  rw [hcompl, measureReal_compl hm, probReal_univ]
  linarith

/-- Every record attaining the raw operator accuracy admits a unit top-eigenvector estimate
with the required infidelity. -/
theorem hkot_raw_top_success {D N : ℕ} (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (r : Fin N → QState (Fin D)) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hgood : ‖gkktEstimate r - rankOne ℂ (WithLp.toLp 2 ψ) (WithLp.toLp 2 ψ)‖ ≤
      Real.sqrt ε / 2) :
    ∃ v : EuclideanSpace ℂ (Fin D), ‖v‖ = 1 ∧
      1 - ‖inner ℂ (WithLp.toLp 2 ψ) v‖ ^ 2 ≤ ε := by
  let w : EuclideanSpace ℂ (Fin D) := WithLp.toLp 2 ψ
  have hw : ‖w‖ = 1 := by
    have h : ‖w‖ ^ 2 = 1 := (EuclideanSpace.norm_sq_eq w).trans hψ
    nlinarith [norm_nonneg w]
  obtain ⟨v, lam, hv, heig, htop⟩ :=
    hkot_top_eigenvector_exists (gkktEstimate r) (gkkt_estimate_symmetric r) w hw
  exact ⟨v, hv, hkot_raw_top_vector_infidelity (gkktEstimate r) w v lam ε hw hv hε hε'
    heig htop hgood⟩

end Qatlib.Papers.AmpInvReqTang26.Reductions
