/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.TomographyPhaseError
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTLocalPower
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTRootRadius

@[expose] public section

/-!
# Phase-centered updates of the learned unitary

In Algorithm 1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
the coarse estimate is only specified up to a phase. The update chooses a
phase making that estimate closest to the identity, then takes a spectral
root. The choice is based on the classical estimate alone. Aligning that
root by a scalar phase in the proof yields the success recurrence using
the operator norm.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {D : ℕ}

/-- Multiplying a unitary matrix by a scalar of modulus one preserves unitarity. -/
theorem phase_smul_mem_unitary {z : ℂ} (hz : ‖z‖ = 1)
    {U : Matrix (Fin D) (Fin D) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) :
    z • U ∈ Matrix.unitaryGroup (Fin D) ℂ := by
  have hcancel : star z * z = 1 := by
    rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hId : Uᴴ * U = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hU.1
  apply Matrix.mem_unitaryGroup_iff'.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, smul_mul_assoc,
    mul_smul_comm, smul_smul, hcancel, one_smul, hId]

/-- A phase-centered update records the chosen phase and the resulting spectral root. -/
structure HKOTUpdate (U : Matrix (Fin D) (Fin D) ℂ) (p : ℕ) where
  phase : ℂ
  phase_norm : ‖phase‖ = 1
  center_dist : ‖1 - phase • U‖ = projectiveOperatorError 1 U
  root : Matrix (Fin D) (Fin D) ℂ
  root_unitary : root ∈ Matrix.unitaryGroup (Fin D) ℂ
  root_power : root ^ p = phase • U
  root_global : ‖root - 1‖ ≤ Real.pi / (p : ℝ)
  root_local : ‖root - 1‖ ≤ (2 / (p : ℝ)) * ‖phase • U - 1‖

/-- The phase choice and spectral root require only the observed estimate and the stage power. -/
noncomputable def hkotUpdate (U : Matrix (Fin D) (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (p : ℕ) (hp : 0 < p) : HKOTUpdate U p :=
  Classical.choice (by
    obtain ⟨φ, hφ, hmin⟩ := projective_operator_error_attained (1 : Matrix (Fin D) (Fin D) ℂ) U
    obtain ⟨R, hR, hpow, hglobal, hlocal⟩ :=
      hkot_spectral_root_radius (φ • U) (phase_smul_mem_unitary hφ hU) p hp
    exact ⟨⟨φ, hφ, hmin, R, hR, hpow, hglobal, hlocal⟩⟩)

/-- A coarse estimate of a powered near-identity residual yields a root of projective
error at most twice the coarse error divided by the power. The small radii include the
phase correction used only in the proof. -/
theorem hkot_centered_root_success (hD : 0 < D)
    (X U : Matrix (Fin D) (Fin D) ℂ) (hX : X ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (p : ℕ) (hp : 0 < p)
    (update : HKOTUpdate U p) (c : ℝ) (hc : c ≤ 1 / 200)
    (hXnear : ‖X - 1‖ ≤ 1 / (16 * (p : ℝ)))
    (hgood : projectiveOperatorError (X ^ p) U ≤ c) :
    projectiveOperatorError X update.root ≤ (2 / (p : ℝ)) * c := by
  let : NeZero D := ⟨hD.ne'⟩
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  let W := update.phase • U
  have hW : W ∈ Matrix.unitaryGroup (Fin D) ℂ := phase_smul_mem_unitary update.phase_norm hU
  obtain ⟨ω, hω, hωerr⟩ := (projective_operator_error_le_iff _ _ _).mp hgood
  have hXpow : ‖X ^ p - 1‖ ≤ 1 / 16 := by
    have h := l2_norm_pow_sub_pow_le X 1 (l2_norm_unitary_le_one hX) l2_norm_one_le p
    rw [one_pow] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hXnear hpR.le).trans_eq (by field_simp))
  have hcenterError : ‖W - 1‖ ≤ c + 1 / 16 := by
    rw [norm_sub_rev W 1, update.center_dist]
    apply (projective_operator_error_le_iff _ _ _).mpr
    refine ⟨ω, hω, ?_⟩
    have htri := dist_triangle (1 : Matrix (Fin D) (Fin D) ℂ) (X ^ p) (ω • U)
    simp only [dist_eq_norm, norm_sub_rev (1 : Matrix (Fin D) (Fin D) ℂ) (X ^ p)] at htri
    linarith only [htri, hXpow, hωerr]
  let φ := ω * star update.phase
  have hφ : ‖φ‖ = 1 := by simp [φ, hω, update.phase_norm]
  have hcancel : star update.phase * update.phase = 1 := by
    rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq, update.phase_norm]
    norm_num
  have hφW : φ • W = ω • U := by
    simp only [φ, W, smul_smul, mul_assoc, hcancel, mul_one]
  have hφnear : ‖φ - 1‖ ≤ 2 * c + 1 / 8 := by
    have heq : ‖φ • W - W‖ = ‖φ - 1‖ := by
      rw [show φ • W - W = (φ - 1) • W by simp [sub_smul],
        norm_smul, CStarRing.norm_of_mem_unitary hW, mul_one]
    have htri := dist_triangle (φ • W) (X ^ p) W
    have htri' := dist_triangle (X ^ p) (1 : Matrix (Fin D) (Fin D) ℂ) W
    simp only [dist_eq_norm] at htri
    rw [heq, hφW, norm_sub_rev (ω • U) (X ^ p)] at htri
    simp only [dist_eq_norm, norm_sub_rev (1 : Matrix (Fin D) (Fin D) ℂ) W] at htri'
    linarith only [htri, htri', hXpow, hωerr, hcenterError]
  obtain ⟨t, ht, htp, htd⟩ := unit_phase_root_radius φ hφ p hp
  have hT : t • update.root ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    phase_smul_mem_unitary ht update.root_unitary
  have hTpow : (t • update.root) ^ p = ω • U := by
    rw [smul_pow, htp, update.root_power, ← hφW]
  have hTnear : ‖t • update.root - 1‖ ≤ 1 / (2 * (p : ℝ)) := by
    have htri := dist_triangle (t • update.root) (t • (1 : Matrix (Fin D) (Fin D) ℂ)) 1
    simp only [dist_eq_norm, ← smul_sub, norm_smul, ht, one_mul] at htri
    have hscalar : ‖t • (1 : Matrix (Fin D) (Fin D) ℂ) - 1‖ ≤ ‖t - 1‖ := by
      rw [show t • (1 : Matrix (Fin D) (Fin D) ℂ) - 1 = (t - 1) • 1 by simp [sub_smul],
        norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) l2_norm_one_le
    calc
      _ ≤ ‖update.root - 1‖ + ‖t - 1‖ := htri.trans (add_le_add (le_refl _) hscalar)
      _ ≤ (2 / (p : ℝ)) * ((c + 1 / 16) + (2 * c + 1 / 8)) := by
        rw [mul_add]
        exact add_le_add (update.root_local.trans
          (mul_le_mul_of_nonneg_left hcenterError (by positivity)))
          (htd.trans (mul_le_mul_of_nonneg_left hφnear (by positivity)))
      _ ≤ _ := by
        rw [div_mul_eq_mul_div, show 1 / (2 * (p : ℝ)) = (1 / 2) / (p : ℝ) by ring]
        apply div_le_div_of_nonneg_right _ hpR.le
        linarith only [hc]
  have hlower := unitary_power_local_lower X (t • update.root) hX hT p hp
    (hXnear.trans (by
      rw [show 1 / (16 * (p : ℝ)) = (1 / 16) / (p : ℝ) by ring,
        show 1 / (2 * (p : ℝ)) = (1 / 2) / (p : ℝ) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hpR.le)) hTnear
  rw [hTpow] at hlower
  apply (projective_operator_error_le_iff _ _ _).mpr
  refine ⟨t, ht, ?_⟩
  have h := hlower.trans hωerr
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hpR).2 (by linarith only [h])

end Qatlib.Papers.AmpInvReqTang26.Reductions
