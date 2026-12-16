/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTSuccessUpdate

@[expose] public section

/-!
# Updating a unitary estimate from a classical record

Algorithm 1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
queries the powered residual formed by the unknown oracle and the current
classical estimate. This file relates that actual residual to its phase-aligned
analysis and constructs the physical estimate sequence from the observed
coarse estimates.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.OperatorErrors.OperatorError

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {D : ℕ}

/-- On a successful coarse observation of the actual powered residual, the updated
classical estimate has projective error at most twice the coarse tolerance over the power. -/
theorem hkot_stage_update_success (hD : 0 < D)
    (Z V U : Matrix (Fin D) (Fin D) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin D) ℂ) (p : ℕ) (hp : 0 < p) (update : HKOTUpdate U p)
    (c : ℝ) (hc : c ≤ 1 / 200)
    (hprev : projectiveOperatorError Z V ≤ 1 / (16 * (p : ℝ)))
    (hgood : projectiveOperatorError ((Z * Vᴴ) ^ p) U ≤ c) :
    projectiveOperatorError Z (update.root * V) ≤ (2 / (p : ℝ)) * c := by
  obtain ⟨ζ, hζ, hprior⟩ := (projective_operator_error_le_iff _ _ _).1 hprev
  have hζstar : ‖star ζ‖ = 1 := by simpa only [norm_star] using hζ
  have hcancel : star ζ * ζ = 1 := by
    rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hζ]
    norm_num
  have hcancel' : ζ * star ζ = 1 := (mul_comm _ _).trans hcancel
  have hVL : Vᴴ * V = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hV.1
  have hVR : V * Vᴴ = 1 := by simpa only [Matrix.star_eq_conjTranspose] using hV.2
  have hVh : Vᴴ ∈ Matrix.unitaryGroup (Fin D) ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hV
  let X := star ζ • (Z * Vᴴ)
  have hX : X ∈ Matrix.unitaryGroup (Fin D) ℂ := phase_smul_mem_unitary hζstar (mul_mem hZ hVh)
  have hXdiff : X - 1 = star ζ • ((Z - ζ • V) * Vᴴ) := by
    simp only [X, sub_mul, smul_mul_assoc, smul_sub, hVR, smul_smul, hcancel, one_smul]
  have hXnear : ‖X - 1‖ ≤ 1 / (16 * (p : ℝ)) := by
    rw [hXdiff, norm_smul, hζstar, one_mul, CStarRing.norm_mul_mem_unitary _ hVh]
    exact hprior
  have hXgood : projectiveOperatorError (X ^ p) U ≤ c := by
    obtain ⟨ω, hω, herr⟩ := (projective_operator_error_le_iff _ _ _).1 hgood
    apply (projective_operator_error_le_iff _ _ _).2
    refine ⟨(star ζ) ^ p * ω, by simp [hζ, hω], ?_⟩
    change ‖(star ζ • (Z * Vᴴ)) ^ p - ((star ζ) ^ p * ω) • U‖ ≤ c
    rw [smul_pow, ← smul_smul, ← smul_sub, norm_smul, norm_pow, hζstar, one_pow, one_mul]
    exact herr
  obtain ⟨t, ht, hterr⟩ := (projective_operator_error_le_iff _ _ _).1
    (hkot_centered_root_success hD X U hX hU p hp update c hc hXnear hXgood)
  apply (projective_operator_error_le_iff _ _ _).2
  refine ⟨ζ * t, by simp [hζ, ht], ?_⟩
  have heq : Z - (ζ * t) • (update.root * V) = ζ • ((X - t • update.root) * V) := by
    simp only [X, sub_mul, smul_mul_assoc, smul_sub, mul_assoc, hVL, mul_one, smul_smul,
      hcancel', one_smul]
  rw [heq, norm_smul, hζ, one_mul, CStarRing.norm_mul_mem_unitary _ hV]
  exact hterr

/-- The estimate along one record. At stage j the update uses only the value at j and
the previous estimate, and the query to the effective oracle is raised to power 2^j. -/
noncomputable def hkotRecordEstimate
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) :
    ℕ → Matrix.unitaryGroup (Fin D) ℂ
  | 0 => 1
  | j + 1 =>
    let U := record j
    let update := hkotUpdate U.val U.property (2 ^ j) (by positivity)
    ⟨update.root, update.root_unitary⟩ * hkotRecordEstimate record j

/-- The exact ordinary-forward oracle for a stage on this record. -/
noncomputable def hkotRecordOracle (Z : Matrix (Fin D) (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (j : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  (Z * (hkotRecordEstimate record j).valᴴ) ^ (2 ^ j : ℕ)

/-- A stage is successful when the physical coarse estimate is within the source
coarse tolerance of the actual powered residual. -/
def HKOTRecordGood (Z : Matrix (Fin D) (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (j : ℕ) : Prop :=
  projectiveOperatorError (hkotRecordOracle Z record j) (record j).val ≤ 1 / 200

/-- The first stage has power one. It reproduces the coarse estimate up to a phase
regardless of the initial error to the identity. -/
theorem hkot_record_first_error (Z : Matrix (Fin D) (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (hgood : HKOTRecordGood Z record 0) :
    projectiveOperatorError Z (hkotRecordEstimate record 1).val ≤ 1 / 200 := by
  let U := record 0
  let update := hkotUpdate U.val U.property 1 Nat.one_pos
  have hroot : update.root = update.phase • U.val := by simpa only [pow_one] using update.root_power
  have hgood' : projectiveOperatorError Z U.val ≤ 1 / 200 := by
    simpa [HKOTRecordGood, hkotRecordOracle, hkotRecordEstimate, U] using hgood
  obtain ⟨ω, hω, he⟩ := (projective_operator_error_le_iff _ _ _).1 hgood'
  have hcancel : star update.phase * update.phase = 1 := by
    rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      update.phase_norm]
    norm_num
  apply (projective_operator_error_le_iff _ _ _).2
  refine ⟨ω * star update.phase, by simp [hω, update.phase_norm], ?_⟩
  change ‖Z - (ω * star update.phase) • (update.root * (1 : Matrix (Fin D) (Fin D) ℂ))‖ ≤ _
  rw [mul_one, hroot, smul_smul, mul_assoc, hcancel, mul_one]
  exact he

/-- At every stage the change of the physical classical estimate is at most π/2^j,
even on failure records. -/
theorem hkot_record_step_radius (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (j : ℕ) :
    ‖(hkotRecordEstimate record (j + 1)).val - (hkotRecordEstimate record j).val‖ ≤
      Real.pi * (1 / 2 : ℝ) ^ j := by
  let U := record j
  let V := hkotRecordEstimate record j
  let update := hkotUpdate U.val U.property (2 ^ j) (by positivity)
  change ‖update.root * V.val - V.val‖ ≤ _
  rw [hkot_root_update_operator _ _ V.property]
  have h := update.root_global
  exact h.trans_eq (by
    push_cast
    rw [div_pow, one_pow]
    ring)

/-- Any fully successful prefix of positive length satisfies the shrinking dyadic
projective error invariant used by Algorithm 1. -/
theorem hkot_record_good_prefix (hD : 0 < D) (Z : Matrix (Fin D) (Fin D) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (record : ℕ → Matrix.unitaryGroup (Fin D) ℂ) (n : ℕ) (hn : 0 < n)
    (hgood : ∀ j < n, HKOTRecordGood Z record j) :
    projectiveOperatorError Z (hkotRecordEstimate record n).val ≤ (1 / 16 : ℝ) * (1 / 2) ^ n := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hn).elim
  | succ n ih =>
    cases n with
    | zero =>
      exact (hkot_record_first_error Z record (hgood 0 (by decide))).trans (by norm_num)
    | succ n =>
      let j := n + 1
      let U := record j
      let V := hkotRecordEstimate record j
      let update := hkotUpdate U.val U.property (2 ^ j) (by positivity)
      have hprior := ih (Nat.succ_pos _) (fun k hk => hgood k (by omega))
      have hpre : projectiveOperatorError Z V.val ≤ 1 / (16 * ((2 ^ j : ℕ) : ℝ)) := by
        refine hprior.trans_eq ?_
        push_cast
        rw [div_pow, one_pow]
        ring
      have hstage : projectiveOperatorError ((Z * V.valᴴ) ^ (2 ^ j : ℕ)) U.val ≤ 1 / 200 :=
        hgood j (by omega)
      have h := hkot_stage_update_success hD Z V.val U.val hZ V.property U.property (2 ^ j)
        (by positivity) update _ le_rfl hpre hstage
      change projectiveOperatorError Z (update.root * V.val) ≤ (1 / 16 : ℝ) * (1 / 2) ^ (j + 1)
      refine h.trans ?_
      push_cast
      rw [pow_succ, div_pow, one_pow]
      have hpos : 0 ≤ (1 : ℝ) / 2 ^ j := by positivity
      calc
        _ = (1 / 100 : ℝ) * (1 / 2 ^ j) := by ring
        _ ≤ (1 / 32 : ℝ) * (1 / 2 ^ j) := mul_le_mul_of_nonneg_right (by norm_num) hpos
        _ = _ := by ring

end Qatlib.Papers.AmpInvReqTang26.Reductions
