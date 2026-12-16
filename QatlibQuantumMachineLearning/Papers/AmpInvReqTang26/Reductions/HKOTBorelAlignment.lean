/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTBorelOptimizer

@[expose] public section

/-!
# Accuracy of the Borel column estimate

On the good records from HKOT Proposition 2.2 the top eigenspace is
one-dimensional. The Borel choice of its normalized vector therefore
changes only its allowed column phase. The nearest-unitary rule still
gives the prescribed operator error of the original trial.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The Borel and previously selected unit vectors agree up to a phase on the actual
simple-top spectral domain. -/
theorem hkot_borel_record_top_phase (k : Fin D) (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (r : HkotGoodRecord ψ N) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ hkotBorelRecordVector k r.val = c • hkotRecordTopVector k r.val := by
  let A := gkktEstimate r.val
  let w : Vec := WithLp.toLp 2 (Ket k)
  have hw : ‖w‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec (Ket k)).mp (normalized_ket k)
  let u := hkotRecordTopVector k r.val
  obtain ⟨lam, hu, heu, htop⟩ := Classical.choose_spec
    (hkot_top_eigenvector_exists A (gkkt_estimate_symmetric r.val) w hw)
  change ‖u‖ = 1 at hu
  change A u = (lam : ℂ) • u at heu
  let v := hkotBorelRecordVector k r.val
  have hv : ‖v‖ = 1 := (hkot_borel_record_vector_spec k r.val).1
  have hmax : ∀ t : Vec, ‖t‖ = 1 → (inner ℂ t (A t)).re ≤ (inner ℂ v (A v)).re :=
    (hkot_borel_record_vector_spec k r.val).2
  have hev := hkot_unit_maximizer_eigen A (gkkt_estimate_symmetric r.val) v hv hmax
  have hlam : (inner ℂ v (A v)).re = lam := by
    refine le_antisymm (htop v hv) ?_
    rw [← hkot_real_inner_of_unit_eigen A hu heu]
    exact hmax u hu
  have heig := hkot_good_top_eigenspace A (WithLp.toLp 2 ψ) u lam
    ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ) hu heu htop r.property
  have hmem : v ∈ Module.End.eigenspace A.toLinearMap (lam : ℂ) := by
    rw [Module.End.mem_eigenspace_iff]
    rw [hlam] at hev
    exact hev
  rw [heig] at hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, by simpa only [norm_smul, hu, hv, mul_one] using congrArg norm hc, hc.symm⟩

/-- The observable Borel trial output satisfies the same diagonal-phase approximation as
SVD rounding on the existing good event. -/
theorem hkot_borel_trial_aligned (k : Fin D) (ψ : Fin D → QState (Fin D))
    (hψ : ∀ i, Normalized (ψ i)) (hZ : hkotColumnMatrix ψ ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (r : Fin D → (Fin N → QState (Fin D)) × QState J) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : ε₀ < 1)
    (hgood : ∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε₀ / 2)
    (hW : ‖hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
      (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))‖ ≤ 40) :
    ∃ phase : Fin D → ℂ, (∀ i, ‖phase i‖ = 1) ∧
      ‖(hkotBorelTrialEstimate k (fun i => (r i).1) : Mat) -
        hkotColumnMatrix ψ * diagonal phase‖ ≤ 82 * Real.sqrt ε₀ := by
  classical
  let Z := hkotColumnMatrix ψ
  let R := (hkotBorelTrialEstimate k (fun i => (r i).1) : Mat)
  let U := hkotTrialMatrix k (fun i => (r i).1)
  let V := hkotColumnMatrix (fun i => WithLp.ofLp (hkotBorelRecordVector k (r i).1))
  obtain ⟨p, hp, hdist⟩ := hkot_record_matrix_aligned k ψ hψ hZ e r hε₀ hε₁ hgood hW
  change ‖U - Z * diagonal p‖ ≤ _ at hdist
  have hsmall : Real.sqrt ε₀ / 2 < 1 / 2 := by
    have h := Real.sqrt_lt_sqrt hε₀ hε₁
    rw [Real.sqrt_one] at h
    linarith
  have hphase (i : Fin D) : ∃ c : ℂ, ‖c‖ = 1 ∧
      hkotBorelRecordVector k (r i).1 = c • hkotRecordTopVector k (r i).1 :=
    hkot_borel_record_top_phase k (ψ i) (hψ i) ⟨(r i).1, (hgood i).trans_lt hsmall⟩
  choose q hq hv using hphase
  have hV : V = U * diagonal q := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact (congrArg (fun a : Vec => a i) (hv j)).trans (mul_comm _ _)
  let phase (i : Fin D) := p i * q i
  have hunit (i : Fin D) : ‖phase i‖ = 1 := by dsimp only [phase]; rw [norm_mul, hp, hq, mul_one]
  let Y : Matrix.unitaryGroup (Fin D) ℂ :=
    ⟨Z * diagonal phase, mul_mem hZ (diagonal_mem_unitaryGroup phase hunit)⟩
  have heq : (Y : Mat) = (Z * diagonal p) * diagonal q := by
    change Z * diagonal phase = _
    rw [mul_assoc, Matrix.diagonal_mul_diagonal]
  have hdist' : ‖V - (Y : Mat)‖ ≤ 41 * Real.sqrt ε₀ := by
    rw [hV, heq, ← sub_mul, CStarRing.norm_mul_mem_unitary _ (diagonal_mem_unitaryGroup q hq)]
    exact hdist
  have hnear : ‖V - R‖ ≤ ‖V - (Y : Mat)‖ :=
    hkot_borel_trial_nearest k (fun i => (r i).1) Y
  have htri := dist_triangle R V (Y : Mat)
  simp only [dist_eq_norm] at htri
  rw [norm_sub_rev R V] at htri
  refine ⟨phase, hunit, ?_⟩
  change ‖R - (Y : Mat)‖ ≤ _
  linarith only [hdist', hnear, htri]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
