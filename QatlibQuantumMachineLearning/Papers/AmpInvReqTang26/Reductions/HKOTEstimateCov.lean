/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTMatrixTail

@[expose] public section

/-!
# Covariance of the physical tomography estimate

The proof of Proposition 2.2 in
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
uses rotation symmetry of the column estimate. The sample mean of
rank-one operators is covariant under the same action on every record,
and the rotated unit top eigendirections have the same top value.
-/

set_option autoImplicit false

open InnerProductSpace
open scoped BigOperators InnerProductSpace
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {D N : ℕ}

local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- Rotating every physical observation conjugates the actual least-squares estimator. -/
theorem hkot_estimator_rotation (T : Vec ≃ₗᵢ[ℂ] Vec)
    (r : Fin N → QState (Fin D)) (x : Vec) :
    gkktEstimate (fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))) (T x) =
      T (gkktEstimate r x) := by
  have hterm (v : QState (Fin D)) :
      gkktSampleTerm (WithLp.ofLp (T (WithLp.toLp 2 v))) (T x) =
        T (gkktSampleTerm v x) := by
    simp only [gkktSampleTerm, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      WithLp.toLp_ofLp, rankOne_apply, T.inner_map_map, map_sub, map_smul]
  simp only [gkktEstimate, smul_apply, sum_apply, hterm, map_smul, map_sum]

/-- Rotation carries a top eigendirection to a top eigendirection of the rotated record,
preserving the eigenvalue and the normalization. -/
theorem hkot_estimator_top_rotation (T : Vec ≃ₗᵢ[ℂ] Vec) (r : Fin N → QState (Fin D))
    (v : Vec) (lam : ℝ) (hv : ‖v‖ = 1) (heig : gkktEstimate r v = (lam : ℂ) • v)
    (htop : ∀ w : Vec, ‖w‖ = 1 → (inner ℂ w (gkktEstimate r w)).re ≤ lam) :
    let r' : Fin N → QState (Fin D) := fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))
    ‖T v‖ = 1 ∧ gkktEstimate r' (T v) = (lam : ℂ) • T v ∧
      ∀ w : Vec, ‖w‖ = 1 → (inner ℂ w (gkktEstimate r' w)).re ≤ lam := by
  intro r'
  refine ⟨(T.norm_map v).trans hv, ?_, ?_⟩
  · change gkktEstimate
      (fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))) (T v) = _
    rw [hkot_estimator_rotation, heig, map_smul]
  · intro w hw
    obtain ⟨u, rfl⟩ := T.surjective w
    change (inner ℂ (T u) (gkktEstimate
      (fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i)))) (T u))).re ≤ lam
    rw [hkot_estimator_rotation, T.inner_map_map]
    exact htop u ((T.norm_map u).symm.trans hw)

end Qatlib.Papers.AmpInvReqTang26.Reductions
