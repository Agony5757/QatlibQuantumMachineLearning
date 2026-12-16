/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTStabilizer
public import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

/-!
# Orthogonal rotations of the physical Haar record

Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
uses every unitary rotation of the input's orthogonal complement.
These are restrictions of genuine ambient unitary rotations fixing
the input. The physical record law is invariant under the corresponding
Euclidean action on the retained coordinate states.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Matrix InnerProductSpace Submodule WithLp
open scoped InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The isometry of the L² sum that fixes the first factor and rotates the second factor. -/
def hkotRotateSecond (K : Submodule ℂ E) (S : Kᗮ ≃ₗᵢ[ℂ] Kᗮ) :
    WithLp 2 (K × Kᗮ) ≃ₗᵢ[ℂ] WithLp 2 (K × Kᗮ) := by
  let L := WithLp.linearEquiv 2 ℂ (K × Kᗮ)
  refine ⟨L.trans (((LinearEquiv.refl ℂ K).prodCongr S.toLinearEquiv).trans L.symm), ?_⟩
  intro x
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖x.fst‖ ^ 2 + ‖S x.snd‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2
  rw [S.norm_map]

/-- Extend an isometry of an orthogonal complement by the identity on the original subspace. -/
def hkotPerpRotate (K : Submodule ℂ E) [K.HasOrthogonalProjection] (S : Kᗮ ≃ₗᵢ[ℂ] Kᗮ) :
    E ≃ₗᵢ[ℂ] E :=
  K.orthogonalDecomposition.trans
    ((hkotRotateSecond K S).trans K.orthogonalDecomposition.symm)

/-- The extended isometry fixes the original subspace pointwise. -/
theorem hkot_perp_rotate_fixes (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (S : Kᗮ ≃ₗᵢ[ℂ] Kᗮ) (u : K) : hkotPerpRotate K S (u : E) = u := by
  let L := K.orthogonalDecomposition
  have h : L.symm (WithLp.toLp 2 (u, (0 : Kᗮ))) = (u : E) := by
    change (u : E) + (0 : Kᗮ) = (u : E)
    simp
  have hL : L (u : E) = WithLp.toLp 2 (u, (0 : Kᗮ)) := by rw [← h, L.apply_symm_apply]
  change L.symm (hkotRotateSecond K S (L (u : E))) = (u : E)
  rw [hL]
  have hS : hkotRotateSecond K S (WithLp.toLp 2 (u, (0 : Kᗮ))) =
      WithLp.toLp 2 (u, (0 : Kᗮ)) := by
    change WithLp.toLp 2 (u, S 0) = _
    rw [map_zero]
  rw [hS, h]

/-- On the orthogonal complement, the extension acts by the prescribed isometry. -/
theorem hkot_perp_rotate_on_orthogonal (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (S : Kᗮ ≃ₗᵢ[ℂ] Kᗮ) (u : Kᗮ) : hkotPerpRotate K S (u : E) = (S u : E) := by
  let L := K.orthogonalDecomposition
  have h (w : Kᗮ) : L.symm (WithLp.toLp 2 ((0 : K), w)) = (w : E) := by
    change (0 : K) + (w : E) = (w : E)
    simp
  have hL : L (u : E) = WithLp.toLp 2 ((0 : K), u) := by rw [← h u, L.apply_symm_apply]
  change L.symm (hkotRotateSecond K S (L (u : E))) = (S u : E)
  rw [hL]
  exact h (S u)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A Euclidean isometry on the complex coordinates is implemented by a unitary matrix
on the actual pure-state register. -/
theorem hkot_isometry_unitary_gate (T : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I) :
    ∃ U : Matrix.unitaryGroup I ℂ, ∀ z : QState I,
      ApplyGate (U : Matrix I I ℂ) z = WithLp.ofLp (T (WithLp.toLp 2 z)) := by
  let U : Matrix I I ℂ := Matrix.toEuclideanLin.symm T.toLinearEquiv.toLinearMap
  have hU : U ∈ Matrix.unitaryGroup I ℂ :=
    T.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun I ℂ) (EuclideanSpace.basisFun I ℂ)
  refine ⟨⟨U, hU⟩, fun z => ?_⟩
  have hmap : Matrix.toEuclideanLin U = T.toLinearEquiv.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  have hz := congrArg (fun L : EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I =>
    WithLp.ofLp (L (WithLp.toLp 2 z))) hmap
  exact hz

/-- The actual law of independent Haar observations is invariant after lifting a
Euclidean isometry which fixes the input to physical gates. -/
theorem hkot_haar_record_isometry (k : I) (ψ : QState I) (hψ : Normalized ψ)
    (T : EuclideanSpace ℂ I ≃ₗᵢ[ℂ] EuclideanSpace ℂ I)
    (hfix : T (WithLp.toLp 2 ψ) = WithLp.toLp 2 ψ) (N : ℕ) :
    Measure.map (fun r : Fin N → QState I => fun i => WithLp.ofLp (T (WithLp.toLp 2 (r i))))
      (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)) =
      Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ) := by
  obtain ⟨U, hU⟩ := hkot_isometry_unitary_gate T
  have hU' : (U : Matrix I I ℂ)ᴴ ∈ Matrix.unitaryGroup I ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem U.property
  let V : Matrix.unitaryGroup I ℂ := ⟨(U : Matrix I I ℂ)ᴴ, hU'⟩
  have hV : (V : Matrix I I ℂ)ᴴ = (U : Matrix I I ℂ) :=
    Matrix.conjTranspose_conjTranspose _
  have hVfix : ApplyGate (V : Matrix I I ℂ)ᴴ ψ = ψ := by rw [hV, hU ψ, hfix]
  have hr := hkot_haar_record_stabilizer k ψ hψ V hVfix N
  rw [hV] at hr
  simpa only [hU] using hr

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
