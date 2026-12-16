/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPhaseTop

@[expose] public section

/-!
# Input-independent projective top output on good records

The mathematical output of the spectral part of Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
can be represented by the top rank-one projector. The output choice
depends on the estimated matrix and a fixed unit witness. On a good
record it is continuous, irrespective of the phase used for the
analysis, and covariant under all rotations fixing the input.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace Submodule ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The projector of a normalized vector is unchanged by a unit complex phase. -/
theorem hkot_rankOne_unit_phase (x : E) (c : ℂ) (hc : ‖c‖ = 1) :
    rankOne ℂ (c • x) (c • x) = rankOne ℂ x x := by
  have hone : conj c * c = 1 := by rw [Complex.conj_mul', hc]; norm_num
  ext v : 1
  simp only [rankOne_apply, inner_smul_left, smul_smul]
  rw [mul_right_comm, hone, one_mul]

/-- The rank-one operator constructed from a vector varies continuously. -/
theorem hkot_rankOne_continuous : Continuous (fun x : E => rankOne ℂ x x) := by
  simpa only [toSpanSingletonLIE_apply, rankOne_def'] using
    ((toSpanSingletonLIE ℂ E).continuous.clm_comp (innerSL ℂ).continuous)

variable [FiniteDimensional ℂ E]

/-- The projective spectral output uses only the estimate and a fixed witness that the
underlying unit sphere is nonempty. -/
def hkotTopProjector (A : E →L[ℂ] E) (hA : A.IsSymmetric)
    (u : E) (hu : ‖u‖ = 1) : E →L[ℂ] E :=
  let v := Classical.choose (hkot_top_eigenvector_exists A hA u hu)
  rankOne ℂ v v

/-- On each good record the estimate-only projector is the projector of the positively
aligned top eigenvector used in the analysis. -/
theorem hkot_top_projector_on_good (ψ : E) (hψ : ‖ψ‖ = 1) (A : HkotGoodOperator ψ)
    (u : E) (hu : ‖u‖ = 1) :
    hkotTopProjector A.val A.property.1 u hu =
      rankOne ℂ (hkotGoodTop ψ hψ A : E) (hkotGoodTop ψ hψ A : E) := by
  let v : E := Classical.choose (hkot_top_eigenvector_exists A.val A.property.1 u hu)
  obtain ⟨lam, hv, heig, htop⟩ :=
    Classical.choose_spec (hkot_top_eigenvector_exists A.val A.property.1 u hu)
  let w : E := hkotGoodTop ψ hψ A
  have hw := hkot_good_top_spec ψ hψ A
  have hwEig := (hkot_good_top_positive ψ hψ A).2
  have hvQ : (inner ℂ v (A.val v)).re = lam := hkot_real_inner_of_unit_eigen A.val hv heig
  have hwQ : (inner ℂ w (A.val w)).re = lam := by
    apply le_antisymm (htop w hw.1)
    rw [← hvQ]
    exact hw.2.2.2 v hv
  change A.val w = ((inner ℂ w (A.val w)).re : ℂ) • w at hwEig
  rw [hwQ] at hwEig
  have hE := hkot_good_top_eigenspace A.val ψ v lam hψ hv heig htop A.property.2
  have hwE : w ∈ Module.End.eigenspace A.val.toLinearMap (lam : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr hwEig
  rw [hE] at hwE
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwE
  have hc1 : ‖c‖ = 1 := by
    have hv' : ‖v‖ = 1 := hv
    have hw' : ‖w‖ = 1 := hw.1
    have hnorm := congrArg norm hc
    simpa only [norm_smul, hv', mul_one, hw'] using hnorm
  change rankOne ℂ v v = rankOne ℂ w w
  rw [← hc, hkot_rankOne_unit_phase v c hc1]

/-- The estimate-only spectral output is continuous on the good operator domain. -/
theorem hkot_top_projector_continuous_good (ψ : E) (hψ : ‖ψ‖ = 1) (u : E) (hu : ‖u‖ = 1) :
    Continuous (fun A : HkotGoodOperator ψ => hkotTopProjector A.val A.property.1 u hu) := by
  simp_rw [hkot_top_projector_on_good ψ hψ]
  exact hkot_rankOne_continuous.comp (continuous_subtype_val.comp (hkot_good_top_continuous ψ hψ))

/-- The projective output rotates with a conjugation between good operators fixing the input. -/
theorem hkot_top_projector_covariant_good (ψ : E) (hψ : ‖ψ‖ = 1)
    (A B : HkotGoodOperator ψ) (T : E ≃ₗᵢ[ℂ] E) (hfix : T ψ = ψ)
    (hrot : ∀ x, B.val (T x) = T (A.val x)) (u : E) (hu : ‖u‖ = 1) (x : E) :
    hkotTopProjector B.val B.property.1 u hu (T x) = T (hkotTopProjector A.val A.property.1 u hu x) := by
  rw [hkot_top_projector_on_good ψ hψ B, hkot_top_projector_on_good ψ hψ A,
    hkot_good_top_covariant ψ hψ A B T hfix hrot]
  simp only [rankOne_apply, T.inner_map_map, map_smul]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
