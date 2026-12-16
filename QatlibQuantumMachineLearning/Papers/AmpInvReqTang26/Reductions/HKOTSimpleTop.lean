/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTTopVector

@[expose] public section

/-!
# The unique top direction on good tomography records

In Proposition 2.2 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
a good Hermitian estimate has a simple largest eigenvalue. Its top
direction has a unique normalized representative whose overlap with the
input is positive real. The phase convention is for analyzing the
output and does not enter the estimation measurements.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace Submodule
open scoped InnerProductSpace ComplexConjugate

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The quadratic-form maximum of a unit eigenvector equals its real eigenvalue. -/
theorem hkot_real_inner_of_unit_eigen (A : E →L[ℂ] E) {v : E} {lam : ℝ}
    (hv : ‖v‖ = 1) (heig : A v = (lam : ℂ) • v) :
    (inner ℂ v (A v)).re = lam := by
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  norm_num

/-- An operator error strictly below one half forces every unit top eigenvector to have
nonzero overlap with the input. -/
theorem hkot_good_top_overlap_ne_zero (A : E →L[ℂ] E) (ψ v : E) (lam : ℝ)
    (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (heig : A v = (lam : ℂ) • v)
    (htop : ∀ w : E, ‖w‖ = 1 → (inner ℂ w (A w)).re ≤ lam)
    (hclose : ‖A - rankOne ℂ ψ ψ‖ < 1 / 2) :
    inner ℂ ψ v ≠ 0 := by
  let τ := ‖A - rankOne ℂ ψ ψ‖
  have hround := hkot_pure_top_rounding A ψ v lam τ hψ hv hclose.le heig htop (by
    rw [← hkot_rankOne_eq_starProjection ψ hψ])
  intro hzero
  rw [hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hround
  have hsq : τ ^ 2 < (1 / 2 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hclose (norm_nonneg _) (by decide)
  linarith

/-- A complex scalar multiple retains the same eigenvalue equation. -/
private theorem hkot_eigen_smul (A : E →L[ℂ] E) (u : E) (lam c : ℂ)
    (hu : A u = lam • u) : A (c • u) = lam • (c • u) := by
  rw [map_smul, hu, smul_smul, smul_smul, mul_comm c]

/-- The largest eigenspace of a good estimate is exactly the span of any of its unit top
eigenvectors. -/
theorem hkot_good_top_eigenspace (A : E →L[ℂ] E) (ψ v : E) (lam : ℝ)
    (hψ : ‖ψ‖ = 1) (hv : ‖v‖ = 1) (heig : A v = (lam : ℂ) • v)
    (htop : ∀ w : E, ‖w‖ = 1 → (inner ℂ w (A w)).re ≤ lam)
    (hclose : ‖A - rankOne ℂ ψ ψ‖ < 1 / 2) :
    Module.End.eigenspace A.toLinearMap (lam : ℂ) = ℂ ∙ v := by
  have hinner := hkot_good_top_overlap_ne_zero A ψ v lam hψ hv heig htop hclose
  apply le_antisymm
  · intro w hw
    have hwe : A w = (lam : ℂ) • w := Module.End.mem_eigenspace_iff.mp hw
    let c := inner ℂ ψ w / inner ℂ ψ v
    let u := w - c • v
    have huEig : A u = (lam : ℂ) • u := by
      change A (w - c • v) = (lam : ℂ) • (w - c • v)
      rw [map_sub, hwe, hkot_eigen_smul A v _ c heig, smul_sub]
    have huOrth : inner ℂ ψ u = 0 := by
      dsimp [u, c]
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hinner, sub_self]
    have hu0 : u = 0 := by
      by_contra hu
      have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let z := (‖u‖ : ℂ)⁻¹ • u
      have hz : ‖z‖ = 1 := by
        dsimp [z]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn,
          inv_mul_cancel₀ hn.ne']
      have hzEig : A z = (lam : ℂ) • z := hkot_eigen_smul A u _ _ huEig
      have hzOrth : inner ℂ ψ z = 0 := by simp only [z, inner_smul_right, huOrth, mul_zero]
      exact (hkot_good_top_overlap_ne_zero A ψ z lam hψ hz hzEig htop hclose) hzOrth
    exact Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp hu0).symm⟩
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr heig)

/-- The closed conditions defining an input-phase-aligned unit top direction. On a good
operator they force a strictly positive real input overlap. -/
def hkotPositiveTop (A : E →L[ℂ] E) (ψ v : E) : Prop :=
  ‖v‖ = 1 ∧ (inner ℂ ψ v).im = 0 ∧ 0 ≤ (inner ℂ ψ v).re ∧
    ∀ w : E, ‖w‖ = 1 → (inner ℂ w (A w)).re ≤ (inner ℂ v (A v)).re

variable [FiniteDimensional ℂ E]

/-- A maximizer of the real quadratic form on the unit sphere of a symmetric operator
is an eigenvector with that quadratic value. -/
theorem hkot_unit_maximizer_eigen (A : E →L[ℂ] E) (hA : A.IsSymmetric) (v : E)
    (hv : ‖v‖ = 1)
    (htop : ∀ w : E, ‖w‖ = 1 → (inner ℂ w (A w)).re ≤ (inner ℂ v (A v)).re) :
    A v = ((inner ℂ v (A v)).re : ℂ) • v := by
  let : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  have hmax : IsMaxOn A.reApplyInnerSelf (Metric.sphere (0 : E) ‖v‖) v := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right, hv] using hw
    have h := htop w hw1
    rw [← hA.apply_clm w w, ← hA.apply_clm v v] at h
    exact h
  have heig := hA.isSelfAdjoint.eq_smul_self_of_isLocalExtrOn (Or.inr hmax.isLocalMaxOn)
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    hv, one_pow, div_one, hA.apply_clm v v] at heig
  exact heig

/-- On the good-operator domain there is a unique phase-aligned unit top direction.
The weak inequality in the defining phase condition is strict automatically. -/
theorem hkot_good_positive_top_unique (A : E →L[ℂ] E) (ψ : E) (hA : A.IsSymmetric)
    (hψ : ‖ψ‖ = 1) (hclose : ‖A - rankOne ℂ ψ ψ‖ < 1 / 2) :
    ∃! v : E, hkotPositiveTop A ψ v := by
  obtain ⟨v, lam, hv, heig, htop⟩ := hkot_top_eigenvector_exists A hA ψ hψ
  let a := inner ℂ ψ v
  have ha : a ≠ 0 := hkot_good_top_overlap_ne_zero A ψ v lam hψ hv heig htop hclose
  have han : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have haC : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast han.ne'
  let θ : ℂ := conj a / (‖a‖ : ℂ)
  let u := θ • v
  have hθ : ‖θ‖ = 1 := by
    dsimp [θ]
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos han,
      div_self han.ne']
  have hu : ‖u‖ = 1 := by rw [show u = θ • v from rfl, norm_smul, hθ, hv, one_mul]
  have huEig : A u = (lam : ℂ) • u := hkot_eigen_smul A v _ θ heig
  have huQ : (inner ℂ u (A u)).re = lam := hkot_real_inner_of_unit_eigen A hu huEig
  have huInner : inner ℂ ψ u = (‖a‖ : ℂ) := by
    rw [show u = θ • v from rfl, inner_smul_right]
    change (conj a / (‖a‖ : ℂ)) * a = _
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    field_simp
  refine ⟨u, ⟨hu, by rw [huInner, Complex.ofReal_im], by rw [huInner, Complex.ofReal_re]; exact han.le,
    fun w hw => huQ ▸ htop w hw⟩, ?_⟩
  intro w hw
  obtain ⟨hw1, hwIm, hwRe, hwtop⟩ := hw
  have hwQ : (inner ℂ w (A w)).re = lam := by
    apply le_antisymm (htop w hw1)
    rw [← huQ]
    exact hwtop u hu
  have hwEig := hkot_unit_maximizer_eigen A hA w hw1 hwtop
  rw [hwQ] at hwEig
  have hE := hkot_good_top_eigenspace A ψ u lam hψ hu huEig htop hclose
  have hwE : w ∈ Module.End.eigenspace A.toLinearMap (lam : ℂ) :=
    Module.End.mem_eigenspace_iff.mpr hwEig
  rw [hE] at hwE
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwE
  have hcNorm : ‖c‖ = 1 := by
    have hwNorm := congrArg norm hc
    simpa only [norm_smul, hu, mul_one, hw1] using hwNorm
  have hmul : inner ℂ ψ w = c * (‖a‖ : ℂ) := by rw [← hc, inner_smul_right, huInner]
  have hcIm : c.im = 0 := by
    have h := congrArg Complex.im hmul
    rw [hwIm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at h
    exact (mul_eq_zero.mp h.symm).resolve_right han.ne'
  have hcRe : 0 ≤ c.re := by
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hwRe
    exact nonneg_of_mul_nonneg_left hwRe han
  have hcReal : c = (c.re : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re _).symm
    · rw [Complex.ofReal_im, hcIm]
  have hcOne : c = 1 := by
    rw [hcReal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcRe] at hcNorm
    rw [hcReal, hcNorm, Complex.ofReal_one]
  simpa only [hcOne, one_smul] using hc.symm

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
