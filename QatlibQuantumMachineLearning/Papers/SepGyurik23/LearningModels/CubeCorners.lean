/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# Corner conditioning and the printed transition polynomial

[SepGyurik23], Appendix G, equations (49) and (58)–(64). An integral over
one corner retains its volume factor. The quadratic printed in (49) has
right endpoint value 1/(2γ); a cubic transition can join 0 and 1.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.SepGyurik23

open MeasureTheory Set Filter
open scoped Topology

/-- The inside branch printed in equation (49). -/
noncomputable def printedRamp (γ x : ℝ) : ℝ := (2*γ-x)*(γ+x)/(4*γ^3)

/-- The printed branch can join the right-hand plateau continuously only
for γ=1/2; the left endpoint evaluates to zero for every positive γ. -/
theorem ramp_endpoints (γ : ℝ) (hγ : 0 < γ) :
    printedRamp γ (-γ) = 0 ∧ printedRamp γ γ = 1/(2*γ) ∧
      ((Tendsto (printedRamp γ) (𝓝[<] γ) (𝓝 1)) ↔ γ = 1/2) := by
  have hc : Continuous (printedRamp γ) := by unfold printedRamp; fun_prop
  have he : printedRamp γ γ = 1/(2*γ) := by unfold printedRamp; field_simp; ring
  refine ⟨by simp [printedRamp], he, ?_⟩
  have hl : Tendsto (printedRamp γ) (𝓝[<] γ) (𝓝 (printedRamp γ γ)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  constructor
  · intro h
    have h1 := tendsto_nhds_unique hl h
    rw [he] at h1
    field_simp at h1
    linarith
  · rintro rfl
    rw [he] at hl
    norm_num at hl ⊢
    exact hl

/-- A cubic with flat joins attains both required plateau values and has
zero derivative at both endpoints for every positive transition width. -/
theorem cubic_ramp_joins (γ : ℝ) (hg : 0 < γ) :
    let g := fun x : ℝ => (2*γ-x)*(γ+x)^2/(4*γ^3)
    g (-γ) = 0 ∧ g γ = 1 ∧ HasDerivAt g 0 (-γ) ∧ HasDerivAt g 0 γ := by
  dsimp only
  have hg' : γ ≠ 0 := ne_of_gt hg
  refine ⟨by simp, by field_simp; ring, ?_, ?_⟩ <;>
    convert ((((hasDerivAt_const _ (2*γ)).sub (hasDerivAt_id _)).mul
      (((hasDerivAt_const _ γ).add (hasDerivAt_id _)).pow 2)).div_const (4*γ^3)) using 1
  all_goals simp
  all_goals ring

/-- A predictor which errs on one corner of the uniform interval has small
global mean absolute error but unit conditional mean error on that corner.
Endpoints have Lebesgue measure zero. -/
theorem global_corner_error :
    let cube := Ioc (-1:ℝ) 1
    let corner := Ioc (-1:ℝ) (-(3/4))
    let err := corner.indicator (fun _ : ℝ => (1:ℝ))
    (∫ x in cube, |err x|)/volume.real cube = 1/8 ∧
      (∫ x in corner, |err x|)/volume.real corner = 1 ∧ (1/8:ℝ) < 1/6 := by
  dsimp only
  let corner := Ioc (-1:ℝ) (-(3/4))
  let cube := Ioc (-1:ℝ) 1
  have hc : MeasurableSet corner := measurableSet_Ioc
  have hs : corner ⊆ cube := Ioc_subset_Ioc_right (by norm_num)
  have ha (x : ℝ) : |corner.indicator (fun _ : ℝ => (1:ℝ)) x| =
      corner.indicator (fun _ : ℝ => (1:ℝ)) x := abs_of_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) x)
  change (∫ x in cube, |corner.indicator (fun _ : ℝ => (1:ℝ)) x|)/volume.real cube = 1/8 ∧
    (∫ x in corner, |corner.indicator (fun _ : ℝ => (1:ℝ)) x|)/volume.real corner = 1 ∧ _
  simp_rw [ha]
  rw [integral_indicator_const _ hc, integral_indicator_const _ hc,
    measureReal_restrict_apply hc, measureReal_restrict_apply hc,
    Set.inter_eq_left.mpr hs, Set.inter_self]
  norm_num [corner, cube, Real.volume_real_Ioc_of_le]

end Qatlib.Papers.SepGyurik23
