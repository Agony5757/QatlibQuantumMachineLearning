/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTCentered
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-!
# Scalar concentration of the independent Haar Born samples

For each fixed unit test vector, the independent records used by
[Guţă, Kahn, Kueng, and Tropp](https://arxiv.org/abs/1809.11162v1),
Theorem 5, are modeled by the finite product of the physical sample
measure. The scalar estimate concentrates around its true expectation
with a dimension-independent Gaussian tail for errors at most one.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independent records with the displayed scalar MGF bound have a two-sided Chernoff bound. -/
theorem gkkt_iid_chernoff [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hi : ∀ s : ℝ, |s| ≤ 1 / 16 → Integrable (fun x => Real.exp (s * X x)) μ)
    (hm : ∀ s : ℝ, |s| ≤ 1 / 16 → mgf X μ s ≤ Real.exp (128 * s ^ 2))
    (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    (Measure.pi (fun _ : Fin N => μ)).real
        {r : Fin N → Ω | (N : ℝ) * τ ≤ |∑ i, X (r i)|} ≤
      2 * Real.exp (-((N : ℝ) * τ ^ 2 / 512)) := by
  classical
  let ν := Measure.pi (fun _ : Fin N => μ)
  let Y (r : Fin N → Ω) := ∑ i, X (r i)
  let t := τ / 256
  have ht : 0 ≤ t := div_nonneg hτ (by norm_num)
  have ht' : |t| ≤ 1 / 16 := by rw [abs_of_nonneg ht]; dsimp [t]; linarith
  have hEx (s : ℝ) (r : Fin N → Ω) :
      Real.exp (s * Y r) = ∏ i : Fin N, Real.exp (s * X (r i)) := by
    dsimp [Y]
    rw [Finset.mul_sum, Real.exp_sum]
  have hInt (s : ℝ) (hs : |s| ≤ 1 / 16) :
      Integrable (fun r => Real.exp (s * Y r)) ν := by
    simp_rw [hEx]
    exact Integrable.fintype_prod (fun _ : Fin N => hi s hs)
  have hMGF (s : ℝ) (hs : |s| ≤ 1 / 16) :
      mgf Y ν s ≤ Real.exp ((N : ℝ) * (128 * s ^ 2)) := by
    rw [mgf]
    simp_rw [hEx]
    rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin N => μ) (fun _ x => Real.exp (s * X x)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (mgf X μ s) ^ N ≤ _
    exact (pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le)) (hm s hs) N).trans_eq
      (by rw [← Real.exp_nat_mul])
  let b := (N : ℝ) * τ
  let B := Real.exp (-((N : ℝ) * τ ^ 2 / 512))
  have hu : ν.real {r | b ≤ Y r} ≤ B := by
    refine (measure_ge_le_exp_mul_mgf b ht (hInt t ht')).trans ?_
    refine (mul_le_mul_of_nonneg_left (hMGF t ht') (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [b, t, B]
    ring
  have hl : ν.real {r | Y r ≤ -b} ≤ B := by
    have htneg : |-t| ≤ 1 / 16 := by simpa only [abs_neg] using ht'
    refine (measure_le_le_exp_mul_mgf (-b) (neg_nonpos.mpr ht) (hInt (-t) htneg)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hMGF (-t) htneg) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    dsimp [b, t, B]
    ring
  have heq : {r | b ≤ |Y r|} = {r | b ≤ Y r} ∪ {r | Y r ≤ -b} := by
    ext r
    change (b ≤ |Y r|) ↔ (b ≤ Y r ∨ Y r ≤ -b)
    rw [le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  change ν.real {r | b ≤ |Y r|} ≤ 2 * B
  rw [heq]
  exact (measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq (by ring))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Independent physical Haar Born observations concentrate in a fixed unit direction about
the actual sampling expectation. -/
theorem gkkt_haar_iid_fixed_direction_tail (k : I) (ψ z : QState I)
    (hψ : Normalized ψ) (hz : Normalized z)
    (N : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) :
    (Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw ψ)).real
        {r : Fin N → QState I | (N : ℝ) * τ ≤ |∑ i, gkktCenteredQform ψ z (r i)|} ≤
      2 * Real.exp (-((N : ℝ) * τ ^ 2 / 512)) := by
  let μ := gkktHaarMeasurementLaw ψ
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_measurement_univ ψ hψ⟩
  apply gkkt_iid_chernoff _ _ _ N hτ hτ'
  · intro s _
    let m := ∫ v, gkktTestQform z v ∂μ
    let B := (Fintype.card I : ℝ) + 1 + |m|
    have hc : Continuous (fun v => Real.exp (s * gkktCenteredQform ψ z v)) := by
      unfold gkktCenteredQform gkktTestQform
      exact Real.continuous_exp.comp ((((gkkt_overlap_continuous z).const_mul _).sub
        continuous_const).const_mul _)
    refine Integrable.of_bound hc.aestronglyMeasurable (Real.exp (|s| * B)) ?_
    filter_upwards [gkkt_haar_born_overlap_ae_le_one k ψ z hz] with v hv
    have hq0 : 0 ≤ gkktTestQform z v := by unfold gkktTestQform gkktOverlap; positivity
    have hq1 : gkktTestQform z v ≤ (Fintype.card I : ℝ) + 1 :=
      mul_le_of_le_one_right (by positivity) hv
    have hb : |gkktTestQform z v - m| ≤ B := by
      apply (abs_sub _ _).trans
      rw [abs_of_nonneg hq0]
      exact add_le_add hq1 (le_refl _)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    change s * (gkktTestQform z v - m) ≤ _
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  · intro s hs
    exact gkkt_haar_centered_mgf k ψ z hψ hz hs

end Qatlib.Papers.AmpInvReqTang26.Reductions
