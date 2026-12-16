/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Confidence tail for independent observations of a Borel success event

The base two-arm HKOT record has success mass at least (24/25). A product
MGF bound suffices for the same central-selection threshold as in
Proposition 2.4 without discretizing the physical record.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Fewer than the source fraction of good observations has exponentially
small mass on independent full records with at least (24/25) base success. -/
theorem hkot_raw_confidence_count (μ : Measure X) [IsProbabilityMeasure μ]
    (S : Set X) (hS : MeasurableSet S) (hp : (24 / 25 : ℝ) ≤ μ.real S) (M : ℕ) :
    (Measure.pi (fun _ : Fin M => μ)).real
      {r : Fin M → X | 200 * ((Finset.univ.filter (fun i => r i ∈ S)).card) < 101 * M} ≤
      Real.exp (-(M : ℝ) / 4) := by
  classical
  let sample := Measure.pi (fun _ : Fin M => μ)
  let Xbad := Sᶜ.indicator (fun _ : X => (1 : ℝ))
  let Y (r : Fin M → X) := ∑ i, Xbad (r i)
  have hbad : μ.real Sᶜ ≤ 1 / 25 := by
    rw [measureReal_compl hS, probReal_univ]
    linarith only [hp]
  let B (x : X) := Sᶜ.indicator (fun _ => Real.exp 1 - 1) x
  have hidentity (x : X) : Real.exp (Xbad x) = 1 + B x := by
    by_cases h : x ∈ S
    · simp [Xbad, B, h]
    · simp [Xbad, B, h]
  have hI : Integrable (fun x => Real.exp (Xbad x)) μ := by
    simp_rw [hidentity]
    exact (integrable_const 1).add ((integrable_const _).indicator hS.compl)
  have hMGF : mgf Xbad μ 1 ≤ Real.exp (2 / 25) := by
    rw [mgf]
    simp_rw [one_mul, hidentity]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hS.compl), integral_const,
      probReal_univ, one_smul]
    change 1 + (∫ x, Sᶜ.indicator (fun _ => Real.exp 1 - 1) x ∂μ) ≤ _
    rw [integral_indicator_const _ hS.compl, smul_eq_mul]
    have hcoef : 0 ≤ Real.exp 1 - 1 := by linarith [Real.exp_one_gt_two]
    have hcoef' : Real.exp 1 - 1 ≤ 2 := by linarith [Real.exp_one_lt_three]
    have hbound : μ.real Sᶜ * (Real.exp 1 - 1) ≤ 2 / 25 := by
      exact (mul_le_mul hbad hcoef' hcoef (by norm_num)).trans_eq (by norm_num)
    calc
      _ ≤ 2 / 25 + 1 := by linarith only [hbound]
      _ ≤ _ := Real.add_one_le_exp _
  have hprod (r : Fin M → X) : Real.exp (Y r) = ∏ i : Fin M, Real.exp (Xbad (r i)) :=
    Real.exp_sum _ _
  have hJoint : Integrable (fun r => Real.exp (1 * Y r)) sample := by
    simp_rw [one_mul, hprod]
    exact Integrable.fintype_prod (fun _ : Fin M => hI)
  have hJointMGF : mgf Y sample 1 ≤ Real.exp ((M : ℝ) * (2 / 25)) := by
    rw [mgf]
    simp_rw [one_mul, hprod]
    rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin M => μ) (fun _ x => Real.exp (Xbad x)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hh : (∫ x, Real.exp (Xbad x) ∂μ) ≤ Real.exp (2 / 25) := by
      simpa only [mgf, one_mul] using hMGF
    exact (pow_le_pow_left₀ (integral_nonneg (fun _ => (Real.exp_pos _).le)) hh M).trans_eq
      (by rw [← Real.exp_nat_mul])
  have hTail : sample.real {r | (M : ℝ) / 3 ≤ Y r} ≤ Real.exp (-(M : ℝ) / 4) := by
    refine (measure_ge_le_exp_mul_mgf ((M : ℝ) / 3) (by norm_num) hJoint).trans ?_
    refine (mul_le_mul_of_nonneg_left hJointMGF (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hn : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    linarith
  have hsub : {r : Fin M → X | 200 * ((Finset.univ.filter (fun i => r i ∈ S)).card) < 101 * M} ⊆
      {r | (M : ℝ) / 3 ≤ Y r} := by
    intro r hr
    let Good := Finset.univ.filter (fun i => r i ∈ S)
    let Bad := Finset.univ.filter (fun i => r i ∉ S)
    have hdis : Disjoint Good Bad := Finset.disjoint_left.mpr (by
      intro i hi hj
      exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2)
    have hunion : Good ∪ Bad = Finset.univ := by
      ext i
      by_cases h : r i ∈ S <;> simp [Good, Bad, h]
    have hcard : Good.card + Bad.card = M := by
      rw [← Finset.card_union_of_disjoint hdis, hunion, Finset.card_univ, Fintype.card_fin]
    have hY : Y r = (Bad.card : ℝ) := by
      dsimp only [Y, Xbad, Bad]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases h : r i ∈ S <;> simp [h]
    change 200 * Good.card < 101 * M at hr
    have hthree : M ≤ 3 * Bad.card := by omega
    have hreal : (M : ℝ) ≤ 3 * (Bad.card : ℝ) := by exact_mod_cast hthree
    change (M : ℝ) / 3 ≤ Y r
    rw [hY]
    linarith
  exact (measureReal_mono hsub (measure_ne_top sample _)).trans hTail

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
