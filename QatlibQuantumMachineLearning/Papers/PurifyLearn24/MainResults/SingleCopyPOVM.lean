/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.CrossMoment
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.PurityReduction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Single-copy finite rank-one measurements

The measurements of [PurifyLearn24], Theorem 11, select a complete
rank-one POVM using the outcomes previously recorded. The vectors
carry the square root of the effect weight. Their conditional Born
masses give the product along the observed branch of the learning tree.
-/

set_option autoImplicit false

open Matrix MeasureTheory ComplexConjugate
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- Effect corresponding to a linear functional whose coefficients
already include the scalar weight and the bra conjugation. -/
noncomputable def copyEffect {d : ℕ} (c : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  outerProduct (fun i => conj (c i))

/-- Measurement with finitely many, possibly zero, weighted rank-one effects. -/
structure CopyPOVM (d : ℕ) (X : Type) [Fintype X] where
  /-- Coefficients of the functional for each outcome. -/
  coeff : X → Fin d → ℂ
  /-- The effects sum to the identity at this measurement node. -/
  complete : (∑ x, copyEffect (coeff x)) = 1

private theorem copy_pure_trace {d : ℕ} (c z : Fin d → ℂ) :
    (linearWeight c z : ℂ) = (outerProduct z * copyEffect c).trace := by
  rw [linearWeight, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  simp only [copyEffect, Matrix.trace, Matrix.diag, Matrix.mul_apply, outerProduct_apply,
    map_sum, map_mul, Complex.conj_conj, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem copy_effect_trace {d : ℕ} (c : Fin d → ℂ) :
    ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) = (copyEffect c).trace := by
  rw [Complex.ofReal_sum]
  simp only [copyEffect, Matrix.trace, Matrix.diag, outerProduct_apply, Complex.conj_conj,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem copy_pure_sum {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X) (z : Fin d → ℂ)
    (hz : Normalized z) : (∑ x, linearWeight (P.coeff x) z) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  simp_rw [copy_pure_trace]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, P.complete, Matrix.mul_one]
  have he : ((∑ i, ‖z i‖ ^ 2 : ℝ) : ℂ) = (outerProduct z).trace := by
    rw [Complex.ofReal_sum]
    simp only [Matrix.trace, Matrix.diag, outerProduct_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← he]
  change (∑ i, ‖z i‖ ^ 2) = 1 at hz
  rw [hz, Complex.ofReal_one]

private theorem copy_ref_sum {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X) :
    (∑ x, ∑ i, ‖P.coeff x i‖ ^ 2) = (d : ℝ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [copy_effect_trace]
  rw [← Matrix.trace_sum, P.complete]
  simp [Matrix.trace_one]

/-- Law of a single measurement on the maximally mixed input of positive dimension. -/
noncomputable def copyRefLaw {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X)
    (hd : 0 < d) : FinDist X where
  prob x := (∑ i, ‖P.coeff x i‖ ^ 2) / (d : ℝ)
  nonneg x := by positivity
  sum_one := by
    rw [← Finset.sum_div, copy_ref_sum]
    exact div_self (by positivity)

/-- Direct finite Born law for a normalized pair of hidden pure states. -/
noncomputable def copyBornLaw {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (uv : (Fin d → ℂ) × (Fin d → ℂ))
    (hunit : Normalized uv.1 ∧ Normalized uv.2) : FinDist X where
  prob x := w * linearWeight (P.coeff x) uv.1 + (1 - w) * linearWeight (P.coeff x) uv.2
  nonneg x := add_nonneg (mul_nonneg hw₀ (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr hw₁) (sq_nonneg _))
  sum_one := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, copy_pure_sum P _ hunit.1,
      copy_pure_sum P _ hunit.2, mul_one, add_sub_cancel]

/-- The conditional Born law of the two-vector mixture. The maximally
mixed law extends it measurably off the support of normalized pairs. -/
noncomputable def copyMixLaw {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X) (hd : 0 < d)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (uv : (Fin d → ℂ) × (Fin d → ℂ)) : FinDist X := by
  classical
  exact if hunit : Normalized uv.1 ∧ Normalized uv.2 then copyBornLaw P w hw₀ hw₁ uv hunit else copyRefLaw P hd

/-- On the physical support the prescribed mixture weights are the actual
Born weights for the effect. -/
theorem copy_mix_prob {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X) (hd : 0 < d)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (uv : (Fin d → ℂ) × (Fin d → ℂ))
    (hunit : Normalized uv.1 ∧ Normalized uv.2) (x : X) :
    (copyMixLaw P hd w hw₀ hw₁ uv).prob x =
      w * linearWeight (P.coeff x) uv.1 + (1 - w) * linearWeight (P.coeff x) uv.2 := by
  simp only [copyMixLaw, dite_eq_left hunit, copyBornLaw]

/-- The actual finite rank-two density matrix gives the same trace
probability at each single-copy effect. -/
theorem copy_mix_trace {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X) (hd : 0 < d)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (uv : (Fin d → ℂ) × (Fin d → ℂ))
    (hunit : Normalized uv.1 ∧ Normalized uv.2) (x : X) :
    ((copyMixLaw P hd w hw₀ hw₁ uv).prob x : ℂ) =
      (purityMixture w uv.1 uv.2 * copyEffect (P.coeff x)).trace := by
  rw [copy_mix_prob P hd w hw₀ hw₁ uv hunit]
  simp only [purityMixture, Complex.ofReal_add, Complex.ofReal_mul, copy_pure_trace,
    Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- The predicate locating the physical support is measurable. -/
theorem copy_unit_measurable {d : ℕ} : MeasurableSet {z : Fin d → ℂ | Normalized z} := by
  have hc : Continuous (fun z : Fin d → ℂ => ∑ i, ‖z i‖ ^ 2) :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).norm.pow 2)
  exact hc.measurable (measurableSet_singleton (1 : ℝ))

/-- All observed single-copy branch masses are measurable in the two hidden vectors. -/
theorem copy_mix_measurable {d : ℕ} {X : Type} [Fintype X] (P : CopyPOVM d X) (hd : 0 < d)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (x : X) :
    Measurable (fun uv => (copyMixLaw P hd w hw₀ hw₁ uv).prob x) := by
  classical
  let A : Set ((Fin d → ℂ) × (Fin d → ℂ)) := {uv | Normalized uv.1 ∧ Normalized uv.2}
  have hA : MeasurableSet A := (measurable_fst copy_unit_measurable).inter (measurable_snd copy_unit_measurable)
  let f (uv : (Fin d → ℂ) × (Fin d → ℂ)) :=
    w * linearWeight (P.coeff x) uv.1 + (1 - w) * linearWeight (P.coeff x) uv.2
  have hl : Continuous (linearWeight (P.coeff x)) :=
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).norm.pow _
  have hf : Continuous f := (continuous_const.mul (hl.comp continuous_fst)).add
    (continuous_const.mul (hl.comp continuous_snd))
  have he : (fun uv => (copyMixLaw P hd w hw₀ hw₁ uv).prob x) =
      A.piecewise f (fun _ => (copyRefLaw P hd).prob x) := by
    funext uv
    by_cases h : uv ∈ A
    · exact (copy_mix_prob P hd w hw₀ hw₁ uv h x).trans (Set.piecewise_eq_of_mem A f _ h).symm
    · simp only [copyMixLaw, dite_eq_right (show ¬ (Normalized uv.1 ∧ Normalized uv.2) from h),
        Set.piecewise_eq_of_notMem A f _ h]
  rw [he]
  exact hf.measurable.piecewise hA measurable_const

/-- Record the precise measurement vector used at each successive leaf
coordinate of the given adaptive tape. -/
def copyTapeCoeff {d : ℕ} {X : Type} [Fintype X] (P : List X → CopyPOVM d X) :
    (n : ℕ) → List X → MeasureTape X n → Fin n → Fin d → ℂ
  | 0, _, _, i => Fin.elim0 i
  | n + 1, u, (x, xs), i => Fin.cases ((P u).coeff x) (copyTapeCoeff P n (x :: u) xs) i

/-- The reference tape has the product of the scaled effect norms along
the actual adaptive branch. -/
theorem copy_ref_tape {d : ℕ} {X : Type} [Fintype X] (P : List X → CopyPOVM d X) (hd : 0 < d)
    (n : ℕ) (u : List X) (z : MeasureTape X n) :
    (adaptiveLaw (fun v => copyRefLaw (P v) hd) n u).prob z =
      (∏ j, ∑ i, ‖copyTapeCoeff P n u z j i‖ ^ 2) / (d : ℝ) ^ n := by
  induction n generalizing u with
  | zero => simp [adaptiveLaw, adaptiveMass]
  | succ n ih =>
    obtain ⟨x, z⟩ := z
    change (∑ i, ‖(P u).coeff x i‖ ^ 2) / d *
      (adaptiveLaw (fun v => copyRefLaw (P v) hd) n (x :: u)).prob z = _
    rw [ih, Fin.prod_univ_succ, pow_succ, div_mul_div_comm]
    simp only [copyTapeCoeff, Fin.cases_zero, Fin.cases_succ, mul_comm]

/-- The true leaf probability is the product of its mixture likelihoods
when the two hidden vectors are drawn once and retained for all rounds. -/
theorem copy_mix_tape {d : ℕ} {X : Type} [Fintype X] (P : List X → CopyPOVM d X) (hd : 0 < d)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (uv : (Fin d → ℂ) × (Fin d → ℂ))
    (hunit : Normalized uv.1 ∧ Normalized uv.2) (n : ℕ) (u : List X) (z : MeasureTape X n) :
    (adaptiveLaw (fun v => copyMixLaw (P v) hd w hw₀ hw₁ uv) n u).prob z =
      ∏ j, (w * linearWeight (copyTapeCoeff P n u z j) uv.1 +
        (1 - w) * linearWeight (copyTapeCoeff P n u z j) uv.2) := by
  induction n generalizing u with
  | zero => simp [adaptiveLaw, adaptiveMass]
  | succ n ih =>
    obtain ⟨x, z⟩ := z
    change (copyMixLaw (P u) hd w hw₀ hw₁ uv).prob x *
      (adaptiveLaw (fun v => copyMixLaw (P v) hd w hw₀ hw₁ uv) n (x :: u)).prob z = _
    rw [copy_mix_prob _ _ _ _ _ _ hunit, ih, Fin.prod_univ_succ]
    simp only [copyTapeCoeff, Fin.cases_zero, Fin.cases_succ]

end Qatlib.Papers.PurifyLearn24.MainResults
