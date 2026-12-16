/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.SingleCopyPOVM
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.HaarLabelMoment
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.TranscriptSampleBound
import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTBornMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Single-copy no-memory purity lower bound

Theorem 11 of [PurifyLearn24] uses adaptive finite rank-one measurements
on successive fresh copies. The product moment bound and prior mixing
control every leaf of this exact tree. Applying the verified purity
threshold to its two actual ensemble laws gives the square-root dimension
lower bound without an assumed transcript comparison.
-/

set_option autoImplicit false

open Matrix MeasureTheory
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.Reductions
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {d : ℕ} {X : Type} [Fintype X]

/-- Conditional adaptive law for the supplied single-copy measurement
at each observed history. One measurement consumes one fresh state copy. -/
noncomputable def copyConditional (P : List X → CopyPOVM d X) (k : Fin d) (t : ℕ)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (uv : (Fin d → ℂ) × (Fin d → ℂ)) :
    FinDist (MeasureTape X t) :=
  adaptiveLaw (fun u => copyMixLaw (P u) (Fin.pos k) w hw₀ hw₁ uv) t []

/-- The actual adaptive tape distribution after drawing both hidden Haar vectors once. -/
noncomputable def copyEnsemble (P : List X → CopyPOVM d X) (k : Fin d) (t : ℕ)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) : FinDist (MeasureTape X t) :=
  haarPurityLaw k (copyConditional P k t w hw₀ hw₁)
    (adaptive_measurable (fun uv u => copyMixLaw (P u) (Fin.pos k) w hw₀ hw₁ uv)
      (fun u x => copy_mix_measurable (P u) (Fin.pos k) w hw₀ hw₁ x) t [])

/-- The two-vector Haar transcript dominates the maximally mixed transcript
leafwise, with a loss depending only on dimension and the exact copy count. -/
theorem copy_ensemble_dom (P : List X → CopyPOVM d X) (k : Fin d) (t : ℕ)
    (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (z : MeasureTape X t) :
    (1 - (t : ℝ) * ((t : ℝ) - 1) / (2 * d)) *
        (adaptiveLaw (fun u => copyRefLaw (P u) (Fin.pos k)) t []).prob z ≤
      (copyEnsemble P k t w hw₀ hw₁).prob z := by
  let μ := gkktHaarVectorLaw k
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_vector_univ k⟩
  let c := copyTapeCoeff P t [] z
  rw [copy_ref_tape P (Fin.pos k)]
  apply (haar_mixture_leaf k c w hw₀ hw₁).trans_eq
  change (∫ uv : (Fin d → ℂ) × (Fin d → ℂ),
    (∏ j, (w * linearWeight (c j) uv.1 + (1 - w) * linearWeight (c j) uv.2)) ∂(μ.prod μ)) =
      ∫ uv, (copyConditional P k t w hw₀ hw₁ uv).prob z ∂(μ.prod μ)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (haar_unit_ae k),
    Measure.quasiMeasurePreserving_snd.ae (haar_unit_ae k)] with uv hu hv
  exact (copy_mix_tape P (Fin.pos k) w hw₀ hw₁ uv ⟨hu, hv⟩ t [] z).symm

variable [DecidableEq X]

/-- For constant additive error 1/200 and success 5/6 on each normalized
rank-at-most-two input, an adaptive finite rank-one single-copy estimator
needs at least the square root of one quarter of the input dimension in
fresh copies. The two tested mixtures have weights 9:1 and 1:1. -/
theorem no_memory_purity_copies (P : List X → CopyPOVM d X) (k : Fin d) (hd : 4 ≤ d) (t : ℕ)
    (est : MeasureTape X t → ℝ)
    (h₁ : ∀ u v, Normalized u → Normalized v →
      5 / 6 ≤ ∑ x ∈ Finset.univ.filter
        (fun x => |est x - ((purityMixture (9 / 10) u v ^ 2).trace).re| ≤ 1 / 200),
        (copyConditional P k t (9 / 10) (by norm_num) (by norm_num) (u, v)).prob x)
    (h₂ : ∀ u v, Normalized u → Normalized v →
      5 / 6 ≤ ∑ x ∈ Finset.univ.filter
        (fun x => |est x - ((purityMixture (1 / 2) u v ^ 2).trace).re| ≤ 1 / 200),
        (copyConditional P k t (1 / 2) (by norm_num) (by norm_num) (u, v)).prob x) :
    Real.sqrt ((d : ℝ) / 4) ≤ (t : ℝ) := by
  let p := copyEnsemble P k t (9 / 10) (by norm_num) (by norm_num)
  let q := copyEnsemble P k t (1 / 2) (by norm_num) (by norm_num)
  let r := adaptiveLaw (fun u => copyRefLaw (P u) (Fin.pos k)) t []
  let δ := (t : ℝ) * ((t : ℝ) - 1) / (2 * d)
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (Fin.pos k)
  have ht₀ : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hδ : 0 ≤ δ := by
    cases t with
    | zero => simp [δ]
    | succ t => simp only [δ, Nat.cast_succ, add_sub_cancel_right]; positivity
  have htv (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
      tvDist (copyEnsemble P k t w hw₀ hw₁) r ≤ δ := by
    have hh := leaf_tv_dom (copyEnsemble P k t w hw₀ hw₁) r r
      (show 1 - δ ≤ 1 by linarith) (copy_ensemble_dom P k t w hw₀ hw₁)
    simpa [tvDist] using hh
  have hU := (leaf_tv_triangle p q r).trans (add_le_add
    (htv (9 / 10) (by norm_num) (by norm_num)) (htv (1 / 2) (by norm_num) (by norm_num)))
  have hm (w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) (x : MeasureTape X t) :
      Measurable (fun uv => (copyConditional P k t w hw₀ hw₁ uv).prob x) :=
    adaptive_measurable (fun uv u => copyMixLaw (P u) (Fin.pos k) w hw₀ hw₁ uv)
      (fun u a => copy_mix_measurable (P u) (Fin.pos k) w hw₀ hw₁ a) t [] x
  have htest : 5 / 8 ≤ leafTestWin p q (purityDecision est) :=
    purity_test_win k (by simpa using hd) est _ _ (hm (9 / 10) (by norm_num) (by norm_num))
      (hm (1 / 2) (by norm_num) (by norm_num)) h₁ h₂
  have hbound := leaf_test_bound p q (purityDecision est)
    (fun y => by unfold purityDecision; split <;> norm_num)
    (fun y => by unfold purityDecision; split <;> norm_num)
  have hrate : (1 / 4 : ℝ) ≤ 2 * δ := by linarith
  have hprod : (d : ℝ) / 4 ≤ (t : ℝ) * ((t : ℝ) - 1) := by
    have he : 2 * δ = (t : ℝ) * ((t : ℝ) - 1) / d := by dsimp [δ]; ring
    rw [he] at hrate
    have hh := (le_div_iff₀ hd₀).mp hrate
    linarith
  exact (Real.sqrt_le_iff.mpr ⟨ht₀, by nlinarith [hprod]⟩)

end Qatlib.Papers.PurifyLearn24.MainResults
