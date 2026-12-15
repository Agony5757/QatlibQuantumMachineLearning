module

public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.MixedFidelity
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Trace comparison for truncating signature sectors

The replacement sector of a modular signature is the uniform vector on the register pairs using
only coupons in that signature's support. If the replacement sector is empty, its state is taken
to be a fixed basis vector. Weighting each sector's error before bounding the sum controls the
total error by the square root of the fraction of discarded register pairs.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Matrix Finset
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.MixedFidelity.FidelityMetric

/-- The normalized uniform state on a finite set, with a fixed basis state for an empty set. -/
noncomputable def supportState {I : Type*} [Fintype I] [DecidableEq I] (fallback : I)
    (A : Finset I) : QState I :=
  if A.Nonempty then MarkedVector A (Real.sqrt (A.card : ℝ) : ℂ)⁻¹ 0 else Ket fallback

/-- The replacement state is normalized, including when the replacement sector is empty. -/
theorem supportState_normalized {I : Type*} [Fintype I] [DecidableEq I] (fallback : I)
    (A : Finset I) : Normalized (supportState fallback A) := by
  by_cases hA : A.Nonempty
  · rw [supportState, ite_eq_left hA, normalized_markedVector_iff, Complex.normSq_zero,
      mul_zero, add_zero, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt (Nat.cast_nonneg A.card),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hA.card_ne_zero)]
  · rw [supportState, ite_eq_right hA]
    exact normalized_ket fallback

/-- Multiplication by the support size recovers the unnormalized sector projector, even for an
empty sector. -/
theorem card_smul_outerProduct_supportState {I : Type*} [Fintype I] [DecidableEq I]
    (fallback : I) (A : Finset I) :
    (A.card : ℂ) • outerProduct (supportState fallback A) = outerProduct (MarkedVector A 1 0) := by
  by_cases hA : A.Nonempty
  · have hk : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_ne_zero
    have hscale : (Real.sqrt (A.card : ℝ) : ℂ)⁻¹ *
        (Real.sqrt (A.card : ℝ) : ℂ)⁻¹ = (A.card : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg A.card), Complex.ofReal_natCast]
    ext i j
    by_cases hi : i ∈ A
    · by_cases hj : j ∈ A
      · simp [supportState, hA, outerProduct_apply, MarkedVector, hi, hj]
        rw [hscale, mul_inv_cancel₀ hk]
      · simp [supportState, hA, outerProduct_apply, MarkedVector, hj]
    · simp [supportState, hA, outerProduct_apply, MarkedVector, hi]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hA
    ext i j
    simp [outerProduct_apply, MarkedVector]

private theorem supportState_sq_inner {I : Type*} [Fintype I] [DecidableEq I]
    (fallback : I) {A B : Finset I} (hBA : B ⊆ A) (hB : B.Nonempty) :
    (Inner (supportState fallback A) (supportState fallback B)).re ^ 2 =
      (B.card : ℝ) / A.card := by
  have hA : A.Nonempty := hB.mono hBA
  have hα : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hβ : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  let α := Real.sqrt (A.card : ℝ)
  let β := Real.sqrt (B.card : ℝ)
  have h (i : I) :
      starRingEnd ℂ (supportState fallback A i) * supportState fallback B i =
        if i ∈ B then ((α⁻¹ * β⁻¹ : ℝ) : ℂ) else 0 := by
    by_cases hi : i ∈ B
    · simp [supportState, hA, hB, MarkedVector, hi, hBA hi, α, β]
    · simp [supportState, hB, MarkedVector, hi]
  have hsum : (Inner (supportState fallback A) (supportState fallback B)).re =
      (B.card : ℝ) * (α⁻¹ * β⁻¹) := by
    rw [inner_apply]
    simp_rw [h, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hsum]
  simp only [mul_pow, inv_pow, α, β, Real.sq_sqrt hα.le, Real.sq_sqrt hβ.le]
  field_simp [hα.ne', hβ.ne']

/-- A normalized uniform sector loses at most the square root of its discarded fraction in
trace distance. Empty replacement sectors use the same bound with discarded fraction one. -/
theorem supportState_trace_distance {I : Type} [Fintype I] [DecidableEq I]
    (fallback : I) {A B : Finset I} (hBA : B ⊆ A) (hA : A.Nonempty) :
    (outerProduct (supportState fallback A) -
      outerProduct (supportState fallback B)).traceNorm / 2 ≤
      Real.sqrt (((A.card : ℝ) - B.card) / A.card) := by
  have hα : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  apply (pure_trace_distance_le_re_inner _ _
    (supportState_normalized fallback A) (supportState_normalized fallback B)).trans
  apply Real.sqrt_le_sqrt
  by_cases hB : B.Nonempty
  · rw [supportState_sq_inner fallback hBA hB, sub_div, div_self hα.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, card_empty, Nat.cast_zero, sub_zero,
      div_self hα.ne']
    exact sub_le_self _ (sq_nonneg _)

/-- The mixture that uses the sizes of `A`'s sectors as weights and the uniform states on the
sectors of `B` as output states. -/
noncomputable def supportMixture {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
    (fallback : I) (A B : L → Finset I) : Matrix I I ℂ :=
  ∑ s, ((((A s).card : ℝ) / ∑ u, ((A u).card : ℝ) : ℝ) : ℂ) •
    outerProduct (supportState fallback (B s))

/-- The mixture on its own sectors equals the average of the unnormalized sector projectors. -/
theorem supportMixture_self {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
    (fallback : I) (A : L → Finset I) :
    supportMixture fallback A A =
      ((↑(∑ s, ((A s).card : ℝ)) : ℂ)⁻¹) • ∑ s, outerProduct (MarkedVector (A s) 1 0) := by
  unfold supportMixture
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro s _
  rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul, mul_smul,
    card_smul_outerProduct_supportState]

/-- A support mixture is a density matrix whenever the input family has positive total mass. -/
theorem supportMixture_density {I L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
    (fallback : I) (A B : L → Finset I) (hA : 0 < ∑ s, ((A s).card : ℝ)) :
    (supportMixture fallback A B).PosSemidef ∧ (supportMixture fallback A B).trace = 1 := by
  constructor
  · refine Matrix.posSemidef_sum univ fun s _ => ?_
    exact (outerProduct_density (supportState_normalized fallback (B s))).1.smul
      (RCLike.ofReal_nonneg.mpr (div_nonneg (Nat.cast_nonneg _) hA.le))
  · simp only [supportMixture, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    simp_rw [(outerProduct_density (supportState_normalized fallback (B _))).2, mul_one]
    rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self hA.ne', Complex.ofReal_one]

/-- The trace distance of the support mixture from the truncated mixture is bounded by the
square root of the fraction of all register pairs discarded, including pairs in empty target
sectors. -/
theorem supportMixture_trace_distance {I : Type} {L : Type*} [Fintype I] [DecidableEq I] [Fintype L]
    (fallback : I) (A B : L → Finset I) (hBA : ∀ s, (A s).Nonempty → B s ⊆ A s)
    (hA : 0 < ∑ s, ((A s).card : ℝ)) :
    (supportMixture fallback A A - supportMixture fallback A B).traceNorm / 2 ≤
      Real.sqrt ((∑ s, (((A s \ B s).card : ℕ) : ℝ)) / ∑ s, ((A s).card : ℝ)) := by
  let total : ℝ := ∑ s, ((A s).card : ℝ)
  let weight (s : L) : ℝ := ((A s).card : ℝ) / total
  let lost (s : L) : ℝ := ((A s \ B s).card : ℝ) / total
  let diff (s : L) := outerProduct (supportState fallback (A s)) -
    outerProduct (supportState fallback (B s))
  have hw (s : L) : 0 ≤ weight s := div_nonneg (Nat.cast_nonneg _) hA.le
  have hl (s : L) : 0 ≤ lost s := div_nonneg (Nat.cast_nonneg _) hA.le
  have hdist (s : L) : weight s * ((diff s).traceNorm / 2) ≤
      Real.sqrt (weight s) * Real.sqrt (lost s) := by
    by_cases hs : (A s).Nonempty
    · have ha : (0 : ℝ) < (A s).card := by exact_mod_cast hs.card_pos
      have hl_eq : lost s = weight s * ((((A s).card : ℝ) - (B s).card) / (A s).card) := by
        dsimp only [lost, weight]
        rw [Finset.card_sdiff_of_subset (hBA s hs), Nat.cast_sub (card_le_card (hBA s hs))]
        field_simp [ha.ne', show total ≠ 0 from hA.ne']
      rw [hl_eq, Real.sqrt_mul (hw s), ← mul_assoc, Real.mul_self_sqrt (hw s)]
      exact mul_le_mul_of_nonneg_left (supportState_trace_distance fallback (hBA s hs) hs) (hw s)
    · simp [weight, Finset.not_nonempty_iff_eq_empty.mp hs]
  have hm : supportMixture fallback A A - supportMixture fallback A B =
      ∑ s, (weight s : ℂ) • diff s := by
    simp only [supportMixture, weight, total, diff, smul_sub, sum_sub_distrib]
  rw [hm]
  calc
    _ ≤ (∑ s, weight s * (diff s).traceNorm) / 2 :=
      div_le_div_of_nonneg_right (traceNorm_weighted_sum_le _ hw _) (by norm_num)
    _ = ∑ s, weight s * ((diff s).traceNorm / 2) := by
      rw [Finset.sum_div]
      simp only [mul_div_assoc]
    _ ≤ ∑ s, Real.sqrt (weight s) * Real.sqrt (lost s) := sum_le_sum fun s _ => hdist s
    _ ≤ Real.sqrt (∑ s, weight s) * Real.sqrt (∑ s, lost s) :=
      Real.sum_sqrt_mul_sqrt_le univ hw hl
    _ = _ := by
      dsimp only [weight, lost]
      rw [← Finset.sum_div, ← Finset.sum_div, div_self (show total ≠ 0 from hA.ne'),
        Real.sqrt_one, one_mul]

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
