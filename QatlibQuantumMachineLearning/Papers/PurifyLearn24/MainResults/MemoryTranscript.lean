/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.MemoryComparison
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.TranscriptConcentration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Adaptive transcript law of the symmetric comparison

For the two-copy rounds of [PurifyLearn24], Appendix C.2.b, both the
input instrument and the second-stage measurement may depend on the
measurement history. The symmetric surrogate has a complete adaptive
law. The local memory bound controls its total variation from the
maximally mixed reference at any positive threshold up to one quarter.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators ComplexOrder

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- The reference and symmetric-surrogate laws for a single physical
two-copy round. The second-stage POVM may depend on the first outcome. -/
noncomputable def memoryLaws {n k : ℕ} {S X : Type} [Fintype S] [Fintype X]
    (M : S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : (∑ s, (M s)ᴴ * M s) = 1) (hEc : ∀ s, (∑ x, E s x) = 1)
    (hE : ∀ s x, (E s x).PosSemidef) : FinDist (S × X) × FinDist (S × X) := by
  let F (z : S × X) := memoryEffect (M z.1) (E z.1 z.2)
  have hF : ∑ z, F z = 1 := by
    rw [Fintype.sum_prod_type]
    exact memory_eff_sum M E hM hEc
  have hP (z : S × X) : (F z).PosSemidef := memory_eff_pos _ (hE z.1 z.2)
  have hD : 0 < (2 ^ n : ℕ) := by positivity
  exact ⟨refEffectLaw hD F hF hP, symEffectLaw hD F hF hP⟩

/-- The total variation comparison for complete adaptive transcripts of
the symmetric surrogate and reference. The factor `2^k / 2^n` is supplied
by the actual two-stage memory effects at every possible history. -/
theorem memory_tape_tv {n k : ℕ} {S X : Type} [Fintype S] [Fintype X]
    [DecidableEq S] [DecidableEq X]
    (M : List (S × X) → S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : List (S × X) → S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : ∀ v, (∑ s, (M v s)ᴴ * M v s) = 1) (hEc : ∀ v s, (∑ x, E v s x) = 1)
    (hE : ∀ v s x, (E v s x).PosSemidef) (L : ℕ) (u : List (S × X))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    let laws := fun v => memoryLaws (M v) (E v) (hM v) (hEc v) (hE v)
    tvDist (adaptiveLaw (fun v => (laws v).2) L u) (adaptiveLaw (fun v => (laws v).1) L u) ≤
      (1 / ε ^ 2 + 1 / ε) * ((L : ℝ) * ((2 : ℝ) ^ k / 2 ^ n)) + (1 - Real.exp (-3 * ε)) := by
  dsimp only
  apply adaptive_tv_from_local _ _ _ _ _ L u hε hε₁
  · intro v z hz
    let F := memoryEffect (M v z.1) (E v z.1 z.2)
    change refEffectMass F = 0 at hz
    change symEffectMass F = 0
    exact sym_ref_zero (by positivity) (memory_eff_pos _ (hE v z.1 z.2)) hz
  · intro v
    exact memory_sym_var (M v) (E v) (hM v) (hEc v) (hE v)

/-- Average the same-label symmetric surrogate and the cross-label
reference with their respective probabilities. -/
noncomputable def memoryBlend {X : Type} [Fintype X] (p q : FinDist X) (a : ℝ)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : FinDist X where
  prob z := a * p.prob z + (1 - a) * q.prob z
  nonneg z := add_nonneg (mul_nonneg ha (p.nonneg z)) (mul_nonneg (sub_nonneg.mpr ha') (q.nonneg z))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_one, q.sum_one, mul_one, mul_one]
    ring

/-- Allow both pair-label cases in the surrogate. The mixture preserves
the same upper bound on local variance, so the bound applies to a complete
adaptive transcript with history-dependent instrument and mixture weight. -/
theorem memory_mixed_tv {n k : ℕ} {S X : Type} [Fintype S] [Fintype X]
    [DecidableEq S] [DecidableEq X]
    (M : List (S × X) → S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : List (S × X) → S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : ∀ v, (∑ s, (M v s)ᴴ * M v s) = 1) (hEc : ∀ v s, (∑ x, E v s x) = 1)
    (hE : ∀ v s x, (E v s x).PosSemidef) (a : List (S × X) → ℝ)
    (ha : ∀ v, 0 ≤ a v) (ha' : ∀ v, a v ≤ 1) (L : ℕ) (u : List (S × X))
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    let laws := fun v => memoryLaws (M v) (E v) (hM v) (hEc v) (hE v)
    let blend := fun v => memoryBlend (laws v).2 (laws v).1 (a v) (ha v) (ha' v)
    tvDist (adaptiveLaw blend L u) (adaptiveLaw (fun v => (laws v).1) L u) ≤
      (1 / ε ^ 2 + 1 / ε) * ((L : ℝ) * ((2 : ℝ) ^ k / 2 ^ n)) + (1 - Real.exp (-3 * ε)) := by
  let laws := fun v => memoryLaws (M v) (E v) (hM v) (hEc v) (hE v)
  let p := fun v => (laws v).2
  let q := fun v => (laws v).1
  let blend := fun v => memoryBlend (p v) (q v) (a v) (ha v) (ha' v)
  have hzero (v : List (S × X)) (z : S × X) : (q v).prob z = 0 → (p v).prob z = 0 := by
    let F := memoryEffect (M v z.1) (E v z.1 z.2)
    change refEffectMass F = 0 → symEffectMass F = 0
    exact sym_ref_zero (by positivity) (memory_eff_pos _ (hE v z.1 z.2))
  change tvDist (adaptiveLaw blend L u) (adaptiveLaw q L u) ≤ _
  apply adaptive_tv_from_local blend q _ _ _ L u hε hε₁
  · intro v z hq
    change a v * (p v).prob z + (1 - a v) * (q v).prob z = 0
    rw [hzero v z hq, hq, mul_zero, mul_zero, add_zero]
  · intro v
    refine (Finset.sum_le_sum ?_).trans (memory_sym_var (M v) (E v) (hM v) (hEc v) (hE v))
    intro z _
    change (q v).prob z * centeredRatio blend q v z ^ 2 ≤ (q v).prob z * centeredRatio p q v z ^ 2
    by_cases hq : (q v).prob z = 0
    · simp only [hq, zero_mul, le_rfl]
    · have hr : centeredRatio blend q v z = a v * centeredRatio p q v z := by
        change (a v * (p v).prob z + (1 - a v) * (q v).prob z) / (q v).prob z - 1 =
          a v * ((p v).prob z / (q v).prob z - 1)
        field_simp [hq]
        ring
      rw [hr, mul_pow]
      apply mul_le_mul_of_nonneg_left _ ((q v).nonneg z)
      have hs := pow_le_pow_left₀ (ha v) (ha' v) 2
      simpa only [one_pow, one_mul] using mul_le_mul_of_nonneg_right hs (sq_nonneg (centeredRatio p q v z))

end Qatlib.Papers.PurifyLearn24.MainResults
