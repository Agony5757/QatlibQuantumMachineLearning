/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.MemoryTranscript
public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.TranscriptSampleBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Measured bounded-memory round lower bound

For [PurifyLearn24], Appendix C.2.b, pointwise comparison of the two
ensemble transcript laws to their mixed-label surrogates suffices for
the measured lower bound. The memory variance in this theorem comes
from the supplied first-stage instrument and second-stage POVM at every
history. The remaining premise is the global moment comparison for each
ensemble and its surrogate.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators ComplexOrder

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- A constant mixture of the same-label and cross-label comparisons
defines a full observation tape. The instruments may still be adaptive. -/
noncomputable def memoryBlendTape {n k : ℕ} {S X : Type} [Fintype S] [Fintype X]
    [DecidableEq S] [DecidableEq X]
    (M : List (S × X) → S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : List (S × X) → S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : ∀ v, (∑ s, (M v s)ᴴ * M v s) = 1) (hEc : ∀ v s, (∑ x, E v s x) = 1)
    (hE : ∀ v s x, (E v s x).PosSemidef) (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (L : ℕ) :
    FinDist (MeasureTape (S × X) L) :=
  adaptiveLaw (fun v => let p := memoryLaws (M v) (E v) (hM v) (hEc v) (hE v)
    memoryBlend p.2 p.1 a ha ha') L []

/-- The actual dependent memory protocol supplies the full variance budget
for the conditional round lower bound. The two dominance inequalities
state the required moment comparisons on the complete measurement tape. -/
theorem measured_rounds {n k : ℕ} {S X : Type} [Fintype S] [Fintype X]
    [DecidableEq S] [DecidableEq X]
    (M : List (S × X) → S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : List (S × X) → S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : ∀ v, (∑ s, (M v s)ᴴ * M v s) = 1) (hEc : ∀ v s, (∑ x, E v s x) = 1)
    (hE : ∀ v s x, (E v s x).PosSemidef) (L : ℕ)
    (P₁ P₂ : FinDist (MeasureTape (S × X) L)) (accept : MeasureTape (S × X) L → ℝ)
    {a b η ε : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) (hgap : 1 - Real.exp (-3 * ε) < η)
    (hacc₀ : ∀ z, 0 ≤ accept z) (hacc₁ : ∀ z, accept z ≤ 1)
    (hwin : 1 / 2 + η ≤ leafTestWin P₁ P₂ accept)
    (hdom₁ : ∀ z, (1 - 4 * (L : ℝ) ^ 2 / 2 ^ n) *
      (memoryBlendTape M E hM hEc hE a ha ha' L).prob z ≤ P₁.prob z)
    (hdom₂ : ∀ z, (1 - 4 * (L : ℝ) ^ 2 / 2 ^ n) *
      (memoryBlendTape M E hM hEc hE b hb hb' L).prob z ≤ P₂.prob z) :
    let advantage := η - (1 - Real.exp (-3 * ε))
    min (Real.sqrt (advantage * 2 ^ n / 8))
      (advantage * 2 ^ n / (2 * (1 / ε ^ 2 + 1 / ε) * 2 ^ k)) ≤ (L : ℝ) := by
  let q := adaptiveLaw (fun v => (memoryLaws (M v) (E v) (hM v) (hEc v) (hE v)).1) L []
  let r (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) := memoryBlendTape M E hM hEc hE c hc hc' L
  let C := 1 / ε ^ 2 + 1 / ε
  let slack := 1 - Real.exp (-3 * ε)
  have htv (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 1) :
      tvDist (r c hc hc') q ≤ C * (L : ℝ) * 2 ^ k / 2 ^ n + slack := by
    have h := memory_mixed_tv M E hM hEc hE (fun _ => c) (fun _ => hc) (fun _ => hc') L [] hε hε₁
    exact h.trans_eq (by ring)
  exact memory_lb_slack P₁ P₂ (r a ha ha') (r b hb hb') q accept L
    (by positivity) (by positivity) (by positivity) hgap
    hacc₀ hacc₁ hwin hdom₁ hdom₂ (htv a ha ha') (htv b hb hb')

end Qatlib.Papers.PurifyLearn24.MainResults
