/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTObservableConfidence
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTConfidenceCount

@[expose] public section

/-!
# A prescribed error and confidence for the raw HKOT base learner

Theorem 2.1 and Proposition 2.4 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
give any requested confidence by repeating the base observations.
The target accuracy and confidence determine the two-arm copy counts
and the number of repetitions before the oracle is queried.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

/-- In every dimension at least two the requested tolerance fixes the number of shots
per input column, and the failure probability fixes the repetition budget independently
of the unknown unitary. Each repetition uses both bases and every column once per shot. -/
theorem hkot_requested_base_confidence (d : ℕ) (δ η : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : 0 < η) (hη' : η < 1) :
    let ε := δ / 75
    let N := hkotRawCopyCount (d + 2) ((ε / 82) ^ 2)
    ∃ (M : ℕ) (fallback : Fin M),
      (M : ℝ) ≤ 4 * Real.log η⁻¹ + 1 ∧
      2 * ((d + 2 : ℕ) : ℝ) * N * M ≤
        2 * ((d + 2 : ℕ) : ℝ) * (311297 * ((d + 2 : ℕ) : ℝ) / (ε / 82) ^ 2) *
          (4 * Real.log η⁻¹ + 1) ∧
      ∀ Z : Matrix.unitaryGroup (Fin (d + 2)) ℂ,
        let μ := (hkotRawTrialLaw Z N).prod (hkotRawTrialLaw (hkotFourierInput Z) N)
        (Measure.pi (fun _ : Fin M => μ)).real
          {r : Fin M → (Fin (d + 2) → Fin N → QState (Fin (d + 2))) ×
              (Fin (d + 2) → Fin N → QState (Fin (d + 2))) |
            δ < projectiveOperatorError (hkotRepeatedBorelOutput 0 ε fallback r).val Z.val} ≤ η := by
  intro ε N
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hε' : ε ≤ 1 / 8 := by dsimp only [ε]; linarith
  obtain ⟨M, hM, hbound, htail⟩ := hkot_confidence_repetition_count η hη hη'
  let fallback : Fin M := ⟨0, hM⟩
  refine ⟨M, fallback, hbound, ?_, ?_⟩
  · have hsmall : (ε / 82) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 / 8 - ε), mul_nonneg hε.le (sub_nonneg.mpr hε')]
    have hN := (hkot_raw_copy_count_bounds (d + 2) (by omega)
      (by positivity : 0 < (ε / 82) ^ 2) hsmall).2.2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hN (by positivity)) hbound (by positivity)
      (by positivity)
  · intro Z μ
    let coords (U : Matrix.unitaryGroup (Fin (d + 2)) ℂ) (i : Fin (d + 2)) :=
      hkotOrthogonalCoordinates (d + 1) (fun row => U.val row i) (hkot_oracle_column_normalized U i)
    have h := hkot_repeated_borel_source_accuracy Z 0 (0 : Fin (d + 1)) (coords Z)
      (coords (hkotFourierInput Z)) (by simp) ε hε hε' fallback
    have hscale : 75 * ε = δ := by dsimp only [ε]; ring
    rw [hscale] at h
    exact h.trans htail

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
