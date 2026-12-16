/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AmplificationLowerBound
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledDecontrol

@[expose] public section

/-!
# Lower bounds for controlled forward calls

The controlled extension in [TangWright2025], Remark 3.5, uses the
finite cyclic form of the separately cited decontrol theorem. The
converted word has the same number of forward calls and the mixture
preserves the phase-invariant task guarantees. The conversion itself
is an explicit hypothesis.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Qatlib.Papers.AmpInvReqTang26.AccessModel

/-- Given the cited finite-phase conversion in its strict range, Theorem
1.4 applies to fixed words with genuine controlled forward access. -/
theorem theorem1_4_controlled_forward_amplification
    (hDecontrol : FinitePhaseForwardDecontrol) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Bool × Fin anc)) (hd : 0 < d),
        0 < aStar → aStar < 0.125 → 8 * C < ((2 * d : ℕ) : ℝ) →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesControlledAmplification Alg n aStar →
        c * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, C, hc, hC, hforward⟩ := theorem1_4_forward_amplification
  refine ⟨c, C, hc, hC, ?_⟩
  intro d anc aStar n Alg hd hpos hsmall hlarge hstart hgood hAmp
  obtain ⟨W⟩ := hDecontrol (Fin (2 * d)) (Fin anc) Alg n (n + 1) (by omega)
  exact hforward d W.anc aStar n W.forward hd hpos hsmall hlarge
    (W.start_eq.trans hstart) (W.good_eq.trans hgood)
    (decontrolled_solves_amplification W aStar hAmp)

/-- Given the cited finite-phase conversion in its strict range, Theorem
1.5 applies to fixed words with genuine controlled forward access. -/
theorem theorem1_5_controlled_forward_estimation
    (hDecontrol : FinitePhaseForwardDecontrol) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Bool × Fin anc)) (hd : 0 < d),
        0 < eps → eps < 0.025 → 8 * C < ((2 * d : ℕ) : ℝ) →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesControlledEstimation Alg n eps →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, C, hc, hC, hforward⟩ := theorem1_5_forward_estimation
  refine ⟨c, C, hc, hC, ?_⟩
  intro d anc eps n Alg hd hpos hsmall hlarge hstart hgood hEst
  obtain ⟨W⟩ := hDecontrol (Fin (2 * d)) (Fin anc) Alg n (n + 1) (by omega)
  exact hforward d W.anc eps n W.forward hd hpos hsmall hlarge
    (W.start_eq.trans hstart) (W.good_eq.trans hgood)
    (decontrolled_solves_estimation W eps hEst)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
