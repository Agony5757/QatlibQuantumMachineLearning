/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.AccessModel.ActualAccess
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedCircuit
public import Qatlib.Foundations.Information.Instruments.InstrumentCore.ProjectiveMeasurementLaws
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

/-!
# The prepare-and-measure trial for naive amplification

In [TangWright2025], Section 1, the trial prepares a fresh `X |0⟩` and
measures the flag. This module represents that physical trial as one
forward query followed by the test for flag zero. On success the
normalized state carries exactly the intended data and flag zero.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurementLaws
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Computational-basis coordinates with the physical flag zero. -/
def naiveFlagZero (I : Type) [Fintype I] [DecidableEq I] : Finset (I × Bool) :=
  Finset.univ.filter fun z => !z.2

/-- One application of the preparation oracle and one flag test. -/
def naiveAmplificationTrial (I : Type) [Fintype I] [DecidableEq I] :
    ObservedCircuit (I × Bool) :=
  .step .query (.project (Projector (naiveFlagZero I)) (.halt false) (.halt true))

/-- The trial is well formed and has no ordinary gates. -/
theorem naive_amplification_trial_well_formed :
    observedWellFormed (naiveAmplificationTrial I) :=
  ⟨projector_isOrthogonalProjector _, trivial, trivial⟩

/-- The state, measured branch and paid operations in one trial. -/
def naiveAmplificationOutcome (X : Matrix (I × Bool) (I × Bool) ℂ) (start : I × Bool)
    (hit : Bool) : BranchTrace (I × Bool) where
  state := ProjectiveBranch (Projector (naiveFlagZero I)) hit
    (ApplyGate X (Qatlib.Foundations.PureStateMath.Ket start))
  accepted := hit
  queries := 1
  gates := 0
  measurements := 1
  outcomes := [(2, if hit then 1 else 0)]

/-- Both actual trial branches pay one forward query and one test.
The accepted branch denotes a successful test for the physical flag zero. -/
theorem naive_amplification_trial_traces (X : Matrix (I × Bool) (I × Bool) ℂ) (start : I × Bool) :
    observedTraces X (naiveAmplificationTrial I) (Qatlib.Foundations.PureStateMath.Ket start) =
      [naiveAmplificationOutcome X start false, naiveAmplificationOutcome X start true] := rfl

/-- The probability of physical flag zero is the squared preparation amplitude. -/
theorem naive_amplification_flag_mass (X : Matrix (I × Bool) (I × Bool) ℂ) (start : I × Bool) :
    MeasureProb (ApplyGate X (Qatlib.Foundations.PureStateMath.Ket start)) (naiveFlagZero I) =
      preparationAmplitude start (fun z => !z.2) X ^ 2 := by
  rw [preparationAmplitude, Real.sq_sqrt]
  · simp only [MeasureProb, BornProb, naiveFlagZero, Finset.sum_filter, preparationGoodMass,
      applyGate_eq_mulVec_ket]
  · exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity

/-- Upon success, the actual trial retains the desired normalized data
vector tensor the definite flag zero. -/
theorem naive_amplification_trial_success_state (X : Matrix (I × Bool) (I × Bool) ℂ)
    (start : I × Bool) (ha : 0 < preparationAmplitude start (fun z => !z.2) X) :
    ConditionalState (naiveAmplificationOutcome X start true).state =
      some (TensorState (fun i => X (i, false) start /
        (preparationAmplitude start (fun z => !z.2) X : ℂ))
        (Qatlib.Foundations.PureStateMath.Ket false)) := by
  let ψ := ApplyGate X (Qatlib.Foundations.PureStateMath.Ket start)
  let a := preparationAmplitude start (fun z => !z.2) X
  have hm : MeasureProb ψ (naiveFlagZero I) = a ^ 2 := naive_amplification_flag_mass X start
  have hp : 0 < MeasureProb ψ (naiveFlagZero I) := hm.symm ▸ sq_pos_of_pos ha
  change ConditionalState (Collapse ψ (naiveFlagZero I)) = _
  rw [conditionalState_collapse hp]
  congr 1
  funext ⟨i, b⟩
  have hs : Real.sqrt (MeasureProb ψ (naiveFlagZero I)) = a := by
    rw [hm, Real.sqrt_sq ha.le]
  rw [PostMeasure, hs, collapse_apply]
  cases b <;> simp [naiveFlagZero, ψ, a, TensorState, Qatlib.Foundations.PureStateMath.Ket,
    applyGate_eq_mulVec_ket, div_eq_mul_inv, mul_comm]

/-- The sum of the two actual trial branch masses is one for a unitary
preparation. -/
theorem naive_amplification_trial_mass_sum (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) :
    branchMass (naiveAmplificationOutcome X start false).state +
      branchMass (naiveAmplificationOutcome X start true).state = 1 := by
  let ψ := ApplyGate X (Qatlib.Foundations.PureStateMath.Ket start)
  have hU : X ∈ Matrix.unitaryGroup _ ℂ := Matrix.mem_unitaryGroup_iff'.mpr
    (by simpa only [Matrix.star_eq_conjTranspose] using hX)
  have hψ : Normalized ψ := normalized_applyGate hU (normalized_ket start)
  change ProjectiveBranchMass (Projector (naiveFlagZero I)) false ψ +
    ProjectiveBranchMass (Projector (naiveFlagZero I)) true ψ = 1
  have hm := projectiveBranchMass_add (projector_isOrthogonalProjector (naiveFlagZero I)) ψ
  have hnorm : MeasureProb ψ Finset.univ = 1 := hψ
  exact hm.trans hnorm

/-- The classical observation law for a fresh trial is obtained by
taking the Born mass of each branch of the actual measured word. -/
def naiveAmplificationCoin (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (branchMass (naiveAmplificationOutcome X start b).state)) (by
    simp only [Fintype.sum_bool]
    rw [← ENNReal.ofReal_add (branchMass_nonneg _) (branchMass_nonneg _)]
    convert ENNReal.ofReal_one using 1
    rw [add_comm, naive_amplification_trial_mass_sum X hX start])

/-- The successful observation has probability `a^2`. -/
theorem naive_amplification_coin_true (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) :
    naiveAmplificationCoin X hX start true =
      ENNReal.ofReal (preparationAmplitude start (fun z => !z.2) X ^ 2) := by
  rw [naiveAmplificationCoin, PMF.ofFintype_apply]
  congr 1
  change MeasureProb (Collapse (ApplyGate X (Qatlib.Foundations.PureStateMath.Ket start))
      (naiveFlagZero I)) Finset.univ = _
  rw [measureProb_collapse, Finset.inter_univ, naive_amplification_flag_mass]

/-- The failed observation has probability `1-a^2`. -/
theorem naive_amplification_coin_false (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) :
    naiveAmplificationCoin X hX start false =
      ENNReal.ofReal (1 - preparationAmplitude start (fun z => !z.2) X ^ 2) := by
  rw [naiveAmplificationCoin, PMF.ofFintype_apply]
  congr 1
  have ht := naive_amplification_trial_mass_sum X hX start
  have hs : branchMass (naiveAmplificationOutcome X start true).state =
      preparationAmplitude start (fun z => !z.2) X ^ 2 := by
    change MeasureProb (Collapse (ApplyGate X (Qatlib.Foundations.PureStateMath.Ket start))
      (naiveFlagZero I)) Finset.univ = _
    rw [measureProb_collapse, Finset.inter_univ, naive_amplification_flag_mass]
  linarith

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
