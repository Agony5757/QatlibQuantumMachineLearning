/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AmplificationReadout
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Good and bad branches of the double-marked preparation

The circuit in [TangWright2025], Proposition 4.2 (proof, p. 16 of
[the second arXiv version](https://arxiv.org/abs/2507.23787v2)),
prepares both marked coefficients and retains every unmarked
coefficient in the complementary flag sector. The figure uses flag
one for the good component. The source preparation oracle in Problem
1.1 adds a flag flip and uses flag zero. The normalized expansion
chooses an arbitrary unit vector in any zero-weight branch.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.QueryComplexity.MarkingOracle
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.Reductions

/-- The unnormalized good data vector has the two trace coefficients. -/
def twoTraceGoodComponent (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ) : QState (Fin d) :=
  fun i => if i = (⟨0, by omega⟩ : Fin d) then markedTraceZero u
    else if i = (⟨1, hd⟩ : Fin d) then markedTraceOne u else 0

/-- The unnormalized bad data vector retains the entire unmarked part of the
conjugated zero column. -/
def twoTraceBadComponent (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ) : QState (Fin d) :=
  fun i => if i = (⟨0, by omega⟩ : Fin d) ∨ i = (⟨1, hd⟩ : Fin d) then 0
    else ((sourcePreparation d)ᴴ * Matrix.diagonal u * sourcePreparation d) i ⟨0, by omega⟩

/-- The printed double-marking circuit before the final flag convention
is changed to that of Problem 1.1. -/
def sourceTwoTraceCircuit (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ) :
    Matrix (Fin d × Bool) (Fin d × Bool) ℂ :=
  markingCircuit (fun i => decide (i = (⟨0, by omega⟩ : Fin d) ∨ i = (⟨1, hd⟩ : Fin d)))
    (sourcePreparation d) (Matrix.diagonal u)

/-- A standard basis state on the zero flag is the zero-flag lift of its data basis state. -/
private theorem pair_zero_ket (d : ℕ) (i₀ : Fin d) :
    Qatlib.Foundations.PureStateMath.Ket (i₀, false) = zeroFlag (Pi.single i₀ 1) := by
  funext ⟨i, b⟩
  cases b <;> simp [Qatlib.Foundations.PureStateMath.Ket, zeroFlag, Pi.single_apply]

/-- The actual two-trace preparation produces both unnormalized branch
vectors, including all amplitudes in the bad sector. -/
theorem two_trace_preparation_branches (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ) :
    ApplyGate (twoTracePreparation d hd u)
      (Qatlib.Foundations.PureStateMath.Ket ((⟨0, by omega⟩ : Fin d), false)) =
      fun x => if x.2 then twoTraceBadComponent d hd u x.1 else twoTraceGoodComponent d hd u x.1 := by
  funext ⟨i, b⟩
  cases b with
  | false =>
    rw [applyGate_eq_mulVec_ket, twoTracePreparation_good_entry]
    rfl
  | true =>
    rw [pair_zero_ket, ApplyGate, twoTracePreparation, zeroGoodCircuit, ← Matrix.mulVec_mulVec,
      markMatrix_mulVec]
    simp only [↓reduceIte, Bool.not_true]
    rw [markingCircuit, ← Matrix.mulVec_mulVec, liftFlag_zeroFlag, markMatrix_mulVec,
      Matrix.mulVec_single_one]
    by_cases hm : i = (⟨0, by omega⟩ : Fin d) ∨ i = (⟨1, hd⟩ : Fin d)
    · simp [twoTraceBadComponent, zeroFlag, hm]
    · simp [twoTraceBadComponent, zeroFlag, hm]

/-- The very same unnormalized components appear at opposite flag values
in the printed circuit. -/
theorem source_two_trace_circuit_branches (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ) :
    ApplyGate (sourceTwoTraceCircuit d hd u)
      (Qatlib.Foundations.PureStateMath.Ket ((⟨0, by omega⟩ : Fin d), false)) =
      fun x => if x.2 then twoTraceGoodComponent d hd u x.1 else twoTraceBadComponent d hd u x.1 := by
  let ψ := Qatlib.Foundations.PureStateMath.Ket ((⟨0, by omega⟩ : Fin d), false)
  have hflip : twoTracePreparation d hd u = markMatrix (fun _ => true) * sourceTwoTraceCircuit d hd u := rfl
  funext ⟨i, b⟩
  have h := congrFun (two_trace_preparation_branches d hd u) (i, !b)
  change ((twoTracePreparation d hd u) *ᵥ ψ) (i, !b) = _ at h
  rw [hflip, ← Matrix.mulVec_mulVec, markMatrix_mulVec] at h
  cases b <;> exact h

/-- The exact bad-branch weight is the complement of the marked trace weight. -/
theorem two_trace_preparation_branch_weights (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    (∑ i, ‖twoTraceGoodComponent d hd u i‖ ^ 2) =
        ‖markedTraceZero u‖ ^ 2 + ‖markedTraceOne u‖ ^ 2 ∧
      (∑ i, ‖twoTraceBadComponent d hd u i‖ ^ 2) =
        1 - ‖markedTraceZero u‖ ^ 2 - ‖markedTraceOne u‖ ^ 2 := by
  let ψ := Qatlib.Foundations.PureStateMath.Ket ((⟨0, by omega⟩ : Fin d), false)
  have hgCol (i : Fin d) :
      twoTracePreparation d hd u (i, false) (⟨0, by omega⟩, false) =
        twoTraceGoodComponent d hd u i := by
    have h := congrFun (two_trace_preparation_branches d hd u) (i, false)
    simpa only [applyGate_eq_mulVec_ket, Bool.false_eq_true, ite_false] using h
  have hg : (∑ i, ‖twoTraceGoodComponent d hd u i‖ ^ 2) =
      ‖markedTraceZero u‖ ^ 2 + ‖markedTraceOne u‖ ^ 2 := by
    have h := two_trace_preparation_good_mass d hd u
    simpa only [preparationGoodMass, Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_false,
      Bool.not_true, ite_true, Bool.false_eq_true, ite_false, zero_add, hgCol] using h
  refine ⟨hg, ?_⟩
  have hn : Normalized (ApplyGate (twoTracePreparation d hd u) ψ) :=
    normalized_applyGate (twoTracePreparation_unitary d hd u hu) (normalized_ket _)
  have htot : (∑ i, ‖twoTraceBadComponent d hd u i‖ ^ 2) +
      (∑ i, ‖twoTraceGoodComponent d hd u i‖ ^ 2) = 1 := by
    change Normalized (ApplyGate (twoTracePreparation d hd u)
      (Qatlib.Foundations.PureStateMath.Ket ((⟨0, by omega⟩ : Fin d), false))) at hn
    simpa only [Normalized, two_trace_preparation_branches, Fintype.sum_prod_type,
      Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, Finset.sum_add_distrib] using hn
  linarith

/-- A branch vector can always be written as its nonnegative amplitude times
a normalized state, with the usual normalization for positive weight. -/
private theorem normalize_branch_with_zero {I : Type} [Fintype I] [DecidableEq I]
    (i₀ : I) (v : QState I) :
    let a := Real.sqrt (∑ i, ‖v i‖ ^ 2)
    ∃ w : QState I, Normalized w ∧ (∀ i, (a : ℂ) * w i = v i) ∧
      (0 < a → ∀ i, w i = v i / (a : ℂ)) := by
  let m := ∑ i, ‖v i‖ ^ 2
  change ∃ w : QState I, Normalized w ∧ (∀ i, (Real.sqrt m : ℂ) * w i = v i) ∧ _
  by_cases hm : m = 0
  · refine ⟨Qatlib.Foundations.PureStateMath.Ket i₀, normalized_ket i₀, ?_, ?_⟩
    · intro i
      have hpow : ‖v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hm i (Finset.mem_univ i)
      have hz : v i = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (v i)])
      simp [hm, hz]
    · change 0 < Real.sqrt m → _
      simp [hm]
  · have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hmPos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
    have haPos := Real.sqrt_pos.2 hmPos
    have ha0 : (Real.sqrt m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 haPos.ne'
    refine ⟨fun i => v i / (Real.sqrt m : ℂ), ?_, ?_, fun _ _ => rfl⟩
    · unfold Normalized
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg haPos.le, div_pow,
        ← Finset.sum_div, Real.sq_sqrt hm0]
      exact div_self hm
    · intro i
      field_simp

/-- Proposition 4.2's complete normalized output, at either flag convention.
The branch vectors agree with the displayed quotients whenever their branch
weights are positive. In particular, the bad branch can have zero weight
when `d = 2`. -/
theorem two_trace_preparation_normalized_branches (d : ℕ) (hd : 1 < d) (u : Fin d → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) :
    let a := Real.sqrt (‖markedTraceZero u‖ ^ 2 + ‖markedTraceOne u‖ ^ 2)
    let b := Real.sqrt (1 - ‖markedTraceZero u‖ ^ 2 - ‖markedTraceOne u‖ ^ 2)
    let ψ := Qatlib.Foundations.PureStateMath.Ket ((⟨0, by omega⟩ : Fin d), false)
    ∃ good bad : QState (Fin d), Normalized good ∧ Normalized bad ∧
      (ApplyGate (twoTracePreparation d hd u) ψ =
        fun x => if x.2 then (b : ℂ) * bad x.1 else (a : ℂ) * good x.1) ∧
      (ApplyGate (sourceTwoTraceCircuit d hd u) ψ =
        fun x => if x.2 then (a : ℂ) * good x.1 else (b : ℂ) * bad x.1) ∧
      (0 < a → ∀ i, good i = twoTraceGoodComponent d hd u i / (a : ℂ)) ∧
      (0 < b → ∀ i, bad i = twoTraceBadComponent d hd u i / (b : ℂ)) := by
  obtain ⟨hg, hb⟩ := two_trace_preparation_branch_weights d hd u hu
  have hGood := normalize_branch_with_zero (⟨0, by omega⟩ : Fin d) (twoTraceGoodComponent d hd u)
  have hBad := normalize_branch_with_zero (⟨0, by omega⟩ : Fin d) (twoTraceBadComponent d hd u)
  dsimp only at hGood hBad ⊢
  rw [hg] at hGood
  rw [hb] at hBad
  obtain ⟨good, hgn, hgv, hgr⟩ := hGood
  obtain ⟨bad, hbn, hbv, hbr⟩ := hBad
  refine ⟨good, bad, hgn, hbn, ?_, ?_, hgr, hbr⟩
  · rw [two_trace_preparation_branches]
    funext ⟨i, flag⟩
    cases flag
    · exact (hgv i).symm
    · exact (hbv i).symm
  · rw [source_two_trace_circuit_branches]
    funext ⟨i, flag⟩
    cases flag
    · exact (hbv i).symm
    · exact (hgv i).symm

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
