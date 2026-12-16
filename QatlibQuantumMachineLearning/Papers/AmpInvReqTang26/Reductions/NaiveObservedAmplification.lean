/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AdaptiveForwardPadding
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveCappedAmplification

@[expose] public section

/-!
# The measured capped amplification circuit

A failed trial is followed by a basis measurement and a known permutation
of the measured basis state to the designated fresh input. This realizes
discard and reprepare in the finite measured-circuit model and counts
only the original forward oracle calls. The reduced output agrees with
the capped retry density for [TangWright2025], Problem 1.1.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped ENNReal

section BasisReset

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Measure the full basis and send every measured basis vector to the
same fresh state before continuing. -/
def basisResetThen (start : J) (next : ObservedCircuit J) : ObservedCircuit J :=
  let e := Fintype.equivFin J
  .measure _ e (fun k => .step (.gate (permMatrix (Equiv.swap start (e.symm k)))) next)

/-- The observed basis reset preserves well-formedness. -/
private theorem basis_reset_well_formed (start : J) (P : ObservedCircuit J)
    (hP : observedWellFormed P) : observedWellFormed (basisResetThen start P) := by
  intro k
  let s := Equiv.swap start ((Fintype.equivFin J).symm k)
  exact ⟨permMatrix_unitary (show Function.Involutive (s : J → J) from fun x => s.symm_apply_apply x), hP⟩

/-- The basis reset adds no forward queries to the continuation. -/
private theorem basis_reset_budget_le (start : J) (P : ObservedCircuit J) (B : ℕ)
    (hP : observedQueryBudget P ≤ B) : observedQueryBudget (basisResetThen start P) ≤ B := by
  unfold basisResetThen
  rw [observedQueryBudget]
  exact Finset.sup_le fun _ _ => hP

/-- A measured coordinate retains its original scalar and is prepared
in the fixed basis state by the corresponding reset gate. -/
private theorem basis_reset_branch (start : J) (ψ : QState J) (k : Fin (Fintype.card J)) :
    ApplyGate (permMatrix (Equiv.swap start ((Fintype.equivFin J).symm k)))
      (Collapse ψ (Finset.univ.filter (fun x : J => Fintype.equivFin J x = k))) =
      ψ ((Fintype.equivFin J).symm k) • Qatlib.Foundations.PureStateMath.Ket start := by
  let e := Fintype.equivFin J
  let s := Equiv.swap start (e.symm k)
  have hs : Function.Involutive (s : J → J) := fun x => s.symm_apply_apply x
  have he : s start = e.symm k := Equiv.swap_apply_left _ _
  funext x
  rw [applyGate_permMatrix hs, collapse_apply]
  by_cases hx : x = start
  · subst x
    simp [he, e]
  · have hne : s x ≠ e.symm k := fun h => hx (s.injective (h.trans he.symm))
    have hne' : e (s x) ≠ k := fun h => hne (e.injective (h.trans (e.apply_symm_apply k).symm))
    simp [hne', e, ket_ne hx]

/-- Express the reset density as a sum of its independent, reset basis branches. -/
private theorem basis_reset_output_entry (X : Matrix J J ℂ) (start : J) (P : ObservedCircuit J)
    (ψ : QState J) (i j : J) :
    observedOutputEntry X (basisResetThen start P) ψ i j =
      ∑ x : J, observedOutputEntry X P
        (ψ x • Qatlib.Foundations.PureStateMath.Ket start) i j := by
  let e := Fintype.equivFin J
  simp only [basisResetThen, observedOutputEntry, observedTraces, List.map_flatten,
    List.sum_flatten, List.map_map, Function.comp_def, List.map_ofFn, List.sum_ofFn,
    basis_reset_branch]
  exact e.symm.sum_comp fun x => observedOutputEntry X P
    (ψ x • Qatlib.Foundations.PureStateMath.Ket start) i j

omit [Fintype J] [DecidableEq J] in
/-- The outer product of a scalar multiple carries its squared-modulus weight. -/
private theorem outer_entry_smul (c : ℂ) (ψ : QState J) (i j : J) :
    (c • ψ) i * star ((c • ψ) j) = ((‖c‖ ^ 2 : ℝ) : ℂ) * (ψ i * star (ψ j)) := by
  have hc : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  simp only [Pi.smul_apply, smul_eq_mul, star_mul]
  rw [← hc]
  ring

/-- One query and flag test splits the output into its two branch contributions. -/
private theorem query_test_output_entry (X M : Matrix J J ℂ) (P Q : ObservedCircuit J)
    (ψ : QState J) (i j : J) :
    observedOutputEntry X (.step .query (.project M P Q)) ψ i j =
      observedOutputEntry X P (ProjectiveBranch M false (ApplyGate X ψ)) i j +
      observedOutputEntry X Q (ProjectiveBranch M true (ApplyGate X ψ)) i j := by
  simp [observedOutputEntry, observedTraces, List.map_map, Function.comp_def]

end BasisReset

variable {I : Type} [Fintype I] [DecidableEq I]

/-- At most `B` physical forward trials, with the measured input register
reset after failures and the fresh basis state returned on timeout. -/
def naiveCappedObservedCircuit (start : I × Bool) : ℕ → ObservedCircuit (I × Bool)
  | 0 => .halt false
  | B + 1 => .step .query (.project (Projector (naiveFlagZero I))
      (basisResetThen start (naiveCappedObservedCircuit start B)) (.halt true))

/-- The measured reset circuit is well formed. -/
theorem naive_capped_observed_well_formed (start : I × Bool) (B : ℕ) :
    observedWellFormed (naiveCappedObservedCircuit start B) := by
  induction B with
  | zero => trivial
  | succ B ih => exact ⟨projector_isOrthogonalProjector _, basis_reset_well_formed _ _ ih, trivial⟩

/-- Every branch uses at most the specified number of forward calls. -/
theorem naive_capped_observed_query_bound (start : I × Bool) (B : ℕ) :
    observedQueryBudget (naiveCappedObservedCircuit start B) ≤ B := by
  induction B with
  | zero => rfl
  | succ B ih =>
    change max (observedQueryBudget (basisResetThen start (naiveCappedObservedCircuit start B))) 0 + 1 ≤ B + 1
    rw [max_eq_left (Nat.zero_le _)]
    exact Nat.succ_le_succ (basis_reset_budget_le _ _ _ ih)

/-- The physical accepted raw branch factors as the source amplitude
times its normalized good-state vector. -/
private theorem naive_trial_raw_good_vector (X : Matrix (I × Bool) (I × Bool) ℂ)
    (start : I × Bool) (ha : 0 < preparationAmplitude start (fun z => !z.2) X) :
    (naiveAmplificationOutcome X start true).state =
      (preparationAmplitude start (fun z => !z.2) X : ℂ) •
        preparationGoodVector start (fun z => !z.2) X := by
  let a := preparationAmplitude start (fun z => !z.2) X
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  funext ⟨i, b⟩
  change Collapse (ApplyGate X (Qatlib.Foundations.PureStateMath.Ket start))
    (naiveFlagZero I) (i, b) = _
  rw [collapse_apply]
  cases b
  · simp [naiveFlagZero, preparationGoodVector, applyGate_eq_mulVec_ket]
    change X (i, false) start = (a : ℂ) * (X (i, false) start / (a : ℂ))
    field_simp
  · simp [naiveFlagZero, preparationGoodVector]

/-- The output density on a possibly unnormalized fresh-input branch is
the success and timeout mixture scaled by the branch probability. -/
private theorem naive_capped_observed_entry_scaled (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (ha : 0 < preparationAmplitude start (fun z => !z.2) X)
    (B : ℕ) (c : ℂ) (i j : I × Bool) :
    let a := preparationAmplitude start (fun z => !z.2) X
    let q := 1 - a ^ 2
    let v := preparationGoodVector start (fun z => !z.2) X
    let e := Qatlib.Foundations.PureStateMath.Ket start
    observedOutputEntry X (naiveCappedObservedCircuit start B) (c • e) i j =
      ((‖c‖ ^ 2 : ℝ) : ℂ) *
        (((1 - q ^ B : ℝ) : ℂ) * (v i * star (v j)) + ((q ^ B : ℝ) : ℂ) * (e i * star (e j))) := by
  let a := preparationAmplitude start (fun z => !z.2) X
  let q := 1 - a ^ 2
  let v := preparationGoodVector start (fun z => !z.2) X
  let e := Qatlib.Foundations.PureStateMath.Ket start
  let bad := (naiveAmplificationOutcome X start false).state
  have hRaw := naive_trial_raw_good_vector X start ha
  have hGoodMass : branchMass (naiveAmplificationOutcome X start true).state = a ^ 2 := by
    change MeasureProb (Collapse (ApplyGate X e) (naiveFlagZero I)) Finset.univ = _
    rw [measureProb_collapse, Finset.inter_univ, naive_amplification_flag_mass]
  have hBadMass : (∑ k, ‖bad k‖ ^ 2) = q := by
    have h := naive_amplification_trial_mass_sum X hX start
    rw [hGoodMass] at h
    change branchMass bad + a ^ 2 = 1 at h
    change branchMass bad = _
    dsimp only [q]
    linarith
  have hBranch (b : Bool) (z : ℂ) :
      ProjectiveBranch (Projector (naiveFlagZero I)) b (ApplyGate X (z • e)) =
        z • (naiveAmplificationOutcome X start b).state := by
    change (if b then Projector (naiveFlagZero I) else 1 - Projector (naiveFlagZero I)) *ᵥ
        (X *ᵥ (z • e)) = _
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    rfl
  induction B generalizing c with
  | zero =>
    simp only [naiveCappedObservedCircuit, observedOutputEntry, observedTraces, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, pow_zero, sub_self, Complex.ofReal_zero,
      zero_mul, zero_add, Complex.ofReal_one, one_mul, outer_entry_smul]
  | succ B ih =>
    dsimp only
    rw [naiveCappedObservedCircuit, query_test_output_entry]
    change observedOutputEntry X (basisResetThen start (naiveCappedObservedCircuit start B))
      (ProjectiveBranch (Projector (naiveFlagZero I)) false (ApplyGate X (c • e))) i j +
      observedOutputEntry X (.halt true)
        (ProjectiveBranch (Projector (naiveFlagZero I)) true (ApplyGate X (c • e))) i j = _
    rw [hBranch false c, hBranch true c, basis_reset_output_entry]
    have hsum : (∑ k : I × Bool, ((‖(c • bad) k‖ ^ 2 : ℝ) : ℂ)) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * (q : ℂ) := by
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.ofReal_mul,
        ← Finset.mul_sum, ← Complex.ofReal_sum, hBadMass]
    simp_rw [ih]
    simp only [← Finset.sum_mul]
    rw [hsum]
    simp only [observedOutputEntry, observedTraces, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, hRaw, outer_entry_smul, Complex.norm_real, Real.norm_of_nonneg ha.le,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, pow_succ]
    dsimp only [q, a]
    simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul]
    ring

/-- The explicit measured circuit produces the same unconditioned
good-state and fallback mixture as the actual capped retry receipts. -/
theorem naive_capped_observed_output (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (B : ℕ)
    (ha : 0 < preparationAmplitude start (fun z => !z.2) X) (i j : I × Bool) :
    observedOutputEntry X (naiveCappedObservedCircuit start B)
        (Qatlib.Foundations.PureStateMath.Ket start) i j =
      naiveCappedAmplificationOutput X hX start B i j := by
  let a := preparationAmplitude start (fun z => !z.2) X
  let q := (1 - a ^ 2) ^ B
  have hbase : 0 ≤ 1 - a ^ 2 := by
    apply sub_nonneg.mpr
    simpa only [one_pow] using pow_le_pow_left₀ ha.le
      (preparationAmplitude_bounds start (fun z => !z.2) X hX).2 2
  have hq : q ≤ 1 :=
    by simpa only [one_pow] using pow_le_pow_left₀ hbase (by linarith [sq_nonneg a] : 1 - a ^ 2 ≤ 1) B
  have h := naive_capped_observed_entry_scaled X hX start ha B (1 : ℂ) i j
  unfold naiveCappedAmplificationOutput
  rw [naive_capped_success_mass, ENNReal.toReal_ofReal (sub_nonneg.mpr hq), naive_capped_success_vector _ _ ha]
  simp [naiveCappedReturnedState, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, q, a] at h ⊢
  exact h

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
