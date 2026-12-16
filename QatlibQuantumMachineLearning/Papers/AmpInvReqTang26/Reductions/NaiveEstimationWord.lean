/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AdaptiveForwardPadding
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.NaiveEstimation
public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.Amplification.PiTensorState

@[expose] public section

/-!
# A fixed forward word implementing naive amplitude estimation

In [TangWright2025], Problem 1.1 and Section 1, the naive estimator
measures independent preparation flags. Each fresh register is
swapped into the physical oracle slot, queried once, and swapped
back. The final computational-basis readout sees exactly the original
flag-record law and is decoded by the same estimator.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration
open Qatlib.Concepts.QueryComplexity.Amplification
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpInvReqTang26.AccessModel

variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ}

/-- Exchange the active register with one retained copy. -/
def sampleRegisterSwap (k : Fin N) (p : J × (Fin N → J)) : J × (Fin N → J) :=
  (p.2 k, Function.update p.2 k p.1)

omit [Fintype J] [DecidableEq J] in
/-- The exchange is an involution. -/
private theorem sample_swap_involutive (k : Fin N) : Function.Involutive (sampleRegisterSwap (J := J) k) := by
  intro p
  apply Prod.ext
  · simp [sampleRegisterSwap]
  · funext i
    by_cases hi : i = k <;> simp [sampleRegisterSwap, hi]

/-- A swap, one forward call to the active register, and the same swap. -/
def sampleRegisterWord (J : Type) [DecidableEq J] (k : Fin N) :
    Circuit (J × (Fin N → J)) :=
  [.gate (permMatrix (sampleRegisterSwap k)), .query, .gate (permMatrix (sampleRegisterSwap k))]

/-- A forward query is paid for each copy. -/
def naiveSamplingWord (J : Type) [DecidableEq J] (N : ℕ) : Circuit (J × (Fin N → J)) :=
  (List.finRange N).flatMap (sampleRegisterWord J)

/-- Every known gate in the sampling word is unitary and its exact
forward query count is the number of retained samples. -/
theorem naive_sampling_word_count (J : Type) [Fintype J] [DecidableEq J] (N : ℕ) :
    IsUnitaryCircuit (naiveSamplingWord J N) ∧ QueryCount (naiveSamplingWord J N) = N := by
  have h (L : List (Fin N)) :
      IsUnitaryCircuit (L.flatMap (sampleRegisterWord J)) ∧
        QueryCount (L.flatMap (sampleRegisterWord J)) = L.length := by
    induction L with
    | nil => simp
    | cons k L ih =>
      have hswap := permMatrix_unitary (sample_swap_involutive (J := J) k)
      simp [sampleRegisterWord, hswap, ih.1, ih.2]
  simpa [naiveSamplingWord] using h (List.finRange N)

/-- Each routing gate exchanges the active tensor factor and the stored factor. -/
private theorem apply_sample_swap (k : Fin N) (v : QState J) (w : Fin N → QState J) :
    ApplyGate (permMatrix (sampleRegisterSwap k)) (TensorState v (PiTensorState w)) =
      TensorState (w k) (PiTensorState (Function.update w k v)) := by
  funext ⟨j, r⟩
  rw [applyGate_permMatrix (sample_swap_involutive k)]
  simp only [sampleRegisterSwap, tensorState_apply, piTensorState_apply]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => w i (Function.update r k j i)) (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => Function.update w k v i (r i)) (Finset.mem_univ k)]
  simp only [Function.update_self]
  have h : (∏ i ∈ Finset.univ.erase k, w i (Function.update r k j i)) =
      ∏ i ∈ Finset.univ.erase k, Function.update w k v i (r i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [(Finset.mem_erase.mp hi).1]
  rw [h]
  ring

/-- Swapping into a register, applying the oracle, and swapping back
prepares only that copy and preserves the active register. -/
private theorem sample_step_run (X : Matrix J J ℂ) (k : Fin N)
    (v : QState J) (w : Fin N → QState J) :
    Run (preparationQuery X) (sampleRegisterWord J k) (TensorState v (PiTensorState w)) =
      TensorState v (PiTensorState (Function.update w k (ApplyGate X (w k)))) := by
  have hq : preparationQuery (A := Fin N → J) X = TensorGate X 1 := rfl
  simp only [sampleRegisterWord, run_gate, run_query, run_nil, apply_sample_swap,
    hq, applyGate_tensorGate, applyGate_one, Function.update_self]
  congr 2
  funext i
  by_cases hi : i = k <;> simp [hi]

/-- With one use per fresh register, the final vector is exactly the
product of all prepared states and the untouched active basis state. -/
theorem naive_sampling_word_run (X : Matrix J J ℂ) (start : J) (N : ℕ) :
    Run (preparationQuery X) (naiveSamplingWord J N)
      (TensorState (Ket start) (PiTensorState (fun _ : Fin N => Ket start))) =
      TensorState (Ket start) (PiTensorState (fun _ : Fin N => ApplyGate X (Ket start))) := by
  have h (L : List (Fin N)) (hL : L.Nodup) (w : Fin N → QState J) :
      Run (preparationQuery X) (L.flatMap (sampleRegisterWord J)) (TensorState (Ket start) (PiTensorState w)) =
        TensorState (Ket start) (PiTensorState fun i => if i ∈ L then ApplyGate X (w i) else w i) := by
    induction L generalizing w with
    | nil => simp
    | cons k L ih =>
      obtain ⟨hk, hL⟩ := List.nodup_cons.mp hL
      rw [List.flatMap_cons, run_append, sample_step_run, ih hL]
      congr 2
      funext i
      by_cases hi : i = k <;> simp [hi, hk]
  rw [naiveSamplingWord, h _ (List.nodup_finRange N)]
  simp

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The decoded record uses `true` for a measured zero flag. -/
def naiveWordFlags (p : (I × Bool) × (Fin N → I × Bool)) : Fin N → Bool :=
  fun i => !(p.2 i).2

/-- The computational-basis marginal of the actual fixed word agrees
with every record mass of the independent measured-flag algorithm. -/
theorem naive_sampling_record_born (X : Matrix (I × Bool) (I × Bool) ℂ)
    (hX : Xᴴ * X = 1) (start : I × Bool) (ω : Fin N → Bool) :
    (∑ p with naiveWordFlags p = ω,
      BornProb (Run (preparationQuery X) (naiveSamplingWord (I × Bool) N)
        (TensorState (Ket start) (PiTensorState (fun _ : Fin N => Ket start)))) p) =
      (naiveEstimationRecords X hX start N).prob ω := by
  let ψ := ApplyGate X (Ket start)
  let a := preparationAmplitude start (fun z => !z.2) X
  have hsingle (b : Bool) :
      (∑ z : I × Bool, if (!z.2) = b then BornProb ψ z else 0) =
        if b then a ^ 2 else 1 - a ^ 2 := by
    have ht : (∑ z : I × Bool, if (!z.2) = true then BornProb ψ z else 0) = a ^ 2 := by
      rw [← Finset.sum_filter]
      exact naive_amplification_flag_mass X start
    have hU : X ∈ Matrix.unitaryGroup _ ℂ := Matrix.mem_unitaryGroup_iff'.mpr hX
    have hnorm : (∑ z, BornProb ψ z) = 1 := normalized_applyGate hU (normalized_ket start)
    cases b
    · have hsum : (∑ z : I × Bool, if (!z.2) = false then BornProb ψ z else 0) +
          (∑ z : I × Bool, if (!z.2) = true then BornProb ψ z else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hnorm]
        apply Finset.sum_congr rfl
        intro z _
        cases z.2 <;> simp
      change (∑ z : I × Bool, if (!z.2) = false then BornProb ψ z else 0) = 1 - a ^ 2
      linarith
    · exact ht
  rw [naive_sampling_word_run, naive_estimation_record_probability, Finset.sum_filter,
    Fintype.sum_prod_type]
  change (∑ j : I × Bool, ∑ r : Fin N → I × Bool,
    if (fun i => !(r i).2) = ω then BornProb (TensorState (Ket start)
      (PiTensorState (fun _ : Fin N => ψ))) (j, r) else 0) = _
  simp only [bornProb_tensorState, bornProb_piTensorState]
  have hfactor (j : I × Bool) :
      (∑ r : Fin N → I × Bool, if (fun i => !(r i).2) = ω then
        BornProb (Ket start) j * (∏ i, BornProb ψ (r i)) else 0) =
      BornProb (Ket start) j * (∑ r : Fin N → I × Bool,
        if (fun i => !(r i).2) = ω then ∏ i, BornProb ψ (r i) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    split <;> simp_all
  have htotal : (∑ j : I × Bool, BornProb (Ket start) j) = 1 := normalized_ket start
  have hprod : (∏ i : Fin N, ∑ z : I × Bool,
      if (!z.2) = ω i then BornProb ψ z else 0) =
        ∏ i : Fin N, if ω i then a ^ 2 else 1 - a ^ 2 :=
    Finset.prod_congr rfl (fun i _ => hsingle (ω i))
  rw [Finset.sum_congr rfl (fun j _ => hfactor j), ← Finset.sum_mul, htotal, one_mul,
    ← hprod, Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hr : (fun i => !(r i).2) = ω
  · rw [ite_eq_left hr]
    apply Finset.prod_congr rfl
    intro i _
    exact (ite_eq_left (congrFun hr i)).symm
  · rw [ite_eq_right hr]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- The fixed word uses the paper's finite preparation-access interface,
with the estimate decoded from its final basis label. -/
def naiveFixedEstimator (start : I × Bool) (N : ℕ) :
    PreparationAlgorithm (I × Bool) (Fin N → I × Bool) :=
  { forwardPreparationOfWord (naiveSamplingWord (I × Bool) N)
      (naive_sampling_word_count (I × Bool) N).1
      (TensorState (Ket start) (PiTensorState (fun _ : Fin N => Ket start)))
      (normalized_tensorState (normalized_ket start)
        (normalized_piTensorState (fun _ => normalized_ket start)))
      start (fun z => !z.2) with
    value := fun p => naiveAmplitudeEstimate (naiveWordFlags p) }

/-- With the original budget, the actual fixed forward word satisfies
the paper's strict estimation contract for every unitary oracle. -/
theorem naive_fixed_estimator_solves (start : I × Bool) (eps : ℝ) (he : 0 < eps) :
    SolvesEstimation (naiveFixedEstimator start (naiveEstimationBudget eps))
      (naiveEstimationBudget eps) eps := by
  intro X hX
  let N := naiveEstimationBudget eps
  let C := naiveSamplingWord (I × Bool) N
  let init := TensorState (Ket start) (PiTensorState (fun _ : Fin N => Ket start))
  let a := preparationAmplitude start (fun z => !z.2) X
  let good := fun (ω : Fin N → Bool) => |naiveAmplitudeEstimate ω - a| < eps
  have hCount : QueryCount C = N := (naive_sampling_word_count (I × Bool) N).2
  have hWord := (naive_sampling_word_count (I × Bool) N).1
  have hInit : Normalized init := normalized_tensorState (normalized_ket start)
    (normalized_piTensorState (fun _ => normalized_ket start))
  let A := forwardPreparationOfWord C hWord init hInit start (fun z => !z.2)
  have hValue (n : ℕ) : preparationRun (naiveFixedEstimator start N) X n = preparationRun A X n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [preparationRun, preparationRun, ih]
      rfl
  have hRun : preparationRun (naiveFixedEstimator start N) X N =
      Run (preparationQuery X) C init := by
    calc
      _ = preparationRun A X N := hValue N
      _ = preparationRun A X (QueryCount C) := congrArg (preparationRun A X) hCount.symm
      _ = _ := forward_preparation_of_word_run C hWord init hInit start (fun z => !z.2) X
  change (∑ p, if good (naiveWordFlags p) then
    ‖preparationRun (naiveFixedEstimator start N) X N p‖ ^ 2 else 0) ≥ 0.99
  rw [hRun]
  let weight := BornProb (Run (preparationQuery X) C init)
  change (∑ p, if good (naiveWordFlags p) then weight p else 0) ≥ 0.99
  have h0 : (∑ p, if good (naiveWordFlags p) then weight p else 0) =
      ∑ ω, if good ω then (naiveEstimationRecords X hX start N).prob ω else 0 := by
    calc
      _ = ∑ p, ∑ ω, if naiveWordFlags p = ω ∧ good ω then weight p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        simp [ite_and]
      _ = ∑ ω, ∑ p, if naiveWordFlags p = ω ∧ good ω then weight p else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro ω _
        by_cases hω : good ω
        · simp only [hω, and_true, ite_true, ← Finset.sum_filter]
          exact naive_sampling_record_born X hX start ω
        · simp [hω]
  obtain ⟨hN, hBudget, _⟩ := naive_estimation_budget_bounds eps he
  obtain ⟨ha, haOne⟩ := preparationAmplitude_bounds start (fun z => !z.2) X hX
  obtain ⟨ht, hf⟩ := naive_estimation_shot_masses X hX start
  rw [h0, ← Finset.sum_filter]
  exact naive_amplitude_estimate_success_mass hN (naiveEstimationShotLaw X hX start)
    a eps ha haOne he ht hf hBudget

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
