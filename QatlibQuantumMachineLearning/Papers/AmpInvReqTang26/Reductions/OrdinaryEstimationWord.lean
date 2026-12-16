/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.AmplitudeCore.PreparedReadout.PreparedAmplitudeEstimation
public import Qatlib.Concepts.Dynamics.Evolution.CoherentSim.CoherentOAA.AdjointWord

@[expose] public section

/-!
# Prepared phase estimation with ordinary oracle directions

For the comparison in [TangWright2025], Theorem 1.3, the counted
[BrassardEtAl2002] word can use ordinary preparation and inverse
preparation. Within each iterate the preparation gates conjugate the
controlled, known source reflection. On the inactive branch they cancel.
The same full output vector and preparation-access count therefore hold.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AmplitudeCore.PreparedReadout
open Qatlib.Concepts.BlockEncoding.LCU (select)
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.CopyEvolution.Discriminate (parallel_select_mul)
open Qatlib.Concepts.LchsSimulation.StaticLchs (preparedMark)
open Qatlib.Concepts.LocalMachine.LocalTransport (controlOracle controlOracle_mul)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (ReflectionAbout outerProduct)
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.SpectralReadout.OffGridPhaseReadout

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The preparation oracle acts only on the system, ignoring both
the phase counter and the Boolean control for the iterate. -/
def ordinaryAEOracle (M : ℕ) (X : Matrix I I ℂ) : Matrix (Fin M × (Bool × I)) (Fin M × (Bool × I)) ℂ :=
  TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (TensorGate (1 : Matrix Bool Bool ℂ) X)

omit [Fintype I] [DecidableEq I] in
/-- The tensor of a Boolean identity with a system gate is constant
selection on the Boolean register. -/
private theorem tensor_gate_select_const (X : Matrix I I ℂ) :
    TensorGate (1 : Matrix Bool Bool ℂ) X = select (fun _ : Bool => X) := by
  ext ⟨b, i⟩ ⟨c, j⟩
  simp only [tensorGate_apply, select, Matrix.of_apply, Matrix.one_apply]
  split <;> simp_all

/-- Conjugating a controlled known gate by two ordinary unknown
directions acts as a controlled conjugate. -/
theorem controlled_conjugate_from_ordinary (X V : Matrix I I ℂ)
    (hX : X * Xᴴ = 1) :
    TensorGate (1 : Matrix Bool Bool ℂ) X * controlOracle V *
      TensorGate (1 : Matrix Bool Bool ℂ) Xᴴ = controlOracle (X * V * Xᴴ) := by
  rw [tensor_gate_select_const, tensor_gate_select_const]
  simp only [controlOracle, parallel_select_mul]
  congr 1
  funext b
  cases b <;> simp [hX]

/-- The counter-extended conjugation identity uses one ordinary query in
each direction. -/
theorem ordinary_ae_controlled_reflection (M : ℕ) (X V : Matrix I I ℂ)
    (hX : X * Xᴴ = 1) :
    ordinaryAEOracle M X * aeControlledGate M V * (ordinaryAEOracle M X)ᴴ =
      aeControlledGate M X * aeControlledGate M V * aeControlledGate M Xᴴ := by
  simp only [ordinaryAEOracle, aeControlledGate, TensorGate, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    controlOracle_mul]
  change TensorGate (1 : Matrix (Fin M) (Fin M) ℂ)
    (TensorGate (1 : Matrix Bool Bool ℂ) X * controlOracle V *
      TensorGate (1 : Matrix Bool Bool ℂ) Xᴴ) =
      TensorGate (1 : Matrix (Fin M) (Fin M) ℂ) (controlOracle (X * V * Xᴴ))
  rw [controlled_conjugate_from_ordinary X V hX]

/-- Interpret the locked access vocabulary as an actual mixed-direction
word on the data register and its spectator registers. Marking and
source reflections are fixed, known gates. -/
def ordinaryAEAccess (M : ℕ) (j : I) (S : Finset I) :
    AEAccessStep (Fin M × (Bool × I)) → AdjointStep (Fin M × (Bool × I))
  | .initialize | .prepareForward => .forward
  | .prepareBackward => .backward
  | .sourceReflection => .gate (aeControlledGate M (ReflectionAbout (outerProduct (Ket j))))
  | .mark => .gate (aeControlledGate M (preparedMark S))
  | .fixed U => .gate U

/-- The locked phase-estimation word with ordinary unknown query directions,
using the matrix-product order of `evaluate`. -/
def ordinaryAEWord (M : ℕ) (j : I) (S : Finset I) :
    List (AdjointStep (Fin M × (Bool × I))) :=
  ((aeAccessWord (I := I) M).map (ordinaryAEAccess M j S)).reverse

/-- The expanded iterate uses the same full vector with either
interpretation of its preparation gates. -/
private theorem ordinary_ae_expansion_run (M : ℕ) (X : Matrix I I ℂ)
    (hX : X * Xᴴ = 1) (j : I) (S : Finset I)
    (C : Circuit (Fin M × (Bool × I))) (v : QState (Fin M × (Bool × I))) :
    evaluate (ordinaryAEOracle M X)
        (((C.flatMap expandAEAccess).map (ordinaryAEAccess M j S)).reverse) *ᵥ v =
      Run (aeControlledGate M (preparedMark S))
        ((C.flatMap expandAEAccess).map (aeAccessInstruction M X j)) v := by
  induction C generalizing v with
  | nil => simp [evaluate]
  | cons s C ih =>
    cases s with
    | gate U =>
      simp only [List.flatMap_cons, expandAEAccess, List.cons_append, List.nil_append,
        List.map_cons, List.reverse_cons, ordinaryAEAccess, evaluate_append, evaluate,
        instructionMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec, aeAccessInstruction, Run]
      exact ih (ApplyGate U v)
    | query =>
      simp only [List.flatMap_cons, expandAEAccess, List.cons_append, List.nil_append,
        List.map_cons, List.reverse_cons, ordinaryAEAccess, evaluate_append, evaluate,
        instructionMatrix, Matrix.mul_one, ← Matrix.mulVec_mulVec, aeAccessInstruction, Run]
      rw [ih]
      congr 1
      simp only [ApplyGate, Matrix.mulVec_mulVec]
      apply congrArg (fun W => W *ᵥ v)
      simpa only [Matrix.mul_assoc] using
        congrArg (fun W => W * aeControlledGate M (preparedMark S))
          (ordinary_ae_controlled_reflection M X (ReflectionAbout (outerProduct (Ket j))) hX)

/-- The actual ordinary word returns exactly the locked circuit's
joint vector for every starting vector. -/
theorem ordinary_ae_word_run (M : ℕ) (X : Matrix I I ℂ)
    (hX : X * Xᴴ = 1) (j : I) (S : Finset I) (v : QState (Fin M × (Bool × I))) :
    evaluate (ordinaryAEOracle M X) (ordinaryAEWord M j S) *ᵥ v =
      Run (aeControlledGate M (preparedMark S)) (countedAECircuit M X j) v := by
  simp only [ordinaryAEWord, aeAccessWord, countedAECircuit, List.map_cons, List.reverse_cons,
    ordinaryAEAccess, evaluate_append, evaluate, instructionMatrix, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, aeAccessInstruction, Run]
  exact ordinary_ae_expansion_run M X hX j S (countedPhaseCircuit (I := I) M)
    (ApplyGate (ordinaryAEOracle M X) v)

/-- The reversed interpretation of the access list counts exactly its
forward initialization, forward preparations, and inverse preparations. -/
private theorem ordinary_ae_access_count (M : ℕ) (j : I) (S : Finset I)
    (w : List (AEAccessStep (Fin M × (Bool × I)))) :
    adjointQueryCount ((w.map (ordinaryAEAccess M j S)).reverse) =
      aeForwardAccesses w + aeBackwardAccesses w := by
  induction w with
  | nil => simp [adjointQueryCount, aeForwardAccesses, aeBackwardAccesses]
  | cons s w ih =>
    cases s <;> simp [ordinaryAEAccess, adjointQueryCount, ih,
      aeForwardAccesses, aeBackwardAccesses] <;> omega

/-- The locked amplitude-estimation word uses `M` ordinary forward and
`M-1` ordinary inverse calls in total. -/
theorem ordinary_ae_word_query_count (M : ℕ) (hM : 0 < M) (j : I) (S : Finset I) :
    adjointQueryCount (ordinaryAEWord M j S) = M + (M - 1) := by
  obtain ⟨hf, hb, _, _⟩ := prepared_ae_separate_access_counts (I := I) M hM
  rw [ordinaryAEWord, ordinary_ae_access_count, hf, hb]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
