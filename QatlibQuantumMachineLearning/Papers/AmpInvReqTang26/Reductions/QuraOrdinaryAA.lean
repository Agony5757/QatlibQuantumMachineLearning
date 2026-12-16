/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Dynamics.Evolution.LchsSimulation.StaticLchs.PreparedAmplitudeAmplification
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.QuraCleanInverse

@[expose] public section

/-!
# Forward simulation of the ordinary Grover amplification word

A round uses the original data preparation and its inverse with two
known reflections. In the forward simulation, the inverse is the
clean reversal word. The replacement preserves the full output of
the counted Grover orbit, with a precise ledger of forward calls.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QspSimulation.Achievability (WellFormedAdjointCircuit)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
  (ReflectionAbout outerProduct outerProduct_reflection_unitary)
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The actual ordinary oracle word for k Grover rounds after preparation,
ordered in the operator product convention. -/
def quraOrdinaryAAWord (j : I) (S : Finset I) : ℕ → List (AdjointStep I)
  | 0 => [.forward]
  | k + 1 =>
    [.forward, .gate (ReflectionAbout (outerProduct (Ket j))), .backward, .gate (preparedMark S)] ++
      quraOrdinaryAAWord j S k

/-- The two fixed reflections in each joint word are unitary. -/
theorem qura_ordinary_aa_well_formed (j : I) (S : Finset I) (k : ℕ) :
    WellFormedAdjointCircuit (quraOrdinaryAAWord j S k) := by
  have hR := outerProduct_reflection_unitary (normalized_ket j)
  have hS := (prepared_aa_reflection_and_access (1 : Matrix I I ℂ) j S (by simp)).1
  induction k with
  | zero => simp [quraOrdinaryAAWord]
  | succ k ih => simp [quraOrdinaryAAWord, hR, hS, ih]

/-- There are k backward slots and k+1 ordinary forward slots. -/
theorem qura_ordinary_aa_counts (j : I) (S : Finset I) (k : ℕ) :
    inverseCallCount (quraOrdinaryAAWord j S k) = k ∧
      adjointQueryCount (quraOrdinaryAAWord j S k) = 2 * k + 1 := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    simp [quraOrdinaryAAWord, inverseCallCount, adjointQueryCount, ih.1, ih.2]
    omega

/-- The ordinary word acts by the prepared amplification iterate power. -/
theorem qura_ordinary_aa_evaluate (X : Matrix I I ℂ) (j : I) (S : Finset I) (k : ℕ) :
    evaluate X (quraOrdinaryAAWord j S k) = (preparedAAIterate X j S) ^ k * X := by
  induction k with
  | zero => simp [quraOrdinaryAAWord, evaluate, instructionMatrix]
  | succ k ih =>
    rw [quraOrdinaryAAWord, evaluate_append, ih, pow_succ']
    simp [evaluate, instructionMatrix, preparedAAIterate, Matrix.mul_assoc]

/-- Replacing the inverse slots by QURA preserves the joint output
of the prepared Grover circuit with the full clean auxiliary register.
The count uses the dimension of the preparation oracle only. -/
theorem qura_ordinary_aa_word (n k : ℕ) (j : ZMod (n + 2)) (S : Finset (ZMod (n + 2))) :
    let I := ZMod (n + 2)
    ∃ C : Circuit (I × QuraAux n), IsUnitaryCircuit C ∧
      QueryCount C = 1 + k * (1 + quraQueryBudget (n + 2)) ∧
      QueryCount C ≤ 1 + k * (1 + 3 * (n + 2) ^ 2) ∧
      ∀ (X : Matrix I I ℂ), X ∈ Matrix.unitaryGroup _ ℂ →
        let out := Run (X ⊗ₖ (1 : Matrix (QuraAux n) _ ℂ)) C
          (TensorState (Ket j) (quraCleanAncilla n))
        let expect := TensorState (Run (preparedMark S) (preparedAACircuit X j k) (Ket j))
          (quraCleanAncilla n)
        vecMulVec out (star out) = vecMulVec expect (star expect) := by
  let cs := quraOrdinaryAAWord j S k
  obtain ⟨C, hC, hq, _, hRun⟩ := qura_simulate_adjoint_word n cs (qura_ordinary_aa_well_formed j S k)
  obtain ⟨hInv, hTotal⟩ := qura_ordinary_aa_counts j S k
  change QueryCount C + inverseCallCount (quraOrdinaryAAWord j S k) =
    adjointQueryCount (quraOrdinaryAAWord j S k) +
      inverseCallCount (quraOrdinaryAAWord j S k) * quraQueryBudget (n + 2) at hq
  rw [hInv, hTotal] at hq
  have hCount : QueryCount C = 1 + k * (1 + quraQueryBudget (n + 2)) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨C, hC, hCount, ?_, ?_⟩
  · rw [hCount]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (qura_query_budget_quadratic _ (by omega)) 1)) 1
  · intro X hX
    have hd := hRun X hX (Ket j)
    dsimp only at hd
    have hVec : evaluate X cs *ᵥ Ket j =
        Run (preparedMark S) (preparedAACircuit X j k) (Ket j) := by
      rw [qura_ordinary_aa_evaluate X j S k, ← Matrix.mulVec_mulVec,
        (prepared_aa_actual_circuit X j S k hX).2.2.2]
      rfl
    rwa [hVec] at hd

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
