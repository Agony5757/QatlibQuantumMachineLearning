/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversionWordTangent

@[expose] public section

/-!
# Moving the identity point of an ordinary inversion word

A known unitary may be appended after each actual oracle slot to
simulate the left product with the unknown oracle. Preapplying the
same known unitary on the input makes the resulting word another
exact inverter. The number of ordinary queries stays unchanged,
and the first query prefix records the input correction.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Insert the known gate after each ordinary query of the word. -/
def inversionShiftSlots (P : Matrix I I ℂ) : Circuit (I × A) → Circuit (I × A)
  | [] => []
  | .gate G :: C => .gate G :: inversionShiftSlots P C
  | .query :: C => .query :: .gate (P ⊗ₖ (1 : Matrix A A ℂ)) :: inversionShiftSlots P C

omit [Fintype I] [DecidableEq I] [Fintype A] in
/-- The known gate insertion preserves the number of ordinary slots. -/
theorem inversion_shift_slots_count (P : Matrix I I ℂ) (C : Circuit (I × A)) :
    QueryCount (inversionShiftSlots P C) = QueryCount C := by
  induction C with
  | nil => rfl
  | cons t C ih => cases t <;> simp [inversionShiftSlots, ih]

/-- A unitary known gate leaves all fixed gates of the shifted word legal. -/
theorem inversion_shift_slots_unitary (P : Matrix I I ℂ) (hP : P ∈ Matrix.unitaryGroup I ℂ)
    (C : Circuit (I × A)) (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (inversionShiftSlots P C) := by
  have hp : P ⊗ₖ (1 : Matrix A A ℂ) ∈ Matrix.unitaryGroup _ ℂ :=
    tensorGate_unitary hP (Submonoid.one_mem _)
  induction C with
  | nil => simp [inversionShiftSlots]
  | cons t C ih =>
    cases t with
    | gate G =>
      obtain ⟨hG, hTail⟩ := (isUnitaryCircuit_gate G C).mp hC
      exact (isUnitaryCircuit_gate _ _).mpr ⟨hG, ih hTail⟩
    | query =>
      have hTail := (isUnitaryCircuit_query C).mp hC
      exact (isUnitaryCircuit_query _).mpr ((isUnitaryCircuit_gate _ _).mpr ⟨hp, ih hTail⟩)

omit [DecidableEq I] in
/-- Each shifted physical query is the original oracle left multiplied
by the same known gate. -/
theorem inversion_shift_slots_run (P U : Matrix I I ℂ) (C : Circuit (I × A)) (v : QState (I × A)) :
    Run (U ⊗ₖ (1 : Matrix A A ℂ)) (inversionShiftSlots P C) v =
      Run ((P * U) ⊗ₖ (1 : Matrix A A ℂ)) C v := by
  induction C generalizing v with
  | nil => rfl
  | cons t C ih =>
    cases t with
    | gate G =>
      exact ih (ApplyGate G v)
    | query =>
      simp only [inversionShiftSlots, run_query, run_gate, ih, ApplyGate, Matrix.mulVec_mulVec]
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Inserting a gate after queries does not affect the prefix before
the first query. -/
theorem inversion_shift_slots_first (P : Matrix I I ℂ) (C : Circuit (I × A)) :
    (inversionPrefixes (inversionShiftSlots P C)).head? = (inversionPrefixes C).head? := by
  induction C with
  | nil => rfl
  | cons t C ih =>
    cases t <;> simp [inversionShiftSlots, inversionPrefixes, List.head?_map, ih]

/-- The full shifted inverter with the compensating input operation. -/
def inversionShiftWord (P : Matrix I I ℂ) (C : Circuit (I × A)) : Circuit (I × A) :=
  .gate (P ⊗ₖ (1 : Matrix A A ℂ)) :: inversionShiftSlots P C

/-- The full shifted inverter has the same ordinary count and remains legal. -/
theorem inversion_shift_word_cost (P : Matrix I I ℂ) (hP : P ∈ Matrix.unitaryGroup I ℂ)
    (C : Circuit (I × A)) (hC : IsUnitaryCircuit C) :
    IsUnitaryCircuit (inversionShiftWord P C) ∧ QueryCount (inversionShiftWord P C) = QueryCount C := by
  exact ⟨(isUnitaryCircuit_gate _ _).mpr ⟨tensorGate_unitary hP (Submonoid.one_mem _),
    inversion_shift_slots_unitary P hP C hC⟩, inversion_shift_slots_count P C⟩

/-- The first query prefix is the original first prefix with the known
data correction at its input. -/
theorem inversion_shift_word_first (P : Matrix I I ℂ) (C : Circuit (I × A)) :
    (inversionPrefixes (inversionShiftWord P C)).head? =
      (inversionPrefixes C).head?.map (· * (P ⊗ₖ (1 : Matrix A A ℂ))) := by
  simp only [inversionShiftWord, inversionPrefixes, List.head?_map, inversion_shift_slots_first]

/-- Shifting a physical clean forward inverse gives another physical
clean forward inverse for the unknown oracle. -/
theorem inversion_shift_word_clean (P : Matrix I I ℂ) (hP : P ∈ Matrix.unitaryGroup I ℂ)
    (C : Circuit (I × A)) (anc : QState A)
    (hInv : ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState I,
      Run (U ⊗ₖ (1 : Matrix A A ℂ)) C (TensorState v anc) = φ • TensorState (Uᴴ *ᵥ v) anc) :
    ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState I,
      Run (U ⊗ₖ (1 : Matrix A A ℂ)) (inversionShiftWord P C) (TensorState v anc) =
        φ • TensorState (Uᴴ *ᵥ v) anc := by
  intro U hU
  obtain ⟨φ, hφ, hRun⟩ := hInv (P * U) (Submonoid.mul_mem _ hP hU)
  refine ⟨φ, hφ, ?_⟩
  intro v
  have hPP : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp hP
  have hin : ApplyGate (P ⊗ₖ (1 : Matrix A A ℂ)) (TensorState v anc) =
      TensorState (P *ᵥ v) anc := by
    rw [show P ⊗ₖ (1 : Matrix A A ℂ) = TensorGate P (1 : Matrix A A ℂ) from rfl,
      applyGate_tensorGate, applyGate_one]
    rfl
  rw [inversionShiftWord, run_gate, inversion_shift_slots_run, hin, hRun, Matrix.conjTranspose_mul,
    Matrix.mulVec_mulVec, Matrix.mul_assoc, hPP, Matrix.mul_one]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
