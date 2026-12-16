/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AdaptiveForwardPadding
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.BiasedFourier.UnbiasedGram
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The forward slot for phase-averaged controlled queries

[Are controlled unitaries helpful?, Figure 7](https://arxiv.org/abs/2508.00055v1)
uses fixed swaps and an increment to replace one controlled forward query.
The physical control selects whether the ordinary oracle acts on the main
data register or the spare. It also controls an increment of the query
counter. The finite phase average is orthogonal between distinct counter
values up to the full budget when the group order exceeds that budget.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.MatrixAlgebra.TorusMoments
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.RootLaws

/-- The basis coordinates consist of data, original workspace, control
and modular counter, and a spare register the size of the data. -/
abbrev CounterRoutingRegister (I A : Type) (q : ℕ) :=
  I × (A × (Bool × ZMod q) × I)

/-- Pull back the basis labels for a conditional forward increment. -/
def counterIncrementPullback (I A : Type) (q : ℕ) :
    Equiv.Perm (CounterRoutingRegister I A q) where
  toFun z := (z.1, z.2.1,
    (z.2.2.1.1, if z.2.2.1.1 then z.2.2.1.2 - 1 else z.2.2.1.2), z.2.2.2)
  invFun z := (z.1, z.2.1,
    (z.2.2.1.1, if z.2.2.1.1 then z.2.2.1.2 + 1 else z.2.2.1.2), z.2.2.2)
  left_inv := by
    rintro ⟨i, a, ⟨b, k⟩, s⟩
    cases b <;> simp
  right_inv := by
    rintro ⟨i, a, ⟨b, k⟩, s⟩
    cases b <;> simp

section Slot

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  {q : ℕ} [NeZero q]

/-- The controlled-increment gate is independent of the oracle. -/
def counterIncrementGate : Matrix (CounterRoutingRegister I A q)
    (CounterRoutingRegister I A q) ℂ :=
  Equiv.Perm.permMatrix ℂ (counterIncrementPullback I A q)

/-- The controlled increment is a unitary permutation matrix. -/
theorem counter_increment_gate_unitary :
    counterIncrementGate (I := I) (A := A) (q := q) ∈ Matrix.unitaryGroup _ ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [counterIncrementGate, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul]
  simp

/-- Increment the modular counter on control one by shifting its input amplitude back by one. -/
theorem counter_increment_gate_apply (v : QState (CounterRoutingRegister I A q))
    (i : I) (a : A) (b : Bool) (k : ZMod q) (s : I) :
    ApplyGate counterIncrementGate v (i, a, (b, k), s) =
      v (i, a, (b, if b then k - 1 else k), s) := by
  rw [ApplyGate, counterIncrementGate, Matrix.permMatrix_mulVec]
  rfl

/-- Forward version of the source gadget. Routing makes one ordinary
query, then increments the counter on the genuine active control branch. -/
def forwardDecontrolSlot : Circuit (CounterRoutingRegister I A q) :=
  routedQuerySlot (fun h : Bool × ZMod q => h.1) ++ [.gate counterIncrementGate]

/-- The source forward gadget is unitary and contains one ordinary
forward query plus two fixed swaps and one fixed increment. -/
theorem forward_decontrol_slot_cost :
    IsUnitaryCircuit (forwardDecontrolSlot (I := I) (A := A) (q := q)) ∧
      QueryCount (forwardDecontrolSlot (I := I) (A := A) (q := q)) = 1 ∧
      GateCount (forwardDecontrolSlot (I := I) (A := A) (q := q)) = 3 := by
  obtain ⟨hu, hn, hg⟩ := routed_query_slot_cost (I := I) (W := A) (fun h : Bool × ZMod q => h.1)
  simp [forwardDecontrolSlot, hu, hn, hg, counter_increment_gate_unitary, queryCount_append,
    gateCount_append]

/-- At control zero the ordinary oracle acts on the spare with no
counter change. At control one it acts on the data and increments the
counter. This is the actual action of the forward slot of Figure 7. -/
theorem run_forward_decontrol_slot (X : Matrix I I ℂ)
    (v : QState (CounterRoutingRegister I A q))
    (i : I) (a : A) (b : Bool) (k : ZMod q) (s : I) :
    Run (preparationQuery X) forwardDecontrolSlot v (i, a, (b, k), s) =
      if b then (X *ᵥ fun j => v (j, a, (true, k - 1), s)) i
      else (X *ᵥ fun j => v (i, a, (false, k), j)) s := by
  rw [forwardDecontrolSlot, run_append, run_gate, run_nil, counter_increment_gate_apply,
    run_routed_query_slot]
  cases b <;> rfl

end Slot

/-- In the strict range `n < q`, the same uniform phase at every query
preserves coherence exactly between equal exponents up to `n`. -/
theorem forward_count_phase_moment {n q j k : ℕ} (hnq : n < q) (hj : j ≤ n) (hk : k ≤ n) :
    (∑ t : Fin q, ((mu0 q (Nat.zero_lt_of_lt hnq)).prob t : ℂ) *
      (phase q t ^ j * star (phase q t ^ k))) = if j = k then 1 else 0 := by
  let j' : Fin q := ⟨j, hj.trans_lt hnq⟩
  let k' : Fin q := ⟨k, hk.trans_lt hnq⟩
  have hq : 0 < q := Nat.zero_lt_of_lt hnq
  have hp := root_character_sum hq (omega q) (omega_isPrimitiveRoot q hq) j' k'
  change (∑ t : Fin q, phase q t ^ j * star (phase q t ^ k)) =
    if j' = k' then (q : ℂ) else 0 at hp
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [mu0, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [← Finset.mul_sum, hp]
  by_cases h : j = k
  · have he : j' = k' := Fin.ext h
    simp [h, he, hq0]
  · have he : j' ≠ k' := fun e => h (congrArg Fin.val e)
    simp [h, he]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
