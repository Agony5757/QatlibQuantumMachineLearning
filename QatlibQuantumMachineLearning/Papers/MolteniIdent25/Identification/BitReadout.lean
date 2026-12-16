/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliAlgebra.CliffordStabilizerCoreDefs
import Mathlib.Tactic

/-!
# Reading a Boolean label with a Pauli measurement

[MolteniIdent25], Eqs. (46)–(47) and (55)–(57). The hidden parameter is stored
as an m-qubit basis state. A tensor Pauli Z at the chosen coordinate returns
a sign. The affine decoding of that sign returns the requested binary label.
-/

public section

namespace Qatlib.Papers.MolteniIdent25

open Qatlib.Concepts.PauliClifford.PauliAlgebra Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.ChannelTheory.Stinespring

/-- The expectation of a single addressed Z in a basis word is its sign,
including when the selected bit is zero. -/
theorem addressed_z_expectation {m : ℕ} (bits : Reg m) (addr : Fin m) :
    Inner (Ket bits)
      (ApplyGate (pauliWordOp m (fun j => if j = addr then .Z else .I)) (Ket bits)) =
      (if bits addr then -1 else 1 : ℂ) := by
  rw [inner_apply]
  rw [Finset.sum_eq_single bits]
  · rw [ket_self, map_one, one_mul, applyGate_eq_mulVec_ket, pauliWordOp]
    rw [Finset.prod_eq_single addr]
    · cases h : bits addr <;> norm_num [h, pauli1Matrix, pauliZ, boolEquivFin2]
    · intro j _ hj
      simp [hj, pauli1Matrix]
    · simp
  · intro b _ hb
    rw [ket_ne hb, map_zero, zero_mul]
  · simp

/-- The binary label is obtained by subtracting the addressed expectation from
one and halving, for every basis-encoded parameter. -/
theorem decode_addressed_label {m : ℕ} (bits : Reg m) (addr : Fin m) :
    (1 - Inner (Ket bits)
      (ApplyGate (pauliWordOp m (fun j => if j = addr then .Z else .I)) (Ket bits))) / 2 =
      (if bits addr then 1 else 0 : ℂ) := by
  rw [addressed_z_expectation]
  cases bits addr <;> norm_num

end Qatlib.Papers.MolteniIdent25
