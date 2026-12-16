/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Information.States.PureStateMath.Tensor

@[expose] public section

/-!
# Embedding forward inverse words with spectator registers

The inverse-query substitution in [TangWright2025], Section 1, charges
the dimension of the preparation oracle, even when its data is
entangled with a reference. The fixed inverse word and every known gate
can be tensored with an identity. Each reference slice follows the
same evolution and the clean inverse contract holds on the full state.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- Add an idle first register to a forward word, leaving each oracle call
as one oracle instruction. -/
def attachSpectator {H : Type*} (R : Type*) [DecidableEq R]
    (cs : Circuit H) : Circuit (R × H) :=
  cs.map fun
    | .gate V => .gate (TensorGate (1 : Matrix R R ℂ) V)
    | .query => .query

/-- Extension by an identity spectator preserves the actual query count. -/
theorem attach_spectator_query_count {H R : Type*} [DecidableEq R] (cs : Circuit H) :
    QueryCount (attachSpectator R cs) = QueryCount cs := by
  induction cs with
  | nil => rfl
  | cons step cs ih => cases step <;> simp [attachSpectator, ← ih]

variable {R H : Type*} [Fintype R] [DecidableEq R] [Fintype H]

/-- A unitary forward word remains unitary after extending all fixed gates
by the spectator identity. -/
theorem attach_spectator_unitary [DecidableEq H] (cs : Circuit H) (hcs : IsUnitaryCircuit cs) :
    IsUnitaryCircuit (attachSpectator R cs) := by
  induction cs with
  | nil => exact isUnitaryCircuit_nil
  | cons step cs ih =>
    cases step with
    | gate V =>
      obtain ⟨hV, hrest⟩ := (isUnitaryCircuit_gate V cs).mp hcs
      exact (isUnitaryCircuit_gate _ _).mpr ⟨tensorGate_unitary (by simp) hV, ih hrest⟩
    | query =>
      exact (isUnitaryCircuit_query _).mpr (ih ((isUnitaryCircuit_query _).mp hcs))

/-- A supported gate acts on each slice of the reference register by the
original matrix. The slices of the input can be arbitrary. -/
theorem spectator_gate_slice (V : Matrix H H ℂ) (v : QState (R × H)) (r : R) :
    (fun h => ApplyGate (TensorGate (1 : Matrix R R ℂ) V) v (r, h)) =
      ApplyGate V (fun h => v (r, h)) := by
  ext h
  simp [ApplyGate, Matrix.mulVec, dotProduct, TensorGate,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul]

/-- Every reference slice of a lifted forward execution follows the
original word applied to that slice. -/
theorem attach_spectator_run_slice (X : Matrix H H ℂ) (cs : Circuit H)
    (v : QState (R × H)) (r : R) :
    (fun h => Run (TensorGate (1 : Matrix R R ℂ) X) (attachSpectator R cs) v (r, h)) =
      Run X cs (fun h => v (r, h)) := by
  induction cs generalizing v with
  | nil => rfl
  | cons step cs ih =>
    cases step with
    | gate V =>
      change (fun h => Run (TensorGate (1 : Matrix R R ℂ) X) (attachSpectator R cs)
        (ApplyGate (TensorGate (1 : Matrix R R ℂ) V) v) (r, h)) =
        Run X cs (ApplyGate V (fun h => v (r, h)))
      rw [ih, spectator_gate_slice]
    | query =>
      change (fun h => Run (TensorGate (1 : Matrix R R ℂ) X) (attachSpectator R cs)
        (ApplyGate (TensorGate (1 : Matrix R R ℂ) X) v) (r, h)) =
        Run X cs (ApplyGate X (fun h => v (r, h)))
      rw [ih, spectator_gate_slice]

/-- A clean ordinary inverse word on the data register acts correctly on
any joint data-reference input with one common phase and its auxiliary
register restored. The reference consumes no additional queries. -/
theorem attach_spectator_inverse {I A : Type*} [Fintype I] [Fintype A] [DecidableEq A]
    (X : Matrix I I ℂ) (cs : Circuit (I × A)) (anc : QState A) (phi : ℂ)
    (hInv : ∀ v : QState I, Run (TensorGate X (1 : Matrix A A ℂ)) cs (TensorState v anc)
      = phi • TensorState (Xᴴ *ᵥ v) anc)
    (v : QState (R × I)) :
    Run (TensorGate (1 : Matrix R R ℂ) (TensorGate X (1 : Matrix A A ℂ)))
      (attachSpectator R cs) (fun p => v (p.1, p.2.1) * anc p.2.2) =
      phi • fun p => ((TensorGate (1 : Matrix R R ℂ) Xᴴ) *ᵥ v) (p.1, p.2.1) * anc p.2.2 := by
  ext p
  obtain ⟨r, ia⟩ := p
  obtain ⟨i, a⟩ := ia
  have hs := congrFun (attach_spectator_run_slice (TensorGate X (1 : Matrix A A ℂ)) cs
    (fun p => v (p.1, p.2.1) * anc p.2.2) r) (i, a)
  dsimp only at hs
  rw [hs]
  have h := hInv (fun i => v (r, i))
  have hi := congrFun (spectator_gate_slice Xᴴ v r) i
  change (TensorGate (1 : Matrix R R ℂ) Xᴴ *ᵥ v) (r, i) = (Xᴴ *ᵥ (fun i => v (r, i))) i at hi
  rw [show (fun p : I × A => v (r, p.1) * anc p.2) = TensorState (fun i => v (r, i)) anc from rfl,
    h]
  simp only [Pi.smul_apply, TensorState, hi]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
