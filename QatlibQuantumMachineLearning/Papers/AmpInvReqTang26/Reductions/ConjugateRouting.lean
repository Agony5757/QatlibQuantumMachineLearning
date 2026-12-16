/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ProductMeasures
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# Routing ordinary forward queries to the antisymmetric registers

The word applies the same supplied oracle once at each position of
a tensor of qudits. The input port acts on coordinate zero and
known swaps route each desired register through it. The proof gives
the full matrix action, including on entangled inputs.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.MixedFidelity.FidelityMetric (piProd_mul)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The permutation of tuple coordinates which swaps the selected
coordinate with the physical oracle port. -/
def conjugatePortSwap {T : Type} {k : ℕ} (i : Fin (k + 1)) :
    Equiv.Perm (Fin (k + 1) → T) where
  toFun x j := x (Equiv.swap 0 i j)
  invFun x j := x (Equiv.swap 0 i j)
  left_inv x := funext fun j => by simp
  right_inv x := funext fun j => by simp

/-- A single tensor factor acted on by the oracle; all other
factors are left alone. -/
def conjugateSiteGate {T : Type} [DecidableEq T] {k : ℕ} (i : Fin (k + 1))
    (U : Matrix T T ℂ) :
    Matrix (Fin (k + 1) → T) (Fin (k + 1) → T) ℂ :=
  Matrix.piProd (fun j : Fin (k + 1) => if j = i then U else 1)

/-- The physical port at zero is the original data oracle tensored
with the identity on the remaining registers, indexed as one tuple. -/
theorem conjugate_first_port_tensor {T : Type} [DecidableEq T] {k : ℕ}
    (U : Matrix T T ℂ) :
    conjugateSiteGate (0 : Fin (k + 1)) U =
      BornBridge.relabelGate (Fin.consEquiv (fun _ : Fin (k + 1) => T))
        (TensorGate U (1 : Matrix (Fin k → T) (Fin k → T) ℂ)) := by
  ext x y
  change (∏ j : Fin (k + 1),
      (if j = 0 then U else 1) (x j) (y j)) =
    U (x 0) (y 0) * (1 : Matrix (Fin k → T) (Fin k → T) ℂ) (fun j => x j.succ)
      (fun j => y j.succ)
  rw [Fin.prod_univ_succ]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, Matrix.one_apply]
  congr 1
  by_cases h : (fun j : Fin k => x j.succ) = (fun j : Fin k => y j.succ)
  · simp [congrFun h]
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j : Fin k, x j.succ ≠ y j.succ := by
      by_contra hn
      apply h
      funext j
      by_contra hj
      exact hn ⟨j, hj⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- A route-query-unroute sequence makes exactly one ordinary
forward call, leaving the register layout unchanged. -/
def conjugateRouteWord {T : Type} [DecidableEq T] {k : ℕ} (i : Fin (k + 1)) :
    Circuit (Fin (k + 1) → T) :=
  [Step.gate ((conjugatePortSwap (T := T) i).permMatrix ℂ),
    Step.query, Step.gate ((conjugatePortSwap (T := T) i).permMatrix ℂ)]

/-- The coordinate permutation is a unitary gate. -/
private theorem conjugate_port_unitary {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
    (i : Fin (k + 1)) :
    (conjugatePortSwap (T := T) i).permMatrix ℂ ∈
      Matrix.unitaryGroup (Fin (k + 1) → T) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Permuting the physical port into place yields its full tensor
action at the selected site. -/
theorem conjugate_route_word_run {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
    (i : Fin (k + 1)) (U : Matrix T T ℂ) (v : QState (Fin (k + 1) → T)) :
    Run (conjugateSiteGate 0 U) (conjugateRouteWord i) v = conjugateSiteGate i U *ᵥ v := by
  let e := conjugatePortSwap (T := T) i
  let A := conjugateSiteGate (0 : Fin (k + 1)) U
  have hleft (M : Matrix (Fin (k + 1) → T) (Fin (k + 1) → T) ℂ)
      (x y : Fin (k + 1) → T) : (e.permMatrix ℂ * M) x y = M (e x) y := by
    exact congrFun (Matrix.permMatrix_mulVec (σ := e) (v := fun t => M t y)) x
  have hright (x y : Fin (k + 1) → T) : (A * e.permMatrix ℂ) x y = A x (e y) := by
    exact congrFun (Matrix.vecMul_permMatrix (σ := e) (v := fun t => A x t)) y
  have hroute : e.permMatrix ℂ * (A * e.permMatrix ℂ) = conjugateSiteGate i U := by
    ext x y
    rw [hleft, hright]
    change (∏ j : Fin (k + 1),
        (if j = 0 then U else 1) (x (Equiv.swap 0 i j)) (y (Equiv.swap 0 i j))) =
      ∏ j : Fin (k + 1), (if j = i then U else 1) (x j) (y j)
    apply Fintype.prod_equiv (Equiv.swap 0 i)
    intro j
    have h0 : Equiv.swap 0 i (0 : Fin (k + 1)) = i := Equiv.swap_apply_left 0 i
    have h : j = 0 ↔ Equiv.swap 0 i j = i :=
      ⟨fun hj => (congrArg (Equiv.swap 0 i) hj).trans h0,
        fun hj => (Equiv.swap 0 i).injective (hj.trans h0.symm)⟩
    by_cases hj : j = 0
    · simp only [ite_eq_left hj, ite_eq_left (h.mp hj)]
    · simp only [ite_eq_right hj, ite_eq_right (fun he => hj (h.mpr he))]
  rw [show Run A (conjugateRouteWord i) v =
    e.permMatrix ℂ *ᵥ (A *ᵥ (e.permMatrix ℂ *ᵥ v)) from rfl]
  simp only [Matrix.mulVec_mulVec, hroute]

/-- Execute one routed query for each selected coordinate. -/
def conjugateSitesWord {T : Type} [DecidableEq T] {k : ℕ}
    (sites : List (Fin (k + 1))) : Circuit (Fin (k + 1) → T) :=
  sites.flatMap conjugateRouteWord

/-- Each site contributes one occurrence of the same forward oracle. -/
theorem conjugate_sites_word_cost {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
    (sites : List (Fin (k + 1))) :
    IsUnitaryCircuit (conjugateSitesWord (T := T) sites) ∧
      QueryCount (conjugateSitesWord (T := T) sites) = sites.length := by
  induction sites with
  | nil => simp [conjugateSitesWord]
  | cons i sites ih =>
    change IsUnitaryCircuit ((conjugateRouteWord i : Circuit (Fin (k + 1) → T)) ++
        conjugateSitesWord sites) ∧
      QueryCount ((conjugateRouteWord i : Circuit (Fin (k + 1) → T)) ++
        conjugateSitesWord sites) = _
    simp [conjugateRouteWord, conjugate_port_unitary, ih.1, ih.2,
      Nat.add_comm]

/-- Exactly the factors in a duplicate-free list receive the oracle. -/
theorem conjugate_sites_word_run {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
    (sites : List (Fin (k + 1))) (h : sites.Nodup) (U : Matrix T T ℂ)
    (v : QState (Fin (k + 1) → T)) :
    Run (conjugateSiteGate 0 U) (conjugateSitesWord sites) v =
      Matrix.piProd (fun i : Fin (k + 1) => if i ∈ sites then U else 1) *ᵥ v := by
  induction sites generalizing v with
  | nil =>
    simp only [conjugateSitesWord, List.flatMap_nil, run_nil, List.not_mem_nil, ite_false]
    rw [show Matrix.piProd (fun _ : Fin (k + 1) => (1 : Matrix T T ℂ)) = 1 from by
      ext x y
      change (∏ j : Fin (k + 1), if x j = y j then (1 : ℂ) else 0) =
        (1 : Matrix (Fin (k + 1) → T) (Fin (k + 1) → T) ℂ) x y
      simp only [Matrix.one_apply]
      by_cases hxy : x = y
      · subst y
        simp
      · rw [ite_eq_right hxy]
        obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
          by_contra hn
          apply hxy
          funext j
          by_contra hj
          exact hn ⟨j, hj⟩
        exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)]
    exact (Matrix.one_mulVec v).symm
  | cons i sites ih =>
    have hi := (List.nodup_cons.mp h).1
    rw [show conjugateSitesWord (T := T) (i :: sites) =
        conjugateRouteWord i ++ conjugateSitesWord sites from rfl,
      run_append, conjugate_route_word_run, ih (List.nodup_cons.mp h).2,
      Matrix.mulVec_mulVec]
    change (Matrix.piProd (fun j : Fin (k + 1) => if j ∈ sites then U else 1) *
        Matrix.piProd (fun j : Fin (k + 1) => if j = i then U else 1)) *ᵥ v = _
    rw [← piProd_mul]
    congr 1
    congr 1
    funext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [hji]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
