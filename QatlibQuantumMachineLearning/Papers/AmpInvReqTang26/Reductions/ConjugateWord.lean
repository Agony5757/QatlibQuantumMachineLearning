/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Query.Conversion.GramQueryCore.GramRealization.GramQueryRealization
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ConjugateExterior
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ConjugateRouting

@[expose] public section

/-!
# The clean forward conjugation word

The antisymmetric encoding of [Miyazaki, Soeda, and Murao]
(https://arxiv.org/abs/1706.03481v5), Equations (3), (7), and (9),
gives entrywise conjugation of an unknown special unitary using one
forward call per encoded qudit. The work register starts and ends
in the all-zero state. The known encoding and decoding gates are
fixed independently of the oracle.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.GramQueryCore.GramRealization (gram_equal_actual_unitary_transport)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The data and zero work state written in tuple coordinates. -/
def conjugateSeed (n : ℕ) :
    Matrix (Fin (n + 1) → Fin (n + 2)) (Fin (n + 2)) ℂ :=
  fun w i => if w = Fin.cons i (fun _ => 0) then 1 else 0

/-- Different data basis inputs give orthogonal seeded tuples. -/
private theorem conjugate_seed_isometry (n : ℕ) : (conjugateSeed n)ᴴ * conjugateSeed n = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change (∑ w : Fin (n + 1) → Fin (n + 2),
    star (if w = Fin.cons i (fun _ => 0) then (1 : ℂ) else 0) *
      (if w = Fin.cons j (fun _ => 0) then (1 : ℂ) else 0)) = _
  rw [Finset.sum_eq_single (Fin.cons i (fun _ => 0))]
  · have h : (Fin.cons i (fun _ => 0) : Fin (n + 1) → Fin (n + 2)) =
          Fin.cons j (fun _ => 0) ↔ i = j := by
      constructor
      · intro he
        exact congrFun he 0
      · rintro rfl
        rfl
    simp [h]
  · intro w _ hw
    simp [hw]
  · simp

/-- In the data and work layout, the seed consists of the original data
and the all-zero work vector. -/
theorem conjugate_seed_tensor (n : ℕ) (v : QState (Fin (n + 2))) (w : Fin (n + 1) → Fin (n + 2)) :
    (conjugateSeed n *ᵥ v) w =
      TensorState v (Ket (fun _ : Fin n => (0 : Fin (n + 2)))) (w 0, fun j => w j.succ) := by
  change (∑ i : Fin (n + 2), (if w = Fin.cons i (fun _ => 0) then (1 : ℂ) else 0) * v i) = _
  rw [Finset.sum_eq_single (w 0)]
  · have hc : w = Fin.cons (w 0) (fun _ => 0) ↔ (fun j : Fin n => w j.succ) = fun _ => 0 := by
      constructor
      · intro h
        funext j
        exact congrFun h j.succ
      · intro h
        funext j
        exact Fin.cases rfl (fun t => congrFun h t) j
    by_cases hz : (fun j : Fin n => w j.succ) = fun _ => 0 <;>
      simp [hc, hz, TensorState, Qatlib.Foundations.PureStateMath.Ket]
  · intro i _ hi
    have h : w ≠ Fin.cons i (fun _ => 0) := fun he => hi (congrFun he 0).symm
    simp [h]
  · simp

/-- A fixed ordinary forward word makes exactly D-1 calls to the
original oracle in dimension D = n+2. Its action is the exact
entrywise conjugate on special unitary input and restores the
zero work register for every input data vector. -/
theorem conjugate_forward_word (n : ℕ) :
    ∃ C : Circuit (Fin (n + 1) → Fin (n + 2)),
      IsUnitaryCircuit C ∧ QueryCount C = n + 1 ∧
      ∀ (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ),
        U ∈ Matrix.specialUnitaryGroup _ ℂ → ∀ v : QState (Fin (n + 2)),
          Run (conjugateSiteGate 0 U) C (conjugateSeed n *ᵥ v) =
            conjugateSeed n *ᵥ (U.map star *ᵥ v) := by
  have hGram : (conjugateSeed n)ᴴ * conjugateSeed n = (conjugateEmbedding n)ᴴ * conjugateEmbedding n := by
    rw [conjugate_seed_isometry, conjugate_embedding_isometry]
  obtain ⟨E, hE, hEact⟩ := gram_equal_actual_unitary_transport _ _ _ _ hGram
  let P := conjugateSitesWord (T := Fin (n + 2)) (List.finRange (n + 1))
  have hP := conjugate_sites_word_cost (T := Fin (n + 2)) (List.finRange (n + 1))
  have hE' : Eᴴ * E = 1 := Matrix.mem_unitaryGroup_iff'.mp hE
  have hEi : Eᴴ ∈ Matrix.unitaryGroup _ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
    exact hE'
  refine ⟨[.gate E] ++ P ++ [.gate Eᴴ], ?_, ?_, ?_⟩
  · simp [hE, P, hP.1, hEi]
  · simp [P, queryCount_append, hP.2]
  · intro U hU v
    simp only [run_append, run_gate, run_nil, ApplyGate]
    have hPact : ∀ ψ : QState (Fin (n + 1) → Fin (n + 2)),
        Run (conjugateSiteGate 0 U) P ψ = Matrix.piProd (fun _ : Fin (n + 1) => U) *ᵥ ψ := by
      intro ψ
      simpa only [P, List.mem_finRange, ite_true] using
        conjugate_sites_word_run (List.finRange (n + 1)) (List.nodup_finRange _) U ψ
    have hword : Eᴴ * Matrix.piProd (fun _ : Fin (n + 1) => U) * E * conjugateSeed n =
        conjugateSeed n * U.map star := by
      calc
        _ = Eᴴ * (Matrix.piProd (fun _ : Fin (n + 1) => U) * (E * conjugateSeed n)) := by
          simp only [Matrix.mul_assoc]
        _ = Eᴴ * ((E * conjugateSeed n) * U.map star) := by
          rw [hEact, conjugate_embedding_intertwines n U hU]
        _ = (Eᴴ * E) * (conjugateSeed n * U.map star) := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [hE', Matrix.one_mul]
    rw [hPact]
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using
      congrArg (fun M => M *ᵥ v) hword

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
