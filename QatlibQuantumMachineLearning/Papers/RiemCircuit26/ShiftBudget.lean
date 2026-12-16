/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import QatlibQuantumMachineLearning.Papers.RiemCircuit26.Retraction
public import QatlibQuantumMachineLearning.Papers.RiemCircuit26.ShiftRules.HessianCoefficient
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis

/-! # Pauli directions and expectation-evaluation budgets

Eqs. (18), (43), and (52)–(53) of arXiv:2602.20605v1 index the circuit
directions by Pauli words. Each selected direction needs two shifts. Each
ordered mixed entry can be obtained from four corners; the diagonal reuses
the one-direction data and the current cost.
-/

@[expose] public section
noncomputable section
namespace Qatlib.Papers.RiemCircuit26.ShiftBudget

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Papers.RiemCircuit26
open Qatlib.Papers.RiemCircuit26.HessianGeometry
open Qatlib.Papers.RiemCircuit26.Retraction.Word
open Matrix
open scoped Matrix

abbrev Direction (n : ℕ) := Fin n → Fin 4

/-- The paper's register Pauli operator in the finite matrix coordinates of the shift rules. -/
def directionMatrix {n : ℕ} (w : Direction n) : Mat (2 ^ n) :=
  let e : Reg n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq (by simp [Reg])
  (pauliWord w).submatrix e.symm e.symm

/-- Reindexing preserves the Hermitian involution required by parameter shifting. -/
theorem direction_laws {n : ℕ} (w : Direction n) :
    (directionMatrix w)ᴴ = directionMatrix w ∧ directionMatrix w * directionMatrix w = 1 := by
  have hs := Matrix.mem_unitaryGroup_iff'.mp (word_unitary w)
  rw [Matrix.star_eq_conjTranspose, word_adjoint] at hs
  constructor
  · simp [directionMatrix, Matrix.conjTranspose_submatrix, word_adjoint]
  · simp [directionMatrix, Matrix.submatrix_mul_equiv, hs]

/-- Enumerate the full 4^n directions, including the identity letter at every site. -/
def directions (n : ℕ) : Fin (4 ^ n) ≃ Direction n :=
  (Fintype.equivFinOfCardEq (by simp [Direction]) : Direction n ≃ Fin (4 ^ n)).symm

/-- Eq. (18) emits one actual weighted Pauli generator for each basis word. -/
theorem full_word_length (n : ℕ) (ω : Fin (4 ^ n) → ℝ) :
    (pauliLetters (fun i => directionMatrix (directions n i)) ω).length = 4 ^ n :=
  pauliLetters_length _ _

/-- An additional call in a mixed Hessian entry, after reusing the diagonal data. -/
abbrev CornerCall (d : ℕ) := {ij : Fin d × Fin d // ij.1 ≠ ij.2} × Bool × Bool

/-- The angle chosen by the sign of a shift. -/
def shift (positive : Bool) : ℝ := if positive then Real.pi / 2 else -(Real.pi / 2)

/-- Evaluating the two sign slots for a chosen physical direction returns its derivative. -/
theorem two_calls {n d : ℕ} (O ψ : Mat (2 ^ n)) (P : Fin d → Direction n) (i : Fin d) :
    let g := ShiftRules.gradientCost O ψ (directionMatrix (P i))
    HasDerivAt g ((1 / 2 : ℂ) * (g (shift true) - g (shift false))) 0 :=
  ShiftRules.parameter_shift _ _ _ (direction_laws _).1 (direction_laws _).2

/-- A Hessian call runs the actual two-Pauli circuit in the specified order. -/
def corner {n d : ℕ} (O ψ : Mat (2 ^ n)) (P : Fin d → Direction n)
    (q : CornerCall d) : ℂ :=
  ShiftRules.hessianCost O ψ (directionMatrix (P q.1.val.1)) (directionMatrix (P q.1.val.2))
    (shift q.2.1) (shift q.2.2)

/-- The four circuit calls for an ordered pair recover its nested commutator. -/
theorem four_calls {n d : ℕ} (O ψ : Mat (2 ^ n)) (P : Fin d → Direction n)
    (i j : Fin d) (h : i ≠ j) :
    let f := fun a b => corner O ψ P (⟨(i,j),h⟩, a, b)
    f true true - f true false - f false true + f false false =
      (ψ * HessianGeometry.comm (HessianGeometry.comm (directionMatrix (P j)) O)
        (directionMatrix (P i))).trace :=
  ShiftRules.fourCorner_eq _ _ _ _ (direction_laws _).1 (direction_laws _).1
    (direction_laws _).2 (direction_laws _).2

/-- The loss samples for the gradient take 2d calls. Extra mixed Hessian
calls take at most 4d², and disappear in dimension one. -/
theorem evaluation_budget (d : ℕ) :
    Fintype.card (Fin d × Bool) = 2 * d ∧
      Fintype.card (CornerCall d) ≤ 4 * d ^ 2 ∧ Fintype.card (CornerCall 1) = 0 := by
  constructor
  · simp [Nat.mul_comm]
  constructor
  · have h := Fintype.card_subtype_le (fun ij : Fin d × Fin d => ij.1 ≠ ij.2)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    simp only [CornerCall, Fintype.card_prod, Fintype.card_bool]
    nlinarith
  · decide

/-- Full-coordinate Newton has at most four times 16^n additional shifted calls. -/
theorem full_hessian_calls (n : ℕ) :
    Fintype.card (CornerCall (4 ^ n)) ≤ 4 * 16 ^ n := by
  convert (evaluation_budget (4 ^ n)).2.1 using 1
  rw [← pow_mul, Nat.mul_comm n, pow_mul]
  norm_num

end Qatlib.Papers.RiemCircuit26.ShiftBudget
