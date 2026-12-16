/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.Ring

/-! # Pairwise interferometric loss readout

[Trainability23], Supplementary Note V, Eqs. (460)–(462), uses a
coordinatewise bit-flip word between the two training strings and one
selector to interfere the resulting conjugated Pauli word with the input.
Changing the selector phase by minus i gives the imaginary readout.

[Versioned source](https://arxiv.org/abs/2305.02881v2)
-/

@[expose] public section
namespace Qatlib.Papers.Trainability23

open Matrix
open scoped BigOperators Matrix

/-- Each disagreement between two strings requests one local X flip. -/
def flipWord {n : ℕ} (x y input : Fin n → Bool) : Fin n → Bool :=
  fun wire => input wire ^^ decide (x wire ≠ y wire)

/-- The data-dependent local flip word sends the first string to the second. -/
theorem flip_word_transports {n : ℕ} (x y : Fin n → Bool) :
    flipWord x y x = y := by
  funext wire
  simp only [flipWord]
  cases x wire <;> cases y wire <;> decide

/-- The transition matrix of the coordinatewise flip word. -/
def flipGate {n : ℕ} (x y : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of (fun out input => if out = flipWord x y input then 1 else 0)

/-- The controlled system word of Equation (462), with the bit flips applied first. -/
noncomputable def lossWord {n : ℕ}
    (U Z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x y : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  U * Z * Uᴴ * flipGate x y

/-- Computing the diagonal entry of the controlled word gives the desired two-string
matrix coefficient of the conjugated local observable. -/
theorem loss_word_diagonal {n : ℕ}
    (U Z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    lossWord U Z x y x x = (U * Z * Uᴴ) x y := by
  simp [lossWord, Matrix.mul_apply, flipGate, flip_word_transports]

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The selector-zero and selector-one blocks after the two Hadamards, with a phase in the
controlled branch. The first column implements the circuit on a selector-zero input. -/
noncomputable def interferometer (W : Matrix I I ℂ) (phase : ℂ) :
    Matrix (I ⊕ I) (I ⊕ I) ℂ :=
  let H := fromBlocks (1 : Matrix I I ℂ) 1 1 (-1)
  (2 : ℂ)⁻¹ • (H * fromBlocks (1 : Matrix I I ℂ) 0 0 (phase • W) * H)

/-- The selector's signed expectation subtracts the total Born weight of outcome one from
that of outcome zero, summing over every system outcome. -/
noncomputable def selectorScore (W : Matrix I I ℂ) (phase : ℂ) (x : I) : ℝ :=
  ∑ y, (Complex.normSq ((interferometer W phase) (.inl y) (.inl x)) -
    Complex.normSq ((interferometer W phase) (.inr y) (.inl x)))

/-- The actual selector mean is the real part of the phased diagonal coefficient. -/
theorem selector_score (W : Matrix I I ℂ) (phase : ℂ) (x : I) :
    selectorScore W phase x = (phase * W x x).re := by
  have h (y : I) :
      Complex.normSq ((interferometer W phase) (.inl y) (.inl x)) -
        Complex.normSq ((interferometer W phase) (.inr y) (.inl x)) =
      if y = x then (phase * W y x).re else 0 := by
    by_cases hy : y = x
    · subst y
      simp [interferometer, Matrix.fromBlocks_multiply, Matrix.smul_apply,
        Complex.normSq_apply, Complex.mul_re, Complex.mul_im, div_eq_mul_inv]
      ring
    · simp [interferometer, Matrix.fromBlocks_multiply, Matrix.smul_apply,
        hy, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, div_eq_mul_inv]
  simp [selectorScore, h]

/-- The real and imaginary records for the loss use the same word and the selector phases
one and minus i, and recover exactly the two components in Equation (460). -/
theorem pairwise_loss_readout {n : ℕ}
    (U Z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (x y : Fin n → Bool) :
    selectorScore (lossWord U Z x y) 1 x = ((U * Z * Uᴴ) x y).re ∧
      selectorScore (lossWord U Z x y) (-Complex.I) x = ((U * Z * Uᴴ) x y).im := by
  simp [selector_score, loss_word_diagonal, Complex.mul_re]

/-- A local z observable negates precisely the components with one at its selected wire. -/
def localZ {n : ℕ} (wire : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (fun input => if input wire then -1 else 1)

/-- The pairwise signed records specialize to the local Pauli Z measurement of the loss. -/
theorem local_pauli_loss_readout {n : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (wire : Fin n) (x y : Fin n → Bool) :
    selectorScore (lossWord U (localZ wire) x y) 1 x =
      ((U * localZ wire * Uᴴ) x y).re ∧
    selectorScore (lossWord U (localZ wire) x y) (-Complex.I) x =
      ((U * localZ wire * Uᴴ) x y).im :=
  pairwise_loss_readout U (localZ wire) x y

/-- Lift a single-qubit operator onto its wire in a Boolean register. -/
def onWire {n : ℕ} (wire : Fin n) (op : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of (fun out input => if ∀ j, j ≠ wire → out j = input j then op (out wire) (input wire)
    else 0)

/-- A CNOT basis action with distinct control and target wires. -/
def cnotPerm {n : ℕ} (control target : Fin n) (distinct : control ≠ target) :
    Equiv.Perm (Fin n → Bool) := by
  let f : (Fin n → Bool) → Fin n → Bool := fun x i =>
    if i = target then x i ^^ x control else x i
  have involutive : Function.Involutive f := by
    intro x
    funext i
    by_cases hi : i = target
    · subst i
      simp [f, distinct]
    · simp [f, hi]
  exact ⟨f, f, involutive, involutive⟩

/-- The Y-axis angle gate in the zero-then-one Boolean basis. -/
noncomputable def rotateY (angle : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of (fun out input =>
    if out = input then (Real.cos (angle / 2) : ℂ)
    else if out then (Real.sin (angle / 2) : ℂ) else -(Real.sin (angle / 2) : ℂ))

/-- W from Equation (53) emits CX-RY-CX at each consecutive pair, in matrix-product order. -/
noncomputable def entanglingLayer {n : ℕ} (angles : Fin (n - 1) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.ofFn fun i : Fin (n - 1) =>
    let control : Fin n := ⟨i, by have := i.isLt; omega⟩
    let target : Fin n := ⟨i.val + 1, by have := i.isLt; omega⟩
    let cx := (cnotPerm control target (by
      intro h
      have eq := congrArg Fin.val h
      exact (Nat.ne_of_lt (Nat.lt_succ_self _)) eq)).permMatrix ℂ
    cx * onWire control (rotateY (angles i)) * cx).prod

/-- An arbitrary local rotation layer has one provided unitary per wire. -/
def rotationLayer {n : ℕ} (rotations : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.ofFn fun i => onWire i (rotations i)).prod

/-- The training circuit of Equation (53), including the initial rotation layer. -/
noncomputable def trainingWord {n layers : ℕ} (initial : Fin n → Matrix Bool Bool ℂ)
    (rotations : Fin layers → Fin n → Matrix Bool Bool ℂ)
    (angles : Fin layers → Fin (n - 1) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (List.ofFn fun l => rotationLayer (rotations l) * entanglingLayer (angles l)).prod *
    rotationLayer initial

/-- The concrete training word can be used directly as the input to both local-loss readouts. -/
theorem training_local_readout {n layers : ℕ} (initial : Fin n → Matrix Bool Bool ℂ)
    (rotations : Fin layers → Fin n → Matrix Bool Bool ℂ)
    (angles : Fin layers → Fin (n - 1) → ℝ) (wire : Fin n) (x y : Fin n → Bool) :
    let U := trainingWord initial rotations angles
    selectorScore (lossWord U (localZ wire) x y) 1 x =
      ((U * localZ wire * Uᴴ) x y).re ∧
    selectorScore (lossWord U (localZ wire) x y) (-Complex.I) x =
      ((U * localZ wire * Uᴴ) x y).im :=
  local_pauli_loss_readout _ wire x y

end Qatlib.Papers.Trainability23
