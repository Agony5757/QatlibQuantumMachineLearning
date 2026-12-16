/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Linear.Access.MatrixAccess.KnownFrameSynth.KnownQubitEuler
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.LocalReflectionGates
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.GateVocab.CircuitRelabel
public import Qatlib.Foundations.Operator.Matrices.MatrixGeometry.BranchUnitary.Defs

/-!
# Batched Quantum-Train circuits

[FedQTrain24], Eqs. (1)–(3) and (5)–(6) and Figure 1.
The circuit alternates single-wire rotations and controlled rotations. The Born
probability of a basis label is passed with the label to a classical decoder,
which returns one chunk of parameters.
-/

@[expose] public section
noncomputable section

namespace Qatlib.Papers.FedQTrain24.QuantumTrain

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.MatrixGeometry.BranchUnitary
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.GateVocabulary.GateVocab
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth

/-- The one-wire gate of Eq. (1), expressed in the public Euler coordinates. -/
def u3 (μ φ lam : ℝ) : Matrix Bool Bool ℂ :=
  knownQubitUnitary ⟨(φ + lam) / 2, -φ, -μ, -lam⟩

/-- All four entries in the original U3 matrix, with the sign of the upper entry. -/
theorem u3_entries (μ φ lam : ℝ) (i j : Bool) :
    u3 μ φ lam i j =
      if i then
        if j then Complex.exp (((φ + lam : ℝ) : ℂ) * Complex.I) * Real.cos (μ / 2)
        else Complex.exp ((φ : ℂ) * Complex.I) * Real.sin (μ / 2)
      else
        if j then -(Complex.exp ((lam : ℂ) * Complex.I) * Real.sin (μ / 2))
        else Real.cos (μ / 2) := by
  have exp_combine (a b c : ℝ) :
      Complex.exp ((a : ℂ) * Complex.I) *
          (Complex.exp ((b : ℂ) * Complex.I) * Complex.exp ((c : ℂ) * Complex.I)) =
        Complex.exp (((a + b + c : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  cases i <;> cases j <;>
    simp only [u3, knownQubitUnitary, Matrix.smul_apply, smul_eq_mul, eulerPRP_ff, eulerPRP_ft,
      eulerPRP_tf, eulerPRP_tt, Bool.false_eq_true, ite_false, ite_true,
      neg_div, Real.cos_neg, Real.sin_neg, mul_neg, neg_mul]
  · calc
      _ = (Complex.exp ((((φ + lam) / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) *
         Complex.exp (((-(lam / 2) : ℝ) : ℂ) * Complex.I))) * Real.cos (μ / 2) := by ring
      _ = _ := by rw [exp_combine]; rw [show (φ + lam) / 2 + -(φ / 2) + -(lam / 2) = 0 by ring]; simp
  · have h := exp_combine ((φ + lam) / 2) (-(φ / 2)) (lam / 2)
    rw [show (φ + lam) / 2 + -(φ / 2) + lam / 2 = lam by ring] at h
    simp only [Complex.ofReal_neg, neg_mul, neg_neg] at h ⊢
    linear_combination -(Real.sin (μ / 2) : ℂ) * h
  · have h := exp_combine ((φ + lam) / 2) (φ / 2) (-(lam / 2))
    rw [show (φ + lam) / 2 + φ / 2 + -(lam / 2) = φ by ring] at h
    simp only [Complex.ofReal_neg, neg_mul, neg_neg] at h ⊢
    linear_combination (Real.sin (μ / 2) : ℂ) * h
  · have h := exp_combine ((φ + lam) / 2) (φ / 2) (lam / 2)
    rw [show (φ + lam) / 2 + φ / 2 + lam / 2 = φ + lam by ring] at h
    simp only [Complex.ofReal_neg, neg_mul, neg_neg] at h ⊢
    linear_combination (Real.cos (μ / 2) : ℂ) * h

/-- Separates the designated target bit from the unchanged wires. -/
def targetSplit {n : ℕ} (w : Fin n) :
    Reg n ≃ Bool × ({i : Fin n // i ≠ w} → Bool) where
  toFun x := (x w, fun i => x i)
  invFun p i := if h : i = w then p.1 else p.2 ⟨i, h⟩
  left_inv x := by
    funext i
    by_cases h : i = w
    · simp [h]
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp [i.property]

/-- Eq. (2) acts on the target only in the control-one branch. -/
def cu3 {n : ℕ} (c t : Fin n) (h : c ≠ t) (μ φ lam : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  relabelGate (targetSplit t).symm
    (controlled fun x => if x ⟨c, h⟩ then u3 μ φ lam else 1)

/-- Lifting the controlled gate to distinct register wires preserves unitarity. -/
theorem cu3_unitary {n : ℕ} (c t : Fin n) (h : c ≠ t) (μ φ lam : ℝ) :
    cu3 c t h μ φ lam ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  apply (relabelGate_mem_unitaryGroup _ _).2
  apply controlled_unitary
  intro x
  split
  · exact knownQubitUnitary_unitary _
  · exact Submonoid.one_mem _

/-- Addresses and angles of the source rotation and its controlled variant. -/
inductive WordGate (n : ℕ)
  | single (target : Fin n) (μ φ lam : ℝ)
  | control (control target : Fin n) (distinct : control ≠ target) (μ φ lam : ℝ)

/-- A gate evaluates on the whole computational register with all inactive wires unchanged. -/
def WordGate.matrix {n : ℕ} : WordGate n → Matrix (Reg n) (Reg n) ℂ
  | .single w μ φ lam => wireGate n w (u3 μ φ lam)
  | .control c t h μ φ lam => cu3 c t h μ φ lam

/-- Each letter in the source layer word is a unitary operation. -/
theorem WordGate.unitary {n : ℕ} (g : WordGate n) :
    g.matrix ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  cases g with
  | single w μ φ lam => exact wireGate_unitary n w _ (knownQubitUnitary_unitary _)
  | control c t h μ φ lam => exact cu3_unitary c t h μ φ lam

/-- One layer of Eq. (3) and Figure 1: every wire gets a U3, then the
controlled gates visit consecutive pairs and wrap from the last wire to the first. -/
def layer {n : ℕ} (single : Fin (n + 2) → ℝ × ℝ × ℝ)
    (couple : Fin (n + 1) → ℝ × ℝ × ℝ) (wrap : ℝ × ℝ × ℝ) :
    List (WordGate (n + 2)) :=
  List.ofFn (fun w => .single w (single w).1 (single w).2.1 (single w).2.2) ++
    List.ofFn (fun i =>
      .control i.castSucc i.succ (fun h => Nat.ne_of_lt (Nat.lt_succ_self i.val)
        (congrArg Fin.val h)) (couple i).1 (couple i).2.1 (couple i).2.2) ++
    [.control (Fin.last (n + 1)) 0 (fun h => Nat.succ_ne_zero n (congrArg Fin.val h))
      wrap.1 wrap.2.1 wrap.2.2]

/-- Concatenate the chronological gate lists of the L trained layers. -/
def trainedWord {n L : ℕ} (single : Fin L → Fin (n + 2) → ℝ × ℝ × ℝ)
    (couple : Fin L → Fin (n + 1) → ℝ × ℝ × ℝ) (wrap : Fin L → ℝ × ℝ × ℝ) :
    List (WordGate (n + 2)) :=
  (List.ofFn fun j => layer (single j) (couple j) (wrap j)).flatten

/-- Evaluate the ordered product of the compiled gate layers. -/
def runWord {n : ℕ} (gates : List (WordGate n)) (ψ : QState (Reg n)) : QState (Reg n) :=
  gates.foldl (fun ψ g => ApplyGate g.matrix ψ) ψ

/-- Executing any sequence of compiled layers preserves the input norm. -/
theorem run_normalized {n : ℕ} (gates : List (WordGate n)) (ψ : QState (Reg n))
    (h : Normalized ψ) : Normalized (runWord gates ψ) := by
  induction gates generalizing ψ with
  | nil => exact h
  | cons g gs ih => exact ih _ (normalized_applyGate g.unitary h)

/-- Evaluate the quantum part and decode a single measurement probability into one parameter batch. -/
def decodeBatch {n b : ℕ} (gates : List (WordGate n))
    (decode : Reg n → ℝ → Fin b → ℝ) (x : Reg n) (i : Fin b) : ℝ :=
  decode x (BornProb (runWord gates (Ket (ZeroStr n))) x) i

/-- The actual circuit computes a probability distribution, and the same sampled basis weight is
the input to every component in its batch as in Eqs. (5) and (6). -/
theorem batch_readout {n b : ℕ} (gates : List (WordGate n))
    (decode : Reg n → ℝ → Fin b → ℝ) (x : Reg n) :
    (∑ y, BornProb (runWord gates (Ket (ZeroStr n))) y) = 1 ∧
      decodeBatch gates decode x = decode x (BornProb (runWord gates (Ket (ZeroStr n))) x) :=
  ⟨run_normalized _ _ (normalized_ket _), rfl⟩

/-- The L-layer circuit of Figure 1 yields a normalized Born readout for the
batched decoder. -/
theorem trained_readout {n L b : ℕ} (single : Fin L → Fin (n + 2) → ℝ × ℝ × ℝ)
    (couple : Fin L → Fin (n + 1) → ℝ × ℝ × ℝ) (wrap : Fin L → ℝ × ℝ × ℝ)
    (decode : Reg (n + 2) → ℝ → Fin b → ℝ) (x : Reg (n + 2)) :
    let word := trainedWord single couple wrap
    (∑ y, BornProb (runWord word (Ket (ZeroStr (n + 2)))) y) = 1 ∧
      decodeBatch word decode x = decode x (BornProb (runWord word (Ket (ZeroStr (n + 2)))) x) :=
  batch_readout _ decode x

end Qatlib.Papers.FedQTrain24.QuantumTrain
