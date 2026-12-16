/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Transforms.QspSimulation.Achievability.CircuitWellFormed
public import Qatlib.Concepts.Information.Channels.ReferenceError.RefTraceError.TensorOperatorNorm
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# Substitution of forward words for exact inverse calls

The inverse-simulation comparison in [TangWright2025], Section 1, replaces each
uncontrolled inverse call by a forward-only word. The replacement can use a
private register that returns to its initial state. Equality up to one phase
per inverse call preserves the fixed word's physical output and query cost.

The query count of the cited [reversal algorithm](https://arxiv.org/abs/2403.04704v1),
Theorem 1, is bounded here by (3D^2). Its internal inverse-word construction
is an input to the substitution theorem.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.CoherentSim.CoherentOAA
open Qatlib.Concepts.QspSimulation.Achievability (WellFormedAdjointCircuit)
open Qatlib.Concepts.ReferenceError.RefTraceError (kronecker_mulVec_tensorState)
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- Count only inverse calls in a word that may also use the forward oracle. -/
def inverseCallCount {I : Type*} : List (AdjointStep I) → ℕ
  | [] => 0
  | .backward :: rest => inverseCallCount rest + 1
  | _ :: rest => inverseCallCount rest

/-- Lift fixed gates to the joint register and replace each inverse call by
the same forward-only word. The reversal of list order converts the
product convention of `evaluate` to the execution convention of `Run`. -/
def substituteInverseWord {I A : Type*} [DecidableEq A] (inverse : Circuit (I × A)) :
    List (AdjointStep I) → Circuit (I × A)
  | [] => []
  | .gate V :: rest => substituteInverseWord inverse rest ++
      [.gate (V ⊗ₖ (1 : Matrix A A ℂ))]
  | .forward :: rest => substituteInverseWord inverse rest ++ [.query]
  | .backward :: rest => substituteInverseWord inverse rest ++ inverse

/-- Each substituted inverse contributes exactly its forward query count.
All original forward calls still cost one query. -/
theorem substitute_inverse_query_count {I A : Type*} [DecidableEq A]
    (inverse : Circuit (I × A)) (cs : List (AdjointStep I)) :
    QueryCount (substituteInverseWord inverse cs) + inverseCallCount cs =
      adjointQueryCount cs + inverseCallCount cs * QueryCount inverse := by
  induction cs with
  | nil => simp [substituteInverseWord, inverseCallCount, adjointQueryCount]
  | cons step cs ih =>
    cases step <;> simp [substituteInverseWord, inverseCallCount, adjointQueryCount,
      queryCount_append, Nat.add_mul] <;> omega

/-- A replacement word with at most `B` queries gives total overhead at most
`B` times the original number of forward and inverse calls. -/
theorem substitute_inverse_query_budget {I A : Type*} [DecidableEq A]
    (inverse : Circuit (I × A)) (cs : List (AdjointStep I)) (B : ℕ)
    (hB : 1 ≤ B) (hInv : QueryCount inverse ≤ B) :
    QueryCount (substituteInverseWord inverse cs) ≤ B * adjointQueryCount cs := by
  induction cs with
  | nil => simp [substituteInverseWord, adjointQueryCount]
  | cons step cs ih =>
    cases step <;> simp [substituteInverseWord, adjointQueryCount, queryCount_append,
      Nat.mul_add] <;> omega

variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- Unitary fixed gates remain unitary after adding the private register. -/
private theorem inverse_lift_gate_unitary {V : Matrix I I ℂ}
    (hV : V ∈ Matrix.unitaryGroup I ℂ) :
    V ⊗ₖ (1 : Matrix A A ℂ) ∈ Matrix.unitaryGroup (I × A) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  have hu : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, hu, Matrix.one_mul, Matrix.one_kronecker_one]

/-- Substitution keeps a circuit well formed provided the replacement
itself is a unitary forward word. -/
theorem substitute_inverse_word_unitary (inverse : Circuit (I × A))
    (hInv : IsUnitaryCircuit inverse) (cs : List (AdjointStep I))
    (hcs : WellFormedAdjointCircuit cs) :
    IsUnitaryCircuit (substituteInverseWord inverse cs) := by
  induction cs with
  | nil => exact isUnitaryCircuit_nil
  | cons step cs ih =>
    cases step with
    | gate V =>
      have ⟨hV, hrest⟩ := WellFormedAdjointCircuit.gate_cons_iff V cs |>.mp hcs
      simp [substituteInverseWord, ih hrest, inverse_lift_gate_unitary hV]
    | forward =>
      have hrest := (WellFormedAdjointCircuit.forward_cons_iff cs).mp hcs
      simp [substituteInverseWord, ih hrest]
    | backward =>
      have hrest := (WellFormedAdjointCircuit.backward_cons_iff cs).mp hcs
      simp [substituteInverseWord, hInv, ih hrest]

omit [DecidableEq I] [DecidableEq A] in
/-- Linear execution commutes with scaling the input to a forward word. -/
private theorem run_inverse_smul (oracle : Matrix (I × A) (I × A) ℂ)
    (cs : Circuit (I × A)) (z : ℂ) (v : QState (I × A)) :
    Run oracle cs (z • v) = z • Run oracle cs v := by
  induction cs generalizing v with
  | nil => rfl
  | cons step cs ih =>
    cases step <;> simp only [Run, ApplyGate, Matrix.mulVec_smul, ih]

omit [DecidableEq I] in
/-- Acting with a gate tensored with identity affects only the data in a
product state. This also applies to an original forward query. -/
private theorem inverse_lift_apply (V : Matrix I I ℂ) (v : QState I) (anc : QState A) :
    ApplyGate (V ⊗ₖ (1 : Matrix A A ℂ)) (TensorState v anc) =
      TensorState (V *ᵥ v) anc := by
  rw [ApplyGate, kronecker_mulVec_tensorState, Matrix.one_mulVec]

/-- When the forward replacement implements the inverse on every input and
restores its private register, the compiled program implements the original
word up to the same oracle-dependent phase per inverse call. -/
theorem substitute_inverse_word_run (X : Matrix I I ℂ) (anc : QState A)
    (inverse : Circuit (I × A)) (φ : ℂ)
    (hInv : ∀ v : QState I, Run (X ⊗ₖ (1 : Matrix A A ℂ)) inverse (TensorState v anc)
      = φ • TensorState (Xᴴ *ᵥ v) anc)
    (cs : List (AdjointStep I)) (v : QState I) :
    Run (X ⊗ₖ (1 : Matrix A A ℂ)) (substituteInverseWord inverse cs) (TensorState v anc) =
      φ ^ inverseCallCount cs • TensorState (evaluate X cs *ᵥ v) anc := by
  induction cs with
  | nil => simp [substituteInverseWord, inverseCallCount, evaluate]
  | cons step cs ih =>
    cases step with
    | gate V =>
      simp only [substituteInverseWord, run_append, ih, run_gate, run_nil, inverseCallCount,
        evaluate, instructionMatrix, ← Matrix.mulVec_mulVec]
      simp only [ApplyGate, Matrix.mulVec_smul]
      rw [← ApplyGate, inverse_lift_apply]
    | forward =>
      simp only [substituteInverseWord, run_append, ih, run_query, run_nil, inverseCallCount,
        evaluate, instructionMatrix, ← Matrix.mulVec_mulVec]
      simp only [ApplyGate, Matrix.mulVec_smul]
      rw [← ApplyGate, inverse_lift_apply]
    | backward =>
      simp only [substituteInverseWord, run_append, ih, run_inverse_smul, hInv,
        inverseCallCount, evaluate, instructionMatrix, ← Matrix.mulVec_mulVec, pow_succ, mul_smul]

/-- A unit-modulus phase accumulated by the substitution preserves all
computational-basis Born masses. -/
theorem substitute_inverse_born (X : Matrix I I ℂ) (anc : QState A)
    (inverse : Circuit (I × A)) (φ : ℂ) (hφ : ‖φ‖ = 1)
    (hInv : ∀ v : QState I, Run (X ⊗ₖ (1 : Matrix A A ℂ)) inverse (TensorState v anc)
      = φ • TensorState (Xᴴ *ᵥ v) anc)
    (cs : List (AdjointStep I)) (v : QState I) (j : I × A) :
    ‖Run (X ⊗ₖ (1 : Matrix A A ℂ)) (substituteInverseWord inverse cs)
        (TensorState v anc) j‖ ^ 2 =
      ‖TensorState (evaluate X cs *ᵥ v) anc j‖ ^ 2 := by
  rw [substitute_inverse_word_run X anc inverse φ hInv]
  simp [Pi.smul_apply, smul_eq_mul, norm_pow, hφ]

/-- The joint output density, and therefore every reduced output density,
is unchanged by the uniform phase of the substituted inverse calls. -/
theorem substitute_inverse_density (X : Matrix I I ℂ) (anc : QState A)
    (inverse : Circuit (I × A)) (φ : ℂ) (hφ : ‖φ‖ = 1)
    (hInv : ∀ v : QState I, Run (X ⊗ₖ (1 : Matrix A A ℂ)) inverse (TensorState v anc)
      = φ • TensorState (Xᴴ *ᵥ v) anc)
    (cs : List (AdjointStep I)) (v : QState I) :
    let after := Run (X ⊗ₖ (1 : Matrix A A ℂ)) (substituteInverseWord inverse cs)
      (TensorState v anc)
    let before := TensorState (evaluate X cs *ᵥ v) anc
    vecMulVec after (star after) = vecMulVec before (star before) := by
  dsimp only
  rw [substitute_inverse_word_run X anc inverse φ hInv]
  let z := φ ^ inverseCallCount cs
  let w := TensorState (evaluate X cs *ᵥ v) anc
  have hz : ‖z‖ = 1 := by simp [z, norm_pow, hφ]
  have hmul : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  change vecMulVec (z • w) (star (z • w)) = vecMulVec w (star w)
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul]
  calc
    _ = (star z * z) * (w i * star (w j)) := by ring
    _ = _ := by rw [hmul, one_mul]

/-- The query budget in arXiv:2403.04704v1, Theorem 1, is at most (3D^2)
for every positive data dimension. -/
theorem reversal_query_formula_le (D : ℕ) (hD : 0 < D) :
    D * ⌈Real.pi / (2 * Real.arcsin (1 / (D : ℝ)))⌉₊ - 1 ≤ 3 * D ^ 2 := by
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hd1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hx : 0 < 1 / (D : ℝ) := by positivity
  have hx1 : 1 / (D : ℝ) ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hd1)
  have hmin : (1 : ℝ) / D ≤ Real.arcsin (1 / (D : ℝ)) := by
    have h := Real.sin_le (show 0 ≤ Real.arcsin (1 / (D : ℝ)) from
      Real.arcsin_nonneg.mpr hx.le)
    rwa [Real.sin_arcsin (by linarith) hx1] at h
  have hpositive : 0 < Real.arcsin (1 / (D : ℝ)) := hx.trans_le hmin
  have hratio : Real.pi / (2 * Real.arcsin (1 / (D : ℝ))) ≤ 2 * (D : ℝ) := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hmul := mul_le_mul_of_nonneg_left hmin hd.le
    rw [mul_one_div, div_self hd.ne'] at hmul
    linarith [Real.pi_lt_four]
  have hceil : ⌈Real.pi / (2 * Real.arcsin (1 / (D : ℝ)))⌉₊ ≤ 2 * D := by
    apply Nat.ceil_le.mpr
    exact_mod_cast hratio
  calc
    _ ≤ D * ⌈Real.pi / (2 * Real.arcsin (1 / (D : ℝ)))⌉₊ := Nat.sub_le ..
    _ ≤ D * (2 * D) := Nat.mul_le_mul_left D hceil
    _ ≤ _ := by nlinarith

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
