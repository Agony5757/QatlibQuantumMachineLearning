/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# The two-dimensional conjugate-oracle subroutine

The [unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1)
uses the complex-conjugation word from
[Miyazaki, Soeda, and Murao](https://arxiv.org/abs/1706.03481v5).
For dimension two the antisymmetric encoding in their Equation (3)
is already a unitary on the one data register. The subroutine
uses one ordinary forward call and no auxiliary register.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit

/-- The antisymmetric encoding in dimension two, up to an irrelevant
choice of the two-qubit antisymmetric state's overall sign. -/
def qubitAntisymmetricGate : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

/-- The two-dimensional antisymmetric encoding is unitary. -/
theorem qubit_antisymmetric_gate_unitary :
    qubitAntisymmetricGate ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitAntisymmetricGate, Matrix.mul_apply, Fin.sum_univ_two]

/-- The actual one-slot word that conjugates a special unitary in dimension two. -/
def qubitConjugateWord : Circuit (Fin 2) :=
  [.gate qubitAntisymmetricGateᴴ, .query, .gate qubitAntisymmetricGate]

/-- All fixed gates are unitary. There is exactly one ordinary forward slot. -/
theorem qubit_conjugate_word_cost :
    IsUnitaryCircuit qubitConjugateWord ∧ QueryCount qubitConjugateWord = 1 :=
  ⟨by simp [qubitConjugateWord, qubit_antisymmetric_gate_unitary,
      conjTranspose_mem_unitaryGroup qubit_antisymmetric_gate_unitary], rfl⟩

/-- In dimension two the fixed word implements the
entrywise conjugate of the unknown special unitary on every input. -/
theorem qubit_conjugate_word_run (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) (v : QState (Fin 2)) :
    Run U qubitConjugateWord v = (U.map star) *ᵥ v := by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
  have hunit : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  have ha : U.adjugate * U = 1 := by
    rw [Matrix.adjugate_mul, hd, one_smul]
  have hadj : U.adjugate = Uᴴ := calc
    _ = U.adjugate * (U * Uᴴ) := by rw [hunit, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ha, Matrix.one_mul]
  have hflip : qubitAntisymmetricGate * U * qubitAntisymmetricGateᴴ = U.adjugateᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qubitAntisymmetricGate, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  simp only [qubitConjugateWord, run_gate, run_query, run_nil, ApplyGate, Matrix.mulVec_mulVec,
    ← Matrix.mul_assoc, hflip, hadj]
  rfl

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
