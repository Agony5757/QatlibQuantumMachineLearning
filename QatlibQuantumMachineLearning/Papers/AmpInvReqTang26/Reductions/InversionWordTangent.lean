/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# The tangent of a fixed ordinary forward word

Differentiating a physical forward word at the identity inserts one
copy of the oracle tangent at each actual query. After removing the
known zero-time evaluation, each insertion is a unitary compression
of that tangent. This is the fixed-word expansion used in
[Odake–Yoshida–Murao](https://arxiv.org/abs/2405.07625v1), Appendix A.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Matrix.Norms.L2Operator

variable {K : Type} [Fintype K] [DecidableEq K]

/-- The matrix of an ordinary forward word, in the execution order of Run. -/
def inversionEval (O : Matrix K K ℂ) : Circuit K → Matrix K K ℂ
  | [] => 1
  | .gate G :: C => inversionEval O C * G
  | .query :: C => inversionEval O C * O

/-- The matrix evaluation implements the original vector semantics. -/
theorem inversion_eval_run (O : Matrix K K ℂ) (C : Circuit K) (v : QState K) :
    inversionEval O C *ᵥ v = Run O C v := by
  induction C generalizing v with
  | nil => simp [inversionEval]
  | cons t C ih =>
    cases t <;> simp [inversionEval, ← Matrix.mulVec_mulVec, ApplyGate, ih]

/-- The known operations before each of the actual query slots, with
all earlier occurrences of the oracle replaced by the identity. -/
def inversionPrefixes : Circuit K → List (Matrix K K ℂ)
  | [] => []
  | .gate G :: C => (inversionPrefixes C).map (· * G)
  | .query :: C => 1 :: inversionPrefixes C

/-- The number of prefix operators is exactly the number of query instructions. -/
theorem inversion_prefix_count (C : Circuit K) : (inversionPrefixes C).length = QueryCount C := by
  induction C with
  | nil => rfl
  | cons t C ih => cases t <;> simp [inversionPrefixes, ih]

/-- All prefix operators are unitary whenever the fixed gates are unitary. -/
theorem inversion_prefix_unitary (C : Circuit K) (hC : IsUnitaryCircuit C) :
    ∀ P ∈ inversionPrefixes C, P ∈ Matrix.unitaryGroup K ℂ := by
  induction C with
  | nil => simp [inversionPrefixes]
  | cons t C ih =>
    cases t with
    | gate G =>
      obtain ⟨hG, hR⟩ := (isUnitaryCircuit_gate G C).mp hC
      intro P hP
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp (by simpa only [inversionPrefixes] using hP)
      exact Submonoid.mul_mem _ (ih hR B hB) hG
    | query =>
      intro P hP
      rcases List.mem_cons.mp (by simpa only [inversionPrefixes] using hP) with rfl | hP
      · exact Submonoid.one_mem _
      · exact ih ((isUnitaryCircuit_query C).mp hC) _ hP

/-- The zero-time word evaluates to a known unitary operator. -/
theorem inversion_eval_one_unitary (C : Circuit K) (hC : IsUnitaryCircuit C) :
    inversionEval (1 : Matrix K K ℂ) C ∈ Matrix.unitaryGroup K ℂ := by
  induction C with
  | nil => exact Submonoid.one_mem _
  | cons t C ih =>
    cases t with
    | gate G =>
      obtain ⟨hG, hR⟩ := (isUnitaryCircuit_gate G C).mp hC
      exact Submonoid.mul_mem _ (ih hR) hG
    | query =>
      simpa only [inversionEval, Matrix.mul_one] using ih ((isUnitaryCircuit_query C).mp hC)

/-- The sum of the tangent conjugations indexed by the actual query prefixes. -/
def inversionTangent (C : Circuit K) (H : Matrix K K ℂ) : Matrix K K ℂ :=
  ((inversionPrefixes C).map (fun P => Pᴴ * H * P)).sum

/-- Passing a known initial gate conjugates the prefix tangent sum. -/
private theorem inversion_tangent_gate (G H : Matrix K K ℂ) (C : Circuit K) :
    inversionTangent (.gate G :: C) H = Gᴴ * inversionTangent C H * G := by
  unfold inversionTangent
  simp only [inversionPrefixes, List.map_map]
  generalize inversionPrefixes C = L
  induction L with
  | nil => simp
  | cons P L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [Function.comp_apply, Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc]

/-- The first-order term of the physical word is its identity
evaluation times the sum of conjugated query derivatives. -/
theorem inversion_eval_derivative (C : Circuit K) (hC : IsUnitaryCircuit C)
    (O : ℝ → Matrix K K ℂ) (hO₀ : O 0 = 1) (H : Matrix K K ℂ)
    (hO : HasDerivAt O H 0) :
    HasDerivAt (fun t => inversionEval (O t) C)
      (inversionEval 1 C * inversionTangent C H) 0 := by
  induction C with
  | nil => simpa [inversionEval, inversionTangent, inversionPrefixes] using
      (hasDerivAt_const 0 (1 : Matrix K K ℂ))
  | cons t C ih =>
    cases t with
    | gate G =>
      obtain ⟨hG, hTail⟩ := (isUnitaryCircuit_gate G C).mp hC
      have hGG : G * Gᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hG
      have hCoef : (inversionEval (1 : Matrix K K ℂ) C * G) *
          (Gᴴ * inversionTangent C H * G) =
          (inversionEval 1 C * inversionTangent C H) * G := by
        calc
          _ = inversionEval 1 C * ((G * Gᴴ) * (inversionTangent C H * G)) := by
            simp only [Matrix.mul_assoc]
          _ = _ := by rw [hGG, Matrix.one_mul, Matrix.mul_assoc]
      simpa only [inversionEval, inversion_tangent_gate, hCoef] using (ih hTail).mul_const G
    | query =>
      have hTail := (isUnitaryCircuit_query C).mp hC
      have h := (ih hTail).mul hO
      simpa only [inversionEval, hO₀, Matrix.mul_one, inversionTangent, inversionPrefixes,
        List.map_cons, List.sum_cons, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_add,
        add_comm] using! h

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
