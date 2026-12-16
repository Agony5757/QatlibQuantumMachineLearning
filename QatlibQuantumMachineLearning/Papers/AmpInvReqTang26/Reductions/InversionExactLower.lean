/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversionFixedLower
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversionOracleShift
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversionUnitaryTest

@[expose] public section

/-!
# Ruling out saturation of the fixed-word inversion lower bound

The equality case of the Choi trace test would make every first-query
Kraus trace vanish. Moving the base oracle by a known data unitary
gives the same clean inversion problem and the same query ledger.
The traces must then vanish against every unitary, forcing the first
query input frame to be zero, contrary to its isometry. This proves
the integer bound of [Odake–Yoshida–Murao](https://arxiv.org/abs/2405.07625v1)
for the fixed ordinary clean word model.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- At equality in the tangent test, every individual Kraus trace is zero. -/
theorem inversion_saturated_query_trace {n : ℕ}
    (V : Fin n → Matrix (I × A) I ℂ) (δ : I → ℂ)
    (hTrace : ∑ i : I, δ i = (n : ℂ) + 1)
    (hGen : ∀ i j : I, (∑ r : Fin n,
        ((V r)ᴴ * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * V r) i j) =
        -1 + if i = j then δ i else 0)
    (hSat : n + 1 = (Fintype.card I) ^ 2)
    (r : Fin n) (a : A) :
    (∑ i : I, V r (i, a) i) = 0 := by
  have hReal : (n : ℝ) + 1 = (Fintype.card I : ℝ) ^ 2 := by exact_mod_cast hSat
  have hs := inversion_tangent_trace_residual V δ hTrace hGen
  rw [hReal, sub_self] at hs
  have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun (_ : Fin n) _ =>
    Finset.sum_nonneg (fun (_ : A) _ => sq_nonneg _))).mp hs.symm r (Finset.mem_univ r)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun (_ : A) _ => sq_nonneg _)).mp hr a
    (Finset.mem_univ a)
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp ha)

/-- The first element of a nonempty list in its dependent index type. -/
private theorem inversion_head_get {B : Type} (L : List B) (hL : 0 < L.length) :
    L.head? = some (L.get ⟨0, hL⟩) := by
  cases L with
  | nil => simp at hL
  | cons b L => rfl

/-- Tensoring the fixed input workspace commutes with active data gates. -/
private theorem inversion_seed_covariant (P : Matrix I I ℂ) (anc : QState A) :
    (P ⊗ₖ (1 : Matrix A A ℂ)) * inversionSeed anc = inversionSeed anc * P := by
  ext ⟨i,a⟩ j
  simp [Matrix.mul_apply, inversionSeed, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, mul_ite]
  exact mul_comm _ _

/-- Exact ordinary forward inversion on a fixed clean workspace in
dimension at least two requires at least D² actual forward calls. -/
theorem fixed_forward_inverse_exact [Nonempty I] (hDim : 2 ≤ Fintype.card I)
    (C : Circuit (I × A)) (hC : IsUnitaryCircuit C)
    (anc : QState A) (hAnc : Normalized anc)
    (hInv : ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState I,
      Run (U ⊗ₖ (1 : Matrix A A ℂ)) C (TensorState v anc) = φ • TensorState (Uᴴ *ᵥ v) anc) :
    (Fintype.card I) ^ 2 ≤ QueryCount C := by
  by_contra h
  have hFloor := fixed_forward_inverse_quadratic C hC anc hAnc hInv
  have hSat : QueryCount C + 1 = (Fintype.card I) ^ 2 := by omega
  have hFour : 4 ≤ (Fintype.card I) ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul hDim hDim
  have hq : 0 < QueryCount C := by omega
  let L := inversionPrefixes C
  have hL : 0 < L.length := (inversion_prefix_count C).symm ▸ hq
  let ix : Fin L.length := ⟨0, hL⟩
  let P₀ := L.get ix
  let V := inversionSeed (I := I) anc
  let W := P₀ * V
  have hHead : L.head? = some P₀ := inversion_head_get L hL
  have hV : Vᴴ * V = 1 := inversion_seed_isometry _ hAnc
  have hP₀ : P₀ ∈ Matrix.unitaryGroup (I × A) ℂ :=
    inversion_prefix_unitary C hC _ (List.get_mem L ix)
  have hW : Wᴴ * W = 1 := by
    have hp : P₀ᴴ * P₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hP₀
    dsimp only [W]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P₀ᴴ P₀, hp, Matrix.one_mul, hV]
  let B (a : A) : Matrix I I ℂ := fun i j => W (i,a) j
  have hTest (a : A) (P : Matrix I I ℂ) (hP : P ∈ Matrix.unitaryGroup I ℂ) :
      (B a * P).trace = 0 := by
    let C' := inversionShiftWord P C
    obtain ⟨hC', hq'⟩ := inversion_shift_word_cost P hP C hC
    have hInv' := inversion_shift_word_clean P hP C anc hInv
    let L' := inversionPrefixes C'
    have hLen : L'.length = QueryCount C := (inversion_prefix_count C').trans hq'
    have hL' : 0 < L'.length := hLen.symm ▸ hq
    let ix' : Fin L'.length := ⟨0, hL'⟩
    have hHead' : L'.head? = some (P₀ * (P ⊗ₖ (1 : Matrix A A ℂ))) := by
      rw [inversion_shift_word_first, hHead]
      rfl
    have hFirst : L'.get ix' = P₀ * (P ⊗ₖ (1 : Matrix A A ℂ)) :=
      Option.some.inj ((inversion_head_get L' hL').symm.trans hHead')
    obtain ⟨δ, hδ, hGen⟩ := inversion_fixed_frame_generators C' hC' V hV
      (inversion_clean_contract_matrix C' anc hInv')
    have hSat' : L'.length + 1 = (Fintype.card I) ^ 2 := hLen.symm ▸ hSat
    have hRaw := inversion_saturated_query_trace
      (fun r : Fin L'.length => L'.get r * V) δ hδ hGen hSat' ix' a
    change (∑ i : I, (L'.get ix' * V) (i,a) i) = 0 at hRaw
    rw [hFirst, Matrix.mul_assoc, inversion_seed_covariant] at hRaw
    simpa only [← Matrix.mul_assoc] using! hRaw
  have hB : ∀ a : A, B a = 0 := fun a => inversion_unitary_trace_test _ (hTest a)
  have hZero : W = 0 := by
    ext ⟨i,a⟩ j
    exact congrFun (congrFun (hB a) i) j
  rw [hZero, Matrix.mul_zero] at hW
  exact zero_ne_one hW

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
