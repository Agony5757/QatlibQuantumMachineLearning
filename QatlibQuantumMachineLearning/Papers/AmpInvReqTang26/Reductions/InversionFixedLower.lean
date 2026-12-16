/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversionChoi
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.InversionWordTangent

@[expose] public section

/-!
# The quadratic lower bound for a clean fixed forward inverse

The matrix path through the identity turns the exact clean inversion
contract into the local generator equation of
[Odake–Yoshida–Murao](https://arxiv.org/abs/2405.07625v1), (A23)–(A25).
The unknown scalar is eliminated before differentiation. The Choi test
then proves the quadratic asymptotic lower bound in the same fixed
ordinary forward model as the QURA word.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The active port lift is complex linear in the data operator. -/
private def inversionPortLift : Matrix I I ℂ →ₗ[ℂ] Matrix (I × A) (I × A) ℂ where
  toFun M := M ⊗ₖ (1 : Matrix A A ℂ)
  map_add' M N := Matrix.add_kronecker M N _
  map_smul' c M := Matrix.smul_kronecker c M _

/-- Compress an operator between two rectangular input frames. -/
private def inversionCompress (B V : Matrix (I × A) I ℂ) :
    Matrix (I × A) (I × A) ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun M := Bᴴ * M * V
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' z M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

/-- Delete the scalar part of a matrix by using its distinguished diagonal entry. -/
private def inversionDropScalar (i₀ : I) : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ where
  toFun M := M - (M i₀ i₀) • 1
  map_add' M N := by
    change M + N - (M i₀ i₀ + N i₀ i₀) • 1 = _
    rw [add_smul]
    abel
  map_smul' z M := by
    change z • M - (z * M i₀ i₀) • 1 = z • (M - M i₀ i₀ • 1)
    rw [smul_sub, mul_smul]

/-- The physical clean inverse contract yields the source generator relation
on the actual query prefixes of any fixed word and isometric input frame. -/
theorem inversion_fixed_frame_generators [Nonempty I] (C : Circuit (I × A)) (hC : IsUnitaryCircuit C)
    (V : Matrix (I × A) I ℂ) (hV : Vᴴ * V = 1)
    (hInv : ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧
      inversionEval (U ⊗ₖ (1 : Matrix A A ℂ)) C * V = φ • (V * Uᴴ)) :
    let L := inversionPrefixes C
    let K (r : Fin L.length) := L.get r * V
    ∃ δ : I → ℂ, (∑ i : I, δ i) = (L.length : ℂ) + 1 ∧
      ∀ i j : I, (∑ r : Fin L.length,
        ((K r)ᴴ * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * K r) i j) =
        -1 + if i = j then δ i else 0 := by
  classical
  let i₀ : I := Classical.choice inferInstance
  let L := inversionPrefixes C
  let T := inversionEval (1 : Matrix (I × A) (I × A) ℂ) C
  let B := T * V
  let K (r : Fin L.length) := L.get r * V
  let G : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
    (∑ r : Fin L.length, (inversionCompress (K r) (K r)).comp inversionPortLift) + LinearMap.id
  let proj := inversionDropScalar i₀
  let F := proj.comp G
  have hUnit : Tᴴ * T = 1 := Matrix.mem_unitaryGroup_iff'.mp (inversion_eval_one_unitary C hC)
  have hB : Bᴴ * B = 1 := by
    dsimp only [B]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᴴ T V, hUnit,
      Matrix.one_mul, hV]
  have hG (H : Matrix I I ℂ) :
      G H = Vᴴ * inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ)) * V + H := by
    have hs : inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ)) =
        ∑ r : Fin L.length, (L.get r)ᴴ * (H ⊗ₖ (1 : Matrix A A ℂ)) * L.get r := by
      simpa only [inversionTangent, List.sum_ofFn, List.get_eq_getElem, L] using!
        (congrArg List.sum (List.ofFn_getElem_eq_map L
          (fun P => Pᴴ * (H ⊗ₖ (1 : Matrix A A ℂ)) * P))).symm
    rw [hs]
    simp only [G, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.id_apply, inversionCompress, K]
    change (∑ r : Fin L.length, (L.get r * V)ᴴ * (H ⊗ₖ (1 : Matrix A A ℂ)) * (L.get r * V)) + H =
      Vᴴ * (∑ r : Fin L.length, (L.get r)ᴴ * (H ⊗ₖ (1 : Matrix A A ℂ)) * L.get r) * V + H
    rw [Matrix.mul_sum, Matrix.sum_mul]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨φ₀, _, hAtOne⟩ := hInv 1 (Submonoid.one_mem _)
  have hBφ : B = φ₀ • V := by
    simpa only [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.mul_one] using hAtOne
  have hcompress (U : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) :
      proj ((inversionCompress B V (inversionEval (U ⊗ₖ (1 : Matrix A A ℂ)) C)) * U) = 0 := by
    obtain ⟨φ, _, hRun⟩ := hInv U hU
    have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    have hEq : (inversionCompress B V (inversionEval (U ⊗ₖ (1 : Matrix A A ℂ)) C)) * U =
        (φ * star φ₀) • 1 := by
      change (Bᴴ * inversionEval (U ⊗ₖ (1 : Matrix A A ℂ)) C * V) * U = _
      rw [Matrix.mul_assoc Bᴴ, hRun, hBφ, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc Vᴴ,
        Matrix.mul_assoc V Uᴴ, hUU, Matrix.mul_one, hV, smul_smul, mul_comm]
    rw [hEq]
    simp [proj, inversionDropScalar]
  have hSkew (H : Matrix I I ℂ) (hH : Hᴴ = -H) : F H = 0 := by
    let curve (t : ℝ) : Matrix I I ℂ := NormedSpace.exp (t • H)
    have hu₀ : curve 0 = 1 := by simp [curve]
    have hu (t : ℝ) : curve t ∈ Matrix.unitaryGroup I ℂ := by
      let inst : NormedAlgebra ℚ (Matrix I I ℂ) := .restrictScalars ℚ ℂ _
      apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
      change (t • H)ᴴ = -(t • H)
      rw [Matrix.conjTranspose_smul, hH, star_trivial, smul_neg]
    have hu' : HasDerivAt curve H 0 := by
      simpa only [curve, zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using!
        hasDerivAt_exp_smul_const H (0 : ℝ)
    let lift : Matrix I I ℂ →L[ℝ] Matrix (I × A) (I × A) ℂ :=
      ((inversionPortLift (I := I) (A := A)).restrictScalars ℝ).toContinuousLinearMap
    have hiLift : HasDerivAt (fun t => curve t ⊗ₖ (1 : Matrix A A ℂ))
        (H ⊗ₖ (1 : Matrix A A ℂ)) 0 := by
      change HasDerivAt (fun t => lift (curve t)) (lift H) 0
      exact lift.hasFDerivAt.comp_hasDerivAt 0 hu'
    have hi₀ : curve 0 ⊗ₖ (1 : Matrix A A ℂ) = 1 := by rw [hu₀, Matrix.one_kronecker_one]
    have hw := inversion_eval_derivative C hC (fun t => curve t ⊗ₖ (1 : Matrix A A ℂ))
      hi₀ (H ⊗ₖ (1 : Matrix A A ℂ)) hiLift
    let compress : Matrix (I × A) (I × A) ℂ →L[ℝ] Matrix I I ℂ :=
      ((inversionCompress B V).restrictScalars ℝ).toContinuousLinearMap
    have hCoef : compress (T * inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ))) =
        Vᴴ * inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ)) * V := by
      change ((T * V)ᴴ * (T * inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ)))) * V = _
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Vᴴ Tᴴ, ← Matrix.mul_assoc Tᴴ T,
        hUnit, Matrix.one_mul]
    have hZero : compress (inversionEval (curve 0 ⊗ₖ (1 : Matrix A A ℂ)) C) = 1 := by
      rw [hi₀]
      change Bᴴ * T * V = 1
      rw [Matrix.mul_assoc]
      exact hB
    have hdC : HasDerivAt (fun t => compress (inversionEval (curve t ⊗ₖ (1 : Matrix A A ℂ)) C))
        (compress (T * inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ)))) 0 :=
      compress.hasFDerivAt.comp_hasDerivAt 0 hw
    have hdM :
        HasDerivAt (fun t => compress (inversionEval (curve t ⊗ₖ (1 : Matrix A A ℂ)) C) * curve t)
          (G H) 0 := by
      have coeff : compress (T * inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ))) * curve 0 +
          compress (inversionEval (curve 0 ⊗ₖ (1 : Matrix A A ℂ)) C) * H = G H := by
        rw [hZero, hu₀, Matrix.mul_one, Matrix.one_mul, hCoef, hG]
      have hh := hdC.mul hu'
      change HasDerivAt
        (fun t => compress (inversionEval (curve t ⊗ₖ (1 : Matrix A A ℂ)) C) * curve t)
        (compress (T * inversionTangent C (H ⊗ₖ (1 : Matrix A A ℂ))) * curve 0 +
          compress (inversionEval (curve 0 ⊗ₖ (1 : Matrix A A ℂ)) C) * H) 0 at hh
      rwa [coeff] at hh
    let remove : Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
      (proj.restrictScalars ℝ).toContinuousLinearMap
    have hh := remove.hasFDerivAt.comp_hasDerivAt 0 hdM
    have hz : (fun t => remove (compress (inversionEval (curve t ⊗ₖ (1 : Matrix A A ℂ)) C) * curve t)) =
        fun _ : ℝ => (0 : Matrix I I ℂ) := by
      funext t
      exact hcompress (curve t) (hu t)
    change HasDerivAt
      (fun t => remove (compress (inversionEval (curve t ⊗ₖ (1 : Matrix A A ℂ)) C) * curve t))
        (remove (G H)) 0 at hh
    rw [hz] at hh
    exact hh.unique (hasDerivAt_const 0 0)
  have hAll (H : Matrix I I ℂ) : F H = 0 := by
    have hMinus : (H - Hᴴ)ᴴ = -(H - Hᴴ) := by simp [Matrix.conjTranspose_sub, neg_sub]
    have hPlus : (Complex.I • (H + Hᴴ))ᴴ = -(Complex.I • (H + Hᴴ)) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        Complex.star_def, Complex.conj_I, add_comm, neg_smul]
    have h₁ : F H - F Hᴴ = 0 := by simpa only [map_sub] using hSkew _ hMinus
    have h₂' : Complex.I • (F H + F Hᴴ) = 0 := by simpa only [map_smul, map_add] using hSkew _ hPlus
    have h₂ := (smul_eq_zero.mp h₂').resolve_left Complex.I_ne_zero
    ext i j
    have h₁' := congrFun (congrFun h₁ i) j
    have h₂' := congrFun (congrFun h₂ i) j
    change (F H) i j - (F Hᴴ) i j = 0 at h₁'
    change (F H) i j + (F Hᴴ) i j = 0 at h₂'
    change (F H) i j = 0
    linear_combination (h₁' + h₂') / 2
  let δ (i : I) := G (Matrix.single i i 1) i₀ i₀
  have hK (r : Fin L.length) : (K r)ᴴ * K r = 1 := by
    have hp : L.get r ∈ Matrix.unitaryGroup (I × A) ℂ :=
      inversion_prefix_unitary C hC _ (List.get_mem L r)
    have hp' : (L.get r)ᴴ * L.get r = 1 := Matrix.mem_unitaryGroup_iff'.mp hp
    dsimp only [K]
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (L.get r)ᴴ,
      hp', Matrix.one_mul, hV]
  have hOne : G 1 = ((L.length : ℂ) + 1) • 1 := by
    simp only [G, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    change (∑ r : Fin L.length, (K r)ᴴ * ((1 : Matrix I I ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * K r) + 1 = _
    simp only [Matrix.one_kronecker_one, Matrix.mul_one, hK, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [add_smul, one_smul]
    exact congrArg (· + 1) (Nat.cast_smul_eq_nsmul ℂ L.length (1 : Matrix I I ℂ)).symm
  have hδ : ∑ i : I, δ i = (L.length : ℂ) + 1 := by
    let e : Matrix I I ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun M => M i₀ i₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    change (∑ i : I, (e.comp G) (Matrix.single i i 1)) = _
    rw [← map_sum, Matrix.sum_single_one]
    change G 1 i₀ i₀ = _
    rw [hOne]
    simp
  have hEntries (i j : I) :
      (∑ r : Fin L.length,
        ((K r)ᴴ * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * K r) i j) =
      -1 + if i = j then δ i else 0 := by
    let H := Matrix.single i j (1 : ℂ)
    have hh := hAll H
    change G H - (G H i₀ i₀) • 1 = 0 at hh
    have hv := congrFun (congrFun (sub_eq_zero.mp hh) i) j
    have hApply : G H i j =
        (∑ r : Fin L.length, ((K r)ᴴ * (H ⊗ₖ (1 : Matrix A A ℂ)) * K r) i j) + H i j := by
      simp only [G, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.id_apply, Matrix.add_apply, Matrix.sum_apply]
      rfl
    change G H i j = ((G H i₀ i₀) • (1 : Matrix I I ℂ)) i j at hv
    rw [hApply] at hv
    have hHij : H i j = 1 := Matrix.single_apply_same i j 1
    rw [hHij] at hv
    by_cases hij : i = j
    · subst j
      simp [H, δ] at hv ⊢
      linear_combination hv
    · simp [hij] at hv ⊢
      linear_combination hv
  exact ⟨δ, hδ, hEntries⟩

/-- The physical clean inverse as a matrix on any isometric input frame
requires at least the squared dimension minus one ordinary queries. -/
theorem inversion_fixed_frame_lower [Nonempty I] (C : Circuit (I × A)) (hC : IsUnitaryCircuit C)
    (V : Matrix (I × A) I ℂ) (hV : Vᴴ * V = 1)
    (hInv : ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧
      inversionEval (U ⊗ₖ (1 : Matrix A A ℂ)) C * V = φ • (V * Uᴴ)) :
    (Fintype.card I) ^ 2 ≤ QueryCount C + 1 := by
  obtain ⟨δ, hδ, hEntries⟩ := inversion_fixed_frame_generators C hC V hV hInv
  rw [← inversion_prefix_count C]
  exact inversion_tangent_quadratic
    (fun r => (inversionPrefixes C).get r * V) δ hδ hEntries


/-- The tensor-product embedding of the input with the private work state. -/
def inversionSeed (anc : QState A) : Matrix (I × A) I ℂ :=
  fun p i => if p.1 = i then anc p.2 else 0

omit [Fintype A] [DecidableEq A] in
/-- The input embedding acts as tensoring the fixed work state. -/
theorem inversion_seed_action (anc : QState A) (v : QState I) :
    inversionSeed anc *ᵥ v = TensorState v anc := by
  funext ⟨i,a⟩
  simp [inversionSeed, Matrix.mulVec, dotProduct, TensorState, mul_comm]

omit [DecidableEq A] in
/-- With normalized auxiliary input, the tensor-product embedding is an isometry. -/
theorem inversion_seed_isometry (anc : QState A) (hAnc : Normalized anc) :
    (inversionSeed (I := I) anc)ᴴ * inversionSeed (I := I) anc = 1 := by
  have hs : (∑ a : A, (starRingEnd ℂ) (anc a) * anc a) = 1 :=
    (normalized_iff_inner_self anc).mp hAnc
  ext i j
  by_cases h : i = j
  · subst j
    simpa [inversionSeed, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite star, ite_mul, mul_ite] using hs
  · simp [inversionSeed, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, apply_ite star, ite_mul, mul_ite, h, Ne.symm h]

/-- The clean vector contract determines the matrix action on the entire input frame. -/
theorem inversion_clean_contract_matrix (C : Circuit (I × A)) (anc : QState A)
    (hInv : ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState I,
      Run (U ⊗ₖ (1 : Matrix A A ℂ)) C (TensorState v anc) = φ • TensorState (Uᴴ *ᵥ v) anc) :
    ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧
      inversionEval (U ⊗ₖ (1 : Matrix A A ℂ)) C * inversionSeed anc =
        φ • (inversionSeed anc * Uᴴ) := by
  intro U hU
  obtain ⟨φ, hφ, hRun⟩ := hInv U hU
  refine ⟨φ, hφ, ?_⟩
  ext i j
  have hh : (inversionEval (U ⊗ₖ (1 : Matrix A A ℂ)) C * inversionSeed anc) *ᵥ
      (Pi.single j 1) = (φ • (inversionSeed anc * Uᴴ)) *ᵥ (Pi.single j 1) := by
    simpa only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, inversion_seed_action,
      inversion_eval_run] using hRun (Pi.single j 1)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hh
  exact congrFun hh i

/-- Every exact fixed clean forward inverse uses at least D²−1 queries
to the ordinary unitary oracle, even with unlimited finite work space. -/
theorem fixed_forward_inverse_quadratic [Nonempty I] (C : Circuit (I × A)) (hC : IsUnitaryCircuit C)
    (anc : QState A) (hAnc : Normalized anc)
    (hInv : ∀ U ∈ Matrix.unitaryGroup I ℂ, ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState I,
      Run (U ⊗ₖ (1 : Matrix A A ℂ)) C (TensorState v anc) = φ • TensorState (Uᴴ *ᵥ v) anc) :
    (Fintype.card I) ^ 2 ≤ QueryCount C + 1 :=
  inversion_fixed_frame_lower C hC (inversionSeed anc) (inversion_seed_isometry anc hAnc)
    (inversion_clean_contract_matrix C anc hInv)

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
