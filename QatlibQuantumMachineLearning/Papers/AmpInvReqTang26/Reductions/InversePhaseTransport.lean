/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

@[expose] public section

/-!
# Phase transport for ordinary forward inverse simulation

The [unitary reversal proof](https://arxiv.org/abs/2403.04704v1), Theorem 1,
uses special-unitary representatives. A fixed ordinary query word can run
on the original unitary without determining the representative's phase.
Its clean inverse contract then holds up to one common output phase.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open scoped Kronecker

/-- Moving the same scalar to each oracle slot multiplies the output by
its power at the actual number of slots. The initial scalar is carried
through the linear evolution as well. -/
theorem forward_word_oracle_smul {I : Type*} [Fintype I]
    (X : Matrix I I ℂ) (cs : Circuit I) (z w : ℂ) (v : QState I) :
    Run (z • X) cs (w • v) = (z ^ QueryCount cs * w) • Run X cs v := by
  induction cs generalizing w v with
  | nil => simp
  | cons step cs ih =>
    cases step with
    | gate V =>
      simpa only [Run, ApplyGate, Matrix.mulVec_smul, queryCount_gate] using
        ih w (V *ᵥ v)
    | query =>
      simpa only [Run, ApplyGate, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
        queryCount_query, pow_succ, mul_assoc, mul_comm w z] using ih (w * z) (X *ᵥ v)

/-- A phase times its conjugate has unit product. -/
private theorem inverse_phase_cancel (z : ℂ) (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- Any nonempty finite-dimensional unitary is a phase times a matrix in
the special unitary group. Only existence of the phase is needed. -/
theorem special_unitary_representative {I : Type*} [Fintype I] [DecidableEq I]
    (hI : 0 < Fintype.card I) (X : Matrix I I ℂ) (hX : X ∈ Matrix.unitaryGroup I ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ U ∈ Matrix.specialUnitaryGroup I ℂ, X = z • U := by
  have hdet : ‖X.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hX)
  have hdet0 : X.det ≠ 0 := by
    intro h
    rw [h, norm_zero] at hdet
    norm_num at hdet
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq X.det⁻¹ hI
  have huNormPow : ‖u‖ ^ Fintype.card I = 1 := by
    rw [← norm_pow, hu, norm_inv, hdet, inv_one]
  have huNorm : ‖u‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg _) hI.ne').mp huNormPow
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, norm_zero] at huNorm
    norm_num at huNorm
  refine ⟨u⁻¹, by simp [norm_inv, huNorm], u • X, ?_, ?_⟩
  · apply Matrix.mem_specialUnitaryGroup_iff.mpr
    refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
    · have hX' : Xᴴ * X = 1 := Matrix.mem_unitaryGroup_iff'.mp hX
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul, smul_mul_assoc,
        mul_smul_comm, smul_smul, inverse_phase_cancel u huNorm, one_smul, hX']
    · rw [Matrix.det_smul, hu, inv_mul_cancel₀ hdet0]
  · rw [smul_smul, inv_mul_cancel₀ hu0, one_smul]

/-- The same clean forward inverse word for special unitaries implements
the inverse of any unitary up to one scalar phase of unit modulus. Every
oracle call still invokes the original unitary, so the actual count
and the fixed word stay unchanged. -/
theorem special_unitary_inverse_transport {I A : Type*}
    [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (hI : 0 < Fintype.card I) (cs : Circuit (I × A)) (anc : QState A)
    (hInv : ∀ U ∈ Matrix.specialUnitaryGroup I ℂ, ∀ v : QState I,
      Run (U ⊗ₖ (1 : Matrix A A ℂ)) cs (TensorState v anc) = TensorState (Uᴴ *ᵥ v) anc)
    (X : Matrix I I ℂ) (hX : X ∈ Matrix.unitaryGroup I ℂ) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v : QState I,
      Run (X ⊗ₖ (1 : Matrix A A ℂ)) cs (TensorState v anc) =
        φ • TensorState (Xᴴ *ᵥ v) anc := by
  obtain ⟨z, hz, U, hU, hx⟩ := special_unitary_representative hI X hX
  refine ⟨z ^ (QueryCount cs + 1), by simp [norm_pow, hz], ?_⟩
  intro v
  have hr :=
    forward_word_oracle_smul (U ⊗ₖ (1 : Matrix A A ℂ)) cs z 1 (TensorState v anc)
  rw [one_smul, mul_one, hInv U hU v] at hr
  have hphase : z ^ (QueryCount cs + 1) * star z = z ^ QueryCount cs := by
    rw [pow_succ, mul_assoc, mul_comm z (star z), inverse_phase_cancel z hz, mul_one]
  rw [hx, Matrix.smul_kronecker, hr, Matrix.conjTranspose_smul, Matrix.smul_mulVec]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, TensorState]
  calc
    _ = (z ^ (QueryCount cs + 1) * star z) * ((Uᴴ *ᵥ v) i.1 * anc i.2) := by rw [hphase]
    _ = _ := by ring

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
