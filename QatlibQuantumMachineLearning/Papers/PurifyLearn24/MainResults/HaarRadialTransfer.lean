/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.AmpInvReqTang26.Reductions.GKKTHaarMoments
import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.GKKTBornMoments
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Separating Haar direction and Gaussian radius

For the sphere integrals in [PurifyLearn24], Appendix C.2, a continuous
homogeneous test against a radial Gaussian separates into the true Haar
directional expectation and the corresponding radial Gaussian integral.
The rotation preserves the additive Haar reference measure.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory WithLp
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.CompressedQuery.CyclicRecord
open Qatlib.Papers.AmpInvReqTang26.Reductions
open Qatlib.Papers.Trainability23.HaarAverages
  (haarUnitaryGroup haarUnitaryGroup_univ haarUnitaryGroup_isHaarMeasure)
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

noncomputable section

local instance haarMatrixMeasurable (m n : Type*) [Fintype m] [Fintype n] :
    MeasurableSpace (Matrix m n ℂ) := inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance haarMatrixBorel (m n : Type*) [Fintype m] [Fintype n] :
    BorelSpace (Matrix m n ℂ) := inferInstanceAs (BorelSpace (m → n → ℂ))

variable {I : Type} [Fintype I] [DecidableEq I]

private noncomputable def adjointAction (V : Matrix.unitaryGroup I ℂ) :
    EuclideanSpace ℂ I ≃ₗᵢ[ℝ] EuclideanSpace ℂ I :=
  let A := matrixAction (V : Matrix I I ℂ)ᴴ (by
    have h : (V : Matrix I I ℂ) * (V : Matrix I I ℂ)ᴴ = 1 :=
      Unitary.mul_star_self_of_mem V.property
    rw [Matrix.conjTranspose_conjTranspose]
    convert h using 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij])
  ⟨A.toLinearEquiv.restrictScalars ℝ, A.norm_map⟩

private theorem adjoint_apply (V : Matrix.unitaryGroup I ℂ) (x : EuclideanSpace ℂ I) :
    WithLp.ofLp (adjointAction V x) = ApplyGate (V : Matrix I I ℂ)ᴴ (WithLp.ofLp x) := rfl

private theorem adjoint_joint :
    Continuous (fun p : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I =>
      WithLp.ofLp (adjointAction p.1 p.2)) := by
  apply continuous_pi
  intro j
  have hU (i : I) :
      Continuous (fun p : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I => (p.1 : Matrix I I ℂ) i j) :=
    (((continuous_apply j : Continuous (fun x : I → ℂ => x j)).comp
      (continuous_apply i : Continuous (fun A : I → I → ℂ => A i))).comp
      continuous_subtype_val).comp continuous_fst
  have hx (i : I) :
      Continuous (fun p : Matrix.unitaryGroup I ℂ × EuclideanSpace ℂ I => p.2 i) := by fun_prop
  simp only [adjoint_apply, ApplyGate, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  exact continuous_finsetSum _ (fun i _ => (continuous_star.comp (hU i)).mul (hx i))

private theorem adjoint_average (k : I) (z : QState I) (hz : Normalized z) (f : QState I → ℝ)
    (hf : Continuous f) :
    (∫ V : Matrix.unitaryGroup I ℂ, f (ApplyGate (V : Matrix I I ℂ)ᴴ z) ∂haarUnitaryGroup I) =
      ∫ y, f y ∂gkktHaarVectorLaw k := by
  let : (haarUnitaryGroup I).IsHaarMeasure := haarUnitaryGroup_isHaarMeasure I
  obtain ⟨U, hU, hcol⟩ := Qatlib.Concepts.CoherentSim.ResetDiscard.existsUnitaryColumn k z hz
  let U' : Matrix.unitaryGroup I ℂ := ⟨Uᴴ, by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU⟩
  have hstate : ApplyGate U (Ket k) = z := by
    funext j
    exact (applyGate_eq_mulVec_ket U k j).trans (hcol j)
  have hmove (V : Matrix.unitaryGroup I ℂ) :
      f (ApplyGate (V : Matrix I I ℂ)ᴴ z) = f (gkktHaarBasisVector (U' * V) k) := by
    congr 1
    rw [gkkt_basis_vector_eq_gate]
    change ApplyGate (V : Matrix I I ℂ)ᴴ z = ApplyGate (Uᴴ * (V : Matrix I I ℂ))ᴴ (Ket k)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, applyGate_mul, hstate]
  rw [gkktHaarVectorLaw, integral_map_of_stronglyMeasurable
    (gkkt_haar_basis_vector_measurable k) hf.stronglyMeasurable]
  simp_rw [hmove]
  exact integral_mul_left_eq_self (fun V => f (gkktHaarBasisVector V k)) U'

private theorem radial_average (k : I) (p : ℕ) (f : QState I → ℝ) (hf : Continuous f)
    (hscale : ∀ (r : ℝ), 0 ≤ r → ∀ x : QState I, f ((r : ℂ) • x) = r ^ (2 * p) * f x)
    (x : EuclideanSpace ℂ I) :
    (∫ V : Matrix.unitaryGroup I ℂ, f (WithLp.ofLp (adjointAction V x)) ∂haarUnitaryGroup I) =
      ‖x‖ ^ (2 * p) * ∫ y, f y ∂gkktHaarVectorLaw k := by
  let : IsProbabilityMeasure (haarUnitaryGroup I) := ⟨haarUnitaryGroup_univ I⟩
  let : IsProbabilityMeasure (gkktHaarVectorLaw k) := ⟨gkkt_haar_vector_univ k⟩
  by_cases hx : x = 0
  · subst x
    have hz (r : ℝ) (hr : 0 ≤ r) : f 0 = r ^ (2 * p) * f 0 := by
      simpa only [smul_zero] using hscale r hr 0
    by_cases hp : p = 0
    · subst p
      have hconst (y : QState I) : f y = f 0 := by
        simpa using (hscale 0 (by norm_num) y).symm
      simp only [hconst, Nat.mul_zero, pow_zero, one_mul, integral_const, probReal_univ, one_smul]
    · have hp' : 2 * p ≠ 0 := by omega
      have hzero : f 0 = 0 := by simpa only [zero_pow hp', zero_mul] using hz 0 (by norm_num)
      simp [hzero, zero_pow hp']
  have hnorm := norm_pos_iff.mpr hx
  let y : EuclideanSpace ℂ I := ((‖x‖ : ℂ)⁻¹) • x
  have hy : ‖y‖ = 1 := by
    dsimp [y]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm,
      inv_mul_cancel₀ hnorm.ne']
  have hscaled : ((‖x‖ : ℂ)) • y = x := by
    have h : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hnorm.ne'
    simp [y, smul_smul, mul_inv_cancel₀ h]
  have hy' : Normalized (WithLp.ofLp y) := by
    change (∑ i, ‖y i‖ ^ 2) = 1
    rw [← EuclideanSpace.norm_sq_eq, hy, one_pow]
  have heq (V : Matrix.unitaryGroup I ℂ) :
      f (WithLp.ofLp (adjointAction V x)) =
        ‖x‖ ^ (2 * p) * f (ApplyGate (V : Matrix I I ℂ)ᴴ (WithLp.ofLp y)) := by
    rw [adjoint_apply]
    have hgate : ApplyGate (V : Matrix I I ℂ)ᴴ (WithLp.ofLp x) =
        (‖x‖ : ℂ) • ApplyGate (V : Matrix I I ℂ)ᴴ (WithLp.ofLp y) := by
      calc
        _ = ApplyGate (V : Matrix I I ℂ)ᴴ (WithLp.ofLp ((‖x‖ : ℂ) • y)) := by rw [hscaled]
        _ = _ := by simp [ApplyGate, Matrix.mulVec_smul]
    rw [hgate, hscale ‖x‖ hnorm.le]
  simp_rw [heq, integral_const_mul, adjoint_average k _ hy' f hf]

/-- A homogeneous continuous test integrated against the Euclidean Gaussian
is the actual Haar-sphere mean times its radial moment. -/
theorem haar_radial_transfer (k : I) (p : ℕ) (f : QState I → ℝ) (hf : Continuous f)
    (hscale : ∀ (r : ℝ), 0 ≤ r → ∀ x : QState I, f ((r : ℂ) • x) = r ^ (2 * p) * f x)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x : EuclideanSpace ℂ I, |f (WithLp.ofLp x)| ≤ C * ‖x‖ ^ (2 * p)) :
    (∫ x : EuclideanSpace ℂ I, f (WithLp.ofLp x) * Real.exp (-(‖x‖ ^ 2))) =
      (∫ y, f y ∂gkktHaarVectorLaw k) *
        ∫ x : EuclideanSpace ℂ I, ‖x‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2)) := by
  let : Nonempty I := ⟨k⟩
  let μ := haarUnitaryGroup I
  let : IsProbabilityMeasure μ := ⟨haarUnitaryGroup_univ I⟩
  let φ (V : Matrix.unitaryGroup I ℂ) (x : EuclideanSpace ℂ I) :=
    f (WithLp.ofLp (adjointAction V x)) * Real.exp (-(‖x‖ ^ 2))
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ I) = 2 * (Fintype.card I - 1 + 1) := by
    rw [finrank_real_of_complex, finrank_euclideanSpace, Nat.sub_add_cancel Fintype.card_pos]
  have hvol := gkkt_radial_gaussian_integrable (volume : Measure (EuclideanSpace ℂ I))
    (Fintype.card I - 1) p hdim
  have hc : Continuous (Function.uncurry φ) :=
    (hf.comp adjoint_joint).mul (by fun_prop)
  have hi : Integrable (Function.uncurry φ) (μ.prod (volume : Measure (EuclideanSpace ℂ I))) := by
    apply ((hvol.const_mul C).comp_snd μ).mono hc.aestronglyMeasurable
    refine Filter.Eventually.of_forall fun vx => ?_
    change |φ vx.1 vx.2| ≤ |C * (‖vx.2‖ ^ (2 * p) * Real.exp (-(‖vx.2‖ ^ 2)))|
    dsimp only [φ]
    have hnon : 0 ≤ C * (‖vx.2‖ ^ (2 * p) * Real.exp (-(‖vx.2‖ ^ 2))) :=
      mul_nonneg hC (by positivity)
    rw [abs_of_nonneg hnon, abs_mul, abs_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      ← (adjointAction vx.1).norm_map vx.2]
    exact mul_le_mul_of_nonneg_right (hbound (adjointAction vx.1 vx.2)) (Real.exp_pos _).le
  have hfirst (V : Matrix.unitaryGroup I ℂ) :
      (∫ x : EuclideanSpace ℂ I, φ V x) =
        ∫ x : EuclideanSpace ℂ I, f (WithLp.ofLp x) * Real.exp (-(‖x‖ ^ 2)) := by
    let A := adjointAction V
    let g (x : EuclideanSpace ℂ I) := f (WithLp.ofLp x) * Real.exp (-(‖x‖ ^ 2))
    have hcomp (x : EuclideanSpace ℂ I) : φ V x = g (A x) := by
      change _ = f (WithLp.ofLp (A x)) * Real.exp (-(‖A x‖ ^ 2))
      rw [A.norm_map]
    simp_rw [hcomp]
    exact A.measurePreserving.integral_comp A.toMeasurableEquiv.measurableEmbedding g
  have hsecond (x : EuclideanSpace ℂ I) : (∫ V, φ V x ∂μ) =
      (∫ y, f y ∂gkktHaarVectorLaw k) * (‖x‖ ^ (2 * p) * Real.exp (-(‖x‖ ^ 2))) := by
    simp only [φ, integral_mul_const, μ, radial_average k p f hf hscale x]
    ring
  calc
    _ = ∫ V, (∫ x : EuclideanSpace ℂ I, φ V x) ∂μ := by
      simp only [hfirst, integral_const, probReal_univ, one_smul]
    _ = ∫ x : EuclideanSpace ℂ I, (∫ V, φ V x ∂μ) := integral_integral_swap hi
    _ = _ := by simp_rw [hsecond, integral_const_mul]

end

end Qatlib.Papers.PurifyLearn24.MainResults
