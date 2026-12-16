/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTDirectionJoint

@[expose] public section

/-!
# Fixed-vector moments of the orthogonal Haar columns

The independent columns in Eq. (26) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
may be tested after projecting a fixed vector onto their own orthogonal
subspaces. The moment bound retains the dimension of those subspaces.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure InnerProductSpace Submodule
open scoped InnerProductSpace
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.Trainability23.HaarAverages (haarUnitaryGroup haarUnitaryGroup_univ)
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec inner_euclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

local instance hkotMatrixMeasurable (m n : Type) : MeasurableSpace (Matrix m n ℂ) :=
  inferInstanceAs (MeasurableSpace (m → n → ℂ))

local instance hkotMatrixBorel (m n : Type) [Fintype m] [Fintype n] : BorelSpace (Matrix m n ℂ) :=
  inferInstanceAs (BorelSpace (m → n → ℂ))

variable {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Coord" => EuclideanSpace ℂ J

/-- Continuous tests are integrable under the Haar sphere law, as the retained vector
is the continuous image of the compact unitary group. -/
theorem hkot_haar_continuous_integrable (l : J) {f : QState J → ℝ} (hf : Continuous f) :
    Integrable f (gkktHaarVectorLaw l) := by
  have hc : Continuous (fun V : Matrix.unitaryGroup J ℂ => gkktHaarBasisVector V l) := by
    apply continuous_pi
    intro j
    exact continuous_star.comp ((continuous_apply j).comp ((continuous_apply l).comp continuous_subtype_val))
  let : IsProbabilityMeasure (haarUnitaryGroup J) := ⟨haarUnitaryGroup_univ J⟩
  rw [gkktHaarVectorLaw,
    integrable_map_measure hf.aestronglyMeasurable (gkkt_haar_basis_vector_measurable l).aemeasurable]
  exact (hf.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- An arbitrary linear test of a true complex Haar unit vector has even moments
bounded by the corresponding normalized complex-Gaussian moments. -/
theorem hkot_haar_euclidean_moment (l : J) (a : Coord) (p : ℕ) :
    (∫ z : QState J, ‖inner ℂ (WithLp.toLp 2 z : Coord) a‖ ^ (2 * p) ∂gkktHaarVectorLaw l) ≤
      (‖a‖ ^ 2 / (Fintype.card J : ℝ)) ^ p * p.factorial := by
  let : IsProbabilityMeasure (gkktHaarVectorLaw l) := ⟨gkkt_haar_vector_univ l⟩
  let : Nonempty J := ⟨l⟩
  have hd : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  by_cases ha : a = 0
  · subst a
    cases p <;> simp
  have hna := norm_pos_iff.mpr ha
  let z₀ : QState J := WithLp.ofLp ((‖a‖ : ℂ)⁻¹ • a)
  have hz₀ : Normalized z₀ := (normalized_iff_norm_toEuclidean_fromVec z₀).mpr (by
    change ‖(‖a‖ : ℂ)⁻¹ • a‖ = 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hna,
      inv_mul_cancel₀ hna.ne'])
  have ha₀ : (‖a‖ : ℂ) • (WithLp.toLp 2 z₀ : Coord) = a := by
    change (‖a‖ : ℂ) • ((‖a‖ : ℂ)⁻¹ • a) = a
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast hna.ne'), one_smul]
  have hscalar (z : QState J) :
      ‖inner ℂ (WithLp.toLp 2 z : Coord) a‖ ^ (2 * p) =
        ‖a‖ ^ (2 * p) * ‖Qatlib.Foundations.PureStateMath.Inner z z₀‖ ^ (2 * p) := by
    have h := inner_smul_right (WithLp.toLp 2 z : Coord) (WithLp.toLp 2 z₀ : Coord) (‖a‖ : ℂ)
    rw [ha₀, show inner ℂ (WithLp.toLp 2 z : Coord) (WithLp.toLp 2 z₀ : Coord) =
      Qatlib.Foundations.PureStateMath.Inner z z₀ from inner_euclidean_fromVec z z₀] at h
    rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hna.le, mul_pow]
  simp_rw [hscalar, integral_const_mul]
  rw [gkkt_haar_overlap_moment l z₀ hz₀ p]
  let d := Fintype.card J - 1
  have hdim : d + 1 = Fintype.card J := Nat.sub_add_cancel Fintype.card_pos
  have hfac : (d.factorial : ℝ) * (Fintype.card J : ℝ) ^ p ≤ (d + p).factorial := by
    have h : d.factorial * Fintype.card J ^ p ≤ (d + p).factorial := by
      rw [← hdim]
      exact Nat.factorial_mul_pow_le_factorial
    exact_mod_cast h
  have hratio : ((p.factorial : ℝ) * d.factorial / (d + p).factorial) ≤
      (p.factorial : ℝ) / (Fintype.card J : ℝ) ^ p := by
    apply (div_le_div_iff₀ (by positivity) (pow_pos hd p)).mpr
    calc
      _ = (p.factorial : ℝ) * ((d.factorial : ℝ) * (Fintype.card J : ℝ) ^ p) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
  change ‖a‖ ^ (2 * p) * ((p.factorial : ℝ) * d.factorial / (d + p).factorial) ≤ _
  calc
    _ ≤ ‖a‖ ^ (2 * p) * ((p.factorial : ℝ) / (Fintype.card J : ℝ) ^ p) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = _ := by rw [div_pow, pow_mul]; ring

/-- Pairing with an embedded coordinate vector only tests the projected ambient vector. -/
private theorem hkot_inner_after_projection {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (e : K ≃ₗᵢ[ℂ] F) (x : E) (y : F) :
    inner ℂ x (e.symm y : E) = inner ℂ (e (K.orthogonalProjectionOnto x)) y :=
  (K.inner_orthogonalProjectionOnto_eq_of_mem_right (e.symm y) x).symm.trans
    ((LinearIsometryEquiv.inner_map_eq_flip e (K.orthogonalProjectionOnto x) y).symm)

set_option maxHeartbeats 800000 in
/-- The fixed-vector scalar test of the actual orthogonal column, including its complex
coefficient in the matrix product, has even moments with the same dimension denominator. -/
theorem hkot_orthogonal_column_even_moment (l : J) (ψ : QState (Fin D))
    (e : (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (x : Vec) (hx : ‖x‖ ≤ 1) (u : ℂ) (p : ℕ) :
    (∫ z : QState J,
      ((u * inner ℂ x (WithLp.toLp 2 (hkotDirectionIn ψ e z) : Vec)).re) ^ (2 * p)
        ∂gkktHaarVectorLaw l) ≤ (‖u‖ ^ 2 / (Fintype.card J : ℝ)) ^ p * p.factorial := by
  let K : Submodule ℂ Vec := (ℂ ∙ (WithLp.toLp 2 ψ : Vec))ᗮ
  let a := e (K.orthogonalProjectionOnto x)
  have ha : ‖a‖ ≤ 1 := (e.norm_map _).le.trans ((K.norm_orthogonalProjectionOnto_apply_le x).trans hx)
  have htest (z : QState J) :
      ‖inner ℂ x (WithLp.toLp 2 (hkotDirectionIn ψ e z) : Vec)‖ =
        ‖inner ℂ (WithLp.toLp 2 z : Coord) a‖ := by
    let v : Coord := WithLp.toLp 2 z
    change ‖inner ℂ x (e.symm v : Vec)‖ = ‖inner ℂ v a‖
    have ht : inner ℂ x (e.symm v : Vec) = inner ℂ a v :=
      hkot_inner_after_projection (E := Vec) (F := Coord) K e x v
    exact (congrArg (fun u : ℂ => ‖u‖) ht).trans (norm_inner_symm (𝕜 := ℂ) a v)
  let b : Coord := u • a
  have hb : ‖b‖ ≤ ‖u‖ := by rw [norm_smul]; simpa only [mul_one] using
    mul_le_mul_of_nonneg_left ha (norm_nonneg u)
  have hpoint (z : QState J) :
      ((u * inner ℂ x (WithLp.toLp 2 (hkotDirectionIn ψ e z) : Vec)).re) ^ (2 * p) ≤
        ‖inner ℂ (WithLp.toLp 2 z : Coord) b‖ ^ (2 * p) := by
    let r := (u * inner ℂ x (WithLp.toLp 2 (hkotDirectionIn ψ e z) : Vec)).re
    change r ^ (2 * p) ≤ _
    have habs : |r| ^ (2 * p) = r ^ (2 * p) := by
      rw [← abs_pow, abs_of_nonneg (Even.pow_nonneg ⟨p, by omega⟩ r)]
    rw [← habs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, htest, show b = u • a from rfl, inner_smul_right, norm_mul]
  have hcoord : Continuous (fun z : QState J => (WithLp.toLp 2 z : Coord)) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : J => ℂ)).symm.continuous
  have hambient : Continuous (fun z : QState J => (WithLp.toLp 2 (hkotDirectionIn ψ e z) : Vec)) :=
    continuous_subtype_val.comp (e.symm.continuous.comp hcoord)
  refine (integral_mono (hkot_haar_continuous_integrable l ((Complex.continuous_re.comp
      ((continuous_const (y := u)).mul ((continuous_const (y := x)).inner hambient))).pow _))
    (hkot_haar_continuous_integrable l ((hcoord.inner (continuous_const (y := b))).norm.pow _)) hpoint).trans ?_
  refine (hkot_haar_euclidean_moment l b p).trans ?_
  gcongr

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
