/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Qatlib.Papers.DissipCTT11.MainResults.PureNets
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Two sphere nets for the orthogonal-noise matrix

A bound on the real bilinear tests on two quarter-nets controls the
operator norm of the matrix built from the physical columns in Eq. (26) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix InnerProductSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- Assemble coordinate vectors as the columns of a matrix. -/
def hkotColumnMatrix (cols : Fin D → QState (Fin D)) : Matrix (Fin D) (Fin D) ℂ :=
  fun i j => cols j i

/-- The column assembly is continuous for the matrix operator norm. -/
theorem hkot_column_matrix_continuous : Continuous (hkotColumnMatrix (D := D)) := by
  let L : (Fin D → QState (Fin D)) →ₗ[ℂ] Matrix (Fin D) (Fin D) ℂ :=
    { toFun := hkotColumnMatrix
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.continuous_of_finiteDimensional

/-- A real bilinear test is the sum of the actual tested column contributions. -/
theorem hkot_column_matrix_test (cols : Fin D → QState (Fin D)) (x y : Vec) :
    (inner ℂ x (Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) (hkotColumnMatrix cols) y)).re =
      ∑ i, (y i * inner ℂ x (WithLp.toLp 2 (cols i) : Vec)).re := by
  have hAction : Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) (hkotColumnMatrix cols) y =
      ∑ j, (y j) • (WithLp.toLp 2 (cols j) : Vec) := by
    have h := Matrix.toEuclideanCLM_toLp (hkotColumnMatrix cols) (WithLp.ofLp y)
    rw [WithLp.toLp_ofLp] at h
    rw [h]
    ext i
    simp [Matrix.mulVec, dotProduct, hkotColumnMatrix, mul_comm]
  rw [hAction, inner_sum]
  simp only [inner_smul_right, Complex.re_sum]

/-- Approximating the input and output test vectors costs at most the sum of their distances
times the operator norm. -/
theorem hkot_bilinear_test_lipschitz (A : Vec →L[ℂ] Vec) (x x' y y' : Vec)
    (hx' : ‖x'‖ = 1) (hy : ‖y‖ = 1) :
    (inner ℂ x (A y)).re ≤ (inner ℂ x' (A y')).re +
      ‖A‖ * (‖x - x'‖ + ‖y - y'‖) := by
  have heq : inner ℂ x (A y) - inner ℂ x' (A y') =
      inner ℂ (x - x') (A y) + inner ℂ x' (A (y - y')) := by
    rw [map_sub, inner_sub_left, inner_sub_right]
    abel
  have h₁ : ‖inner ℂ (x - x') (A y)‖ ≤ ‖A‖ * ‖x - x'‖ := by
    have h := A.le_opNorm y
    rw [hy, mul_one] at h
    calc
      _ ≤ ‖x - x'‖ * ‖A y‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ ‖x - x'‖ * ‖A‖ := mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := mul_comm _ _
  have h₂ : ‖inner ℂ x' (A (y - y'))‖ ≤ ‖A‖ * ‖y - y'‖ := by
    refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    rw [hx', one_mul]
    exact A.le_opNorm _
  have hRe := congrArg Complex.re heq
  simp only [Complex.sub_re, Complex.add_re] at hRe
  have hf := (Complex.re_le_norm _).trans h₁
  have hg := (Complex.re_le_norm _).trans h₂
  rw [mul_add]
  linarith only [hRe, hf, hg]

/-- Real bilinear bounds on a pair of quarter-nets control a general operator with factor two. -/
theorem hkot_norm_le_of_two_quarter_nets (A : Vec →L[ℂ] Vec) (cover : Finset Vec)
    (hunit : ∀ x ∈ cover, ‖x‖ = 1)
    (hcover : ∀ x : Vec, ‖x‖ = 1 → ∃ y ∈ cover, dist x y ≤ 1 / 4)
    (b : ℝ) (hb : 0 ≤ b) (hbound : ∀ x ∈ cover, ∀ y ∈ cover, (inner ℂ x (A y)).re ≤ b) :
    ‖A‖ ≤ 2 * b := by
  have hall : ‖A‖ ≤ b + ‖A‖ / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
    intro y x hy hx
    obtain ⟨x', hx', hdx⟩ := hcover x hx
    obtain ⟨y', hy', hdy⟩ := hcover y hy
    rw [dist_eq_norm] at hdx hdy
    have herr := hkot_bilinear_test_lipschitz A x x' y y' (hunit x' hx') hy
    have hd : ‖A‖ * (‖x - x'‖ + ‖y - y'‖) ≤ ‖A‖ / 2 := by
      have h := mul_le_mul_of_nonneg_left (add_le_add hdx hdy) (norm_nonneg A)
      linarith only [h]
    have hRe : (inner ℂ (A y) x).re = (inner ℂ x (A y)).re := by
      have h := inner_conj_symm (𝕜 := ℂ) (A y) x
      change star (inner ℂ x (A y)) = inner ℂ (A y) x at h
      rw [← h, Complex.star_def, Complex.conj_re]
    change (inner ℂ (A y) x).re ≤ _
    rw [hRe]
    linarith only [herr, hd, hbound x' hx' y' hy']
  linarith only [hall]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
