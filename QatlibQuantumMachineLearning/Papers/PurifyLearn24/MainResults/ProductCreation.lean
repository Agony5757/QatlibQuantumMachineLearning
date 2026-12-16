/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.ManyBody.Particles.BosonFock.BosonOperators.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The occupation-space norm of a product of linear forms

The product-moment lower estimate in [PurifyLearn24], Eq. (C20) can
be studied in the occupation basis. Applying a linear creation
operator increases the squared norm by at least the squared norm of
its coefficient vector. The proof uses the graded commutator and
keeps the vacuum case explicit.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.BosonFock.BosonOperators
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

/-- Creation in the mode given by the listed complex coefficients. -/
noncomputable def modeCreate (m n : ℕ) (u : Fin m → ℂ) :
    Matrix (Occupation m (n + 1)) (Occupation m n) ℂ := ∑ i, u i • create m n i

private theorem mode_adjoint (m n : ℕ) (u : Fin m → ℂ) :
    (modeCreate m n u)ᴴ = ∑ i, star (u i) • annihilate m n i := by
  simp only [modeCreate, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, annihilate]

private theorem mode_scale_mul {I J K A B : Type} [Fintype J] [Fintype A] [Fintype B]
    (c : A → ℂ) (d : B → ℂ) (F : A → Matrix I J ℂ) (G : B → Matrix J K ℂ) :
    (∑ i, c i • F i) * (∑ j, d j • G j) =
      ∑ i, ∑ j, (c i * d j) • (F i * G j) := by
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_sum, Matrix.mul_smul, smul_smul]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (d j) (c i)])

private theorem mode_delta_sum {I A : Type} [DecidableEq I] [Fintype A] [DecidableEq A]
    (u : A → ℂ) :
    (∑ i, ∑ j, (star (u i) * u j) • ((if i = j then (1 : ℂ) else 0) • (1 : Matrix I I ℂ))) =
      ((∑ i, star (u i) * u i) : ℂ) • (1 : Matrix I I ℂ) := by
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Ne.symm hj]

private theorem mode_create_zero (m : ℕ) (u : Fin m → ℂ) :
    (modeCreate m 0 u)ᴴ * modeCreate m 0 u =
      ((∑ i, star (u i) * u i) : ℂ) • (1 : Matrix (Occupation m 0) (Occupation m 0) ℂ) := by
  rw [mode_adjoint m 0 u]
  conv_lhs => rw [modeCreate, mode_scale_mul]
  simp_rw [graded_creation_annihilation.2.2.2.1]
  exact mode_delta_sum u

private theorem mode_create_succ (m n : ℕ) (u : Fin m → ℂ) :
    (modeCreate m (n + 1) u)ᴴ * modeCreate m (n + 1) u =
      modeCreate m n u * (modeCreate m n u)ᴴ +
      ((∑ i, star (u i) * u i) : ℂ) • (1 : Matrix (Occupation m (n + 1)) (Occupation m (n + 1)) ℂ) := by
  have hc (i j : Fin m) : annihilate m (n + 1) i * create m (n + 1) j =
      create m n j * annihilate m n i + (if i = j then (1 : ℂ) else 0) • 1 := by
    have h := graded_creation_annihilation.2.2.2.2.1 m n i j
    exact ((sub_eq_iff_eq_add).mp h).trans (add_comm _ _)
  rw [mode_adjoint m (n + 1) u, mode_adjoint m n u]
  simp only [modeCreate, mode_scale_mul, hc, smul_add, Finset.sum_add_distrib, mode_delta_sum]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_comm (star (_ : ℂ))]

private theorem diagonal_sum_re {I : Type} [Fintype I] (u : I → ℂ) :
    (∑ i, star (u i) * u i).re = ∑ i, ‖u i‖ ^ 2 := by
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem diagonal_sum_im {I : Type} [Fintype I] (u : I → ℂ) :
    (∑ i, star (u i) * u i).im = 0 := by
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_im]

private theorem mode_gram_sq {I J : Type} [Fintype I] [Fintype J]
    (F : Matrix I J ℂ) (u : J → ℂ) :
    (star u ⬝ᵥ ((Fᴴ * F) *ᵥ u)).re = ∑ i, ‖(F *ᵥ u) i‖ ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  exact diagonal_sum_re (F *ᵥ u)

private theorem mode_scalar_sq {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (w : I → ℂ) (u : J → ℂ) :
    (star u ⬝ᵥ ((((∑ i, star (w i) * w i) : ℂ) • (1 : Matrix J J ℂ)) *ᵥ u)).re =
      (∑ i, ‖w i‖ ^ 2) * ∑ j, ‖u j‖ ^ 2 := by
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
  change ((∑ i, star (w i) * w i).re * (∑ j, star (u j) * u j).re -
    (∑ i, star (w i) * w i).im * (∑ j, star (u j) * u j).im) = _
  rw [diagonal_sum_re, diagonal_sum_re, diagonal_sum_im, zero_mul, sub_zero]

/-- One creation factor preserves at least the product of the coefficient
and input squared norms, in every occupation sector. -/
theorem mode_create_lower (m n : ℕ) (u : Fin m → ℂ) (v : Occupation m n → ℂ) :
    (∑ i, ‖u i‖ ^ 2) * (∑ j, ‖v j‖ ^ 2) ≤ ∑ s, ‖(modeCreate m n u *ᵥ v) s‖ ^ 2 := by
  rw [← mode_gram_sq]
  cases n with
  | zero =>
    rw [mode_create_zero, mode_scalar_sq]
  | succ n =>
    let F := (modeCreate m n u)ᴴ
    have hg : modeCreate m n u * (modeCreate m n u)ᴴ = Fᴴ * F := by
      dsimp only [F]
      rw [Matrix.conjTranspose_conjTranspose]
    rw [mode_create_succ, hg, Matrix.add_mulVec, dotProduct_add, Complex.add_re, mode_scalar_sq, mode_gram_sq]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Multiply a finite list of linear forms starting from the unit vacuum,
represented by the resulting occupation-basis coefficients. -/
noncomputable def productCreation (m : ℕ) : (n : ℕ) → (Fin n → Fin m → ℂ) → Occupation m n → ℂ
  | 0, _ => Pi.single (vacuum m) 1
  | n + 1, u => modeCreate m n (u (Fin.last n)) *ᵥ productCreation m n (fun i => u i.castSucc)

/-- The squared norm of the occupation amplitudes for a product of linear
forms is at least the product of their squared coefficient norms. -/
theorem prod_mode_lower (m n : ℕ) (u : Fin n → Fin m → ℂ) :
    (∏ j, ∑ i, ‖u j i‖ ^ 2) ≤ ∑ s, ‖productCreation m n u s‖ ^ 2 := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, productCreation]
    rw [Fintype.sum_eq_single (vacuum m)]
    · simp
    · intro s hs
      simp [Pi.single_eq_of_ne hs]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    exact (mul_le_mul_of_nonneg_right (ih fun i => u i.castSucc) (by positivity)).trans_eq
      (mul_comm _ _) |>.trans (mode_create_lower m n _ _)

end Qatlib.Papers.PurifyLearn24.MainResults
