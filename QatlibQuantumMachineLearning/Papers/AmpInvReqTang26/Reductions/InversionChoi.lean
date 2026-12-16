/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The Choi test for an inversion tangent

In the [Odake–Yoshida–Murao lower bound](https://arxiv.org/abs/2405.07625v1),
Appendix B, a completely positive compression of the query derivatives
must negate the data generator, up to an unknown scalar. Evaluating
its Choi matrix on the unnormalized maximally entangled vector gives
the quadratic lower bound. Here the same test is proved directly
using the sum of squared matrix traces of the compressing operators.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open scoped Kronecker

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- The matching matrix-unit entry of a compressed data operator. -/
private theorem inversion_choi_unit_entry (V : Matrix (I × A) I ℂ) (i j : I) :
    (Vᴴ * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * V) i j =
      ∑ a : A, star (V (i, a) i) * V (j, a) j := by
  have h (b : I) (a : A) :
      ((Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * V) (b, a) j =
        if b = i then V (j, a) j else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hb : b = i
    · subst b
      simp [Matrix.single_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul]
    · simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hb, Ne.symm hb]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [h, Matrix.conjTranspose_apply, mul_ite]

/-- Summing the matrix-unit entries of all the compressions is
the sum, over query and work labels, of squares of Kraus traces. -/
private theorem inversion_choi_trace_sq {n : ℕ} (V : Fin n → Matrix (I × A) I ℂ) :
    (∑ i : I, ∑ j : I, ∑ r : Fin n,
      ((V r)ᴴ * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * V r) i j) =
      ∑ r : Fin n, ∑ a : A, (‖∑ i : I, V r (i, a) i‖ ^ 2 : ℝ) := by
  simp only [inversion_choi_unit_entry]
  calc
    _ = ∑ i : I, ∑ r : Fin n, ∑ j : I, ∑ a : A,
          star (V r (i, a) i) * V r (j, a) j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ r : Fin n, ∑ i : I, ∑ j : I, ∑ a : A,
          star (V r (i, a) i) * V r (j, a) j := Finset.sum_comm
    _ = ∑ r : Fin n, ∑ i : I, ∑ a : A, ∑ j : I,
          star (V r (i, a) i) * V r (j, a) j := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ r : Fin n, ∑ a : A, ∑ i : I, ∑ j : I,
          star (V r (i, a) i) * V r (j, a) j := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _ = ∑ r : Fin n, ∑ a : A, ((‖∑ i : I, V r (i, a) i‖ ^ 2 : ℝ) : ℂ) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro a _
      rw [← Fintype.sum_mul_sum]
      let f : I → ℂ := fun i => V r (i, a) i
      change (∑ i, (starRingEnd ℂ) (f i)) * (∑ i, f i) = ((‖∑ i, f i‖ ^ 2 : ℝ) : ℂ)
      rw [← map_sum (starRingEnd ℂ)]
      change (star (∑ i, f i)) * (∑ i, f i) = ((‖∑ i, f i‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    _ = _ := by
      let f (r : Fin n) (a : A) : ℝ := ‖∑ i : I, V r (i, a) i‖ ^ 2
      change (∑ r, ∑ a, Complex.ofRealAm (f r a)) = Complex.ofRealAm (∑ r, ∑ a, f r a)
      simp only [map_sum]

/-- The compressed Choi test equals the query budget minus the
dimension obstruction. Equality makes every tested Kraus trace zero. -/
theorem inversion_tangent_trace_residual {n : ℕ}
    (V : Fin n → Matrix (I × A) I ℂ) (δ : I → ℂ)
    (hTrace : ∑ i : I, δ i = (n : ℂ) + 1)
    (hGen : ∀ i j : I, (∑ r : Fin n,
        ((V r)ᴴ * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * V r) i j) =
        -1 + if i = j then δ i else 0) :
    ((n : ℝ) + 1) - (Fintype.card I : ℝ) ^ 2 =
      ∑ r : Fin n, ∑ a : A, ‖∑ i : I, V r (i, a) i‖ ^ 2 := by
  have h := inversion_choi_trace_sq V
  simp_rw [hGen] at h
  have hSum : (∑ i : I, ∑ j : I, (-1 + if i = j then δ i else 0)) =
      (n : ℂ) + 1 - (Fintype.card I : ℂ) ^ 2 := by
    simp [Finset.sum_add_distrib, hTrace, pow_two, nsmul_eq_mul]
    ring
  rw [hSum] at h
  exact_mod_cast h

/-- The scalar trace obstruction in Odake–Yoshida–Murao (B3)–(B5).
Under the generator identity, the number of ordinary slots is at
least the square of the data dimension minus one. -/
theorem inversion_tangent_quadratic {n : ℕ}
    (V : Fin n → Matrix (I × A) I ℂ) (δ : I → ℂ)
    (hTrace : ∑ i : I, δ i = (n : ℂ) + 1)
    (hGen : ∀ i j : I, (∑ r : Fin n,
        ((V r)ᴴ * (Matrix.single i j (1 : ℂ) ⊗ₖ (1 : Matrix A A ℂ)) * V r) i j) =
        -1 + if i = j then δ i else 0) :
    (Fintype.card I) ^ 2 ≤ n + 1 := by
  have hNonneg : 0 ≤ ∑ r : Fin n, ∑ a : A, ‖∑ i : I, V r (i, a) i‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hReal := inversion_tangent_trace_residual V δ hTrace hGen
  exact_mod_cast (sub_nonneg.mp (hReal.symm ▸ hNonneg))

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
