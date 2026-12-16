/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.ProductCreation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Polynomial evaluation in the occupation basis

For the product of overlaps in [PurifyLearn24], Eq. (C20), normalized
occupation monomials carry a factorial square-root denominator. Under
this evaluation, creation in a mode is ordinary coordinate multiplication.
Products of the actual overlap polynomials therefore use the same
occupation coefficients as the proved norm estimate.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Concepts.BosonFock.BosonOperators
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

private def occRaise {m n : ℕ} (s : Occupation m n) (i : Fin m) : Occupation m (n + 1) :=
  ⟨fun j => ⟨(s.val j : ℕ) + if j = i then 1 else 0, by
    have h := Finset.single_le_sum (f := fun k : Fin m => (s.val k : ℕ))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    rw [s.property] at h
    split_ifs <;> omega⟩, by
    simp only [Finset.sum_add_distrib, s.property, Fintype.sum_ite_eq']⟩

private theorem occ_raise_spec {m n : ℕ} (s : Occupation m n) (i j : Fin m) :
    ((occRaise s i).val j : ℕ) = (s.val j : ℕ) + if j = i then 1 else 0 := rfl

private theorem create_raise {m n : ℕ} (i : Fin m) (t : Occupation m (n + 1)) (s : Occupation m n) :
    create m n i t s = if t = occRaise s i then (Real.sqrt ((s.val i : ℕ) + 1) : ℂ) else 0 := by
  unfold create
  have he : (∀ j, (t.val j : ℕ) = (s.val j : ℕ) + if j = i then 1 else 0) ↔ t = occRaise s i := by
    constructor
    · intro h
      exact Subtype.ext (funext fun j => Fin.ext ((h j).trans (occ_raise_spec s i j).symm))
    · intro h j
      rw [h, occ_raise_spec]
  simp only [he]

/-- The normalized monomial for an occupation vector, using the product
of its individual factorial square roots as normalization. -/
noncomputable def occMonomial {m n : ℕ} (s : Occupation m n) (z : Fin m → ℂ) : ℂ :=
  ∏ i, z i ^ (s.val i : ℕ) / (Real.sqrt ((s.val i : ℕ).factorial : ℝ) : ℂ)

private theorem mono_step (u : ℂ) (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1) : ℂ) *
      (u ^ (k + 1) / (Real.sqrt ((k + 1).factorial : ℝ) : ℂ)) =
    u * (u ^ k / (Real.sqrt (k.factorial : ℝ) : ℂ)) := by
  have hroot : (Real.sqrt ((k : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.2 (by positivity)))
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.sqrt_mul (by positivity), Complex.ofReal_mul]
  rw [pow_succ]
  field_simp [hroot]

private theorem occ_mono_raise {m n : ℕ} (s : Occupation m n) (i : Fin m) (z : Fin m → ℂ) :
    (Real.sqrt ((s.val i : ℕ) + 1) : ℂ) * occMonomial (occRaise s i) z = z i * occMonomial s z := by
  let f := fun j => z j ^ (s.val j : ℕ) / (Real.sqrt ((s.val j : ℕ).factorial : ℝ) : ℂ)
  let g := fun j => z j ^ ((occRaise s i).val j : ℕ) /
    (Real.sqrt (((occRaise s i).val j : ℕ).factorial : ℝ) : ℂ)
  have hm : (Real.sqrt ((s.val i : ℕ) + 1) : ℂ) * g i = z i * f i := by
    dsimp only [f, g]
    rw [occ_raise_spec, ite_eq_left rfl]
    exact mono_step _ _
  have ho : (∏ j ∈ Finset.univ.erase i, g j) = ∏ j ∈ Finset.univ.erase i, f j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp only [g, f, occ_raise_spec, ite_eq_right (Finset.ne_of_mem_erase hj), add_zero]
  change (Real.sqrt ((s.val i : ℕ) + 1) : ℂ) * (∏ j, g j) = z i * (∏ j, f j)
  have hg := Finset.prod_erase_mul Finset.univ g (Finset.mem_univ i)
  have hf := Finset.prod_erase_mul Finset.univ f (Finset.mem_univ i)
  rw [← hg, ← hf, ho]
  calc
    _ = (∏ j ∈ Finset.univ.erase i, f j) * ((Real.sqrt ((s.val i : ℕ) + 1) : ℂ) * g i) := by ring
    _ = _ := by rw [hm]; ring

/-- Evaluate a finite occupation vector as its polynomial at a given input. -/
noncomputable def occEvaluate {m n : ℕ} (z : Fin m → ℂ) : (Occupation m n → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ s, v s * occMonomial s z
  map_add' v w := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply]

private theorem occ_eval_create {m n : ℕ} (z : Fin m → ℂ) (i : Fin m) (v : Occupation m n → ℂ) :
    occEvaluate z (create m n i *ᵥ v) = z i * occEvaluate z v := by
  change (∑ t, (create m n i *ᵥ v) t * occMonomial t z) = z i * ∑ s, v s * occMonomial s z
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_eq_single (occRaise s i)]
  · rw [create_raise, ite_eq_left rfl, mul_comm _ (v s), mul_assoc, occ_mono_raise]
    rw [mul_left_comm]
  · intro t ht
    rw [create_raise, ite_eq_right ht, zero_mul, zero_mul]

/-- The creation matrix in an arbitrary mode multiplies the polynomial
by the corresponding linear form in the original coordinates. -/
theorem occ_eval_mode {m n : ℕ} (z : Fin m → ℂ) (u : Fin m → ℂ) (v : Occupation m n → ℂ) :
    occEvaluate z (modeCreate m n u *ᵥ v) = (∑ i, u i * z i) * occEvaluate z v := by
  simp only [modeCreate, Matrix.sum_mulVec, Matrix.smul_mulVec, map_sum, map_smul,
    smul_eq_mul, occ_eval_create, Finset.sum_mul, mul_assoc]

/-- Evaluation of the actual occupation amplitudes gives the product
of all linear forms, including the unit value for the vacant list. -/
theorem product_eval (m n : ℕ) (u : Fin n → Fin m → ℂ) (z : Fin m → ℂ) :
    occEvaluate z (productCreation m n u) = ∏ j, ∑ i, u j i * z i := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, productCreation]
    change (∑ s, (Pi.single (vacuum m) 1 : Occupation m 0 → ℂ) s * occMonomial s z) = 1
    rw [Fintype.sum_eq_single (vacuum m)]
    · rw [Pi.single_eq_same]
      simp [vacuum, occMonomial]
    · intro s hs
      simp [Pi.single_eq_of_ne hs]
  | succ n ih =>
    rw [productCreation, occ_eval_mode, ih, Fin.prod_univ_castSucc, mul_comm]

end Qatlib.Papers.PurifyLearn24.MainResults
