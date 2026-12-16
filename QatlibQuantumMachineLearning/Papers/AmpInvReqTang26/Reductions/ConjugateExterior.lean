/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QuantumInfo.ForMathlib.Matrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

/-!
# The antisymmetric tensor implementing the conjugate representation

[Miyazaki, Soeda, and Murao](https://arxiv.org/abs/1706.03481v5),
Equations (3), (7), and (9), use the top antisymmetric tensor to
implement the conjugate of an unknown special unitary. Here the tensor
has determinant coefficients, and its action on the original data
and the remaining qudits is proved using determinant multilinearity.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix

/-- The Levi-Civita tensor coefficient of the ordered tuple of basis labels. -/
def conjugateAlternating {d : ℕ} (r : Fin d → Fin d) : ℂ :=
  ((1 : Matrix (Fin d) (Fin d) ℂ).submatrix r id).det

/-- The normalized antisymmetric embedding of one data qudit into `d-1`
qudits. The parameter `n` is `d-2`. -/
def conjugateEmbedding (n : ℕ) :
    Matrix (Fin (n + 1) → Fin (n + 2)) (Fin (n + 2)) ℂ :=
  fun w j => (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹ *
    conjugateAlternating (Fin.cons j w)

/-- Applying the same matrix to every coordinate multiplies the
top antisymmetric tensor by its determinant. -/
theorem conjugate_alternating_covariance {d : ℕ}
    (U : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → Fin d) :
    (∑ w : Fin d → Fin d, (∏ i, U (r i) (w i)) * conjugateAlternating w) =
      U.det * conjugateAlternating r := by
  let idMat : Matrix (Fin d) (Fin d) ℂ := 1
  let rows : Fin d → Fin d → (Fin d → ℂ) := fun i j => U (r i) j • idMat j
  have hrows : (fun i => ∑ j : Fin d, rows i j) = U.submatrix r id := by
    funext i k
    simp [rows, idMat, Matrix.one_apply, mul_ite]
  have hlin := (Matrix.detRowAlternating (n := Fin d) (R := ℂ)).toMultilinearMap.map_sum rows
  rw [hrows] at hlin
  have hExp : (U.submatrix r id).det =
      ∑ w : Fin d → Fin d, (∏ i, U (r i) (w i)) * conjugateAlternating w := by
    refine hlin.trans ?_
    apply Finset.sum_congr rfl
    intro w _
    exact (Matrix.detRowAlternating (n := Fin d) (R := ℂ)).toMultilinearMap.map_smul_univ
      (fun i => U (r i) (w i)) (fun i => idMat (w i))
  have hfactor : U.submatrix r id = (idMat.submatrix r id) * U := by
    ext i j
    simp [idMat, Matrix.mul_apply, Matrix.one_apply, ite_mul]
  rw [← hExp, hfactor, Matrix.det_mul]
  exact mul_comm _ _

/-- Contracting the first index of the top tensor gives the intertwining
formula before imposing determinant one. -/
theorem conjugate_embedding_contract (n : ℕ) (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) :
    Matrix.piProd (fun _ : Fin (n + 1) => U) * conjugateEmbedding n * Uᵀ =
      U.det • conjugateEmbedding n := by
  ext w j
  let c : ℂ := (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹
  have hsum := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 2) => Fin (n + 2)))
    (fun p : Fin (n + 2) × (Fin (n + 1) → Fin (n + 2)) =>
      (∏ i, U (w i) (p.2 i)) * (c * conjugateAlternating (Fin.cons p.1 p.2)) * U j p.1)
    (fun r : Fin (n + 2) → Fin (n + 2) => c *
      ((∏ i, U ((Fin.cons (α := fun _ : Fin (n + 2) => Fin (n + 2)) j w) i) (r i)) * conjugateAlternating r)) (by
        intro p
        change (∏ i, U (w i) (p.2 i)) * (c * conjugateAlternating (Fin.cons p.1 p.2)) * U j p.1 =
          c * ((∏ i, U ((Fin.cons (α := fun _ : Fin (n + 2) => Fin (n + 2)) j w) i) ((Fin.cons (α := fun _ : Fin (n + 2) => Fin (n + 2)) p.1 p.2) i)) *
            conjugateAlternating (Fin.cons p.1 p.2))
        have hprod : (∏ i : Fin (n + 2),
            U ((Fin.cons (α := fun _ : Fin (n + 2) => Fin (n + 2)) j w) i)
              ((Fin.cons (α := fun _ : Fin (n + 2) => Fin (n + 2)) p.1 p.2) i)) =
            U j p.1 * ∏ i : Fin (n + 1), U (w i) (p.2 i) :=
          Fin.prod_univ_succ (fun i =>
            U ((Fin.cons (α := fun _ : Fin (n + 2) => Fin (n + 2)) j w) i)
              ((Fin.cons (α := fun _ : Fin (n + 2) => Fin (n + 2)) p.1 p.2) i))
        rw [hprod]
        ring)
  change (∑ j', (∑ x : Fin (n + 1) → Fin (n + 2), (∏ i, U (w i) (x i)) *
      (c * conjugateAlternating (Fin.cons j' x))) * U j j') =
      U.det * (c * conjugateAlternating (Fin.cons j w))
  simp_rw [Finset.sum_mul]
  have hpair := (Fintype.sum_prod_type (fun p : Fin (n + 2) × (Fin (n + 1) → Fin (n + 2)) =>
    (∏ i, U (w i) (p.2 i)) * (c * conjugateAlternating (Fin.cons p.1 p.2)) * U j p.1)).symm
  refine hpair.trans (hsum.trans ?_)
  rw [← Finset.mul_sum, conjugate_alternating_covariance U (Fin.cons j w)]
  ring

/-- The tensor action on the remaining qudits intertwines the
entrywise conjugate of every special unitary on the original data. -/
theorem conjugate_embedding_intertwines (n : ℕ) (U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin (n + 2)) ℂ) :
    Matrix.piProd (fun _ : Fin (n + 1) => U) * conjugateEmbedding n =
      conjugateEmbedding n * U.map star := by
  obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
  have hInv : Uᵀ * U.map star = 1 := by
    have hc : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    have ht := congrArg Matrix.transpose hc
    simpa only [Matrix.transpose_mul, Matrix.transpose_one,
      show Uᴴᵀ = U.map star from rfl] using ht
  have ht := conjugate_embedding_contract n U
  rw [hdet, one_smul] at ht
  have hh := congrArg (fun M => M * U.map star) ht
  simpa only [Matrix.mul_assoc, hInv, Matrix.mul_one] using hh


/-- A repeated basis label makes the antisymmetric coefficient zero. -/
private theorem conjugate_alt_zero {d : ℕ} (r : Fin d → Fin d)
    (hr : ¬ Function.Injective r) : conjugateAlternating r = 0 := by
  classical
  have h : ∃ i j, i ≠ j ∧ r i = r j := by
    by_contra hn
    apply hr
    intro i j hj
    by_contra hij
    exact hn ⟨i, j, hij, hj⟩
  obtain ⟨i, j, hij, he⟩ := h
  unfold conjugateAlternating
  apply Matrix.det_zero_of_row_eq hij
  change (1 : Matrix (Fin d) (Fin d) ℂ) (r i) = (1 : Matrix (Fin d) (Fin d) ℂ) (r j)
  exact congrArg (fun a => (1 : Matrix (Fin d) (Fin d) ℂ) a) he

/-- On a tuple of distinct labels, the squared coefficient is one. -/
private theorem conjugate_alt_square {d : ℕ} (r : Fin d → Fin d)
    (hr : Function.Injective r) : star (conjugateAlternating r) * conjugateAlternating r = 1 := by
  let e := Equiv.ofBijective r ⟨hr, Finite.injective_iff_surjective.mp hr⟩
  change star (((1 : Matrix (Fin d) (Fin d) ℂ).submatrix e id).det) *
    ((1 : Matrix (Fin d) (Fin d) ℂ).submatrix e id).det = 1
  rw [Matrix.det_permute, Matrix.det_one, mul_one]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]

/-- Two different leading labels cannot both complete an injective tuple
with the same tail. -/
private theorem conjugate_tail_unique {n : ℕ} {i j : Fin (n + 2)}
    {w : Fin (n + 1) → Fin (n + 2)} (hij : i ≠ j)
    (hi : Function.Injective (Fin.cons i w)) :
    ¬ Function.Injective (Fin.cons j w) := by
  intro hj
  obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp hi j
  refine Fin.cases ?_ (fun k => ?_) k hk
  · simpa using hij
  · intro hw
    have h := hj (a₁ := 0) (a₂ := k.succ) (by simpa using hw.symm)
    exact Fin.succ_ne_zero k h.symm

/-- Decomposing a permutation by the image of its first position
counts the ordered tails for one fixed leading label. -/
private theorem conjugate_tail_count {n : ℕ} (i : Fin (n + 2)) :
    Fintype.card { w : Fin (n + 1) → Fin (n + 2) // Function.Injective (Fin.cons i w) } =
      (n + 1).factorial := by
  classical
  let e : Equiv.Perm (Fin (n + 2)) ≃ Fin (n + 2) × Equiv.Perm (Fin (n + 1)) :=
    Equiv.Perm.decomposeFin
  have hhead (σ : Equiv.Perm (Fin (n + 1))) : e.symm (i, σ) 0 = i :=
    Equiv.Perm.decomposeFin_symm_apply_zero i σ
  let tail (σ : Equiv.Perm (Fin (n + 1))) : Fin (n + 1) → Fin (n + 2) :=
    fun k => e.symm (i, σ) k.succ
  have hcons (σ : Equiv.Perm (Fin (n + 1))) :
      Fin.cons i (tail σ) = ⇑(e.symm (i, σ)) := by
    funext k
    exact Fin.cases ((hhead σ).symm) (fun _ => rfl) k
  let f (σ : Equiv.Perm (Fin (n + 1))) :
      { w : Fin (n + 1) → Fin (n + 2) // Function.Injective (Fin.cons i w) } :=
    ⟨tail σ, by rw [hcons]; exact (e.symm (i, σ)).injective⟩
  have hinj : Function.Injective f := by
    intro σ τ h
    have ht : tail σ = tail τ := congrArg Subtype.val h
    have hh : ⇑(e.symm (i, σ)) = ⇑(e.symm (i, τ)) := by rw [← hcons, ht, hcons]
    exact congrArg Prod.snd (e.symm.injective (Equiv.ext (congrFun hh)))
  have hsurj : Function.Surjective f := by
    intro w
    let σ : Equiv.Perm (Fin (n + 2)) := Equiv.ofBijective (Fin.cons i w.1)
      ⟨w.2, Finite.injective_iff_surjective.mp w.2⟩
    let p := e σ
    have hp : e.symm p = σ := e.symm_apply_apply _
    have hzero : p.1 = i := by
      rw [← Equiv.Perm.decomposeFin_symm_apply_zero p.1 p.2]
      change e.symm p 0 = i
      rw [hp]
      rfl
    refine ⟨p.2, Subtype.ext ?_⟩
    funext k
    change e.symm (i, p.2) k.succ = w.1 k
    have hpair : (i, p.2) = p := Prod.ext hzero.symm rfl
    rw [hpair, hp]
    rfl
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Fintype.card_perm,
    Fintype.card_fin]

/-- The normalized alternating embedding has orthonormal columns. -/
theorem conjugate_embedding_isometry (n : ℕ) :
    (conjugateEmbedding n)ᴴ * conjugateEmbedding n = 1 := by
  classical
  let c : ℂ := (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹
  have hc : star c * c = ((n + 1).factorial : ℂ)⁻¹ := by
    have hs : (Real.sqrt ((n + 1).factorial : ℝ) : ℂ) ^ 2 = (n + 1).factorial := by
      exact_mod_cast (Real.sq_sqrt (show 0 ≤ ((n + 1).factorial : ℝ) by positivity))
    have hcReal : star c = c := by
      dsimp only [c]
      rw [star_inv₀]
      exact congrArg Inv.inv (Complex.conj_ofReal _)
    rw [hcReal]
    change (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹ *
      (Real.sqrt ((n + 1).factorial : ℝ) : ℂ)⁻¹ = _
    rw [← _root_.mul_inv_rev, ← pow_two, hs]
  ext i j
  change (∑ w : Fin (n + 1) → Fin (n + 2), star (c * conjugateAlternating (Fin.cons i w)) *
      (c * conjugateAlternating (Fin.cons j w))) = _
  trans (star c * c) * ∑ w : Fin (n + 1) → Fin (n + 2),
      star (conjugateAlternating (Fin.cons i w)) * conjugateAlternating (Fin.cons j w)
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [star_mul]
    ring
  rw [Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, hc]
    have hTerms :
        (∑ w : Fin (n + 1) → Fin (n + 2),
          star (conjugateAlternating (Fin.cons i w)) * conjugateAlternating (Fin.cons i w)) =
        (n + 1).factorial := by
      calc
        _ = ∑ w : Fin (n + 1) → Fin (n + 2),
            if Function.Injective (Fin.cons i w) then (1 : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro w _
          by_cases h : Function.Injective (Fin.cons i w)
          · rw [ite_eq_left h, conjugate_alt_square _ h]
          · rw [ite_eq_right h, conjugate_alt_zero _ h, mul_zero]
        _ = _ := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_one, ← Fintype.card_subtype,
            conjugate_tail_count i]
    rw [hTerms, inv_mul_cancel₀]
    exact_mod_cast (Nat.factorial_ne_zero (n + 1))
  · rw [ite_eq_right hij]
    have hTerms :
        (∑ w : Fin (n + 1) → Fin (n + 2),
          star (conjugateAlternating (Fin.cons i w)) * conjugateAlternating (Fin.cons j w)) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      by_cases h : Function.Injective (Fin.cons i w)
      · rw [conjugate_alt_zero _ (conjugate_tail_unique hij h), mul_zero]
      · rw [conjugate_alt_zero _ h, star_zero, zero_mul]
    rw [hTerms, mul_zero]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
