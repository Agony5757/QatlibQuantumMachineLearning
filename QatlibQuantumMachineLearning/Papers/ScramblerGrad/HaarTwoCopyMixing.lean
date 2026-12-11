module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarTwoCopySymmetry
public import Mathlib.Tactic.Module

/-! A unitary with two nonzero entries in a chosen row. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open scoped Matrix Kronecker

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- A unitary can mix any two distinct coordinates. A linear combination of
the identity and the transposition has nonzero entries in both positions. -/
theorem exists_mixing_unitary (a b : N) (hab : a ≠ b) :
    ∃ u : Matrix.unitaryGroup N ℂ, (u : Matrix N N ℂ) a a * (u : Matrix N N ℂ) a b ≠ 0 := by
  let σ : Equiv.Perm N := Equiv.swap a b
  let S : Matrix N N ℂ := σ.permMatrix ℂ
  let c : ℂ := 3 / 5
  let t : ℂ := (4 / 5) * Complex.I
  let V : Matrix N N ℂ := c • 1 + t • S
  have hInv : σ⁻¹ = σ := Equiv.swap_inv a b
  have hSAdj : S.conjTranspose = S := by
    dsimp only [S]
    rw [Matrix.conjTranspose_permMatrix, hInv]
  have hSS : S * S = 1 := by
    have hσ : σ * σ = 1 := by
      calc
        σ * σ = σ⁻¹ * σ := congrArg (fun x => x * σ) hInv.symm
        _ = 1 := inv_mul_cancel σ
    dsimp only [S]
    rw [← Matrix.permMatrix_mul, hσ, Matrix.permMatrix_one]
  have hc : star c = c := by simp [c]
  have ht : star t = -t := by simp [t, star_mul, mul_comm]
  have hAdj : V.conjTranspose = c • 1 + (-t) • S := by
    dsimp only [V]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hSAdj, hc, ht]
  have hNorm : c * c + (-t) * t = 1 := by
    dsimp only [c, t]
    rw [neg_mul, mul_mul_mul_comm, Complex.I_mul_I, mul_neg, mul_one, neg_neg]
    norm_num
  have hCancel : c * t + (-t) * c = 0 := by ring
  have hUnit : V ∈ Matrix.unitaryGroup N ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose, hAdj]
    dsimp only [V]
    rw [add_mul, mul_add, mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, mul_one, one_mul, hSS, smul_smul]
    calc
      _ = (c * c + (-t) * t) • (1 : Matrix N N ℂ) + (c * t + (-t) * c) • S := by module
      _ = 1 := by simp only [hNorm, hCancel, one_smul, zero_smul, add_zero]
  have hAA : S a a = 0 := by
    dsimp only [S, Equiv.Perm.permMatrix]
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, σ, Equiv.swap_apply_left, Ne.symm hab]
  have hAB : S a b = 1 := by
    dsimp only [S, Equiv.Perm.permMatrix]
    simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, σ, Equiv.swap_apply_left]
  refine ⟨⟨V,hUnit⟩, ?_⟩
  change V a a * V a b ≠ 0
  simp only [V, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne hab, hAA, hAB, mul_one, mul_zero, add_zero, zero_add]
  refine mul_ne_zero (by norm_num [c]) ?_
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

/-- Mixing two coordinates identifies the repeated-index coefficient as the
sum of the direct and exchanged coefficients. Only one matrix entry of the
commutation relation is needed. -/
theorem repeated_coefficient_eq_sum (T : Matrix (N × N) (N × N) ℂ)
    (a b : N) (hab : a ≠ b)
    (hFixed : ∀ u : Matrix.unitaryGroup N ℂ, twoCopyConjugate u T = T)
    (hRow : ∀ k ≠ (a, a), T (a, a) k = 0)
    (hCol : ∀ k, k ≠ (a, b) → k ≠ (b, a) → T k (a, b) = 0) :
    T (a, a) (a, a) = T (a, b) (a, b) + T (b, a) (a, b) := by
  obtain ⟨u, hu⟩ := exists_mixing_unitary a b hab
  let W := (u : Matrix N N ℂ) ⊗ₖ (u : Matrix N N ℂ)
  let r := (a, a)
  let p := (a, b)
  let q := (b, a)
  have hne : p ≠ q := fun eq => hab (congrArg Prod.fst eq)
  have hW : W ∈ unitary (Matrix (N × N) (N × N) ℂ) :=
    Matrix.kronecker_mem_unitary u.property u.property
  have hComm : Commute W T := (commute_unitary_iff_star_right_conjugate hW).2 (hFixed u)
  have hL : (T * W) r p = T r r * W r p := by
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · intro k _ hk
      rw [hRow k hk, zero_mul]
    · simp
  have hR : (W * T) r p = W r p * T p p + W r q * T q p := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ k ∈ ({p, q} : Finset (N × N)), W r k * T k p := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rw [hCol k hk.1 hk.2, mul_zero]
      _ = _ := by simp [Finset.sum_insert, hne]
  have hEqual : W r q = W r p := by
    change (u : Matrix N N ℂ) a b * (u : Matrix N N ℂ) a a =
      (u : Matrix N N ℂ) a a * (u : Matrix N N ℂ) a b
    exact mul_comm _ _
  have hEntry := congrFun (congrFun hComm.eq r) p
  rw [hL, hR, hEqual, ← mul_add, mul_comm (W r p)] at hEntry
  exact mul_right_cancel₀ hu hEntry.symm

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
