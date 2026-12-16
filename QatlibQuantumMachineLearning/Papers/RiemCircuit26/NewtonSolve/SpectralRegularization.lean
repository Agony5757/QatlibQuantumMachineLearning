/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith

/-!
# Spectral regularization for the subspace Newton system

Equations (55) and (56) shift the smallest eigenvalue of a real symmetric
Hessian to at least the positive floor. The shifted matrix has a unique
Newton solution, and its coordinate pairing gives the strict descent
inequality in equation (59).

## References

* [LaiEtAl2026]
-/

@[expose] public section

open Matrix Unitary

namespace Qatlib.Papers.RiemCircuit26

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The last entry of Mathlib's decreasing list of real eigenvalues. -/
noncomputable def leastEigenvalue {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : ℝ :=
  hA.eigenvalues₀ ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩

/-- The last sorted eigenvalue is a lower bound for every eigenvalue. -/
theorem leastEigenvalue_le {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i : ι) :
    leastEigenvalue hA ≤ hA.eigenvalues i := by
  apply hA.eigenvalues₀_antitone
  have h := ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i).isLt
  change _ ≤ Fintype.card ι - 1
  omega

/-- The minimum comes from an eigenvalue of the original Hessian. -/
theorem leastEigenvalue_attained {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ∃ i : ι, hA.eigenvalues i = leastEigenvalue hA := by
  let k : Fin (Fintype.card ι) :=
    ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.zero_lt_one⟩
  refine ⟨Fintype.equivOfCardEq (Fintype.card_fin _) k, ?_⟩
  simp [Matrix.IsHermitian.eigenvalues, leastEigenvalue, k]

/-- The nonnegative identity shift prescribed by equation (55). -/
noncomputable def newtonShift {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (ρ : ℝ) : ℝ :=
  max 0 (ρ - leastEigenvalue hA)

/-- The shifted real symmetric Hessian in equation (56). -/
noncomputable def regularizedHessian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (ρ : ℝ) :
    Matrix ι ι ℝ :=
  A + newtonShift hA ρ • 1

omit [Nonempty ι] in
private theorem diagonalize_shift {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (s : ℝ) :
    A + s • 1 = conjStarAlgAut ℝ _ hA.eigenvectorUnitary
      (Matrix.diagonal (fun i => hA.eigenvalues i + s)) := by
  let φ := conjStarAlgAut ℝ (Matrix ι ι ℝ) hA.eigenvectorUnitary
  have hdiag : A = φ (Matrix.diagonal hA.eigenvalues) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hA.spectral_theorem
  have hone : φ (Matrix.diagonal (fun _ => s)) = s • 1 := by
    rw [show Matrix.diagonal (fun _ : ι => s) = s • (1 : Matrix ι ι ℝ) by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
      congr 1
      ext i
      simp]
    rw [map_smul, map_one]
  change A + s • 1 = φ (Matrix.diagonal (fun i => hA.eigenvalues i + s))
  rw [← Matrix.diagonal_add hA.eigenvalues (fun _ => s), map_add, ← hdiag, hone]

private theorem eigenvalue_add_shift {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (ρ : ℝ) (i : ι) : ρ ≤ hA.eigenvalues i + newtonShift hA ρ := by
  have hl := leastEigenvalue_le hA i
  have hs := le_max_right (0 : ℝ) (ρ - leastEigenvalue hA)
  unfold newtonShift
  linarith

/-- The shifted Hessian dominates `ρ I` in the positive semidefinite order. -/
theorem regularizedHessian_spectralFloor {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (ρ : ℝ) : (regularizedHessian hA ρ - ρ • 1).PosSemidef := by
  rw [regularizedHessian, add_sub_assoc, ← sub_smul, diagonalize_shift hA,
    conjStarAlgAut_apply, Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff]
  apply Matrix.PosSemidef.diagonal
  intro i
  have hi := eigenvalue_add_shift hA ρ i
  change 0 ≤ hA.eigenvalues i + (newtonShift hA ρ - ρ)
  linarith

/-- A strictly positive eigenvalue floor makes the regularized Hessian
positive definite. -/
theorem regularizedHessian_posDef {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {ρ : ℝ} (hρ : 0 < ρ) : (regularizedHessian hA ρ).PosDef := by
  rw [regularizedHessian, diagonalize_shift hA, conjStarAlgAut_apply,
    Unitary.isUnit_coe.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  exact fun i => hρ.trans_le (eigenvalue_add_shift hA ρ i)

/-- The explicit inverse produces the unique Newton solution. For nonzero
right-hand side the negative gradient pairing in equation (59) is strict. -/
theorem regularizedNewton_solve {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    {ρ : ℝ} (hρ : 0 < ρ) (g : ι → ℝ) :
    let B := regularizedHessian hA ρ
    let x := B⁻¹ *ᵥ g
    B *ᵥ x = g ∧ (∀ y, B *ᵥ y = g → y = x) ∧ (g ≠ 0 → -(g ⬝ᵥ x) < 0) := by
  dsimp only
  let B := regularizedHessian hA ρ
  let x := B⁻¹ *ᵥ g
  change B *ᵥ x = g ∧ (∀ y, B *ᵥ y = g → y = x) ∧ (g ≠ 0 → -(g ⬝ᵥ x) < 0)
  have hB : B.PosDef := regularizedHessian_posDef hA hρ
  have hdet := B.isUnit_iff_isUnit_det.mp hB.isUnit
  have hx : B *ᵥ x = g := by
    rw [show x = B⁻¹ *ᵥ g by rfl, Matrix.mulVec_mulVec, B.mul_nonsing_inv hdet,
      Matrix.one_mulVec]
  refine ⟨hx, fun y hy => hB.mulVec_injective (hy.trans hx.symm), ?_⟩
  intro hg
  have hx0 : x ≠ 0 := by
    intro h
    apply hg
    rw [← hx, h, Matrix.mulVec_zero]
  have hpos := hB.dotProduct_mulVec_pos hx0
  have hgr : 0 < g ⬝ᵥ x := by
    simpa only [star_trivial, hx, dotProduct_comm x g] using hpos
  exact neg_lt_zero.mpr hgr

end Qatlib.Papers.RiemCircuit26
