/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTPhaseRatio
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# Joint good rows for an anchor and a measured column

The operator-norm contract in Eq. (34) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
bounds the sum of squared normalized errors in each column. Applying the
finite average bound to the joint squared error gives a strict majority
even if some of the row errors are equal to the cutoff.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec
  toEuclideanCLM_applyGate)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ
local notation "Vec" => EuclideanSpace ℂ (Fin D)

/-- The squared Euclidean norm of a matrix column is bounded by its squared operator norm. -/
theorem hkot_column_square_sum (M : Mat) (j : Fin D) :
    ∑ i, ‖M i j‖ ^ 2 ≤ ‖M‖ ^ 2 := by
  let T := Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ)
  let u : Vec := WithLp.toLp 2 (Ket j)
  have hu : ‖u‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec (Ket j)).mp (normalized_ket j)
  have hact : T M u = WithLp.toLp 2 (fun i => M i j) := by
    have h := toEuclideanCLM_applyGate M (Ket j)
    change T M u = WithLp.toLp 2 (ApplyGate M (Ket j)) at h
    rw [show ApplyGate M (Ket j) = (fun i => M i j) from
      funext (fun i => applyGate_eq_mulVec_ket M j i)] at h
    exact h
  have hle := (T M).le_opNorm u
  rw [hu, mul_one, ← Matrix.cstar_norm_def] at hle
  have hsq := pow_le_pow_left₀ (norm_nonneg (T M u)) hle 2
  rw [hact, EuclideanSpace.norm_sq_eq] at hsq
  exact hsq

/-- Dividing by the known flat Fourier entries multiplies each column's squared
error by the dimension. -/
theorem hkot_flat_column_error (F A M : Mat) (j : Fin D)
    (hF : ∀ i j, ‖F i j‖ = (Real.sqrt (D : ℝ))⁻¹) {ε : ℝ}
    (hclose : ‖A - M‖ ≤ 2 * ε) :
    ∑ i, ‖A i j / F i j - M i j / F i j‖ ^ 2 ≤ (D : ℝ) * (4 * ε ^ 2) := by
  have hpt (i : Fin D) :
      ‖A i j / F i j - M i j / F i j‖ ^ 2 = ‖(A - M) i j‖ ^ 2 * (D : ℝ) := by
    rw [← sub_div, norm_div, hF, div_inv_eq_mul, mul_pow, Real.sq_sqrt (by positivity)]
    rfl
  simp_rw [hpt, ← Finset.sum_mul]
  have hs := hkot_column_square_sum (A - M) j
  have hop := pow_le_pow_left₀ (norm_nonneg (A - M)) hclose 2
  have hrest := mul_le_mul_of_nonneg_right (hs.trans hop) (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  exact hrest.trans_eq (by ring)

/-- If the sum of nonnegative row energies is at most half the cutoff times the row count,
strictly more than half the rows have energy at most the cutoff. -/
theorem hkot_strict_majority_of_sum (k : Fin D) (E : Fin D → ℝ) (b : ℝ)
    (hb : 0 ≤ b) (hE : ∀ i, 0 ≤ E i) (hsum : ∑ i, E i ≤ (D : ℝ) * b / 2) :
    D < 2 * (Finset.univ.filter (fun i => E i ≤ b)).card := by
  classical
  let G := Finset.univ.filter (fun i => E i ≤ b)
  let B := Finset.univ.filter (fun i => b < E i)
  have hdis : Disjoint G B := Finset.disjoint_left.mpr (by
    intro i hi hB
    exact (not_lt_of_ge (Finset.mem_filter.mp hi).2) (Finset.mem_filter.mp hB).2)
  have hunion : G ∪ B = Finset.univ := by
    ext i
    simp [G, B, le_or_gt]
  have hcard : G.card + B.card = D := by
    rw [← Finset.card_union_of_disjoint hdis, hunion, Finset.card_univ, Fintype.card_fin]
  change D < 2 * G.card
  by_contra! hG
  have hD : 0 < D := Nat.zero_lt_of_lt k.isLt
  have hBc : D ≤ 2 * B.card := by omega
  have hB : B.Nonempty := Finset.card_pos.mp (by omega)
  have hstrict := Finset.sum_lt_sum_of_nonempty hB
    (f := fun _ => b) (g := E) (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [Finset.sum_const, nsmul_eq_mul] at hstrict
  have hsub : ∑ i ∈ B, E i ≤ ∑ i, E i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hE i)
  have hB' : (D : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast hBc
  have hmass := mul_le_mul_of_nonneg_right hB' hb
  linarith only [hstrict, hsub, hsum, hmass]

/-- The anchor and any column jointly meet the row-ratio error budget on a strict
majority of the same rows used by the observed coordinatewise medians. -/
theorem hkot_flat_columns_median_error (k : Fin D) (F A : Mat)
    (row col : Fin D → ℂ) (hrow : ∀ i, ‖row i‖ = 1) (hcol : ∀ i, ‖col i‖ = 1)
    (hF : ∀ i j, ‖F i j‖ = (Real.sqrt (D : ℝ))⁻¹)
    (ε : ℝ) (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 12)
    (hclose : ‖A - diagonal row * F * diagonal col‖ ≤ 2 * ε) (j : Fin D) :
    ‖hkotPhaseMedian A F k j - col j / col k‖ ≤ 12 * ε := by
  let M := diagonal row * F * diagonal col
  let E (i : Fin D) := ‖A i j / F i j - M i j / F i j‖ ^ 2 +
    ‖A i k / F i k - M i k / F i k‖ ^ 2
  let G := Finset.univ.filter (fun i => E i ≤ 16 * ε ^ 2)
  have hE (i : Fin D) : 0 ≤ E i := by dsimp only [E]; positivity
  have hsum : ∑ i, E i ≤ (D : ℝ) * (16 * ε ^ 2) / 2 := by
    have hj := hkot_flat_column_error F A M j hF hclose
    have hk := hkot_flat_column_error F A M k hF hclose
    dsimp only [E]
    rw [Finset.sum_add_distrib]
    linarith only [hj, hk]
  have hG : D < 2 * G.card := hkot_strict_majority_of_sum k E _ (by positivity) hE hsum
  apply hkot_phase_median_error k A F j _ ε hε G hG
  intro i hi
  have hD : (0 : ℝ) < D := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt)
  have hden (j : Fin D) : F i j ≠ 0 := by
    apply norm_pos_iff.mp
    rw [hF]
    positivity
  have hM (j : Fin D) : M i j / F i j = row i * col j := by
    dsimp only [M]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp [hden j]
  have hMi (j : Fin D) : ‖M i j / F i j‖ = 1 := by rw [hM, norm_mul, hrow, hcol, mul_one]
  have hr := (hkot_good_phase_ratio (A i j / F i j) (A i k / F i k)
    (M i j / F i j) (M i k / F i k) ε hε hsmall (hMi j) (hMi k)
    (Finset.mem_filter.mp hi).2).2
  have hrow' : row i ≠ 0 := norm_pos_iff.mp (by rw [hrow]; norm_num)
  have hcol' : col k ≠ 0 := norm_pos_iff.mp (by rw [hcol]; norm_num)
  have hratio : (M i j / F i j) / (M i k / F i k) = col j / col k := by
    rw [hM, hM]
    field_simp [hrow', hcol']
  rw [hratio] at hr
  exact hr

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
