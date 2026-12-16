/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.ForMathlib.SingularValueDecomposition
public import Qatlib.Foundations.Information.States.PureStateMath.BornBridge.RepresentationBridge

@[expose] public section

/-!
# SVD rounding in operator norm

The rounding in the proof of Theorem 2.1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
chooses the product of the two unitary SVD factors. The output depends on
the estimate, and the bound holds simultaneously for every comparison
unitary, including each possible column-phase alignment.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec
  norm_toEuclideanCLM_of_mem_unitaryGroup)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Replacing singular values by one gives a nearest unitary in operator norm.
Its distance to any comparison unitary is at most twice the original distance. -/
theorem hkot_svd_unitary_rounding (X : Matrix n n ℂ) :
    ∃ R : Matrix n n ℂ, R ∈ Matrix.unitaryGroup n ℂ ∧
      ∀ Z : Matrix n n ℂ, Z ∈ Matrix.unitaryGroup n ℂ →
        ‖X - R‖ ≤ ‖X - Z‖ ∧ ‖R - Z‖ ≤ 2 * ‖X - Z‖ := by
  obtain ⟨U, V, s, hU, hV, hs, hX⟩ :=
    Qatlib.Foundations.PPTMatrix.OperatorCones.ManuscriptSVD.exists_square_svd X
  let P := diagonal (fun i => (s i : ℂ))
  have hUh : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hU
  have hVh : Vᴴ ∈ Matrix.unitaryGroup n ℂ := by
    rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.star_mem hV
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hVV : Vᴴ * V = 1 := Unitary.star_mul_self_of_mem hV
  have hXP : X = U * P * Vᴴ := hX
  refine ⟨U * Vᴴ, mul_mem hU hVh, fun Z hZ => ?_⟩
  let Q := Uᴴ * Z * V
  have hQ : Q ∈ Matrix.unitaryGroup n ℂ := mul_mem (mul_mem hUh hZ) hV
  have hcompress : Uᴴ * X * V = P := by
    rw [hXP]
    calc
      _ = (Uᴴ * U) * P * (Vᴴ * V) := by noncomm_ring
      _ = _ := by rw [hUU, hVV, one_mul, mul_one]
  have hdist : ‖P - Q‖ = ‖X - Z‖ := by
    rw [show P - Q = Uᴴ * (X - Z) * V by rw [mul_sub, sub_mul, hcompress],
      CStarRing.norm_mul_mem_unitary _ hV, CStarRing.norm_mem_unitary_mul _ hUh]
  have hround : ‖X - U * Vᴴ‖ = ‖P - 1‖ := by
    rw [hXP, show U * P * Vᴴ - U * Vᴴ = U * (P - 1) * Vᴴ by noncomm_ring,
      CStarRing.norm_mul_mem_unitary _ hVh, CStarRing.norm_mem_unitary_mul _ hU]
  let T := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
  have hdiag (i : n) : |s i - 1| ≤ ‖P - Q‖ := by
    let v : EuclideanSpace ℂ n := WithLp.toLp 2 (Ket i)
    have hv : ‖v‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec (Ket i)).mp (normalized_ket i)
    have hPv : T P v = (s i : ℂ) • v := by
      rw [Matrix.toEuclideanCLM_toLp]
      ext j
      change ApplyGate P (Ket i) j = (s i : ℂ) * Ket i j
      calc
        _ = P j i := applyGate_eq_mulVec_ket P i j
        _ = _ := by
          by_cases h : j = i <;> simp [P, ket_apply, h]
    have hnP : ‖T P v‖ = s i := by
      rw [hPv, norm_smul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hs i)]
    have hnQ : ‖T Q v‖ = 1 := (norm_toEuclideanCLM_of_mem_unitaryGroup hQ v).trans hv
    have hA := (T (P - Q)).le_opNorm v
    rw [show T (P - Q) = T P - T Q from map_sub T P Q, _root_.sub_apply, hv, mul_one] at hA
    have hnorm : ‖T P - T Q‖ = ‖P - Q‖ := by
      rw [← map_sub T, Matrix.cstar_norm_def]
    rw [hnorm] at hA
    simpa only [hnP, hnQ] using (abs_norm_sub_norm_le (T P v) (T Q v)).trans hA
  have hnear : ‖X - U * Vᴴ‖ ≤ ‖X - Z‖ := by
    rw [hround, ← hdist]
    change ‖diagonal (fun i => (s i : ℂ)) - (1 : Matrix n n ℂ)‖ ≤ _
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => by
      change ‖(s i : ℂ) - 1‖ ≤ _
      simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] using hdiag i)
  refine ⟨hnear, ?_⟩
  have htri := dist_triangle (U * Vᴴ) X Z
  simp only [dist_eq_norm] at htri
  rw [norm_sub_rev (U * Vᴴ) X] at htri
  linarith only [hnear, htri]

end Qatlib.Papers.AmpInvReqTang26.Reductions
