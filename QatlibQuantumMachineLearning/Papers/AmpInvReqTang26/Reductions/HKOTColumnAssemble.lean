/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnNet

@[expose] public section

/-!
# Assembling the columns with their infidelity amplitudes

Eqs. (23)–(27) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
bound the assembled operator using the square-root amplitudes of each
record's residual. The matrix identity and estimates hold pointwise on
the event where the column infidelities and the noise norm are both small.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ}

local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- For the source column expansion, simultaneous infidelity and noise-norm bounds
give the matrix approximation up to the input-alignment phases. -/
theorem hkot_column_expansion_norm (Z U W : Mat) (hZ : Z ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (infidelity : Fin D → ℝ) (ε₀ C : ℝ) (hε₀ : 0 ≤ ε₀) (hε₁ : ε₀ ≤ 1) (hC : 0 ≤ C)
    (hlocal : ∀ j, 0 ≤ infidelity j ∧ infidelity j ≤ ε₀)
    (hW : ‖W‖ ≤ C) (hU : ∀ i j,
      U i j = (Real.sqrt (1 - infidelity j) : ℂ) * Z i j +
        (Real.sqrt (infidelity j) : ℂ) * W i j) :
    ‖U - Z‖ ≤ (1 + C) * Real.sqrt ε₀ := by
  let A : Mat := diagonal (fun j => ((Real.sqrt (1 - infidelity j) : ℂ) - 1))
  let B : Mat := diagonal (fun j => (Real.sqrt (infidelity j) : ℂ))
  have hsplit : U - Z = Z * A + W * B := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, A, B, Matrix.mul_diagonal, hU]
    ring
  have hA : ‖A‖ ≤ Real.sqrt ε₀ := by
    change ‖diagonal (fun j => ((Real.sqrt (1 - infidelity j) : ℂ) - 1))‖ ≤ _
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun j => ?_)
    change ‖(Real.sqrt (1 - infidelity j) : ℂ) - 1‖ ≤ Real.sqrt ε₀
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨h0, h1⟩ := hlocal j
    have ht0 : 0 ≤ 1 - infidelity j := by linarith
    have ht1 : 1 - infidelity j ≤ 1 := by linarith
    have htop : Real.sqrt (1 - infidelity j) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ht1
    have hs0 : 0 ≤ Real.sqrt (1 - infidelity j) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt ht0
    have hlo : 1 - infidelity j ≤ Real.sqrt (1 - infidelity j) := by
      nlinarith only [hsq, mul_nonneg hs0 (sub_nonneg.mpr htop)]
    have heps : ε₀ ≤ Real.sqrt ε₀ := by
      have htop' : Real.sqrt ε₀ ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hε₁
      nlinarith only [Real.sq_sqrt hε₀, mul_nonneg (Real.sqrt_nonneg ε₀) (sub_nonneg.mpr htop')]
    rw [abs_of_nonpos (sub_nonpos.mpr htop)]
    linarith only [hlo, h1, heps]
  have hB : ‖B‖ ≤ Real.sqrt ε₀ := by
    change ‖diagonal (fun j => (Real.sqrt (infidelity j) : ℂ))‖ ≤ _
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr (fun j => ?_)
    change ‖(Real.sqrt (infidelity j) : ℂ)‖ ≤ Real.sqrt ε₀
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hlocal j).2
  rw [hsplit]
  calc
    _ ≤ ‖Z * A‖ + ‖W * B‖ := norm_add_le _ _
    _ ≤ Real.sqrt ε₀ + C * Real.sqrt ε₀ := by
      rw [CStarRing.norm_mem_unitary_mul _ hZ]
      exact add_le_add hA ((norm_mul_le W B).trans (mul_le_mul hW hB (norm_nonneg B) hC))
    _ = _ := by ring

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
