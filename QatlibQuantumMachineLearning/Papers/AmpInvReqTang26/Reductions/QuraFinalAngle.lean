/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public section

/-!
# The exact last-round angle in QURA

For dimension at least two, the integer ceiling in
[QURA](https://arxiv.org/abs/2403.04704v1), Algorithm 1 and
Theorem S7, gives an angle just below the target. The stated
choice of the adjustable coefficient is well-defined and the
final angle is exactly π/2.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

/-- The final round starts below π/2 and reaches it using the
coefficient prescribed in Algorithm 1, which lies in (0,1]. -/
theorem qura_final_angle (D : ℕ) (hD : 2 ≤ D) :
    let Δ := Real.arcsin (1 / (D : ℝ))
    let m := ⌈Real.pi / (2 * Δ)⌉₊ - 1
    let θ := (m : ℝ) * Δ
    let δ := Real.cos Δ / Real.sin θ
    0 < Δ ∧ 0 < m ∧ Real.pi / 2 - Δ ≤ θ ∧ θ < Real.pi / 2 ∧
      0 < δ ∧ δ ≤ 1 ∧ Real.arcsin (δ * Real.sin θ) + Δ = Real.pi / 2 := by
  dsimp only
  let Δ := Real.arcsin (1 / (D : ℝ))
  let C := ⌈Real.pi / (2 * Δ)⌉₊
  let m := C - 1
  let θ := (m : ℝ) * Δ
  let δ := Real.cos Δ / Real.sin θ
  change 0 < Δ ∧ 0 < m ∧ Real.pi / 2 - Δ ≤ θ ∧ θ < Real.pi / 2 ∧
    0 < δ ∧ δ ≤ 1 ∧ Real.arcsin (δ * Real.sin θ) + Δ = Real.pi / 2
  have hDr : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : 0 < (D : ℝ) := by linarith
  have hΔ : 0 < Δ := Real.arcsin_pos.mpr (div_pos one_pos hDpos)
  have hΔπ : Δ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr (by
    rw [div_lt_iff₀ hDpos, one_mul]
    linarith)
  have h2Δ : 0 < 2 * Δ := by positivity
  have hC : 1 < C := Nat.lt_ceil.mpr (by
    rw [Nat.cast_one, lt_div_iff₀ h2Δ, one_mul]
    linarith)
  have hm : 0 < m := by
    dsimp only [m]
    omega
  have hmC : m + 1 = C := by
    dsimp only [m]
    omega
  have hmLt : m < C := by omega
  have hmR : (m : ℝ) < Real.pi / (2 * Δ) := Nat.lt_ceil.mp hmLt
  have hθLt' := (lt_div_iff₀ h2Δ).mp hmR
  have hθLt : θ < Real.pi / 2 := by dsimp only [θ]; nlinarith
  have hCR : Real.pi / (2 * Δ) ≤ (C : ℝ) := Nat.le_ceil _
  have hθLe' := (div_le_iff₀ h2Δ).mp hCR
  have hCast : (m : ℝ) + 1 = (C : ℝ) := by exact_mod_cast hmC
  have hθLe : Real.pi / 2 - Δ ≤ θ := by
    dsimp only [θ]
    rw [← hCast] at hθLe'
    nlinarith
  have hπ := Real.pi_pos
  have hcos : 0 < Real.cos Δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hΔπ⟩
  have hcs : Real.cos Δ ≤ Real.sin θ := by
    rw [← Real.sin_pi_div_two_sub]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθLt.le hθLe
  have hsin : 0 < Real.sin θ := hcos.trans_le hcs
  refine ⟨hΔ, hm, hθLe, hθLt, div_pos hcos hsin, (div_le_one hsin).mpr hcs, ?_⟩
  dsimp only [δ]
  rw [div_mul_cancel₀ _ hsin.ne', ← Real.sin_pi_div_two_sub,
    Real.arcsin_sin (by linarith) (by linarith)]
  ring

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
