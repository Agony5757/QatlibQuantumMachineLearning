/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Linear.Access.Lcu.PrepareSelect
public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# The zero-label flag gate in the final reversal round

In the [unitary reversal algorithm](https://arxiv.org/abs/2403.04704v1),
the printed zero-label branch of Equation (S61) is
`1 + Z * (Ry - 1)`. The nonzero off-diagonal entry of its Gram matrix
excludes that branch from the unitary group. The corrected branch used
by the following state calculation is `Z * Ry`. The normalized real
reflection here gives exactly the required transfer to the zero flag
for the two known residual coefficients. It acts only at the zero label.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.BlockEncoding.LCU (select select_unitary)
open Qatlib.Concepts.QuditTeleport.TeleportCore
  (relabelGate_conjTranspose relabelGate_mul relabelGate_one)
open Qatlib.Foundations.PureStateMath.BornBridge (relabelGate)

/-- The printed zero-label branch of Eq. (S61), with the cosine and
sine denoting the half-angle entries of the real `Ry` matrix. -/
def quraPrintedFlag (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    !![1, 0; 0, -1] * (!![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)] - 1)

/-- The literal printed branch has a nonzero Gram off-diagonal entry
whenever the sine of its half-angle is nonzero. -/
theorem qura_printed_flag_gram (c s : ℝ) :
    ((quraPrintedFlag c s)ᴴ * quraPrintedFlag c s) 0 1 = -2 * (s : ℂ) := by
  simp [quraPrintedFlag, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  ring

/-- The literal formula of Eq. (S61) is not a quantum gate at a nonzero
half-angle sine. -/
theorem qura_printed_flag_not_unitary (c s : ℝ) (hs : s ≠ 0) :
    quraPrintedFlag c s ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  intro h
  have hg : (quraPrintedFlag c s)ᴴ * quraPrintedFlag c s = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp h
  have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) hg
  change ((quraPrintedFlag c s)ᴴ * quraPrintedFlag c s) 0 1 = 0 at he
  rw [qura_printed_flag_gram] at he
  exact (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs)) he

/-- A particular nonunitary literal branch occurs at the half-angle
`-π/4`, the value obtained in Lemma S6 for `α = 0` and `θ = π/4`. -/
theorem qura_printed_flag_quarter_angle_counterexample :
    quraPrintedFlag (Real.cos (-(Real.pi / 4))) (Real.sin (-(Real.pi / 4))) ∉
      Matrix.unitaryGroup (Fin 2) ℂ := by
  apply qura_printed_flag_not_unitary
  rw [Real.sin_neg, Real.sin_pi_div_four]
  exact neg_ne_zero.mpr (div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num))

/-- The known flag correction that maps real entries `(x,y)` to
`(√(x²+y²),0)`. At the zero vector the identity suffices. -/
def quraAlignedFlag (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  if r = 0 then 1 else
    !![((x / r : ℝ) : ℂ), ((y / r : ℝ) : ℂ);
      ((y / r : ℝ) : ℂ), ((-x / r : ℝ) : ℂ)]

/-- The corrected flag gate is a real orthogonal matrix on the flag. -/
theorem qura_aligned_flag_unitary (x y : ℝ) :
    quraAlignedFlag x y ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  by_cases hr : r = 0
  · simp [quraAlignedFlag, r, hr]
  have h2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hh : (x / r) ^ 2 + (y / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← h2, div_self (pow_ne_zero _ hr)]
  have hc : (((x / r : ℝ) : ℂ) ^ 2) + (((y / r : ℝ) : ℂ) ^ 2) = 1 := by
    exact_mod_cast hh
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  unfold quraAlignedFlag
  dsimp only
  rw [ite_eq_right hr]
  rw [neg_div, Complex.ofReal_neg]
  let a : ℂ := (x / r : ℝ)
  let b : ℂ := (y / r : ℝ)
  have ha : star a = a := Complex.conj_ofReal _
  have hb : star b = b := Complex.conj_ofReal _
  change (!![a, b; b, -a] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![a, b; b, -a] = 1
  ext i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl
  · rcases hj with rfl | rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change star a * a + star b * b = 1
      rw [ha, hb, ← pow_two, ← pow_two, hc]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change star a * b + star b * (-a) = 0
      rw [ha, hb]
      ring
  · rcases hj with rfl | rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change star b * a + star (-a) * b = 0
      rw [star_neg, ha, hb]
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change star b * b + star (-a) * (-a) = 1
      rw [star_neg, ha, hb, neg_mul_neg, ← pow_two, ← pow_two, add_comm]
      exact hc

/-- The exact corrected action on the two residual flag coefficients. -/
theorem qura_aligned_flag_run (x y : ℝ) :
    quraAlignedFlag x y *ᵥ ![(x : ℂ), (y : ℂ)] =
      ![(Real.sqrt (x ^ 2 + y ^ 2) : ℂ), 0] := by
  let r := Real.sqrt (x ^ 2 + y ^ 2)
  have h2 : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr : r = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    simp [quraAlignedFlag, hx, hy]
  unfold quraAlignedFlag
  dsimp only
  rw [ite_eq_right hr]
  have h0 : x / r * x + y / r * y = r := by
    calc
      _ = (x ^ 2 + y ^ 2) / r := by ring
      _ = _ := by rw [← h2, pow_two, mul_div_cancel_right₀ _ hr]
  have h1 : y / r * x + (-x / r) * y = 0 := by ring
  funext i
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change ((x / r : ℝ) : ℂ) * (x : ℂ) + ((y / r : ℝ) : ℂ) * (y : ℂ) = (r : ℂ)
    exact_mod_cast h0
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change ((y / r : ℝ) : ℂ) * (x : ℂ) + (((-x) / r : ℝ) : ℂ) * (y : ℂ) = 0
    exact_mod_cast h1

/-- A known correction at label zero and the identity on all other
label sectors. The flag remains the first coordinate. -/
def quraFlagAtLabel {L : Type} [DecidableEq L] (zero : L) (x y : ℝ) :
    Matrix (Fin 2 × L) (Fin 2 × L) ℂ :=
  relabelGate (Equiv.prodComm L (Fin 2))
    (select fun p => if p = zero then quraAlignedFlag x y else 1)

/-- The corrected controlled gate needs only a fixed unitary. -/
theorem qura_flag_at_label_unitary {L : Type} [Fintype L] [DecidableEq L]
    (zero : L) (x y : ℝ) : quraFlagAtLabel zero x y ∈ Matrix.unitaryGroup (Fin 2 × L) ℂ := by
  let B := select (fun p : L => if p = zero then quraAlignedFlag x y else (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hB : B ∈ Matrix.unitaryGroup _ ℂ := by
    apply select_unitary
    intro p
    by_cases hp : p = zero <;> simp [hp, qura_aligned_flag_unitary]
  have hB' : Bᴴ * B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  change relabelGate _ B ∈ Matrix.unitaryGroup _ ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, relabelGate_conjTranspose,
    relabelGate_mul, hB', relabelGate_one]

/-- The correction acts on the chosen flag slice and leaves all other
label slices unchanged. -/
theorem qura_flag_at_label_run {L : Type} [Fintype L] [DecidableEq L]
    (zero : L) (x y : ℝ) (v : (Fin 2 × L) → ℂ) (b : Fin 2) (p : L) :
    (quraFlagAtLabel zero x y *ᵥ v) (b, p) =
      ((if p = zero then quraAlignedFlag x y else 1) *ᵥ (fun c => v (c, p))) b := by
  simp only [quraFlagAtLabel, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, select, Matrix.of_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, ite_mul, zero_mul]
  simp

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
