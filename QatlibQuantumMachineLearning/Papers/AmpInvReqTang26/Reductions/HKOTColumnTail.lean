/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnMGF

@[expose] public section

/-!
# Fixed bilinear tail for independent orthogonal Haar columns

This scalar tail is the input to the two sphere nets for Eq. (26) of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Coord" => EuclideanSpace ℂ J

/-- The fixed-coordinate real matrix test of independent orthogonal Haar columns
has a Gaussian tail, with the full orthogonal dimension in the exponent. -/
theorem hkot_orthogonal_columns_real_tail (l : J) (ψ : Fin D → QState (Fin D))
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (x y : Vec) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (τ : ℝ) (hτ : 0 ≤ τ) :
    (Measure.pi (fun _ : Fin D => gkktHaarVectorLaw l)).real
      {z : Fin D → QState J | τ ≤ |∑ i, hkotColumnTest (ψ i) (e i) x (y i) (z i)|} ≤
      2 * Real.exp (-((Fintype.card J : ℝ) * τ ^ 2 / 4)) := by
  classical
  let μ := gkktHaarVectorLaw l
  let ν := Measure.pi (fun _ : Fin D => μ)
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_vector_univ l⟩
  let : Nonempty J := ⟨l⟩
  let q : ℝ := Fintype.card J
  have hq : 0 < q := by
    change (0 : ℝ) < Fintype.card J
    exact_mod_cast (Fintype.card_pos (α := J))
  let X (i : Fin D) := hkotColumnTest (ψ i) (e i) x (y i)
  let Y (z : Fin D → QState J) := ∑ i, X i (z i)
  let t := q * τ / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hEx (s : ℝ) (z : Fin D → QState J) :
      Real.exp (s * Y z) = ∏ i : Fin D, Real.exp (s * X i (z i)) := by
    dsimp only [Y]
    rw [Finset.mul_sum, Real.exp_sum]
  have hcol (i : Fin D) (s : ℝ) : Integrable (fun z => Real.exp (s * X i z)) μ ∧
      mgf (X i) μ s ≤ Real.exp (‖y i‖ ^ 2 / q * s ^ 2) :=
    hkot_orthogonal_column_mgf l (ψ i) (e i) x hx (y i) s
  have hInt (s : ℝ) : Integrable (fun z => Real.exp (s * Y z)) ν := by
    simp_rw [hEx]
    exact Integrable.fintype_prod (fun i : Fin D => (hcol i s).1)
  have hMGF (s : ℝ) : mgf Y ν s ≤ Real.exp (s ^ 2 / q) := by
    rw [mgf]
    simp_rw [hEx]
    rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin D => μ) (fun i z => Real.exp (s * X i z))]
    change (∏ i, mgf (X i) μ s) ≤ _
    calc
      _ ≤ ∏ i : Fin D, Real.exp (‖y i‖ ^ 2 / q * s ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ => integral_nonneg (fun _ => (Real.exp_pos _).le))
          (fun i _ => (hcol i s).2)
      _ = Real.exp (‖y‖ ^ 2 * (s ^ 2 / q)) := by
        rw [← Real.exp_sum, EuclideanSpace.norm_sq_eq]
        congr 1
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hy))
  let B := Real.exp (-(q * τ ^ 2 / 4))
  have hu : ν.real {z | τ ≤ Y z} ≤ B := by
    refine (measure_ge_le_exp_mul_mgf τ ht (hInt t)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hMGF t) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    dsimp only [t, B]
    field_simp [hq.ne']; ring
  have hl : ν.real {z | Y z ≤ -τ} ≤ B := by
    refine (measure_le_le_exp_mul_mgf (-τ) (neg_nonpos.mpr ht) (hInt (-t))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hMGF (-t)) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    dsimp only [t, B]
    field_simp [hq.ne']; ring
  have heq : {z | τ ≤ |Y z|} = {z | τ ≤ Y z} ∪ {z | Y z ≤ -τ} := by
    ext z
    change τ ≤ |Y z| ↔ τ ≤ Y z ∨ Y z ≤ -τ
    rw [le_abs]
    constructor <;> intro h <;> rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
    · exact Or.inl h
    · exact Or.inr (by linarith)
  change ν.real {z | τ ≤ |Y z|} ≤ 2 * B
  rw [heq]
  exact (measureReal_union_le _ _).trans ((add_le_add hu hl).trans_eq (by ring))

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
