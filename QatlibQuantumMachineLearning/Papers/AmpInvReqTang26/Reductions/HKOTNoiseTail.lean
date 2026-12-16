/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnTail
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnNet

@[expose] public section

/-!
# Operator norm of the actual independent columns

Eq. (26) of [Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
follows directly from the complex Haar column moments and two sphere nets.
The result holds on the physical column records, with independent analytic
Haar completion only when the actual residual direction vanishes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Coord" => EuclideanSpace ℂ J

/-- Two fixed quarter-nets and the real scalar tail control the orthogonal Haar matrix. -/
theorem hkot_orthogonal_noise_tail (l : J) (ψ : Fin D → QState (Fin D))
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (Measure.pi (fun _ : Fin D => gkktHaarVectorLaw l)).real
      {z : Fin D → QState J | 2 * τ < ‖hkotColumnMatrix
        (fun i => hkotDirectionIn (ψ i) (e i) (z i))‖} ≤
      17 ^ (4 * D) * (2 * Real.exp (-((Fintype.card J : ℝ) * τ ^ 2 / 4))) := by
  classical
  let μ := gkktHaarVectorLaw l
  let : IsProbabilityMeasure μ := ⟨gkkt_haar_vector_univ l⟩
  let ν := Measure.pi (fun _ : Fin D => μ)
  let A (z : Fin D → QState J) :=
    Matrix.toEuclideanCLM (n := Fin D) (𝕜 := ℂ) (hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i) (z i)))
  let B (x y : Vec) := {z : Fin D → QState J | τ ≤ |(inner ℂ x (A z y)).re|}
  let c := 2 * Real.exp (-((Fintype.card J : ℝ) * τ ^ 2 / 4))
  obtain ⟨cover, hunit, hcover, hcard⟩ :=
    Qatlib.Papers.DissipCTT11.MainResults.PureNets.finiteCover D (1 / 4) (by norm_num)
  have hcard' : (cover.card : ℝ) ≤ 17 ^ (2 * D) := by
    simpa only [show (1 : ℝ) + 4 / (1 / 4 : ℝ) = 17 by norm_num] using hcard
  have hmatrix (z : Fin D → QState J) :
      ‖hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i) (z i))‖ = ‖A z‖ :=
    Matrix.cstar_norm_def _
  have hcontain : {z : Fin D → QState J | 2 * τ < ‖A z‖} ⊆
      ⋃ x ∈ cover, ⋃ y ∈ cover, B x y := by
    intro z hz
    by_contra h
    have hbound (x : Vec) (hx : x ∈ cover) (y : Vec) (hy : y ∈ cover) :
        (inner ℂ x (A z y)).re ≤ τ := by
      have hnot : ¬ τ ≤ |(inner ℂ x (A z y)).re| := by
        intro hp
        exact h (Set.mem_iUnion₂.mpr ⟨x, hx, Set.mem_iUnion₂.mpr ⟨y, hy, hp⟩⟩)
      exact (le_abs_self _).trans (lt_of_not_ge hnot).le
    exact (not_lt_of_ge (hkot_norm_le_of_two_quarter_nets (A z) cover hunit hcover τ hτ hbound)) hz
  have hprob (x : Vec) (hx : x ∈ cover) (y : Vec) (hy : y ∈ cover) : ν.real (B x y) ≤ c := by
    have htest (z : Fin D → QState J) : (inner ℂ x (A z y)).re =
        ∑ i, hkotColumnTest (ψ i) (e i) x (y i) (z i) :=
      hkot_column_matrix_test (fun i => hkotDirectionIn (ψ i) (e i) (z i)) x y
    simp only [B, htest]
    exact hkot_orthogonal_columns_real_tail l ψ e x y (hunit x hx).le (hunit y hy).le τ hτ
  simp only [hmatrix]
  calc
    _ ≤ ν.real (⋃ x ∈ cover, ⋃ y ∈ cover, B x y) := measureReal_mono hcontain (measure_ne_top ν _)
    _ ≤ ∑ x ∈ cover, ν.real (⋃ y ∈ cover, B x y) :=
      measureReal_biUnion_finset_le cover (fun x => ⋃ y ∈ cover, B x y)
    _ ≤ ∑ x ∈ cover, ∑ _y ∈ cover, c := Finset.sum_le_sum (fun x hx =>
      (measureReal_biUnion_finset_le cover (B x)).trans (Finset.sum_le_sum (fun y hy => hprob x hx y hy)))
    _ = (cover.card : ℝ) ^ 2 * c := by simp [Finset.sum_const, nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ _ := by
      have h2 := pow_le_pow_left₀ (by positivity : 0 ≤ (cover.card : ℝ)) hcard' 2
      rw [← pow_mul, show (2 : ℕ) * D * 2 = 4 * D by omega] at h2
      exact mul_le_mul_of_nonneg_right h2 (by dsimp [c]; positivity)

/-- In codimension one, the explicit constant forty gives the source failure bound (2/100)
for independent orthogonal Haar columns in every ambient dimension at least two. -/
theorem hkot_orthogonal_noise_source_tail (l : J) (ψ : Fin D → QState (Fin D))
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (hD : Fintype.card J + 1 = D) :
    (Measure.pi (fun _ : Fin D => gkktHaarVectorLaw l)).real
      {z : Fin D → QState J | 40 < ‖hkotColumnMatrix
        (fun i => hkotDirectionIn (ψ i) (e i) (z i))‖} ≤ 1 / 100 := by
  have h := hkot_orthogonal_noise_tail l ψ e 20 (by norm_num)
  have h' : (Measure.pi (fun _ : Fin D => gkktHaarVectorLaw l)).real
      {z : Fin D → QState J | 40 < ‖hkotColumnMatrix
        (fun i => hkotDirectionIn (ψ i) (e i) (z i))‖} ≤
      (17 : ℝ) ^ (4 * D) * (2 * Real.exp (-(100 * (Fintype.card J : ℝ)))) := by
    have heq : (Fintype.card J : ℝ) * 20 ^ 2 / 4 = 100 * (Fintype.card J : ℝ) := by ring
    simpa only [heq, show (2 : ℝ) * 20 = 40 by norm_num] using h
  refine h'.trans ?_
  let : Nonempty J := ⟨l⟩
  have hq : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := J)))
  have hd : (Fintype.card J : ℝ) + 1 = D := by exact_mod_cast hD
  have h17 : (17 : ℝ) ≤ Real.exp 8 := by
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by simpa only [show (4 : ℝ) + 1 = 5 by norm_num] using Real.add_one_le_exp 4
    calc
      _ ≤ 5 * 5 := by norm_num
      _ ≤ Real.exp 4 * Real.exp 4 := mul_le_mul h5 h5 (by norm_num) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  have hp : (17 : ℝ) ^ (4 * D) ≤ Real.exp (32 * D) := by
    refine (pow_le_pow_left₀ (by norm_num : 0 ≤ (17 : ℝ)) h17 (4 * D)).trans_eq ?_
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
  have h200 : (200 : ℝ) ≤ Real.exp 36 := by
    have h19 : (19 : ℝ) ≤ Real.exp 18 := by simpa only [show (18 : ℝ) + 1 = 19 by norm_num] using Real.add_one_le_exp 18
    calc
      _ ≤ 19 * 19 := by norm_num
      _ ≤ Real.exp 18 * Real.exp 18 := mul_le_mul h19 h19 (by norm_num) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; norm_num
  calc
    _ ≤ Real.exp (32 * D) * (2 * Real.exp (-(100 * (Fintype.card J : ℝ)))) := by
      exact mul_le_mul_of_nonneg_right hp (by positivity)
    _ = 2 * Real.exp (32 * D - 100 * (Fintype.card J : ℝ)) := by
      rw [mul_left_comm, ← Real.exp_add, sub_eq_add_neg]
    _ ≤ 2 * Real.exp (-36) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [hd, hq])) (by norm_num)
    _ ≤ _ := by
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith only [h200]

/-- The same source failure bound concerns the matrix of directions extracted from the actual
physical column records and their independent analytic fallback draws. -/
theorem hkot_physical_noise_source_tail (k : Fin D) (l : J) (ψ : Fin D → QState (Fin D))
    (hψ : ∀ i, Normalized (ψ i))
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] Coord)
    (hD : Fintype.card J + 1 = D) :
    let γ := gkktHaarVectorLaw l
    let μ i := Measure.pi (fun _ : Fin N => gkktHaarMeasurementLaw (ψ i))
    (Measure.pi (fun i => (μ i).prod γ)).real
      {r : Fin D → (Fin N → QState (Fin D)) × QState J |
        40 < ‖hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
          (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))‖} ≤ 1 / 100 := by
  intro γ μ
  let F (r : Fin D → (Fin N → QState (Fin D)) × QState J) i :=
    hkotDirectionIn (ψ i) (e i) (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i))
  let T (z : Fin D → QState J) i := hkotDirectionIn (ψ i) (e i) (z i)
  let A := {c : Fin D → QState (Fin D) | 40 < ‖hkotColumnMatrix c‖}
  have hA : MeasurableSet A :=
    measurableSet_lt measurable_const hkot_column_matrix_continuous.norm.measurable
  have hF : Measurable F := Measurable.of_eval (fun i =>
    ((hkot_direction_in_measurable (ψ i) (e i)).comp
      (hkot_completed_direction_measurable (ψ i) (hψ i) (e i))).comp (measurable_pi_apply i))
  have hT : Measurable T := Measurable.of_eval (fun i =>
    (hkot_direction_in_measurable (ψ i) (e i)).comp (measurable_pi_apply i))
  let : IsProbabilityMeasure γ := ⟨gkkt_haar_vector_univ l⟩
  let : ∀ i, IsProbabilityMeasure (γ.map (hkotDirectionIn (ψ i) (e i))) := fun _ => inferInstance
  have hmapT : (Measure.pi (fun _ : Fin D => γ)).map T =
      Measure.pi (fun i => γ.map (hkotDirectionIn (ψ i) (e i))) :=
    Measure.pi_map_pi (fun i => (hkot_direction_in_measurable (ψ i) (e i)).aemeasurable)
  have hmapF : (Measure.pi (fun i => (μ i).prod γ)).map F =
      Measure.pi (fun i => γ.map (hkotDirectionIn (ψ i) (e i))) :=
    hkot_completed_columns_law k l ψ hψ e
  change (Measure.pi (fun i => (μ i).prod γ)).real (F ⁻¹' A) ≤ _
  rw [measureReal_def, ← Measure.map_apply hF hA, hmapF, ← hmapT, Measure.map_apply hT hA,
    ← measureReal_def]
  exact hkot_orthogonal_noise_source_tail l ψ e hD

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
