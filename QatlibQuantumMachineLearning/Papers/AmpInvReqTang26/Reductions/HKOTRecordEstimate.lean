/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnGood
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTColumnAssemble
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTSvdRound

@[expose] public section

/-!
# Rounding the actual column estimates on the good record event

In the proof of Theorem 2.1 of
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2),
independent pure-state estimates are assembled, then rounded by SVD.
The top-vector estimates use only their records. The input-aligned
representatives and the Haar completions enter the pointwise proof on
the joint good event.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory MeasureTheory.Measure Matrix InnerProductSpace Submodule ContinuousLinearMap
open scoped InnerProductSpace Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge (normalized_iff_norm_toEuclidean_fromVec)

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {D N : ℕ} {J : Type} [Fintype J] [DecidableEq J]

local notation "Vec" => EuclideanSpace ℂ (Fin D)
local notation "Rec" => (Fin N → QState (Fin D))
local notation "Mat" => Matrix (Fin D) (Fin D) ℂ

/-- The chosen unit top vector of the actual recorded operator, using a fixed basis
vector to witness the nonempty unit sphere. -/
def hkotRecordTopVector (k : Fin D) (r : Rec) : Vec :=
  Classical.choose (hkot_top_eigenvector_exists (gkktEstimate r) (gkkt_estimate_symmetric r)
    (WithLp.toLp 2 (Ket k)) ((normalized_iff_norm_toEuclidean_fromVec (Ket k)).mp (normalized_ket k)))

/-- The actual estimate-only top vector differs from the analyzed representative by
a unit phase on the simple-top event. -/
theorem hkot_record_top_phase (k : Fin D) (ψ : QState (Fin D)) (hψ : Normalized ψ)
    (g : HkotGoodRecord ψ N) :
    let v : Vec := hkotGoodTop (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
      (hkotGoodRecordOperator ψ g)
    ∃ c : ℂ, ‖c‖ = 1 ∧ hkotRecordTopVector k g.val = c • v := by
  intro v
  let u : Vec := WithLp.toLp 2 (Ket k)
  have hu : ‖u‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec (Ket k)).mp (normalized_ket k)
  let w := hkotRecordTopVector k g.val
  have hw : ‖w‖ = 1 := by
    obtain ⟨lam, h, _, _⟩ := Classical.choose_spec
      (hkot_top_eigenvector_exists (gkktEstimate g.val) (gkkt_estimate_symmetric g.val) u hu)
    exact h
  have hv : ‖v‖ = 1 := (hkot_good_top_spec (WithLp.toLp 2 ψ : Vec)
    ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ) (hkotGoodRecordOperator ψ g)).1
  have hp : rankOne ℂ w w = rankOne ℂ v v :=
    hkot_top_projector_on_good (WithLp.toLp 2 ψ) ((normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ)
      (hkotGoodRecordOperator ψ g) u hu
  have ha := congrArg (fun A : Vec →L[ℂ] Vec => A w) hp
  have hself : inner ℂ w w = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hw, RCLike.ofReal_one, one_pow]
  rw [rankOne_apply, rankOne_apply, hself, one_smul] at ha
  have heq : w = inner ℂ v w • v := ha
  refine ⟨inner ℂ v w, ?_, heq⟩
  have hn := congrArg (fun x : Vec => ‖x‖) heq
  simpa only [hw, norm_smul, hv, mul_one] using hn.symm

omit [DecidableEq J] in
/-- On the same jointly good physical record, the actual spectral estimate matrix is within
the source square-root error of the oracle up to a diagonal unitary. -/
theorem hkot_record_matrix_aligned (k : Fin D) (ψ : Fin D → QState (Fin D))
    (hψ : ∀ i, Normalized (ψ i)) (hZ : hkotColumnMatrix ψ ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (r : Fin D → Rec × QState J) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : ε₀ < 1)
    (hgood : ∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε₀ / 2)
    (hW : ‖hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
      (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))‖ ≤ 40) :
    let Z := hkotColumnMatrix ψ
    let U := hkotColumnMatrix (fun i => WithLp.ofLp (hkotRecordTopVector k (r i).1))
    ∃ phase : Fin D → ℂ, (∀ i, ‖phase i‖ = 1) ∧
      ‖U - Z * diagonal phase‖ ≤ 41 * Real.sqrt ε₀ := by
  classical
  intro Z U
  let w (i : Fin D) : Vec := WithLp.toLp 2 (ψ i)
  have hw (i : Fin D) : ‖w i‖ = 1 := (normalized_iff_norm_toEuclidean_fromVec (ψ i)).mp (hψ i)
  have hsmall : Real.sqrt ε₀ / 2 < 1 / 2 := by
    have h := Real.sqrt_lt_sqrt hε₀ hε₁
    rw [Real.sqrt_one] at h
    linarith
  let g (i : Fin D) : HkotGoodRecord (ψ i) N := ⟨(r i).1, (hgood i).trans_lt hsmall⟩
  let v (i : Fin D) : Vec := hkotGoodTop (w i) (hw i) (hkotGoodRecordOperator (ψ i) (g i))
  let ε (i : Fin D) := hkotRecordInfidelity (ψ i) (hψ i) (r i).1
  let y (i : Fin D) := hkotDirectionIn (ψ i) (e i) (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i))
  let P := hkotColumnMatrix (fun i => WithLp.ofLp (v i))
  let W := hkotColumnMatrix y
  have hinf (i : Fin D) : ε i = 1 - ‖inner ℂ (w i) (v i)‖ ^ 2 := by
    unfold ε hkotRecordInfidelity
    rw [dite_eq_left (show hkotRecordError (ψ i) (r i).1 < 1 / 2 from (g i).property)]
  have hlocal (i : Fin D) : 0 ≤ ε i ∧ ε i ≤ ε₀ := by
    have hs := hkot_good_top_spec (w i) (hw i) (hkotGoodRecordOperator (ψ i) (g i))
    constructor
    · rw [hinf, ← hkot_residual_norm_sq (w i) (v i) (hw i) hs.1]
      exact sq_nonneg _
    · rw [hinf]
      have he := (hkot_good_top_positive (w i) (hw i)
        (hkotGoodRecordOperator (ψ i) (g i))).2
      exact hkot_raw_top_vector_infidelity (gkktEstimate (r i).1) (w i) (v i) _ ε₀
        (hw i) hs.1 hε₀ hε₁.le he hs.2.2.2 (hgood i)
  have hentry i j : P i j = (Real.sqrt (1 - ε j) : ℂ) * Z i j +
        (Real.sqrt (ε j) : ℂ) * W i j := by
    have hv : v j = (Real.sqrt (1 - ε j) : ℂ) • w j +
        (Real.sqrt (ε j) : ℂ) • (WithLp.toLp 2 (y j) : Vec) :=
      hkot_good_completed_decomposition (ψ j) (hψ j) (e j) (g j) (r j).2
    exact congrArg (fun a : Vec => a i) hv
  have herr : ‖P - Z‖ ≤ 41 * Real.sqrt ε₀ := by
    have h := hkot_column_expansion_norm Z P W hZ ε ε₀ 40 hε₀ hε₁.le (by norm_num) hlocal hW hentry
    norm_num at h
    exact h
  have hphase (j : Fin D) : ∃ c : ℂ, ‖c‖ = 1 ∧ hkotRecordTopVector k (r j).1 = c • v j :=
    hkot_record_top_phase k (ψ j) (hψ j) (g j)
  choose c hc hv using hphase
  let Φ := diagonal c
  have hΦ : Φ ∈ Matrix.unitaryGroup (Fin D) ℂ := diagonal_mem_unitaryGroup c hc
  have hU : U = P * Φ := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact (congrArg (fun a : Vec => a i) (hv j)).trans (mul_comm _ _)
  refine ⟨c, hc, ?_⟩
  change ‖U - Z * Φ‖ ≤ _
  rw [hU, ← sub_mul, CStarRing.norm_mul_mem_unitary _ hΦ]
  exact herr

omit [DecidableEq J] in
/-- Source SVD rounding on a jointly good record doubles the column error, uniformly
over the unknown alignment phases. -/
theorem hkot_record_matrix_rounded (k : Fin D) (ψ : Fin D → QState (Fin D))
    (hψ : ∀ i, Normalized (ψ i)) (hZ : hkotColumnMatrix ψ ∈ Matrix.unitaryGroup (Fin D) ℂ)
    (e : ∀ i, (ℂ ∙ (WithLp.toLp 2 (ψ i) : Vec))ᗮ ≃ₗᵢ[ℂ] EuclideanSpace ℂ J)
    (r : Fin D → Rec × QState J) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hε₁ : ε₀ < 1)
    (hgood : ∀ i, hkotRecordError (ψ i) (r i).1 ≤ Real.sqrt ε₀ / 2)
    (hW : ‖hkotColumnMatrix (fun i => hkotDirectionIn (ψ i) (e i)
      (hkotCompletedDirection (ψ i) (hψ i) (e i) (r i)))‖ ≤ 40) :
    let Z := hkotColumnMatrix ψ
    let U := hkotColumnMatrix (fun i => WithLp.ofLp (hkotRecordTopVector k (r i).1))
    ∃ R : Mat, R ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
      (∀ X ∈ Matrix.unitaryGroup (Fin D) ℂ, ‖U - R‖ ≤ ‖U - X‖) ∧
      ∃ phase : Fin D → ℂ, (∀ i, ‖phase i‖ = 1) ∧
        ‖R - Z * diagonal phase‖ ≤ 82 * Real.sqrt ε₀ := by
  intro Z U
  obtain ⟨R, hR, hSvd⟩ := hkot_svd_unitary_rounding U
  obtain ⟨phase, hphase, hA⟩ := hkot_record_matrix_aligned k ψ hψ hZ e r hε₀ hε₁ hgood hW
  refine ⟨R, hR, fun X hX => (hSvd X hX).1, phase, hphase, ?_⟩
  have h := (hSvd (Z * diagonal phase) (mul_mem hZ (diagonal_mem_unitaryGroup phase hphase))).2
  linarith only [h, hA]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
