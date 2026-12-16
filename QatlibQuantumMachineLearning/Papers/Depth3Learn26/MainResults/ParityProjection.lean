/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QatlibQuantumMachineLearning.Papers.Depth3Learn26.MainResults.Model
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Parity projections in quantum agnostic boosting

The register Hadamard transform identifies the paper's parity overlaps with coordinates in a
complex Euclidean space. Coordinate truncation gives the deterministic fidelity bound in
[ArunachalamDuttGheorghiuOliveira2026], Theorem 3.7, and the normalization estimate used in
Theorem 3.12. A threshold within a supplied sparse support gives the mass and ordering guarantees
used in Lemma A.4 and Corollary A.5.

The estimates begin with a residual-overlap promise, approximate coefficients, or a known
support, respectively. State preparation, measurement, and learning costs are outside this model.
See [arXiv:2509.14461v3](https://arxiv.org/abs/2509.14461v3).
-/

@[expose] public section

noncomputable section

open scoped BigOperators InnerProductSpace
open Qatlib.Papers.Depth3Learn26.MainResults

namespace Qatlib.Papers.Depth3Learn26.MainResults

/-- The paper's parity state is the corresponding column of the register Hadamard matrix. -/
private theorem parityState_eq_hadamard_column {n : ℕ} (s x : Cube n) :
    parityState s x = Qatlib.Foundations.PureStateMath.HadamardN n x s := by
  have hsign (t : Finset (Fin n)) :
      (∏ i ∈ t, if x i && s i then (-1 : ℂ) else 1) =
        (-1 : ℂ) ^ ∑ i ∈ t, (if s i then 1 else 0) * (if x i then 1 else 0) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, ih]
      cases s i <;> cases x i <;> simp
  have hsqrt : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
    clear hsign s x
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  rw [Qatlib.Foundations.PureStateMath.hadamardN_apply, hsign]
  unfold parityState phaseState parityFun signC
  rw [hsqrt, Complex.ofReal_pow, div_eq_inv_mul, inv_pow]
  congr 1
  rw [show (∑ i : Fin n, (if s i then 1 else 0) * (if x i then 1 else 0)) =
      parityDot s x from rfl]
  have hpow : (-1 : ℂ) ^ parityDot s x = (-1 : ℂ) ^ (parityDot s x % 2) := by
    conv_lhs => rw [← Nat.mod_add_div (parityDot s x) 2, pow_add, pow_mul]
    simp
  rw [hpow]
  have hm : parityDot s x % 2 < 2 := Nat.mod_lt _ (by decide)
  rcases (show parityDot s x % 2 = 0 ∨ parityDot s x % 2 = 1 by omega) with h | h
  · simp [h]
  · simp [h]

/-- The coefficients of a quantum state in the paper's parity basis. -/
def parityCoordinates {n : ℕ} (ψ : QVec n) : EuclideanSpace ℂ (Cube n) :=
  WithLp.toLp 2 (fun s => qInner (parityState s) ψ)

/-- Taking the parity overlaps preserves the Dirac inner product and squared Euclidean norm. -/
theorem parity_coordinates_isometric {n : ℕ} (ψ φ : QVec n) :
    ⟪parityCoordinates ψ, parityCoordinates φ⟫_ℂ = qInner ψ φ ∧
      ‖parityCoordinates ψ‖ ^ 2 = qNormSq ψ := by
  classical
  let U := (Qatlib.Foundations.PureStateMath.HadamardN n).conjTranspose
  have hU : U ∈ Matrix.unitaryGroup (Cube n) ℂ := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.star_mem (Qatlib.Foundations.PureStateMath.hadamardN_unitary n)
  have h (w : QVec n) (s : Cube n) : parityCoordinates w s = (U.mulVec w) s := by
    simp only [parityCoordinates, PiLp.toLp_apply, qInner, parityState_eq_hadamard_column,
      U, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  constructor
  · simp only [PiLp.inner_apply, h, RCLike.inner_apply']
    exact Qatlib.Foundations.PureStateMath.inner_applyGate hU ψ φ
  · simp only [EuclideanSpace.norm_sq_eq, h, ← Complex.normSq_eq_norm_sq]
    exact Qatlib.Foundations.PureStateMath.sum_normSq_mulVec_of_mem_unitaryGroup hU ψ

variable {ι : Type*} [Fintype ι]

/-- The unit vector in the direction of `u`, with zero mapped to zero. -/
def unitDirection (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  (↑‖u‖ : ℂ)⁻¹ • u

/-- A nonzero vector's unit direction has Euclidean norm one. -/
private theorem norm_unitDirection {u : EuclideanSpace ℂ ι} (hu : u ≠ 0) :
    ‖unitDirection u‖ = 1 := by
  rw [unitDirection, norm_smul, norm_inv, Complex.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

variable [DecidableEq ι]

/-- Orthogonal projection onto the coordinates in `T` in complex Euclidean space. -/
def retain (T : Finset ι) (u : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun i => if i ∈ T then u i else 0)

/-- The squared Euclidean norm of a coordinate projection is its retained mass. -/
private theorem norm_retain_sq (T : Finset ι) (u : EuclideanSpace ℂ ι) :
    ‖retain T u‖ ^ 2 = ∑ i ∈ T, ‖u i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, show T = Finset.univ.filter (· ∈ T) by simp,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T <;> simp [retain, hi]

/-- Orthogonal projection is a contraction in Euclidean norm. -/
private theorem norm_retain_le (T : Finset ι) (u : EuclideanSpace ℂ ι) :
    ‖retain T u‖ ≤ ‖u‖ := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
    (fun i _ _ => sq_nonneg ‖u i‖)
  rw [← norm_retain_sq, ← EuclideanSpace.norm_sq_eq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- A supported vector has the same overlap with the input and its coordinate projection. -/
private theorem inner_retain_right (T : Finset ι) (u b : EuclideanSpace ℂ ι)
    (hb : ∀ i ∉ T, b i = 0) :
    ⟪b, u⟫_ℂ = ⟪b, retain T u⟫_ℂ := by
  simp only [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ T
  · simp [retain, hi]
  · simp [retain, hi, hb i hi]

/-- Normalizing a nonzero parity projection yields fidelity exactly equal to its retained mass. -/
theorem projection_fidelity (T : Finset ι) (u : EuclideanSpace ℂ ι) (h : retain T u ≠ 0) :
    ‖⟪unitDirection (retain T u), u⟫_ℂ‖ ^ 2 = ∑ i ∈ T, ‖u i‖ ^ 2 := by
  have hs : ∀ i ∉ T, unitDirection (retain T u) i = 0 := by
    intro i hi
    simp [unitDirection, retain, hi]
  have hn : ‖(↑‖retain T u‖ : ℂ)‖ = ‖retain T u‖ :=
    Complex.norm_of_nonneg (norm_nonneg _)
  have hinner : ⟪retain T u, retain T u⟫_ℂ = (↑‖retain T u‖ : ℂ) ^ 2 :=
    inner_self_eq_norm_sq_to_K _
  rw [inner_retain_right T u _ hs, ← norm_retain_sq]
  rw [unitDirection, inner_smul_left, starRingEnd_apply, norm_mul, norm_star, norm_inv,
    hn, hinner, norm_pow, hn]
  have hp := norm_ne_zero_iff.mpr h
  congr 1
  field_simp

/-- If a comparator has small squared overlap with the residual, a nonzero projection retains
its squared overlap up to twice the square root of the residual-overlap bound. -/
private theorem overlap_sub_le_retain_sq (T : Finset ι) (u v : EuclideanSpace ℂ ι)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {ε : ℝ}
    (hr : ‖⟪v, u - retain T u⟫_ℂ‖ ^ 2 ≤ ε) :
    ‖⟪v, u⟫_ℂ‖ ^ 2 - 2 * Real.sqrt ε ≤ ‖retain T u‖ ^ 2 := by
  have hdiff : ‖⟪v, u⟫_ℂ‖ ≤ ‖⟪v, retain T u⟫_ℂ‖ + Real.sqrt ε := by
    have he : ‖⟪v, u - retain T u⟫_ℂ‖ ≤ Real.sqrt ε := by
      rw [← Real.sqrt_sq (norm_nonneg ⟪v, u - retain T u⟫_ℂ)]
      exact Real.sqrt_le_sqrt hr
    have ht := norm_add_le ⟪v, retain T u⟫_ℂ ⟪v, u - retain T u⟫_ℂ
    rw [← inner_add_right, add_comm (retain T u) (u - retain T u), sub_add_cancel] at ht
    linarith
  have hleft : ‖⟪v, u⟫_ℂ‖ ≤ 1 := by simpa [hu, hv] using norm_inner_le_norm v u
  have hright : ‖⟪v, retain T u⟫_ℂ‖ ≤ ‖retain T u‖ := by
    simpa [hv] using norm_inner_le_norm v (retain T u)
  have hp : ‖retain T u‖ ≤ 1 := (norm_retain_le T u).trans_eq hu
  have hprod := mul_nonneg (sub_nonneg.mpr (show ‖⟪v, u⟫_ℂ‖ - ‖retain T u‖ ≤
    Real.sqrt ε by linarith)) (add_nonneg (norm_nonneg ⟪v, u⟫_ℂ) (norm_nonneg (retain T u)))
  have hprod' := mul_nonneg (Real.sqrt_nonneg ε)
    (show 0 ≤ 2 - (‖⟪v, u⟫_ℂ‖ + ‖retain T u‖) by linarith)
  nlinarith

/-- The deterministic structure-learning guarantee. If every large comparator residual
admits an unused coordinate above a fixed mass threshold, a single set of heavy coordinates
controls all comparators. Its size is bounded by the reciprocal threshold and its unit
direction loses at most `2 * sqrt ε` in squared overlap. The initial heavy coordinate
ensures the output can be normalized. -/
theorem exists_sparse_projection_of_residual_progress
    (u : EuclideanSpace ℂ ι) (hu : ‖u‖ = 1) (C : Set (EuclideanSpace ℂ ι))
    (hC : ∀ v ∈ C, ‖v‖ = 1) {μ ε : ℝ} (hμ : 0 < μ)
    (hseed : ∃ i, μ ≤ ‖u i‖ ^ 2)
    (hprogress : ∀ (T : Finset ι) (v : EuclideanSpace ℂ ι), v ∈ C →
      ε ≤ ‖⟪v, u - retain T u⟫_ℂ‖ ^ 2 → ∃ i ∉ T, μ ≤ ‖u i‖ ^ 2) :
    ∃ T : Finset ι, (T.card : ℝ) ≤ 1 / μ ∧ (∀ i ∈ T, μ ≤ ‖u i‖ ^ 2) ∧
      (∀ i ∈ T, (u - retain T u) i = 0) ∧
      ‖unitDirection (retain T u)‖ = 1 ∧
      ∀ v ∈ C, ‖⟪v, u - retain T u⟫_ℂ‖ ^ 2 < ε ∧
        ‖⟪v, u⟫_ℂ‖ ^ 2 - 2 * Real.sqrt ε ≤ ‖⟪unitDirection (retain T u), u⟫_ℂ‖ ^ 2 := by
  let T := Finset.univ.filter fun i => μ ≤ ‖u i‖ ^ 2
  have hT (i : ι) : i ∈ T ↔ μ ≤ ‖u i‖ ^ 2 := by simp [T]
  have hmass : (T.card : ℝ) * μ ≤ ‖retain T u‖ ^ 2 := calc
    _ = ∑ _i ∈ T, μ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, ‖u i‖ ^ 2 := Finset.sum_le_sum fun i hi => (hT i).mp hi
    _ = _ := (norm_retain_sq T u).symm
  have hbound : ‖retain T u‖ ^ 2 ≤ 1 := by
    have h := (norm_retain_le T u).trans_eq hu
    simpa using pow_le_pow_left₀ (norm_nonneg _) h 2
  obtain ⟨i, hi⟩ := hseed
  have hne : retain T u ≠ 0 := by
    intro h
    have hcoord : u i = 0 := by simpa [retain, (hT i).mpr hi] using congrArg (fun w => w i) h
    simp [hcoord, not_le.mpr hμ] at hi
  refine ⟨T, (le_div_iff₀ hμ).mpr (hmass.trans hbound), fun i hi => (hT i).mp hi,
    fun i hi => by simp [retain, hi],
    norm_unitDirection hne, fun v hv => ?_⟩
  have hr : ‖⟪v, u - retain T u⟫_ℂ‖ ^ 2 < ε := by
    by_contra! hn
    obtain ⟨j, hj, hjμ⟩ := hprogress T v hv hn
    exact hj ((hT j).mpr hjμ)
  rw [projection_fidelity T u hne, ← norm_retain_sq]
  exact ⟨hr, overlap_sub_le_retain_sq T u v hu (hC v hv) hr.le⟩

/-- Normalizing any nonzero estimated coefficient vector supported on the learned coordinates
loses at most its squared Euclidean error from the fidelity of the exact projection. The
constant is one for every support size and error tolerance. -/
theorem fidelity_ge_projection_mass_sub_sq_error (T : Finset ι)
    (u b : EuclideanSpace ℂ ι) (hb : b ≠ 0) (hs : ∀ i ∉ T, b i = 0) :
    (∑ i ∈ T, ‖u i‖ ^ 2) - ‖retain T u - b‖ ^ 2 ≤ ‖⟪unitDirection b, u⟫_ℂ‖ ^ 2 := by
  have hs' : ∀ i ∉ T, unitDirection b i = 0 := by
    intro i hi
    simp [unitDirection, hs i hi]
  rw [inner_retain_right T u _ hs', ← norm_retain_sq]
  let p := retain T u
  let z := ⟪unitDirection b, p⟫_ℂ
  have hb' : b = (↑‖b‖ : ℂ) • unitDirection b := by
    have hn : (↑‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
    simp [unitDirection, smul_smul, hn]
  have hre : RCLike.re ⟪p, b⟫_ℂ = ‖b‖ * z.re := by
    rw [inner_re_symm (𝕜 := ℂ) p b, show ⟪b, p⟫_ℂ = (↑‖b‖ : ℂ) * z by
      conv_lhs => rw [hb']
      rw [inner_smul_left, Complex.conj_ofReal]]
    change ((↑‖b‖ : ℂ) * z).re = ‖b‖ * z.re
    simp [Complex.mul_re]
  change ‖p‖ ^ 2 - ‖p - b‖ ^ 2 ≤ ‖z‖ ^ 2
  rw [@norm_sub_sq ℂ, hre]
  have hz := mul_nonneg (norm_nonneg b) (sub_nonneg.mpr (Complex.re_le_norm z))
  nlinarith [sq_nonneg (‖b‖ - ‖z‖)]

/-- Thresholding within a supported unit comparator's Fourier support yields the mass,
ordering, and minimum coefficient guarantees of sparse truncation. The omitted mass is
bounded within the supplied support. -/
theorem exists_threshold_support (u v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1)
    (S : Finset ι) (hs : ∀ i ∉ S, v i = 0) {K : ℕ} (hK : 0 < K)
    (hcard : S.card ≤ K) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A ⊆ S, A.card ≤ K ∧
      ‖⟪v, u⟫_ℂ‖ ^ 2 - ε ≤ ∑ i ∈ A, ‖u i‖ ^ 2 ∧
      (∀ i ∈ A, ∀ j ∈ S \ A, ‖u j‖ ^ 2 ≤ ‖u i‖ ^ 2) ∧
      (∀ i ∈ A, ε / K ≤ ‖u i‖ ^ 2) ∧
      (∑ i ∈ S \ A, ‖u i‖ ^ 2) ≤ ε := by
  let A := S.filter fun i => ε / (K : ℝ) ≤ ‖u i‖ ^ 2
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hA (i : ι) (hi : i ∈ A) : ε / (K : ℝ) ≤ ‖u i‖ ^ 2 :=
    (Finset.mem_filter.mp hi).2
  have hout (i : ι) (hi : i ∈ S \ A) : ‖u i‖ ^ 2 ≤ ε / (K : ℝ) := by
    obtain ⟨his, hia⟩ := Finset.mem_sdiff.mp hi
    exact le_of_lt (lt_of_not_ge fun h => hia (Finset.mem_filter.mpr ⟨his, h⟩))
  have hc : ((S \ A).card : ℝ) ≤ K :=
    Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hcard)
  have hk : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have htail : (∑ i ∈ S \ A, ‖u i‖ ^ 2) ≤ ε := calc
    _ ≤ ∑ _i ∈ S \ A, ε / (K : ℝ) := Finset.sum_le_sum hout
    _ ≤ (K : ℝ) * (ε / (K : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = ε := by field_simp
  have hinner : ‖⟪v, u⟫_ℂ‖ ≤ ‖retain S u‖ := by
    rw [inner_retain_right S u v hs]
    simpa [hv] using norm_inner_le_norm v (retain S u)
  have hmass := pow_le_pow_left₀ (norm_nonneg _) hinner 2
  rw [norm_retain_sq, ← Finset.sum_sdiff hAS] at hmass
  exact ⟨A, hAS, (Finset.card_le_card hAS).trans hcard, by linarith,
    fun i hi j hj => (hout j hj).trans (hA i hi), hA, htail⟩

/-- Any retained set containing the threshold support yields a normalized projection with
squared fidelity at least the comparator fidelity minus the omitted mass budget. -/
theorem sparse_projection_fidelity
    (u v : EuclideanSpace ℂ ι) (hv : ‖v‖ = 1) (S : Finset ι)
    (hs : ∀ i ∉ S, v i = 0) {K : ℕ} (hK : 0 < K) (hcard : S.card ≤ K)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A ⊆ S, A.card ≤ K ∧ ∀ Y : Finset ι, A ⊆ Y → retain Y u ≠ 0 →
      ‖⟪v, u⟫_ℂ‖ ^ 2 - ε ≤ ‖⟪unitDirection (retain Y u), u⟫_ℂ‖ ^ 2 := by
  obtain ⟨A, hAS, hAc, hm, _, _, _⟩ := exists_threshold_support u v hv S hs hK hcard hε
  refine ⟨A, hAS, hAc, fun Y hAY hn => ?_⟩
  rw [projection_fidelity Y u hn]
  exact hm.trans (Finset.sum_le_sum_of_subset_of_nonneg hAY fun i _ _ => sq_nonneg ‖u i‖)

end Qatlib.Papers.Depth3Learn26.MainResults
