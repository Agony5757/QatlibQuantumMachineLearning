/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ControlledDecontrol
public import Qatlib.Foundations.Information.Statistics.BornMetrics.FiniteStats.MetricCore
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.RankOneTraceNormEquality

@[expose] public section

/-!
# Readout of an approximate preparation unitary

The tomography comparison in [TangWright2025], Sections 1 and 1.1, uses
a classical unitary estimate. We extract the designated column of the
estimate and restrict it to the good coordinates. Its norm estimates the
amplitude, and its normalization gives the estimated good-state projector.
Both readouts are invariant under the unknown global phase. The input
error below is the phase-aligned operator norm supplied by the cited
unitary-channel tomography comparison.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Foundations.BornMetrics.FiniteStats
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open scoped Matrix.Norms.L2Operator

/-- The unnormalized good part of the designated preparation column. -/
def preparationGoodColumn {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X : Matrix (Fin D) (Fin D) ℂ) : Fin D → ℂ :=
  fun i => if good i then X i start else 0

/-- The source amplitude is the Euclidean norm of the retained column. -/
theorem good_column_norm {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X : Matrix (Fin D) (Fin D) ℂ) :
    l2norm (preparationGoodColumn start good X) = preparationAmplitude start good X := by
  unfold l2norm preparationAmplitude preparationGoodMass
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases h : good i <;> simp [preparationGoodColumn, h]

/-- Restricting the prepared column to the good coordinates cannot
increase the difference beyond the operator-norm error. -/
theorem good_column_difference_le {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X Y : Matrix (Fin D) (Fin D) ℂ) :
    l2norm (preparationGoodColumn start good X - preparationGoodColumn start good Y) ≤ ‖X - Y‖ := by
  let Z := X - Y
  have hcol : Z *ᵥ ket start = fun i => Z i start := by
    have hket : ket start = Pi.single start (1 : ℂ) := by
      funext i
      simp [ket, Pi.single_apply]
    rw [hket, Matrix.mulVec_single_one]
    rfl
  have hrestrict :
      l2norm (preparationGoodColumn start good X - preparationGoodColumn start good Y) ≤
        l2norm (Z *ᵥ ket start) := by
    rw [hcol, l2norm, l2norm]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    cases h : good i
    · simp [preparationGoodColumn, h]
    · simp [preparationGoodColumn, h, Z]
  exact hrestrict.trans (by simpa only [l2norm_ket, mul_one] using l2norm_mulVec_le Z (ket start))

/-- The amplitude difference is at most the operator-norm error in the
preparation unitaries. -/
theorem preparation_amplitude_operator_error {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X Y : Matrix (Fin D) (Fin D) ℂ) :
    |preparationAmplitude start good Y - preparationAmplitude start good X| ≤ ‖X - Y‖ := by
  let x := preparationGoodColumn start good X
  let y := preparationGoodColumn start good Y
  rw [← good_column_norm, ← good_column_norm]
  have h : |‖toEuc y‖ - ‖toEuc x‖| ≤ ‖toEuc (x - y)‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  rw [norm_toEuc, norm_toEuc, norm_toEuc] at h
  exact h.trans (good_column_difference_le start good X Y)

/-- The Euclidean norm scales by the modulus of a complex scalar. -/
private theorem column_l2_smul {D : ℕ} (c : ℂ) (x : Fin D → ℂ) :
    l2norm (c • x) = ‖c‖ * l2norm x := by
  rw [← norm_toEuc, ← norm_toEuc]
  change ‖c • toEuc x‖ = ‖c‖ * ‖toEuc x‖
  exact norm_smul _ _

/-- At a positive amplitude, the amplitude times the source normalized
good vector gives back the unnormalized good part of the column. -/
private theorem amplitude_smul_good_vector {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X : Matrix (Fin D) (Fin D) ℂ) (ha : 0 < preparationAmplitude start good X) :
    (preparationAmplitude start good X : ℂ) • preparationGoodVector start good X =
      preparationGoodColumn start good X := by
  have hn : (preparationAmplitude start good X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  funext i
  by_cases h : good i
  · simp only [preparationGoodColumn, preparationGoodVector, Pi.smul_apply, smul_eq_mul, h, ite_true]
    field_simp
  · simp [preparationGoodColumn, preparationGoodVector, h]

/-- Normalizing two nonzero good columns introduces at most the factor
`2/a`, where `a` is the true preparation amplitude. -/
theorem preparation_good_vector_operator_error {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X Y : Matrix (Fin D) (Fin D) ℂ) (ha : 0 < preparationAmplitude start good X)
    (hb : 0 < preparationAmplitude start good Y) :
    l2norm (preparationGoodVector start good X - preparationGoodVector start good Y) ≤
      2 * ‖X - Y‖ / preparationAmplitude start good X := by
  let a := preparationAmplitude start good X
  let b := preparationAmplitude start good Y
  let u := preparationGoodVector start good X
  let v := preparationGoodVector start good Y
  let x := preparationGoodColumn start good X
  let y := preparationGoodColumn start good Y
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hA : (a : ℂ) • u = x := amplitude_smul_good_vector start good X ha
  have hB : (b : ℂ) • v = y := amplitude_smul_good_vector start good Y hb
  have hv : l2norm v = 1 := by
    rw [l2norm, preparationGoodVector_normalized start good Y hb, Real.sqrt_one]
  have hdecompose : u - v = (a : ℂ)⁻¹ • ((x - y) + ((b - a : ℝ) : ℂ) • v) := by
    rw [← hA, ← hB]
    funext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub]
    field_simp
    ring
  change l2norm (u - v) ≤ 2 * ‖X - Y‖ / a
  rw [hdecompose, column_l2_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  calc
    _ ≤ a⁻¹ * (l2norm (x - y) + l2norm (((b - a : ℝ) : ℂ) • v)) :=
      mul_le_mul_of_nonneg_left (l2norm_add_le _ _) (inv_nonneg.mpr ha.le)
    _ = a⁻¹ * (l2norm (x - y) + |b - a|) := by
      rw [column_l2_smul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ a⁻¹ * (‖X - Y‖ + ‖X - Y‖) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (good_column_difference_le start good X Y)
          (preparation_amplitude_operator_error start good X Y)) (inv_nonneg.mpr ha.le)
    _ = _ := by ring

/-- The trace distance of two normalized vector projectors is at most
the Euclidean distance of the corresponding vectors. -/
private theorem good_projector_trace_distance_le {D : ℕ} (u v : Fin D → ℂ)
    (hu : Normalized u) (hv : Normalized v) :
    (Matrix.vecMulVec u (star u) - Matrix.vecMulVec v (star v)).traceNorm / 2 ≤ l2norm (u - v) := by
  let M := Matrix.vecMulVec (u - v) (star u)
  let N := Matrix.vecMulVec v (star (u - v))
  have he : Matrix.vecMulVec u (star u) - Matrix.vecMulVec v (star v) = M + N := by
    ext i j
    simp only [M, N, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.add_apply, Pi.sub_apply,
      Pi.star_apply, star_sub]
    ring
  change (∑ i, ‖u i‖ ^ 2) = 1 at hu
  change (∑ i, ‖v i‖ ^ 2) = 1 at hv
  have hM : M.traceNorm = l2norm (u - v) := by
    dsimp only [M]
    rw [traceNorm_rankOne_eq]
    simp only [Complex.normSq_eq_norm_sq, hu, mul_one, l2norm]
  have hN : N.traceNorm = l2norm (u - v) := by
    dsimp only [N]
    rw [traceNorm_rankOne_eq]
    simp only [Complex.normSq_eq_norm_sq, hv, one_mul, l2norm]
  rw [he]
  have h := Matrix.traceNorm_add_le M N
  rw [hM, hN] at h
  linarith

/-- A phase-aligned unitary estimate with error at most `delta` gives an
amplitude estimate with additive error at most `delta`. The phase is
used only in the proof. -/
theorem tomography_amplitude_readout {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X Y : Matrix (Fin D) (Fin D) ℂ) (φ : ℂ) (hφ : ‖φ‖ = 1)
    (delta : ℝ) (hClose : ‖X - φ • Y‖ ≤ delta) :
    |preparationAmplitude start good Y - preparationAmplitude start good X| ≤ delta := by
  have h := preparation_amplitude_operator_error start good X (φ • Y)
  rw [preparation_amplitude_phase start good φ hφ] at h
  exact h.trans hClose

/-- If the tomography error is smaller than the true amplitude, the
estimated good state is well defined and has trace distance at most
`2*delta/a` from the true good state. Its density does not depend on the
unknown choice of global phase. -/
theorem tomography_amplification_readout {D : ℕ} (start : Fin D) (good : Fin D → Bool)
    (X Y : Matrix (Fin D) (Fin D) ℂ) (φ : ℂ) (hφ : ‖φ‖ = 1)
    (delta : ℝ) (hClose : ‖X - φ • Y‖ ≤ delta)
    (ha : 0 < preparationAmplitude start good X)
    (hd : delta < preparationAmplitude start good X) :
    0 < preparationAmplitude start good Y ∧
      (Matrix.vecMulVec (preparationGoodVector start good X)
          (star (preparationGoodVector start good X)) -
        Matrix.vecMulVec (preparationGoodVector start good Y)
          (star (preparationGoodVector start good Y))).traceNorm / 2 ≤
      2 * delta / preparationAmplitude start good X := by
  have hAmp := tomography_amplitude_readout start good X Y φ hφ delta hClose
  have hb : 0 < preparationAmplitude start good Y := by
    linarith [(abs_le.mp hAmp).1]
  have hb' : 0 < preparationAmplitude start good (φ • Y) := by
    rwa [preparation_amplitude_phase start good φ hφ]
  refine ⟨hb, ?_⟩
  have h := good_projector_trace_distance_le (preparationGoodVector start good X)
    (preparationGoodVector start good (φ • Y))
    (preparationGoodVector_normalized start good X ha)
    (preparationGoodVector_normalized start good (φ • Y) hb')
  rw [preparation_good_projector_phase start good φ hφ] at h
  exact h.trans ((preparation_good_vector_operator_error start good X (φ • Y) ha hb').trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hClose (by norm_num)) ha.le))

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
