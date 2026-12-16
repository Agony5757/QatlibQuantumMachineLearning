/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AmplificationLowerBound
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

@[expose] public section

/-!
# Amplitude and dimension ranges of the forward amplification lower bound

In [TangWright2025], Problem 1.1, the good state can vary even at amplitude
one. Two distinct good basis outputs therefore force at least one query
for every positive promise threshold up to one. This fills the bounded
parameter regimes outside the hard-instance proof of Theorem 1.4 when
the good subspace has dimension at least two. With only one good basis
vector the target density is fixed.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.AmpInvReqTang26.AccessModel

section GoodBasis

variable {I : Type} [Fintype I] [DecidableEq I]

/-- A column that is a good computational basis state has amplitude
one and that basis state as its normalized good component. -/
private theorem good_basis_preparation (X : Matrix I I ℂ) (start j : I)
    (good : I → Bool) (hj : good j = true)
    (hColumn : ∀ i, X i start = Qatlib.Foundations.PureStateMath.Ket j i) :
    preparationAmplitude start good X = 1 ∧
      preparationGoodVector start good X = Qatlib.Foundations.PureStateMath.Ket j := by
  have ha : preparationAmplitude start good X = 1 := by
    unfold preparationAmplitude preparationGoodMass
    rw [Finset.sum_eq_single j]
    · simp [hj, hColumn]
    · intro i _ hi
      simp [hColumn, ket_ne hi]
    · simp
  refine ⟨ha, ?_⟩
  funext i
  by_cases hi : i = j
  · subst i
    simp [preparationGoodVector, ha, hj, hColumn]
  · simp [preparationGoodVector, ha, hColumn, ket_ne hi]

/-- The absolute real part of a diagonal entry is bounded by the trace norm. -/
private theorem diagonal_abs_le_trace_norm (M : Matrix I I ℂ) (i : I) :
    |(M i i).re| ≤ M.traceNorm := by
  have htrace : ((Mᴴ * M).trace).re = ∑ j, ∑ k, ‖M k j‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hentry : ‖M i i‖ ^ 2 ≤ ((Mᴴ * M).trace).re := by
    rw [htrace]
    calc
      ‖M i i‖ ^ 2 ≤ ∑ k, ‖M k i‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : I => ‖M k i‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      _ ≤ ∑ j, ∑ k, ‖M k j‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : I => ∑ k : I, ‖M k j‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact (Complex.abs_re_le_norm _).trans
    ((sq_le_sq₀ (norm_nonneg _) (Matrix.traceNorm_nonneg _)).mp
      (hentry.trans (hilbertSchmidt_le_traceNorm_sq M)))

/-- At amplitude one, identity and a basis swap can prepare two different
good states. A single oracle-independent output cannot be within the
required trace distance of both. -/
theorem not_solves_amplification_zero {A : Type} [Fintype A] [DecidableEq A]
    (Alg : PreparationAlgorithm I A) (aStar : ℝ) (ha : aStar ≤ 1)
    (hstart : Alg.goodData Alg.start = true) (j : I) (hne : Alg.start ≠ j)
    (hj : Alg.goodData j = true) : ¬ SolvesAmplification Alg 0 aStar := by
  intro hsolve
  let Y : Matrix I I ℂ := 1
  let swap := Equiv.swap Alg.start j
  let X := permMatrix swap
  have hs : Function.Involutive (swap : I → I) := fun i => swap.symm_apply_apply i
  have hX : Xᴴ * X = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (permMatrix_unitary hs)
  have hY : Yᴴ * Y = 1 := by simp [Y]
  obtain ⟨hYa, hYv⟩ := good_basis_preparation Y Alg.start Alg.start Alg.goodData hstart
    (fun i => by simp [Y, Matrix.one_apply, Qatlib.Foundations.PureStateMath.Ket])
  obtain ⟨hXa, hXv⟩ := good_basis_preparation X Alg.start j Alg.goodData hj
    (fun i => by simp [X, swap, permMatrix, Qatlib.Foundations.PureStateMath.Ket])
  have hZeroRun : preparationOutput Alg X 0 = preparationOutput Alg Y 0 := rfl
  have hYclose := hsolve Y hY (by rwa [hYa]) (by rw [hYa]; norm_num)
  have hXclose := hsolve X hX (by rwa [hXa]) (by rw [hXa]; norm_num)
  rw [hZeroRun, hXv] at hXclose
  rw [hYv] at hYclose
  let ρ := preparationOutput Alg Y 0
  let e₀ := Qatlib.Foundations.PureStateMath.Ket Alg.start
  let e₁ := Qatlib.Foundations.PureStateMath.Ket j
  change (ρ - Matrix.vecMulVec e₀ (star e₀)).traceNorm / 2 ≤ 0.01 at hYclose
  change (ρ - Matrix.vecMulVec e₁ (star e₁)).traceNorm / 2 ≤ 0.01 at hXclose
  have hYentry := diagonal_abs_le_trace_norm (ρ - Matrix.vecMulVec e₀ (star e₀)) Alg.start
  have hXentry := diagonal_abs_le_trace_norm (ρ - Matrix.vecMulVec e₁ (star e₁)) Alg.start
  have h₀ : |(ρ Alg.start Alg.start).re - 1| ≤
      (ρ - Matrix.vecMulVec e₀ (star e₀)).traceNorm := by
    simpa [e₀, Matrix.sub_apply, Complex.sub_re, Matrix.vecMulVec_apply] using hYentry
  have h₁ : |(ρ Alg.start Alg.start).re| ≤
      (ρ - Matrix.vecMulVec e₁ (star e₁)).traceNorm := by
    simpa [e₁, Matrix.sub_apply, Complex.sub_re, Matrix.vecMulVec_apply, ket_ne hne] using hXentry
  linarith only [hYclose, hXclose, (abs_le.mp h₀).1, (abs_le.mp h₁).2]

/-- If the good subspace has just the designated basis vector, the ideal
good density is fixed on all positive-amplitude inputs. The basis state
then solves amplification with zero queries for any promise threshold. -/
theorem exists_zero_query_single_good_amplifier (start : I) (good : I → Bool)
    (hgood : ∀ i, good i = decide (i = start)) (aStar : ℝ) :
    ∃ Alg : PreparationAlgorithm I (Fin 1),
      Alg.start = start ∧ Alg.goodData = good ∧ SolvesAmplification Alg 0 aStar := by
  let Alg : PreparationAlgorithm I (Fin 1) := {
    start := start
    goodData := good
    init := Qatlib.Foundations.PureStateMath.Ket (start, 0)
    hinit := normalized_ket (start, 0)
    step := fun _ => 1
    hstep := by simp
    value := fun _ => 0 }
  refine ⟨Alg, rfl, rfl, ?_⟩
  intro X _ _ ha
  let v := preparationGoodVector start good X
  let e := Qatlib.Foundations.PureStateMath.Ket start
  have hv0 (i : I) (hi : i ≠ start) : v i = 0 := by simp [v, preparationGoodVector, hgood, hi]
  have hn : (∑ i, ‖v i‖ ^ 2) = 1 := preparationGoodVector_normalized start good X ha
  rw [Finset.sum_eq_single start] at hn
  · have hv1 : v start * star (v start) = 1 := by
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hn]
      norm_num
    have hprojector : Matrix.vecMulVec v (star v) = Matrix.vecMulVec e (star e) := by
      ext i j
      by_cases hi : i = start <;> by_cases hj : j = start
      · simpa [hi, hj, e, Matrix.vecMulVec_apply] using hv1
      · simp [Matrix.vecMulVec_apply, hv0 j hj, e, ket_ne hj]
      · simp [Matrix.vecMulVec_apply, hv0 i hi, e, ket_ne hi]
      · simp [Matrix.vecMulVec_apply, hv0 i hi, e, ket_ne hi]
    have hout : preparationOutput Alg X 0 = Matrix.vecMulVec e (star e) := by
      ext i j
      simp [preparationOutput, preparationRun, Alg, e, Matrix.vecMulVec_apply,
        Qatlib.Foundations.PureStateMath.Ket]
    change (preparationOutput Alg X 0 - Matrix.vecMulVec v (star v)).traceNorm / 2 ≤ 0.01
    rw [hout, hprojector, sub_self, Matrix.traceNorm_zero]
    norm_num
  · intro i _ hi
    simp [hv0 i hi]
  · simp

end GoodBasis

/-- In the source flag encoding at total dimension two, the good
subspace is one-dimensional and amplification needs zero queries. -/
theorem exists_zero_query_source_amplifier_dim_two (aStar : ℝ) :
    ∃ Alg : PreparationAlgorithm (Fin 2) (Fin 1),
      Alg.start = 0 ∧ Alg.goodData = (fun i => decide (i.val < 1)) ∧ SolvesAmplification Alg 0 aStar := by
  apply exists_zero_query_single_good_amplifier (0 : Fin 2) (fun i => decide (i.val < 1)) _ aStar
  intro i
  have hi : i.val < 1 ↔ i = 0 := by
    rw [Fin.ext_iff]
    change i.val < 1 ↔ i.val = 0
    omega
  exact Bool.decide_congr hi

/-- **Theorem 1.4** of [TangWright2025] for every positive amplitude
promise through one and every oracle dimension of the form `2*d` with
at least two good basis states. Away from the hard-instance regime,
requiring one query suffices to prove the bound with a uniform constant. -/
theorem forward_amplification_lower_bound_full_promise :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d anc : ℕ) (aStar : ℝ) (n : ℕ)
        (Alg : PreparationAlgorithm (Fin (2 * d)) (Fin anc)) (hd : 1 < d),
        0 < aStar → aStar ≤ 1 →
        Alg.start = (⟨0, by omega⟩ : Fin (2 * d)) →
        Alg.goodData = (fun i => decide (i.val < d)) →
        SolvesAmplification Alg n aStar →
        c * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ (n : ℝ) := by
  obtain ⟨k, C, hk, _, hFixed⟩ := theorem1_4_forward_amplification
  let M : ℝ := max (8 * C) 64
  have hM : 0 < M := (show (0 : ℝ) < 64 by norm_num).trans_le (le_max_right _ _)
  refine ⟨min k (1 / M), lt_min hk (by positivity), ?_⟩
  intro d anc aStar n Alg hd ha hOne hstart hgood hSolve
  by_cases hHard : aStar < 0.125 ∧ 8 * C < ((2 * d : ℕ) : ℝ)
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hFixed d anc aStar n Alg (by omega) ha hHard.1 hHard.2 hstart hgood hSolve)
  have hStart : Alg.goodData Alg.start = true := by simp [hstart, hgood, show 0 < d by omega]
  let j : Fin (2 * d) := ⟨1, by omega⟩
  have hj : Alg.goodData j = true := by simp [hgood, j, hd]
  have hne : Alg.start ≠ j := by simp [hstart, j, Fin.ext_iff]
  have hn : 1 ≤ n := by
    by_contra h
    have hz : n = 0 := by omega
    exact not_solves_amplification_zero Alg aStar hOne hStart j hne hj (hz ▸ hSolve)
  have hMin : min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) ≤ M := by
    rcases le_or_gt ((2 * d : ℕ) : ℝ) (8 * C) with hsmall | hlarge
    · exact (min_le_left _ _).trans (hsmall.trans (le_max_left _ _))
    · have ha' : 0.125 ≤ aStar := le_of_not_gt fun hlt => hHard ⟨hlt, hlarge⟩
      have hInv : 1 / aStar ^ 2 ≤ 1 / (0.125 : ℝ) ^ 2 :=
        one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) ha' 2)
      have hInv' : 1 / aStar ^ 2 ≤ 64 := by
        convert hInv using 1
        norm_num
      exact (min_le_right _ _).trans (hInv'.trans (le_max_right _ _))
  calc
    _ ≤ (1 / M) * min ((2 * d : ℕ) : ℝ) (1 / aStar ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ (1 / M) * M := mul_le_mul_of_nonneg_left hMin (by positivity)
    _ = 1 := by field_simp
    _ ≤ (n : ℝ) := by exact_mod_cast hn

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
