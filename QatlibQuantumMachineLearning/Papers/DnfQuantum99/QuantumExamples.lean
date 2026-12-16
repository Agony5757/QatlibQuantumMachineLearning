/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Query.LowerBounds.QueryComplexity.DegreeMethod.DegreeVariableDependence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-!
# Uniform quantum examples and heavy Fourier coefficients

We formalize [BshoutyJackson1999], Sections 3 and 5
([locked manuscript](https://research.duq.edu/mathcs/_jackson/quantex.pdf)).
The Boolean cube uses the library character convention in which a true coordinate
represents input bit zero. The label uses false for label bit zero and true for label
bit one, so its signed value is `(-1)^b`.

The example source is given as a coherent state, and Walsh transformation is expressed
by its matrix entries. The probability calculations cover the labelled Fourier outcome
and independent repetitions. The DNF-specific heavy parity guarantee, the classical
estimator's accuracy, and the final boosting procedure are separate inputs or results.
-/

namespace Qatlib.Papers.DnfQuantum99

open scoped BigOperators
open Qatlib.Concepts.ShadowModels.BooleanCubeFourier (cubeChar)
open Qatlib.Concepts.QueryComplexity.DegreeMethod.DegreeVariableDependence

/-- Data points on the Boolean cube. -/
abbrev Cube (n : ℕ) := Fin n → Bool

/-- The signed label encoded by a query response bit. -/
def labelSign (b : Bool) : ℝ := if b then -1 else 1

/-- Multiplication by a signed bit plane is reversible XOR on the label. -/
theorem label_sign_xor (a b : Bool) : labelSign (a ^^ b) = labelSign a * labelSign b := by
  cases a <;> cases b <;> norm_num [labelSign]

/-- Uniform coherent example amplitudes on the graph of the concept. -/
def uniformExample {n : ℕ} (f : Cube n → Bool) (x : Cube n) (b : Bool) : ℝ :=
  if b = f x then (Real.sqrt ((2 : ℝ) ^ n))⁻¹ else 0

/-- The squared amplitudes of a uniform example sum to one. -/
theorem uniform_example_normalized {n : ℕ} (f : Cube n → Bool) :
    ∑ x, ∑ b : Bool, (uniformExample f x b) ^ 2 = 1 := by
  have hbit (x : Cube n) :
      ∑ b : Bool, (uniformExample f x b) ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    cases h : f x <;>
      simp [uniformExample, h, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (2 : ℝ) ^ n)]
  simp only [hbit, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- The paper's normalized uniform Fourier coefficient of the signed concept. -/
def fourierCoeff {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n)) : ℝ :=
  uniformFourierCoeff s (fun x => labelSign (f x))

/-- Joint Walsh amplitude for character address `s` and output label bit `b`. Only
the input label `f x` has nonzero amplitude at each data address. -/
def fourierExampleAmplitude {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n)) (b : Bool) : ℝ :=
  ∑ x, uniformExample f x (f x) *
    ((cubeChar s x * (if b then labelSign (f x) else 1)) /
      (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt 2))

/-- The output with label bit one has amplitude equal to the coefficient divided by
the square root of two. This calculation retains the input and label normalizations. -/
theorem fourier_example_amplitude_true {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n)) :
    fourierExampleAmplitude f s true = fourierCoeff f s / Real.sqrt 2 := by
  have hN : 0 < (2 : ℝ) ^ n := by positivity
  have hNs : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hroot : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n := by
    rw [← pow_two, Real.sq_sqrt hN.le]
  unfold fourierExampleAmplitude fourierCoeff uniformFourierCoeff
  rw [mul_comm (((2 : ℝ) ^ n)⁻¹), Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  simp only [uniformExample, eq_self, ite_true]
  calc
    _ = (cubeChar s x * labelSign (f x)) /
        ((Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) * Real.sqrt 2) := by
      field_simp [hNs, h2]
    _ = _ := by rw [hroot]; ring

/-- The joint Born probability for the character index and output label bit one. -/
def labelledProbability {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n)) : ℝ :=
  fourierExampleAmplitude f s true ^ 2

/-- QSAMP returns the marked character with its squared Fourier weight divided by two. -/
theorem labelled_probability_eq {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n)) :
    labelledProbability f s = fourierCoeff f s ^ 2 / 2 := by
  rw [labelledProbability, fourier_example_amplitude_true, div_pow, Real.sq_sqrt (by norm_num)]

/-- A signed Boolean concept has total squared uniform Fourier weight one. -/
theorem sum_fourier_coeff_sq {n : ℕ} (f : Cube n → Bool) :
    ∑ s, fourierCoeff f s ^ 2 = 1 := by
  have hval (x : Cube n) : labelSign (f x) ^ 2 = 1 := by
    cases f x <;> norm_num [labelSign]
  have hN : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h := sum_sq_eq_mul_sum_uniformFourierCoeff_sq (fun x => labelSign (f x))
  simp only [hval, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  exact mul_left_cancel₀ hN (by simpa [fourierCoeff] using h.symm)

/-- Each labelled outcome has probability at most one half. -/
theorem labelled_probability_le_half {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n)) :
    labelledProbability f s ≤ 1 / 2 := by
  have h : fourierCoeff f s ^ 2 ≤ ∑ t, fourierCoeff f t ^ 2 :=
    Finset.single_le_sum (fun t _ => sq_nonneg (fourierCoeff f t)) (Finset.mem_univ s)
  rw [sum_fourier_coeff_sq] at h
  rw [labelled_probability_eq]
  linarith

/-- Parseval bounds the number of coefficients above any nonnegative threshold. -/
theorem heavy_coefficient_count {n : ℕ} (f : Cube n → Bool) (τ : ℝ) (hτ : 0 ≤ τ) :
    ((Finset.univ.filter (fun s => τ ≤ |fourierCoeff f s|)).card : ℝ) * τ ^ 2 ≤ 1 := by
  let heavy := Finset.univ.filter (fun s => τ ≤ |fourierCoeff f s|)
  calc
    _ = ∑ _s ∈ heavy, τ ^ 2 := by simp [heavy]
    _ ≤ ∑ s ∈ heavy, fourierCoeff f s ^ 2 := by
      apply Finset.sum_le_sum
      intro s hs
      have hb := (Finset.mem_filter.mp hs).2
      simpa only [sq_abs] using pow_le_pow_left₀ hτ hb 2
    _ ≤ ∑ s, fourierCoeff f s ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = 1 := sum_fourier_coeff_sq f

/-- An independent run sequence misses a character no more often than the corresponding
exponential bound. The one-run probability and count determine the confidence. -/
theorem miss_probability_le (p : ℝ) (runs : ℕ) (hp : p ≤ 1) :
    (1 - p) ^ runs ≤ Real.exp (-(runs : ℝ) * p) := by
  have hle : 1 - p ≤ Real.exp (-p) := by
    simpa [sub_eq_add_neg, add_comm] using (Real.add_one_le_exp (-p))
  calc
    _ ≤ (Real.exp (-p)) ^ runs := pow_le_pow_left₀ (sub_nonneg.mpr hp) hle runs
    _ = _ := by rw [← Real.exp_nat_mul, mul_neg, neg_mul]

/-- Repeated labelled samples pick any coefficient of magnitude at least `τ` except
with probability at most `exp(-runs * τ² / 2)`, under the independent-run model. -/
theorem heavy_coefficient_miss_le {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n))
    (τ : ℝ) (runs : ℕ) (hτ : 0 ≤ τ) (hheavy : τ ≤ |fourierCoeff f s|) :
    (1 - labelledProbability f s) ^ runs ≤ Real.exp (-(runs : ℝ) * τ ^ 2 / 2) := by
  have hs : τ ^ 2 ≤ fourierCoeff f s ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ hτ hheavy 2
  apply (miss_probability_le _ runs ((labelled_probability_le_half f s).trans (by norm_num))).trans
  apply Real.exp_le_exp.mpr
  rw [labelled_probability_eq]
  rw [show -(runs : ℝ) * τ ^ 2 / 2 = -(runs : ℝ) * (τ ^ 2 / 2) by ring]
  exact mul_le_mul_of_nonpos_left (div_le_div_of_nonneg_right hs (by norm_num))
    (neg_nonpos.mpr (Nat.cast_nonneg _))

/-- The logarithmic repetition budget gives the requested probability of missing a
heavy Fourier coefficient. -/
theorem heavy_coefficient_failure_le {n : ℕ} (f : Cube n → Bool) (s : Finset (Fin n))
    (τ δ : ℝ) (runs : ℕ) (hτ : 0 ≤ τ) (hheavy : τ ≤ |fourierCoeff f s|)
    (hδ : 0 < δ) (hbudget : Real.log (1 / δ) ≤ (runs : ℝ) * τ ^ 2 / 2) :
    (1 - labelledProbability f s) ^ runs ≤ δ := by
  apply (heavy_coefficient_miss_le f s τ runs hτ hheavy).trans
  rw [← Real.exp_log hδ]
  apply Real.exp_le_exp.mpr
  rw [one_div, Real.log_inv] at hbudget
  linarith

/-- Classification error with respect to a finite reweighting of the training distribution. -/
def weightedError {I : Type*} [Fintype I] (weight : I → ℝ) (f h : I → Bool) : ℝ :=
  ∑ x, if f x = h x then 0 else weight x

/-- Weighted label correlation, with agreement counted positively and disagreement negatively. -/
def weightedCorrelation {I : Type*} [Fintype I] (weight : I → ℝ) (f h : I → Bool) : ℝ :=
  ∑ x, if f x = h x then weight x else -weight x

/-- Correlation is one minus twice error under a normalized weight function. -/
theorem weighted_correlation_eq {I : Type*} [Fintype I] (weight : I → ℝ) (f h : I → Bool)
    (hnorm : ∑ x, weight x = 1) : weightedCorrelation weight f h = 1 - 2 * weightedError weight f h := by
  rw [← hnorm, weightedError, weightedCorrelation, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases heq : f x = h x
  · simp [heq]
  · simp only [ite_eq_right heq]
    ring

/-- A positive signed candidate accepted at threshold three times the estimator tolerance
has weighted error at most one half minus that tolerance. The estimator accuracy is a premise. -/
theorem accepted_candidate_error_le {I : Type*} [Fintype I] (weight : I → ℝ) (f h : I → Bool)
    (estimate tolerance : ℝ) (hnorm : ∑ x, weight x = 1)
    (happrox : |estimate - weightedCorrelation weight f h| ≤ tolerance)
    (haccept : 3 * tolerance ≤ estimate) :
    weightedError weight f h ≤ 1 / 2 - tolerance := by
  have hb := (abs_le.mp happrox).2
  rw [weighted_correlation_eq weight f h hnorm] at hb
  linarith

/-- Complementing a parity negates its correlation with the concept. -/
theorem weighted_correlation_complement {I : Type*} [Fintype I]
    (weight : I → ℝ) (f h : I → Bool) :
    weightedCorrelation weight f (fun x => !(h x)) = -weightedCorrelation weight f h := by
  unfold weightedCorrelation
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases f x <;> cases hh : h x <;> simp [hh]

/-- Figure 5.2's acceptance threshold yields the weak-learning error after orienting
the parity by the sign of the estimated correlation. -/
theorem accepted_signed_parity_error_le {I : Type*} [Fintype I] (weight : I → ℝ) (f h : I → Bool)
    (estimate tolerance : ℝ) (hnorm : ∑ x, weight x = 1)
    (happrox : |estimate - weightedCorrelation weight f h| ≤ tolerance)
    (haccept : 3 * tolerance ≤ |estimate|) :
    weightedError weight f (fun x => if estimate < 0 then !(h x) else h x) ≤
      1 / 2 - tolerance := by
  by_cases he : estimate < 0
  · simp only [ite_eq_left he, abs_of_neg he] at haccept ⊢
    apply accepted_candidate_error_le weight f _ (-estimate) tolerance hnorm _ haccept
    rw [weighted_correlation_complement, show -estimate - -weightedCorrelation weight f h =
      -(estimate - weightedCorrelation weight f h) by ring, abs_neg]
    exact happrox
  · simp only [ite_eq_right he, abs_of_nonneg (le_of_not_gt he)] at haccept ⊢
    exact accepted_candidate_error_le weight f h estimate tolerance hnorm happrox haccept

/-- The parity represented by a real Walsh character, in the paper's label
convention. -/
def parityLabel {n : ℕ} (s : Finset (Fin n)) (x : Cube n) : Bool :=
  if cubeChar s x = -1 then true else false

/-- A candidate readout with its estimate of normalized weighted correlation. -/
structure ScoredParity (n : ℕ) where
  character : Finset (Fin n)
  estimate : ℝ

/-- Figure 5.2's first accepted parity, oriented by the correlation estimate. -/
def selectWeakParity {n : ℕ} (tolerance : ℝ) (trace : List (ScoredParity n)) :
    Option (Cube n → Bool) :=
  (trace.find? fun row => decide (3 * tolerance ≤ |row.estimate|)).map fun row x =>
    if row.estimate < 0 then !(parityLabel row.character x) else parityLabel row.character x

/-- If a sampled strong parity occurs in the trace and every estimate is
accurate, the scan returns a signed parity of the requested weak error.
A sampled row charges one quantum example plus the supplied classical
estimator's budget in observed quantum examples. -/
theorem weak_parity_trace {n : ℕ} (f : Cube n → Bool) (weight : Cube n → ℝ)
    (trace : List (ScoredParity n)) (strong : Finset (Fin n))
    (tolerance : ℝ) (runs estimatorExamples : ℕ) (hnorm : ∑ x, weight x = 1)
    (haccuracy : ∀ row ∈ trace,
      |row.estimate - weightedCorrelation weight f (parityLabel row.character)| ≤ tolerance)
    (hstrong : 4 * tolerance ≤ |weightedCorrelation weight f (parityLabel strong)|)
    (hhit : ∃ row ∈ trace, row.character = strong) (hsize : trace.length ≤ runs) :
    (∃ h, selectWeakParity tolerance trace = some h ∧
      weightedError weight f h ≤ 1 / 2 - tolerance) ∧
    trace.length * (1 + estimatorExamples) ≤ runs * (1 + estimatorExamples) := by
  classical
  let passes : ScoredParity n → Bool := fun row => decide (3 * tolerance ≤ |row.estimate|)
  obtain ⟨row, hrow, hchar⟩ := hhit
  have hpass : passes row := by
    change decide (3 * tolerance ≤ |row.estimate|) = true
    apply decide_eq_true
    have h := abs_sub_abs_le_abs_sub (weightedCorrelation weight f (parityLabel row.character))
      row.estimate
    rw [abs_sub_comm] at h
    rw [← hchar] at hstrong
    linarith [haccuracy row hrow]
  have hex : (trace.find? passes).isSome :=
    List.find?_isSome.mpr ⟨row, hrow, hpass⟩
  refine ⟨?_, Nat.mul_le_mul_right _ hsize⟩
  cases hfind : trace.find? passes with
  | none => simp [hfind] at hex
  | some selected =>
    have hpasses : passes selected = true := List.find?_some hfind
    have haccept : 3 * tolerance ≤ |selected.estimate| := by
      simpa only [passes, decide_eq_true_eq] using hpasses
    have haccurate := haccuracy selected (List.mem_of_find?_eq_some hfind)
    refine ⟨fun x => if selected.estimate < 0 then !(parityLabel selected.character x)
      else parityLabel selected.character x, ?_, ?_⟩
    · change (trace.find? passes).map _ = _
      simp [hfind]
    · exact accepted_signed_parity_error_le weight f _ selected.estimate tolerance
        hnorm haccurate haccept

/-- For a supplied reversible label mask and a heavy Walsh coefficient,
independent labelled measurements give the miss budget used by the trace
scan. Estimator failure and the existence of the masked witness are
separate inputs of the weak-learner analysis. -/
theorem masked_parity_miss {n : ℕ} (f mask : Cube n → Bool)
    (strong : Finset (Fin n)) (threshold δ : ℝ) (runs : ℕ) (hthreshold : 0 ≤ threshold)
    (hheavy : threshold ≤ |fourierCoeff (fun x => f x ^^ mask x) strong|)
    (hδ : 0 < δ) (hbudget : Real.log (1 / δ) ≤ (runs : ℝ) * threshold ^ 2 / 2) :
    (1 - labelledProbability (fun x => f x ^^ mask x) strong) ^ runs ≤ δ :=
  heavy_coefficient_failure_le _ strong threshold δ runs hthreshold hheavy hδ hbudget

/-- The independent sampler and the correlation estimates can fail on the same
run. A union bound gives the failure probability of the weak-parity readout,
while every candidate trace obeys the same example budget. The masked heavy
witness, independent-sampling law and estimator guarantee are premises. -/
theorem masked_weak_parity_spec {n : ℕ} {Ω : Type*} [Fintype Ω]
    (f mask : Cube n → Bool) (weight : Cube n → ℝ) (mass : Ω → ℝ)
    (trace : Ω → List (ScoredParity n)) (strong : Finset (Fin n))
    (tolerance threshold δsample δest : ℝ) (runs estimatorExamples : ℕ)
    (hmass : ∀ ω, 0 ≤ mass ω) (hnorm : ∑ x, weight x = 1)
    (hsize : ∀ ω, (trace ω).length ≤ runs)
    (hstrong : 4 * tolerance ≤ |weightedCorrelation weight f (parityLabel strong)|)
    (hthreshold : 0 ≤ threshold)
    (hheavy : threshold ≤ |fourierCoeff (fun x => f x ^^ mask x) strong|)
    (hδ : 0 < δsample) (hbudget : Real.log (1 / δsample) ≤ (runs : ℝ) * threshold ^ 2 / 2) :
    let missed := fun ω => ¬ ∃ row ∈ trace ω, row.character = strong
    let inaccurate := fun ω => ¬ ∀ row ∈ trace ω,
      |row.estimate - weightedCorrelation weight f (parityLabel row.character)| ≤ tolerance
    let failed := fun ω => ¬ ∃ h, selectWeakParity tolerance (trace ω) = some h ∧
      weightedError weight f h ≤ 1 / 2 - tolerance
    (∑ ω, if missed ω then mass ω else 0) ≤
      (1 - labelledProbability (fun x => f x ^^ mask x) strong) ^ runs →
    (∑ ω, if inaccurate ω then mass ω else 0) ≤ δest →
    (∑ ω, if failed ω then mass ω else 0) ≤ δsample + δest ∧
      ∀ ω, (trace ω).length * (1 + estimatorExamples) ≤ runs * (1 + estimatorExamples) := by
  classical
  intro missed inaccurate failed hmiss hest
  have hpoint : ∀ ω, (if failed ω then mass ω else 0) ≤
      (if missed ω then mass ω else 0) + (if inaccurate ω then mass ω else 0) := by
    intro ω
    have hle : (if failed ω then mass ω else 0) ≤ mass ω := by
      split <;> simp_all [hmass ω]
    by_cases hm : missed ω
    · rw [ite_eq_left hm]
      exact hle.trans (le_add_of_nonneg_right (by split <;> simp_all [hmass ω]))
    by_cases he : inaccurate ω
    · simpa only [ite_eq_right hm, ite_eq_left he, zero_add] using hle
    have hit : ∃ row ∈ trace ω, row.character = strong := not_not.mp hm
    have accuracy : ∀ row ∈ trace ω,
        |row.estimate - weightedCorrelation weight f (parityLabel row.character)| ≤
          tolerance := not_not.mp he
    have hs := (weak_parity_trace f weight (trace ω) strong tolerance runs estimatorExamples
      hnorm accuracy hstrong hit (hsize ω)).1
    have hf : ¬ failed ω := fun h => h hs
    simp only [ite_eq_right hf, ite_eq_right hm, ite_eq_right he, add_zero, le_refl]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun ω _ => hpoint ω)
  rw [Finset.sum_add_distrib] at hsum
  have hquantum := masked_parity_miss f mask strong threshold δsample runs
    hthreshold hheavy hδ hbudget
  exact ⟨hsum.trans (add_le_add (hmiss.trans hquantum) hest),
    fun ω => Nat.mul_le_mul_right _ (hsize ω)⟩

end Qatlib.Papers.DnfQuantum99
