/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteMatrixTail
public import QatlibQuantumMachineLearning.Papers.ManyBodyLearn21.GroundLearning.ProductShadowMoments
public import QatlibQuantumMachineLearning.Papers.ManyBodyLearn21.GroundLearning.EntangledShadowMoments
public import QatlibQuantumMachineLearning.Papers.ManyBodyLearn21.GroundLearning.SiteMarginals
public import QatlibQuantumMachineLearning.Papers.ManyBodyLearn21.GroundLearning.SimultaneousBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Simultaneous trace-norm confidence for physical Pauli shadow estimates

[ManyBodyLearn21], Lemma 1 and Appendix A, Eqs. (A7)–(A13).
For independent copies of a positive trace-one input, one tensor Pauli
Born tape gives a trace-norm estimate for every retained site subset
at the same time. The tested estimator is the partial trace of the
actual arithmetic mean error. The small-deviation matrix tail applies
to the centered Hermitian snapshots, and the empty subsystem is exact.
The sample bound uses a positive natural sample count at least the
displayed real budget.

[Fixed source](https://arxiv.org/pdf/2106.12627v4#page=13)
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

namespace Qatlib.Papers.ManyBodyLearn21.GroundLearning

open Matrix
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MatrixWeights.WeightsCore
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Foundations.PureStateMath
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Classical

open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ChannelTheory.Stinespring
open Qatlib.Foundations.PureStateMath.BornBridge

/-- In positive size, the genuine pointwise radius is dominated by the variance bound. -/
private theorem shadow_radius_le_variance (n : ℕ) (hn : 0 < n) :
    (2 : ℝ)^n + 1 ≤ (3 : ℝ)^n := by
  have h (k : ℕ) : (2 : ℝ)^(k+1) + 1 ≤ (3 : ℝ)^(k+1) := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ (2 : ℝ), pow_succ (3 : ℝ)]
      nlinarith [pow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (k+1)]
  cases n with
  | zero => omega
  | succ k => exact h k

/-- The mean of the true physical snapshots after centering at the input. -/
def tensorShadowMeanError (n : ℕ) (ρ : Operator (2^n)) {T : ℕ}
    (z : Fin T → Fin n → Fin 3 × Bool) : Operator (2^n) :=
  (T : ℝ)⁻¹ • ∑ t, (tensorPauliSnapshot n (z t) - ρ)

/-- For positive sample count, centering each record gives the actual arithmetic mean minus
the target density. -/
theorem tensor_shadow_mean_error_eq (n : ℕ) (ρ : Operator (2^n)) {T : ℕ}
    (hT : 0 < T) (z : Fin T → Fin n → Fin 3 × Bool) :
    tensorShadowMeanError n ρ z = (T : ℝ)⁻¹ • (∑ t, tensorPauliSnapshot n (z t)) - ρ := by
  rw [tensorShadowMeanError, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity : (T : ℝ) ≠ 0), one_smul]

/-- Eq. (A11)'s small-deviation bound for actual iid Pauli Born snapshots and their
physical arithmetic mean, for all input density matrices of positive qubit count. -/
theorem tensor_born_operator_tail (n : ℕ) (hn : 0 < n) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (T : ℕ) (hT : 0 < T) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (tensorPauliLaw n ρ hρ).probEvent (fun z : Fin T → Fin n → Fin 3 × Bool =>
      ε ≤ ‖tensorShadowMeanError n ρ z‖) ≤
      (2 : ℝ)^(n+1) * Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 3^n))) := by
  let p := tensorPauliLaw n ρ hρ
  let X (o : Fin n → Fin 3 × Bool) := tensorPauliSnapshot n o - ρ
  have hX (o : Fin n → Fin 3 × Bool) : (X o).IsHermitian :=
    (show (tensorPauliSnapshot n o).IsHermitian from tensor_snapshot_self_adjoint n o).sub
      hρ.1.isHermitian
  have hr (o : Fin n → Fin 3 × Bool) : ‖X o‖ ≤ (3:ℝ)^n :=
    (tensor_snapshot_centered_radius n ρ hρ o).trans (shadow_radius_le_variance n hn)
  have hm : ∑ o, p.prob o • X o = 0 := by
    have h := tensor_pauli_snapshot_reconstructs_entangled_input n ρ hρ
    change ∑ o, ((p.prob o) : ℂ) • tensorPauliSnapshot n o = ρ at h
    simp only [Complex.coe_smul] at h
    simp only [X, smul_sub, Finset.sum_sub_distrib, h, ← Finset.sum_smul, p.sum_one, one_smul, sub_self]
  have hvEq : finiteMatrixSecond p X = tensorBornCenteredMoment n ρ hρ := by
    simp only [finiteMatrixSecond, tensorBornCenteredMoment, p, X, Complex.coe_smul]
  let V := finiteMatrixSecond p X
  have hV : V.IsHermitian :=
    isSelfAdjoint_sum _ fun o _ => ((hX o).pow 2).smul (by simp [IsSelfAdjoint])
  have hVnorm : ‖V‖ ≤ (3 : ℝ)^n := by
    change ‖finiteMatrixSecond p X‖ ≤ _
    rw [hvEq]
    exact tensor_born_centered_moment_norm_le n ρ hρ
  have hvar : finiteMatrixSecond p X ≤ (3:ℝ)^n • (1 : Operator (2^n)) := by
    change V ≤ _
    have hVone : V ≤ ‖V‖ • (1 : Operator (2^n)) :=
      Matrix.le_iff.mpr (mmw_shift_posSemidef _ V hV (Nat.two_pow_pos n))
    exact hVone.trans (smul_le_smul_of_nonneg_right hVnorm (show (0 : Operator (2^n)) ≤ 1 from zero_le_one))
  have tail := finite_iid_matrix_small_tail (Nat.two_pow_pos n) p X hX ((3:ℝ)^n) (by positivity)
    hr hm hvar T hT ε hε hε1
  have hEq (z : Fin T → Fin n → Fin 3 × Bool) :
      (ε ≤ ‖tensorShadowMeanError n ρ z‖) ↔ (T : ℝ)*ε ≤ ‖∑ t, X (z t)‖ := by
    have hTr : (0 : ℝ) < T := by exact_mod_cast hT
    rw [tensorShadowMeanError, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (T : ℝ)⁻¹)]
    change (ε ≤ (T : ℝ)⁻¹ * ‖∑ t, X (z t)‖) ↔ _
    rw [inv_mul_eq_div, le_div_iff₀ hTr, mul_comm ε]
  rw [show (2 : ℝ)^(n+1) = 2*((2^n : ℕ) : ℝ) by push_cast; rw [pow_succ]; ring]
  simp only [hEq]
  exact tail

/-- Eq. (A12)'s corrected trace-norm tail for actual iid snapshots. -/
theorem tensor_born_trace_tail (n : ℕ) (hn : 0 < n) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (T : ℕ) (hT : 0 < T) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (tensorPauliLaw n ρ hρ).probEvent (fun z : Fin T → Fin n → Fin 3 × Bool =>
      ε ≤ (tensorShadowMeanError n ρ z).traceNorm) ≤
      (2 : ℝ)^(n+1) * Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^n))) := by
  let p := tensorPauliLaw n ρ hρ
  have hD : (0 : ℝ) < ((2^n : ℕ) : ℝ) := by positivity
  have hD1 : (1 : ℝ) ≤ ((2^n : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos n
  have hτ : 0 < ε / ((2^n : ℕ) : ℝ) := div_pos hε hD
  have hτ1 : ε / ((2^n : ℕ) : ℝ) ≤ 1 := (div_le_one hD).mpr (hε1.trans hD1)
  have inclusion := trace_failure_mass_le_operator (Nat.two_pow_pos n) (tensorShadowMeanError n ρ)
    (fun z : Fin T → Fin n → Fin 3 × Bool => p.probOf z)
    (fun z => Finset.prod_nonneg fun t _ => p.nonneg (z t)) ε
  refine inclusion.trans ((tensor_born_operator_tail n hn ρ hρ T hT _ hτ hτ1).trans_eq ?_)
  congr 2
  push_cast
  rw [div_pow, ← pow_mul, show n*2 = 2*n by omega, pow_mul]
  rw [show (2 : ℝ)^2 = 4 by norm_num]
  have help : (4 : ℝ)^n * 3^n = 12^n := by rw [← mul_pow]; norm_num
  field_simp
  rw [← help]

/-- The chosen computational order of a finite site subset and its complement. -/
def orderedSiteSubset (n : ℕ) (S : Finset (Fin n)) :
    Fin S.card ⊕ Fin (Fintype.card {i : Fin n // i ∉ S}) ≃ Fin n :=
  (Equiv.sumCongr (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    (Fintype.equivFin {i : Fin n // i ∉ S}).symm).trans (Equiv.sumCompl fun i => i ∈ S)

/-- For each tape, the chosen site subset is evaluated against its true reduced state. -/
def siteSubsetTraceError (n : ℕ) (ρ : Operator (2^n)) (S : Finset (Fin n)) {T : ℕ}
    (z : Fin T → Fin n → Fin 3 × Bool) : ℝ :=
  (tensorShadowMeanError S.card (reducedPauliDensity (orderedSiteSubset n S) ρ)
    (fun t i => z t (orderedSiteSubset n S (Sum.inl i)))).traceNorm

/-- Grouping site labels and then taking the partial trace preserves subtraction. -/
private theorem split_reduce_sub {n r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (A B : Operator (2^n)) :
    reducedPauliDensity e (A-B) = reducedPauliDensity e A - reducedPauliDensity e B := by
  ext i j
  simp [reducedPauliDensity, relabelGate, PartialTrace, Finset.sum_sub_distrib]

/-- Grouping site labels and then taking the partial trace distributes over finite sums. -/
private theorem split_reduce_sum {n r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    {I : Type*} [Fintype I] (A : I → Operator (2^n)) :
    reducedPauliDensity e (∑ i, A i) = ∑ i, reducedPauliDensity e (A i) := by
  ext i j
  simp only [reducedPauliDensity, relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply,
    PartialTrace, Matrix.sum_apply]
  exact Finset.sum_comm

/-- The same partial trace commutes with scalar factors in the empirical mean. -/
private theorem split_reduce_smul {n r s : ℕ} (e : Fin r ⊕ Fin s ≃ Fin n)
    (c : ℝ) (A : Operator (2^n)) :
    reducedPauliDensity e (c • A) = c • reducedPauliDensity e A := by
  ext i j
  simp [reducedPauliDensity, relabelGate, PartialTrace, Finset.smul_sum]

/-- Restricting the chosen records agrees with taking the true partial trace of the empirical
error on the whole register. -/
theorem site_subset_trace_error_eq (n : ℕ) (ρ : Operator (2^n)) (S : Finset (Fin n)) {T : ℕ}
    (z : Fin T → Fin n → Fin 3 × Bool) :
    siteSubsetTraceError n ρ S z =
      (reducedPauliDensity (orderedSiteSubset n S) (tensorShadowMeanError n ρ z)).traceNorm := by
  let e := orderedSiteSubset n S
  have h (o : Fin n → Fin 3 × Bool) :
      reducedPauliDensity e (tensorPauliSnapshot n o) =
        tensorPauliSnapshot S.card (fun i => o (e (Sum.inl i))) := by
    have join : splitSiteRecord e (fun i => o (e (Sum.inl i))) (fun j => o (e (Sum.inr j))) = o := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      cases j <;> simp [splitSiteRecord]
    simpa only [join] using tensor_pauli_site_snapshot e (fun i => o (e (Sum.inl i)))
      (fun j => o (e (Sum.inr j)))
  simp only [siteSubsetTraceError, tensorShadowMeanError, split_reduce_smul, split_reduce_sum,
    split_reduce_sub]
  congr 3
  funext t
  rw [h]

/-- Zero retained sites have zero reconstruction error for every normalized ambient input and tape. -/
private theorem empty_site_trace_error_zero (n : ℕ) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ)
    {T : ℕ} (z : Fin T → Fin n → Fin 3 × Bool) : siteSubsetTraceError n ρ ∅ z = 0 := by
  let e : Fin 0 ⊕ Fin (Fintype.card {i : Fin n // i ∉ (∅ : Finset (Fin n))}) ≃ Fin n :=
    orderedSiteSubset n ∅
  let R : Operator 1 := reducedPauliDensity e ρ
  have hred : IsDensityOperator R := reduced_pauli_density e ρ hρ
  have hone : R = (1 : Operator 1) := by
    have h0 : R 0 0 = 1 := by
      simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_one] using hred.2
    ext i j
    have hi : i = 0 := Subsingleton.elim _ _
    have hj : j = 0 := Subsingleton.elim _ _
    subst i
    subst j
    simpa only [Matrix.one_apply_eq] using h0
  have hshot (o : Fin 0 → Fin 3 × Bool) : tensorPauliSnapshot 0 o = (1 : Operator 1) := by
    rw [tensorPauliSnapshot, show (fun i : Fin 0 => PauliShadow (o i).2 (o i).1) =
      (fun _ => (1 : Operator 2)) from Subsingleton.elim _ _, tensorPauliProduct_one]
  change (tensorShadowMeanError 0 R (fun t i => z t (e (Sum.inl i)))).traceNorm = 0
  simp only [tensorShadowMeanError, hone, hshot, sub_self, Finset.sum_const_zero, smul_zero,
    Matrix.traceNorm_zero]

/-- The common envelope increases when the maximum allowed subsystem size increases. -/
private theorem trace_tail_envelope_mono (k r T : ℕ) (hkr : k ≤ r) (ε : ℝ) :
    (2 : ℝ)^(k+1) * Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^k))) ≤
      (2 : ℝ)^(r+1) * Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^r))) := by
  have hcoef : (2 : ℝ)^(k+1) ≤ 2^(r+1) :=
    pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hkr)
  have hden : (8 : ℝ) * 12^k ≤ 8 * 12^r :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hkr) (by norm_num)
  have hexp : Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^k))) ≤
      Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^r))) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left (by positivity) (by positivity) hden))
  exact mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)

/-- The actual independent measurement tape, viewed as one finite probability distribution. -/
private def independentTapeLaw {Ω : Type*} [Fintype Ω] (p : FinDist Ω) (T : ℕ) :
    FinDist (Fin T → Ω) where
  prob := p.probOf
  nonneg z := Finset.prod_nonneg fun t _ => p.nonneg (z t)
  sum_one := p.sum_probOf T

/-- Simultaneous trace-norm confidence for every subsystem of at most r sites under one
actual ambient Pauli measurement tape. Every tested estimator is the physical reduced
arithmetic mean. This is the finite positive-size case of (A7) and (A13). -/
theorem tensor_born_all_subsystems_trace_tail (n r T : ℕ) (hn : 0 < n) (hr : 0 < r)
    (hT : 0 < T) (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ)
    (ε δ : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ)
    (hBudget : (8/3 : ℝ) * 12^r *
      ((r : ℝ) * (Real.log n + Real.log 12) + Real.log (1/δ)) / ε^2 ≤ T) :
    (tensorPauliLaw n ρ hρ).probEvent
      (fun z : Fin T → Fin n → Fin 3 × Bool =>
        ∃ S : Finset (Fin n), S.card ≤ r ∧ ε ≤ siteSubsetTraceError n ρ S z) ≤ δ := by
  let p := tensorPauliLaw n ρ hρ
  let b := (2 : ℝ)^(r+1) * Real.exp (-(3 * (T : ℝ) * ε^2 / (8 * 12^r)))
  have hsite (S : Finset (Fin n)) (hS : S ∈ nonemptySiteSets n r) :
      (∑ z ∈ Finset.univ.filter (fun z => ε ≤ siteSubsetTraceError n ρ S z),
        (independentTapeLaw p T).prob z) ≤ b := by
    let e := orderedSiteSubset n S
    have hdata := (Finset.mem_filter.mp hS).2
    let test (a : Fin T → Fin S.card → Fin 3 × Bool) : Prop :=
      ε ≤ (tensorShadowMeanError S.card (reducedPauliDensity e ρ) a).traceNorm
    change p.probEvent (fun z => test (fun t i => z t (e (Sum.inl i)))) ≤ b
    rw [tensor_born_site_test e ρ hρ T test]
    exact (tensor_born_trace_tail S.card (Finset.card_pos.mpr hdata.1) _ (reduced_pauli_density e ρ hρ)
      T hT ε hε hε1).trans (trace_tail_envelope_mono S.card r T hdata.2 ε)
  have hu := site_family_failure_le (independentTapeLaw p T) n r (fun S z => siteSubsetTraceError n ρ S z)
      ε b hε (by dsimp [b]; positivity) (empty_site_trace_error_zero n ρ hρ) hsite
  refine hu.trans ?_
  dsimp only [b]
  simpa only [mul_assoc] using source_sample_count_controls_union n r T hn hr ε δ hε hδ hBudget

/-- When the allowed subsystem size is zero, the simultaneous failure mass is exactly zero. -/
theorem tensor_born_zero_site_failure (n T : ℕ) (ρ : Operator (2^n))
    (hρ : IsDensityOperator ρ) (ε : ℝ) (hε : 0 < ε) :
    (tensorPauliLaw n ρ hρ).probEvent
      (fun z : Fin T → Fin n → Fin 3 × Bool =>
        ∃ S : Finset (Fin n), S.card ≤ 0 ∧ ε ≤ siteSubsetTraceError n ρ S z) = 0 := by
  have hnone (z : Fin T → Fin n → Fin 3 × Bool) :
      ¬ ∃ S : Finset (Fin n), S.card ≤ 0 ∧ ε ≤ siteSubsetTraceError n ρ S z := by
    rintro ⟨S, hS, herror⟩
    have he : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hS)
    rw [he, empty_site_trace_error_zero n ρ hρ] at herror
    exact (not_le_of_gt hε) herror
  simp only [FinDist.probEvent, hnone, Finset.filter_false, Finset.sum_empty]

/-- The real sample budget displayed in Appendix A. -/
def shadowSampleBudget (n r : ℕ) (ε δ : ℝ) : ℝ :=
  (8/3 : ℝ) * 12^r * ((r : ℝ) * (Real.log n + Real.log 12) + Real.log (1/δ)) / ε^2

/-- The native integer ceiling of the source budget has sufficient true samples to give
the simultaneous success probability stated in Lemma 1. -/
theorem tensor_born_rounded_confidence (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) (ε δ : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let T := ⌈shadowSampleBudget n r ε δ⌉₊
    1-δ ≤ (tensorPauliLaw n ρ hρ).probEvent
      (fun z : Fin T → Fin n → Fin 3 × Bool =>
        ∀ S : Finset (Fin n), S.card ≤ r → siteSubsetTraceError n ρ S z ≤ ε) := by
  intro T
  let p := tensorPauliLaw n ρ hρ
  let Bad (z : Fin T → Fin n → Fin 3 × Bool) :=
    ∃ S : Finset (Fin n), S.card ≤ r ∧ ε ≤ siteSubsetTraceError n ρ S z
  let Good (z : Fin T → Fin n → Fin 3 × Bool) :=
    ∀ S : Finset (Fin n), S.card ≤ r → siteSubsetTraceError n ρ S z ≤ ε
  have hBudgetPos : 0 < shadowSampleBudget n r ε δ := by
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlog12 : 0 ≤ Real.log (12 : ℝ) := Real.log_nonneg (by norm_num)
    have hlogδ : 0 < Real.log (1/δ) := Real.log_pos ((one_lt_div hδ).2 (by simpa using hδ1))
    unfold shadowSampleBudget
    positivity
  have hT : 0 < T := Nat.ceil_pos.mpr hBudgetPos
  have hfail : p.probEvent Bad ≤ δ :=
    tensor_born_all_subsystems_trace_tail n r T hn hr hT ρ hρ ε δ hε hε1 hδ
      (Nat.le_ceil (shadowSampleBudget n r ε δ))
  have hmass : p.probEvent Bad + p.probEvent (fun z => ¬ Bad z) = 1 := by
    rw [FinDist.probEvent, FinDist.probEvent, Finset.sum_filter_add_sum_filter_not, p.sum_probOf]
  have hmono : p.probEvent (fun z => ¬ Bad z) ≤ p.probEvent Good := by
    unfold FinDist.probEvent
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      have hbad := (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro S hS
      exact (lt_of_not_ge (fun h => hbad ⟨S, hS, h⟩)).le
    · intro z _ _
      exact Finset.prod_nonneg fun t _ => p.nonneg (z t)
  change 1-δ ≤ p.probEvent Good
  linarith

/-- Lemma 1's positive-size simultaneous confidence assertion with the exact
physical reduced empirical estimator and the integer sample budget. -/
def simultaneousPauliConfidence : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r → r ≤ n →
    ∀ (ρ : Operator (2^n)) (hρ : IsDensityOperator ρ) (ε δ : ℝ),
      0 < ε → ε < 1 → 0 < δ → δ < 1 →
    let T := ⌈shadowSampleBudget n r ε δ⌉₊
    1-δ ≤ (tensorPauliLaw n ρ hρ).probEvent
      (fun z : Fin T → Fin n → Fin 3 × Bool =>
        ∀ S : Finset (Fin n), S.card ≤ r →
          (reducedPauliDensity (orderedSiteSubset n S) (tensorShadowMeanError n ρ z)).traceNorm ≤ ε)

/-- The proved source target with strict accuracy and confidence bounds. -/
theorem simultaneous_pauli_confidence : simultaneousPauliConfidence := by
  intro n r hn hr _ ρ hρ ε δ hε hε1 hδ hδ1
  simpa only [← site_subset_trace_error_eq] using
    tensor_born_rounded_confidence n r hn hr ρ hρ ε δ hε hε1.le hδ hδ1

end Qatlib.Papers.ManyBodyLearn21.GroundLearning
