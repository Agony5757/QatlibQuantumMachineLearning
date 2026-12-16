/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.RootLaws.Lemma23
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit

@[expose] public section

/-!
# The strict order threshold for phase averaging of controlled queries

The finite phase-averaging statement in [Are controlled unitaries helpful?, Theorem 1.1](
https://arxiv.org/abs/2508.00055v1) requires the order of the phase group to exceed the
number of coherent oracle queries. The inequality printed in Remark 3.5 of
[TangWright2025] includes equality. Repeated control of a phase times the identity
distinguishes the two cyclic averages at orders `q` and `q+1` with `q` forward queries.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Papers.AmpInvReqTang26.AccessModel
open Qatlib.Papers.AmpInvReqTang26.RootLaws

/-- The controlled scalar `φ` is the control-register action of `c(φ I)`
with a one-dimensional target. -/
def controlledScalar (φ : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then φ else 1

/-- The word repeats the same controlled scalar oracle `n` times. -/
def controlledScalarWord (n : ℕ) : Circuit Bool :=
  RepeatCircuit [.query] n

/-- The controlled word contains exactly `n` oracle instructions. -/
theorem controlled_scalar_word_queries (n : ℕ) : QueryCount (controlledScalarWord n) = n := by
  simp [controlledScalarWord, queryCount_repeatCircuit]

/-- Repeated controlled queries multiply the true coordinate by `φ ^ n`
and leave the false coordinate unchanged. -/
theorem run_controlled_scalar_word (φ : ℂ) (n : ℕ) (ψ : QState Bool) (b : Bool) :
    Run (controlledScalar φ) (controlledScalarWord n) ψ b =
      (if b then φ ^ n else 1) * ψ b := by
  induction n generalizing ψ with
  | zero => simp [controlledScalarWord, RepeatCircuit]
  | succ n ih =>
    rw [show controlledScalarWord (n + 1) = .query :: controlledScalarWord n from rfl,
      run_query, ih]
    simp only [ApplyGate, controlledScalar, mulVec_diagonal]
    cases b <;> simp [pow_succ, mul_assoc]

/-- The Born probability of projecting onto the plus state after the repeated
controlled word starts in that same state. -/
def controlledPlusReadout (n : ℕ) (φ : ℂ) : ℝ :=
  let r : ℂ := (Real.sqrt 2 : ℝ)
  let ψ := Run (controlledScalar φ) (controlledScalarWord n) (fun _ => 1 / r)
  ‖(ψ false + ψ true) / r‖ ^ 2

/-- The plus readout is governed by the real part of the phase accumulated
on the true control branch. -/
theorem controlled_plus_readout_formula (n : ℕ) (φ : ℂ) (hφ : ‖φ‖ = 1) :
    controlledPlusReadout n φ = (1 + (φ ^ n).re) / 2 := by
  unfold controlledPlusReadout
  simp only [run_controlled_scalar_word, Bool.false_eq_true, ↓reduceIte, one_mul]
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h
    rw [h] at hr
    norm_num at hr
  have hAmp :
      (1 / ((Real.sqrt 2 : ℝ) : ℂ) + φ ^ n * (1 / ((Real.sqrt 2 : ℝ) : ℂ))) /
        ((Real.sqrt 2 : ℝ) : ℂ) = (1 + φ ^ n) / 2 := by
    calc
      _ = (1 + φ ^ n) / (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) := by field_simp
      _ = _ := by rw [hr]
  have hz : Complex.normSq (φ ^ n) = 1 := by simp [Complex.normSq_eq_norm_sq, norm_pow, hφ]
  rw [hAmp, norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add, hz]
  have hre : ((starRingEnd ℂ) φ ^ n).re = (φ ^ n).re := by
    rw [← map_pow]
    rfl
  norm_num [Complex.star_def, hre]; ring

/-- Every sampled order-`q` phase accumulates to one after exactly `q` queries. -/
theorem phase_pow_its_order {q : ℕ} (hq : 0 < q) (k : Fin q) :
    phase q k ^ q = 1 := by
  rw [phase, ← pow_mul, mul_comm, pow_mul, omega_pow_card q hq, one_pow]

/-- At order `q+1`, accumulation over `q` queries is complex conjugation. -/
theorem phase_pow_before_order (q : ℕ) (k : Fin (q + 1)) :
    phase (q + 1) k ^ q = star (phase (q + 1) k) := by
  let z := phase (q + 1) k
  have hz : ‖z‖ = 1 := norm_phase _ _
  have hu : star z * z = 1 := by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
    norm_num
  calc
    z ^ q = z ^ q * (z * star z) := by rw [mul_comm z, hu, mul_one]
    _ = z ^ (q + 1) * star z := by rw [pow_succ, mul_assoc]
    _ = star z := by rw [phase_pow_its_order (by omega) k, one_mul]

/-- The expected plus readout is one for phase order equal to the query
count and one half for the next order. Thus the two finite averages differ
at the boundary `n=q` of the finite phase simulation statement. -/
theorem controlled_phase_order_equal_counterexample (q : ℕ) (hq : 0 < q) :
    QueryCount (controlledScalarWord q) = q ∧
    (mu0 q hq).expect (fun k => controlledPlusReadout q (phase q k)) = 1 ∧
    (mu0 (q + 1) (by omega)).expect
      (fun k => controlledPlusReadout q (phase (q + 1) k)) = 1 / 2 := by
  refine ⟨controlled_scalar_word_queries q, ?_, ?_⟩
  · have hp : ∀ k : Fin q, controlledPlusReadout q (phase q k) = 1 := by
      intro k
      rw [controlled_plus_readout_formula q _ (norm_phase _ _), phase_pow_its_order hq]
      norm_num
    simp only [hp, FinDist.expect, mul_one, FinDist.sum_one]
  · have hp : ∀ k : Fin (q + 1), controlledPlusReadout q (phase (q + 1) k) =
        (1 + (phase (q + 1) k).re) / 2 := by
      intro k
      rw [controlled_plus_readout_formula q _ (norm_phase _ _), phase_pow_before_order]
      simp
    have hsum : ∑ k : Fin (q + 1), (phase (q + 1) k).re = 0 := by
      change (∑ k : Fin (q + 1), Complex.reLm (phase (q + 1) k)) = Complex.reLm 0
      rw [← map_sum, phase_sum_zero (q + 1) (by omega)]
    let p := mu0 (q + 1) (by omega)
    change p.expect _ = _
    have hz : (∑ k : Fin (q + 1), p.prob k * (phase (q + 1) k).re) = 0 := by
      change (∑ k : Fin (q + 1), ((q + 1 : ℕ) : ℝ)⁻¹ * (phase (q + 1) k).re) = _
      rw [← Finset.mul_sum, hsum, mul_zero]
    rw [FinDist.expect]
    simp only [hp, ← mul_div_assoc, mul_add, mul_one]
    rw [← Finset.sum_div, Finset.sum_add_distrib, hz, add_zero, p.sum_one]

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
