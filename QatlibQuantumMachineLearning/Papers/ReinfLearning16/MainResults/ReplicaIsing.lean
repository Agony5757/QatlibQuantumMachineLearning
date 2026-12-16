/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Papers.SparseUnitary09.MainResults.Dilation.SourceSparseDilation
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FinDistTV
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# The finite-replica Ising distribution

[Crawford et al., Eqs. (3) and (16)](https://arxiv.org/abs/1612.05695v3)
replace each single-spin transfer factor by a nearest-replica Ising
interaction. This module proves the exact equality of the finite
replica weights up to a path-independent factor. The normalized
distributions agree, and the effective model's free energy is the
mean energy plus its probability-log-probability term.

These are statements for a fixed positive transverse parameter and a
finite cyclic replica record. The error of the quantum Trotter limit,
SQA mixing time, and learning convergence remain additional questions.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator Classical
open Qatlib.Foundations.PureStateMath
open Qatlib.Papers.SparseUnitary09.MainResults.Dilation
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace Qatlib.Papers.ReinfLearning16.MainResults.ReplicaIsing

/-- The physical spin assigned to an encoded bit. -/
def spin (a : Bool) : ℝ := if a then 1 else -1

/-- A single-spin transfer factor for the positive transverse parameter
`t = Γβ/r`. -/
def transferEntry (t : ℝ) (a b : Bool) : ℝ :=
  if a = b then Real.cosh t else Real.sinh t

/-- The transfer factor is a matrix entry of the imaginary-time
single-spin transverse evolution. -/
theorem pauli_x_transfer (t : ℝ) (a b : Bool) :
    (NormedSpace.exp ((t : ℂ) • PauliX)) a b = (transferEntry t a b : ℂ) := by
  have hx : PauliX * PauliX = 1 := by
    ext x y
    cases x <;> cases y <;>
      norm_num [PauliX, permMatrix, Matrix.mul_apply, Matrix.one_apply]
  rw [matrix_exp_reflection PauliX hx]
  cases a <;> cases b <;>
    simp [transferEntry, PauliX, permMatrix, Complex.ofReal_cosh,
      Complex.ofReal_sinh]

/-- The dimensionless inter-replica coupling `β J⁺`. -/
def replicaCoupling (t : ℝ) : ℝ := Real.log (Real.cosh t / Real.sinh t) / 2

/-- The spin-independent prefactor for each transverse transfer link. -/
def transferScale (t : ℝ) : ℝ := Real.sqrt (Real.cosh t * Real.sinh t)

/-- The transfer prefactor is strictly positive for positive transverse parameter. -/
theorem transfer_scale_pos {t : ℝ} (ht : 0 < t) : 0 < transferScale t :=
  Real.sqrt_pos.2 (mul_pos (Real.cosh_pos _) (Real.sinh_pos_iff.2 ht))

/-- Each transverse transfer entry is the common prefactor times the
Boltzmann weight of a pair of adjacent replica spins. -/
theorem transfer_entry_eq_ising (t : ℝ) (ht : 0 < t) (a b : Bool) :
    transferEntry t a b =
      transferScale t * Real.exp (replicaCoupling t * spin a * spin b) := by
  have hs := Real.sinh_pos_iff.2 ht
  have hc := Real.cosh_pos t
  have hsq : transferScale t ^ 2 = Real.cosh t * Real.sinh t :=
    Real.sq_sqrt (mul_nonneg hc.le hs.le)
  have he : Real.exp (replicaCoupling t) ^ 2 = Real.cosh t / Real.sinh t := by
    rw [pow_two, ← Real.exp_add,
      show replicaCoupling t + replicaCoupling t = Real.log (Real.cosh t / Real.sinh t) by
        unfold replicaCoupling
        ring,
      Real.exp_log (div_pos hc hs)]
  have hdiag : transferScale t * Real.exp (replicaCoupling t) = Real.cosh t := by
    apply (sq_eq_sq₀ (mul_nonneg (transfer_scale_pos ht).le (Real.exp_pos _).le) hc.le).mp
    rw [mul_pow, hsq, he]
    field_simp [hs.ne']
  have hoff : transferScale t * Real.exp (-replicaCoupling t) = Real.sinh t := by
    apply (sq_eq_sq₀ (mul_nonneg (transfer_scale_pos ht).le (Real.exp_pos _).le) hs.le).mp
    rw [mul_pow, hsq, Real.exp_neg, inv_pow, he]
    field_simp [hc.ne', hs.ne']
  cases a <;> cases b <;> simp [transferEntry, spin] <;>
    first | exact hdiag.symm | exact hoff.symm

/-- The dimensionless energy in the finite cyclic replica model. The
spatial energy is the clamped classical Ising energy of one slice. -/
def replicaExponent {I : Type*} [Fintype I] {r : ℕ}
    (β t : ℝ) (energy : (I → Bool) → ℝ) (path : Fin (r + 1) → I → Bool) : ℝ :=
  -(β / (r + 1 : ℕ)) * (∑ k, energy (path k)) +
    replicaCoupling t * ∑ k, ∑ i, spin (path k i) * spin (path (k + 1) i)

/-- The unnormalized finite transfer weight along a closed replica record. -/
def transferWeight {I : Type*} [Fintype I] {r : ℕ}
    (β t : ℝ) (energy : (I → Bool) → ℝ) (path : Fin (r + 1) → I → Bool) : ℝ :=
  Real.exp (-(β / (r + 1 : ℕ)) * ∑ k, energy (path k)) *
    ∏ k, ∏ i, transferEntry t (path k i) (path (k + 1) i)

/-- The cyclic transfer weight and the effective Ising Boltzmann
weight differ by one common factor per site and replica link. -/
theorem transfer_weight_eq_ising {I : Type*} [Fintype I] {r : ℕ}
    (β t : ℝ) (ht : 0 < t) (energy : (I → Bool) → ℝ)
    (path : Fin (r + 1) → I → Bool) :
    transferWeight β t energy path =
      transferScale t ^ (Fintype.card I * (r + 1)) *
        Real.exp (replicaExponent β t energy path) := by
  have hrow (k : Fin (r + 1)) :
      (∏ i, transferEntry t (path k i) (path (k + 1) i)) =
        transferScale t ^ Fintype.card I *
          Real.exp (replicaCoupling t * ∑ i, spin (path k i) * spin (path (k + 1) i)) := by
    simp_rw [transfer_entry_eq_ising t ht]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum,
      Finset.mul_sum]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold transferWeight replicaExponent
  simp_rw [hrow]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← Real.exp_sum, ← Finset.mul_sum, Real.exp_add]
  ring

/-- Normalizing the finite transfer weights gives the effective
Ising probability exactly. -/
theorem normalized_replica_weight_eq {I : Type*} [Fintype I] {r : ℕ}
    (β t : ℝ) (ht : 0 < t) (energy : (I → Bool) → ℝ)
    (path : Fin (r + 1) → I → Bool) :
    transferWeight β t energy path /
        (∑ q : Fin (r + 1) → I → Bool, transferWeight β t energy q) =
      Real.exp (replicaExponent β t energy path) /
        (∑ q : Fin (r + 1) → I → Bool, Real.exp (replicaExponent β t energy q)) := by
  simp_rw [transfer_weight_eq_ising β t ht energy]
  rw [← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (transfer_scale_pos ht).ne')

/-- The finite classical partition function of the clamped energy. -/
def partition {X : Type*} [Fintype X] (β : ℝ) (energy : X → ℝ) : ℝ :=
  ∑ x, Real.exp (-β * energy x)

/-- The normalized finite Gibbs probabilities for the clamped energy. -/
def gibbsProb {X : Type*} [Fintype X] (β : ℝ) (energy : X → ℝ) (x : X) : ℝ :=
  Real.exp (-β * energy x) / partition β energy

/-- The partition function is positive on a nonempty configuration space. -/
theorem partition_pos {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (energy : X → ℝ) :
    0 < partition β energy :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The normalized Gibbs probabilities form a finite sampling law. -/
def gibbsLaw {X : Type*} [Fintype X] [Nonempty X] (β : ℝ) (energy : X → ℝ) :
    FinDist X where
  prob := gibbsProb β energy
  nonneg x := div_nonneg (Real.exp_pos (-β * energy x)).le (partition_pos β energy).le
  sum_one := by
    unfold gibbsProb
    rw [← Finset.sum_div]
    exact div_self (partition_pos β energy).ne'

/-- The effective classical free energy is the Gibbs mean energy
plus the probability-log-probability term, as in Eq. (16). -/
theorem finite_free_energy_eq {X : Type*} [Fintype X] [Nonempty X]
    (β : ℝ) (hβ : 0 < β) (energy : X → ℝ) :
    -Real.log (partition β energy) / β =
      (∑ x, gibbsProb β energy x * energy x) +
        (1 / β) * ∑ x, gibbsProb β energy x * Real.log (gibbsProb β energy x) := by
  have hZ := partition_pos β energy
  have hprob : (∑ x, gibbsProb β energy x) = 1 := (gibbsLaw β energy).sum_one
  have hlog (x : X) : Real.log (gibbsProb β energy x) =
      -β * energy x - Real.log (partition β energy) := by
    unfold gibbsProb
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hsum : (∑ x, gibbsProb β energy x * Real.log (gibbsProb β energy x)) =
      -β * (∑ x, gibbsProb β energy x * energy x) - Real.log (partition β energy) := by
    simp_rw [hlog, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul, Finset.mul_sum]
    apply congrArg (fun z => z - Real.log (partition β energy))
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hsum]
  field_simp [hβ.ne']
  ring

/-- A sampler within total variation `δ` of the finite Gibbs law has
mean error at most `2δ` for a spin or a spin product. -/
theorem bounded_spin_expectation_error {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (β : ℝ) (energy : X → ℝ) (sampleLaw : FinDist X) (observable : X → ℝ)
    (δ : ℝ) (hδ : tvDist sampleLaw (gibbsLaw β energy) ≤ δ)
    (hbounded : ∀ x, |observable x| ≤ 1) :
    |sampleLaw.expect observable - (gibbsLaw β energy).expect observable| ≤ 2 * δ := by
  have hdiff : sampleLaw.expect observable - (gibbsLaw β energy).expect observable =
      ∑ x, (sampleLaw.prob x - (gibbsLaw β energy).prob x) * observable x := by
    unfold FinDist.expect
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, |sampleLaw.prob x - (gibbsLaw β energy).prob x| := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hbounded x)
    _ = 2 * tvDist sampleLaw (gibbsLaw β energy) := by unfold tvDist; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hδ (by norm_num)

end Qatlib.Papers.ReinfLearning16.MainResults.ReplicaIsing
