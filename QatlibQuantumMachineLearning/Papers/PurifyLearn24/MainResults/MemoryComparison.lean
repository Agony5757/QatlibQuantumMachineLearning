/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.MemorySecondMoment
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.ProjectiveMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The local symmetric comparison for a bounded-memory instrument

For [PurifyLearn24], Appendix C.2.b, contraction of a two-copy effect
against the normalized symmetric operator has a centered likelihood
with a swap contribution. Its reference variance is at most the ratio
of the memory dimension to the input dimension. The comparison uses
actual two-stage effects and includes outcomes of zero reference mass.
-/

set_option autoImplicit false

open Matrix
open Qatlib.Foundations.MatrixGeometry.StochasticFrame (swap swap_adjoint swap_squared)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators ComplexOrder Kronecker

namespace Qatlib.Papers.PurifyLearn24.MainResults

private theorem memory_trace_swap {J : Type} [Fintype J] [DecidableEq J] :
    (swap (I := J)).trace = (Fintype.card J : ℂ) := by
  let V : Matrix (J × J) (J × J) ℂ := Qatlib.Foundations.PureStateMath.permMatrix Prod.swap
  have hV : swap (I := J) = V := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [swap, V, Qatlib.Foundations.PureStateMath.permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix, Equiv.prodComm_apply, Prod.ext_iff, eq_comm, and_comm]
  have h := trace_kron_swap (1 : Matrix J J ℂ) (1 : Matrix J J ℂ)
  rw [hV]
  simpa only [V, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.trace_one] using h

private theorem effect_trace_zero {I : Type} [Fintype I] {F : Matrix I I ℂ}
    (hF : F.PosSemidef) (h : F.trace.re = 0) : F = 0 :=
  (Matrix.PosSemidef.trace_eq_zero_iff hF).mp (Complex.ext h (Complex.nonneg_iff.mp hF.trace_nonneg).2.symm)

private theorem effect_trace_sums {D : ℕ} {X : Type} [Fintype X]
    (F : X → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (hF : (∑ z, F z) = 1) :
    (∑ z, (F z).trace.re) = (D : ℝ) ^ 2 ∧ (∑ z, (F z * swap).trace.re) = (D : ℝ) := by
  constructor
  · simp only [← Complex.re_sum, ← Matrix.trace_sum, hF, Matrix.trace_one, Complex.natCast_re]
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, pow_two]
  · simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, hF, Matrix.one_mul,
      memory_trace_swap, Complex.natCast_re, Fintype.card_fin]

/-- Measuring the unnormalized symmetric operator against a positive effect gives nonnegative mass. -/
theorem sym_effect_nonneg {D : ℕ} {F : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (hF : F.PosSemidef) : 0 ≤ F.trace.re + (F * swap).trace.re := by
  let V : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ := 1 + swap
  have hV : Vᴴ = V := by simp [V, swap_adjoint]
  have hVV : V * V = V + V := by
    simp only [V, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, swap_squared]
    abel
  have he : (Vᴴ * F * V).trace = ((V + V) * F).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hV, hVV]
  have h := (Complex.nonneg_iff.mp (hF.conjTranspose_mul_mul_same V).trace_nonneg).1
  rw [he, Matrix.trace_mul_comm, Matrix.mul_add, Matrix.trace_add, Complex.add_re] at h
  dsimp only [V] at h
  simp only [Matrix.mul_add, Matrix.mul_one, Matrix.trace_add, Complex.add_re] at h
  linarith

/-- The scalar contraction of the two-copy maximally mixed state with
the effect corresponding to an observed outcome. -/
noncomputable def refEffectMass {D : ℕ} (F : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : ℝ :=
  F.trace.re / (D : ℝ) ^ 2

/-- The scalar contraction of the normalized symmetric two-copy operator
with the same observed effect. For positive `D` its denominator is `D(D+1)`. -/
noncomputable def symEffectMass {D : ℕ} (F : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) : ℝ :=
  (F.trace.re + (F * swap).trace.re) / ((D : ℝ) * ((D : ℝ) + 1))

/-- The normalized outcome law under the maximally mixed pair. -/
noncomputable def refEffectLaw {D : ℕ} {X : Type} [Fintype X] (hD : 0 < D)
    (F : X → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (hF : (∑ z, F z) = 1)
    (hP : ∀ z, (F z).PosSemidef) : FinDist X where
  prob z := refEffectMass (F z)
  nonneg z := div_nonneg (Complex.nonneg_iff.mp (hP z).trace_nonneg).1 (sq_nonneg _)
  sum_one := by
    have hd : 0 < (D : ℝ) := by exact_mod_cast hD
    simp only [refEffectMass, ← Finset.sum_div, (effect_trace_sums F hF).1,
      div_self (pow_ne_zero _ hd.ne')]

/-- The normalized outcome law from the positive symmetric comparison. -/
noncomputable def symEffectLaw {D : ℕ} {X : Type} [Fintype X] (hD : 0 < D)
    (F : X → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) (hF : (∑ z, F z) = 1)
    (hP : ∀ z, (F z).PosSemidef) : FinDist X where
  prob z := symEffectMass (F z)
  nonneg z := div_nonneg (sym_effect_nonneg (hP z)) (by positivity)
  sum_one := by
    have hd : 0 < (D : ℝ) := by exact_mod_cast hD
    simp only [symEffectMass, ← Finset.sum_div, Finset.sum_add_distrib,
      (effect_trace_sums F hF).1, (effect_trace_sums F hF).2]
    field_simp [hd.ne', show (D : ℝ) + 1 ≠ 0 by positivity]

/-- A zero-mass reference outcome also has zero symmetric comparison mass. -/
theorem sym_ref_zero {D : ℕ} {F : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ}
    (hD : 0 < D) (hP : F.PosSemidef) (h : refEffectMass F = 0) : symEffectMass F = 0 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have ht := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ hd.ne')
  rw [effect_trace_zero hP ht]
  simp [symEffectMass]

/-- At an outcome of positive reference mass, the symmetric comparison's
likelihood ratio has the centered swap form. -/
theorem sym_ratio {D : ℕ} (F : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ)
    (hD : 0 < D) (hF : F.trace.re ≠ 0) :
    symEffectMass F / refEffectMass F - 1 =
      (D : ℝ) / ((D : ℝ) + 1) * ((F * swap).trace.re / F.trace.re - 1 / (D : ℝ)) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  unfold symEffectMass refEffectMass
  field_simp [hF, hd.ne', show (D : ℝ) + 1 ≠ 0 by positivity]
  ring

/-- The symmetric two-copy comparison has bounded local quadratic
variation under the actual bounded-memory reference law. -/
theorem memory_sym_var {n k : ℕ} {S X : Type} [Fintype S] [Fintype X]
    (M : S → Matrix (Fin (2 ^ k)) (Fin (2 ^ n)) ℂ)
    (E : S → X → Matrix (Fin (2 ^ k) × Fin (2 ^ n)) (Fin (2 ^ k) × Fin (2 ^ n)) ℂ)
    (hM : (∑ s, (M s)ᴴ * M s) = 1) (hEc : ∀ s, (∑ x, E s x) = 1)
    (hE : ∀ s x, (E s x).PosSemidef) :
    (∑ z : S × X, let F := memoryEffect (M z.1) (E z.1 z.2)
      refEffectMass F * (symEffectMass F / refEffectMass F - 1) ^ 2) ≤ (2 : ℝ) ^ k / 2 ^ n := by
  classical
  let D := 2 ^ n
  let d : ℝ := D
  let F (z : S × X) := memoryEffect (M z.1) (E z.1 z.2)
  let p (z : S × X) := refEffectMass (F z)
  let t (z : S × X) := (F z).trace.re
  let v (z : S × X) := (F z * swap).trace
  let r (z : S × X) := (v z).re / t z
  have hD : 0 < D := by dsimp only [D]; positivity
  have hd : 0 < d := by
    change 0 < (D : ℝ)
    exact_mod_cast hD
  have hP (z : S × X) : (F z).PosSemidef := memory_eff_pos _ (hE z.1 z.2)
  have ht (z : S × X) : 0 ≤ t z := (Complex.nonneg_iff.mp (hP z).trace_nonneg).1
  have hz (z : S × X) (h : t z = 0) : F z = 0 := effect_trace_zero (hP z) h
  have hs : (∑ z, F z) = 1 := by
    rw [Fintype.sum_prod_type]
    exact memory_eff_sum M E hM hEc
  obtain ⟨hts, hvs⟩ : (∑ z, t z) = d ^ 2 ∧ (∑ z, (v z).re) = d := effect_trace_sums F hs
  have hp (z : S × X) : p z = t z / d ^ 2 := rfl
  have hps : (∑ z, p z) = 1 := by
    simp_rw [hp]
    rw [← Finset.sum_div, hts, div_self (pow_ne_zero _ hd.ne')]
  have hpr (z : S × X) : p z * r z = (v z).re / d ^ 2 := by
    rw [hp]
    by_cases h : t z = 0
    · simp [r, h, v, hz z h]
    · dsimp only [r]
      field_simp [h, hd.ne']
  have hmean : (∑ z, p z * r z) = 1 / d := by
    simp_rw [hpr]
    rw [← Finset.sum_div, hvs]
    field_simp [hd.ne']
  have hbound : (∑ z, p z * r z ^ 2) ≤ (2 : ℝ) ^ k / 2 ^ n := by
    calc
      _ ≤ ∑ z, (‖v z‖ ^ 2 / t z) / d ^ 2 := by
        apply Finset.sum_le_sum
        intro z _
        have hiden : p z * r z ^ 2 = ((v z).re ^ 2 / t z) / d ^ 2 := by
          rw [hp]
          by_cases h : t z = 0
          · simp [h, r]
          · dsimp only [r]
            field_simp [h, hd.ne']
        rw [hiden]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        apply div_le_div_of_nonneg_right _ (ht z)
        rw [← sq_abs (v z).re]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      _ ≤ _ := by
        rw [← Finset.sum_div, Fintype.sum_prod_type]
        simpa only [v, t, F, d, D, Nat.cast_pow, Nat.cast_ofNat] using memory_swap_ref M E hM hEc hE
  have hcenter : (∑ z, p z * (r z - 1 / d) ^ 2) ≤ ∑ z, p z * r z ^ 2 := by
    have he (z : S × X) : p z * (r z - 1 / d) ^ 2 =
        p z * r z ^ 2 + (p z * (1 / d) ^ 2 - 2 * (1 / d) * (p z * r z)) := by ring
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hps, hmean]
    nlinarith [sq_nonneg (1 / d)]
  refine (Finset.sum_le_sum (fun z _ => ?_)).trans (hcenter.trans hbound)
  change p z * (symEffectMass (F z) / p z - 1) ^ 2 ≤ p z * (r z - 1 / d) ^ 2
  by_cases h : t z = 0
  · simp [hp, h]
  · rw [show symEffectMass (F z) / p z - 1 = d / (d + 1) * (r z - 1 / d) from sym_ratio (F z) hD h,
      mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by rw [hp]; exact div_nonneg (ht z) (sq_nonneg _))
    have hc : (d / (d + 1)) ^ 2 ≤ 1 := by
      have hh : d / (d + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      exact (sq_le_sq₀ (by positivity) zero_le_one).mpr hh |>.trans_eq (one_pow _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (sq_nonneg (r z - 1 / d))

end Qatlib.Papers.PurifyLearn24.MainResults
