/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.PurifyLearn24.MainResults.AdaptiveLikelihood
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# One-sided concentration of complete adaptive likelihoods

[PurifyLearn24], Appendix C.1 uses the probability of a small product
likelihood under the reference transcript law. The centered additive
score and its square sum control the logarithm of that likelihood.
This yields a total-variation bound expressed in the expected quadratic
variation before any choice of quantum ensemble.
-/

set_option autoImplicit false

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped BigOperators

namespace Qatlib.Papers.PurifyLearn24.MainResults

variable {X : Type} [Fintype X]

/-- The likelihood ratio of one local outcome minus one. Its value at
a zero reference mass is irrelevant to a reference expectation. -/
noncomputable def centeredRatio (p q : List X → FinDist X) (u : List X) (x : X) : ℝ :=
  (p u).prob x / (q u).prob x - 1

/-- With absolute continuity at each node the local likelihood increment
is exactly centered, including zero-probability reference outcomes. -/
theorem centered_ratio_mean (p q : List X → FinDist X)
    (h : ∀ u x, (q u).prob x = 0 → (p u).prob x = 0) (u : List X) :
    (∑ x, (q u).prob x * centeredRatio p q u x) = 0 := by
  have hx (x : X) : (q u).prob x * centeredRatio p q u x = (p u).prob x - (q u).prob x := by
    unfold centeredRatio
    rw [mul_sub, mul_one]
    by_cases hq : (q u).prob x = 0
    · rw [h u x hq, hq, zero_div, mul_zero]
    · congr 1
      field_simp
  simp only [hx, Finset.sum_sub_distrib, FinDist.sum_one, sub_self]

private theorem log_step_lower {x : ℝ} (hx : -1 / 2 ≤ x) :
    x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
  have hp : 0 < 1 + x := by linarith
  have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at hi
  have hl : x / (1 + x) ≤ Real.log (1 + x) := by
    have he : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    rw [← he]
    linarith
  apply le_trans _ hl
  apply (le_div_iff₀ hp).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 + 2 * x by linarith)]

private theorem ratio_log_lower (p q : List X → FinDist X) (n : ℕ) (u : List X)
    (xs : MeasureTape X n)
    (hV : tapeVariation (centeredRatio p q) n u xs ≤ 1 / 4)
    (hQ : 0 < adaptiveMass q n u xs) :
    0 < adaptiveMass p n u xs / adaptiveMass q n u xs ∧
      tapeIncrement (centeredRatio p q) n u xs - 2 * tapeVariation (centeredRatio p q) n u xs ≤
        Real.log (adaptiveMass p n u xs / adaptiveMass q n u xs) := by
  induction n generalizing u with
  | zero => norm_num [tapeIncrement, tapeVariation, adaptiveMass]
  | succ n ih =>
    obtain ⟨x, xs⟩ := xs
    let a := centeredRatio p q u x
    let r := adaptiveMass p n (x :: u) xs / adaptiveMass q n (x :: u) xs
    let s := tapeIncrement (centeredRatio p q) n (x :: u) xs
    let v := tapeVariation (centeredRatio p q) n (x :: u) xs
    change a ^ 2 + v ≤ 1 / 4 at hV
    change 0 < (q u).prob x * adaptiveMass q n (x :: u) xs at hQ
    have hlocal : (q u).prob x ≠ 0 := by intro h; rw [h, zero_mul] at hQ; exact lt_irrefl _ hQ
    have htail : 0 < adaptiveMass q n (x :: u) xs :=
      pos_of_mul_pos_right hQ ((q u).nonneg x)
    have hv : 0 ≤ v := tape_variation_nonneg (centeredRatio p q) n (x :: u) xs
    have ha : -1 / 2 ≤ a := by
      have ha2 : a ^ 2 ≤ 1 / 4 := le_trans (le_add_of_nonneg_right hv) hV
      have h := (sq_le_sq₀ (abs_nonneg a) (by norm_num : 0 ≤ (1 : ℝ) / 2)).mp
        (by norm_num; exact ha2)
      simpa only [neg_div] using (abs_le.mp h).1
    have htailV : v ≤ 1 / 4 := (le_add_of_nonneg_left (sq_nonneg a)).trans hV
    obtain ⟨hr, hbound⟩ := ih (x :: u) xs htailV htail
    have hratio : adaptiveMass p (n+1) u (x, xs) / adaptiveMass q (n+1) u (x, xs) =
        (1 + a) * r := by
      dsimp only [adaptiveMass, r, a, centeredRatio]
      have hs : 1 + ((p u).prob x / (q u).prob x - 1) = (p u).prob x / (q u).prob x := by ring
      rw [hs, div_mul_div_comm]
    rw [hratio]
    have hp : 0 < 1 + a := by linarith
    refine ⟨mul_pos hp hr, ?_⟩
    rw [Real.log_mul hp.ne' hr.ne']
    change a + s - 2 * (a ^ 2 + v) ≤ Real.log (1 + a) + Real.log r
    linarith [log_step_lower ha]

variable [DecidableEq X]

/-- A two-sided test of the additive score and a one-sided test of its
square sum suffice to exclude a small product likelihood. The resulting
total-variation estimate charges the exact reference expectation of the
quadratic variation, including when the local variances depend on history. -/
theorem adaptive_tv_from_variation (p q : List X → FinDist X)
    (h : ∀ u x, (q u).prob x = 0 → (p u).prob x = 0)
    (n : ℕ) (u : List X) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    tvDist (adaptiveLaw p n u) (adaptiveLaw q n u) ≤
      (1 / ε ^ 2 + 1 / ε) *
        (∑ xs : MeasureTape X n, adaptiveMass q n u xs * tapeVariation (centeredRatio p q) n u xs)
        + (1 - Real.exp (-3 * ε)) := by
  classical
  let S := tapeIncrement (centeredRatio p q) n u
  let V := tapeVariation (centeredRatio p q) n u
  let Q := adaptiveMass q n u
  let P := adaptiveMass p n u
  let α := Real.exp (-3 * ε)
  have hα : 0 ≤ α := (Real.exp_pos _).le
  have hα₁ : α ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have ht := leaf_tv_threshold (adaptiveLaw p n u) (adaptiveLaw q n u) hα hα₁
  change _ ≤ (∑ xs ∈ Finset.univ.filter (fun xs => P xs / Q xs ≤ α), Q xs) + (1 - α) at ht
  refine ht.trans (add_le_add ?_ le_rfl)
  rw [Finset.sum_filter]
  have hterm (xs : MeasureTape X n) :
      (if P xs / Q xs ≤ α then Q xs else 0) ≤ Q xs * ((S xs) ^ 2 / ε ^ 2 + V xs / ε) := by
    have hn := (adaptiveLaw q n u).nonneg xs
    have hv : 0 ≤ V xs := tape_variation_nonneg _ _ _ _
    by_cases hbad : P xs / Q xs ≤ α
    · rw [ite_eq_left hbad]
      rcases hn.eq_or_lt with hz | hp
      · change 0 = Q xs at hz
        rw [← hz, zero_mul]
      · change 0 < Q xs at hp
        have hd : S xs ≤ -ε ∨ ε ≤ V xs := by
          by_contra hs
          have hs₁ : -ε < S xs := lt_of_not_ge (fun hx => hs (Or.inl hx))
          have hs₂ : V xs < ε := lt_of_not_ge (fun hx => hs (Or.inr hx))
          obtain ⟨hr, hlo⟩ := ratio_log_lower p q n u xs (hs₂.le.trans hε₁) hp
          have hlog := Real.strictMonoOn_log.monotoneOn hr (Real.exp_pos _) hbad
          rw [Real.log_exp] at hlog
          change S xs - 2 * V xs ≤ Real.log (P xs / Q xs) at hlo
          linarith [hs₁, hs₂]
        have h1 : 1 ≤ (S xs) ^ 2 / ε ^ 2 + V xs / ε := by
          rcases hd with hs | hs
          · have hab : ε ≤ |S xs| := by rw [abs_of_nonpos (by linarith)]; linarith
            have hsq := pow_le_pow_left₀ hε.le hab 2
            rw [sq_abs] at hsq
            have hle := (le_div_iff₀ (pow_pos hε 2)).mpr (by simpa using hsq : 1 * ε ^ 2 ≤ (S xs) ^ 2)
            linarith [div_nonneg hv hε.le]
          · have hle := (le_div_iff₀ hε).mpr (by simpa using hs : 1 * ε ≤ V xs)
            linarith [div_nonneg (sq_nonneg (S xs)) (sq_nonneg ε)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hp.le
    · rw [ite_eq_right hbad]
      exact mul_nonneg hn (add_nonneg
        (div_nonneg (sq_nonneg _) (sq_nonneg _)) (div_nonneg hv hε.le))
  calc
    _ ≤ ∑ xs, Q xs * ((S xs) ^ 2 / ε ^ 2 + V xs / ε) :=
      Finset.sum_le_sum fun xs _ => hterm xs
    _ = (∑ xs, Q xs * (S xs) ^ 2) / ε ^ 2 + (∑ xs, Q xs * V xs) / ε := by
      simp only [mul_add, mul_div_assoc, Finset.sum_add_distrib, Finset.sum_div]
    _ = _ := by
      have he : (∑ xs, Q xs * (S xs) ^ 2) = ∑ xs, Q xs * V xs :=
        adaptive_increment_second q (centeredRatio p q) (centered_ratio_mean p q h) n u
      rw [he]
      change _ = (1 / ε ^ 2 + 1 / ε) * (∑ xs, Q xs * V xs)
      ring

/-- A uniform bound on the local reference second moment yields a finite
adaptive transcript indistinguishability bound growing linearly with
the number of measurement rounds at fixed threshold. -/
theorem adaptive_tv_from_local (p q : List X → FinDist X)
    (h : ∀ u x, (q u).prob x = 0 → (p u).prob x = 0)
    (B : ℝ) (hB : ∀ u, ∑ x, (q u).prob x * (centeredRatio p q u x) ^ 2 ≤ B)
    (n : ℕ) (u : List X) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 4) :
    tvDist (adaptiveLaw p n u) (adaptiveLaw q n u) ≤
      (1 / ε ^ 2 + 1 / ε) * ((n : ℝ) * B) + (1 - Real.exp (-3 * ε)) :=
  (adaptive_tv_from_variation p q h n u hε hε₁).trans (add_le_add
    (mul_le_mul_of_nonneg_left (adaptive_variation_le q _ B hB n u) (by positivity)) le_rfl)

end Qatlib.Papers.PurifyLearn24.MainResults
