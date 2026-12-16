/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Information.Statistics.ShadowModels.ShadowChannel.TensorPauliShadowStatistics
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Simultaneous one-site readout at a fixed shot count

[ManyBodyLearn21], Appendix A just before Lemma 1 and (A7)–(A13).
On the all-zero input every true Z expectation is one. A site at which Z was
never selected has shadow estimate zero regardless of the observed signs.
The count below separates fixed-site from simultaneous accuracy.
-/

@[expose] public section

set_option autoImplicit false

namespace Qatlib.Papers.ManyBodyLearn21

open Qatlib.Concepts.ShadowModels.ShadowChannel Filter
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Classical BigOperators Topology

/-- Removing the Z option at each shot leaves exactly two choices per shot. -/
theorem missing_axes_card (T : ℕ) :
    Fintype.card {a : Fin T → Fin 3 // ∀ t, a t ≠ 2} = 2^T := by
  let e : {a : Fin T → Fin 3 // ∀ t, a t ≠ 2} ≃ (Fin T → Fin 2) := {
    toFun := fun a t => ⟨(a.val t).val, by
      have h := a.property t
      have hl := (a.val t).isLt
      have hn : (a.val t).val ≠ 2 := fun he => h (Fin.ext he)
      omega⟩
    invFun := fun b => ⟨fun t => (b t).castSucc, fun t h => by
      have he := congrArg Fin.val h
      have hl := (b t).isLt
      simp at he
      omega⟩
    left_inv := fun a => by rfl
    right_inv := fun b => by rfl }
  simpa using Fintype.card_congr e

/-- For n independent uniform axis schedules the exact probability that every
site saw Z at least once in T shots is (1−(2/3)^T)^n. -/
theorem all_sites_seen (n T : ℕ) :
    (Fintype.card (Fin n → {a : Fin T → Fin 3 // ¬ ∀ t, a t ≠ 2}) : ℝ) /
      Fintype.card (Fin n → Fin T → Fin 3) = (1-(2/3:ℝ)^T)^n := by
  have hm := missing_axes_card T
  have h := Fintype.card_subtype_compl (fun a : Fin T → Fin 3 => ∀ t, a t ≠ 2)
  simp only [Fintype.card_fun, Fintype.card_fin, hm] at h ⊢
  rw [h, Nat.cast_pow, Nat.cast_sub (Nat.pow_le_pow_left (by decide : 2 ≤ 3) T),
    Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  push_cast
  rw [← div_pow]
  apply congrArg (fun x : ℝ => x^n)
  rw [div_pow]
  field_simp

/-- A missing Z basis forces the actual local snapshot estimate to vanish,
with arbitrary observed signs and all measurement records retained. -/
theorem simultaneous_needs_axes (n T : ℕ) (a : Fin n → Fin T → Fin 3)
    (b : Fin n → Fin T → Bool)
    (h : ∀ i, |(∑ t, tensorPauliLocalValue (some 2) (a i t,b i t))/(T:ℝ)-1| < 1) :
    ∀ i, ∃ t, a i t = 2 := by
  intro i
  by_contra! hn
  have hf t : tensorPauliLocalValue (some 2) (a i t,b i t) = 0 := by
    simp [tensorPauliLocalValue, hn t]
  simpa [hf] using h i

/-- With independent uniform axes and any conditional law of the observed
signs, the probability of approximating all target Z values of one to
error strictly below one is bounded by the explicit axis-coverage probability. -/
theorem joint_accuracy_upper (n T : ℕ)
    (law : (Fin n → Fin T → Fin 3) → FinDist (Fin n → Fin T → Bool)) :
    (∑ a : Fin n → Fin T → Fin 3, ∑ b ∈ Finset.univ.filter (fun b : Fin n → Fin T → Bool =>
      ∀ i, |(∑ t, tensorPauliLocalValue (some 2) (a i t,b i t))/(T:ℝ)-1| < 1),
      (law a).prob b) / Fintype.card (Fin n → Fin T → Fin 3) ≤ (1-(2/3:ℝ)^T)^n := by
  let seen := fun (a : Fin n → Fin T → Fin 3) => ∀ i, ¬∀ t, a i t ≠ 2
  let event := fun (a : Fin n → Fin T → Fin 3) (b : Fin n → Fin T → Bool) =>
    ∀ i, |(∑ t, tensorPauliLocalValue (some 2) (a i t,b i t))/(T:ℝ)-1| < 1
  have hr (a : Fin n → Fin T → Fin 3) :
      (∑ b ∈ Finset.univ.filter (event a), (law a).prob b) ≤ if seen a then 1 else 0 := by
    split_ifs with h
    · apply le_trans (b := ∑ b, (law a).prob b) ?_ (law a).sum_one.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun b _ _ => (law a).nonneg b)
    · have hf (b : Fin n → Fin T → Bool) : ¬event a b := by
        intro hb
        apply h
        intro i hi
        obtain ⟨t, ht⟩ := simultaneous_needs_axes n T a b hb i
        exact hi t ht
      simp [hf]
  let e : {a : Fin n → Fin T → Fin 3 // seen a} ≃ (Fin n → {a : Fin T → Fin 3 // ¬∀ t, a t ≠ 2}) := {
    toFun := fun a i => ⟨a.val i,a.property i⟩
    invFun := fun a => ⟨fun i => (a i).val, fun i => (a i).property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← all_sites_seen, ← Fintype.card_congr e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ a, if seen a then (1:ℝ) else 0 := Finset.sum_le_sum fun a _ => hr a
    _ = _ := by rw [← Finset.sum_filter]; simp [Fintype.card_subtype]

/-- The simultaneous-accuracy upper bound tends to zero for any fixed T as
the number of sites grows. -/
theorem fixed_shots_limit (T : ℕ) :
    Tendsto (fun n : ℕ => (1-(2/3:ℝ)^T)^n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_lt_one
  · exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  · have hp : 0 < (2/3:ℝ)^T := by positivity
    linarith

end Qatlib.Papers.ManyBodyLearn21
