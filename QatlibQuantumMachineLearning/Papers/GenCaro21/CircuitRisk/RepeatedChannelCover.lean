/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Information.Channels.RawChannelWord.CptpWordBound.RawChannelWord
public import Qatlib.Concepts.Operator.Norms.SchattenDiamond.DiamondNorm.FiniteDiamondNorm

/-!
# Diamond-norm covers with repeated channel slots

[GenCaro21], Lemma B.4 and Appendix C, Eqs. (C10), (C85)–(C89)
([arXiv:2111.05292v2](https://arxiv.org/abs/2111.05292v2)).
A circuit is a word of CPTP channels on the full register. Equal labels
share a channel, and fixed channels can be assigned singleton sets. The
finite product cover bounds the circuit radius by the sum of slot errors,
counting every reuse. A singleton at initialization contributes its
actual movement through the same bound.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Qatlib.Papers.GenCaro21.CircuitRisk

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.AdaptiveCP.BranchTrace
open Qatlib.Concepts.RawChannelWord.CptpWordBound
open Qatlib.Concepts.SchattenDiamond.DiamondNorm

/-- Interpret a channel word in execution order from right to left. -/
noncomputable def channelWord {ι : Type*} {D : ℕ} (C : ι → QuantumChannel D D) :
    List ι → QuantumChannel D D
  | [] => QuantumChannel.id D
  | i :: w => (channelWord C w).comp (C i)

/-- The diamond distance between the two realizations of a circuit is at
most the sum of the changed channel distances over its slots. -/
theorem channel_word_diamond_le {ι : Type*} {D : ℕ}
    (C E : ι → QuantumChannel D D) (w : List ι) :
    finiteDiamondNorm ((channelWord C w).map - (channelWord E w).map) ≤
      (w.map fun i => finiteDiamondNorm ((C i).map - (E i).map)).sum := by
  induction w with
  | nil => simp [channelWord, (finiteDiamondNorm_algebra D D D 0 0 0).2.2.mpr rfl]
  | cons i w ih =>
    let A := (channelWord C w).map
    let B := (channelWord E w).map
    let X := (C i).map
    let Y := (E i).map
    have hsplit : A.comp X - B.comp Y = A.comp (X - Y) + (A - B).comp Y := by
      ext ρ j k
      simp [A, B, X, Y, LinearMap.comp_apply, sub_eq_add_neg]
    change finiteDiamondNorm (A.comp X - B.comp Y) ≤
      finiteDiamondNorm (X - Y) +
        (w.map fun j => finiteDiamondNorm ((C j).map - (E j).map)).sum
    rw [hsplit]
    calc
      _ ≤ finiteDiamondNorm (A.comp (X - Y)) + finiteDiamondNorm ((A - B).comp Y) :=
        (finiteDiamondNorm_algebra D D D _ _ LinearMap.id).1
      _ ≤ finiteDiamondNorm A * finiteDiamondNorm (X - Y) +
          finiteDiamondNorm (A - B) * finiteDiamondNorm Y :=
        add_le_add (finiteDiamondNorm_algebra D D D (X - Y) 0 A).2.1
          (finiteDiamondNorm_algebra D D D Y 0 (A - B)).2.1
      _ ≤ _ := by
        simpa using add_le_add
          (mul_le_mul_left (g1 D D (channelWord C w)).2.1 (finiteDiamondNorm (X - Y)))
          (mul_le_mul' ih (g1 D D (E i)).2.1)

/-- If each chosen channel is within its local cover radius, the circuit
has radius given by the local budgets repeated according to its word. -/
theorem channel_word_of_local_bounds {ι : Type*} {D : ℕ}
    (C E : ι → QuantumChannel D D) (w : List ι) (r : ι → ℝ≥0∞)
    (h : ∀ i, finiteDiamondNorm ((C i).map - (E i).map) ≤ r i) :
    finiteDiamondNorm ((channelWord C w).map - (channelWord E w).map) ≤ (w.map r).sum := by
  apply (channel_word_diamond_le C E w).trans
  induction w with
  | nil => simp
  | cons i w ih => simpa only [List.map_cons, List.sum_cons] using add_le_add (h i) ih

/-- Composing finite nets for each shared channel gives a circuit cover.
The size is bounded by the product because different local choices can
produce the same channel. -/
theorem exists_channel_word_cover {ι : Type*} [Fintype ι] {D : ℕ}
    (w : List ι) (S : ι → Finset (QuantumChannel D D)) (r : ι → ℝ≥0∞) :
    ∃ cover : Finset (QuantumChannel D D),
      cover.card ≤ ∏ i, (S i).card ∧
      ∀ C : ι → QuantumChannel D D,
        (∀ i, ∃ E ∈ S i, finiteDiamondNorm ((C i).map - E.map) ≤ r i) →
        ∃ F ∈ cover,
          finiteDiamondNorm ((channelWord C w).map - F.map) ≤ (w.map r).sum := by
  classical
  let choices := Fintype.piFinset S
  refine ⟨choices.image (fun E => channelWord E w), ?_, ?_⟩
  · exact Finset.card_image_le.trans_eq (Fintype.card_piFinset S)
  · intro C hC
    choose E hE hr using hC
    exact ⟨channelWord E w, Finset.mem_image.mpr ⟨E, Fintype.mem_piFinset.mpr hE, rfl⟩,
      channel_word_of_local_bounds C E w r hr⟩

/-- Cover selected channel labels and freeze the others at their initial
channels. Each frozen slot contributes its movement bound to the radius. -/
theorem exists_channel_word_cover_with_frozen_slots {ι : Type*} [Fintype ι]
    [DecidableEq ι] {D : ℕ}
    (w : List ι) (selected : Finset ι) (S : ι → Finset (QuantumChannel D D))
    (init : ι → QuantumChannel D D) (r movement : ι → ℝ≥0∞) :
    ∃ cover : Finset (QuantumChannel D D),
      cover.card ≤ ∏ i ∈ selected, (S i).card ∧
      ∀ C : ι → QuantumChannel D D,
        (∀ i ∈ selected, ∃ E ∈ S i, finiteDiamondNorm ((C i).map - E.map) ≤ r i) →
        (∀ i ∉ selected, finiteDiamondNorm ((C i).map - (init i).map) ≤ movement i) →
        ∃ F ∈ cover, finiteDiamondNorm ((channelWord C w).map - F.map) ≤
          (w.map fun i => if i ∈ selected then r i else movement i).sum := by
  classical
  let options : ι → Finset (QuantumChannel D D) :=
    fun i => if i ∈ selected then S i else {init i}
  obtain ⟨cover, hcard, hcover⟩ := exists_channel_word_cover w options
    (fun i => if i ∈ selected then r i else movement i)
  refine ⟨cover, hcard.trans_eq ?_, ?_⟩
  · calc
      (∏ i, (options i).card) = ∏ i, (if i ∈ selected then (S i).card else 1) := by
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ selected <;> simp [options, hi]
      _ = ∏ i ∈ selected, (S i).card := by
        rw [← Finset.prod_filter]
        simp
  · intro C hselected hfrozen
    apply hcover C
    intro i
    by_cases hi : i ∈ selected
    · simpa [options, hi] using hselected i hi
    · exact ⟨init i, by simp [options, hi], by simpa [hi] using hfrozen i hi⟩

end Qatlib.Papers.GenCaro21.CircuitRisk
