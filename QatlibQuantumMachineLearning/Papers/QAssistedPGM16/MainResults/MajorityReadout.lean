/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Probability.Distributions.ProbabilityCore.Concentration.ProbabilityInterfacesDefs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Unequal-size embedding and majority readout

Equations (6) and (8) of arXiv:1609.02542v4 use disjoint, nonempty subgraphs with
potentially different sizes. The sign of the sum of the physical spins is a
strict majority, and its zero value is represented by `none`.
-/

set_option autoImplicit false

open scoped BigOperators
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.ProbabilityCore.Concentration (eventMass)

namespace Qatlib.Papers.QAssistedPGM16.MainResults.MajorityReadout

variable {N : ℕ} {Q : Fin N → ℕ}

/-- A physical site consists of a logical subgraph index and a site in that subgraph. -/
abbrev PhysicalSite (Q : Fin N → ℕ) := Σ i : Fin N, Fin (Q i)

/-- The physical width is the sum of the sizes of the disjoint subgraphs. -/
theorem physical_width (Q : Fin N → ℕ) : Fintype.card (PhysicalSite Q) = ∑ i, Q i := by
  simp [PhysicalSite, Fintype.card_sigma]

/-- Equation (6) replicates a logical value at each physical site of its subgraph. -/
def encode (Q : Fin N → ℕ) (s : Fin N → Bool) (j : PhysicalSite Q) : Bool := s j.1

/-- Count the physical sites that have a given Boolean spin. -/
def countBit (z : PhysicalSite Q → Bool) (i : Fin N) (b : Bool) : ℕ :=
  (Finset.univ.filter fun j : Fin (Q i) => z ⟨i, j⟩ = b).card

/-- Every physical site belongs to exactly one of the two spin populations. -/
theorem counts_add (z : PhysicalSite Q → Bool) (i : Fin N) :
    countBit z i false + countBit z i true = Q i := by
  have h (b : Bool) : (¬ b = false) = (b = true) := by cases b <;> decide
  simpa only [countBit, h, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j : Fin (Q i) => z ⟨i, j⟩ = false))

/-- The majority decoder of Eq. (8), with the zero magnetization scored as a tie. -/
def decode (z : PhysicalSite Q → Bool) (i : Fin N) : Option Bool :=
  if countBit z i false < countBit z i true then some true
  else if countBit z i true < countBit z i false then some false else none

/-- Number of sites in a subgraph whose spin differs from the encoded logical spin. -/
def blockErrors (s : Fin N → Bool) (z : PhysicalSite Q → Bool) (i : Fin N) : ℕ :=
  countBit z i (!(s i))

/-- Exactly the readouts with strictly fewer than half corrupted sites decode correctly. -/
theorem decode_correct_iff (s : Fin N → Bool) (z : PhysicalSite Q → Bool) (i : Fin N) :
    decode z i = some (s i) ↔ 2 * blockErrors s z i < Q i := by
  have h := counts_add z i
  by_cases ht : countBit z i false < countBit z i true
  · cases hs : s i <;> simp [decode, blockErrors, hs, ht] <;> omega
  · by_cases hf : countBit z i true < countBit z i false
    all_goals cases hs : s i <;> simp [decode, blockErrors, hs, ht, hf] <;> omega

/-- The sign readout reports a tie exactly when half the sites are corrupt. -/
theorem decode_tie_iff (s : Fin N → Bool) (z : PhysicalSite Q → Bool) (i : Fin N) :
    decode z i = none ↔ 2 * blockErrors s z i = Q i := by
  have h := counts_add z i
  by_cases ht : countBit z i false < countBit z i true
  · cases hs : s i <;> simp [decode, blockErrors, hs, ht] <;> omega
  · by_cases hf : countBit z i true < countBit z i false
    all_goals cases hs : s i <;> simp [decode, blockErrors, hs, ht, hf] <;> omega

/-- Reading the undamaged embedding returns the entire logical word. -/
theorem decode_encode (s : Fin N → Bool) (hQ : ∀ i, 0 < Q i) :
    decode (encode Q s) = fun i => some (s i) := by
  funext i
  apply (decode_correct_iff s (encode Q s) i).2
  have hi := hQ i
  cases hs : s i <;> simpa [blockErrors, countBit, encode, hs] using hi

/-- For any joint distribution of physical readouts, the whole-word error probability is
bounded by the sum of the probabilities of reaching half errors in individual subgraphs. -/
theorem failure_mass_le (s : Fin N → Bool) (p : FinDist (PhysicalSite Q → Bool)) :
    eventMass p (fun z => ∃ i, decode z i ≠ some (s i)) ≤
      ∑ i, eventMass p (fun z => Q i ≤ 2 * blockErrors s z i) := by
  classical
  simp only [eventMass, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : ∃ i, decode z i ≠ some (s i)
  · obtain ⟨i, hi⟩ := hz
    have he : Q i ≤ 2 * blockErrors s z i :=
      Nat.le_of_not_gt (fun h => hi ((decode_correct_iff s z i).2 h))
    rw [ite_eq_left (show ∃ j, decode z j ≠ some (s j) from ⟨i, hi⟩)]
    calc
      p.prob z = (if Q i ≤ 2 * blockErrors s z i then p.prob z else 0) := (ite_eq_left he).symm
      _ ≤ _ := Finset.single_le_sum
        (f := fun j : Fin N => if Q j ≤ 2 * blockErrors s z j then p.prob z else 0)
        (fun j _ => by split <;> simp [p.nonneg]) (Finset.mem_univ i)
  · rw [ite_eq_right hz]
    exact Finset.sum_nonneg (fun j _ => by split <;> simp [p.nonneg])

end Qatlib.Papers.QAssistedPGM16.MainResults.MajorityReadout
