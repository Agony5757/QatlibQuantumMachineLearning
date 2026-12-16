/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Disagreement of the coordinate-reading concept

[MolteniIdent25], Lemma 1, Eqs. (46)–(54), uses a binary prefix to address
an m-bit parameter. We give the m valid addresses the type Fin m and pad the
prefix alphabet with dummy indices. The remaining input suffix is ignored.
Counting all suffixes recovers the ratio between uniform-input disagreement
and normalized Hamming distance.
-/

@[expose] public section

namespace Qatlib.Papers.MolteniIdent25

/-- Value at an address: a valid address reads one parameter bit; all padding
addresses produce the same default answer for every parameter. -/
def coordinateAnswer {m : ℕ} (bits : Fin m → Bool) (pad : ℕ) : Fin (m+pad) → Bool :=
  Fin.addCases bits (fun _ => false)

/-- Counting all addresses and suffixes multiplies the parameter disagreement
count by the size of the suffix alphabet. -/
theorem coordinate_disagreements {m : ℕ} (a b : Fin m → Bool) (pad copies : ℕ) :
    (∑ x : Fin (m+pad) × Fin copies,
      if coordinateAnswer a pad x.1 = coordinateAnswer b pad x.1 then 0 else 1 : ℕ) =
      copies * ∑ i, if a i = b i then 0 else 1 := by
  rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]
  simp [coordinateAnswer, Fin.addCases_left, Fin.addCases_right, Finset.mul_sum]

/-- With a nonempty suffix alphabet and at most m padding addresses, the
uniform disagreement fraction is at least half the normalized Hamming distance. -/
theorem coordinate_smoothness {m : ℕ} (a b : Fin m → Bool) (pad copies : ℕ)
    (hm : 0 < m) (hp : pad ≤ m) (hc : 0 < copies) :
    ((∑ i, if a i = b i then 0 else 1 : ℕ) : ℝ) / m / 2 ≤
      ((∑ x : Fin (m+pad) × Fin copies,
        if coordinateAnswer a pad x.1 = coordinateAnswer b pad x.1 then 0 else 1 : ℕ) : ℝ) /
        ((m+pad : ℕ) * copies : ℕ) := by
  rw [coordinate_disagreements]
  let count := ∑ i, if a i = b i then 0 else 1
  change (count : ℝ) / m / 2 ≤ ((copies * count : ℕ) : ℝ) / _
  push_cast
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc' : (0 : ℝ) < copies := by exact_mod_cast hc
  have hp' : (pad : ℝ) ≤ m := by exact_mod_cast hp
  have hmpos : (0 : ℝ) < m + pad := by positivity
  have base := mul_nonneg (Nat.cast_nonneg (α := ℝ) count) (sub_nonneg.mpr hp')
  field_simp
  nlinarith

end Qatlib.Papers.MolteniIdent25
