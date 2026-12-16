/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Papers.ExpLearnHuang21.QuantumMemory.BellPauli
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-!
# Postprocessing the stored Bell records

[ExpLearnHuang21], Appendix D.2, Eq. (D7), queries each stored pair of bits
against a Pauli letter chosen after acquisition. The evaluator returns the
signed numerator of the estimator and counts each local sign evaluation.
The final normalization by the number of rounds is a single division.
-/

@[expose] public section

namespace Qatlib.Papers.ExpLearnHuang21

open Qatlib.Concepts.PauliClifford.PauliAlgebra

/-- Multiply the signs from one Bell shot, counting the local outcome lookups. -/
def scoreShot : List (Pauli1 × (Bool × Bool)) → ℝ × ℕ
  | [] => (1,0)
  | (p,z) :: rest =>
    let tail := scoreShot rest
    (bellPauliSign p z * tail.1, tail.2 + 1)

/-- Sum the signed shot scores, accumulating the actual number of lookups. -/
def scoreShots : List (List (Pauli1 × (Bool × Bool))) → ℝ × ℕ
  | [] => (0,0)
  | shot :: rest =>
    let current := scoreShot shot
    let tail := scoreShots rest
    (current.1 + tail.1, current.2 + tail.2)

/-- One pass computes the ordered product and makes precisely one sign
lookup per local record. -/
theorem score_shot_spec (shot : List (Pauli1 × (Bool × Bool))) :
    scoreShot shot = ((shot.map (fun x => bellPauliSign x.1 x.2)).prod, shot.length) := by
  induction shot with
  | nil => rfl
  | cons a tail ih => rcases a with ⟨p,z⟩; simp [scoreShot, ih]

/-- For N shots of n pairs each, the algorithm computes the sum in the
numerator of (D7) using nN local sign lookups. -/
theorem score_shots_spec {n : ℕ} (shots : List (List (Pauli1 × (Bool × Bool))))
    (hsize : ∀ shot ∈ shots, shot.length = n) :
    scoreShots shots =
      ((shots.map fun shot => (shot.map fun x => bellPauliSign x.1 x.2).prod).sum,
       n * shots.length) := by
  induction shots with
  | nil => simp [scoreShots]
  | cons shot rest ih =>
    have h := hsize shot (by simp)
    have ht := ih (fun row hr => hsize row (by simp [hr]))
    simp [scoreShots, score_shot_spec, ht, h, Nat.mul_add, Nat.add_comm]

end Qatlib.Papers.ExpLearnHuang21
