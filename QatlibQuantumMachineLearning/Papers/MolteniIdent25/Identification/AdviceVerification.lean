/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Mathlib.Data.List.Nodup

/-!
# Verification and prediction for a singleton Boolean concept

[MolteniIdent25], Proposition 1, augments a correctly labeled advice set by a
query labeled zero. When the query already occurs in the advice, the label
can be returned directly. Otherwise the augmented input is distinct-keyed
and has the prescribed length. The printed invalid-data implication supplies
sound rejection; reading the correct label also needs valid-data acceptance.
-/

@[expose] public section

namespace Qatlib.Papers.MolteniIdent25

/-- Every pair in a sample carries its true Boolean label. -/
def CorrectSample {X : Type*} (f : X → Bool) (data : List (X × Bool)) : Prop :=
  ∀ p ∈ data, p.2 = f p.1

/-- A label lookup on advice, followed on a miss by a single Boolean
verification of the fresh input with proposed label false. The second
component records the dataset sent to the verifier, when it is called. -/
def predictWithAdvice {X : Type*} [DecidableEq X]
    (accept : List (X × Bool) → Bool) (advice : List (X × Bool)) (x : X) : Bool × Option (List (X × Bool)) :=
  match advice.lookup x with
  | some label => (label, none)
  | none => (!accept ((x, false) :: advice), some ((x, false) :: advice))

/-- Under both directions of verification, the reduction evaluates every
query, including advice keys, while submitting only legal distinct-key lists. -/
theorem verified_advice_predicts {X : Type*} [DecidableEq X]
    (f : X → Bool) (accept : List (X × Bool) → Bool)
    (advice : List (X × Bool)) (hd : (advice.map Prod.fst).Nodup)
    (ha : CorrectSample f advice)
    (hv : ∀ data, data.length = advice.length + 1 → (data.map Prod.fst).Nodup →
      (accept data = true ↔ CorrectSample f data)) (x : X) :
    (predictWithAdvice accept advice x).1 = f x := by
  unfold predictWithAdvice
  cases h : advice.lookup x with
  | some b =>
    obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
    exact ha (x,b) (by rw [eq]; simp)
  | none =>
    have fresh : x ∉ advice.map Prod.fst := by
      rintro hx
      obtain ⟨p, hp, hx'⟩ := List.mem_map.mp hx
      have := List.lookup_eq_none_iff.mp h p hp
      simp [hx'] at this
    have test := hv ((x,false)::advice) rfl (by simpa using And.intro fresh hd)
    have iff : accept ((x,false)::advice) = true ↔ false = f x := by
      rw [test]
      exact ⟨fun valid => valid (x,false) (by simp), fun hx p hp => by
        rcases List.mem_cons.mp hp with h | h
        · subst p
          exact hx
        · exact ha p h⟩
    cases hal : accept ((x,false)::advice) <;> cases hfx : f x <;> simp_all

/-- The actual query transcript is empty on an advice hit and otherwise
contains exactly one verifier call on the zero-labeled augmentation. -/
theorem advice_verifier_query {X : Type*} [DecidableEq X]
    (accept : List (X × Bool) → Bool) (advice : List (X × Bool)) (x : X) :
    (predictWithAdvice accept advice x).2 =
      if x ∈ advice.map Prod.fst then none else some ((x,false) :: advice) := by
  by_cases h : x ∈ advice.map Prod.fst
  · obtain ⟨p,hp,hx⟩ := List.mem_map.mp h
    have hit : (advice.lookup x).isSome := List.lookup_isSome_iff.mpr ⟨p,hp,by simp [hx]⟩
    obtain ⟨bit,hbit⟩ := Option.isSome_iff_exists.mp hit
    simp [predictWithAdvice, hbit, h]
  · have miss : advice.lookup x = none := List.lookup_eq_none_iff.mpr (by
      intro p hp
      have ne : x ≠ p.1 := fun e => h (List.mem_map.mpr ⟨p,hp,e.symm⟩)
      simpa using ne)
    simp [predictWithAdvice, miss, h]

/-- The constant rejector obeys the printed implication for every concept
and advice size, yet the proposed singleton test mislabels a fresh zero. -/
theorem rejection_alone_fails :
    (∀ (f : Bool → Bool) (t : List (Bool × Bool)), ¬ CorrectSample f t →
      (fun _ : List (Bool × Bool) => false) t = false) ∧
    (predictWithAdvice (fun _ => false) ([] : List (Bool × Bool)) false).1 ≠ false := by
  exact ⟨fun _ _ _ => rfl, by decide⟩

end Qatlib.Papers.MolteniIdent25
