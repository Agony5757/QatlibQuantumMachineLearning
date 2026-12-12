module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Tactic.Linarith

/-!
# Principal supports and update filters

Section 4.1 of arXiv:2309.00561v1 identifies each Boolean input with the set of
its nonzero coordinates. A positive k-junta on n coordinates has an algebraic
normal form with fewer than 2^k nonconstant monomials. The union of their
upward filters contains every admissible update generated from an error.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset

variable {n : ℕ}

/-- XOR of all active monomials, represented by the parity of the number of
control sets contained in the current input. -/
def monomialParity (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Bool :=
  decide ((P.filter fun a => a ⊆ x).card % 2 = 1)

/-- Inserting a previously absent gate complements precisely its upward filter. -/
theorem insert_monomial (P : Finset (Finset (Fin n))) (a x : Finset (Fin n)) (ha : a ∉ P) :
    monomialParity (insert a P) x = if a ⊆ x then !(monomialParity P x) else monomialParity P x := by
  rw [monomialParity, filter_insert]
  split
  · rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1), monomialParity]
    generalize (P.filter fun a => a ⊆ x).card = j
    by_cases hj : j % 2 = 1
    · have h : (j + 1) % 2 ≠ 1 := by omega
      simp [h, hj]
    · have h : (j + 1) % 2 = 1 := by omega
      simp [h, hj]
  · rfl

/-- A triangular interpolation on any finite family of inputs. Removing an input
of maximal size allows its coefficient to be solved last. -/
private theorem interpolate_monomials (c : Finset (Fin n) → Bool) (Q : Finset (Finset (Fin n))) :
    ∃ P ⊆ Q, ∀ x ∈ Q, monomialParity P x = c x := by
  induction Q using Finset.strongInductionOn with
  | _ Q ih =>
    by_cases hQ : Q.Nonempty
    · obtain ⟨x,hx,hmax⟩ := exists_max_image Q Finset.card hQ
      obtain ⟨P,hP,hfit⟩ := ih (Q.erase x) (erase_ssubset hx)
      have hpx : x ∉ P := fun hx' => notMem_erase x Q (hP hx')
      have hpq : P ⊆ Q := hP.trans (erase_subset _ _)
      by_cases he : monomialParity P x = c x
      · refine ⟨P,hpq,fun y hy => ?_⟩
        by_cases hxy : y = x
        · exact hxy.symm ▸ he
        exact hfit y (mem_erase.mpr ⟨hxy, hy⟩)
      · refine ⟨insert x P, insert_subset hx hpq, fun y hy => ?_⟩
        rw [insert_monomial P x y hpx]
        split
        next hxy =>
          have eq := eq_of_subset_of_card_le hxy (hmax y hy)
          subst y
          revert he
          cases monomialParity P x <;> cases c x <;> decide
        next hxy =>
          have hne : y ≠ x := by rintro rfl; exact hxy Subset.rfl
          exact hfit y (mem_erase.mpr ⟨hne, hy⟩)
    · rw [not_nonempty_iff_eq_empty.mp hQ]
      exact ⟨∅, Subset.rfl, by simp⟩

/-- Propositions 4.1–4.2. Dependence on at most k coordinates and c(∅)=0
give fewer than 2^k nonempty principal sets on those coordinates. At every
input the output equals the parity of the number of containing filters. -/
theorem positive_junta_principals (c : Finset (Fin n) → Bool) (R : Finset (Fin n)) (k : ℕ)
    (hR : R.card ≤ k) (hdep : ∀ x, c x = c (x ∩ R)) (hzero : c ∅ = false) :
    ∃ P : Finset (Finset (Fin n)), P.card < 2 ^ k ∧
      (∀ a ∈ P, a.Nonempty ∧ a ⊆ R) ∧ ∀ x, monomialParity P x = c x := by
  obtain ⟨P,hP,hfit⟩ := interpolate_monomials c R.powerset
  have hempty : ∅ ∈ R.powerset := mem_powerset.mpr (empty_subset _)
  have hne : ∅ ∉ P := by
    intro h
    have he : (P.filter fun a => a ⊆ ∅) = {∅} := by
      ext a
      simp only [mem_filter, subset_empty, mem_singleton]
      exact ⟨fun ha => ha.2, fun ha => ⟨ha.symm ▸ h, ha⟩⟩
    have hf := hfit ∅ hempty
    rw [monomialParity, he, hzero, card_singleton] at hf
    contradiction
  have hlt : P.card < R.powerset.card := card_lt_card ⟨hP, fun he => hne (he hempty)⟩
  rw [card_powerset] at hlt
  refine ⟨P, hlt.trans_le (Nat.pow_le_pow_right (by decide) hR), ?_, ?_⟩
  · intro a ha
    exact ⟨nonempty_iff_ne_empty.mpr (by rintro rfl; exact hne ha), mem_powerset.mp (hP ha)⟩
  · intro x
    rw [hdep x, ← hfit _ (mem_powerset.mpr (inter_subset_right (s₁ := x) (s₂ := R)))]
    have he : (P.filter fun a => a ⊆ x) = (P.filter fun a => a ⊆ x ∩ R) := by
      apply filter_congr
      intro a ha
      exact ⟨fun h => subset_inter h (mem_powerset.mp (hP ha)), fun h => h.trans inter_subset_left⟩
    rw [monomialParity, monomialParity, he]

/-- Proposition 4.3, Eqs. (87)–(88), including toggling a gate already present. -/
theorem toggle_monomial (b : Bool) (v w : Finset (Fin n)) :
    Bool.xor b (decide (v ⊆ w)) = if v ⊆ w then !b else b := by
  by_cases h : v ⊆ w <;> cases b <;> simp [h]

/-- Membership in the union of the filters of P. -/
def inFilters (P : Finset (Finset (Fin n))) (x : Finset (Fin n)) : Prop := ∃ a ∈ P, a ⊆ x

/-- A true XOR value has at least one selected monomial firing. -/
private theorem parity_in_filters (P : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (h : monomialParity P x = true) : inFilters P x := by
  have he : (P.filter fun a => a ⊆ x).Nonempty := by
    by_contra hne
    rw [monomialParity, not_nonempty_iff_eq_empty.mp hne] at h
    contradiction
  obtain ⟨a,ha⟩ := he
  exact ⟨a, mem_filter.mp ha⟩

/-- Eq. (90). If active gates are above target principals, every error is
also above at least one target principal. -/
theorem error_in_filters (P G : Finset (Finset (Fin n))) (x : Finset (Fin n))
    (hg : ∀ a ∈ G, inFilters P a) (herr : monomialParity G x ≠ monomialParity P x) :
    inFilters P x := by
  by_cases hc : monomialParity P x = true
  · exact parity_in_filters P x hc
  have hh : monomialParity G x = true := by
    revert hc herr
    cases monomialParity P x <;> cases monomialParity G x <;> decide
  obtain ⟨a, ha, hax⟩ := parity_in_filters G x hh
  obtain ⟨u, hu, hua⟩ := hg a ha
  exact ⟨u, hu, hua.trans hax⟩

/-- The invariant survives adding errors, adding corrections above those errors,
and arbitrary trimming of old or newly selected gates. -/
theorem update_in_filters (P G H : Finset (Finset (Fin n)))
    (hg : ∀ a ∈ G, inFilters P a)
    (hstep : ∀ v ∈ H, v ∈ G ∨ ∃ x, monomialParity G x ≠ monomialParity P x ∧ x ⊆ v) :
    ∀ v ∈ H, inFilters P v := by
  intro v hv
  rcases hstep v hv with ho | ⟨x,herr,hx⟩
  · exact hg v ho
  obtain ⟨u,hu,hux⟩ := error_in_filters P G x hg herr
  exact ⟨u,hu,hux.trans hx⟩

end QatlibQuantumMachineLearning.Papers.ExactTNN23
