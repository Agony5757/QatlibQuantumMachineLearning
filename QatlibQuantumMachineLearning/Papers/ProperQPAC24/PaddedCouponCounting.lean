module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Abel

/-!
# Counting cancelled padding coordinates

For each observed coupon, its modular signature entry is the sum of the independent uniform
padding symbols attached to its occurrences. Updating a single occurrence gives an exact
equidistribution identity for this sum. The resulting union bound includes the zero signature.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset

private theorem sum_single_update {I G : Type*} [DecidableEq I] [AddCommGroup G]
    (s : Finset I) (r : I) (hr : r ∈ s) (x : I → G) (v : G) :
    (∑ j ∈ s, Function.update x r v j) = (∑ j ∈ s, x j) - x r + v := by
  calc
    _ = (∑ j ∈ s.erase r, Function.update x r v j) + v := by
      rw [← s.sum_erase_add (Function.update x r v) hr, Function.update_self]
    _ = (∑ j ∈ s.erase r, x j) + v := by
      congr 1
      exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    _ = _ := by rw [← s.sum_erase_add x hr, add_sub_cancel_right]

private noncomputable def zeroSumSplit {I G : Type*} [Fintype I] [Fintype G]
    [DecidableEq I] [DecidableEq G] [AddCommGroup G]
    (s : Finset I) (r : I) (hr : r ∈ s) :
    (I → G) ≃ G × ↥(univ.filter fun x : I → G => (∑ j ∈ s, x j) = 0) where
  toFun x :=
    (∑ j ∈ s, x j, ⟨Function.update x r (x r - ∑ j ∈ s, x j), by
      rw [mem_filter, sum_single_update s r hr]
      exact ⟨mem_univ _, by abel⟩⟩)
  invFun y := Function.update y.2.val r (y.2.val r + y.1)
  left_inv x := by
    funext j
    by_cases hj : j = r
    · subst j
      simp
    · simp [Function.update_of_ne hj]
  right_inv y := by
    have hy : (∑ j ∈ s, y.2.val j) = 0 := (mem_filter.mp y.2.property).2
    have hsum : (∑ j ∈ s, Function.update y.2.val r (y.2.val r + y.1) j) = y.1 := by
      rw [sum_single_update s r hr, hy]
      abel
    apply Prod.ext
    · exact hsum
    · apply Subtype.ext
      funext j
      by_cases hj : j = r
      · subst j
        simp [hsum]
      · simp only [Function.update_of_ne hj]

/-- Prescribing a zero sum on any nonempty coordinate set costs a factor of exactly `p`
in the number of padding words. This holds also for composite `p`. -/
theorem card_padding_zero_sum_mul {t p : ℕ} [NeZero p] (s : Finset (Fin t))
    (hs : s.Nonempty) :
    p * (univ.filter fun x : Fin t → ZMod p => (∑ j ∈ s, x j) = 0).card = p ^ t := by
  obtain ⟨r, hr⟩ := hs
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Fintype.card_coe] using
    (Fintype.card_congr (zeroSumSplit (G := ZMod p) s r hr)).symm

/-- Padding words for which some observed coupon has zero total modular frequency. -/
def cancelledPadding {I : Type*} [DecidableEq I] {t p : ℕ} [NeZero p]
    (i : Fin t → I) : Finset (Fin t → ZMod p) :=
  univ.filter fun x => ∃ r : Fin t,
    (∑ j ∈ univ.filter (fun j => i j = i r), x j) = 0

/-- The fraction of padding words losing an observed coupon from the signature is at most
the number of distinct observed coupons divided by `p`. -/
theorem cancelledPadding_card_mul_le_range {I : Type*} [DecidableEq I] {t p : ℕ} [NeZero p]
    (i : Fin t → I) : p * (cancelledPadding (p := p) i).card ≤ (univ.image i).card * p ^ t := by
  let fiber (q : I) : Finset (Fin t → ZMod p) :=
    univ.filter fun x => (∑ j ∈ univ.filter (fun j => i j = q), x j) = 0
  have hcover : cancelledPadding (p := p) i = (univ.image i).biUnion fiber := by
    ext x
    simp only [cancelledPadding, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, fiber]
    exact ⟨fun ⟨r, hr⟩ => ⟨i r, ⟨r, rfl⟩, hr⟩,
      fun ⟨q, ⟨r, hr⟩, hq⟩ => ⟨r, hr.symm ▸ hq⟩⟩
  calc
    p * (cancelledPadding (p := p) i).card ≤
        p * ∑ q ∈ univ.image i, (fiber q).card := by
      rw [hcover]
      exact Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ q ∈ univ.image i, p * (fiber q).card := Finset.mul_sum _ _ _
    _ = _ := by
      have h (q : I) (hq : q ∈ univ.image i) : p * (fiber q).card = p ^ t := by
        obtain ⟨r, _, hr⟩ := mem_image.mp hq
        exact card_padding_zero_sum_mul _ ⟨r, by simp [hr]⟩
      rw [sum_congr rfl h]
      simp

/-- In particular, at most a `t / p` fraction of padding words lose an observed coupon. -/
theorem cancelledPadding_card_mul_le {I : Type*} [DecidableEq I] {t p : ℕ} [NeZero p]
    (i : Fin t → I) : p * (cancelledPadding (p := p) i).card ≤ t * p ^ t :=
  (cancelledPadding_card_mul_le_range i).trans <|
    Nat.mul_le_mul_right _ (card_image_le.trans_eq (by simp))

/-- The finite set of length-`t` coupon words drawn from `S`. -/
def couponWords {I : Type*} [DecidableEq I] (S : Finset I) (t : ℕ) : Finset (Fin t → I) :=
  Fintype.piFinset fun _ => S

/-- The cardinality of the set of allowed coupon words. -/
@[simp] theorem couponWords_card {I : Type*} [DecidableEq I] (S : Finset I) (t : ℕ) :
    (couponWords S t).card = S.card ^ t := Fintype.card_piFinset_const _ _

/-- Collecting all cancelled pairs over a finite set of allowed coupon words gives the sum of
the cancelled padding counts for the individual words. -/
theorem cancelledPadding_pairs_card {I : Type*} [DecidableEq I] {t p : ℕ} [NeZero p]
    (W : Finset (Fin t → I)) :
    ((W ×ˢ (univ : Finset (Fin t → ZMod p))).filter
      (fun a => a.2 ∈ cancelledPadding (p := p) a.1)).card =
      ∑ i ∈ W, (cancelledPadding (p := p) i).card := by
  rw [card_eq_sum_ones, sum_filter, sum_product]
  apply sum_congr rfl
  intro i _
  change (∑ a : Fin t → ZMod p, if a ∈ cancelledPadding (p := p) i then (1 : ℕ) else 0) = _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones]

/-- Among pairs of coupon words drawn from `S` and uniform padding words, the cancelled
fraction is at most `S.card / p`. -/
theorem cancelledPadding_coupon_pairs_card_mul_le {I : Type*} [DecidableEq I]
    {t p : ℕ} [NeZero p] (S : Finset I) :
    p * ((couponWords S t ×ˢ (univ : Finset (Fin t → ZMod p))).filter
      (fun a => a.2 ∈ cancelledPadding (p := p) a.1)).card ≤
      S.card ^ t * (S.card * p ^ t) := by
  rw [cancelledPadding_pairs_card, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ couponWords S t, S.card * p ^ t := by
      apply sum_le_sum
      intro i hi
      apply (cancelledPadding_card_mul_le_range i).trans
      apply Nat.mul_le_mul_right
      apply card_le_card
      intro q hq
      obtain ⟨r, _, hr⟩ := mem_image.mp hq
      exact hr ▸ Fintype.mem_piFinset.mp hi r
    _ = _ := by simp

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
