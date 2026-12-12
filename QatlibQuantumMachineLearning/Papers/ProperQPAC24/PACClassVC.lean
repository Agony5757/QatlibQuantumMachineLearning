module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.ClassicalCouponLearner
public import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Padded fixed-cardinality concepts and VC dimension

The positive region consists of all padding values of each selected coupon. A shattered set
uses each coupon at most once. When `n = k+d` and `d ≤ k`, exactly `d` coupons can be shattered.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset

/-- The positive region of a coupon set includes every allowed padding value. -/
def paddedPositiveRegion {n p : ℕ} [NeZero p] (S : Finset (Fin n)) : Finset (Fin n × ZMod p) :=
  univ.filter fun x => x.1 ∈ S

@[simp] theorem mem_paddedPositiveRegion {n p : ℕ} [NeZero p] (S : Finset (Fin n))
    (x : Fin n × ZMod p) : x ∈ paddedPositiveRegion S ↔ x.1 ∈ S := by
  simp [paddedPositiveRegion]

/-- The paper's concept class represented by its positive regions. -/
def paddedPACClass (n k p : ℕ) [NeZero p] : Finset (Finset (Fin n × ZMod p)) :=
  (couponSetChoices n k).image paddedPositiveRegion

/-- A shattered set contains at most one point for each coupon and fits into the complement of
some size-`k` hypothesis. -/
theorem paddedPACClass_shatters_card_le {n k p : ℕ} [NeZero p]
    {T : Finset (Fin n × ZMod p)} (hT : (paddedPACClass n k p).Shatters T) : T.card ≤ n - k := by
  classical
  have hinj : Set.InjOn (Prod.fst : Fin n × ZMod p → Fin n) (T : Set (Fin n × ZMod p)) := by
    intro a ha b hb hab
    obtain ⟨U, hU, htrace⟩ := hT.exists_inter_eq_singleton ha
    obtain ⟨S, _, rfl⟩ := mem_image.mp hU
    have haU : a ∈ paddedPositiveRegion S := (mem_inter.mp (by rw [htrace]; simp)).2
    have hbU : b ∈ paddedPositiveRegion S := (mem_paddedPositiveRegion S b).mpr (hab ▸
      (mem_paddedPositiveRegion S a).mp haU)
    have hb' : b ∈ T ∩ paddedPositiveRegion S := mem_inter.mpr ⟨hb, hbU⟩
    rw [htrace] at hb'
    exact (mem_singleton.mp hb').symm
  obtain ⟨U, hU, htrace⟩ := hT (t := ∅) (empty_subset T)
  obtain ⟨S, hS, rfl⟩ := mem_image.mp hU
  have hs : S.card = k := mem_couponSetChoices.mp hS
  have hsub : T.image Prod.fst ⊆ univ \ S := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    refine mem_sdiff.mpr ⟨mem_univ _, fun hxS => ?_⟩
    have hx' : x ∈ T ∩ paddedPositiveRegion S :=
      mem_inter.mpr ⟨hx, (mem_paddedPositiveRegion S x).mpr hxS⟩
    rw [htrace] at hx'
    exact notMem_empty _ hx'
  have hbound := card_le_card hsub
  simpa only [card_image_of_injOn hinj, card_sdiff_of_subset (subset_univ S), card_univ,
    Fintype.card_fin, hs] using hbound

/-- A size-`d` set of distinct coupons can be shattered when there are `k ≥ d` other coupons. -/
theorem paddedPACClass_has_shattered_size {k d p : ℕ} [NeZero p] (hdk : d ≤ k) :
    ∃ T : Finset (Fin (k + d) × ZMod p), T.card = d ∧ (paddedPACClass (k + d) k p).Shatters T := by
  classical
  let J := (univ : Finset (Fin d)).map (Fin.castLEEmb (by omega : d ≤ k + d))
  let e : Fin (k + d) ↪ Fin (k + d) × ZMod p := ⟨fun i => (i, 0), fun _ _ h => congrArg Prod.fst h⟩
  let T := J.map e
  have hJ : J.card = d := by simp [J]
  have hmem (x : Fin (k + d) × ZMod p) (hx : x ∈ T) : x.1 ∈ J ∧ x.2 = 0 := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact ⟨hi, rfl⟩
  refine ⟨T, by simp [T, hJ], ?_⟩
  intro U hU
  let B := U.image Prod.fst
  have hB : B ⊆ J := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    exact (hmem _ (hU hx)).1
  have hb : B.card ≤ k := (card_le_card hB).trans (by simpa only [hJ] using hdk)
  have hroom : k - B.card ≤ ((univ : Finset (Fin (k + d))) \ J).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hJ]
    omega
  obtain ⟨C, hC, hc⟩ := exists_subset_card_eq hroom
  have hdis : Disjoint B C := disjoint_left.mpr fun i hi hci => (mem_sdiff.mp (hC hci)).2 (hB hi)
  have hg : (B ∪ C).card = k := by
    rw [card_union_of_disjoint hdis, hc]
    omega
  refine ⟨paddedPositiveRegion (B ∪ C), mem_image.mpr ⟨B ∪ C, mem_couponSetChoices.mpr hg, rfl⟩, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxT, hxG⟩ := mem_inter.mp hx
    have hxB : x.1 ∈ B := (mem_union.mp ((mem_paddedPositiveRegion _ _).mp hxG)).resolve_right
      (fun hxC => (mem_sdiff.mp (hC hxC)).2 (hmem x hxT).1)
    obtain ⟨y, hyU, hyx⟩ := mem_image.mp hxB
    have hEq : y = x := Prod.ext hyx ((hmem y (hU hyU)).2.trans (hmem x hxT).2.symm)
    exact hEq ▸ hyU
  · intro hx
    exact mem_inter.mpr ⟨hU hx, (mem_paddedPositiveRegion _ _).mpr
      (mem_union_left _ (mem_image_of_mem Prod.fst hx))⟩

/-- For the paper's family on `k+d` coupons with `k ≥ d`, the VC dimension is exactly `d`. -/
theorem paddedPACClass_vcDim {k d p : ℕ} [NeZero p] (hdk : d ≤ k) :
    (paddedPACClass (k + d) k p).vcDim = d := by
  apply le_antisymm
  · rw [Finset.vcDim, Finset.sup_le_iff]
    intro T hT
    simpa only [Nat.add_sub_cancel_left] using paddedPACClass_shatters_card_le (mem_shatterer.mp hT)
  · obtain ⟨T, hT, hs⟩ := paddedPACClass_has_shattered_size (p := p) hdk
    exact (le_of_eq hT.symm).trans hs.card_le_vcDim

/-- The rounded Corollary 4.3 concept class has the prescribed VC dimension. -/
theorem paddedPACClass_corollary43_vcDim {d p : ℕ} [NeZero p] {ε : ℝ}
    (hε : 0 < ε) (hε40 : ε ≤ 1 / 40) :
    let k := Nat.ceil ((d : ℝ) / (5 * ε))
    (paddedPACClass (k + d) k p).vcDim = d := by
  intro k
  apply paddedPACClass_vcDim
  have hquot : (d : ℝ) ≤ (d : ℝ) / (5 * ε) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hscale : 5 * ε ≤ 1 := by linarith
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg d)
  have hk : (d : ℝ) ≤ (k : ℝ) := hquot.trans (Nat.le_ceil _)
  exact_mod_cast hk

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
