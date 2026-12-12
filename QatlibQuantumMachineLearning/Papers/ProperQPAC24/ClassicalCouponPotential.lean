module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Finite uniform coupon words

A potential on the set of distinct samples gives the stopping bound in Lemma B.1 of
arXiv:2403.03295v1 directly on the uniform sample space.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset

/-- The distinct coupons occurring in a finite sample word. -/
def couponWordSupport {I : Type*} [DecidableEq I] {t : ℕ} (w : Fin t → I) : Finset I :=
  univ.image w

/-- The increasing potential used to count coupon words with many distinct samples. -/
noncomputable def couponPotential (k q : ℕ) : ℝ := ((k : ℝ) + 1) / ((k : ℝ) - q + 1)

private theorem couponWordSupport_cons {k t : ℕ} (a : Fin k) (w : Fin t → Fin k) :
    couponWordSupport (Fin.cons a w) = insert a (couponWordSupport w) := by
  ext x
  simp [couponWordSupport, Fin.exists_fin_succ, eq_comm]

private theorem couponPotential_step {k : ℕ} (A : Finset (Fin k)) :
    (∑ a : Fin k, couponPotential k (insert a A).card) ≤
      ((k : ℝ) + 1) * couponPotential k A.card := by
  have hq : A.card ≤ k := by simpa using card_le_univ A
  have hsplit :
      (∑ a : Fin k, couponPotential k (insert a A).card) =
        (A.card : ℝ) * couponPotential k A.card +
          (k - (A.card : ℝ)) * couponPotential k (A.card + 1) := by
    rw [← Finset.sum_add_sum_compl A]
    have hmem :
        (∑ a ∈ A, couponPotential k (insert a A).card) =
          (A.card : ℝ) * couponPotential k A.card := by
      trans ∑ _a ∈ A, couponPotential k A.card
      · exact Finset.sum_congr rfl fun a ha => by rw [insert_eq_of_mem ha]
      · simp [nsmul_eq_mul]
    have hnot :
        (∑ a ∈ Aᶜ, couponPotential k (insert a A).card) =
          (k - (A.card : ℝ)) * couponPotential k (A.card + 1) := by
      trans ∑ _a ∈ Aᶜ, couponPotential k (A.card + 1)
      · exact Finset.sum_congr rfl fun a ha => by rw [card_insert_of_notMem (mem_compl.mp ha)]
      · rw [Finset.sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, Nat.cast_sub hq]
    rw [hmem, hnot]
  rw [hsplit]
  rcases hq.lt_or_eq with hq | hq
  · have hd : (0 : ℝ) < (k : ℝ) - A.card := sub_pos.mpr (by exact_mod_cast hq)
    have hd' : (k : ℝ) - A.card + 1 ≠ 0 := by linarith
    have hstep : (k - (A.card : ℝ)) * couponPotential k (A.card + 1) = (k : ℝ) + 1 := by
      rw [couponPotential, Nat.cast_succ, show (k : ℝ) - (A.card + 1) + 1 = k - A.card by ring]
      field_simp [hd.ne']
    rw [hstep]
    apply le_of_eq
    unfold couponPotential
    field_simp [hd']
    ring
  · rw [hq]
    simp only [couponPotential, sub_self, zero_add, div_one, zero_mul, add_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- The total potential of all words of length `t` is at most `(k + 1)^t`.
The proof extends each word by one draw and sums the one-step inequality. -/
theorem sum_couponPotential_le (k t : ℕ) :
    (∑ w : Fin t → Fin k, couponPotential k (couponWordSupport w).card) ≤ ((k : ℝ) + 1) ^ t := by
  induction t with
  | zero =>
      have hz (w : Fin 0 → Fin k) : couponWordSupport w = ∅ := by
        ext x
        simp [couponWordSupport]
      simp [hz, couponPotential, show (k : ℝ) + 1 ≠ 0 by positivity]
  | succ t ih =>
      let e : (Fin k × (Fin t → Fin k)) ≃ (Fin (t + 1) → Fin k) :=
        Fin.consEquiv (fun _ => Fin k)
      rw [← Fintype.sum_equiv e
        (fun a => couponPotential k (couponWordSupport (Fin.cons a.1 a.2)).card)
        (fun w => couponPotential k (couponWordSupport w).card) (fun _ => rfl),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp only [couponWordSupport_cons]
      calc
        _ ≤ ∑ w : Fin t → Fin k, ((k : ℝ) + 1) * couponPotential k (couponWordSupport w).card :=
          Finset.sum_le_sum fun w _ => couponPotential_step (couponWordSupport w)
        _ = ((k : ℝ) + 1) * ∑ w : Fin t → Fin k, couponPotential k (couponWordSupport w).card :=
          (Finset.mul_sum _ _ _).symm
        _ ≤ ((k : ℝ) + 1) ^ (t + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left ih (by positivity)

/-- Uniform sampling with replacement observes at least `k-l` distinct coupons with
probability at most `exp(t/k) * (l+1)/(k+1)` (Lemma B.1). The probability is the
fraction of sample words satisfying the event. -/
theorem coupon_distinct_tail {k t l : ℕ} (hk : 0 < k) (hl : l ≤ k) :
    ((univ.filter (fun w : Fin t → Fin k => k - l ≤ (couponWordSupport w).card)).card : ℝ) /
        (k : ℝ) ^ t ≤
      Real.exp ((t : ℝ) / k) * ((l : ℝ) + 1) / ((k : ℝ) + 1) := by
  classical
  let W : Finset (Fin t → Fin k) := univ.filter fun w => k - l ≤ (couponWordSupport w).card
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcount : (W.card : ℝ) * (((k : ℝ) + 1) / ((l : ℝ) + 1)) ≤ ((k : ℝ) + 1) ^ t := by
    calc
      _ = ∑ _w ∈ W, (((k : ℝ) + 1) / ((l : ℝ) + 1)) := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ W, couponPotential k (couponWordSupport w).card := by
        apply Finset.sum_le_sum
        intro w hw
        have hq : (couponWordSupport w).card ≤ k := by simpa using card_le_univ (couponWordSupport w)
        have hw' : k - l ≤ (couponWordSupport w).card := (Finset.mem_filter.mp hw).2
        have hq' : (0 : ℝ) ≤ (k : ℝ) - (couponWordSupport w).card :=
          sub_nonneg.mpr (by exact_mod_cast hq)
        have hw'' : (k : ℝ) - l ≤ (couponWordSupport w).card := by
          rw [← Nat.cast_sub hl]
          exact_mod_cast hw'
        unfold couponPotential
        exact div_le_div_of_nonneg_left hK.le (by linarith) (by linarith)
      _ ≤ ∑ w, couponPotential k (couponWordSupport w).card :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ W) (by
          intro w _ _
          have hw : (couponWordSupport w).card ≤ k := by simpa using card_le_univ (couponWordSupport w)
          exact div_nonneg hK.le (by linarith [show ((couponWordSupport w).card : ℝ) ≤ k by exact_mod_cast hw]))
      _ ≤ _ := sum_couponPotential_le k t
  have hstep : ((k : ℝ) + 1) / (k : ℝ) ≤ Real.exp (1 / k) := by
    rw [add_div, div_self hkR.ne', add_comm]
    exact Real.add_one_le_exp _
  have hexp : (((k : ℝ) + 1) / (k : ℝ)) ^ t ≤ Real.exp ((t : ℝ) / k) := by
    calc
      _ ≤ Real.exp (1 / (k : ℝ)) ^ t := pow_le_pow_left₀ (by positivity) hstep t
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  change (W.card : ℝ) / (k : ℝ) ^ t ≤ _
  calc
    _ ≤ ((((k : ℝ) + 1) / (k : ℝ)) ^ t) * ((l : ℝ) + 1) / ((k : ℝ) + 1) := by
      rw [div_pow, div_mul_eq_mul_div, div_right_comm]
      apply (div_le_div_iff_of_pos_right (pow_pos hkR _)).mpr
      apply (le_div_iff₀ hK).2
      have hc := (mul_le_mul_of_nonneg_right hcount hL.le)
      rwa [mul_assoc, div_mul_cancel₀ _ hL.ne'] at hc
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hL.le) hK.le

/-- The finite-word probability falls strictly below the target probability below the
sample threshold in Lemma B.1. -/
theorem coupon_distinct_tail_below {k t l : ℕ} {δ : ℝ}
    (hk : 0 < k) (hl : l ≤ k) (hδ : δ < 1)
    (ht : (t : ℝ) < (k : ℝ) * Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1)) +
      (k : ℝ) * Real.log (1 - δ)) :
    ((univ.filter (fun w : Fin t → Fin k => k - l ≤ (couponWordSupport w).card)).card : ℝ) /
        (k : ℝ) ^ t < 1 - δ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hK : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hL : (0 : ℝ) < (l : ℝ) + 1 := by positivity
  have hlog : (t : ℝ) / k < Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1)) + Real.log (1 - δ) := by
    apply (div_lt_iff₀ hkR).mpr
    simpa only [mul_add, mul_comm] using ht
  have hExp := Real.exp_lt_exp.mpr hlog
  rw [Real.exp_add, Real.exp_log (div_pos hK hL), Real.exp_log (sub_pos.mpr hδ)] at hExp
  refine (coupon_distinct_tail hk hl).trans_lt ?_
  calc
    _ = Real.exp ((t : ℝ) / k) * (((l : ℝ) + 1) / ((k : ℝ) + 1)) := by ring
    _ < ((((k : ℝ) + 1) / ((l : ℝ) + 1)) * (1 - δ)) *
        (((l : ℝ) + 1) / ((k : ℝ) + 1)) :=
      mul_lt_mul_of_pos_right hExp (div_pos hL hK)
    _ = _ := by field_simp

/-- The size-`k` coupon sets on which every letter in the observed word can occur. -/
def consistentCouponSets {n t : ℕ} (k : ℕ) (w : Fin t → Fin n) :
    Finset (Finset (Fin n)) :=
  ((univ : Finset (Fin n)).powersetCard k).filter fun S => couponWordSupport w ⊆ S

/-- Likelihood of a coupon word under independent uniform draws from a fixed set. -/
noncomputable def couponWordLikelihood {n t : ℕ} (S : Finset (Fin n)) (w : Fin t → Fin n) : ℝ :=
  if couponWordSupport w ⊆ S then ((S.card : ℝ) ^ t)⁻¹ else 0

/-- Under a uniform prior on size-`k` sets, the posterior is uniform on the sets
consistent with the observed coupon word. -/
theorem couponWordPosterior {n t k : ℕ} (hk : 0 < k) (w : Fin t → Fin n)
    (hconsistent : (consistentCouponSets k w).Nonempty) (S : Finset (Fin n))
    (hS : S.card = k) :
    couponWordLikelihood S w /
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard k, couponWordLikelihood T w) =
        if S ∈ consistentCouponSets k w then ((consistentCouponSets k w).card : ℝ)⁻¹ else 0 := by
  classical
  have hnormalizer :
      (∑ T ∈ (univ : Finset (Fin n)).powersetCard k, couponWordLikelihood T w) =
        ((consistentCouponSets k w).card : ℝ) * ((k : ℝ) ^ t)⁻¹ := by
    calc
      _ = ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
          if couponWordSupport w ⊆ T then ((k : ℝ) ^ t)⁻¹ else 0 := by
        apply Finset.sum_congr rfl
        intro T hT
        simp [couponWordLikelihood, (Finset.mem_powersetCard.mp hT).2]
      _ = _ := by rw [← Finset.sum_filter]; simp [consistentCouponSets, nsmul_eq_mul]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hcount : ((consistentCouponSets k w).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hconsistent))
  have hm : S ∈ consistentCouponSets k w ↔ couponWordSupport w ⊆ S := by
    simp [consistentCouponSets, hS]
  rw [hnormalizer]
  simp only [couponWordLikelihood, hm, hS]
  by_cases h : couponWordSupport w ⊆ S
  · simp only [h, ite_true]
    field_simp [hcount, hkR]
  · simp [h]

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
