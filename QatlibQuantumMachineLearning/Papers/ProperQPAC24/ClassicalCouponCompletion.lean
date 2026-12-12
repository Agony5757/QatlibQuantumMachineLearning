module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Guessing the unseen coupons

A subset-counting proof of the probability bound in Lemma B.2 of arXiv:2403.03295v1.
Counting the omitted coupons gives a union bound without a hypergeometric concentration lemma.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset

private theorem choose_containment_le (n k r : ℕ) (hr : r ≤ k) (hk : k ≤ n) :
    ((n - r).choose (k - r) : ℝ) ≤ (n.choose k : ℝ) * ((k : ℝ) / n) ^ r := by
  induction r generalizing n k with
  | zero => simp
  | succ r ih =>
      cases k with
      | zero => omega
      | succ k =>
        cases n with
        | zero => omega
        | succ n =>
          have hkn : k ≤ n := Nat.le_of_succ_le_succ hk
          have hrk : r ≤ k := Nat.le_of_succ_le_succ hr
          have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hratio : (k : ℝ) / n ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := by
            by_cases hn : n = 0
            · subst n
              obtain rfl := Nat.eq_zero_of_le_zero hkn
              norm_num
            · apply (div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hn) hN).2
              have hkR : (k : ℝ) ≤ n := by exact_mod_cast hkn
              nlinarith
          have hchoose :
              (n.choose k : ℝ) =
                ((n + 1).choose (k + 1) : ℝ) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by
            rw [← mul_div_assoc, eq_div_iff hN.ne', mul_comm (n.choose k : ℝ)]
            exact_mod_cast Nat.add_one_mul_choose_eq n k
          simp only [Nat.succ_sub_succ_eq_sub, Nat.cast_succ, pow_succ']
          calc
            _ ≤ (n.choose k : ℝ) * ((k : ℝ) / n) ^ r := ih n k hrk hkn
            _ ≤ (n.choose k : ℝ) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ r := by
              gcongr
            _ = _ := by rw [hchoose, mul_assoc]

/-- Uniform size-`q` subsets overlap a fixed set `A` in at least `r` points with
probability at most `choose |A| r * (q / |H|)^r`. -/
theorem completion_overlap_bound {I : Type*} [DecidableEq I] (H A : Finset I)
    (hA : A ⊆ H) {q r : ℕ} (hr : r ≤ q) (hq : q ≤ H.card) :
    ((H.powersetCard q).filter (fun T => r ≤ (A ∩ T).card)).card /
        (H.card.choose q : ℝ) ≤
      (A.card.choose r : ℝ) * ((q : ℝ) / H.card) ^ r := by
  classical
  let witnesses := A.powersetCard r
  let completions (B : Finset I) := (H.powersetCard q).filter (B ⊆ ·)
  have hincl : (H.powersetCard q).filter (fun T => r ≤ (A ∩ T).card) ⊆
      witnesses.biUnion completions := by
    intro T hT
    obtain ⟨B, hB, hBr⟩ := exists_subset_card_eq (mem_filter.mp hT).2
    exact mem_biUnion.mpr
      ⟨B, mem_powersetCard.mpr ⟨hB.trans inter_subset_left, hBr⟩,
        mem_filter.mpr ⟨(mem_filter.mp hT).1, hB.trans inter_subset_right⟩⟩
  have hc : ((H.powersetCard q).filter (fun T => r ≤ (A ∩ T).card)).card ≤
      A.card.choose r * (H.card - r).choose (q - r) := by
    calc
      _ ≤ (witnesses.biUnion completions).card := card_le_card hincl
      _ ≤ ∑ B ∈ witnesses, (completions B).card := card_biUnion_le
      _ = ∑ _B ∈ witnesses, (H.card - r).choose (q - r) := by
        apply Finset.sum_congr rfl
        intro B hB
        obtain ⟨hBA, hBr⟩ := mem_powersetCard.mp hB
        simp only [completions, card_filter_powersetCard_subset B H q (hBA.trans hA) (hBr ▸ hr), hBr]
      _ = _ := by simp [witnesses]
  have hchoose : (0 : ℝ) < H.card.choose q := by exact_mod_cast Nat.choose_pos hq
  apply (div_le_iff₀ hchoose).2
  calc
    _ ≤ (A.card.choose r : ℝ) * ((H.card - r).choose (q - r) : ℝ) := by exact_mod_cast hc
    _ ≤ (A.card.choose r : ℝ) * ((H.card.choose q : ℝ) * ((q : ℝ) / H.card) ^ r) :=
      mul_le_mul_of_nonneg_left (choose_containment_le H.card q r hr hq) (by positivity)
    _ = _ := by ring

/-- In the complement representation of Lemma B.2, correctly guessing all but at
most `m` unseen coupons means that two complements of size `5m` overlap in
at least `4m` points. A uniform complement attains this with probability at most `1/2`
when the remaining universe has at least `15m` points. -/
theorem completion_guess_half {I : Type*} [DecidableEq I] (H A : Finset I)
    (hA : A ⊆ H) {m : ℕ} (hm : 1 ≤ m) (hcard : A.card = 5 * m) (hH : 15 * m ≤ H.card) :
    ((H.powersetCard (5 * m)).filter (fun T => 4 * m ≤ (A ∩ T).card)).card /
        (H.card.choose (5 * m) : ℝ) ≤ (1 / 2 : ℝ) := by
  have hHpos : (0 : ℝ) < H.card := by exact_mod_cast (show 0 < H.card by omega)
  have hratio : ((5 * m : ℕ) : ℝ) / H.card ≤ 1 / 3 := by
    apply (div_le_iff₀ hHpos).2
    push_cast
    have hHR : (15 : ℝ) * m ≤ H.card := by exact_mod_cast hH
    linarith
  calc
    _ ≤ (A.card.choose (4 * m) : ℝ) * (((5 * m : ℕ) : ℝ) / H.card) ^ (4 * m) :=
      completion_overlap_bound H A hA (by omega) (by omega)
    _ ≤ (2 : ℝ) ^ (5 * m) * (1 / 3 : ℝ) ^ (4 * m) := by
      have hchoose : (A.card.choose (4 * m) : ℝ) ≤ (2 : ℝ) ^ (5 * m) := by
        rw [← hcard]
        exact_mod_cast Nat.choose_le_two_pow A.card (4 * m)
      exact mul_le_mul hchoose (pow_le_pow_left₀ (by positivity) hratio _) (by positivity) (by positivity)
    _ = (32 / 81 : ℝ) ^ m := by rw [pow_mul, pow_mul, ← mul_pow]; norm_num
    _ ≤ (1 / 2 : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [pow_succ]
      have h := pow_le_one₀ (n := m) (by norm_num : (0 : ℝ) ≤ 32 / 81)
        (by norm_num : (32 / 81 : ℝ) ≤ 1)
      linarith

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
