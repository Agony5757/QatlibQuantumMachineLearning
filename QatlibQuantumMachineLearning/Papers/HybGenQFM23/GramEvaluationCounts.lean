/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

/-!
# Hybrid Genetic Optimisation for Quantum Feature Map Design: Kernel-Evaluation Counts

Formalization and theoretical audit of Pellow-Jarman, Pillay, Sinayskiy and Petruccione,
*Hybrid Genetic Optimisation for Quantum Feature Map Design* (`arXiv:2302.02980v1`, 6 Feb 2023).
Every count below is a number of kernel (overlap) evaluations for one fixed feature map, i.e. the
number of distinct unordered off-diagonal pairs whose overlap a symmetric kernel with unit
diagonal needs. It is independent of the number of shots per evaluation and of the empirical
accuracy and margin statistics reported in the paper.

- **Exact Gram matrix (`c001`, §2.1.2)**: for `n` training points only `choose n 2 = (n² − n)/2`
  kernel evaluations are requested.
- **Block approximation (`c002`–`c004`, §2.4)**: splitting the `n` points into `a` disjoint blocks
  of sizes `nᵢ` requests `Σᵢ choose nᵢ 2 = (Σᵢ nᵢ² − n)/2` evaluations instead of
  `choose n 2`. For equal blocks the count is `a ((n/a)² − n/a)/2 = n²/(2a) − n/2`
  (`a (n/a)² = n²/a` without symmetry), and the speedup is `a (n − 1)/(n − a)`, which exceeds `a`
  for `n > a > 1`, decreases in `n` and tends to `a`. For unequal block sizes the paper's
  `n²/(2a) − n/2` is a lower bound with remainder `(Σᵢ nᵢ² − n²/a)/2 = Σᵢ (a nᵢ − n)²/(2a²)`,
  which vanishes exactly when all blocks are equally large; balanced blocks with `n = a q + r`
  have remainder `r (a − r)/(2a)`.
- **COBYLA budget (`c005`, §2.4 p. 15 and §3 p. 18)**: 100 cost evaluations cost
  `100 (n² − n)/2` kernel evaluations, the genetic search performs `100 + 15 · 1199 = 18085`
  Gram-matrix evaluations, so post-training the whole final population (`100 · 100 = 10000`
  Gram matrices) takes roughly `55%` of the search and training one solution about half a
  percent.
- **Gram cache (`c006`, §3 p. 19)**: the Gram matrix of all `n` points, computed once with
  `choose n 2` evaluations, serves every training/testing split: a restricted Gram matrix
  depends only on the kernel values on the requested pairs.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.HybGenQFM23

open Filter
open scoped BigOperators Topology

/-! ## Section 1: The requested off-diagonal overlaps of a Gram matrix -/

/-- Unordered off-diagonal pairs `(i, j)`, `i < j`, inside `s`: the kernel evaluations requested
to build the Gram matrix of a symmetric kernel with unit diagonal on the points of `s`. -/
def requestedPairs {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (s ×ˢ s).filter fun p => p.1 < p.2

lemma requestedPairs_card {n : ℕ} (s : Finset (Fin n)) :
    (requestedPairs s).card = s.card.choose 2 := Finset.card_product_filter_lt

lemma mem_requestedPairs {n : ℕ} {s : Finset (Fin n)} {i j : Fin n} :
    (i, j) ∈ requestedPairs s ↔ i ∈ s ∧ j ∈ s ∧ i < j := by
  simp [requestedPairs, and_assoc]

lemma requestedPairs_mono {n : ℕ} {s t : Finset (Fin n)} (h : s ⊆ t) :
    requestedPairs s ⊆ requestedPairs t :=
  Finset.filter_subset_filter _ (Finset.product_subset_product h h)

lemma requestedPairs_disjoint {n : ℕ} {s t : Finset (Fin n)} (h : Disjoint s t) :
    Disjoint (requestedPairs s) (requestedPairs t) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_requestedPairs] at hp hq
  exact Finset.disjoint_left.1 h hp.1 hq.1

/-- `choose n 2 = (n² − n)/2`. -/
lemma cast_choose_two (n : ℕ) : ((n.choose 2 : ℕ) : ℚ) = ((n : ℚ) ^ 2 - n) / 2 := by
  rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num),
    ← Nat.pred_eq_sub_one, Nat.mul_pred, Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]
  push_cast
  ring

/-- **Exact Gram-matrix count (`c001`, §2.1.2)**: building the `n × n` Gram matrix of a symmetric
kernel with unit diagonal requests exactly `choose n 2 = (n² − n)/2` kernel evaluations. -/
theorem gram_evaluations_full (n : ℕ) :
    (requestedPairs (Finset.univ : Finset (Fin n))).card = n.choose 2 ∧
      ((n.choose 2 : ℕ) : ℚ) = ((n : ℚ) ^ 2 - n) / 2 := by
  refine ⟨?_, cast_choose_two n⟩
  rw [requestedPairs_card, Finset.card_univ, Fintype.card_fin]

/-- Gram matrix built from a symmetric kernel `κ` with unit diagonal: the diagonal is `1` and
`κ` is only ever evaluated on ordered pairs `i < j`. -/
def gramOf {n : ℕ} (κ : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i = j then 1 else if i < j then κ i j else κ j i

lemma gramOf_symmetric {n : ℕ} (κ : Fin n → Fin n → ℝ) (i j : Fin n) :
    gramOf κ i j = gramOf κ j i := by
  unfold gramOf
  rcases lt_trichotomy i j with h | h | h
  · simp [h, ne_of_lt h, Ne.symm (ne_of_lt h), lt_asymm h]
  · subst h
    simp
  · simp [h, ne_of_gt h, Ne.symm (ne_of_gt h), lt_asymm h]

lemma gramOf_one {n : ℕ} (κ : Fin n → Fin n → ℝ) (i : Fin n) : gramOf κ i i = 1 := by
  simp [gramOf]

/-- The Gram matrix restricted to `s` depends only on the values of `κ` on the requested pairs
of `s`: the content of caching a Gram matrix. -/
lemma gramOf_dependson {n : ℕ} (κ₁ κ₂ : Fin n → Fin n → ℝ) {s : Finset (Fin n)}
    (h : ∀ p ∈ requestedPairs s, κ₁ p.1 p.2 = κ₂ p.1 p.2) ⦃i j : Fin n⦄ (hi : i ∈ s)
    (hj : j ∈ s) : gramOf κ₁ i j = gramOf κ₂ i j := by
  have hlt : i < j → κ₁ i j = κ₂ i j := fun hij => h (i, j) (mem_requestedPairs.2 ⟨hi, hj, hij⟩)
  have hgt : j < i → κ₁ j i = κ₂ j i := fun hji => h (j, i) (mem_requestedPairs.2 ⟨hj, hi, hji⟩)
  unfold gramOf
  by_cases hij : i = j
  · simp [hij]
  · by_cases h : i < j
    · simp [hij, h, hlt h]
    · have hj : j < i := lt_of_le_of_ne (not_lt.1 h) (Ne.symm hij)
      simp [hij, h, hgt hj]

/-! ## Section 2: The block approximation and its evaluation count -/

/-- **Block count (§2.4)**: for pairwise disjoint blocks `b i` the requested pairs of the block
approximation are the disjoint union of the requested pairs of the blocks, so their number is
`Σᵢ choose |b i| 2`, against `choose n 2` for the whole training set. -/
lemma block_pairs_card {n a : ℕ} (b : Fin a → Finset (Fin n))
    (hdisj : (Set.univ : Set (Fin a)).PairwiseDisjoint b) :
    ((Finset.univ.biUnion (fun i => requestedPairs (b i)) : Finset (Fin n × Fin n))).card
      = ∑ i : Fin a, (b i).card.choose 2 := by
  have h : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin a))) fun i => requestedPairs (b i) := by
    intro i _ j _ hij
    exact requestedPairs_disjoint (hdisj (Set.mem_univ i) (Set.mem_univ j) hij)
  rw [Finset.card_biUnion h]
  simp [requestedPairs_card]

/-- **Equal blocks (`c002`, §2.4)**: with `a | n` the `a` blocks have `n / a` points each and
request `a · ((n/a)² − n/a)/2 = n²/(2a) − n/2` evaluations; without symmetry the counts are
`a (n/a)² = n²/a` against `n²`. -/
theorem block_count_equal {n a : ℕ} (ha : a ∣ n) (hne : 0 < a) :
    ((a * (n / a).choose 2 : ℕ) : ℚ) = (n : ℚ) ^ 2 / (2 * a) - n / 2 ∧
      (a : ℚ) * (((n : ℚ) / a) ^ 2 - (n : ℚ) / a) / 2 = (n : ℚ) ^ 2 / (2 * a) - n / 2 ∧
      (a : ℚ) * ((n : ℚ) / a) ^ 2 = (n : ℚ) ^ 2 / a := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast hne.ne'
  have hcast : ((n / a : ℕ) : ℚ) = (n : ℚ) / a := by
    rw [← Nat.cast_div ha (by exact_mod_cast hne.ne')]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_mul, cast_choose_two (n / a), hcast]
    field_simp
  · field_simp
  · field_simp

/-- **Speedup factor (`c003`, §2.4)**: with symmetry, exact over block-approximated count is
`a (n − 1)/(n − a)`. -/
theorem speedup_factor {a n : ℚ} (ha : 1 < a) (hna : a < n) :
    ((n ^ 2 - n) / 2) / (n ^ 2 / (2 * a) - n / 2) = a * (n - 1) / (n - a) := by
  have hd : 0 < n ^ 2 / (2 * a) - n / 2 := by
    have h : n ^ 2 / (2 * a) - n / 2 = n * (n - a) / (2 * a) := by
      field_simp
    rw [h]
    have hn0 : 0 < n := by linarith
    have hs : 0 < n - a := by linarith
    positivity
  have hna' : n - a ≠ 0 := sub_ne_zero.2 (ne_of_lt hna).symm
  rw [div_eq_iff hd.ne']
  field_simp

/-- The speedup is strictly larger than `a` for `n > a > 1`. -/
theorem speedup_gt {a n : ℚ} (ha : 1 < a) (hna : a < n) :
    a < ((n ^ 2 - n) / 2) / (n ^ 2 / (2 * a) - n / 2) := by
  rw [speedup_factor ha hna]
  have hpos : 0 < a * (a - 1) / (n - a) := by positivity
  have h : a * (n - 1) / (n - a) = a + a * (a - 1) / (n - a) := by
    field_simp
    ring
  rw [h]
  linarith

/-- The speedup decreases as the number `n` of training points grows. -/
theorem speedup_antitone {a n m : ℚ} (ha : 1 < a) (hna : a < n) (hnm : n ≤ m) :
    a * (m - 1) / (m - a) ≤ a * (n - 1) / (n - a) := by
  have hkey : 0 ≤ a * ((m - n) * (a - 1)) :=
    mul_nonneg (by linarith) (mul_nonneg (sub_nonneg.2 hnm) (sub_nonneg.2 ha.le))
  have hid : a * (n - 1) * (m - a) - a * (m - 1) * (n - a) = a * ((m - n) * (a - 1)) := by ring
  have hd1 : 0 < n - a := sub_pos.2 hna
  have ham : a < m := lt_of_lt_of_le hna hnm
  have hd2 : 0 < m - a := sub_pos.2 ham
  rw [div_le_div_iff₀ hd2 hd1]
  nlinarith

/-- **Limit of the speedup (`c003`)**: `a (n − 1)/(n − a) → a` as `n → ∞`. -/
theorem speedup_tendsto (a : ℕ) (ha : 1 < a) :
    Tendsto (fun n : ℕ => (a : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - a)) atTop (𝓝 a) := by
  have heq : (fun n : ℕ => (a : ℝ) * (1 - 1 / (n : ℝ)) / (1 - a / (n : ℝ)))
      =ᶠ[(atTop : Filter ℕ)] (fun n : ℕ => (a : ℝ) * ((n : ℝ) - 1) / ((n : ℝ) - a)) := by
    filter_upwards [eventually_gt_atTop (max a 1)] with n hn
    have h1 : (1 : ℕ) < n := by omega
    have hna : a < n := by omega
    have h1r : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h1
    have hnar : (a : ℝ) < (n : ℝ) := by exact_mod_cast hna
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hsub : (n : ℝ) - a ≠ 0 := sub_ne_zero.2 (ne_of_gt hnar)
    field_simp
  have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have ha' : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (𝓝 (a * 0)) :=
    (h0.const_mul (a : ℝ)).congr' (by filter_upwards with n; rw [mul_one_div])
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - a / (n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ha'
  simpa using (((tendsto_const_nhds (x := (a : ℝ))).mul h1).div h2 (by norm_num)).congr' heq

/-! ## Section 3: Unequal block sizes -/

/-- **Unequal blocks (`c004`)**: blocks of sizes `nᵢ` summing to `n` request
`Σᵢ choose nᵢ 2 = (Σᵢ nᵢ² − n)/2` evaluations. -/
theorem block_count_unequal {n a : ℕ} (sizes : Fin a → ℕ) (hs : ∑ i, sizes i = n) :
    ((∑ i, (sizes i).choose 2 : ℕ) : ℚ) = ((∑ i, (sizes i : ℚ) ^ 2) - n) / 2 := by
  rw [Nat.cast_sum]
  simp_rw [cast_choose_two]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Nat.cast_sum]
  have hc : ((∑ i, sizes i : ℕ) : ℚ) = n := by rw [hs]
  rw [hc]

/-- Lagrange's identity for block sizes: `Σᵢ (a nᵢ − n)² = a (a Σ nᵢ² − n²)`. -/
lemma lagrange_blocks {n a : ℕ} (sizes : Fin a → ℕ) (hs : ∑ i, sizes i = n) :
    (∑ i, ((a : ℚ) * sizes i - n) ^ 2) = a * ((a : ℚ) * (∑ i, (sizes i : ℚ) ^ 2) - n ^ 2) := by
  have expand : ∀ i, ((a : ℚ) * sizes i - n) ^ 2
      = (a : ℚ) ^ 2 * (sizes i : ℚ) ^ 2 - 2 * a * n * sizes i + n ^ 2 := fun i => by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_sum, hs]
  ring

/-- The remainder `(Σ nᵢ² − n²/a)/2` of the block count over the paper's formula is
`Σᵢ (a nᵢ − n)²/(2a²)`: nonnegative, and zero exactly when every block has `n/a` points. -/
theorem block_remainder {n a : ℕ} (sizes : Fin a → ℕ) (hs : ∑ i, sizes i = n) (ha : 0 < a) :
    ((∑ i, (sizes i : ℚ) ^ 2) - (n : ℚ) ^ 2 / a
        = (∑ i, ((a : ℚ) * sizes i - n) ^ 2) / (a : ℚ) ^ 2 ∧
      0 ≤ (∑ i, (sizes i : ℚ) ^ 2) - (n : ℚ) ^ 2 / a) ∧
      ((∑ i, (sizes i : ℚ) ^ 2) = (n : ℚ) ^ 2 / a ↔ ∀ i, (sizes i : ℚ) * a = n) := by
  have hL := lagrange_blocks sizes hs
  have hsq : 0 ≤ ∑ i, ((a : ℚ) * sizes i - n) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have hsplit : (∑ i, (sizes i : ℚ) ^ 2) - (n : ℚ) ^ 2 / a
      = ((a : ℚ) * (∑ i, (sizes i : ℚ) ^ 2) - n ^ 2) / a := by
    field_simp
  have hnonneg : 0 ≤ (a : ℚ) * (∑ i, (sizes i : ℚ) ^ 2) - n ^ 2 :=
    (mul_nonneg_iff_of_pos_left haq).1 (by rw [← hL]; exact hsq)
  constructor
  · constructor
    · rw [hsplit, hL]
      field_simp
    · rw [hsplit]
      exact div_nonneg hnonneg haq.le
  constructor
  · intro h
    have hmul : (a : ℚ) * (∑ i, (sizes i : ℚ) ^ 2) = n ^ 2 := by
      have := (eq_div_iff haq.ne').1 h
      nlinarith [this]
    have hz : (∑ i, ((a : ℚ) * sizes i - n) ^ 2) = 0 := by
      rw [hL]
      have h1 : (a : ℚ) * (∑ i, (sizes i : ℚ) ^ 2) - n ^ 2 = 0 := by linarith
      rw [h1]
      ring
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hz i (Finset.mem_univ i)
    have hi0 : (a : ℚ) * sizes i - n = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hi
    have : (sizes i : ℚ) * a = n := by
      have := sub_eq_zero.1 hi0
      nlinarith [this]
    exact_mod_cast this
  · intro h
    have hz : (∑ i, ((a : ℚ) * sizes i - n) ^ 2) = 0 := by
      refine (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).2 fun i _ => ?_
      have hi : (a : ℚ) * sizes i - n = 0 := by
        have := h i
        nlinarith [this]
      rw [hi]
      ring
    have h0 : (a : ℚ) * (∑ i, (sizes i : ℚ) ^ 2) - n ^ 2 = 0 := by
      have : (a : ℚ) * ((a : ℚ) * (∑ i, (sizes i : ℚ) ^ 2) - n ^ 2) = 0 := by
        rw [← hL, hz]
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 haq.ne'
      · exact h1
    have hmul : (∑ i, (sizes i : ℚ) ^ 2) * a = n ^ 2 := by rw [mul_comm]; linarith
    exact (eq_div_iff haq.ne').2 hmul

/-- The block approximation never requests more evaluations than the exact Gram matrix. -/
theorem block_count_le_full {n a : ℕ} (sizes : Fin a → ℕ) (hs : ∑ i, sizes i = n) :
    ((∑ i, (sizes i : ℚ) ^ 2) - n) / 2 ≤ ((n : ℚ) ^ 2 - n) / 2 := by
  have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => (sizes i : ℚ))
    (fun i _ => Nat.cast_nonneg _)
  rw [← Nat.cast_sum, hs] at h
  linarith

/-- **Balanced blocks (`c004`)**: with `n = a q + r`, `r < a`, the balanced split into `r` blocks
of `q + 1` and `a − r` blocks of `q` points requests `(a q² + 2 r q + r − n)/2` evaluations,
which exceeds the paper's `n²/(2a) − n/2` by exactly `r (a − r)/(2a)`. -/
theorem block_count_balanced {n a q r : ℕ} (hr : r < a) (hqn : a * q + r = n) :
    ((r * (q + 1).choose 2 + (a - r) * q.choose 2 : ℕ) : ℚ)
      = ((a : ℚ) * q ^ 2 + 2 * r * q + r - n) / 2 ∧
    ((r * (q + 1).choose 2 + (a - r) * q.choose 2 : ℕ) : ℚ)
      - ((n : ℚ) ^ 2 / (2 * a) - n / 2) = (r * (a - r) : ℚ) / (2 * a) := by
  have hL : ((r * (q + 1).choose 2 + (a - r) * q.choose 2 : ℕ) : ℚ)
      = (r : ℚ) * (((q : ℚ) + 1) ^ 2 - ((q : ℚ) + 1)) / 2
        + ((a - r : ℕ) : ℚ) * ((q : ℚ) ^ 2 - q) / 2 := by
    push_cast
    rw [cast_choose_two, cast_choose_two]
    push_cast
    ring
  have hsub : ((a - r : ℕ) : ℚ) = a - r := by rw [Nat.cast_sub hr.le]
  have hn : (n : ℚ) = a * q + r := by exact_mod_cast hqn.symm
  have hapos : 0 < a := lt_of_le_of_lt (Nat.zero_le r) hr
  have ha : (0 : ℚ) < a := by exact_mod_cast hapos
  rw [hL, hsub, hn]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-! ## Section 4: The COBYLA budget of the hybrid approach -/

/-- **COBYLA budget (`c005`, §2.4 p. 15)**: each of the 100 cost evaluations of one solution
builds a Gram matrix with `(n² − n)/2` kernel evaluations, so one training run costs
`100 (n² − n)/2`, the same as the fitness evaluation of the first generation of 100 solutions;
the 1199 further generations add `15 · 1199` Gram matrices each to the 100 of the first one,
giving `18085`, and the whole final population costs `100 · 100 = 10000` Gram matrices. -/
theorem cobyla_budget (n : ℕ) :
    (100 : ℚ) * (((n : ℚ) ^ 2 - n) / 2) = ((100 : ℚ) * ((n : ℚ) ^ 2 - n)) / 2 ∧
      (100 + 15 * 1199 : ℕ) = 18085 ∧ (100 * 100 : ℕ) = 10000 := by
  refine ⟨by ring, by norm_num, by norm_num⟩

/-- **Fractions of the genetic search (`c005`, §2.4 p. 15 and §3 p. 18)**: post-training the
whole final population (10000 Gram matrices) takes between `55%` and `56%` of the `18085` Gram
matrices of the genetic search, and training a single solution (100 Gram matrices) between half
a percent and `0.6%`. -/
theorem training_fractions :
    ((11 : ℚ) / 20 ≤ 10000 / 18085 ∧ 10000 / 18085 < (14 : ℚ) / 25) ∧
      ((1 : ℚ) / 200 ≤ 100 / 18085 ∧ 100 / 18085 < (3 : ℚ) / 500) := by
  constructor <;> constructor <;> norm_num

/-- Observation: for the approximated kernel-target alignment (approach 3, `a = 5`) the genetic
search only pays `n²/(2a) − n/2` per Gram matrix, so on the paper's largest training split
(`n = 210`) post-training the final population costs more than the whole search; the paper's
`55%` statement is correctly restricted to approaches 1 and 2. -/
theorem approximated_search_cheaper_than_training :
    ((18085 : ℚ) * ((210 : ℚ) ^ 2 / (2 * 5) - 210 / 2) < 10000 * ((210 : ℚ) ^ 2 - 210) / 2) ∧
      ((210 : ℚ) ^ 2 - 210) / 2 = 21945 ∧ (210 : ℚ) ^ 2 / (2 * 5) - 210 / 2 = 4305 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  norm_num

/-- Numerical instance of the speedup (`c003`): on the largest training split `n = 210` with
`a = 5` the exact count is `21945`, the block approximation `4305`, and the speedup is `5.09…`. -/
theorem speedup_example :
    ((210 : ℚ) ^ 2 - 210) / 2 = 21945 ∧ (210 : ℚ) ^ 2 / (2 * 5) - 210 / 2 = 4305 ∧
      (5 : ℚ) < 21945 / 4305 ∧ 21945 / 4305 < (51 : ℚ) / 10 := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩⟩ <;> norm_num

/-- Numerical instance of the remainder (`c004`): the smallest training split `n = 42` with
`a = 5` splits into blocks `9, 9, 8, 8, 8` requesting `156` evaluations, against the paper's
`777/5 = 155.4`; the difference is `r (a − r)/(2a) = 3/5`. -/
theorem remainder_example :
    (((2 * 36 + 3 * 28 : ℕ) : ℚ) = 156 ∧ (9 : ℕ).choose 2 = 36 ∧ (8 : ℕ).choose 2 = 28) ∧
      ((156 : ℚ) - ((42 : ℚ) ^ 2 / (2 * 5) - 42 / 2) = (3 : ℚ) / 5 ∧
        (42 : ℚ) ^ 2 / (2 * 5) - 42 / 2 = (777 : ℚ) / 5) := by
  constructor
  · constructor
    · norm_num
    · constructor
      · decide
      · decide
  · constructor <;> norm_num

/-! ## Section 5: Caching the Gram matrix of the whole dataset -/

/-- **Gram cache (`c006`, §3 p. 19)**: the requested pairs of any training/testing split
`s ∪ t` are among the requested pairs of the whole data set, of which there are
`choose n 2 = (n² − n)/2`; so the Gram matrix of all `n` points, computed once, serves every
choice of training and testing subsets. -/
theorem gram_cache_covers {n : ℕ} (s t : Finset (Fin n)) :
    requestedPairs (s ∪ t) ⊆ requestedPairs (Finset.univ : Finset (Fin n)) ∧
      (requestedPairs s).card ≤ n.choose 2 ∧ (requestedPairs (s ∪ t)).card ≤ n.choose 2 ∧
      ((n.choose 2 : ℕ) : ℚ) = ((n : ℚ) ^ 2 - n) / 2 := by
  refine ⟨requestedPairs_mono (Finset.subset_univ _), ?_, ?_, cast_choose_two n⟩
  · exact (requestedPairs_card s).le.trans
      (Nat.choose_le_choose _ ((Finset.card_le_univ s).trans (Fintype.card_fin n).le))
  · exact (requestedPairs_card _).le.trans
      (Nat.choose_le_choose _ ((Finset.card_le_univ _).trans (Fintype.card_fin n).le))

/-- A cached Gram matrix of the whole data set gives the same restricted Gram matrix as the
kernel itself, for every split. -/
lemma gram_cache_sound {n : ℕ} (κ cached : Fin n → Fin n → ℝ) {s : Finset (Fin n)}
    (h : ∀ p ∈ requestedPairs (Finset.univ : Finset (Fin n)), κ p.1 p.2 = cached p.1 p.2)
    ⦃i j : Fin n⦄ (hi : i ∈ s) (hj : j ∈ s) : gramOf κ i j = gramOf cached i j :=
  gramOf_dependson κ cached (fun p hp => h p (requestedPairs_mono (Finset.subset_univ s) hp)) hi hj

end QatlibQuantumMachineLearning.Papers.HybGenQFM23
