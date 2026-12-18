module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Alternating Layered Ansatzes and Projected Quantum Kernels — Light-Cone Recursion & Scaling

Formalizes the brickwork light-cone purity recursion, Theorem 1 (Eqs. (11)–(13)),
Appendix B.2 exact depth formulas (Eqs. (45)–(51)), bulk `Ω(2^{-2mL})` vs. boundary-edge
`Ω(2^{-mL})` variance lower bounds on product initial states, GHZ vs. product entanglement
suppression, maximally mixed variance collapse, and global exponential vs. logarithmic-depth
polynomial variance asymptotics for:

* Yudai Suzuki and Muyuan Li,
  *Effect of alternating layered ansatzes on trainability of projected quantum kernel*,
  arXiv:2310.00361v1 (2023).

## Main Results
* `alaBulk_excess_purity_eq`: exact excess-purity light-cone representation for arbitrary depth `L`
  and arbitrary initial-state subsystem purities `P₀`, proving `F(ρ₀, L) = 0` on maximally mixed
  states and strictly positive integer weights `t_k(i, j)` (Theorem 1 Eqs. (12)–(13) & Eq. (49))
* `alaBulk_exact_L1_L2_L3`: exact symbolic verification of Eqs. (45), (46), and (47) (noting the
  missing outer square on the large parentheses in printed Eq. (47))
* `alaEdge_excess_purity_eq` & `alaEdge_exact_L2_L3`: exact boundary-anchored edge light-cone
  representation and verification of Eq. (48) (line 2) and Eqs. (50)–(51)
* `theorem1_bulk_product_lower_bound`: exact non-asymptotic lower bound proving
  `Var_bulk ≥ ((2^{2 n_κ} - 1) / (2^{2 n_κ} (2^m + 1)²)) · 2^{-2m(L-1)} = Ω(2^{-2mL})`
  for every block size `m ≥ 2` and every depth `L ≥ 1`
* `theorem1_edge_product_lower_bound`: exact non-asymptotic lower bound proving
  `Var_edge ≥ ((2^{2 n_κ} - 1) / (2^{2 n_κ} (2^m + 1)²)) · 2^{-m(L-1)} = Ω(2^{-mL})`
  for every even block size `m = 2 h ≥ 2` (`q = 2^h ≥ 2`) and every depth `L ≥ 1`
* `ala_entangled_ghz_vs_product_and_mixed_zero`: strict suppression of GHZ variance relative to
  product initial states and exact vanishing on maximally mixed initial states
* `global_vanishing_vs_shallow_ala_asymptotics`: global 2-design variance vanishes exponentially
  (`≤ 2^{-2n} → 0` as `n → ∞`, Proposition 1 Eq. (10)), whereas depth `L ≤ c log₂ n` ALA retains
  at least polynomial variance `Ω(n^{-2mc})` (bulk) and `Ω(n^{-mc})` (edge)
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.AltLayProjK23

open scoped BigOperators
open Filter

/-! ### 1. Exact Last-Layer ALA Variance Prefactor and Global Variance -/

/-- Exact prefactor `d_W² (d_S² - 1) / ((d_W² - 1)² d_S²)` from Eq. (44) (with `d_W = 2^m`,
`d_S = 2^{n_κ}`). -/
noncomputable def alaVarPrefactor (m nκ : ℕ) : ℝ :=
  ((2 : ℝ) ^ m) ^ 2 * (((2 : ℝ) ^ nκ) ^ 2 - 1) /
    ((((2 : ℝ) ^ m) ^ 2 - 1) ^ 2 * ((2 : ℝ) ^ nκ) ^ 2)

/-- Global 2-design projected kernel variance `(2^{2 n_κ} - 1) / (2^{2 n_κ} (2^n + 1)²)`
from Proposition 1 Eq. (10). -/
noncomputable def globalProjVar (n nκ : ℕ) : ℝ :=
  (((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * ((2 : ℝ) ^ n + 1) ^ 2)

/-- The ALA variance induced by an expected pre-last-layer block purity `E_P` (Eq. (44)). -/
noncomputable def alaVarFromPurity (m nκ : ℕ) (EP : ℝ) : ℝ :=
  alaVarPrefactor m nκ * (EP - 1 / (2 : ℝ) ^ m) ^ 2

private lemma two_pow_ge_two {m : ℕ} (hm : 1 ≤ m) : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
  have h1 : (2 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ m := by
    exact pow_le_pow_right₀ (by norm_num) hm
  simpa using h1

private lemma alaVarPrefactor_pos {m nκ : ℕ} (hm : 1 ≤ m) (hnκ : 1 ≤ nκ) :
    0 < alaVarPrefactor m nκ := by
  unfold alaVarPrefactor
  have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := two_pow_ge_two hm
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ nκ := two_pow_ge_two hnκ
  have hnum : 0 < ((2 : ℝ) ^ m) ^ 2 * (((2 : ℝ) ^ nκ) ^ 2 - 1) := by
    have h1 : 0 < ((2 : ℝ) ^ m) ^ 2 := by positivity
    have h2 : 0 < ((2 : ℝ) ^ nκ) ^ 2 - 1 := by nlinarith
    exact mul_pos h1 h2
  have hden : 0 < ((((2 : ℝ) ^ m) ^ 2 - 1) ^ 2 * ((2 : ℝ) ^ nκ) ^ 2) := by
    have h1 : 0 < ((2 : ℝ) ^ m) ^ 2 - 1 := by nlinarith
    have h2 : 0 < ((2 : ℝ) ^ nκ) ^ 2 := by positivity
    positivity
  exact div_pos hnum hden

/-! ### 2. Bulk Brickwork Light-Cone Recursion (Case (1): Theorem 1 Eqs. (12)–(13), (45)–(47), (49)) -/

/-- Exact integer path multiplicity `bulkWeight k i j` of the non-empty contiguous block interval
`[i, j]` (`0 ≤ i ≤ j ≤ k`) after `k` intermediate brickwork layers below the top layer `L = k + 1`.

Each non-empty interval `[i, j]` at layer `k` has two active boundary walls and under the equal
half-block 2-design twirl (`local_twirl_purity_equal_split`, factor `2^{m/2}/(2^m+1)` per wall,
hence `2^m/(2^m+1)²` per layer) contributes to four children at layer `k + 1`:
`(i, j)`, `(i, j + 1)`, `(i + 1, j + 1)`, and (if `i < j`) `(i + 1, j)` (while `i = j` absorbs
into the empty set `∅`). -/
def bulkWeight : ℕ → ℕ → ℕ → ℕ
  | 0, 0, 0 => 1
  | 0, _, _ => 0
  | k + 1, i, j =>
      if i ≤ j then
        bulkWeight k i j +
        (if 0 < j then bulkWeight k i (j - 1) else 0) +
        (if 0 < i ∧ 0 < j then bulkWeight k (i - 1) (j - 1) else 0) +
        (if 0 < i then bulkWeight k (i - 1) j else 0)
      else 0

private lemma bulkWeight_zero_of_gt {k i j : ℕ} (h : j < i) : bulkWeight k i j = 0 := by
  cases k with
  | zero =>
      cases i with
      | zero => omega
      | succ i' => simp [bulkWeight]
  | succ k' =>
      have hnot : ¬ i ≤ j := by omega
      simp [bulkWeight, hnot]

private lemma bulkWeight_zero_of_j_gt {k i j : ℕ} (h : k < j) : bulkWeight k i j = 0 := by
  induction k generalizing i j with
  | zero =>
      cases j with
      | zero => omega
      | succ j' => cases i <;> simp [bulkWeight]
  | succ k' ih =>
      simp only [bulkWeight]
      split_ifs with hle h0j h0ij h0i
      · have h1 : bulkWeight k' i j = 0 := ih (by omega)
        have h2 : bulkWeight k' i (j - 1) = 0 := ih (by omega)
        have h3 : bulkWeight k' (i - 1) (j - 1) = 0 := ih (by omega)
        have h4 : bulkWeight k' (i - 1) j = 0 := ih (by omega)
        omega
      · have h1 : bulkWeight k' i j = 0 := ih (by omega)
        have h2 : bulkWeight k' i (j - 1) = 0 := ih (by omega)
        have h3 : bulkWeight k' (i - 1) (j - 1) = 0 := ih (by omega)
        omega
      · have h1 : bulkWeight k' i j = 0 := ih (by omega)
        have h2 : bulkWeight k' i (j - 1) = 0 := ih (by omega)
        have h4 : bulkWeight k' (i - 1) j = 0 := ih (by omega)
        omega
      · have h1 : bulkWeight k' i j = 0 := ih (by omega)
        have h2 : bulkWeight k' i (j - 1) = 0 := ih (by omega)
        omega
      · omega
      · omega
      · omega
      · omega
      · rfl

/-- One layer of the bulk brickwork 2-design purity twirl acting on a purity functional `P` indexed
by contiguous intervals `(i, j)` (with `P_empty = 1`). -/
noncomputable def bulkPurityStep (d : ℝ) (P : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (d / (d + 1) ^ 2) *
    (P i j + P i (j + 1) + P (i + 1) (j + 1) + (if i < j then P (i + 1) j else 1))

/-- Expected purity of the top-layer block `S_{(p, L)}` after `k = L - 1` bulk brickwork layers
starting from initial-state subsystem purities `P₀` (with `P₀ i j = Tr[ρ_{0, \bar{h}}²]` on
interval `[i, j]`). -/
noncomputable def bulkExpectedPurity (d : ℝ) : ℕ → (ℕ → ℕ → ℝ) → ℝ
  | 0, P => P 0 0
  | k + 1, P => bulkExpectedPurity d k (bulkPurityStep d P)

/-- Maximally mixed initial purity on interval `[i, j]` of `j - i + 1` blocks of dimension `d`:
`P_mix(i, j) = d^{-(j - i + 1)}`. -/
noncomputable def bulkMixedPurity (d : ℝ) (i j : ℕ) : ℝ :=
  1 / d ^ (j - i + 1)

private lemma bulkPurityStep_mixed {d : ℝ} (hd : d ≠ 0) (hd1 : d + 1 ≠ 0)
    (i j : ℕ) (hij : i ≤ j) :
    bulkPurityStep d (bulkMixedPurity d) i j = bulkMixedPurity d i j := by
  unfold bulkPurityStep bulkMixedPurity
  have h1 : j + 1 - i + 1 = (j - i + 1) + 1 := by omega
  have h2 : j + 1 - (i + 1) + 1 = j - i + 1 := by omega
  by_cases hlt : i < j
  · have h3 : j - (i + 1) + 1 + 1 = j - i + 1 := by omega
    simp only [hlt, ↓reduceIte, h1, h2]
    set r : ℕ := j - (i + 1) + 1
    have hlen : j - i + 1 = r + 1 := by omega
    rw [hlen]
    have hdr : d ^ r ≠ 0 := pow_ne_zero r hd
    field_simp [hd, hd1, hdr]
    ring
  · have heq : i = j := by omega
    subst heq
    simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, zero_add]
    have h1' : i + 1 - i + 1 = 2 := by omega
    rw [h1']
    field_simp [hd, hd1]
    ring

private lemma bulkPurityStep_sub_mixed {d : ℝ} (hd : d ≠ 0) (hd1 : d + 1 ≠ 0)
    (P : ℕ → ℕ → ℝ) (i j : ℕ) (hij : i ≤ j) :
    bulkPurityStep d P i j - bulkMixedPurity d i j =
      (d / (d + 1) ^ 2) *
        ((P i j - bulkMixedPurity d i j) +
         (P i (j + 1) - bulkMixedPurity d i (j + 1)) +
         (P (i + 1) (j + 1) - bulkMixedPurity d (i + 1) (j + 1)) +
         (if i < j then P (i + 1) j - bulkMixedPurity d (i + 1) j else 0)) := by
  conv_lhs => rw [← bulkPurityStep_mixed hd hd1 i j hij]
  unfold bulkPurityStep
  split_ifs <;> ring

/-- **Exact Bulk Light-Cone Excess-Purity Theorem** (Theorem 1 Eqs. (12)–(13) & Eq. (49)):

For every depth `L = k + 1` (`k : ℕ`), block dimension `d = 2^m` (`d > 0`), and arbitrary
initial-state subsystem purities `P₀ : ℕ → ℕ → ℝ`:
1. The maximally mixed state `P_mix(i, j) = d^{-(j - i + 1)}` is an exact fixed point:
   `bulkExpectedPurity d k (bulkMixedPurity d) = 1 / d`.
2. For arbitrary `P₀`, the excess purity satisfies the exact closed-form positive-weight expansion:
   `bulkExpectedPurity d k P₀ - 1 / d = (d / (d + 1)²)^k · ∑_{0 ≤ i ≤ j ≤ k} bulkWeight k i j · (P₀ i j - d^{-(j - i + 1)})`. -/
theorem alaBulk_excess_purity_eq {d : ℝ} (hd : d ≠ 0) (hd1 : d + 1 ≠ 0) (k : ℕ)
    (P₀ : ℕ → ℕ → ℝ) :
    bulkExpectedPurity d k P₀ - 1 / d =
      (d / (d + 1) ^ 2) ^ k *
        ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
          (bulkWeight k i j : ℝ) * (P₀ i j - bulkMixedPurity d i j) := by
  induction k generalizing P₀ with
  | zero =>
      simp [bulkExpectedPurity, bulkWeight, bulkMixedPurity]
  | succ k ih =>
      unfold bulkExpectedPurity
      rw [ih (bulkPurityStep d P₀)]
      have hterm :
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (bulkWeight k i j : ℝ) *
                (bulkPurityStep d P₀ i j - bulkMixedPurity d i j) =
            (d / (d + 1) ^ 2) *
              ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (bulkWeight (k + 1) i j : ℝ) * (P₀ i j - bulkMixedPurity d i j) := by
        set E : ℕ → ℕ → ℝ := fun i j => P₀ i j - bulkMixedPurity d i j
        have hlhs :
            ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                (bulkWeight k i j : ℝ) * (bulkPurityStep d P₀ i j - bulkMixedPurity d i j) =
              (d / (d + 1) ^ 2) *
                ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                  (bulkWeight k i j : ℝ) *
                    (E i j + E i (j + 1) + E (i + 1) (j + 1) + (if i < j then E (i + 1) j else 0)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j
          · rw [bulkPurityStep_sub_mixed hd hd1 P₀ i j hij]
            ring
          · have hgt : j < i := by omega
            rw [bulkWeight_zero_of_gt hgt]
            simp
        rw [hlhs]
        congr 1
        -- Re-index each of the 4 child sums onto `Finset.range (k + 2) × Finset.range (k + 2)`.
        have hs1 :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (if i ≤ j then (bulkWeight k i j : ℝ) else 0) * E i j =
              ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                (bulkWeight k i j : ℝ) * E i j := by
          rw [Finset.sum_range_succ]
          have hlast_i :
              ∑ j ∈ Finset.range (k + 2),
                (if k + 1 ≤ j then (bulkWeight k (k + 1) j : ℝ) else 0) * E (k + 1) j = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hle
            · rw [bulkWeight_zero_of_j_gt (by omega)]; simp
            · simp
          rw [hlast_i, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range_succ]
          have hlast_j :
              (if i ≤ k + 1 then (bulkWeight k i (k + 1) : ℝ) else 0) * E i (k + 1) = 0 := by
            rw [bulkWeight_zero_of_j_gt (by omega)]; simp
          rw [hlast_j, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j
          · simp [hij]
          · rw [bulkWeight_zero_of_gt (by omega)]; simp [hij]
        have hs2 :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (if i ≤ j ∧ 0 < j then (bulkWeight k i (j - 1) : ℝ) else 0) * E i j =
              ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                (bulkWeight k i j : ℝ) * E i (j + 1) := by
          rw [Finset.sum_range_succ]
          have hlast_i :
              ∑ j ∈ Finset.range (k + 2),
                (if k + 1 ≤ j ∧ 0 < j then (bulkWeight k (k + 1) (j - 1) : ℝ) else 0) * E (k + 1) j = 0 := by
            refine Finset.sum_eq_zero fun j hj => ?_
            have hjb : j < k + 2 := Finset.mem_range.1 hj
            split_ifs with h
            · rw [bulkWeight_zero_of_gt (by omega)]; simp
            · simp
          rw [hlast_i, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, and_false, ↓reduceIte, zero_mul, add_zero,
            Nat.succ_pos, and_true, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j + 1
          · simp [hij]
          · rw [bulkWeight_zero_of_gt (by omega)]; simp [hij]
        have hs3 :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (if i ≤ j ∧ 0 < i ∧ 0 < j then (bulkWeight k (i - 1) (j - 1) : ℝ) else 0) * E i j =
              ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                (bulkWeight k i j : ℝ) * E (i + 1) (j + 1) := by
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, false_and, and_false, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, and_false, ↓reduceIte, zero_mul, add_zero,
            Nat.succ_pos, and_true, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j
          · simp [hij]
          · rw [bulkWeight_zero_of_gt (by omega)]; simp [hij]
        have hs4 :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (if i ≤ j ∧ 0 < i then (bulkWeight k (i - 1) j : ℝ) else 0) * E i j =
              ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                (bulkWeight k i j : ℝ) * (if i < j then E (i + 1) j else 0) := by
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, and_false, ↓reduceIte, zero_mul,
            Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range_succ]
          have hlast_j :
              (if i + 1 ≤ k + 1 ∧ 0 < i + 1 then (bulkWeight k (i + 1 - 1) (k + 1) : ℝ) else 0) *
                E (i + 1) (k + 1) = 0 := by
            rw [bulkWeight_zero_of_j_gt (by omega)]; simp
          rw [hlast_j, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hlt : i < j
          · have hle : i + 1 ≤ j := by omega
            simp [hlt, hle]
          · have hnot : ¬ (i + 1 ≤ j) := by omega
            simp [hlt, hnot]
        -- Combine the 4 sums using the definition of `bulkWeight (k + 1) i j`.
        have hcomb :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (bulkWeight (k + 1) i j : ℝ) * E i j =
              (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                  (if i ≤ j then (bulkWeight k i j : ℝ) else 0) * E i j) +
              (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                  (if i ≤ j ∧ 0 < j then (bulkWeight k i (j - 1) : ℝ) else 0) * E i j) +
              (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                  (if i ≤ j ∧ 0 < i ∧ 0 < j then (bulkWeight k (i - 1) (j - 1) : ℝ) else 0) * E i j) +
              (∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                  (if i ≤ j ∧ 0 < i then (bulkWeight k (i - 1) j : ℝ) else 0) * E i j) := by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [bulkWeight]
          by_cases hle : i ≤ j <;> by_cases h0i : 0 < i <;> by_cases h0j : 0 < j <;>
            simp [hle, h0i, h0j] <;> ring
        rw [hcomb, hs1, hs2, hs3, hs4]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hterm]
      ring

/-- Total weight `∑_{i, j} bulkWeight k i j` grows at least as `3^k` (each non-empty interval
produces at least 3 non-empty children `(i, j)`, `(i, j+1)`, `(i+1, j+1)`). -/
theorem bulkWeight_sum_ge_three_pow (k : ℕ) :
    (3 : ℝ) ^ k ≤ ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), (bulkWeight k i j : ℝ) := by
  induction k with
  | zero => simp [bulkWeight]
  | succ k ih =>
      -- Evaluate `alaBulk_excess_purity_eq`? Even simpler: direct 4-child lower bound in `ℕ` cast to `ℝ`.
      have hnat :
          3 * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), bulkWeight k i j ≤
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2), bulkWeight (k + 1) i j := by
        have hstep1 :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (if i ≤ j then bulkWeight k i j else 0) =
              ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), bulkWeight k i j := by
          rw [Finset.sum_range_succ]
          have hz : ∑ j ∈ Finset.range (k + 2), (if k + 1 ≤ j then bulkWeight k (k + 1) j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              split_ifs with h
              · exact bulkWeight_zero_of_j_gt (by omega)
              · rfl
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range_succ]
          have hz2 : (if i ≤ k + 1 then bulkWeight k i (k + 1) else 0) = 0 := by
            split_ifs
            · exact bulkWeight_zero_of_j_gt (by omega)
            · rfl
          rw [hz2, add_zero]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j
          · simp [hij]
          · rw [bulkWeight_zero_of_gt (by omega)]; simp [hij]
        have hstep2 :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (if i ≤ j ∧ 0 < j then bulkWeight k i (j - 1) else 0) =
              ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), bulkWeight k i j := by
          rw [Finset.sum_range_succ]
          have hz : ∑ j ∈ Finset.range (k + 2),
              (if k + 1 ≤ j ∧ 0 < j then bulkWeight k (k + 1) (j - 1) else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have := Finset.mem_range.1 hj
              split_ifs with h
              · exact bulkWeight_zero_of_gt (by omega)
              · rfl
          rw [hz, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, and_false, ↓reduceIte, add_zero, Nat.succ_pos, and_true,
            Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j + 1
          · simp [hij]
          · rw [bulkWeight_zero_of_gt (by omega)]; simp [hij]
        have hstep3 :
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                (if i ≤ j ∧ 0 < i ∧ 0 < j then bulkWeight k (i - 1) (j - 1) else 0) =
              ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), bulkWeight k i j := by
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, false_and, and_false, ↓reduceIte, Finset.sum_const_zero,
            add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_range_succ']
          simp only [lt_self_iff_false, and_false, ↓reduceIte, add_zero, Nat.succ_pos,
            and_true, Nat.add_sub_cancel]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i ≤ j
          · simp [hij]
          · rw [bulkWeight_zero_of_gt (by omega)]; simp [hij]
        have h3eq :
            3 * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), bulkWeight k i j =
              ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2),
                ((if i ≤ j then bulkWeight k i j else 0) +
                 (if i ≤ j ∧ 0 < j then bulkWeight k i (j - 1) else 0) +
                 (if i ≤ j ∧ 0 < i ∧ 0 < j then bulkWeight k (i - 1) (j - 1) else 0)) := by
          simp only [Finset.sum_add_distrib, hstep1, hstep2, hstep3]
          omega
        rw [h3eq]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simp only [bulkWeight]
        by_cases hle : i ≤ j <;> by_cases h0i : 0 < i <;> by_cases h0j : 0 < j <;>
          simp [hle, h0i, h0j]
      have hreal :
          (3 : ℝ) * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), (bulkWeight k i j : ℝ) ≤
            ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2), (bulkWeight (k + 1) i j : ℝ) := by
        exact_mod_cast hnat
      calc
        (3 : ℝ) ^ (k + 1) = 3 * (3 : ℝ) ^ k := by ring
        _ ≤ 3 * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1), (bulkWeight k i j : ℝ) := by
            linarith
        _ ≤ ∑ i ∈ Finset.range (k + 2), ∑ j ∈ Finset.range (k + 2), (bulkWeight (k + 1) i j : ℝ) :=
            hreal

/-- Exact verification of Appendix B.2.2 Eqs. (45), (46), and (47) (depths `L = 1, 2, 3`, bulk):
exact weight tables `(1)`, `(1, 1, 1)` summing to `3`, and `(1, 3, 1, 2, 2, 1)` summing to `10`
with exact constant terms `1`, `2 + 1/d`, and `5 + 4/d + 1/d²`. -/
theorem alaBulk_exact_L1_L2_L3 {d : ℝ} (hd : d ≠ 0) (hd1 : d + 1 ≠ 0) (P₀ : ℕ → ℕ → ℝ) :
    (bulkExpectedPurity d 0 P₀ - 1 / d = P₀ 0 0 - 1 / d) ∧
    (bulkExpectedPurity d 1 P₀ - 1 / d =
      (1 / (d + 1) ^ 2) * (d * (P₀ 0 0 + P₀ 1 1 + P₀ 0 1) - (2 + 1 / d))) ∧
    (bulkExpectedPurity d 2 P₀ - 1 / d =
      (d / (d + 1) ^ 4) *
        (d * (P₀ 0 0 + 3 * P₀ 1 1 + P₀ 2 2 + 2 * P₀ 0 1 + 2 * P₀ 1 2 + P₀ 0 2) -
          (5 + 4 / d + 1 / d ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [bulkExpectedPurity]
  · rw [alaBulk_excess_purity_eq hd hd1 1 P₀]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bulkMixedPurity]
    have h00 : bulkWeight 1 0 0 = 1 := by decide
    have h01 : bulkWeight 1 0 1 = 1 := by decide
    have h10 : bulkWeight 1 1 0 = 0 := by decide
    have h11 : bulkWeight 1 1 1 = 1 := by decide
    rw [h00, h01, h10, h11]
    norm_num
    field_simp [hd, hd1]
    ring
  · rw [alaBulk_excess_purity_eq hd hd1 2 P₀]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, bulkMixedPurity]
    have h00 : bulkWeight 2 0 0 = 1 := by decide
    have h01 : bulkWeight 2 0 1 = 2 := by decide
    have h02 : bulkWeight 2 0 2 = 1 := by decide
    have h10 : bulkWeight 2 1 0 = 0 := by decide
    have h11 : bulkWeight 2 1 1 = 3 := by decide
    have h12 : bulkWeight 2 1 2 = 2 := by decide
    have h20 : bulkWeight 2 2 0 = 0 := by decide
    have h21 : bulkWeight 2 2 1 = 0 := by decide
    have h22 : bulkWeight 2 2 2 = 1 := by decide
    rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
    norm_num
    field_simp [hd, hd1]
    ring

/-- **Theorem 1 Bulk Variance Lower Bound (`Ω(2^{-2mL})`)**:

For every block size `m ≥ 1`, projected subsystem size `n_κ ≥ 1`, and depth `L = k + 1 ≥ 1`, on
any pure product initial state (`P₀ i j = 1` for all intervals `[i, j]`):
1. `bulkExpectedPurity (2^m) k (fun _ _ => 1) - 2^{-m} ≥ (1 - 2^{-m}) · (2^m)^{-k}`, and
2. `alaVarFromPurity m n_κ (bulkExpectedPurity (2^m) k (fun _ _ => 1)) ≥ ((2^{2 n_κ} - 1) / (2^{2 n_κ} (2^m + 1)²)) · 2^{-2 m k}`. -/
theorem theorem1_bulk_product_lower_bound {m nκ : ℕ} (hm : 1 ≤ m) (hnκ : 1 ≤ nκ) (k : ℕ) :
    let d : ℝ := (2 : ℝ) ^ m
    let EP : ℝ := bulkExpectedPurity d k (fun _ _ => 1)
    ((1 - 1 / d) * (1 / d) ^ k ≤ EP - 1 / d) ∧
    ((((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * (d + 1) ^ 2) * (1 / (2 : ℝ) ^ (2 * m * k)) ≤
      alaVarFromPurity m nκ EP) := by
  intro d EP
  have hd_ge2 : (2 : ℝ) ≤ d := two_pow_ge_two hm
  have hd_pos : 0 < d := by linarith
  have hd : d ≠ 0 := ne_of_gt hd_pos
  have hd1_pos : 0 < d + 1 := by linarith
  have hd1 : d + 1 ≠ 0 := ne_of_gt hd1_pos
  have h1 : (1 - 1 / d) * (1 / d) ^ k ≤ EP - 1 / d := by
    rw [show EP - 1 / d = bulkExpectedPurity d k (fun _ _ => 1) - 1 / d from rfl,
      alaBulk_excess_purity_eq hd hd1 k (fun _ _ => 1)]
    have hterm_ge : ∀ i j : ℕ,
        (bulkWeight k i j : ℝ) * (1 - 1 / d) ≤
          (bulkWeight k i j : ℝ) * (1 - bulkMixedPurity d i j) := by
      intro i j
      have hw : (0 : ℝ) ≤ (bulkWeight k i j : ℝ) := Nat.cast_nonneg _
      have hpow : d ≤ d ^ (j - i + 1) := by
        have h1le : 1 ≤ j - i + 1 := Nat.succ_pos _
        calc d = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ (j - i + 1) := pow_le_pow_right₀ (by linarith) h1le
      have hinv : bulkMixedPurity d i j ≤ 1 / d := by
        unfold bulkMixedPurity
        exact one_div_le_one_div_of_le hd_pos hpow
      have hdiff : 1 - 1 / d ≤ 1 - bulkMixedPurity d i j := by linarith
      exact mul_le_mul_of_nonneg_left hdiff hw
    have hsum_ge :
        (1 - 1 / d) * (3 : ℝ) ^ k ≤
          ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (bulkWeight k i j : ℝ) * (1 - bulkMixedPurity d i j) := by
      have h1d : 0 ≤ 1 - 1 / d := by
        have : 1 / d ≤ 1 := by rw [div_le_one hd_pos]; linarith
        linarith
      calc
        (1 - 1 / d) * (3 : ℝ) ^ k
            ≤ (1 - 1 / d) * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
                (bulkWeight k i j : ℝ) :=
              mul_le_mul_of_nonneg_left (bulkWeight_sum_ge_three_pow k) h1d
        _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (bulkWeight k i j : ℝ) * (1 - 1 / d) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (bulkWeight k i j : ℝ) * (1 - bulkMixedPurity d i j) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_ge i j
    have hbase : 1 / d ≤ 3 * (d / (d + 1) ^ 2) := by
      rw [div_le_iff₀ hd_pos]
      rw [show 3 * (d / (d + 1) ^ 2) * d = (3 * d ^ 2) / (d + 1) ^ 2 by ring]
      rw [one_le_div (by positivity)]
      nlinarith
    have hpow_ge : (1 / d) ^ k ≤ (3 * (d / (d + 1) ^ 2)) ^ k :=
      pow_le_pow_left₀ (by positivity) hbase k
    have h1d_nn : 0 ≤ 1 - 1 / d := by
      have : 1 / d ≤ 1 := by rw [div_le_one hd_pos]; linarith
      linarith
    calc
      (1 - 1 / d) * (1 / d) ^ k
          ≤ (1 - 1 / d) * (3 * (d / (d + 1) ^ 2)) ^ k :=
            mul_le_mul_of_nonneg_left hpow_ge h1d_nn
      _ = (d / (d + 1) ^ 2) ^ k * ((1 - 1 / d) * (3 : ℝ) ^ k) := by
            rw [mul_pow]; ring
      _ ≤ (d / (d + 1) ^ 2) ^ k *
            ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (bulkWeight k i j : ℝ) * (1 - bulkMixedPurity d i j) :=
            mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  refine ⟨h1, ?_⟩
  have h1d_nn : 0 ≤ (1 - 1 / d) * (1 / d) ^ k := by
    have : 1 / d ≤ 1 := by rw [div_le_one hd_pos]; linarith
    have : 0 ≤ 1 - 1 / d := by linarith
    positivity
  have hsq : ((1 - 1 / d) * (1 / d) ^ k) ^ 2 ≤ (EP - 1 / d) ^ 2 :=
    pow_le_pow_left₀ h1d_nn h1 2
  have hpref_pos : 0 < alaVarPrefactor m nκ := alaVarPrefactor_pos hm hnκ
  have hmul : alaVarPrefactor m nκ * ((1 - 1 / d) * (1 / d) ^ k) ^ 2 ≤ alaVarFromPurity m nκ EP :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt hpref_pos)
  -- Simplify `alaVarPrefactor m nκ * ((1 - 1 / d) * (1 / d) ^ k) ^ 2` to the exact target bound.
  have hsimp :
      alaVarPrefactor m nκ * ((1 - 1 / d) * (1 / d) ^ k) ^ 2 =
        (((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * (d + 1) ^ 2) *
          (1 / (2 : ℝ) ^ (2 * m * k)) := by
    unfold alaVarPrefactor
    have hd2m1 : d ^ 2 - 1 ≠ 0 := by nlinarith
    have h2n : ((2 : ℝ) ^ nκ) ^ 2 ≠ 0 := by positivity
    have hpow_eq : (1 / d) ^ k * (1 / d) ^ k = 1 / (2 : ℝ) ^ (2 * m * k) := by
      have h2mk : (2 : ℝ) ^ (2 * m * k) = (d ^ k) ^ 2 := by
        simp only [d, ← pow_mul]
        congr 1; ring
      rw [h2mk, one_div_pow]
      field_simp [pow_ne_zero k hd]
    rw [mul_pow, sq ((1 / d) ^ k), hpow_eq]
    change (d ^ 2 * (((2 : ℝ) ^ nκ) ^ 2 - 1) / ((d ^ 2 - 1) ^ 2 * ((2 : ℝ) ^ nκ) ^ 2)) *
        ((1 - 1 / d) ^ 2 * (1 / (2 : ℝ) ^ (2 * m * k))) = _
    field_simp [hd, hd1, hd2m1, h2n]
    ring
  linarith

/-! ### 3. Boundary-Anchored Edge Light-Cone Recursion (Case (2): Eqs. (48), (50)–(51)) -/

/-- One layer of the boundary-anchored edge light-cone purity twirl (Case (2), half-block
dimension `q = 2^{m/2}`). A non-empty boundary-anchored region of `r ≥ 1` half-blocks has a
single active right wall and splits into `r - 1` (absorbing at `r = 0` with `P(0) = 1`) and
`r + 1` with weight `q / (q² + 1)` each (`local_twirl_purity_equal_split`). -/
noncomputable def edgePurityStep (q : ℝ) (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => (q / (q ^ 2 + 1)) * (P r + P (r + 2))

/-- Expected purity of the boundary-anchored edge top block (`r = 2` half-blocks, dimension
`q² = 2^m`) after `k = L - 1` edge brickwork layers. -/
noncomputable def edgeExpectedPurity (q : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, P => P 2
  | k + 1, P => edgeExpectedPurity q k (edgePurityStep q P)

/-- Maximally mixed initial purity on `r` half-blocks of dimension `q`: `q^{-r}` (`1` at `r = 0`). -/
noncomputable def edgeMixedPurity (q : ℝ) (r : ℕ) : ℝ :=
  1 / q ^ r

private lemma edgePurityStep_mixed {q : ℝ} (hq : q ≠ 0) (hq2 : q ^ 2 + 1 ≠ 0) (r : ℕ) :
    edgePurityStep q (edgeMixedPurity q) r = edgeMixedPurity q r := by
  cases r with
  | zero => simp [edgePurityStep, edgeMixedPurity]
  | succ r =>
      unfold edgePurityStep edgeMixedPurity
      have hqr : q ^ r ≠ 0 := pow_ne_zero r hq
      field_simp [hq, hq2, hqr]
      ring

private lemma edge_excess_step_ge {q : ℝ} (hq : 2 ≤ q) (r : ℕ) :
    (1 / q) * (1 - edgeMixedPurity q r) ≤
      edgePurityStep q (fun _ => 1) r - edgeMixedPurity q r := by
  have hq_pos : 0 < q := by linarith
  have hq0 : q ≠ 0 := ne_of_gt hq_pos
  have hq2_pos : 0 < q ^ 2 + 1 := by nlinarith
  have hq2 : q ^ 2 + 1 ≠ 0 := ne_of_gt hq2_pos
  cases r with
  | zero =>
      simp [edgePurityStep, edgeMixedPurity]
  | succ r =>
      conv_rhs => rw [← edgePurityStep_mixed hq0 hq2 (r + 1)]
      cases r with
      | zero =>
          simp only [edgePurityStep, edgeMixedPurity, pow_zero, div_one, pow_one, zero_add]
          rw [show (q / (q ^ 2 + 1)) * (1 + 1) - (q / (q ^ 2 + 1)) * (1 + 1 / q ^ 2) =
              (q / (q ^ 2 + 1)) * (1 - 1 / q ^ 2) by ring]
          rw [show (1 / q) * (1 - 1 / q) = (q - 1) / q ^ 2 by field_simp [hq0]]
          rw [show (q / (q ^ 2 + 1)) * (1 - 1 / q ^ 2) = (q ^ 2 - 1) / (q * (q ^ 2 + 1)) by
            field_simp [hq0, hq2]]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      | succ r' =>
          simp only [edgePurityStep, edgeMixedPurity]
          have hqr : 0 < q ^ (r' + 2) := by positivity
          have hqr_ge : q ^ 2 ≤ q ^ (r' + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          have hgoal_num :
              (q - 1) * (q ^ 2 + 1) ≤ (q ^ 2 - 1) * q ^ (r' + 2) := by
            have h1 : (q - 1) * (q ^ 2 + 1) ≤ (q ^ 2 - 1) * q ^ 2 := by
              have hq2' : q ^ 2 + 1 ≤ (q + 1) * q ^ 2 := by nlinarith
              have hqm1 : 0 ≤ q - 1 := by linarith
              calc (q - 1) * (q ^ 2 + 1) ≤ (q - 1) * ((q + 1) * q ^ 2) :=
                    mul_le_mul_of_nonneg_left hq2' hqm1
                _ = (q ^ 2 - 1) * q ^ 2 := by ring
            have h2 : (q ^ 2 - 1) * q ^ 2 ≤ (q ^ 2 - 1) * q ^ (r' + 2) :=
              mul_le_mul_of_nonneg_left hqr_ge (by nlinarith)
            linarith
          have hrew :
              (q / (q ^ 2 + 1)) * (1 + 1) -
                (q / (q ^ 2 + 1)) * (1 / q ^ (r' + 1) + 1 / q ^ (r' + 3)) -
                (1 / q) * (1 - 1 / q ^ (r' + 2)) =
              ((q ^ 2 - 1) * q ^ (r' + 2) - (q - 1) * (q ^ 2 + 1)) /
                (q * (q ^ 2 + 1) * q ^ (r' + 2)) := by
            have hqne : q ^ (r' + 1) ≠ 0 := pow_ne_zero _ hq0
            have hq2ne : q ^ (r' + 2) ≠ 0 := pow_ne_zero _ hq0
            have hq3ne : q ^ (r' + 3) ≠ 0 := pow_ne_zero _ hq0
            have hp2 : q ^ (r' + 2) = q ^ (r' + 1) * q := pow_succ _ _
            have hp3 : q ^ (r' + 3) = q ^ (r' + 1) * q ^ 2 := by rw [pow_succ, hp2]; ring
            field_simp [hq0, hq2, hqne, hq2ne, hq3ne]
            rw [hp3, hp2]
            ring
          have hnonneg : 0 ≤ ((q ^ 2 - 1) * q ^ (r' + 2) - (q - 1) * (q ^ 2 + 1)) /
              (q * (q ^ 2 + 1) * q ^ (r' + 2)) :=
            div_nonneg (by linarith) (by positivity)
          have hsub :
              0 ≤ (q / (q ^ 2 + 1)) * (1 + 1) -
                (q / (q ^ 2 + 1)) * (1 / q ^ (r' + 1) + 1 / q ^ (r' + 3)) -
                (1 / q) * (1 - 1 / q ^ (r' + 2)) := by
            rw [hrew]; exact hnonneg
          linarith

private lemma edgePurityStep_mono {q : ℝ} (hq : 0 ≤ q) {P Q : ℕ → ℝ} (hPQ : ∀ r, P r ≤ Q r)
    (r : ℕ) : edgePurityStep q P r ≤ edgePurityStep q Q r := by
  cases r with
  | zero => simp [edgePurityStep]
  | succ r =>
      unfold edgePurityStep
      have hfac : 0 ≤ q / (q ^ 2 + 1) := div_nonneg hq (by positivity)
      exact mul_le_mul_of_nonneg_left (add_le_add (hPQ r) (hPQ (r + 2))) hfac

private lemma edgeExpectedPurity_mono {q : ℝ} (hq : 0 ≤ q) (k : ℕ) {P Q : ℕ → ℝ}
    (hPQ : ∀ r, P r ≤ Q r) : edgeExpectedPurity q k P ≤ edgeExpectedPurity q k Q := by
  induction k generalizing P Q with
  | zero => exact hPQ 2
  | succ k ih => exact ih (edgePurityStep_mono hq hPQ)

private lemma edgePurityStep_affine {q : ℝ} (hq0 : q ≠ 0) (hq2 : q ^ 2 + 1 ≠ 0) (c : ℝ)
    (r : ℕ) :
    edgePurityStep q (fun s => edgeMixedPurity q s + c * (1 - edgeMixedPurity q s)) r =
      edgeMixedPurity q r + c * (edgePurityStep q (fun _ => 1) r - edgeMixedPurity q r) := by
  rw [← edgePurityStep_mixed hq0 hq2 r]
  cases r with
  | zero => simp [edgePurityStep]
  | succ r =>
      unfold edgePurityStep
      ring

/-- Exact verification of Appendix B.2.2 Eq. (48) (line 2, `L = 3` edge) and `L = 2` edge:
for boundary-anchored edge ALA with half-block dim `q = 2^{m/2}` (`d = q² = 2^m`),
* `L = 2` (`k = 1`): `E[P] - 1/q² = (q / (q² + 1)) · (P(1) + P(3)) - 1/q²`;
* `L = 3` (`k = 2`): `E[P] - 1/q² = (1 / (q² + 1)²) · (q² (2 P(2) + P(4)) - (2 + 1/q²))`,
  matching Eq. (48) line 2 identically (and equaling the `L = 2` bulk expression on product states). -/
theorem alaEdge_exact_L2_L3 {q : ℝ} (hq : q ≠ 0) (hq2 : q ^ 2 + 1 ≠ 0) (P₀ : ℕ → ℝ)
    (hP0 : P₀ 0 = 1) :
    (edgeExpectedPurity q 1 P₀ - 1 / q ^ 2 =
      (q / (q ^ 2 + 1)) * (P₀ 1 + P₀ 3) - 1 / q ^ 2) ∧
    (edgeExpectedPurity q 2 P₀ - 1 / q ^ 2 =
      (1 / (q ^ 2 + 1) ^ 2) * (q ^ 2 * (2 * P₀ 2 + P₀ 4) - (2 + 1 / q ^ 2))) ∧
    (edgeExpectedPurity q 2 (fun _ => 1) - 1 / q ^ 2 =
      bulkExpectedPurity (q ^ 2) 1 (fun _ _ => 1) - 1 / q ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [edgeExpectedPurity, edgePurityStep]
  · simp only [edgeExpectedPurity, edgePurityStep, hP0]
    field_simp [hq, hq2]
    ring
  · have hq4 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
    have hbulk := (alaBulk_exact_L1_L2_L3 (d := q ^ 2) hq4 hq2 (fun _ _ => 1)).2.1
    rw [hbulk]
    simp only [edgeExpectedPurity, edgePurityStep]
    field_simp [hq, hq2]
    ring

/-- **Theorem 1 Boundary-Edge Variance Lower Bound (`Ω(2^{-mL})`)**:

For every even block size `m = 2 h` with `h ≥ 1` (half-block dimension `q = 2^h ≥ 2`, block
dimension `d = q² = 2^m`), projected subsystem size `n_κ ≥ 1`, and depth `L = k + 1 ≥ 1`:
1. On maximally mixed initial states `P_mix(r) = q^{-r}`, `edgeExpectedPurity q k P_mix = 1 / 2^m`,
   so `Var_edge = 0`.
2. On pure product initial states (`P₀ r = 1`),
   `edgeExpectedPurity q k (fun _ => 1) - 2^{-m} ≥ (1 - 2^{-m}) · 2^{-h k}`, and
   `alaVarFromPurity (2 * h) n_κ (edgeExpectedPurity q k (fun _ => 1)) ≥ ((2^{2 n_κ} - 1) / (2^{2 n_κ} (2^{2h} + 1)²)) · 2^{-2 h k}` (`= Ω(2^{-mL})`). -/
theorem theorem1_edge_product_lower_bound {h nκ : ℕ} (hh : 1 ≤ h) (hnκ : 1 ≤ nκ) (k : ℕ) :
    let q : ℝ := (2 : ℝ) ^ h
    let d : ℝ := (2 : ℝ) ^ (2 * h)
    let EP : ℝ := edgeExpectedPurity q k (fun _ => 1)
    (edgeExpectedPurity q k (edgeMixedPurity q) = 1 / d) ∧
    ((1 - 1 / d) * (1 / q) ^ k ≤ EP - 1 / d) ∧
    ((((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * (d + 1) ^ 2) * (1 / (2 : ℝ) ^ (2 * h * k)) ≤
      alaVarFromPurity (2 * h) nκ EP) := by
  intro q d EP
  have hq_ge2 : (2 : ℝ) ≤ q := two_pow_ge_two hh
  have hq_pos : 0 < q := by linarith
  have hq0 : q ≠ 0 := ne_of_gt hq_pos
  have hq2_pos : 0 < q ^ 2 + 1 := by nlinarith
  have hq2 : q ^ 2 + 1 ≠ 0 := ne_of_gt hq2_pos
  have hd_eq : d = q ^ 2 := by
    simp only [d, q, ← pow_mul]
    congr 1; ring
  have hmix : ∀ n : ℕ, edgeExpectedPurity q n (edgeMixedPurity q) = 1 / d := by
    intro n
    induction n with
    | zero => simp [edgeExpectedPurity, edgeMixedPurity, hd_eq]
    | succ n ih =>
        unfold edgeExpectedPurity
        have hstep : edgePurityStep q (edgeMixedPurity q) = edgeMixedPurity q :=
          funext (edgePurityStep_mixed hq0 hq2)
        rw [hstep, ih]
  have hgen : ∀ n : ℕ, ∀ c : ℝ, 0 ≤ c →
      c * (1 / q) ^ n * (1 - 1 / d) ≤
        edgeExpectedPurity q n (fun s => edgeMixedPurity q s + c * (1 - edgeMixedPurity q s)) - 1 / d := by
    intro n
    induction n with
    | zero =>
        intro c _
        simp [edgeExpectedPurity, edgeMixedPurity, hd_eq]
    | succ n ih =>
        intro c hc
        unfold edgeExpectedPurity
        have hstep_ge : ∀ r : ℕ,
            edgeMixedPurity q r + (c * (1 / q)) * (1 - edgeMixedPurity q r) ≤
              edgePurityStep q (fun s => edgeMixedPurity q s + c * (1 - edgeMixedPurity q s)) r := by
          intro r
          rw [edgePurityStep_affine hq0 hq2 c r]
          have h1 := edge_excess_step_ge hq_ge2 r
          have h2 : c * ((1 / q) * (1 - edgeMixedPurity q r)) ≤
              c * (edgePurityStep q (fun _ => 1) r - edgeMixedPurity q r) :=
            mul_le_mul_of_nonneg_left h1 hc
          linarith
        have hmono := edgeExpectedPurity_mono (le_of_lt hq_pos) n hstep_ge
        have hrec := ih (c * (1 / q)) (by positivity)
        calc
          c * (1 / q) ^ (n + 1) * (1 - 1 / d)
              = (c * (1 / q)) * (1 / q) ^ n * (1 - 1 / d) := by rw [pow_succ']; ring
          _ ≤ edgeExpectedPurity q n
                (fun r => edgeMixedPurity q r + c * (1 / q) * (1 - edgeMixedPurity q r)) - 1 / d := hrec
          _ ≤ edgeExpectedPurity q n
                (edgePurityStep q (fun s => edgeMixedPurity q s + c * (1 - edgeMixedPurity q s))) - 1 / d := by
              linarith
  have h1 : (1 - 1 / d) * (1 / q) ^ k ≤ EP - 1 / d := by
    have h := hgen k 1 zero_le_one
    have hfun : (fun s => edgeMixedPurity q s + 1 * (1 - edgeMixedPurity q s)) = fun _ => 1 := by
      ext s; ring
    rw [hfun] at h
    simpa [EP, mul_comm, mul_left_comm] using h
  refine ⟨hmix k, h1, ?_⟩
  have hm_ge1 : 1 ≤ 2 * h := by omega
  have hd_ge2 : (2 : ℝ) ≤ d := two_pow_ge_two hm_ge1
  have hd_pos : 0 < d := by linarith
  have h1d_nn : 0 ≤ (1 - 1 / d) * (1 / q) ^ k := by
    have : 1 / d ≤ 1 := by rw [div_le_one hd_pos]; linarith
    have : 0 ≤ 1 - 1 / d := by linarith
    positivity
  have hsq : ((1 - 1 / d) * (1 / q) ^ k) ^ 2 ≤ (EP - 1 / d) ^ 2 :=
    pow_le_pow_left₀ h1d_nn h1 2
  have hpref_pos : 0 < alaVarPrefactor (2 * h) nκ := alaVarPrefactor_pos hm_ge1 hnκ
  have hmul : alaVarPrefactor (2 * h) nκ * ((1 - 1 / d) * (1 / q) ^ k) ^ 2 ≤
      alaVarFromPurity (2 * h) nκ EP :=
    mul_le_mul_of_nonneg_left hsq (le_of_lt hpref_pos)
  have hsimp :
      alaVarPrefactor (2 * h) nκ * ((1 - 1 / d) * (1 / q) ^ k) ^ 2 =
        (((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * (d + 1) ^ 2) *
          (1 / (2 : ℝ) ^ (2 * h * k)) := by
    unfold alaVarPrefactor
    have hd0 : d ≠ 0 := ne_of_gt hd_pos
    have hd1 : d + 1 ≠ 0 := by linarith
    have hd2m1 : d ^ 2 - 1 ≠ 0 := by nlinarith
    have h2n : ((2 : ℝ) ^ nκ) ^ 2 ≠ 0 := by positivity
    have hqpow : (1 / q) ^ k * (1 / q) ^ k = 1 / (2 : ℝ) ^ (2 * h * k) := by
      have h2hk : (2 : ℝ) ^ (2 * h * k) = (q ^ k) ^ 2 := by
        simp only [q, ← pow_mul]
        congr 1; ring
      rw [h2hk, one_div_pow]
      field_simp [pow_ne_zero k hq0]
    rw [mul_pow, sq ((1 / q) ^ k), hqpow]
    change (d ^ 2 * (((2 : ℝ) ^ nκ) ^ 2 - 1) / ((d ^ 2 - 1) ^ 2 * ((2 : ℝ) ^ nκ) ^ 2)) *
        ((1 - 1 / d) ^ 2 * (1 / (2 : ℝ) ^ (2 * h * k))) = _
    field_simp [hd0, hd1, hd2m1, h2n]
    ring
  linarith

/-! ### 4. Initial-State Entanglement (Mixed Collapse & GHZ Suppression) and Asymptotics -/

/-- **Initial-State Dependence** (Theorem 1 p. 6 & Appendix B.2 p. 23):
1. Maximally mixed initial state (`P₀ = bulkMixedPurity d`): `Var_bulk = 0` identically for all `k`.
2. GHZ initial state (`P₀ = 1/2` on all proper non-empty light-cone intervals, `m ≥ 2` so `d ≥ 4`):
   `0 < Var_bulk(GHZ) < Var_bulk(product)` strictly for every depth `L = k + 1 ≥ 1`. -/
theorem ala_entangled_ghz_vs_product_and_mixed_zero {m nκ : ℕ} (hm : 2 ≤ m) (hnκ : 1 ≤ nκ) (k : ℕ) :
    let d : ℝ := (2 : ℝ) ^ m
    alaVarFromPurity m nκ (bulkExpectedPurity d k (bulkMixedPurity d)) = 0 ∧
    0 < alaVarFromPurity m nκ (bulkExpectedPurity d k (fun _ _ => (1 : ℝ) / 2)) ∧
    alaVarFromPurity m nκ (bulkExpectedPurity d k (fun _ _ => (1 : ℝ) / 2)) <
      alaVarFromPurity m nκ (bulkExpectedPurity d k (fun _ _ => 1)) := by
  intro d
  have hm1 : 1 ≤ m := by omega
  have hd_ge4 : (4 : ℝ) ≤ d := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hd_pos : 0 < d := by linarith
  have hd : d ≠ 0 := ne_of_gt hd_pos
  have hd1 : d + 1 ≠ 0 := by linarith
  have hpref_pos : 0 < alaVarPrefactor m nκ := alaVarPrefactor_pos hm1 hnκ
  -- 1. Maximally mixed variance = 0.
  have hmix : alaVarFromPurity m nκ (bulkExpectedPurity d k (bulkMixedPurity d)) = 0 := by
    unfold alaVarFromPurity
    rw [alaBulk_excess_purity_eq hd hd1 k (bulkMixedPurity d)]
    simp
  -- 2. Strict positivity of GHZ excess purity and strict dominance by product excess purity.
  have hghz_pos : 0 < bulkExpectedPurity d k (fun _ _ => (1 : ℝ) / 2) - 1 / d := by
    rw [alaBulk_excess_purity_eq hd hd1 k (fun _ _ => (1 : ℝ) / 2)]
    have hfac_pos : 0 < (d / (d + 1) ^ 2) ^ k := by positivity
    have hterm_ge : ∀ i j : ℕ,
        (bulkWeight k i j : ℝ) * (1 / 4 : ℝ) ≤
          (bulkWeight k i j : ℝ) * ((1 : ℝ) / 2 - bulkMixedPurity d i j) := by
      intro i j
      have hw : (0 : ℝ) ≤ (bulkWeight k i j : ℝ) := Nat.cast_nonneg _
      have hpow : (4 : ℝ) ≤ d ^ (j - i + 1) := by
        calc (4 : ℝ) ≤ d := hd_ge4
          _ = d ^ 1 := (pow_one d).symm
          _ ≤ d ^ (j - i + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_pos _)
      have hinv : bulkMixedPurity d i j ≤ 1 / 4 := by
        unfold bulkMixedPurity
        exact one_div_le_one_div_of_le (by norm_num) hpow
      exact mul_le_mul_of_nonneg_left (by linarith) hw
    have hsum_pos :
        0 < ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (bulkWeight k i j : ℝ) * ((1 : ℝ) / 2 - bulkMixedPurity d i j) := by
      have h3 : (0 : ℝ) < (1 / 4 : ℝ) * (3 : ℝ) ^ k := by positivity
      calc
        0 < (1 / 4 : ℝ) * (3 : ℝ) ^ k := h3
        _ ≤ (1 / 4 : ℝ) * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (bulkWeight k i j : ℝ) :=
            mul_le_mul_of_nonneg_left (bulkWeight_sum_ge_three_pow k) (by norm_num)
        _ = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
              (bulkWeight k i j : ℝ) * (1 / 4 : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_ge i j
    exact mul_pos hfac_pos hsum_pos
  have hghz_lt_prod :
      bulkExpectedPurity d k (fun _ _ => (1 : ℝ) / 2) - 1 / d <
        bulkExpectedPurity d k (fun _ _ => 1) - 1 / d := by
    rw [alaBulk_excess_purity_eq hd hd1 k (fun _ _ => (1 : ℝ) / 2),
      alaBulk_excess_purity_eq hd hd1 k (fun _ _ => 1)]
    have hfac_pos : 0 < (d / (d + 1) ^ 2) ^ k := by positivity
    refine mul_lt_mul_of_pos_left ?_ hfac_pos
    have hdiff :
        (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (bulkWeight k i j : ℝ) * (1 - bulkMixedPurity d i j)) -
        (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (bulkWeight k i j : ℝ) * ((1 : ℝ) / 2 - bulkMixedPurity d i j)) =
          (1 / 2 : ℝ) * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
            (bulkWeight k i j : ℝ) := by
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) * ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (bulkWeight k i j : ℝ) := by
      have : (0 : ℝ) < (1 / 2 : ℝ) * (3 : ℝ) ^ k := by positivity
      linarith [mul_le_mul_of_nonneg_left (bulkWeight_sum_ge_three_pow k) (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    linarith
  refine ⟨hmix, ?_, ?_⟩
  · unfold alaVarFromPurity
    exact mul_pos hpref_pos (sq_pos_of_pos hghz_pos)
  · unfold alaVarFromPurity
    have hsq_lt :
        (bulkExpectedPurity d k (fun _ _ => (1 : ℝ) / 2) - 1 / d) ^ 2 <
          (bulkExpectedPurity d k (fun _ _ => 1) - 1 / d) ^ 2 := by
      nlinarith
    exact mul_lt_mul_of_pos_left hsq_lt hpref_pos

/-- **Global Exponential Concentration vs. Logarithmic-Depth ALA Polynomial Trainability**
(Proposition 1 Eq. (10) & Theorem 1 p. 6, p. 23):
1. For every `n ≥ 1` and `n_κ ≥ 1`, `0 < globalProjVar n n_κ ≤ 1 / 2^{2n}`, hence
   `globalProjVar n n_κ → 0` exponentially as `n → ∞`.
2. Whenever `k = L - 1` satisfies logarithmic depth `2^k ≤ n^c` (i.e. `L - 1 ≤ c log₂ n`),
   the bulk ALA variance on any pure product initial state satisfies the polynomial lower bound
   `Var_bulk ≥ ((2^{2 n_κ} - 1) / (2^{2 n_κ} (2^m + 1)²)) · n^{-2 m c}`. -/
theorem global_vanishing_vs_shallow_ala_asymptotics {m nκ : ℕ} (hm : 1 ≤ m) (hnκ : 1 ≤ nκ) :
    (∀ n : ℕ, 0 < globalProjVar n nκ ∧ globalProjVar n nκ ≤ (1 / 4 : ℝ) ^ n) ∧
    Filter.Tendsto (fun n : ℕ => globalProjVar n nκ) atTop (nhds 0) ∧
    (∀ (k c n : ℕ), 1 ≤ n → (2 : ℝ) ^ k ≤ (n : ℝ) ^ c →
      (((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * ((2 : ℝ) ^ m + 1) ^ 2) *
          (1 / (n : ℝ) ^ (2 * m * c)) ≤
        alaVarFromPurity m nκ (bulkExpectedPurity ((2 : ℝ) ^ m) k (fun _ _ => 1))) := by
  have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ nκ := two_pow_ge_two hnκ
  have hbound : ∀ n : ℕ, 0 < globalProjVar n nκ ∧ globalProjVar n nκ ≤ (1 / 4 : ℝ) ^ n := by
    intro n
    unfold globalProjVar
    have hnum_pos : 0 < ((2 : ℝ) ^ nκ) ^ 2 - 1 := by nlinarith
    have hden_pos : 0 < ((2 : ℝ) ^ nκ) ^ 2 * ((2 : ℝ) ^ n + 1) ^ 2 := by positivity
    refine ⟨div_pos hnum_pos hden_pos, ?_⟩
    have h4 : ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hle1 : ((2 : ℝ) ^ nκ) ^ 2 - 1 ≤ ((2 : ℝ) ^ nκ) ^ 2 := by linarith
    have hle2 : ((2 : ℝ) ^ n) ^ 2 ≤ ((2 : ℝ) ^ n + 1) ^ 2 := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      nlinarith
    calc
      (((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * ((2 : ℝ) ^ n + 1) ^ 2)
          ≤ ((2 : ℝ) ^ nκ) ^ 2 / (((2 : ℝ) ^ nκ) ^ 2 * ((2 : ℝ) ^ n) ^ 2) := by
            rw [div_le_div_iff₀ hden_pos (by positivity)]
            have h2nsq : 0 < ((2 : ℝ) ^ nκ) ^ 2 := by positivity
            have h1 : (((2 : ℝ) ^ nκ) ^ 2 - 1) * ((2 : ℝ) ^ n) ^ 2 ≤
                ((2 : ℝ) ^ nκ) ^ 2 * ((2 : ℝ) ^ n + 1) ^ 2 := by nlinarith
            nlinarith
      _ = 1 / ((2 : ℝ) ^ n) ^ 2 := by
            have h2nsq : ((2 : ℝ) ^ nκ) ^ 2 ≠ 0 := by positivity
            field_simp [h2nsq]
      _ = (1 / 4 : ℝ) ^ n := by rw [h4, one_div_pow]
  have htend : Filter.Tendsto (fun n : ℕ => globalProjVar n nκ) atTop (nhds 0) := by
    refine squeeze_zero (fun n => le_of_lt (hbound n).1) (fun n => (hbound n).2) ?_
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨hbound, htend, ?_⟩
  intro k c n hn hlog
  have hbulk := (theorem1_bulk_product_lower_bound hm hnκ k).2
  have hpref_nn : 0 ≤ (((2 : ℝ) ^ nκ) ^ 2 - 1) / (((2 : ℝ) ^ nκ) ^ 2 * ((2 : ℝ) ^ m + 1) ^ 2) := by
    have : 0 < ((2 : ℝ) ^ nκ) ^ 2 - 1 := by nlinarith
    positivity
  have hpow : (2 : ℝ) ^ (2 * m * k) ≤ (n : ℝ) ^ (2 * m * c) := by
    calc
      (2 : ℝ) ^ (2 * m * k) = ((2 : ℝ) ^ k) ^ (2 * m) := by rw [← pow_mul, mul_comm]
      _ ≤ ((n : ℝ) ^ c) ^ (2 * m) := pow_le_pow_left₀ (by positivity) hlog (2 * m)
      _ = (n : ℝ) ^ (2 * m * c) := by rw [← pow_mul, mul_comm]
  have hinv : 1 / (n : ℝ) ^ (2 * m * c) ≤ 1 / (2 : ℝ) ^ (2 * m * k) :=
    one_div_le_one_div_of_le (by positivity) hpow
  exact le_trans (mul_le_mul_of_nonneg_left hinv hpref_nn) hbulk

end QatlibQuantumMachineLearning.Papers.AltLayProjK23
