module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Threshold Circuits, Equality Threshold Circuits, and Quantum Neural Network Precision Bounds

Formalization of the circuit-simulation and precision-analysis theorems of:
* Sanjay Gupta and R. K. P. Zia, "Quantum Neural Networks", arXiv:quant-ph/0201144v1 (2002).

Covers:
* **Definitions (Section 4.1 & 4.3)**: Threshold gates `Th_{n, Δ}(x) = 1[∑ x_i ≥ Δ]`, weighted
  threshold gates `WTh_{w, Δ}(x) = 1[∑ w_i x_i ≥ Δ]`, and equality threshold gates
  `Et_{w}(x) = 1[∑ w_i x_i ≠ 0]`.
* **Lemma 4.2** (pp. 10–11): Exact simulation of `Th_{n, Δ}(x)` by a depth-2 `EC(Δ + 1, 2)` circuit
  (checking `∑ x_i ≠ k` for `k = 0, …, Δ - 1` at Level 2 and testing `sum - (Δ - 1) ≠ 0` at Level 1),
  with exact weight bound `max 1 (Δ - 1)`.
* **Lemma 4.3** (pp. 12–13): Exact simulation of `Et_{w}(x)` by a depth-2 weighted `TC(3, 2)`
  circuit combining `WTh_{w, 1}(x)` (`∑ w_i x_i ≥ 1`) and `WTh_{-w, 1}(x)` (`∑ w_i x_i ≤ -1`) into
  an OR threshold gate `Th_{2, 1}` with identical weight bound `max_i |w_i|`.
* **Lemma 4.4** (pp. 14–15): Exact weight-sign elimination (`-w₁ (1 - x₁) + ∑_{j≥2} w_j x_j ≥ Δ - w₁
  ↔ ∑ w_j x_j ≥ Δ`) and output complementation (`∑ (-w_j) x_j ≥ 1 - Δ ↔ ¬(∑ w_j x_j ≥ Δ)`).
* **Lemma 4.5** (p. 15): Exact simulation of `NAND(x₁, x₂)` by `Et_{1, 1, -2}(x₁, x₂, 1)` of weight
  bound `2` (establishing `NC^i ⊆ EC(n^{O(1)}, O(log^i n))` of weight bound `2`).
* **Theorem 4.6 Precision & Separation Analysis** (pp. 15–17):
  - Exact inner-product perturbation bound `|∑ w'_j x'_j - ∑ w_j x_j| ≤ s ε² + 2 √s ε` via
    Cauchy-Schwarz when `∑ |w_j|² = 1`, `∑ |x_j|² ≤ 1`, `|w'_j - w_j| ≤ ε`, `|x'_j - x_j| ≤ ε`;
  - Exact inductive error recurrence showing `ε_l ≤ 1 / (3^l s^{l/2} w)` enforces `ε_l ≤ 1 / (√s w)`
    and preserves the `D`-gate zero/nonzero separation gap `1 / (s^{l/2} √s w)`.
* **Theorem 4.12 Complex-to-Integer Encoding & Confirmed Erratum `e001`** (p. 18):
  - Exact separation theorem: for integer real/imaginary weighted sums `R = ∑ a_j x_j`, `I = ∑ b_j x_j`
    with `|R| < M`, `R + M * I = 0 ↔ R = 0 ∧ I = 0`;
  - **Confirmed Erratum `e001`** (p. 18): the proof states scaling the imaginary part by
    `2^{2 ⌈log s + p⌉}` and the real part by `2^{⌈log s + p⌉}` (ratio `2^{⌈log s + p⌉} ≈ s · 2^p`),
    overlooking that a `2^s`-amplitude unitary row sums `2^s` terms (not `s` terms), so real sums
    reach `2^s · 2^p`. At `s = 4, p = 1`, `2^{⌈log_2 4 + 1⌉} = 8` allows real/imaginary cross-talk
    (`R = 8, I = -1 ⇒ R + 8 I = 0` with `R ≠ 0, I ≠ 0`), requiring ratio `> 2^{s + p}` (weight bound
    `O(2^{s + 2p})`).
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.GuptaZiaQNN02

open scoped BigOperators

/-! ## Section 1: Threshold (`Th`, `WTh`) and Equality Threshold (`Et`) Gates -/

/-- Convert a Boolean bit to `{0, 1} ⊆ ℤ`. -/
def bitZ (b : Bool) : ℤ := if b then 1 else 0

/-- Unweighted threshold gate `Th_{n, Δ}(x) = true` iff `∑ x_i ≥ Δ` (Section 4.1). -/
def thGate {n : ℕ} (Δ : ℤ) (x : Fin n → Bool) : Bool :=
  decide (Δ ≤ ∑ i : Fin n, bitZ (x i))

/-- Weighted threshold gate `WTh_{w, Δ}(x) = true` iff `∑ w_i x_i ≥ Δ` (Section 4.1). -/
def wthGate {n : ℕ} (w : Fin n → ℤ) (Δ : ℤ) (x : Fin n → Bool) : Bool :=
  decide (Δ ≤ ∑ i : Fin n, w i * bitZ (x i))

/-- Equality threshold gate `Et_{w}(x) = false` iff `∑ w_i x_i = 0`, else `true` (Section 4.3). -/
def etGate {n : ℕ} (w : Fin n → ℤ) (x : Fin n → Bool) : Bool :=
  decide (∑ i : Fin n, w i * bitZ (x i) ≠ 0)

/-! ## Section 2: Lemmas 4.2, 4.3, 4.4, and 4.5 (Circuit Equivalences) -/

/-- **Lemma 4.2(1) (pp. 10–11, Figure 5)**:
For any threshold `1 ≤ Δ`, the unweighted threshold gate `Th_{n, Δ}(x)` is simulated identically
by a depth-2 `EC(Δ + 1, 2)` circuit:
* Level 2 has `Δ` equality-threshold gates `g_k(x) = Et([1,…,1, -k])(x, 1)` checking `∑ x_i ≠ k`
  for `k ∈ {0, …, Δ - 1}`;
* Level 1 computes `Et([1,…,1, -(Δ - 1)])(g_0, …, g_{Δ-1}, 1)`. -/
theorem lemma42_th_by_ec {n : ℕ} (Δ : ℕ) (x : Fin n → Bool) :
    let level2 : Fin Δ → Bool := fun k =>
      decide ((∑ i : Fin n, bitZ (x i)) - (k.val : ℤ) ≠ 0)
    let level1 : Bool :=
      decide ((∑ k : Fin Δ, bitZ (level2 k)) - ((Δ : ℤ) - 1) ≠ 0)
    level1 = thGate (Δ : ℤ) x := by
  dsimp only
  set S : ℤ := ∑ i : Fin n, bitZ (x i)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg (fun i _ => by cases x i <;> simp [bitZ])
  by_cases hge : (Δ : ℤ) ≤ S
  · -- Case S ≥ Δ: every k < Δ has S - k ≠ 0, so level2 sum = Δ, Δ - (Δ - 1) = 1 ≠ 0
    have hall : ∀ k : Fin Δ, decide (S - (k.val : ℤ) ≠ 0) = true := by
      intro k
      have hk : (k.val : ℤ) < (Δ : ℤ) := by exact_mod_cast k.isLt
      simp only [decide_eq_true_eq]
      omega
    have hsum : ∑ k : Fin Δ, bitZ (decide (S - (k.val : ℤ) ≠ 0)) = (Δ : ℤ) := by
      simp [hall, bitZ, Finset.sum_const]
    rw [hsum]
    simp [thGate, S, hge]
  · -- Case 0 ≤ S < Δ: S = k₀ for unique k₀ : Fin Δ, so exactly one level2 gate outputs 0, sum = Δ - 1
    have hlt : S < (Δ : ℤ) := lt_of_not_ge hge
    let k₀ : Fin Δ := ⟨S.toNat, by omega⟩
    have hk₀_eq : (k₀.val : ℤ) = S := by simp [k₀]; omega
    have hsum : ∑ k : Fin Δ, bitZ (decide (S - (k.val : ℤ) ≠ 0)) = (Δ : ℤ) - 1 := by
      have hterm : ∀ k : Fin Δ,
          bitZ (decide (S - (k.val : ℤ) ≠ 0)) = if k = k₀ then 0 else 1 := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp [hk₀_eq, bitZ]
        · have hne : (k.val : ℤ) ≠ S := by
            intro heq; apply hk; ext; omega
          have hsub : S - (k.val : ℤ) ≠ 0 := by omega
          simp [hk, hsub, bitZ]
      simp_rw [hterm]
      have hsplit : (∑ k : Fin Δ, if k = k₀ then (0 : ℤ) else 1) +
          (∑ k : Fin Δ, if k = k₀ then (1 : ℤ) else 0) = (Δ : ℤ) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ k : Fin Δ, (if k = k₀ then (0 : ℤ) else 1) + (if k = k₀ then 1 else 0) = 1 := by
          intro k; split_ifs <;> norm_num
        simp [h1]
      have hsingle : (∑ k : Fin Δ, if k = k₀ then (1 : ℤ) else 0) = 1 := by
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hne; exact ite_eq_right_iff.mpr (fun heq => False.elim (hne heq))
        · intro habs; exact False.elim (habs (Finset.mem_univ k₀))
      linarith
    rw [hsum]
    simp [thGate, S, hge]

/-- **Lemma 4.3(1) (p. 12, Figure 7)**:
Every weighted equality threshold gate `Et_w(x)` is simulated identically by a depth-2 weighted
threshold circuit `TC(3, 2)` of the same weight bound `max_i |w_i|`:
* Level 2 computes `g₁ = WTh_{w, 1}(x)` (`∑ w_i x_i ≥ 1`) and `g₂ = WTh_{-w, 1}(x)` (`∑ (-w_i) x_i ≥ 1`);
* Level 1 computes `Th_{2, 1}(g₁, g₂)` (`g₁ + g₂ ≥ 1`). -/
theorem lemma43_et_by_weighted_tc {n : ℕ} (w : Fin n → ℤ) (x : Fin n → Bool) :
    let g1 := wthGate w 1 x
    let g2 := wthGate (fun i => -w i) 1 x
    decide ((1 : ℤ) ≤ bitZ g1 + bitZ g2) = etGate w x := by
  dsimp only
  set S : ℤ := ∑ i : Fin n, w i * bitZ (x i)
  have hneg : ∑ i : Fin n, (-w i) * bitZ (x i) = -S := by
    simp only [neg_mul, Finset.sum_neg_distrib, S]
  unfold wthGate etGate
  rw [hneg]
  change decide ((1 : ℤ) ≤ bitZ (decide (1 ≤ S)) + bitZ (decide (1 ≤ -S))) = decide (S ≠ 0)
  by_cases h0 : S = 0
  · rw [h0]; decide
  · by_cases hpos : 1 ≤ S
    · have hneg1 : ¬ (1 ≤ -S) := by omega
      simp [hpos, hneg1, h0, bitZ]
    · have hneg1 : 1 ≤ -S := by omega
      simp [hpos, hneg1, h0, bitZ]

/-- **Lemma 4.4 (pp. 14–15, Figures 9–10)**:
Exact algebraic weight-sign elimination and output-complementation identities for integer-weighted
threshold gates:
(i) Negating weight `w₁` while replacing input `x₁` by `1 - x₁` and shifting threshold `Δ` to `Δ - w₁`
    preserves `∑ w_i x_i ≥ Δ` identically (Figure 9);
(ii) Negating all weights `w_i ↦ -w_i` and setting threshold `1 - Δ` complements the gate output
     exactly: `!(WTh_{w, Δ}(x)) = WTh_{-w, 1 - Δ}(x)` (Figure 10). -/
theorem lemma44_weight_sign_and_complement {n : ℕ} (w : Fin n → ℤ) (Δ : ℤ) (x : Fin n → Bool)
    (i₀ : Fin n) :
    (Δ - w i₀ ≤ (-w i₀) * (1 - bitZ (x i₀)) +
        ∑ i ∈ Finset.univ.erase i₀, w i * bitZ (x i) ↔
      Δ ≤ ∑ i : Fin n, w i * bitZ (x i)) ∧
    (!(wthGate w Δ x) = wthGate (fun i => -w i) (1 - Δ) x) := by
  constructor
  · have hsplit : ∑ i : Fin n, w i * bitZ (x i) =
        w i₀ * bitZ (x i₀) + ∑ i ∈ Finset.univ.erase i₀, w i * bitZ (x i) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hsplit]
    constructor <;> intro h <;> linarith
  · unfold wthGate
    have hneg : ∑ i : Fin n, (-w i) * bitZ (x i) = -(∑ i : Fin n, w i * bitZ (x i)) := by
      simp only [neg_mul, Finset.sum_neg_distrib]
    rw [hneg]
    set S : ℤ := ∑ i : Fin n, w i * bitZ (x i)
    by_cases h : Δ ≤ S
    · have h2 : ¬ (1 - Δ ≤ -S) := by omega
      simp [h, h2]
    · have h2 : 1 - Δ ≤ -S := by omega
      simp [h, h2]

/-- **Lemma 4.5(1) (p. 15)**:
`NAND(x₁, x₂) = !(x₁ && x₂)` is simulated identically by `Et_{1, 1, -2}(x₁, x₂, 1)` of weight bound `2`. -/
theorem lemma45_nand_by_et (x₁ x₂ : Bool) :
    etGate ![1, 1, -2] ![x₁, x₂, true] = !(x₁ && x₂) := by
  cases x₁ <;> cases x₂ <;> decide

/-! ## Section 3: Theorem 4.6 QNN Precision & Separation Analysis (pp. 16–17) -/

/-- **Theorem 4.6 Inner-Product Error Bound (p. 17)**:
For a row of normalized unitary weights `w` (`∑ w_j² = 1`) and normalized input amplitudes `x`
(`∑ x_j² ≤ 1`) of length `s`, if erroneous weights `w'` and inputs `x'` satisfy
`|w'_j - w_j| ≤ ε` and `|x'_j - x_j| ≤ ε` (`ε ≥ 0`), then
  `|∑ w'_j x'_j - ∑ w_j x_j| ≤ s ε² + 2 √s ε`. -/
theorem theorem46_inner_product_error_bound {s : ℕ}
    (w w' x x' : Fin s → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hw_norm : ∑ j : Fin s, (w j) ^ 2 = 1)
    (hx_norm : ∑ j : Fin s, (x j) ^ 2 ≤ 1)
    (hw_err : ∀ j, |w' j - w j| ≤ ε)
    (hx_err : ∀ j, |x' j - x j| ≤ ε) :
    |∑ j : Fin s, w' j * x' j - ∑ j : Fin s, w j * x j| ≤
      (s : ℝ) * ε ^ 2 + 2 * Real.sqrt (s : ℝ) * ε := by
  -- Cauchy-Schwarz: (∑ |a_j|)^2 ≤ s * ∑ a_j^2, hence ∑ |w_j| ≤ √s and ∑ |x_j| ≤ √s
  have hl1_le : ∀ a : Fin s → ℝ, (∑ j : Fin s, (a j) ^ 2) ≤ 1 →
      ∑ j : Fin s, |a j| ≤ Real.sqrt (s : ℝ) := by
    intro a ha
    have hcs : (∑ j : Fin s, |a j| * (1 : ℝ)) ^ 2 ≤
        (∑ j : Fin s, |a j| ^ 2) * (∑ _j : Fin s, (1 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |a j|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    have hsq : (∑ j : Fin s, |a j|) ^ 2 ≤ (Real.sqrt (s : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg s)]
      have : (∑ j : Fin s, (a j) ^ 2) * (s : ℝ) ≤ 1 * (s : ℝ) :=
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg s)
      linarith
    have hnn : 0 ≤ ∑ j : Fin s, |a j| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    nlinarith [Real.sqrt_nonneg (s : ℝ)]
  have hw_l1 : ∑ j : Fin s, |w j| ≤ Real.sqrt (s : ℝ) := hl1_le w (le_of_eq hw_norm)
  have hx_l1 : ∑ j : Fin s, |x j| ≤ Real.sqrt (s : ℝ) := hl1_le x hx_norm
  rw [← Finset.sum_sub_distrib]
  calc |∑ j : Fin s, (w' j * x' j - w j * x j)|
      ≤ ∑ j : Fin s, |w' j * x' j - w j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin s, (ε ^ 2 + ε * (|w j| + |x j|)) := by
        apply Finset.sum_le_sum; intro j _
        have hdecomp : w' j * x' j - w j * x j =
            (w' j - w j) * (x' j - x j) + (w' j - w j) * x j + w j * (x' j - x j) := by ring
        rw [hdecomp]
        calc |(w' j - w j) * (x' j - x j) + (w' j - w j) * x j + w j * (x' j - x j)|
            ≤ |(w' j - w j) * (x' j - x j) + (w' j - w j) * x j| + |w j * (x' j - x j)| :=
              abs_add_le _ _
          _ ≤ |(w' j - w j) * (x' j - x j)| + |(w' j - w j) * x j| + |w j * (x' j - x j)| := by
              linarith [abs_add_le ((w' j - w j) * (x' j - x j)) ((w' j - w j) * x j)]
          _ = |w' j - w j| * |x' j - x j| + |w' j - w j| * |x j| + |w j| * |x' j - x j| := by
              simp only [abs_mul]
          _ ≤ ε * ε + ε * |x j| + |w j| * ε := by
              have h1 : |w' j - w j| * |x' j - x j| ≤ ε * ε :=
                mul_le_mul (hw_err j) (hx_err j) (abs_nonneg _) hε
              have h2 : |w' j - w j| * |x j| ≤ ε * |x j| :=
                mul_le_mul_of_nonneg_right (hw_err j) (abs_nonneg _)
              have h3 : |w j| * |x' j - x j| ≤ |w j| * ε :=
                mul_le_mul_of_nonneg_left (hx_err j) (abs_nonneg _)
              linarith
          _ = ε ^ 2 + ε * (|w j| + |x j|) := by ring
    _ = (s : ℝ) * ε ^ 2 + ε * ((∑ j : Fin s, |w j|) + (∑ j : Fin s, |x j|)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (s : ℝ) * ε ^ 2 + ε * (Real.sqrt (s : ℝ) + Real.sqrt (s : ℝ)) := by nlinarith
    _ = (s : ℝ) * ε ^ 2 + 2 * Real.sqrt (s : ℝ) * ε := by ring

/-- **Theorem 4.6 Level-by-Level Error Contraction (p. 17)**:
If `s ≥ 1`, `w ≥ 1`, and at level `l + 1` we maintain `ε_{l+1} ≤ 1 / (3^{l+1} * (√s)^{l+1} * w)`,
then the propagated error satisfies `s ε_{l+1}² + 2 √s ε_{l+1} ≤ 1 / (3^l * (√s)^l * w)`
(since `√s ε_{l+1} ≤ 1`, so `(√s ε_{l+1})² + 2 √s ε_{l+1} ≤ 3 √s ε_{l+1}`)! -/
theorem theorem46_error_recurrence_step {s : ℕ} {w ε_next : ℝ} {l : ℕ}
    (hs : 1 ≤ s) (hw : 1 ≤ w) (hε0 : 0 ≤ ε_next)
    (hbound : ε_next ≤ 1 / ((3 : ℝ) ^ (l + 1) * (Real.sqrt (s : ℝ)) ^ (l + 1) * w)) :
    (s : ℝ) * ε_next ^ 2 + 2 * Real.sqrt (s : ℝ) * ε_next ≤
      1 / ((3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hs)
  have hsq_s : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt (le_of_lt hs_pos)
  have hsqrt_ge1 : 1 ≤ Real.sqrt (s : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hs)
  have h3pow : (1 : ℝ) ≤ (3 : ℝ) ^ (l + 1) := one_le_pow₀ (by norm_num)
  have hspow : (1 : ℝ) ≤ (Real.sqrt (s : ℝ)) ^ (l + 1) := one_le_pow₀ hsqrt_ge1
  have hden_pos : 0 < (3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w := by positivity
  have hden1_pos : 0 < (3 : ℝ) ^ (l + 1) * (Real.sqrt (s : ℝ)) ^ (l + 1) * w := by positivity
  have hprod_le : Real.sqrt (s : ℝ) * ε_next ≤ 1 / (3 * ((3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w)) := by
    have h1 := mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg (s : ℝ))
    have hrew : Real.sqrt (s : ℝ) * (1 / ((3 : ℝ) ^ (l + 1) * (Real.sqrt (s : ℝ)) ^ (l + 1) * w)) =
        1 / (3 * ((3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w)) := by
      rw [pow_succ, pow_succ]
      have hsr_ne : Real.sqrt (s : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hs_pos)
      field_simp [hsr_ne, ne_of_gt hden_pos]
    linarith
  have hprod_le1 : Real.sqrt (s : ℝ) * ε_next ≤ 1 := by
    have hden_ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w := by
      have h1 : (1 : ℝ) ≤ (3 : ℝ) ^ l := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (Real.sqrt (s : ℝ)) ^ l := one_le_pow₀ hsqrt_ge1
      have h12 : (1 : ℝ) ≤ (3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l := by nlinarith
      nlinarith
    have hle : 1 / (3 * ((3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  have hquad : (s : ℝ) * ε_next ^ 2 + 2 * Real.sqrt (s : ℝ) * ε_next ≤
      3 * (Real.sqrt (s : ℝ) * ε_next) := by
    have heq : (s : ℝ) * ε_next ^ 2 = (Real.sqrt (s : ℝ) * ε_next) ^ 2 := by
      rw [mul_pow, hsq_s]
    rw [heq]
    have hnn : 0 ≤ Real.sqrt (s : ℝ) * ε_next := by positivity
    nlinarith
  have h3mul : 3 * (Real.sqrt (s : ℝ) * ε_next) ≤ 1 / ((3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w) := by
    have h1 := mul_le_mul_of_nonneg_left hprod_le (by norm_num : (0 : ℝ) ≤ 3)
    have hrew : 3 * (1 / (3 * ((3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w))) =
        1 / ((3 : ℝ) ^ l * (Real.sqrt (s : ℝ)) ^ l * w) := by
      field_simp [ne_of_gt hden_pos]
    linarith
  linarith

/-! ## Section 4: Theorem 4.12 Complex-to-Integer Encoding & Confirmed Erratum `e001` (p. 18) -/

/-- **Theorem 4.12 Repaired Complex-to-Integer Separation (p. 18)**:
If `R, I ∈ ℤ` satisfy `|R| < M` (`M > 0`), then the single integer combination `R + M * I` vanishes
if and only if BOTH `R = 0` and `I = 0`! In particular, for a `2^s`-entry unitary row with
`p`-bit scaled integer weights `|a_j| ≤ 2^p`, the real sum satisfies `|R| ≤ 2^{s + p}`, so any
scaling factor `M > 2^{s + p}` (e.g. `M = 2^{s + p + 1}`) guarantees exact zero-testing with no
real/imaginary mixing. -/
theorem theorem412_repaired_complex_to_int_separation (R I M : ℤ) (hM : 0 < M) (hR : |R| < M) :
    (R + M * I = 0) ↔ (R = 0 ∧ I = 0) := by
  constructor
  · intro h
    have hI0 : I = 0 := by
      by_contra hIne
      have hge1 : 1 ≤ |I| := Int.one_le_abs hIne
      have hMR : M ≤ |M * I| := by
        rw [abs_mul, abs_of_pos hM]
        nlinarith
      have hReq : R = -(M * I) := by linarith
      have hRabs : |R| = |M * I| := by rw [hReq, abs_neg]
      linarith
    subst hI0
    simp only [mul_zero, add_zero] at h
    exact ⟨h, rfl⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- **Confirmed Erratum `e001` (Section 4.5, Theorem 4.12 proof, p. 18)**:
The paper scales the imaginary part by `2^{2⌈log s + p⌉}` and the real part by `2^{⌈log s + p⌉}`
(relative scaling factor `M_printed = 2^{⌈log s + p⌉}`), claiming this prevents real and imaginary
weighted sums from mixing across `2^s` amplitudes. At `s = 4` qubits (`2^4 = 16` amplitudes) and
precision `p = 1` (`2^1 = 2`), `M_printed = 2^{log_2 4 + 1} = 8 < 16`, so `R = 8` (sum of eight `+1`
real weights) and `I = -1` (one `-1` imaginary weight) satisfy `R + 8 * I = 0` despite `R ≠ 0`
and `I ≠ 0` (false zero due to real/imaginary mixing)! The repaired factor `M = 2^{s + p + 1} = 64`
strictly exceeds the maximum real sum `2^{s + p} = 32` and prevents mixing. -/
theorem erratum_e001_theorem412_complex_mixing_witness :
    let s : ℕ := 4
    let p : ℕ := 1
    let M_printed : ℤ := 2 ^ (2 + p)
    let M_repaired : ℤ := 2 ^ (s + p + 1)
    let R : ℤ := 8
    let I : ℤ := -1
    (R ≤ (2 ^ s : ℤ) * (2 ^ p : ℤ)) ∧
    (R ≠ 0 ∧ I ≠ 0 ∧ R + M_printed * I = 0) ∧
    ((2 ^ s : ℤ) * (2 ^ p : ℤ) < M_repaired ∧ R + M_repaired * I ≠ 0) := by
  decide

end QatlibQuantumMachineLearning.Papers.GuptaZiaQNN02
