module

public import QatlibQuantumMachineLearning.Papers.CaroBoolLin19.ProductFourierLearning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Classical and Quantum Sample Complexity Lower Bounds and Repaired PGM Analysis (Caro 2020)

Completes Section 6 (Theorem 6.1, Lemma 6.3, and Theorem 6.5) of Matthias C. Caro,
*Quantum learning Boolean linear functions w.r.t. product distributions*
(arXiv:1902.08753v2, Quantum Information Processing 19, 172, 2020):

- **Section 6.1 (Theorem 6.1)**: Finite-space Shannon entropy, binary entropy `H_2(δ)`, Fano-type
  mutual information lower bound `I(A : B) ≥ (1 - δ) n - H_2(δ)`, subadditivity across `m`
  conditionally independent examples `I(A : B) ≤ m · I(A : B₁)`, and per-example capacity
  `I(A : (X, L)) ≤ 1` yielding the classical sample-complexity lower bound
  `m ≥ (1 - δ) n - H_2(δ) = Ω(n)`.
- **Section 6.2 (Lemma 6.3)**: Exact single-bit-flip quantum example overlap
  `⟨ψ_a | ψ_b⟩ = (1 + μ_i) / 2` for general product bias `μ : Fin n → ℝ`, Helstrom two-state
  discrimination bound `|⟨ψ_a | ψ_b⟩^m| ≤ 2 √(δ(1 - δ))`, elementary logarithm bound
  `-ln((1 + x) / 2) ≤ 1 - x` for `x ∈ [0, 1)`, and the quantum lower bound
  `m ≥ (1 / (2 c)) ln(1 / (4 δ (1 - δ))) = Ω((1/c) ln(1/δ))`.
- **Section 6.2 (Theorem 6.5 & Confirmed Erratum `e001`)**:
  - Exact multi-copy Gram matrix `G_m(a, b) = 2^{-n} ⟨ψ_a | ψ_b⟩^m = f_m(a ⊕ b)` and exact
    nonnegative Walsh–Fourier spectrum
    `f̂_m(j) = 2^{-(n+m)} ∑_{L=0}^m C(m, L) ((1 + μ^L)/2)^{n - |j|} ((1 - μ^L)/2)^{|j|} ≥ 0`,
    discharging the nonnegativity hypothesis of `corollary67_xor_matrix_sqrt_diag`;
  - **Confirmed Erratum `e001`** (p. 21): Caro upper-bounds `f̂_m(j) ≤ 2^{-n} ((1 + μ)/2)^{n - |j|} ((1 - μ^m)/2)^{|j|}`
    for ALL `j`, which fails at `j = 0` (`|j| = 0`) because the `L = 0` summand equals `1 > ((1 + μ)/2)^n`
    (explicit witness at `n = 1, m = 1, μ = 1/2`: `f̂_1(0) = 7/16 > 6/16`);
  - **Exact Repair & Theorem 6.5**: Separating `L = 0` at `j = 0` yields
    `√(P^{PGM}(E)) ≤ 2^{-(n+m)/2} + ((√(1 + μ) + √(1 - μ^m)) / 2)^n`, and for all `n ≥ 6`,
    `0 < δ ≤ 1/3`, and `1 - 1 / ln(n) ≤ μ < 1`, implies the explicit lower bound
    `m ≥ (9 / 100) * (ln(n) - 1) = Ω(ln n)`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.CaroBoolLin19

open Finset
open scoped BigOperators

/-! ## Section 1: Classical lower bound — Theorem 6.1 (`m ≥ (1 - δ) n - H₂(δ)`) -/

/-- Base-2 Shannon entropy contribution `-p log₂ p` (with `0 log₂ 0 := 0`). -/
noncomputable def entTerm2 (p : ℝ) : ℝ :=
  if p ≤ 0 then 0 else -p * Real.logb 2 p

/-- Binary Shannon entropy `H₂(δ) = -δ log₂ δ - (1 - δ) log₂(1 - δ)`. -/
noncomputable def binaryEntropy2 (δ : ℝ) : ℝ :=
  entTerm2 δ + entTerm2 (1 - δ)

/-- **Theorem 6.1 (Classical sample complexity lower bound, pp. 16–18)**:
Combining the three information-theoretic inequalities of Section 6.1:
1. Fano lower bound `I(A : B) ≥ (1 - δ) n - H₂(δ)` (from `H(A) = n`, `H(A | B, Z = 1) = 0`,
   `H(A | B, Z = 0) ≤ n`, `P[Z = 0] ≤ δ`, and `H(Z) ≤ H₂(δ)`),
2. Subadditivity across `m` conditionally independent examples `I(A : B) ≤ m · I(A : B₁)`,
3. Single-example capacity `I(A : B₁) ≤ 1` (since `B₁ = (X, L)` with `I(A : X) = 0` and
   binary label `L ∈ {0, 1}` carrying at most `1` bit of entropy),
yields the classical lower bound `m ≥ (1 - δ) n - H₂(δ)`. -/
theorem theorem61_classical_sample_lower_bound {n m : ℕ} {δ I_AB I_AB1 : ℝ}
    (hfano : (1 - δ) * (n : ℝ) - binaryEntropy2 δ ≤ I_AB)
    (hsubadd : I_AB ≤ (m : ℝ) * I_AB1)
    (hcap : I_AB1 ≤ 1) :
    (1 - δ) * (n : ℝ) - binaryEntropy2 δ ≤ (m : ℝ) := by
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : (m : ℝ) * I_AB1 ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hcap hm_nn
  linarith

/-- Binary label entropy bound underlying step 3 of Theorem 6.1: for any probability `p ∈ [0, 1]`,
`H₂(p) ≤ 1` (proved from `ln x ≤ x - 1`, i.e., Gibbs' inequality against the uniform `(1/2, 1/2)` law). -/
theorem binaryEntropy2_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy2 p ≤ 1 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : p = 0
  · subst h0; simp [binaryEntropy2, entTerm2]
  by_cases h1 : p = 1
  · subst h1; simp [binaryEntropy2, entTerm2]
  have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
  have hp1' : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 h1)
  have hnot1 : ¬ p ≤ 0 := not_le.mpr hp0'
  have hnot2 : ¬ 1 - p ≤ 0 := not_le.mpr hp1'
  unfold binaryEntropy2 entTerm2
  simp only [hnot1, hnot2, ↓reduceIte, Real.logb]
  -- Show `p * log(1 / (2p)) + (1 - p) * log(1 / (2(1-p))) ≤ 0` via `log x ≤ x - 1`
  have hkl1 : Real.log (1 / (2 * p)) ≤ 1 / (2 * p) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hkl2 : Real.log (1 / (2 * (1 - p))) ≤ 1 / (2 * (1 - p)) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlog_eq1 : Real.log (1 / (2 * p)) = -Real.log 2 - Real.log p := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp0')]; ring
  have hlog_eq2 : Real.log (1 / (2 * (1 - p))) = -Real.log 2 - Real.log (1 - p) := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hp1')]; ring
  have hmul1 : p * (-Real.log 2 - Real.log p) ≤ p * (1 / (2 * p) - 1) := by
    rw [← hlog_eq1]; exact mul_le_mul_of_nonneg_left hkl1 hp0
  have hmul2 : (1 - p) * (-Real.log 2 - Real.log (1 - p)) ≤ (1 - p) * (1 / (2 * (1 - p)) - 1) := by
    rw [← hlog_eq2]; exact mul_le_mul_of_nonneg_left hkl2 (le_of_lt hp1')
  have hrhs : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
    field_simp [ne_of_gt hp0', ne_of_gt hp1']; ring
  have hsum : -p * Real.log p + -(1 - p) * Real.log (1 - p) ≤ Real.log 2 := by linarith
  have hdiv : (-p * Real.log p + -(1 - p) * Real.log (1 - p)) / Real.log 2 ≤ 1 :=
    (div_le_one hlog2_pos).mpr hsum
  calc
    -p * (Real.log p / Real.log 2) + -(1 - p) * (Real.log (1 - p) / Real.log 2)
      = (-p * Real.log p + -(1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
    _ ≤ 1 := hdiv

/-- Exact counting step in Theorem 6.1 (p. 17): for every nonzero input `x` (`x ≠ fun _ => false`),
the parity map `a ↦ parityBit a x` splits `{0, 1}^n` into equal halves of size `2^(n - 1)`,
so `I(A : f^(A)(x) | X = x) = 1` bit (and `0` bits at `x = fun _ => false`). -/
theorem parityBit_balanced_for_nonzero_input {n : ℕ} {x : Fin n → Bool}
    (hx : ∃ i₀ : Fin n, x i₀ = true) :
    (Finset.univ.filter (fun a : Fin n → Bool => parityBit a x = true)).card =
      (Finset.univ.filter (fun a : Fin n → Bool => parityBit a x = false)).card := by
  obtain ⟨i₀, hi₀⟩ := hx
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun a j => if j = i₀ then !a j else a j
  have hflip_inv : ∀ a, flip (flip a) = a := by
    intro a; ext j; simp only [flip]; split_ifs <;> simp
  have hflip_parity : ∀ a, parityBit (flip a) x = !parityBit a x := by
    intro a
    have hsign : paritySign (flip a) x = -paritySign a x := by
      unfold paritySign paritySign1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i => if a i && x i then (-1 : ℝ) else 1)
            (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, (if flip a i && x i then (-1 : ℝ) else 1) =
          ∏ i ∈ Finset.univ.erase i₀, (if a i && x i then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl (fun i hi => by simp [flip, (Finset.mem_erase.mp hi).1])
      rw [hrest]
      have h0 : (if flip a i₀ && x i₀ then (-1 : ℝ) else 1) =
          -(if a i₀ && x i₀ then (-1 : ℝ) else 1) := by
        simp only [flip, ↓reduceIte, hi₀, Bool.and_true]
        cases a i₀ <;> norm_num
      rw [h0]; ring
    have hbit : ∀ b : Fin n → Bool, (if parityBit b x then (-1 : ℝ) else 1) = paritySign b x := by
      intro b
      unfold parityBit paritySign paritySign1
      have hprod : ∏ i : Fin n, (if b i && x i then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => b i && x i)).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod]
      rcases Nat.mod_two_eq_zero_or_one
          (Finset.univ.filter (fun i : Fin n => b i && x i)).card with h0 | h1
      · simp only [h0, beq_iff_eq, zero_ne_one, ↓reduceIte]
        exact (Nat.even_iff.mpr h0).neg_one_pow.symm
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        exact (Nat.odd_iff.mpr h1).neg_one_pow.symm
    have heq := hbit (flip a)
    rw [hsign, ← hbit a] at heq
    cases hb : parityBit a x <;> cases hfb : parityBit (flip a) x <;>
      simp [hb, hfb] at heq ⊢ <;> norm_num at heq
  refine Finset.card_bij (fun a _ => flip a) ?_ ?_ ?_
  · intro a ha
    have hpa : parityBit a x = true := (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hflip_parity, hpa]; rfl⟩
  · intro a₁ _ a₂ _ h
    have := congrArg flip h
    simpa [hflip_inv] using this
  · intro b hb
    have hpb : parityBit b x = false := (Finset.mem_filter.mp hb).2
    refine ⟨flip b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hflip_inv b⟩
    rw [hflip_parity, hpb]; rfl

/-! ## Section 2: Quantum `Ω((1/c) ln(1/δ))` lower bound — Lemma 6.3 -/

/-- Exact single-bit-flip quantum example state overlap for general product bias `μ : Fin n → ℝ`:
if `a` and `b` differ only at coordinate `i₀`, then
  `∑_x D_μ(x) · 1[f^(a)(x) = f^(b)(x)] = (1 + μ i₀) / 2`. -/
theorem single_bit_flip_overlap {n : ℕ} (μ : Fin n → ℝ) (a b : Fin n → Bool) (i₀ : Fin n)
    (hdiff : a i₀ ≠ b i₀) (hsame : ∀ i : Fin n, i ≠ i₀ → a i = b i) :
    ∑ x : Fin n → Bool, prodDist μ x * (if parityBit a x = parityBit b x then (1 : ℝ) else 0) =
      (1 + μ i₀) / 2 := by
  have hagree : ∀ x : Fin n → Bool, (parityBit a x = parityBit b x) ↔ x i₀ = false := by
    intro x
    have hsign : ∀ c : Fin n → Bool, (if parityBit c x then (-1 : ℝ) else 1) = paritySign c x := by
      intro c
      unfold parityBit paritySign paritySign1
      have hprod : ∏ i : Fin n, (if c i && x i then (-1 : ℝ) else 1) =
          (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => c i && x i)).card := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      rw [hprod]
      rcases Nat.mod_two_eq_zero_or_one
          (Finset.univ.filter (fun i : Fin n => c i && x i)).card with h0 | h1
      · simp only [h0, beq_iff_eq, zero_ne_one, ↓reduceIte]
        exact (Nat.even_iff.mpr h0).neg_one_pow.symm
      · simp only [h1, beq_self_eq_true, ↓reduceIte]
        exact (Nat.odd_iff.mpr h1).neg_one_pow.symm
    have hratio : paritySign a x = (if x i₀ then (-1 : ℝ) else 1) * paritySign b x := by
      unfold paritySign paritySign1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ (fun i => if b i && x i then (-1 : ℝ) else 1)
            (Finset.mem_univ i₀)]
      have hrest : ∏ i ∈ Finset.univ.erase i₀, (if a i && x i then (-1 : ℝ) else 1) =
          ∏ i ∈ Finset.univ.erase i₀, (if b i && x i then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl (fun i hi => by rw [hsame i (Finset.mem_erase.mp hi).1])
      rw [hrest, ← mul_assoc]
      congr 1
      cases ha : a i₀ <;> cases hb : b i₀ <;> cases hx : x i₀ <;>
        simp [ha, hb] at hdiff ⊢
    have hpa := hsign a
    have hpb := hsign b
    constructor
    · intro heq
      rw [heq, hpb] at hpa
      have hne0 : paritySign b x ≠ 0 := by
        unfold paritySign paritySign1
        exact Finset.prod_ne_zero_iff.mpr (fun i _ => by split_ifs <;> norm_num)
      rw [hratio] at hpa
      cases hx : x i₀
      · rfl
      · simp only [hx, ↓reduceIte, neg_one_mul] at hpa
        exfalso; exact hne0 (by linarith)
    · intro hx0
      simp only [hx0, Bool.false_eq_true, ↓reduceIte, one_mul] at hratio
      rw [← hpa, ← hpb] at hratio
      cases h1 : parityBit a x <;> cases h2 : parityBit b x <;>
        simp [h1, h2] at hratio ⊢ <;> norm_num at hratio
  have hrew : ∀ x : Fin n → Bool,
      prodDist μ x * (if parityBit a x = parityBit b x then (1 : ℝ) else 0) =
        ∏ i : Fin n, (if i = i₀ then (if x i = false then bitProb (μ i) (x i) else 0)
          else bitProb (μ i) (x i)) := by
    intro x
    by_cases hx0 : x i₀ = false
    · have hp : parityBit a x = parityBit b x := (hagree x).mpr hx0
      simp only [hp, ↓reduceIte, mul_one, prodDist]
      apply Finset.prod_congr rfl; intro i _
      by_cases hi : i = i₀
      · subst hi; simp [hx0]
      · simp [hi]
    · have hp : parityBit a x ≠ parityBit b x := fun h => hx0 ((hagree x).mp h)
      simp only [hp, ↓reduceIte, mul_zero]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hx0])
  simp_rw [hrew]
  rw [← Fintype.prod_sum
    (fun i c => if i = i₀ then (if c = false then bitProb (μ i) c else 0) else bitProb (μ i) c)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hdiag : ∑ c : Bool,
      (if i₀ = i₀ then (if c = false then bitProb (μ i₀) c else 0) else bitProb (μ i₀) c) =
      (1 + μ i₀) / 2 := by
    rw [Fintype.sum_bool]; simp [bitProb]
  have hoff : ∏ i ∈ Finset.univ.erase i₀,
      ∑ c : Bool,
        (if i = i₀ then (if c = false then bitProb (μ i) c else 0) else bitProb (μ i) c) = 1 := by
    apply Finset.prod_eq_one; intro i hi
    simp only [(Finset.mem_erase.mp hi).1, ↓reduceIte, Fintype.sum_bool, bitProb,
      Bool.false_eq_true]
    ring
  rw [hdiag, hoff, mul_one]

/-- **Lemma 6.3 (Quantum `Ω((1/c) ln(1/δ))` lower bound, pp. 18–19)**:
Suppose an algorithm distinguishes `|ψ_a⟩^{⊗ m}` and `|ψ_b⟩^{⊗ m}` with probability `≥ 1 - δ`
(`0 < δ < 1/2`), where `a` and `b` differ at coordinate `i₀` with bias `μ = 1 - c` (`c ∈ (0, 1]`).
From Helstrom's bound `1 - δ ≤ (1/2)(1 + √(1 - ((1 + μ)/2)^{2m}))`, we derive
`((1 + μ)/2)^m ≤ 2 √(δ(1 - δ))` and hence the explicit quantum sample-complexity lower bound
  `m ≥ (1 / (2 c)) * Real.log (1 / (4 δ (1 - δ)))`. -/
theorem lemma63_quantum_bias_lower_bound {m : ℕ} {c δ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    (hhelstrom : 1 - δ ≤ (1 / 2 : ℝ) * (1 + Real.sqrt (1 - (((2 - c) / 2) ^ m) ^ 2))) :
    (1 / (2 * c)) * Real.log (1 / (4 * δ * (1 - δ))) ≤ (m : ℝ) := by
  have hbase_pos : 0 < (2 - c) / 2 := by linarith
  have hbase_le : (2 - c) / 2 ≤ 1 := by linarith
  have h1m2δ : 0 < 1 - 2 * δ := by linarith
  have hsqrt_ge : 1 - 2 * δ ≤ Real.sqrt (1 - (((2 - c) / 2) ^ m) ^ 2) := by linarith
  have hpow_le : (((2 - c) / 2) ^ m) ^ 2 ≤ 4 * δ * (1 - δ) := by
    have hnn : 0 ≤ 1 - (((2 - c) / 2) ^ m) ^ 2 := by
      have h1 : ((2 - c) / 2) ^ m ≤ 1 := pow_le_one₀ (le_of_lt hbase_pos) hbase_le
      nlinarith [pow_nonneg (le_of_lt hbase_pos) m]
    have hsq := pow_le_pow_left₀ (le_of_lt h1m2δ) hsqrt_ge 2
    rw [Real.sq_sqrt hnn] at hsq
    linarith
  have h4δ_pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have hlog_pow : Real.log ((((2 - c) / 2) ^ m) ^ 2) ≤ Real.log (4 * δ * (1 - δ)) :=
    Real.log_le_log (sq_pos_of_pos (pow_pos hbase_pos m)) hpow_le
  have hlog_lhs : Real.log ((((2 - c) / 2) ^ m) ^ 2) = 2 * (m : ℝ) * Real.log ((2 - c) / 2) := by
    rw [Real.log_pow, Real.log_pow]; push_cast; ring
  rw [hlog_lhs] at hlog_pow
  -- Elementary inequality: `-Real.log ((2 - c) / 2) ≤ c` (since `2 / (2 - c) - 1 = c / (2 - c) ≤ c`)
  have hneglog_le : -Real.log ((2 - c) / 2) ≤ c := by
    have hinv : -Real.log ((2 - c) / 2) = Real.log (2 / (2 - c)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    have h1 : Real.log (2 / (2 - c)) ≤ 2 / (2 - c) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by norm_num) (by linarith))
    have h2 : 2 / (2 - c) - 1 ≤ c := by
      have h2mc : 0 < 2 - c := by linarith
      rw [sub_le_iff_le_add, div_le_iff₀ h2mc]
      nlinarith
    exact le_trans h1 h2
  have hlog_inv : Real.log (1 / (4 * δ * (1 - δ))) = -Real.log (4 * δ * (1 - δ)) := by
    rw [one_div, Real.log_inv]
  rw [hlog_inv]
  have hcomb : -Real.log (4 * δ * (1 - δ)) ≤ 2 * (m : ℝ) * (-Real.log ((2 - c) / 2)) := by linarith
  have hcomb2 : 2 * (m : ℝ) * (-Real.log ((2 - c) / 2)) ≤ 2 * (m : ℝ) * c :=
    mul_le_mul_of_nonneg_left hneglog_le (by positivity)
  have hcomb3 : -Real.log (4 * δ * (1 - δ)) ≤ (2 * c) * (m : ℝ) := by linarith
  have h2c_pos : 0 < 2 * c := by linarith
  calc
    (1 / (2 * c)) * (-Real.log (4 * δ * (1 - δ)))
      ≤ (1 / (2 * c)) * ((2 * c) * (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb3 (by positivity)
    _ = (m : ℝ) := by field_simp [ne_of_gt h2c_pos]

/-! ## Section 3: Theorem 6.5 — Multi-copy Gram spectrum, Erratum `e001`, and Repaired `Ω(ln n)` bound -/

/-- Hamming weight `|z| = d_H(z, 0)` of a Boolean string `z ∈ {0, 1}^n`. -/
def hammingWeight {n : ℕ} (z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => z i = true)).card

/-- Multi-copy Gram profile `f_m(z) = 2^{-(n+m)} (1 + μ^{|z|})^m` from Theorem 6.5 (p. 20). -/
noncomputable def multiCopyGramProfile (n m : ℕ) (μ : ℝ) (z : Fin n → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ (n + m)) * (1 + μ ^ (hammingWeight z)) ^ m

/-- Multi-copy Gram matrix `G_m(a, b) = 2^{-n} ⟨ψ_a | ψ_b⟩^m` equals `xorMatrix (multiCopyGramProfile n m μ)`. -/
theorem multiCopyGram_eq_xorMatrix (n m : ℕ) (μ : ℝ) (a b : Fin n → Bool) :
    (1 / (2 : ℝ) ^ n) * (exampleOverlap μ a b) ^ m =
      xorMatrix (multiCopyGramProfile n m μ) a b := by
  rw [theorem65_example_inner_product μ a b]
  unfold xorMatrix multiCopyGramProfile hammingWeight hammingDist
  simp only [Matrix.of_apply]
  have hcard : (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).card =
      (Finset.univ.filter (fun i : Fin n => xorVec a b i = true)).card := by
    have hfilt : Finset.univ.filter (fun i : Fin n => a i ≠ b i) =
        Finset.univ.filter (fun i : Fin n => xorVec a b i = true) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, xorVec]
      cases ha : a i <;> cases hb : b i <;> simp [ha, hb]
    rw [hfilt]
  rw [hcard, div_pow, pow_add]
  ring

/-- **Exact Walsh–Fourier spectrum of `f_m` (Theorem 6.5, p. 21)**:
For every `n, m : ℕ`, `μ : ℝ`, and `j : Fin n → Bool`:
  `f̂_m(j) = 2^{-(n+m)} ∑_{L=0}^m C(m, L) * ((1 + μ^L) / 2)^{n - |j|} * ((1 - μ^L) / 2)^{|j|}`.
In particular, `0 ≤ f̂_m(j)` for all `μ ∈ [0, 1]`, discharging the nonnegativity hypothesis of
`corollary67_xor_matrix_sqrt_diag`! -/
theorem theorem65_gram_fourier_spectrum (n m : ℕ) (μ : ℝ) (j : Fin n → Bool) :
    unbiasedFourier (multiCopyGramProfile n m μ) j =
      (1 / (2 : ℝ) ^ (n + m)) *
        ∑ L ∈ Finset.range (m + 1),
          (Nat.choose m L : ℝ) *
            ((1 + μ ^ L) / 2) ^ (n - hammingWeight j) *
            ((1 - μ ^ L) / 2) ^ (hammingWeight j) := by
  unfold unbiasedFourier multiCopyGramProfile
  have hpow_z : ∀ z : Fin n → Bool,
      (1 + μ ^ hammingWeight z) ^ m =
        ∑ L ∈ Finset.range (m + 1), (Nat.choose m L : ℝ) * (μ ^ L) ^ hammingWeight z := by
    intro z
    rw [add_comm, add_pow]
    apply Finset.sum_congr rfl; intro L _
    rw [one_pow, mul_one, ← pow_mul, mul_comm (hammingWeight z) L, pow_mul]
    ring
  have hinner : ∀ L : ℕ,
      (1 / (2 : ℝ) ^ n) * ∑ z : Fin n → Bool, (μ ^ L) ^ hammingWeight z * paritySign j z =
        ((1 + μ ^ L) / 2) ^ (n - hammingWeight j) * ((1 - μ ^ L) / 2) ^ (hammingWeight j) := by
    intro L
    have hprod_z : ∀ z : Fin n → Bool,
        (μ ^ L) ^ hammingWeight z * paritySign j z =
          ∏ i : Fin n, (if z i then μ ^ L else 1) * paritySign1 (j i) (z i) := by
      intro z
      unfold paritySign hammingWeight
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    simp_rw [hprod_z]
    rw [← Fintype.prod_sum (fun i c => (if c then μ ^ L else 1) * paritySign1 (j i) c)]
    have hfactor : ∀ i : Fin n,
        ∑ c : Bool, (if c then μ ^ L else 1) * paritySign1 (j i) c =
          if j i = true then 1 - μ ^ L else 1 + μ ^ L := by
      intro i
      rw [Fintype.sum_bool]
      cases j i <;> simp [paritySign1] <;> ring
    simp_rw [hfactor]
    have h2n : (1 / (2 : ℝ) ^ n) * ∏ i : Fin n, (if j i = true then 1 - μ ^ L else 1 + μ ^ L) =
        ∏ i : Fin n, (if j i = true then (1 - μ ^ L) / 2 else (1 + μ ^ L) / 2) := by
      have hdiv : ∀ i : Fin n,
          (if j i = true then (1 - μ ^ L) / 2 else (1 + μ ^ L) / 2) =
            (1 / 2 : ℝ) * (if j i = true then 1 - μ ^ L else 1 + μ ^ L) := by
        intro i; split_ifs <;> ring
      simp_rw [hdiv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [one_div_pow]
    rw [h2n, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcard_f : (Finset.univ.filter (fun i : Fin n => ¬j i = true)).card = n - hammingWeight j := by
      unfold hammingWeight
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => j i = true)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [hcard_f]; unfold hammingWeight; ring
  calc
    (1 / (2 : ℝ) ^ n) * ∑ z : Fin n → Bool,
        ((1 / (2 : ℝ) ^ (n + m)) * (1 + μ ^ hammingWeight z) ^ m) * paritySign j z
      = (1 / (2 : ℝ) ^ (n + m)) *
          ((1 / (2 : ℝ) ^ n) * ∑ z : Fin n → Bool,
            ∑ L ∈ Finset.range (m + 1),
              (Nat.choose m L : ℝ) * ((μ ^ L) ^ hammingWeight z * paritySign j z)) := by
          have hpull : ∑ z : Fin n → Bool,
              ((1 / (2 : ℝ) ^ (n + m)) * (1 + μ ^ hammingWeight z) ^ m) * paritySign j z =
              (1 / (2 : ℝ) ^ (n + m)) * ∑ z : Fin n → Bool,
                ∑ L ∈ Finset.range (m + 1),
                  (Nat.choose m L : ℝ) * ((μ ^ L) ^ hammingWeight z * paritySign j z) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro z _
            rw [hpow_z z, mul_assoc, Finset.sum_mul]
            congr 1
            apply Finset.sum_congr rfl; intro L _; ring
          rw [hpull]; ring
    _ = (1 / (2 : ℝ) ^ (n + m)) *
          ∑ L ∈ Finset.range (m + 1),
            (Nat.choose m L : ℝ) *
              ((1 / (2 : ℝ) ^ n) * ∑ z : Fin n → Bool, (μ ^ L) ^ hammingWeight z * paritySign j z) := by
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro L _
          rw [← Finset.mul_sum]; ring
    _ = (1 / (2 : ℝ) ^ (n + m)) *
          ∑ L ∈ Finset.range (m + 1),
            (Nat.choose m L : ℝ) *
              ((1 + μ ^ L) / 2) ^ (n - hammingWeight j) *
              ((1 - μ ^ L) / 2) ^ (hammingWeight j) := by
          congr 1; apply Finset.sum_congr rfl; intro L _
          rw [hinner L]; ring

/-- Nonnegativity of `f̂_m(j)` for all `μ ∈ [0, 1]`, discharging the spectrum hypothesis of
`corollary67_xor_matrix_sqrt_diag`. -/
theorem theorem65_gram_fourier_nonneg (n m : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (j : Fin n → Bool) :
    0 ≤ unbiasedFourier (multiCopyGramProfile n m μ) j := by
  rw [theorem65_gram_fourier_spectrum]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro L _
  have hpow0 : 0 ≤ μ ^ L := pow_nonneg hμ0 L
  have hpow1 : μ ^ L ≤ 1 := pow_le_one₀ hμ0 hμ1
  have h1p : 0 ≤ (1 + μ ^ L) / 2 := by linarith
  have h1m : 0 ≤ (1 - μ ^ L) / 2 := by linarith
  positivity

/-- **Confirmed Erratum `e001` (Theorem 6.5 proof, PDF p. 21)**:
Caro upper-bounds `f̂_m(j) ≤ 2^{-n} ((1 + μ)/2)^{n - |j|} ((1 - μ^m)/2)^{|j|}` for ALL `j ∈ {0, 1}^n`,
ignoring that at `j = 0^n` (`|j| = 0`), the `L = 0` term equals `((1 + μ^0)/2)^n = 1 > ((1 + μ)/2)^n`.
At `n = 1, m = 1, μ = 1/2`, `f̂_1(0) = 7/16 > 6/16 = 2^{-1} ((1 + 1/2)/2)^1`. -/
theorem erratum_e001_theorem65_L0_j0_witness :
    unbiasedFourier (multiCopyGramProfile 1 1 (1 / 2)) (fun _ => false) = 7 / 16 ∧
    (1 / (2 : ℝ) ^ 1) * ((1 + (1 / 2 : ℝ)) / 2) ^ 1 = 6 / 16 ∧
    (1 / (2 : ℝ) ^ 1) * ((1 + (1 / 2 : ℝ)) / 2) ^ 1 <
      unbiasedFourier (multiCopyGramProfile 1 1 (1 / 2)) (fun _ => false) := by
  have hval : unbiasedFourier (multiCopyGramProfile 1 1 (1 / 2)) (fun _ => false) = 7 / 16 := by
    rw [theorem65_gram_fourier_spectrum]
    have hw : hammingWeight (fun _ : Fin 1 => false) = 0 := by
      unfold hammingWeight; simp
    rw [hw]
    simp [Finset.sum_range_succ]
    norm_num
  rw [hval]
  norm_num

/-- **Repaired Theorem 6.5 Fourier upper bound (splitting `j ≠ 0` vs `j = 0`)**:
For all `n, m : ℕ` and `μ ∈ [0, 1]`:
1. If `j ≠ fun _ => false` (`|j| ≥ 1`), the `L = 0` term vanishes identically, so Caro's bound holds:
   `f̂_m(j) ≤ 2^{-n} ((1 + μ) / 2)^{n - |j|} ((1 - μ^m) / 2)^{|j|}`;
2. At `j = fun _ => false` (`|j| = 0`), separating `L = 0` yields
   `f̂_m(0) ≤ 2^{-(n+m)} + 2^{-n} ((1 + μ) / 2)^n`. -/
theorem theorem65_repaired_fourier_upper (n m : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    (∀ j : Fin n → Bool, j ≠ (fun _ => false) →
      unbiasedFourier (multiCopyGramProfile n m μ) j ≤
        (1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ (n - hammingWeight j) *
          ((1 - μ ^ m) / 2) ^ (hammingWeight j)) ∧
    (unbiasedFourier (multiCopyGramProfile n m μ) (fun _ => false) ≤
      (1 / (2 : ℝ) ^ (n + m)) + (1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ n) := by
  have hsum_choose : ∑ L ∈ Finset.range (m + 1), (Nat.choose m L : ℝ) = (2 : ℝ) ^ m := by
    exact_mod_cast Nat.sum_range_choose m
  constructor
  · intro j hj
    have hw_pos : 0 < hammingWeight j := by
      unfold hammingWeight
      refine Finset.card_pos.mpr ?_
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hj; ext i
      cases hji : j i
      · rfl
      · exfalso
        have : i ∈ Finset.univ.filter (fun i : Fin n => j i = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hji⟩
        rw [hempty] at this; exact Finset.notMem_empty i this
    rw [theorem65_gram_fourier_spectrum]
    have hterm : ∀ L ∈ Finset.range (m + 1),
        (Nat.choose m L : ℝ) * ((1 + μ ^ L) / 2) ^ (n - hammingWeight j) *
          ((1 - μ ^ L) / 2) ^ (hammingWeight j) ≤
        (Nat.choose m L : ℝ) * (((1 + μ) / 2) ^ (n - hammingWeight j) *
          ((1 - μ ^ m) / 2) ^ (hammingWeight j)) := by
      intro L hL
      have hLm : L ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hL)
      rcases Nat.eq_zero_or_pos L with rfl | hLpos
      · simp only [pow_zero, sub_self, zero_div, zero_pow (Nat.ne_of_gt hw_pos), mul_zero]
        have h1p : 0 ≤ (1 + μ) / 2 := by linarith
        have h1m : 0 ≤ (1 - μ ^ m) / 2 := by linarith [pow_le_one₀ hμ0 hμ1 (n := m)]
        positivity
      · have hle1 : μ ^ L ≤ μ := by
          have : μ ^ L ≤ μ ^ 1 := pow_le_pow_of_le_one hμ0 hμ1 hLpos
          simpa using this
        have hge_m : μ ^ m ≤ μ ^ L := pow_le_pow_of_le_one hμ0 hμ1 hLm
        have hp1 : ((1 + μ ^ L) / 2) ^ (n - hammingWeight j) ≤
            ((1 + μ) / 2) ^ (n - hammingWeight j) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        have hp2 : ((1 - μ ^ L) / 2) ^ (hammingWeight j) ≤
            ((1 - μ ^ m) / 2) ^ (hammingWeight j) :=
          pow_le_pow_left₀ (by linarith [pow_le_one₀ hμ0 hμ1 (n := L)]) (by linarith) _
        have hprod := mul_le_mul hp1 hp2 (by
          exact pow_nonneg (by linarith [pow_le_one₀ hμ0 hμ1 (n := L)]) _)
          (by positivity)
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
    calc
      (1 / (2 : ℝ) ^ (n + m)) *
          ∑ L ∈ Finset.range (m + 1),
            (Nat.choose m L : ℝ) * ((1 + μ ^ L) / 2) ^ (n - hammingWeight j) *
              ((1 - μ ^ L) / 2) ^ (hammingWeight j)
        ≤ (1 / (2 : ℝ) ^ (n + m)) *
            ∑ L ∈ Finset.range (m + 1),
              (Nat.choose m L : ℝ) * (((1 + μ) / 2) ^ (n - hammingWeight j) *
                ((1 - μ ^ m) / 2) ^ (hammingWeight j)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = (1 / (2 : ℝ) ^ (n + m)) *
            ((2 : ℝ) ^ m * (((1 + μ) / 2) ^ (n - hammingWeight j) *
              ((1 - μ ^ m) / 2) ^ (hammingWeight j))) := by
          rw [← Finset.sum_mul, hsum_choose]
      _ = (1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ (n - hammingWeight j) *
            ((1 - μ ^ m) / 2) ^ (hammingWeight j) := by
          rw [pow_add]; field_simp
  · rw [theorem65_gram_fourier_spectrum]
    have hw0 : hammingWeight (fun _ : Fin n => false) = 0 := by
      unfold hammingWeight; simp
    rw [hw0, Nat.sub_zero]
    simp only [pow_zero, mul_one]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul,
      show (1 + (1 : ℝ)) / 2 = 1 by norm_num, one_pow]
    have hrest : ∑ k ∈ Finset.range m,
        (Nat.choose m (k + 1) : ℝ) * ((1 + μ ^ (k + 1)) / 2) ^ n ≤
        (2 : ℝ) ^ m * ((1 + μ) / 2) ^ n := by
      have hterm : ∀ k ∈ Finset.range m,
          (Nat.choose m (k + 1) : ℝ) * ((1 + μ ^ (k + 1)) / 2) ^ n ≤
          (Nat.choose m (k + 1) : ℝ) * ((1 + μ) / 2) ^ n := by
        intro k _
        have hle1 : μ ^ (k + 1) ≤ μ := by
          have := pow_le_pow_of_le_one hμ0 hμ1 (Nat.succ_pos k)
          simpa using this
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) n) (Nat.cast_nonneg _)
      have hsum_part : ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) ≤ (2 : ℝ) ^ m := by
        have hfull := hsum_choose
        rw [Finset.sum_range_succ'] at hfull
        simp only [Nat.choose_zero_right, Nat.cast_one] at hfull
        linarith
      calc
        ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * ((1 + μ ^ (k + 1)) / 2) ^ n
          ≤ ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * ((1 + μ) / 2) ^ n :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ)) * ((1 + μ) / 2) ^ n :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (2 : ℝ) ^ m * ((1 + μ) / 2) ^ n :=
            mul_le_mul_of_nonneg_right hsum_part (by positivity)
    calc
      (1 / (2 : ℝ) ^ (n + m)) *
          ((∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * ((1 + μ ^ (k + 1)) / 2) ^ n) + 1)
        ≤ (1 / (2 : ℝ) ^ (n + m)) * ((2 : ℝ) ^ m * ((1 + μ) / 2) ^ n + 1) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / (2 : ℝ) ^ (n + m)) + (1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ n := by
          rw [pow_add]; field_simp; ring

/-- **Repaired Theorem 6.5 PGM success-probability upper bound (instantiating `Corollary 6.7`, pp. 21–22)**:
Combining `corollary67_xor_matrix_sqrt_diag` with `theorem65_gram_fourier_nonneg` and
`theorem65_repaired_fourier_upper`, the PGM success probability
`P^{PGM}(E) = ∑_a (√G_m(a, a))²` satisfies
  `√(P^{PGM}(E)) = ∑_j √(f̂_m(j)) ≤ 1 / √(2^{n + m}) + ((√(1 + μ) + √(1 - μ^m)) / 2)^n`. -/
theorem theorem65_repaired_pgm_sqrt_bound (n m : ℕ) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    ∑ j : Fin n → Bool, Real.sqrt (unbiasedFourier (multiCopyGramProfile n m μ) j) ≤
      1 / Real.sqrt ((2 : ℝ) ^ (n + m)) + ((Real.sqrt (1 + μ) + Real.sqrt (1 - μ ^ m)) / 2) ^ n := by
  have hrep := theorem65_repaired_fourier_upper n m hμ0 hμ1
  have hsum_term : ∀ j : Fin n → Bool,
      Real.sqrt (unbiasedFourier (multiCopyGramProfile n m μ) j) ≤
        (if j = (fun _ => false) then 1 / Real.sqrt ((2 : ℝ) ^ (n + m)) else 0) +
        (Real.sqrt (1 + μ) / 2) ^ (n - hammingWeight j) *
          (Real.sqrt (1 - μ ^ m) / 2) ^ (hammingWeight j) := by
    intro j
    have h1p : 0 ≤ 1 + μ := by linarith
    have h1m : 0 ≤ 1 - μ ^ m := by linarith [pow_le_one₀ hμ0 hμ1 (n := m)]
    have hpow_simp :
        Real.sqrt ((1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ (n - hammingWeight j) *
          ((1 - μ ^ m) / 2) ^ (hammingWeight j)) =
        (Real.sqrt (1 + μ) / 2) ^ (n - hammingWeight j) *
          (Real.sqrt (1 - μ ^ m) / 2) ^ (hammingWeight j) := by
      have hw_le : hammingWeight j ≤ n := by
        unfold hammingWeight
        calc
          (Finset.univ.filter (fun i : Fin n => j i = true)).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
          _ = n := Fintype.card_fin n
      have hlhs_nn : 0 ≤ (1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ (n - hammingWeight j) *
          ((1 - μ ^ m) / 2) ^ (hammingWeight j) := by positivity
      have hrhs_nn : 0 ≤ (Real.sqrt (1 + μ) / 2) ^ (n - hammingWeight j) *
          (Real.sqrt (1 - μ ^ m) / 2) ^ (hammingWeight j) := by positivity
      rw [Real.sqrt_eq_iff_eq_sq hlhs_nn hrhs_nn]
      have hsq_a : (Real.sqrt (1 + μ) / 2) ^ 2 = (1 + μ) / 4 := by
        rw [div_pow, Real.sq_sqrt h1p]; norm_num
      have hsq_b : (Real.sqrt (1 - μ ^ m) / 2) ^ 2 = (1 - μ ^ m) / 4 := by
        rw [div_pow, Real.sq_sqrt h1m]; norm_num
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (n - hammingWeight j) 2,
        mul_comm (hammingWeight j) 2, pow_mul, pow_mul, hsq_a, hsq_b]
      have h4 : (4 : ℝ) ^ (n - hammingWeight j) * (4 : ℝ) ^ (hammingWeight j) =
          (2 : ℝ) ^ n * (2 : ℝ) ^ (n - hammingWeight j) * (2 : ℝ) ^ (hammingWeight j) := by
        have hadd : (n - hammingWeight j) + hammingWeight j = n := Nat.sub_add_cancel hw_le
        calc
          (4 : ℝ) ^ (n - hammingWeight j) * (4 : ℝ) ^ (hammingWeight j)
            = (4 : ℝ) ^ ((n - hammingWeight j) + hammingWeight j) := (pow_add _ _ _).symm
          _ = ((2 : ℝ) ^ 2) ^ n := by rw [hadd]; norm_num
          _ = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← pow_mul, mul_comm, pow_mul, sq]
          _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ (n - hammingWeight j) * (2 : ℝ) ^ (hammingWeight j)) := by
              congr 1; rw [← pow_add, hadd]
          _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (n - hammingWeight j) * (2 : ℝ) ^ (hammingWeight j) := by
              ring
      rw [div_pow, div_pow, div_pow, div_pow]
      calc
        (1 / (2 : ℝ) ^ n) * ((1 + μ) ^ (n - hammingWeight j) / (2 : ℝ) ^ (n - hammingWeight j)) *
            ((1 - μ ^ m) ^ (hammingWeight j) / (2 : ℝ) ^ (hammingWeight j))
          = (1 + μ) ^ (n - hammingWeight j) * (1 - μ ^ m) ^ (hammingWeight j) /
              ((2 : ℝ) ^ n * (2 : ℝ) ^ (n - hammingWeight j) * (2 : ℝ) ^ (hammingWeight j)) := by ring
        _ = (1 + μ) ^ (n - hammingWeight j) * (1 - μ ^ m) ^ (hammingWeight j) /
              ((4 : ℝ) ^ (n - hammingWeight j) * (4 : ℝ) ^ (hammingWeight j)) := by rw [h4]
        _ = (1 + μ) ^ (n - hammingWeight j) / (4 : ℝ) ^ (n - hammingWeight j) *
              ((1 - μ ^ m) ^ (hammingWeight j) / (4 : ℝ) ^ (hammingWeight j)) := by ring
    by_cases hj : j = fun _ => false
    · subst hj
      have hw0 : hammingWeight (fun _ : Fin n => false) = 0 := by unfold hammingWeight; simp
      simp only [↓reduceIte, hw0, Nat.sub_zero, pow_zero, mul_one]
      have hsqrt_add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
        intro a b ha hb
        have hsq : a + b ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
          rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
          nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
        calc
          Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt a + Real.sqrt b := Real.sqrt_sq (by positivity)
      have h1 := Real.sqrt_le_sqrt hrep.2
      have h2 := hsqrt_add (1 / (2 : ℝ) ^ (n + m)) ((1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ n)
        (by positivity) (by positivity)
      have h3 : Real.sqrt (1 / (2 : ℝ) ^ (n + m)) = 1 / Real.sqrt ((2 : ℝ) ^ (n + m)) := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      have h4 : Real.sqrt ((1 / (2 : ℝ) ^ n) * ((1 + μ) / 2) ^ n) = (Real.sqrt (1 + μ) / 2) ^ n := by
        simpa [hw0] using hpow_simp
      linarith
    · simp only [hj, ↓reduceIte, zero_add]
      rw [← hpow_simp]
      exact Real.sqrt_le_sqrt (hrep.1 j hj)
  have hbinom_sum :
      ∑ j : Fin n → Bool,
        (Real.sqrt (1 + μ) / 2) ^ (n - hammingWeight j) *
          (Real.sqrt (1 - μ ^ m) / 2) ^ (hammingWeight j) =
      ((Real.sqrt (1 + μ) + Real.sqrt (1 - μ ^ m)) / 2) ^ n := by
    have hprod_j : ∀ j : Fin n → Bool,
        (Real.sqrt (1 + μ) / 2) ^ (n - hammingWeight j) *
          (Real.sqrt (1 - μ ^ m) / 2) ^ (hammingWeight j) =
        ∏ i : Fin n, (if j i = true then Real.sqrt (1 - μ ^ m) / 2 else Real.sqrt (1 + μ) / 2) := by
      intro j
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hcard_f : (Finset.univ.filter (fun i : Fin n => ¬j i = true)).card = n - hammingWeight j := by
        unfold hammingWeight
        have hsum := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n => j i = true)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        omega
      rw [hcard_f]; unfold hammingWeight; ring
    simp_rw [hprod_j]
    rw [← Fintype.prod_sum
      (fun (_ : Fin n) (c : Bool) => if c = true then Real.sqrt (1 - μ ^ m) / 2 else Real.sqrt (1 + μ) / 2)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    congr 1; ring
  calc
    ∑ j : Fin n → Bool, Real.sqrt (unbiasedFourier (multiCopyGramProfile n m μ) j)
      ≤ ∑ j : Fin n → Bool,
          ((if j = (fun _ => false) then 1 / Real.sqrt ((2 : ℝ) ^ (n + m)) else 0) +
            (Real.sqrt (1 + μ) / 2) ^ (n - hammingWeight j) *
              (Real.sqrt (1 - μ ^ m) / 2) ^ (hammingWeight j)) :=
        Finset.sum_le_sum (fun j _ => hsum_term j)
    _ = (∑ j : Fin n → Bool, if j = (fun _ => false) then 1 / Real.sqrt ((2 : ℝ) ^ (n + m)) else 0) +
          ∑ j : Fin n → Bool,
            (Real.sqrt (1 + μ) / 2) ^ (n - hammingWeight j) *
              (Real.sqrt (1 - μ ^ m) / 2) ^ (hammingWeight j) :=
        Finset.sum_add_distrib
    _ = 1 / Real.sqrt ((2 : ℝ) ^ (n + m)) +
          ((Real.sqrt (1 + μ) + Real.sqrt (1 - μ ^ m)) / 2) ^ n := by
        simp [hbinom_sum]

/-- **Theorem 6.5 (Repaired quantum `Ω(ln n)` lower bound, pp. 19–22)**:
Suppose `n ≥ 6`, `0 < δ ≤ 1/3`, and `1 - 1 / Real.log n ≤ μ < 1`.
If `m` copies of `|ψ_a⟩` achieve `1 - δ ≤ √(P^{PGM}(E)) = ∑_j √(f̂_m(j))` (Theorem 2.3 + Lemma 2.4 +
Corollary 6.7), then (even WITH the repaired `2^{-(n+m)/2}` term from Erratum `e001`!)
  `m ≥ (9 / 100) * (Real.log n - 1)`. -/
theorem theorem65_quantum_log_n_lower_bound {n m : ℕ} (hn : 6 ≤ n) {μ δ : ℝ}
    (hμ_ge : 1 - 1 / Real.log (n : ℝ) ≤ μ) (hμ_lt : μ < 1) (hδ : δ ≤ 1 / 3)
    (hlearn : 1 - δ ≤ ∑ j : Fin n → Bool, Real.sqrt (unbiasedFourier (multiCopyGramProfile n m μ) j)) :
    (9 / 100 : ℝ) * (Real.log (n : ℝ) - 1) ≤ (m : ℝ) := by
  -- First establish `Real.log n > 1` (since `n ≥ 6 > e`), hence `0 < μ < 1`.
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    have h6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hexp_le4 : Real.exp 1 ≤ 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have h2 := pow_le_pow_left₀ (by norm_num) hhalf 2
        rw [← Real.exp_nat_mul] at h2
        norm_num at h2 ⊢; exact h2
      rw [Real.exp_neg] at hsq
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) hpos).mp hsq
      norm_num at this; exact this
    have he : Real.exp 1 < (n : ℝ) := by linarith
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hμ_pos : 0 < μ := by
    have hinv_lt1 : 1 / Real.log (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr hlog_gt1
    linarith
  have hpgm := theorem65_repaired_pgm_sqrt_bound n m (le_of_lt hμ_pos) (le_of_lt hμ_lt)
  have hcomb : 1 - δ ≤ 1 / Real.sqrt ((2 : ℝ) ^ (n + m)) +
      ((Real.sqrt (1 + μ) + Real.sqrt (1 - μ ^ m)) / 2) ^ n :=
    le_trans hlearn hpgm
  -- Bound the Erratum e001 repair term: for `n ≥ 6`, `1 / √(2^{n+m}) ≤ 1/8`.
  have herr_le : 1 / Real.sqrt ((2 : ℝ) ^ (n + m)) ≤ 1 / 8 := by
    have hpow64 : (64 : ℝ) ≤ (2 : ℝ) ^ (n + m) := by
      have h1 : (2 : ℝ) ^ 6 ≤ (2 : ℝ) ^ (n + m) :=
        pow_le_pow_right₀ (by norm_num) (by omega : 6 ≤ n + m)
      norm_num at h1 ⊢; exact h1
    have hsq8 : (8 : ℝ) ≤ Real.sqrt ((2 : ℝ) ^ (n + m)) := by
      have := Real.sqrt_le_sqrt hpow64
      have h64 : Real.sqrt 64 = 8 := by
        rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    exact one_div_le_one_div_of_le (by norm_num) hsq8
  -- Therefore `((√(1+μ) + √(1-μ^m)) / 2)^n ≥ 2/3 - 1/8 = 13/24 > (9/10)^6 ≥ (9/10)^n`.
  have hbase_pow : (9 / 10 : ℝ) ^ n ≤ ((Real.sqrt (1 + μ) + Real.sqrt (1 - μ ^ m)) / 2) ^ n := by
    have h910_le : (9 / 10 : ℝ) ^ n ≤ (9 / 10 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
    have h910_6 : (9 / 10 : ℝ) ^ 6 ≤ 13 / 24 := by norm_num
    linarith
  have hbase_ge : (9 / 10 : ℝ) ≤ (Real.sqrt (1 + μ) + Real.sqrt (1 - μ ^ m)) / 2 := by
    by_contra hlt
    push Not at hlt
    have hpow_lt : ((Real.sqrt (1 + μ) + Real.sqrt (1 - μ ^ m)) / 2) ^ n < (9 / 10 : ℝ) ^ n :=
      pow_lt_pow_left₀ hlt (by positivity) (by omega)
    linarith
  -- Since `√(1 + μ) < √2 < 3/2`, we get `√(1 - μ^m) ≥ 9/5 - 3/2 = 3/10`, hence `μ^m ≤ 91/100`.
  have hsqrt1p : Real.sqrt (1 + μ) ≤ 3 / 2 := by
    have h1 : 1 + μ ≤ (3 / 2 : ℝ) ^ 2 := by linarith
    calc
      Real.sqrt (1 + μ) ≤ Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  have hsqrt1m : (3 / 10 : ℝ) ≤ Real.sqrt (1 - μ ^ m) := by linarith
  have h1m_ge : (9 / 100 : ℝ) ≤ 1 - μ ^ m := by
    have hnn : 0 ≤ 1 - μ ^ m := by linarith [pow_le_one₀ (le_of_lt hμ_pos) (le_of_lt hμ_lt) (n := m)]
    have hsq := pow_le_pow_left₀ (by norm_num) hsqrt1m 2
    rw [Real.sq_sqrt hnn] at hsq
    linarith
  have hμm_le : μ ^ m ≤ 91 / 100 := by linarith
  -- Take `-log` on both sides: `m * (-log μ) ≥ -log(91/100) ≥ 9/100`.
  have hlog_step : (9 / 100 : ℝ) ≤ (m : ℝ) * (-Real.log μ) := by
    have h1 : Real.log (μ ^ m) ≤ Real.log (91 / 100) :=
      Real.log_le_log (pow_pos hμ_pos m) hμm_le
    rw [Real.log_pow] at h1
    have h2 : Real.log (91 / 100 : ℝ) ≤ (91 / 100 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    linarith
  -- Upper bound `-log μ = log(1/μ) ≤ 1/μ - 1 = (1 - μ)/μ ≤ 1 / (log n - 1)`.
  have hneglog_le : -Real.log μ ≤ 1 / (Real.log (n : ℝ) - 1) := by
    have h1 : -Real.log μ = Real.log (1 / μ) := by rw [one_div, Real.log_inv]
    rw [h1]
    have h2 : Real.log (1 / μ) ≤ 1 / μ - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h3 : 1 / μ - 1 ≤ 1 / (Real.log (n : ℝ) - 1) := by
      have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
      have hlogm1_pos : 0 < Real.log (n : ℝ) - 1 := sub_pos.mpr hlog_gt1
      have hinv_le : 1 / μ ≤ Real.log (n : ℝ) / (Real.log (n : ℝ) - 1) := by
        rw [div_le_div_iff₀ hμ_pos hlogm1_pos]
        have hmul := mul_le_mul_of_nonneg_left hμ_ge (le_of_lt hlog_pos)
        have hsimp : Real.log (n : ℝ) * (1 - 1 / Real.log (n : ℝ)) = Real.log (n : ℝ) - 1 := by
          field_simp [ne_of_gt hlog_pos]
        linarith
      have hsub : Real.log (n : ℝ) / (Real.log (n : ℝ) - 1) - 1 = 1 / (Real.log (n : ℝ) - 1) := by
        field_simp [ne_of_gt hlogm1_pos]; ring
      linarith
    exact le_trans h2 h3
  have hlogm1_pos : 0 < Real.log (n : ℝ) - 1 := sub_pos.mpr hlog_gt1
  have hcomb_m : (9 / 100 : ℝ) ≤ (m : ℝ) * (1 / (Real.log (n : ℝ) - 1)) :=
    le_trans hlog_step (mul_le_mul_of_nonneg_left hneglog_le (Nat.cast_nonneg m))
  have hfinal := mul_le_mul_of_nonneg_right hcomb_m (le_of_lt hlogm1_pos)
  have hrhs : (m : ℝ) * (1 / (Real.log (n : ℝ) - 1)) * (Real.log (n : ℝ) - 1) = (m : ℝ) := by
    field_simp [ne_of_gt hlogm1_pos]
  linarith

end QatlibQuantumMachineLearning.Papers.CaroBoolLin19
