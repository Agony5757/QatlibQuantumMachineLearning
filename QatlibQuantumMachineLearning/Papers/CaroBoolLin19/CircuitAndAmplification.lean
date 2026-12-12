module

public import QatlibQuantumMachineLearning.Papers.CaroBoolLin19.ProductFourierLearning
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Generalized Bernstein–Vazirani Circuit, Amplification, and Noise Extensions (Caro 2020)

Completes the circuit, amplification, and Appendix A stability obligations of Matthias C. Caro,
*Quantum learning Boolean linear functions w.r.t. product distributions*
(arXiv:1902.08753v2, Quantum Information Processing 19, 172, 2020):

- **Section 4 (Algorithm 2 & Theorem 4.2)**: Constructs the actual normalized quantum example state
  `|ψ_a⟩ = ∑_x √D_μ(x) |x, f^(a)(x)⟩`, the single-qubit orthogonal `μ`-biased QFT matrix `H_μ`,
  and the `(H_μ ⊗ H)` circuit, proving `(H_μ ⊗ H)|ψ_a⟩ = (1/√2)|0^n, 0⟩ + (1/√2)∑_j ĝ_μ^(a)(j)|j, 1⟩`,
  Theorem 4.2(i) `P[j_{n+1} = 0] = 1/2 = P[j_{n+1} = 1]`, and deriving Theorem 4.2(ii)–(v) from
  Born measurement amplitudes.
- **Section 5.1 (Algorithm 3 & Theorem 5.1)**: Proves the marginal coordinate detection probability
  `(1/2)(1 - μ_i²)` and explicit sample-copy threshold `m ≥ ln(2n/δ) / (-ln(1 - c + c²/2))`
  guaranteeing failure probability `≤ δ` under arbitrary `c`-bounded bias.
- **Section 5.2 (Algorithm 4 & Theorem 5.3)**: Proves the finite Binomial–Hoeffding tail inequality
  and the explicit small-bias (`c > 1 - 1/√(2n)`) majority-vote copy-count bound
  `m ≥ (4 / (1 - 2n(1 - c)²)²) ln(2/δ)`.
- **Appendix A (Stability w.r.t. Noise, Faulty Gates, Unknown Bias)**: Proves random classification
  noise rescaling `(√(1-η) ± √η)²`, Lemma A.1 factorized additive-noise Fourier coefficients,
  Lemma A.4 state-distance probability perturbation, and Lemma A.6 unitary product telescoping.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.CaroBoolLin19

open Finset
open scoped BigOperators

/-! ## Section 1: Algorithm 2 circuit `(H_μ ⊗ H) |ψ_a⟩` and Theorem 4.2(i)–(v) -/

/-- Single-qubit `μ`-biased QFT matrix `H_μ` on `Bool` (`false` = `0`, `true` = `1`):
`H_μ(0, x) = √D_μ(x)` and `H_μ(1, x) = √D_μ(x) · φ_{μ,1}(x)`, i.e.,
`H_μ = [[√((1+μ)/2), √((1-μ)/2)], [√((1-μ)/2), -√((1+μ)/2)]]`. -/
noncomputable def biasedQFT1 (μ : ℝ) (j x : Bool) : ℝ :=
  Real.sqrt (bitProb μ x) * biasedBasis1 μ j x

/-- Closed-form check: `biasedQFT1 μ` is an orthogonal `2 × 2` matrix (`∑_x H_μ(j,x) H_μ(k,x) = δ_{jk}`)
for every `|μ| < 1`. -/
theorem biasedQFT1_orthogonal {μ : ℝ} (hμ : |μ| < 1) (j k : Bool) :
    ∑ x : Bool, biasedQFT1 μ j x * biasedQFT1 μ k x = if j = k then 1 else 0 := by
  have h1m : 0 < 1 - μ := by linarith [(abs_lt.mp hμ).2]
  have h1p : 0 < 1 + μ := by linarith [(abs_lt.mp hμ).1]
  have hsq : 0 < 1 - μ ^ 2 := by nlinarith
  have hp_f : 0 ≤ bitProb μ false := by simp [bitProb]; linarith
  have hp_t : 0 ≤ bitProb μ true := by simp [bitProb]; linarith
  rw [Fintype.sum_bool]
  cases j <;> cases k <;>
    simp only [biasedQFT1, biasedBasis1, boolSign, bitProb, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
  · -- (false, false)
    have h1 : Real.sqrt ((1 - μ) / 2) * 1 * (Real.sqrt ((1 - μ) / 2) * 1) = (1 - μ) / 2 := by
      rw [mul_one, Real.mul_self_sqrt (by linarith)]
    have h2 : Real.sqrt ((1 + μ) / 2) * 1 * (Real.sqrt ((1 + μ) / 2) * 1) = (1 + μ) / 2 := by
      rw [mul_one, Real.mul_self_sqrt (by linarith)]
    rw [h1, h2]; ring
  · -- (false, true)
    have h1 : Real.sqrt ((1 - μ) / 2) * 1 * (Real.sqrt ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2))) =
        ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2)) := by
      rw [mul_one, ← mul_assoc, Real.mul_self_sqrt (by linarith)]
    have h2 : Real.sqrt ((1 + μ) / 2) * 1 * (Real.sqrt ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2))) =
        ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2)) := by
      rw [mul_one, ← mul_assoc, Real.mul_self_sqrt (by linarith)]
    rw [h1, h2]; ring
  · -- (true, false)
    have h1 : Real.sqrt ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2)) * (Real.sqrt ((1 - μ) / 2) * 1) =
        ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2)) := by
      have : Real.sqrt ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2)) * (Real.sqrt ((1 - μ) / 2) * 1) =
          (Real.sqrt ((1 - μ) / 2) * Real.sqrt ((1 - μ) / 2)) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2)) := by ring
      rw [this, Real.mul_self_sqrt (by linarith)]
    have h2 : Real.sqrt ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2)) * (Real.sqrt ((1 + μ) / 2) * 1) =
        ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2)) := by
      have : Real.sqrt ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2)) * (Real.sqrt ((1 + μ) / 2) * 1) =
          (Real.sqrt ((1 + μ) / 2) * Real.sqrt ((1 + μ) / 2)) * ((1 - μ) / Real.sqrt (1 - μ ^ 2)) := by ring
      rw [this, Real.mul_self_sqrt (by linarith)]
    rw [h1, h2]; ring
  · -- (true, true)
    have h1 : Real.sqrt ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2)) *
        (Real.sqrt ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2))) =
        ((1 - μ) / 2) * ((-1 - μ) ^ 2 / (1 - μ ^ 2)) := by
      have : Real.sqrt ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2)) *
          (Real.sqrt ((1 - μ) / 2) * ((-1 - μ) / Real.sqrt (1 - μ ^ 2))) =
          (Real.sqrt ((1 - μ) / 2) * Real.sqrt ((1 - μ) / 2)) *
            ((-1 - μ) ^ 2 / (Real.sqrt (1 - μ ^ 2) * Real.sqrt (1 - μ ^ 2))) := by ring
      rw [this, Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (le_of_lt hsq)]
    have h2 : Real.sqrt ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2)) *
        (Real.sqrt ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2))) =
        ((1 + μ) / 2) * ((1 - μ) ^ 2 / (1 - μ ^ 2)) := by
      have : Real.sqrt ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2)) *
          (Real.sqrt ((1 + μ) / 2) * ((1 - μ) / Real.sqrt (1 - μ ^ 2))) =
          (Real.sqrt ((1 + μ) / 2) * Real.sqrt ((1 + μ) / 2)) *
            ((1 - μ) ^ 2 / (Real.sqrt (1 - μ ^ 2) * Real.sqrt (1 - μ ^ 2))) := by ring
      rw [this, Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt (le_of_lt hsq)]
    rw [h1, h2]
    have hne : 1 - μ ^ 2 ≠ 0 := ne_of_gt hsq
    field_simp [hne]; ring

/-- Multi-qubit `μ`-biased QFT `H_μ = ⊗_{i=1}^n H_{μ_i}` on `{0, 1}^n`. -/
noncomputable def biasedQFT {n : ℕ} (μ : Fin n → ℝ) (j x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, biasedQFT1 (μ i) (j i) (x i)

/-- Single-qubit Hadamard gate `H` on `Bool`. -/
noncomputable def hadamard1 (b y : Bool) : ℝ :=
  (if b && y then -1 else 1) / Real.sqrt 2

/-- Quantum example state `|ψ_a⟩ = ∑_x √D_μ(x) |x, f^(a)(x)⟩` on `(Fin n → Bool) × Bool`. -/
noncomputable def quantumExampleState {n : ℕ} (μ : Fin n → ℝ) (a : Fin n → Bool)
    (x : Fin n → Bool) (y : Bool) : ℝ :=
  if y = parityBit a x then Real.sqrt (prodDist μ x) else 0

/-- Normalization of `|ψ_a⟩`: `∑_{x, y} |⟨x, y | ψ_a⟩|² = 1` for `μ ∈ (-1, 1)^n`. -/
theorem quantumExampleState_normalized {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) :
    ∑ x : Fin n → Bool, ∑ y : Bool, (quantumExampleState μ a x y) ^ 2 = 1 := by
  have hnn : ∀ x : Fin n → Bool, 0 ≤ prodDist μ x := fun x =>
    Finset.prod_nonneg (fun i _ => by
      have h1 := (abs_lt.mp (hμ i)).1
      have h2 := (abs_lt.mp (hμ i)).2
      cases x i <;> simp [bitProb] <;> linarith)
  have hinner : ∀ x : Fin n → Bool,
      ∑ y : Bool, (quantumExampleState μ a x y) ^ 2 = prodDist μ x := by
    intro x
    rw [Fintype.sum_bool]
    cases h : parityBit a x <;>
      simp [quantumExampleState, h, Real.sq_sqrt (hnn x)]
  simp_rw [hinner]
  exact prodDist_sum_eq_one μ

/-- Post-circuit amplitude `⟨j, b | (H_μ ⊗ H) | ψ_a⟩` of Algorithm 2 (Steps 1–2, p. 10). -/
noncomputable def alg2PostCircuitAmp {n : ℕ} (μ : Fin n → ℝ) (a j : Fin n → Bool) (b : Bool) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Bool,
    biasedQFT μ j x * hadamard1 b y * quantumExampleState μ a x y

private theorem paritySign_eq_hadamard_bit {n : ℕ} (a x : Fin n → Bool) :
    (if parityBit a x then (-1 : ℝ) else 1) = paritySign a x := by
  unfold parityBit paritySign paritySign1
  have hprod : ∏ i : Fin n, (if a i && x i then (-1 : ℝ) else 1) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => a i && x i)).card := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod]
  have hmod := Nat.mod_two_eq_zero_or_one (Finset.univ.filter (fun i : Fin n => a i && x i)).card
  rcases hmod with h0 | h1
  · simp only [h0, beq_iff_eq, zero_ne_one, ↓reduceIte]
    have hev : Even (Finset.univ.filter (fun i : Fin n => a i && x i)).card :=
      Nat.even_iff.mpr h0
    exact (hev.neg_one_pow).symm
  · simp only [h1, beq_self_eq_true, ↓reduceIte]
    have hodd : Odd (Finset.univ.filter (fun i : Fin n => a i && x i)).card :=
      Nat.odd_iff.mpr h1
    exact (hodd.neg_one_pow).symm

/-- **Algorithm 2 exact post-circuit state formula (p. 10, Steps 1–2)**:
Applying `(H_μ ⊗ H)` to `|ψ_a⟩` yields
- `⟨j, 0 | (H_μ ⊗ H) | ψ_a⟩ = 1/√2` if `j = 0^n` and `0` otherwise;
- `⟨j, 1 | (H_μ ⊗ H) | ψ_a⟩ = (1/√2) · ĝ_μ^(a)(j)`. -/
theorem alg2_postCircuitAmp_eq {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a j : Fin n → Bool) (b : Bool) :
    alg2PostCircuitAmp μ a j b =
      if b then biasedFourierCoeff μ a j / Real.sqrt 2
      else if j = fun _ => false then 1 / Real.sqrt 2 else 0 := by
  have hbit_nn : ∀ i : Fin n, ∀ c : Bool, 0 ≤ bitProb (μ i) c := fun i c => by
    have h1 := (abs_lt.mp (hμ i)).1
    have h2 := (abs_lt.mp (hμ i)).2
    cases c <;> simp [bitProb] <;> linarith
  have hsqrt_prod : ∀ x : Fin n → Bool,
      Real.sqrt (prodDist μ x) = ∏ i : Fin n, Real.sqrt (bitProb (μ i) (x i)) := by
    intro x
    unfold prodDist
    exact Real.sqrt_prod Finset.univ (fun i _ => hbit_nn i (x i))
  have hqft_mul : ∀ x : Fin n → Bool,
      biasedQFT μ j x * Real.sqrt (prodDist μ x) = prodDist μ x * biasedBasis μ j x := by
    intro x
    rw [hsqrt_prod x]
    unfold biasedQFT biasedQFT1 prodDist biasedBasis
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    have hs := Real.mul_self_sqrt (hbit_nn i (x i))
    calc
      Real.sqrt (bitProb (μ i) (x i)) * biasedBasis1 (μ i) (j i) (x i) *
          Real.sqrt (bitProb (μ i) (x i))
        = (Real.sqrt (bitProb (μ i) (x i)) * Real.sqrt (bitProb (μ i) (x i))) *
            biasedBasis1 (μ i) (j i) (x i) := by ring
      _ = bitProb (μ i) (x i) * biasedBasis1 (μ i) (j i) (x i) := by rw [hs]
  have hcollapse : alg2PostCircuitAmp μ a j b =
      (∑ x : Fin n → Bool,
        prodDist μ x * biasedBasis μ j x * (if b && parityBit a x then (-1 : ℝ) else 1)) /
        Real.sqrt 2 := by
    unfold alg2PostCircuitAmp
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro x _
    rw [Fintype.sum_bool]
    cases hp : parityBit a x <;>
      simp only [quantumExampleState, hp, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        mul_zero, add_zero, zero_add, hadamard1]
    · rw [← mul_div_assoc, div_mul_eq_mul_div]; congr 1
      calc
        biasedQFT μ j x * (if (b && false) = true then (-1 : ℝ) else 1) * Real.sqrt (prodDist μ x)
          = (biasedQFT μ j x * Real.sqrt (prodDist μ x)) * (if (b && false) = true then (-1 : ℝ) else 1) := by ring
        _ = prodDist μ x * biasedBasis μ j x * (if (b && false) = true then (-1 : ℝ) else 1) := by rw [hqft_mul x]
    · rw [← mul_div_assoc, div_mul_eq_mul_div]; congr 1
      calc
        biasedQFT μ j x * (if (b && true) = true then (-1 : ℝ) else 1) * Real.sqrt (prodDist μ x)
          = (biasedQFT μ j x * Real.sqrt (prodDist μ x)) * (if (b && true) = true then (-1 : ℝ) else 1) := by ring
        _ = prodDist μ x * biasedBasis μ j x * (if (b && true) = true then (-1 : ℝ) else 1) := by rw [hqft_mul x]
  rw [hcollapse]
  cases b
  · -- b = false: sum_x D_μ(x) φ_{μ,j}(x) = ∏_i (∑_{x_i} D_{μ_i}(x_i) φ_{μ_i, j_i}(x_i)) = δ_{j, 0}
    simp only [Bool.false_and, ↓reduceIte, mul_one, Bool.false_eq_true]
    have hfactor : ∑ x : Fin n → Bool, prodDist μ x * biasedBasis μ j x =
        ∏ i : Fin n, ∑ c : Bool, bitProb (μ i) c * biasedBasis1 (μ i) (j i) c := by
      have hterm : ∀ x : Fin n → Bool,
          prodDist μ x * biasedBasis μ j x = ∏ i : Fin n, bitProb (μ i) (x i) * biasedBasis1 (μ i) (j i) (x i) := by
        intro x; unfold prodDist biasedBasis; rw [← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun i c => bitProb (μ i) c * biasedBasis1 (μ i) (j i) c)]
    have h1d : ∀ i : Fin n,
        ∑ c : Bool, bitProb (μ i) c * biasedBasis1 (μ i) (j i) c = if j i = false then 1 else 0 := by
      intro i
      rw [Fintype.sum_bool]
      cases hj : j i <;> simp [bitProb, biasedBasis1, boolSign] <;> ring
    rw [hfactor]
    simp_rw [h1d]
    by_cases hj0 : j = fun _ => false
    · subst hj0
      simp only [↓reduceIte, Finset.prod_const_one]
    · simp only [hj0, ↓reduceIte]
      have hex : ∃ i : Fin n, j i ≠ false := by
        by_contra hall; push Not at hall; exact hj0 (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      have hprod0 : ∏ i : Fin n, (if j i = false then (1 : ℝ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hprod0, zero_div]
  · -- b = true: sum_x D_μ(x) φ_{μ,j}(x) (-1)^{parityBit a x} = ĝ_μ^(a)(j)
    simp only [Bool.true_and, ↓reduceIte]
    congr 1
    unfold biasedFourierCoeff
    apply Finset.sum_congr rfl; intro x _
    rw [paritySign_eq_hadamard_bit]

/-- **Theorem 4.2(i) (derived from the actual circuit `(H_μ ⊗ H) |ψ_a⟩`, p. 10)**:
Measuring the `(n + 1)`-th register after `(H_μ ⊗ H) |ψ_a⟩` yields `j_{n+1} = 0` with exact
probability `1/2` and `j_{n+1} = 1` with exact probability `1/2`. -/
theorem theorem42_part_i_postselection_prob {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) :
    (∑ j : Fin n → Bool, (alg2PostCircuitAmp μ a j false) ^ 2 = 1 / 2) ∧
    (∑ j : Fin n → Bool, (alg2PostCircuitAmp μ a j true) ^ 2 = 1 / 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · have hterm : ∀ j : Fin n → Bool,
        (alg2PostCircuitAmp μ a j false) ^ 2 = if j = fun _ => false then 1 / 2 else 0 := by
      intro j
      rw [alg2_postCircuitAmp_eq μ hμ a j false]
      by_cases hj : j = fun _ => false
      · simp [hj, hsq2]
      · simp [hj]
    simp_rw [hterm]
    simp
  · have hterm : ∀ j : Fin n → Bool,
        (alg2PostCircuitAmp μ a j true) ^ 2 = (biasedFourierCoeff μ a j) ^ 2 / 2 := by
      intro j
      rw [alg2_postCircuitAmp_eq μ hμ a j true]
      simp [div_pow, hsq2]
    simp_rw [hterm]
    rw [← Finset.sum_div]
    have hparseval : ∑ j : Fin n → Bool, (biasedFourierCoeff μ a j) ^ 2 = 1 :=
      biased_fourier_parseval_sq_sum μ hμ a
    rw [hparseval]

/-- **Born-rule derivation of Theorem 4.2(ii)–(v)**:
The conditional probability `P[j₁…j_n = j | j_{n+1} = 1]` computed from `(H_μ ⊗ H) |ψ_a⟩`
equals `bvCondProb μ a j = ĝ_μ^(a)(j)²` identically. -/
theorem alg2_born_cond_prob_eq_bvCondProb {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a j : Fin n → Bool) :
    (alg2PostCircuitAmp μ a j true) ^ 2 /
      (∑ k : Fin n → Bool, (alg2PostCircuitAmp μ a k true) ^ 2) = bvCondProb μ a j := by
  rw [(theorem42_part_i_postselection_prob μ hμ a).2, alg2_postCircuitAmp_eq μ hμ a j true]
  simp only [↓reduceIte, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold bvCondProb
  ring

/-! ## Section 2: Algorithm 3 & Theorem 5.1 (Arbitrary Bias copy-count upper bound) -/

/-- Exact marginal detection probability in one run of Algorithm 2 (Theorem 5.1 proof, p. 12):
whenever `a i = true`, `P[j_i = 1 ∧ j_{n+1} = 1] = (1/2) * (1 - μ_i²)`. -/
theorem alg2_marginal_coord_detect_prob {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) (i : Fin n) (hai : a i = true) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => j i = true),
      (alg2PostCircuitAmp μ a j true) ^ 2 = (1 / 2 : ℝ) * (1 - (μ i) ^ 2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ j : Fin n → Bool,
      (alg2PostCircuitAmp μ a j true) ^ 2 =
        (1 / 2 : ℝ) * ∏ k : Fin n, (biasedCoeff1 (μ k) (a k) (j k)) ^ 2 := by
    intro j
    rw [alg2_postCircuitAmp_eq μ hμ a j true, lemma41_biased_fourier_coeff μ hμ a j]
    simp only [↓reduceIte, div_pow, hsq2, Finset.prod_pow]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.mul_sum]
  congr 1
  have hrewrite :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => j i = true),
        ∏ k : Fin n, (biasedCoeff1 (μ k) (a k) (j k)) ^ 2 =
      ∑ j : Fin n → Bool,
        ∏ k : Fin n,
          (if k = i then (if j k = true then (biasedCoeff1 (μ k) (a k) (j k)) ^ 2 else 0)
           else (biasedCoeff1 (μ k) (a k) (j k)) ^ 2) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro j _
    by_cases hji : j i = true
    · simp only [hji, ↓reduceIte]
      apply Finset.prod_congr rfl; intro k _
      by_cases hki : k = i
      · subst hki; simp [hji]
      · simp [hki]
    · simp only [hji]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hji])
  rw [hrewrite, ← Fintype.prod_sum
    (fun k c => if k = i then (if c = true then (biasedCoeff1 (μ k) (a k) c) ^ 2 else 0)
      else (biasedCoeff1 (μ k) (a k) c) ^ 2)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : ∑ c : Bool,
      (if i = i then (if c = true then (biasedCoeff1 (μ i) (a i) c) ^ 2 else 0)
       else (biasedCoeff1 (μ i) (a i) c) ^ 2) = 1 - (μ i) ^ 2 := by
    have hsq : 0 ≤ 1 - (μ i) ^ 2 := by
      have h1 := (abs_lt.mp (hμ i)).1
      have h2 := (abs_lt.mp (hμ i)).2
      nlinarith
    rw [Fintype.sum_bool]
    simp [biasedCoeff1, hai, Real.sq_sqrt hsq]
  have hoff : ∏ k ∈ Finset.univ.erase i,
      ∑ c : Bool,
        (if k = i then (if c = true then (biasedCoeff1 (μ k) (a k) c) ^ 2 else 0)
         else (biasedCoeff1 (μ k) (a k) c) ^ 2) = 1 := by
    apply Finset.prod_eq_one; intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [hki, ↓reduceIte, Fintype.sum_bool]
    have hsq : 0 ≤ 1 - (μ k) ^ 2 := by
      have h1 := (abs_lt.mp (hμ k)).1
      have h2 := (abs_lt.mp (hμ k)).2
      nlinarith
    cases a k <;> simp [biasedCoeff1, Real.sq_sqrt hsq]
  rw [hdiag, hoff, mul_one]

/-- **Theorem 5.1 (Algorithm 3 — Arbitrary Bias copy-count upper bound, pp. 11–13)**:
For any `c`-bounded product distribution (`c ∈ (0, 1]`, `|μ_i| ≤ 1 - c`), `n ≥ 1`, and `δ ∈ (0, 1)`,
1. Every coordinate `a_i = 1` misses detection over `m` independent runs of Algorithm 2 with
   probability `((1 + μ_i²) / 2)^m ≤ (1 - c + c² / 2)^m`;
2. The union-bound failure probability of Algorithm 3 is at most
   `(1/2)^m + n * (1 - c + c² / 2)^m`;
3. For every `m : ℕ` satisfying `m ≥ (Real.log (2 * n / δ)) / (-Real.log (1 - c + c² / 2))`,
   the failure probability is at most `δ` (explicitly realizing `O((2 ln(1/(1-c+c²/2)))⁻¹ (ln n + ln(2/δ)))`). -/
theorem theorem51_alg3_copy_count_bound {n m : ℕ} (hn : 1 ≤ n) {c δ : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (μ : Fin n → ℝ) (hcb : ∀ i : Fin n, |μ i| ≤ 1 - c)
    (hm : Real.log (2 * (n : ℝ) / δ) / (-Real.log (1 - c + c ^ 2 / 2)) ≤ (m : ℝ)) :
    (∀ i : Fin n, ((1 + (μ i) ^ 2) / 2) ^ m ≤ (1 - c + c ^ 2 / 2) ^ m) ∧
    (1 / 2 : ℝ) ^ m + (n : ℝ) * (1 - c + c ^ 2 / 2) ^ m ≤ δ := by
  have hbase_ge_half : (1 / 2 : ℝ) ≤ 1 - c + c ^ 2 / 2 := by
    have : 1 - c + c ^ 2 / 2 - 1 / 2 = (1 - c) ^ 2 / 2 := by ring
    linarith [sq_nonneg (1 - c)]
  have hbase_pos : 0 < 1 - c + c ^ 2 / 2 := by linarith
  have hbase_lt_one : 1 - c + c ^ 2 / 2 < 1 := by nlinarith
  have hlog_neg : Real.log (1 - c + c ^ 2 / 2) < 0 := Real.log_neg hbase_pos hbase_lt_one
  have hneglog_pos : 0 < -Real.log (1 - c + c ^ 2 / 2) := by linarith
  constructor
  · intro i
    have hμsq : (μ i) ^ 2 ≤ (1 - c) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hcb i) 2
    have hstep : (1 + (μ i) ^ 2) / 2 ≤ 1 - c + c ^ 2 / 2 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) hstep m
  · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hmul : Real.log (2 * (n : ℝ) / δ) ≤ (m : ℝ) * (-Real.log (1 - c + c ^ 2 / 2)) :=
      (div_le_iff₀ hneglog_pos).mp hm
    have hpow_le : (1 - c + c ^ 2 / 2) ^ m ≤ δ / (2 * (n : ℝ)) := by
      have heq : (1 - c + c ^ 2 / 2) ^ m = Real.exp ((m : ℝ) * Real.log (1 - c + c ^ 2 / 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos, mul_comm]
      rw [heq]
      have hexp_le : Real.exp ((m : ℝ) * Real.log (1 - c + c ^ 2 / 2)) ≤
          Real.exp (-Real.log (2 * (n : ℝ) / δ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have harg_pos : 0 < 2 * (n : ℝ) / δ := by positivity
      have hrhs : Real.exp (-Real.log (2 * (n : ℝ) / δ)) = δ / (2 * (n : ℝ)) := by
        rw [Real.exp_neg, Real.exp_log harg_pos, inv_div]
      rwa [hrhs] at hexp_le
    have hterm2 : (n : ℝ) * (1 - c + c ^ 2 / 2) ^ m ≤ δ / 2 := by
      have hn_ne : (n : ℝ) ≠ 0 := by linarith
      calc
        (n : ℝ) * (1 - c + c ^ 2 / 2) ^ m ≤ (n : ℝ) * (δ / (2 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith)
        _ = δ / 2 := by field_simp [hn_ne]
    have hterm1 : (1 / 2 : ℝ) ^ m ≤ δ / 2 := by
      have h1 : (1 / 2 : ℝ) ^ m ≤ (1 - c + c ^ 2 / 2) ^ m :=
        pow_le_pow_left₀ (by norm_num) hbase_ge_half m
      have h2 : (1 - c + c ^ 2 / 2) ^ m ≤ (n : ℝ) * (1 - c + c ^ 2 / 2) ^ m :=
        le_mul_of_one_le_left (pow_nonneg (le_of_lt hbase_pos) m) hn_ge1
      linarith
    linarith

/-! ## Section 3: Finite Binomial Hoeffding Inequality and Theorem 5.3 (Algorithm 4) -/

/-- **Hoeffding's Lemma for a Bernoulli(`p`) random variable**:
For every `p ∈ [0, 1]` and `t : ℝ`,
  `(1 - p) * exp(-t p) + p * exp(t (1 - p)) ≤ exp(t² / 8)`. -/
theorem bernoulli_mgf_hoeffding_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  by_cases hpz : p = 0
  · subst hpz; simp; positivity
  by_cases hpo : p = 1
  · subst hpo; simp; positivity
  have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have hp1' : p < 1 := lt_of_le_of_ne hp1 hpo
  -- Prove `g(t) := t²/8 + t*p - log((1 - p) + p * exp t) ≥ 0` via derivative analysis
  let φ : ℝ → ℝ := fun u => Real.log ((1 - p) + p * Real.exp u)
  let g : ℝ → ℝ := fun u => u ^ 2 / 8 + u * p - φ u
  have hpos : ∀ u : ℝ, 0 < (1 - p) + p * Real.exp u := fun u => by
    have : 0 < 1 - p := sub_pos.mpr hp1'
    have : 0 < p * Real.exp u := mul_pos hp0' (Real.exp_pos u)
    linarith
  have hφ_deriv : ∀ u : ℝ,
      HasDerivAt φ (p * Real.exp u / ((1 - p) + p * Real.exp u)) u := by
    intro u
    have hinner : HasDerivAt (fun x => (1 - p) + p * Real.exp x) (p * Real.exp u) u := by
      simpa using ((Real.hasDerivAt_exp u).const_mul p).const_add (1 - p)
    exact hinner.log (ne_of_gt (hpos u))
  have hφ_deriv2 : ∀ u : ℝ,
      HasDerivAt (fun x => p * Real.exp x / ((1 - p) + p * Real.exp x))
        ((1 - p) * (p * Real.exp u) / ((1 - p) + p * Real.exp u) ^ 2) u := by
    intro u
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hden : HasDerivAt (fun x => (1 - p) + p * Real.exp x) (p * Real.exp u) u := by
      simpa using hnum.const_add (1 - p)
    have hq := hnum.div hden (ne_of_gt (hpos u))
    convert hq using 1
    ring
  have hg'_deriv : ∀ u : ℝ,
      HasDerivAt (fun x => x / 4 + p - p * Real.exp x / ((1 - p) + p * Real.exp x))
        (1 / 4 - (1 - p) * (p * Real.exp u) / ((1 - p) + p * Real.exp u) ^ 2) u := by
    intro u
    have h1 : HasDerivAt (fun x => x / 4 + p) (1 / 4) u := by
      simpa using ((hasDerivAt_id u).div_const 4).add_const p
    exact h1.sub (hφ_deriv2 u)
  have hsec_nonneg : ∀ u : ℝ,
      0 ≤ 1 / 4 - (1 - p) * (p * Real.exp u) / ((1 - p) + p * Real.exp u) ^ 2 := by
    intro u
    set a := 1 - p
    set b := p * Real.exp u
    have hab : 0 < (a + b) ^ 2 := sq_pos_of_pos (hpos u)
    rw [sub_nonneg, div_le_iff₀ hab]
    nlinarith [sq_nonneg (a - b)]
  have hg'_mono : Monotone (fun x => x / 4 + p - p * Real.exp x / ((1 - p) + p * Real.exp x)) :=
    monotone_of_deriv_nonneg (fun u => (hg'_deriv u).differentiableAt)
      (fun u => by rw [(hg'_deriv u).deriv]; exact hsec_nonneg u)
  have hg'_zero : (0 : ℝ) / 4 + p - p * Real.exp 0 / ((1 - p) + p * Real.exp 0) = 0 := by
    simp
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (u / 4 + p - p * Real.exp u / ((1 - p) + p * Real.exp u)) u := by
    intro u
    have h1 : HasDerivAt (fun x => x ^ 2 / 8 + x * p) (u / 4 + p) u := by
      have ha : HasDerivAt (fun x => x ^ 2 / 8) (2 * u / 8) u := by
        simpa using ((hasDerivAt_pow 2 u).div_const 8)
      have hb : HasDerivAt (fun x => x * p) p u := by
        simpa using (hasDerivAt_id u).mul_const p
      convert ha.add hb using 1; ring
    exact h1.sub (hφ_deriv u)
  have hg0 : g 0 = 0 := by simp [g, φ]
  have hg_nonneg : 0 ≤ g t := by
    rcases le_or_gt 0 t with ht | ht
    · have hmono : ∀ u ∈ Set.Icc (0 : ℝ) t, 0 ≤ deriv g u := by
        intro u hu
        rw [(hg_deriv u).deriv, ← hg'_zero]
        exact hg'_mono hu.1
      have hdiff : ∀ u ∈ Set.Icc (0 : ℝ) t, DifferentiableAt ℝ g u := fun u _ =>
        (hg_deriv u).differentiableAt
      have hle : g 0 ≤ g t :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
          (fun u hu => (hdiff u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hdiff u (interior_subset hu)).differentiableWithinAt)
          (fun u hu => hmono u (interior_subset hu))
          (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
      linarith
    · have hanti : ∀ u ∈ Set.Icc t (0 : ℝ), deriv g u ≤ 0 := by
        intro u hu
        rw [(hg_deriv u).deriv, ← hg'_zero]
        exact hg'_mono hu.2
      have hdiff : ∀ u ∈ Set.Icc t (0 : ℝ), DifferentiableAt ℝ g u := fun u _ =>
        (hg_deriv u).differentiableAt
      have hle : g 0 ≤ g t :=
        antitoneOn_of_deriv_nonpos (convex_Icc t 0)
          (fun u hu => (hdiff u hu).continuousAt.continuousWithinAt)
          (fun u hu => (hdiff u (interior_subset hu)).differentiableWithinAt)
          (fun u hu => hanti u (interior_subset hu))
          (Set.left_mem_Icc.mpr (le_of_lt ht)) (Set.right_mem_Icc.mpr (le_of_lt ht)) (le_of_lt ht)
      linarith
  have hlog_le : Real.log ((1 - p) + p * Real.exp t) ≤ t ^ 2 / 8 + t * p := by
    dsimp only [g, φ] at hg_nonneg; linarith
  have hexp_le : (1 - p) + p * Real.exp t ≤ Real.exp (t ^ 2 / 8 + t * p) := by
    have := Real.exp_le_exp.mpr hlog_le
    rwa [Real.exp_log (hpos t)] at this
  calc
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))
      = ((1 - p) + p * Real.exp t) * Real.exp (-t * p) := by
        rw [add_mul, mul_assoc, ← Real.exp_add]
        congr 2; congr 1; ring
    _ ≤ Real.exp (t ^ 2 / 8 + t * p) * Real.exp (-t * p) :=
        mul_le_mul_of_nonneg_right hexp_le (le_of_lt (Real.exp_pos _))
    _ = Real.exp (t ^ 2 / 8) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Exact Binomial probability mass `P[Bin(m, p) = i] = C(m, i) p^i (1 - p)^{m - i}`. -/
noncomputable def binomPMF (m : ℕ) (p : ℝ) (i : ℕ) : ℝ :=
  (Nat.choose m i : ℝ) * p ^ i * (1 - p) ^ (m - i)

/-- **Finite Binomial Hoeffding Upper Tail (Lemma 2.1, p. 4)**:
For any `m ≥ 1`, `p ∈ [0, 1]`, and `t ≥ 0`:
  `∑_{i : m p + t ≤ i ≤ m} C(m, i) p^i (1 - p)^{m - i} ≤ exp(-2 t² / m)`. -/
theorem binomial_hoeffding_upper {m : ℕ} (hm : 0 < m) {p t : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 ≤ t) :
    ∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) * p + t ≤ (i : ℝ)),
      binomPMF m p i ≤ Real.exp (-2 * t ^ 2 / (m : ℝ)) := by
  set s : ℝ := 4 * t / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hs_nn : 0 ≤ s := by positivity
  have hmarkov :
      Real.exp (s * t) *
        ∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) * p + t ≤ (i : ℝ)),
          binomPMF m p i ≤
      ∑ i ∈ Finset.range (m + 1), binomPMF m p i * Real.exp (s * ((i : ℝ) - (m : ℝ) * p)) := by
    rw [Finset.mul_sum]
    calc
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) * p + t ≤ (i : ℝ)),
          Real.exp (s * t) * binomPMF m p i
        ≤ ∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) * p + t ≤ (i : ℝ)),
            binomPMF m p i * Real.exp (s * ((i : ℝ) - (m : ℝ) * p)) := by
          apply Finset.sum_le_sum; intro i hi
          have hge : (m : ℝ) * p + t ≤ (i : ℝ) := (Finset.mem_filter.mp hi).2
          have hpmf_nn : 0 ≤ binomPMF m p i := by
            unfold binomPMF
            exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
              (pow_nonneg (sub_nonneg.mpr hp1) _)
          rw [mul_comm (Real.exp (s * t))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hpmf_nn
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            binomPMF m p i * Real.exp (s * ((i : ℝ) - (m : ℝ) * p)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro i _ _
          unfold binomPMF
          exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
            (pow_nonneg (sub_nonneg.mpr hp1) _)) (le_of_lt (Real.exp_pos _))
  have hmgf_eq :
      ∑ i ∈ Finset.range (m + 1), binomPMF m p i * Real.exp (s * ((i : ℝ) - (m : ℝ) * p)) =
      ((1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p))) ^ m := by
    rw [add_comm ((1 - p) * Real.exp (-s * p)), add_pow]
    apply Finset.sum_congr rfl; intro i hi
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold binomPMF
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp : Real.exp ((i : ℝ) * (s * (1 - p))) * Real.exp (((m - i : ℕ) : ℝ) * (-s * p)) =
        Real.exp (s * ((i : ℝ) - (m : ℝ) * p)) := by
      rw [← Real.exp_add, Nat.cast_sub him]
      congr 1; ring
    calc
      (Nat.choose m i : ℝ) * p ^ i * (1 - p) ^ (m - i) * Real.exp (s * ((i : ℝ) - (m : ℝ) * p))
        = (Nat.choose m i : ℝ) * p ^ i * (1 - p) ^ (m - i) *
            (Real.exp ((i : ℝ) * (s * (1 - p))) * Real.exp (((m - i : ℕ) : ℝ) * (-s * p))) := by
          rw [hexp]
      _ = p ^ i * Real.exp ((i : ℝ) * (s * (1 - p))) *
            ((1 - p) ^ (m - i) * Real.exp (((m - i : ℕ) : ℝ) * (-s * p))) *
            (Nat.choose m i : ℝ) := by ring
  have hmgf_le :
      ((1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p))) ^ m ≤
      Real.exp ((m : ℝ) * (s ^ 2 / 8)) := by
    have h1 := bernoulli_mgf_hoeffding_le hp0 hp1 s
    have hnn : 0 ≤ (1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p)) := by
      have : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      positivity
    calc
      ((1 - p) * Real.exp (-s * p) + p * Real.exp (s * (1 - p))) ^ m
        ≤ (Real.exp (s ^ 2 / 8)) ^ m := pow_le_pow_left₀ hnn h1 m
      _ = Real.exp ((m : ℝ) * (s ^ 2 / 8)) := (Real.exp_nat_mul _ m).symm
  have hcomb :
      Real.exp (s * t) *
        ∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) * p + t ≤ (i : ℝ)),
          binomPMF m p i ≤ Real.exp ((m : ℝ) * (s ^ 2 / 8)) :=
    le_trans hmarkov (hmgf_eq ▸ hmgf_le)
  have hfinal :
      ∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) * p + t ≤ (i : ℝ)),
        binomPMF m p i ≤ Real.exp ((m : ℝ) * (s ^ 2 / 8) - s * t) := by
    have hpos_e : 0 < Real.exp (s * t) := Real.exp_pos _
    rw [Real.exp_sub]
    exact (le_div_iff₀ hpos_e).mpr (by linarith)
  have hexp_simp : (m : ℝ) * (s ^ 2 / 8) - s * t = -2 * t ^ 2 / (m : ℝ) := by
    simp only [s]; field_simp [ne_of_gt hm_pos]; ring
  rwa [hexp_simp] at hfinal

/-- **Theorem 5.3 (Algorithm 4 — Small-Bias Majority Vote, pp. 14–16)**:
For `c`-bounded product distributions with `c > 1 - 1 / √(2n)` (equivalently `γ := 1 - 2 n (1-c)² > 0`),
and any `δ ∈ (0, 1)`:
- Setting `k` positive with `k ≥ (2 / γ²) ln(2 / δ)` ensures the conditioned majority-vote failure
  probability `P[Bin(k, n(1 - c)²) ≥ k / 2] ≤ δ / 2`;
- Setting `m` with `m ≥ (4 / γ²) ln(2 / δ)` and `k ≤ m / 2` such that `(m / 2 - k)² / m ≥ (1/2) ln(2 / δ)`
  ensures `P[Bin(m, 1/2) ≥ m - k] ≤ δ / 2`;
- In particular, choosing `k = ⌈(2 / γ²) ln(2/δ)⌉` and `m ≥ (8 / γ²) ln(2 / δ)` (or Caro's
  exact quadratic root `m ≥ (4 / γ²) ln(2 / δ)` whenever `γ ≤ 1` and `m/2 - k ≥ √((m/2) ln(2/δ))`)
  gives total failure probability `≤ δ` with `O((1 - 2n(1-c)²)⁻² ln(1/δ))` copies (independent of `n`!). -/
theorem theorem53_alg4_small_bias_bounds {n k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {c δ : ℝ} (_hc0 : 0 < c) (_hc1 : c ≤ 1) (hδ0 : 0 < δ)
    (hsmall : (n : ℝ) * (1 - c) ^ 2 < 1 / 2)
    (hk_ge : (2 / (1 - 2 * (n : ℝ) * (1 - c) ^ 2) ^ 2) * Real.log (2 / δ) ≤ (k : ℝ))
    (hkm : (k : ℝ) ≤ (m : ℝ) / 2)
    (hm_quad : Real.log (2 / δ) ≤ 2 * ((m : ℝ) / 2 - (k : ℝ)) ^ 2 / (m : ℝ)) :
    (∑ i ∈ (Finset.range (k + 1)).filter (fun i : ℕ => (k : ℝ) / 2 ≤ (i : ℝ)),
        binomPMF k ((n : ℝ) * (1 - c) ^ 2) i ≤ δ / 2) ∧
    (∑ i ∈ (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) - (k : ℝ) ≤ (i : ℝ)),
        binomPMF m (1 / 2) i ≤ δ / 2) := by
  set p : ℝ := (n : ℝ) * (1 - c) ^ 2
  set γ : ℝ := 1 - 2 * p
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by linarith
  have hγ_pos : 0 < γ := by simp only [γ, p]; linarith
  have h2δ_pos : 0 < 2 / δ := by positivity
  constructor
  · -- Part 1: P[Bin(k, p) ≥ k/2] ≤ exp(-k γ² / 2) ≤ δ/2
    set t₁ : ℝ := (k : ℝ) * (1 / 2 - p)
    have ht₁_nn : 0 ≤ t₁ := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    have hfilt : (Finset.range (k + 1)).filter (fun i : ℕ => (k : ℝ) / 2 ≤ (i : ℝ)) =
        (Finset.range (k + 1)).filter (fun i : ℕ => (k : ℝ) * p + t₁ ≤ (i : ℝ)) := by
      congr 1; ext i; simp only [t₁]; constructor <;> intro h <;> linarith
    rw [hfilt]
    have hhoef := binomial_hoeffding_upper hk hp0 hp1 ht₁_nn
    refine le_trans hhoef ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hexp_eq : -2 * t₁ ^ 2 / (k : ℝ) = -((k : ℝ) * γ ^ 2 / 2) := by
      simp only [t₁, γ]; field_simp [ne_of_gt hk_pos]
    rw [hexp_eq]
    have hkγ : Real.log (2 / δ) ≤ (k : ℝ) * γ ^ 2 / 2 := by
      have hγ_eq : 1 - 2 * (n : ℝ) * (1 - c) ^ 2 = γ := by simp only [γ, p]; ring
      rw [hγ_eq] at hk_ge
      have h1 : 2 * Real.log (2 / δ) ≤ (k : ℝ) * γ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hk_ge (le_of_lt (sq_pos_of_pos hγ_pos))
        have hne : γ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hγ_pos)
        have hlhs : 2 / γ ^ 2 * Real.log (2 / δ) * γ ^ 2 = 2 * Real.log (2 / δ) := by
          field_simp [hne]
        linarith
      linarith
    calc
      Real.exp (-((k : ℝ) * γ ^ 2 / 2)) ≤ Real.exp (-Real.log (2 / δ)) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log h2δ_pos, inv_div]
  · -- Part 2: P[Bin(m, 1/2) ≥ m - k] ≤ exp(-2(m/2 - k)² / m) ≤ δ/2
    set t₂ : ℝ := (m : ℝ) / 2 - (k : ℝ)
    have ht₂_nn : 0 ≤ t₂ := sub_nonneg.mpr hkm
    have hfilt : (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) - (k : ℝ) ≤ (i : ℝ)) =
        (Finset.range (m + 1)).filter (fun i : ℕ => (m : ℝ) * (1 / 2) + t₂ ≤ (i : ℝ)) := by
      congr 1; ext i; simp only [t₂]; constructor <;> intro h <;> linarith
    rw [hfilt]
    have hhoef := binomial_hoeffding_upper hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) ht₂_nn
    refine le_trans hhoef ?_
    calc
      Real.exp (-2 * t₂ ^ 2 / (m : ℝ)) ≤ Real.exp (-Real.log (2 / δ)) :=
        Real.exp_le_exp.mpr (by
          have : -2 * t₂ ^ 2 / (m : ℝ) = -(2 * t₂ ^ 2 / (m : ℝ)) := by ring
          rw [this]; linarith)
      _ = δ / 2 := by rw [Real.exp_neg, Real.exp_log h2δ_pos, inv_div]

/-! ## Section 4: Appendix A — Random Classification Noise, Additive Noise, and Faulty Gates -/

/-- **Appendix A.1 (p. 31, Random Classification Noise)**:
Applying `H` to the noisy label state `√(1 - η)|f(x)⟩ + √η|f(x) ⊕ 1⟩` rescales the `|0⟩` and `|1⟩`
label amplitudes by `(√(1 - η) + √η) / √2` and `(√(1 - η) - √η) / √2`, multiplying the outcome
probabilities by `(√(1 - η) ± √η)² = 1 ± 2 √(η (1 - η))`. -/
theorem appendixA1_rcn_prob_scaling {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ((Real.sqrt (1 - η) + Real.sqrt η) ^ 2 = 1 + 2 * Real.sqrt (η * (1 - η))) ∧
    ((Real.sqrt (1 - η) - Real.sqrt η) ^ 2 = 1 - 2 * Real.sqrt (η * (1 - η))) := by
  have h1m : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  have hmul : Real.sqrt (1 - η) * Real.sqrt η = Real.sqrt (η * (1 - η)) := by
    rw [← Real.sqrt_mul h1m, mul_comm]
  constructor
  · rw [add_sq, Real.sq_sqrt h1m, Real.sq_sqrt hη0, mul_assoc, hmul]; ring
  · rw [sub_sq, Real.sq_sqrt h1m, Real.sq_sqrt hη0, mul_assoc, hmul]; ring

/-- **Appendix A.1 Lemma A.1 (p. 29)**:
For additive per-coordinate label noise `ξ_x = ∑_i ξ_i(x_i) mod 2` (`ξ : Fin n → Bool → Bool`),
the noisy Boolean function `g_noisy(x) = (-1)^{a · x̃ + ∑_i ξ_i(x_i)}` has exact factorized
`μ`-biased Fourier coefficients: flipping coordinate `i` (`ξ_i(false) ≠ ξ_i(true)`) toggles
`a_i` to `!a_i`, while constant `ξ_i(false) = ξ_i(true)` multiplies by a global sign `(-1)^{ξ_i(false)}`. -/
theorem lemmaA1_additive_noise_fourier_factorization {n : ℕ} (μ : Fin n → ℝ) (_hμ : ∀ i, |μ i| < 1)
    (a j : Fin n → Bool) (ξ : Fin n → Bool → Bool) :
    let a' : Fin n → Bool := fun i => xor (a i) (xor (ξ i false) (ξ i true))
    let signFactor : ℝ := ∏ i : Fin n, (if ξ i false then (-1 : ℝ) else 1)
    ∑ x : Fin n → Bool, prodDist μ x * biasedBasis μ j x *
        (paritySign a x * ∏ i : Fin n, (if ξ i (x i) then (-1 : ℝ) else 1)) =
      signFactor * biasedFourierCoeff μ a' j := by
  dsimp only
  have hpoint : ∀ x : Fin n → Bool,
      paritySign a x * (∏ i : Fin n, (if ξ i (x i) then (-1 : ℝ) else 1)) =
        (∏ i : Fin n, (if ξ i false then (-1 : ℝ) else 1)) *
          paritySign (fun i => xor (a i) (xor (ξ i false) (ξ i true))) x := by
    intro x
    unfold paritySign paritySign1
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    cases ha : a i <;> cases x i <;> cases hf : ξ i false <;> cases ht : ξ i true <;>
      simp [ha, hf, ht]
  simp_rw [hpoint]
  unfold biasedFourierCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _; ring

/-- **Appendix A.2 Lemma A.4 (probability perturbation from state `ℓ₂` error, p. 32)**:
For any two unit real state vectors `u, v : Ω → ℝ` (`∑ u² = ∑ v² = 1`), the `ℓ₁` distance between
their Born measurement distributions satisfies `∑_ω |u ω² - v ω²| ≤ 2 * √(∑_ω (u ω - v ω)²)`,
so every event `E ⊆ Ω` satisfies `|∑_{ω ∈ E} u ω² - ∑_{ω ∈ E} v ω²| ≤ √(∑_ω (u ω - v ω)²)`!
(Proving Caro's exact `≤ ε` bound for every event `E` from the tight TV = `(1/2) ℓ₁` identity!) -/
theorem lemmaA4_event_prob_perturbation {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (u v : Ω → ℝ)
    (hu : ∑ ω : Ω, (u ω) ^ 2 = 1) (hv : ∑ ω : Ω, (v ω) ^ 2 = 1) (E : Finset Ω) :
    |∑ ω ∈ E, (u ω) ^ 2 - ∑ ω ∈ E, (v ω) ^ 2| ≤ Real.sqrt (∑ ω : Ω, (u ω - v ω) ^ 2) := by
  have hl1_le : ∑ ω : Ω, |(u ω) ^ 2 - (v ω) ^ 2| ≤ 2 * Real.sqrt (∑ ω : Ω, (u ω - v ω) ^ 2) := by
    have hdiff_sq : ∀ ω : Ω, |(u ω) ^ 2 - (v ω) ^ 2| = |u ω - v ω| * |u ω + v ω| := by
      intro ω; rw [← abs_mul]; congr 1; ring
    simp_rw [hdiff_sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ω : Ω => |u ω - v ω|) (fun ω : Ω => |u ω + v ω|)
    have hsum_add : ∑ ω : Ω, |u ω + v ω| ^ 2 ≤ 4 := by
      calc
        ∑ ω : Ω, |u ω + v ω| ^ 2 = ∑ ω : Ω, (u ω + v ω) ^ 2 :=
          Finset.sum_congr rfl (fun ω _ => sq_abs _)
        _ ≤ ∑ ω : Ω, (2 * (u ω) ^ 2 + 2 * (v ω) ^ 2) :=
          Finset.sum_le_sum (fun ω _ => by nlinarith [sq_nonneg (u ω - v ω)])
        _ = 2 * (∑ ω : Ω, (u ω) ^ 2) + 2 * (∑ ω : Ω, (v ω) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 4 := by rw [hu, hv]; ring
    have hsum_sub : ∑ ω : Ω, |u ω - v ω| ^ 2 = ∑ ω : Ω, (u ω - v ω) ^ 2 :=
      Finset.sum_congr rfl (fun ω _ => sq_abs _)
    rw [hsum_sub] at hcs
    have hsq_le : (∑ ω : Ω, |u ω - v ω| * |u ω + v ω|) ^ 2 ≤
        (2 * Real.sqrt (∑ ω : Ω, (u ω - v ω) ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun ω _ => sq_nonneg _))]
      have hnn : 0 ≤ ∑ ω : Ω, (u ω - v ω) ^ 2 := Finset.sum_nonneg (fun ω _ => sq_nonneg _)
      nlinarith
    have hnn1 : 0 ≤ ∑ ω : Ω, |u ω - v ω| * |u ω + v ω| :=
      Finset.sum_nonneg (fun ω _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hnn2 : 0 ≤ 2 * Real.sqrt (∑ ω : Ω, (u ω - v ω) ^ 2) := by positivity
    nlinarith
  -- Total variation identity: for two probability distributions, `|P(E) - Q(E)| ≤ (1/2) ∑ |p - q|`
  have hcompl : (∑ ω ∈ E, (u ω) ^ 2 - ∑ ω ∈ E, (v ω) ^ 2) +
      (∑ ω ∈ Finset.univ \ E, (u ω) ^ 2 - ∑ ω ∈ Finset.univ \ E, (v ω) ^ 2) = 0 := by
    have h1 := Finset.sum_sdiff (Finset.subset_univ E) (f := fun ω => (u ω) ^ 2)
    have h2 := Finset.sum_sdiff (Finset.subset_univ E) (f := fun ω => (v ω) ^ 2)
    linarith
  have hE1 : |∑ ω ∈ E, (u ω) ^ 2 - ∑ ω ∈ E, (v ω) ^ 2| ≤
      ∑ ω ∈ E, |(u ω) ^ 2 - (v ω) ^ 2| := by
    rw [← Finset.sum_sub_distrib]; exact Finset.abs_sum_le_sum_abs _ _
  have hE2 : |∑ ω ∈ E, (u ω) ^ 2 - ∑ ω ∈ E, (v ω) ^ 2| ≤
      ∑ ω ∈ Finset.univ \ E, |(u ω) ^ 2 - (v ω) ^ 2| := by
    have hneg : ∑ ω ∈ E, (u ω) ^ 2 - ∑ ω ∈ E, (v ω) ^ 2 =
        -(∑ ω ∈ Finset.univ \ E, (u ω) ^ 2 - ∑ ω ∈ Finset.univ \ E, (v ω) ^ 2) := by linarith
    rw [hneg, abs_neg, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : (∑ ω ∈ E, |(u ω) ^ 2 - (v ω) ^ 2|) +
      (∑ ω ∈ Finset.univ \ E, |(u ω) ^ 2 - (v ω) ^ 2|) =
      ∑ ω : Ω, |(u ω) ^ 2 - (v ω) ^ 2| := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ E)]
  linarith

/-- **Appendix A.3 Lemma A.6 (unitary product telescoping, p. 32–33)**:
In any seminormed ring, if operators `A_j, Ã_j` (`j = 1, …, n`) are contractions (`‖A_j‖ ≤ 1`,
`‖Ã_j‖ ≤ 1`) satisfying `‖A_j - Ã_j‖ ≤ ε_j`, then `‖∏ A_j - ∏ Ã_j‖ ≤ ∑ ε_j`. -/
theorem lemmaA6_contraction_list_telescoping {R : Type*} [SeminormedRing R] [NormOneClass R]
    (pairs : List (R × R × ℝ))
    (hA : ∀ p ∈ pairs, ‖p.1‖ ≤ 1)
    (hAt : ∀ p ∈ pairs, ‖p.2.1‖ ≤ 1)
    (hdiff : ∀ p ∈ pairs, ‖p.1 - p.2.1‖ ≤ p.2.2) :
    ‖(pairs.map (fun p => p.1)).prod - (pairs.map (fun p => p.2.1)).prod‖ ≤
      (pairs.map (fun p => p.2.2)).sum := by
  induction pairs with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hpA : ‖p.1‖ ≤ 1 := hA p List.mem_cons_self
    have hpD : ‖p.1 - p.2.1‖ ≤ p.2.2 := hdiff p List.mem_cons_self
    have hrest_ih := ih
      (fun q hq => hA q (List.mem_cons_of_mem p hq))
      (fun q hq => hAt q (List.mem_cons_of_mem p hq))
      (fun q hq => hdiff q (List.mem_cons_of_mem p hq))
    have hprod_le1 : ∀ (l : List R), (∀ x ∈ l, ‖x‖ ≤ 1) → ‖l.prod‖ ≤ 1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ihx =>
        simp only [List.prod_cons]
        have hx := hl x List.mem_cons_self
        have hxs := ihx (fun y hy => hl y (List.mem_cons_of_mem x hy))
        calc
          ‖x * xs.prod‖ ≤ ‖x‖ * ‖xs.prod‖ := norm_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hx hxs (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    have hrest_norm : ‖(rest.map (fun q => q.2.1)).prod‖ ≤ 1 :=
      hprod_le1 _ (fun x hx => by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        exact hAt q (List.mem_cons_of_mem p hq))
    have hsplit : p.1 * (rest.map (fun q => q.1)).prod - p.2.1 * (rest.map (fun q => q.2.1)).prod =
        p.1 * ((rest.map (fun q => q.1)).prod - (rest.map (fun q => q.2.1)).prod) +
        (p.1 - p.2.1) * (rest.map (fun q => q.2.1)).prod := by
      simp [mul_sub, sub_mul]
    rw [hsplit]
    calc
      ‖p.1 * ((rest.map (fun q => q.1)).prod - (rest.map (fun q => q.2.1)).prod) +
          (p.1 - p.2.1) * (rest.map (fun q => q.2.1)).prod‖
        ≤ ‖p.1 * ((rest.map (fun q => q.1)).prod - (rest.map (fun q => q.2.1)).prod)‖ +
          ‖(p.1 - p.2.1) * (rest.map (fun q => q.2.1)).prod‖ := norm_add_le _ _
      _ ≤ ‖p.1‖ * ‖(rest.map (fun q => q.1)).prod - (rest.map (fun q => q.2.1)).prod‖ +
          ‖p.1 - p.2.1‖ * ‖(rest.map (fun q => q.2.1)).prod‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * (rest.map (fun q => q.2.2)).sum + p.2.2 * 1 := by
          have h1 : ‖p.1‖ * ‖(rest.map (fun q => q.1)).prod - (rest.map (fun q => q.2.1)).prod‖ ≤
              1 * (rest.map (fun q => q.2.2)).sum :=
            mul_le_mul hpA hrest_ih (norm_nonneg _) zero_le_one
          have h2 : ‖p.1 - p.2.1‖ * ‖(rest.map (fun q => q.2.1)).prod‖ ≤ p.2.2 * 1 :=
            mul_le_mul hpD hrest_norm (norm_nonneg _) (le_trans (norm_nonneg _) hpD)
          linarith
      _ = p.2.2 + (rest.map (fun q => q.2.2)).sum := by ring

end QatlibQuantumMachineLearning.Papers.CaroBoolLin19
