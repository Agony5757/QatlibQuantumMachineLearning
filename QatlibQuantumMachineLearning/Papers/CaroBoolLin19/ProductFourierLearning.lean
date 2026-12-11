module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Quantum Learning Boolean Linear Functions w.r.t. Product Distributions (Caro 2020)

Formalizes the core mathematical results of Matthias C. Caro,
*Quantum learning Boolean linear functions w.r.t. product distributions*
(arXiv:1902.08753v2, Quantum Information Processing 19, 172, 2020):

- **Lemma 4.1**: Closed-form `μ`-biased Fourier coefficients `ĝ_μ^(a)(j)` of Boolean
  linear functions `g^(a)(x) = (-1)^(a · x̃)` and Parseval normalization `∑_j ĝ_μ^(a)(j)² = 1`.
- **Theorem 4.2**: Measurement probabilities of the generalized Bernstein–Vazirani
  subroutine (Algorithm 2), including parts (ii), (iii), (iv), and the union bound (v)
  `≤ ∑_i μ_i² ≤ n (1 - c)²` for `c`-bounded product distributions.
- **Theorem 6.5 (inner-product & Gram structure)**: Exact overlap
  `⟨ψ_a | ψ_b⟩ = (1 + μ^{d_H(a, b)}) / 2` for constant-bias quantum example states.
- **Lemma 6.6 & Corollary 6.7**: Unitary diagonalization of XOR-structured Gram matrices
  `G(a, b) = g(a ⊕ b)` by the Walsh–Hadamard matrix `H` and exact diagonal formula
  `√G(a, a) = (1 / √2^n) ∑_j √ĝ(j)`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.CaroBoolLin19

open Finset

/-- Coordinate-wise sign encoding `x_i ∈ {-1, 1}` corresponding to `x̃_i ∈ {0, 1}`
(where `false` encodes `x_i = +1, x̃_i = 0` and `true` encodes `x_i = -1, x̃_i = 1`). -/
def boolSign (b : Bool) : ℝ :=
  if b then -1 else 1

/-- Single-bit probability mass `D_μ(b) = (1 + μ) / 2` for `b = false` (`x = +1`) and
`(1 - μ) / 2` for `b = true` (`x = -1`). -/
noncomputable def bitProb (μ : ℝ) (b : Bool) : ℝ :=
  if b then (1 - μ) / 2 else (1 + μ) / 2

/-- Product probability distribution `D_μ(x) = ∏_i D_{μ_i}(x_i)` over `{0, 1}^n`. -/
noncomputable def prodDist {n : ℕ} (μ : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, bitProb (μ i) (x i)

/-- Single-bit `μ`-biased orthonormal Fourier basis function `φ_{μ, j}(x)`:
`φ_{μ, 0}(x) = 1` and `φ_{μ, 1}(x) = (x - μ) / √(1 - μ²)`. -/
noncomputable def biasedBasis1 (μ : ℝ) (j b : Bool) : ℝ :=
  if j then (boolSign b - μ) / Real.sqrt (1 - μ ^ 2) else 1

/-- Multi-bit `μ`-biased Fourier basis function `φ_{μ, j}(x) = ∏_i φ_{μ_i, j_i}(x_i)`. -/
noncomputable def biasedBasis {n : ℕ} (μ : Fin n → ℝ) (j x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, biasedBasis1 (μ i) (j i) (x i)

/-- Single-bit linear parity factor `(-1)^(a_i ∧ x_i)`. -/
def paritySign1 (a b : Bool) : ℝ :=
  if a && b then -1 else 1

/-- Boolean linear function `g^(a)(x) = (-1)^(a · x̃) = ∏_i (-1)^(a_i ∧ x_i)`. -/
def paritySign {n : ℕ} (a x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, paritySign1 (a i) (x i)

/-- Boolean inner product `a · x̃ mod 2` evaluated as a `Bool`. -/
def parityBit {n : ℕ} (a x : Fin n → Bool) : Bool :=
  (Finset.univ.filter (fun i : Fin n => a i && x i)).card % 2 == 1

/-- Bitwise XOR on `{0, 1}^n`. -/
def xorVec {n : ℕ} (a b : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (a i) (b i)

/-- Hamming distance `d_H(a, b) = |{i | a_i ≠ b_i}|`. -/
def hammingDist {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).card

/-- Single-bit `μ`-biased Fourier coefficient formula from Lemma 4.1 (`n = 1`). -/
noncomputable def biasedCoeff1 (μ : ℝ) (a j : Bool) : ℝ :=
  if a then (if j then Real.sqrt (1 - μ ^ 2) else μ) else (if j then 0 else 1)

/-- The `μ`-biased Fourier coefficient `ĝ_μ^(a)(j) = E_{D_μ}[g^(a)(x) φ_{μ, j}(x)]`. -/
noncomputable def biasedFourierCoeff {n : ℕ} (μ : Fin n → ℝ) (a j : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool, prodDist μ x * biasedBasis μ j x * paritySign a x

/-- Conditional outcome probability `P[j_1 ... j_n = j | j_{n+1} = 1] = ĝ_μ^(a)(j)²`
for Algorithm 2 (Theorem 4.2). -/
noncomputable def bvCondProb {n : ℕ} (μ : Fin n → ℝ) (a j : Fin n → Bool) : ℝ :=
  (biasedFourierCoeff μ a j) ^ 2

/-- Quantum example state overlap `⟨ψ_a | ψ_b⟩ = P_{D_μ}[f^(a)(x) = f^(b)(x)]`
under constant bias `μ`. -/
noncomputable def exampleOverlap {n : ℕ} (μ : ℝ) (a b : Fin n → Bool) : ℝ :=
  ∑ x : Fin n → Bool,
    prodDist (fun _ => μ) x * (if parityBit a x = parityBit b x then (1 : ℝ) else 0)

/-- Normalized Walsh–Hadamard matrix `H(a, b) = (-1)^(a · b) / √(2^n)` on `{0, 1}^n`. -/
noncomputable def walshHadamard (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun a b => paritySign a b / Real.sqrt ((2 : ℝ) ^ n)

/-- XOR-structured Gram matrix `G(a, b) = g(a ⊕ b)` from Lemma 6.6. -/
def xorMatrix {n : ℕ} (g : (Fin n → Bool) → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  Matrix.of fun a b => g (xorVec a b)

/-- Unbiased Fourier coefficient `ĝ(a) = (1 / 2^n) ∑_x g(x) (-1)^(a · x)`. -/
noncomputable def unbiasedFourier {n : ℕ} (g : (Fin n → Bool) → ℝ) (a : Fin n → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ n) * ∑ x : Fin n → Bool, g x * paritySign a x

/-- Product-distribution normalization: `∑_x D_μ(x) = 1`. -/
theorem prodDist_sum_eq_one {n : ℕ} (μ : Fin n → ℝ) :
    ∑ x : Fin n → Bool, prodDist μ x = 1 := by
  unfold prodDist
  rw [← Fintype.prod_sum (fun i b => bitProb (μ i) b)]
  refine Finset.prod_eq_one fun i _ => ?_
  simp [bitProb]
  ring

private theorem sum_bool_factor {n : ℕ} (f : Fin n → Bool → ℝ) :
    ∑ x : Fin n → Bool, ∏ i : Fin n, f i (x i) = ∏ i : Fin n, (f i true + f i false) := by
  rw [← Fintype.prod_sum f]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool]

private theorem biasedCoeff1_eq_sum {μ : ℝ} (hμ : |μ| < 1) (a j : Bool) :
    bitProb μ true * biasedBasis1 μ j true * paritySign1 a true +
      bitProb μ false * biasedBasis1 μ j false * paritySign1 a false =
      biasedCoeff1 μ a j := by
  have hpos : 0 < 1 - μ ^ 2 := by
    have hsq : μ ^ 2 < 1 := by nlinarith [abs_lt.mp hμ]
    linarith
  have hsqrt_ne : Real.sqrt (1 - μ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  cases a <;> cases j <;>
    simp only [bitProb, biasedBasis1, boolSign, paritySign1, biasedCoeff1, Bool.false_and,
      Bool.true_and, ↓reduceIte, Bool.false_eq_true]
  · ring
  · field_simp [hsqrt_ne]
    ring
  · ring
  · field_simp [hsqrt_ne]
    have hsq : Real.sqrt (1 - μ ^ 2) ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt hpos.le
    nlinarith

/-- **Lemma 4.1 (factorized form, PDF p. 9)**: For any `a, j ∈ {0, 1}^n` and
`μ ∈ (-1, 1)^n`, the `μ`-biased Fourier coefficient of `g^(a)` equals the coordinate
product `∏_i biasedCoeff1 (μ_i) (a_i) (j_i)`. -/
theorem lemma41_biased_fourier_coeff {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a j : Fin n → Bool) :
    biasedFourierCoeff μ a j = ∏ i : Fin n, biasedCoeff1 (μ i) (a i) (j i) := by
  unfold biasedFourierCoeff prodDist biasedBasis paritySign
  have hrew : ∀ x : Fin n → Bool,
      (∏ i, bitProb (μ i) (x i)) * (∏ i, biasedBasis1 (μ i) (j i) (x i)) *
        (∏ i, paritySign1 (a i) (x i)) =
      ∏ i, bitProb (μ i) (x i) * biasedBasis1 (μ i) (j i) (x i) * paritySign1 (a i) (x i) := by
    intro x
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hrew]
  rw [sum_bool_factor (fun i b => bitProb (μ i) b * biasedBasis1 (μ i) (j i) b * paritySign1 (a i) b)]
  refine Finset.prod_congr rfl fun i _ => biasedCoeff1_eq_sum (hμ i) (a i) (j i)

/-- **Lemma 4.1(i) (PDF p. 9)**: If some coordinate satisfies `a_i = 0` and `j_i = 1`,
then `ĝ_μ^(a)(j) = 0`. -/
theorem lemma41_part_i {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a j : Fin n → Bool) (h : ∃ i, a i = false ∧ j i = true) :
    biasedFourierCoeff μ a j = 0 := by
  rw [lemma41_biased_fourier_coeff μ hμ a j]
  rcases h with ⟨i, ha, hj⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [biasedCoeff1, ha, hj]

/-- **Lemma 4.1(ii) (PDF p. 9)**: If `a_i = 0 → j_i = 0` for every coordinate `i`, then
`ĝ_μ^(a)(j) = (∏_{a_i=1, j_i=0} μ_i) (∏_{a_i=1, j_i=1} √(1 - μ_i²))`. -/
theorem lemma41_part_ii {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a j : Fin n → Bool) (h : ∀ i, a i = false → j i = false) :
    biasedFourierCoeff μ a j =
      (∏ i ∈ Finset.univ.filter (fun i => a i = true ∧ j i = false), μ i) *
      (∏ i ∈ Finset.univ.filter (fun i => a i = true ∧ j i = true),
        Real.sqrt (1 - (μ i) ^ 2)) := by
  rw [lemma41_biased_fourier_coeff μ hμ a j]
  have hsplit : (∏ i : Fin n, biasedCoeff1 (μ i) (a i) (j i)) =
      (∏ i ∈ Finset.univ.filter (fun i => a i = true), biasedCoeff1 (μ i) (a i) (j i)) *
      (∏ i ∈ Finset.univ.filter (fun i => a i ≠ true), biasedCoeff1 (μ i) (a i) (j i)) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit]
  have hzero_part :
      ∏ i ∈ Finset.univ.filter (fun i => a i ≠ true), biasedCoeff1 (μ i) (a i) (j i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have ha : a i = false := by
      simpa using (Finset.mem_filter.mp hi).2
    have hj : j i = false := h i ha
    simp [biasedCoeff1, ha, hj]
  rw [hzero_part, mul_one]
  have hone_split :
      ∏ i ∈ Finset.univ.filter (fun i => a i = true), biasedCoeff1 (μ i) (a i) (j i) =
      (∏ i ∈ (Finset.univ.filter (fun i => a i = true)).filter (fun i => j i = false),
        biasedCoeff1 (μ i) (a i) (j i)) *
      (∏ i ∈ (Finset.univ.filter (fun i => a i = true)).filter (fun i => j i ≠ false),
        biasedCoeff1 (μ i) (a i) (j i)) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hone_split]
  congr 1
  · rw [Finset.filter_filter]
    refine Finset.prod_congr rfl fun i hi => ?_
    rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hj⟩
    simp [biasedCoeff1, ha, hj]
  · rw [Finset.filter_filter]
    have hfilt : Finset.univ.filter (fun i : Fin n => a i = true ∧ j i ≠ false) =
        Finset.univ.filter (fun i : Fin n => a i = true ∧ j i = true) := by
      ext i
      cases j i <;> simp
    rw [hfilt]
    refine Finset.prod_congr rfl fun i hi => ?_
    rcases (Finset.mem_filter.mp hi).2 with ⟨ha, hj⟩
    simp [biasedCoeff1, ha, hj]

/-- **Parseval normalization for `μ`-biased Fourier coefficients**:
`∑_j ĝ_μ^(a)(j)² = 1`. -/
theorem biased_fourier_parseval_sq_sum {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) :
    ∑ j : Fin n → Bool, bvCondProb μ a j = 1 := by
  unfold bvCondProb
  simp_rw [lemma41_biased_fourier_coeff μ hμ a, ← Finset.prod_pow]
  rw [sum_bool_factor (fun i b => biasedCoeff1 (μ i) (a i) b ^ 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  have hpos : 0 ≤ 1 - (μ i) ^ 2 := by
    have hsq : (μ i) ^ 2 < 1 := by nlinarith [abs_lt.mp (hμ i)]
    linarith
  cases ha : a i
  · simp [biasedCoeff1]
  · simp only [biasedCoeff1, ↓reduceIte, Bool.false_eq_true]
    rw [Real.sq_sqrt hpos]
    ring

/-- **Theorem 4.2(ii) (PDF p. 10)**: The conditional probability of recovering the exact
secret string `a` given `j_{n+1} = 1` is `∏_{i : a_i = 1} (1 - μ_i²)`. -/
theorem theorem42_part_ii_exact_prob {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) :
    bvCondProb μ a a = ∏ i ∈ Finset.univ.filter (fun i => a i = true), (1 - (μ i) ^ 2) := by
  unfold bvCondProb
  rw [lemma41_biased_fourier_coeff μ hμ a a, ← Finset.prod_pow]
  have hsplit : (∏ i : Fin n, biasedCoeff1 (μ i) (a i) (a i) ^ 2) =
      (∏ i ∈ Finset.univ.filter (fun i => a i = true), biasedCoeff1 (μ i) (a i) (a i) ^ 2) *
      (∏ i ∈ Finset.univ.filter (fun i => a i ≠ true), biasedCoeff1 (μ i) (a i) (a i) ^ 2) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i => a i ≠ true),
      biasedCoeff1 (μ i) (a i) (a i) ^ 2 = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have ha : a i = false := by simpa using (Finset.mem_filter.mp hi).2
    simp [biasedCoeff1, ha]
  rw [h1, mul_one]
  refine Finset.prod_congr rfl fun i hi => ?_
  have ha : a i = true := (Finset.mem_filter.mp hi).2
  have hpos : 0 ≤ 1 - (μ i) ^ 2 := by
    have hsq : (μ i) ^ 2 < 1 := by nlinarith [abs_lt.mp (hμ i)]
    linarith
  simp only [biasedCoeff1, ha, ↓reduceIte]
  exact Real.sq_sqrt hpos

/-- **Theorem 4.2(iv) (PDF p. 10)**: Algorithm 2 never flips a zero bit of `a` to one
when `j_{n+1} = 1` (`P[∃ i, a_i = 0 ∧ j_i = 1 | j_{n+1} = 1] = 0`). -/
theorem theorem42_part_iv_no_false_positives {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => ∃ i, a i = false ∧ j i = true),
      bvCondProb μ a j = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  unfold bvCondProb
  rw [lemma41_part_i μ hμ a j (Finset.mem_filter.mp hj).2]
  norm_num

private theorem bvCondProb_nonneg {n : ℕ} (μ : Fin n → ℝ) (a j : Fin n → Bool) :
    0 ≤ bvCondProb μ a j :=
  sq_nonneg _

private theorem bvCondProb_marginal_false {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) (i₀ : Fin n) (ha₀ : a i₀ = true) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => j i₀ = false), bvCondProb μ a j =
      (μ i₀) ^ 2 := by
  let f : Fin n → Bool → ℝ := fun i b =>
    if i = i₀ then (if b = false then biasedCoeff1 (μ i) (a i) b ^ 2 else 0)
    else biasedCoeff1 (μ i) (a i) b ^ 2
  have hmatch :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => j i₀ = false), bvCondProb μ a j =
      ∑ j : Fin n → Bool, ∏ i : Fin n, f i (j i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hji : j i₀ = false
    · simp only [hji, ↓reduceIte, bvCondProb, lemma41_biased_fourier_coeff μ hμ a j,
        ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [f]
      split_ifs with h1 h2
      · rfl
      · exfalso; exact h2 (h1 ▸ hji)
      · rfl
    · simp only [hji]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [f, hji]
  rw [hmatch, sum_bool_factor]
  have hprod : ∏ i : Fin n, (f i true + f i false) =
      (f i₀ true + f i₀ false) *
      ∏ i ∈ Finset.univ.erase i₀, (f i true + f i false) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i true + f i false) (Finset.mem_univ i₀)]
  rw [hprod]
  have hrest : ∏ i ∈ Finset.univ.erase i₀, (f i true + f i false) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hpos : 0 ≤ 1 - (μ i) ^ 2 := by
      have hsq : (μ i) ^ 2 < 1 := by nlinarith [abs_lt.mp (hμ i)]
      linarith
    simp only [f, hne, ↓reduceIte]
    cases ha : a i
    · simp [biasedCoeff1]
    · simp only [biasedCoeff1, ↓reduceIte, Bool.false_eq_true]
      rw [Real.sq_sqrt hpos]
      ring
  rw [hrest, mul_one]
  simp [f, biasedCoeff1, ha₀]

/-- **Theorem 4.2(v) (PDF p. 10)**: The probability that some `1`-bit of `a` is missed in
Algorithm 2 is bounded by `∑_i μ_i²`. -/
theorem theorem42_part_v_false_negative_bound {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (a : Fin n → Bool) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => ∃ i, a i = true ∧ j i = false),
      bvCondProb μ a j ≤ ∑ i : Fin n, (μ i) ^ 2 := by
  have hstep1 :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => ∃ i, a i = true ∧ j i = false),
        bvCondProb μ a j ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => a i = true),
        ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => j i = false),
          bvCondProb μ a j := by
    have hrew_rhs :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => a i = true),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => j i = false),
            bvCondProb μ a j =
        ∑ j : Fin n → Bool,
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => a i = true),
            if j i = false then bvCondProb μ a j else 0 := by
      simp_rw [Finset.sum_filter (s := (Finset.univ : Finset (Fin n → Bool)))]
      rw [Finset.sum_comm]
    rw [hrew_rhs, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h
    · rcases h with ⟨i₀, ha₀, hj₀⟩
      calc
        bvCondProb μ a j = (if j i₀ = false then bvCondProb μ a j else 0) := by simp [hj₀]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => a i = true),
              if j i = false then bvCondProb μ a j else 0 := by
          refine Finset.single_le_sum
            (f := fun i : Fin n => if j i = false then bvCondProb μ a j else 0)
            (fun i _ => ?_) (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ha₀⟩)
          split_ifs
          · exact bvCondProb_nonneg μ a j
          · exact le_rfl
    · refine Finset.sum_nonneg fun i _ => ?_
      split_ifs
      · exact bvCondProb_nonneg μ a j
      · exact le_rfl
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => ∃ i, a i = true ∧ j i = false),
        bvCondProb μ a j
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => a i = true),
          ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => j i = false),
            bvCondProb μ a j := hstep1
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => a i = true), (μ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi =>
        bvCondProb_marginal_false μ hμ a i (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin n, (μ i) ^ 2 := by
      refine Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg (μ i)

/-- **Theorem 4.2(v) `c`-bounded corollary (PDF p. 10)**: If `D_μ` is `c`-bounded
(`∀ i, |μ_i| ≤ 1 - c`), the false-negative probability is at most `n (1 - c)²`. -/
theorem theorem42_part_v_c_bounded {n : ℕ} (μ : Fin n → ℝ) (hμ : ∀ i, |μ i| < 1)
    (c : ℝ) (hc : ∀ i, |μ i| ≤ 1 - c) (a : Fin n → Bool) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => ∃ i, a i = true ∧ j i = false),
      bvCondProb μ a j ≤ (n : ℝ) * (1 - c) ^ 2 := by
  calc
    ∑ j ∈ Finset.univ.filter (fun j : Fin n → Bool => ∃ i, a i = true ∧ j i = false),
        bvCondProb μ a j
      ≤ ∑ i : Fin n, (μ i) ^ 2 := theorem42_part_v_false_negative_bound μ hμ a
    _ ≤ ∑ _i : Fin n, (1 - c) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : |μ i| ≤ 1 - c := hc i
      have hnonneg : 0 ≤ 1 - c := le_trans (abs_nonneg (μ i)) h1
      have hsq : |μ i| ^ 2 ≤ (1 - c) ^ 2 := by nlinarith [abs_nonneg (μ i)]
      rwa [sq_abs] at hsq
    _ = (n : ℝ) * (1 - c) ^ 2 := by simp

private theorem paritySign_mul {n : ℕ} (a b x : Fin n → Bool) :
    paritySign a x * paritySign b x = paritySign (xorVec a b) x := by
  unfold paritySign xorVec
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases a i <;> cases b i <;> cases x i <;> simp [paritySign1]

private theorem paritySign_eq_neg_one_pow_card {n : ℕ} (a x : Fin n → Bool) :
    paritySign a x = (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => a i && x i)).card := by
  unfold paritySign
  have hsplit :
      (∏ i : Fin n, paritySign1 (a i) (x i)) =
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => a i && x i), paritySign1 (a i) (x i)) *
      (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(a i && x i)), paritySign1 (a i) (x i)) := by
    rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hsplit]
  have h1 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => a i && x i), paritySign1 (a i) (x i) =
      (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n => a i && x i)).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hax : (a i && x i) = true := (Finset.mem_filter.mp hi).2
    simp [paritySign1, hax]
  have h2 :
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬(a i && x i)), paritySign1 (a i) (x i) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hax : (a i && x i) = false := by simpa using (Finset.mem_filter.mp hi).2
    simp [paritySign1, hax]
  rw [h1, h2, mul_one]

private theorem paritySign_eq_parityBit {n : ℕ} (a x : Fin n → Bool) :
    paritySign a x = if parityBit a x then -1 else 1 := by
  rw [paritySign_eq_neg_one_pow_card]
  unfold parityBit
  set m := (Finset.univ.filter (fun i : Fin n => a i && x i)).card
  rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hmod : m % 2 = 0 := by omega
    rw [hmod]
    simp only [Nat.zero_ne_one, beq_iff_eq, ↓reduceIte]
    rw [hk, ← two_mul, pow_mul]
    norm_num
  · have hmod : m % 2 = 1 := by omega
    rw [hmod]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hk, pow_succ, pow_mul]
    norm_num

private theorem indicator_eq_paritySign_avg {n : ℕ} (a b x : Fin n → Bool) :
    (if parityBit a x = parityBit b x then (1 : ℝ) else 0) =
      (1 + paritySign (xorVec a b) x) / 2 := by
  rw [← paritySign_mul, paritySign_eq_parityBit a x, paritySign_eq_parityBit b x]
  cases parityBit a x <;> cases parityBit b x <;> norm_num

/-- **Theorem 6.5 (Gram overlap identity, PDF p. 20)**: Under constant bias `μ`, the
overlap between quantum example states `|ψ_a⟩` and `|ψ_b⟩` equals
`⟨ψ_a | ψ_b⟩ = (1 + μ^{d_H(a, b)}) / 2`. -/
theorem theorem65_example_inner_product {n : ℕ} (μ : ℝ) (a b : Fin n → Bool) :
    exampleOverlap μ a b = (1 + μ ^ hammingDist a b) / 2 := by
  unfold exampleOverlap
  simp_rw [indicator_eq_paritySign_avg]
  have hsum :
      ∑ x : Fin n → Bool, prodDist (fun _ => μ) x * ((1 + paritySign (xorVec a b) x) / 2) =
      (∑ x : Fin n → Bool, prodDist (fun _ => μ) x +
        ∑ x : Fin n → Bool, prodDist (fun _ => μ) x * paritySign (xorVec a b) x) / 2 := by
    rw [add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, prodDist_sum_eq_one]
  have hprod :
      ∑ x : Fin n → Bool, prodDist (fun _ => μ) x * paritySign (xorVec a b) x =
      μ ^ hammingDist a b := by
    unfold prodDist paritySign
    have hmul : ∀ x : Fin n → Bool,
        (∏ i : Fin n, bitProb μ (x i)) * (∏ i : Fin n, paritySign1 (xorVec a b i) (x i)) =
        ∏ i : Fin n, bitProb μ (x i) * paritySign1 (xorVec a b i) (x i) :=
      fun x => (Finset.prod_mul_distrib).symm
    simp_rw [hmul]
    rw [sum_bool_factor (fun i s => bitProb μ s * paritySign1 (xorVec a b i) s)]
    have hcoord : ∀ i : Fin n,
        bitProb μ true * paritySign1 (xorVec a b i) true +
          bitProb μ false * paritySign1 (xorVec a b i) false =
        if a i ≠ b i then μ else 1 := by
      intro i
      unfold xorVec
      cases a i <;> cases b i <;> simp [bitProb, paritySign1] <;> ring
    simp_rw [hcoord]
    unfold hammingDist
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [hprod]

private theorem paritySign_comm {n : ℕ} (a b : Fin n → Bool) :
    paritySign a b = paritySign b a := by
  unfold paritySign
  refine Finset.prod_congr rfl fun i _ => by
    cases a i <;> cases b i <;> simp [paritySign1]

private theorem paritySign_xor_right {n : ℕ} (a b c : Fin n → Bool) :
    paritySign a (xorVec b c) = paritySign a b * paritySign a c := by
  rw [paritySign_comm a (xorVec b c), ← paritySign_mul, paritySign_comm b a, paritySign_comm c a]

private theorem xorVec_self {n : ℕ} (a : Fin n → Bool) : xorVec a a = fun _ => false := by
  ext i; simp [xorVec]

private theorem xorVec_involutive {n : ℕ} (a b : Fin n → Bool) : xorVec (xorVec a b) b = a := by
  ext i; unfold xorVec; cases a i <;> cases b i <;> rfl

private theorem sum_paritySign {n : ℕ} (c : Fin n → Bool) :
    ∑ x : Fin n → Bool, paritySign c x = if c = fun _ => false then (2 : ℝ) ^ n else 0 := by
  unfold paritySign
  rw [sum_bool_factor]
  by_cases hc : c = fun _ => false
  · subst hc
    simp only [↓reduceIte, paritySign1, Bool.false_and, Bool.false_eq_true]
    norm_num
  · simp only [hc, ↓reduceIte]
    have hex : ∃ i : Fin n, c i = true := by
      by_contra hall
      apply hc
      ext i
      cases hci : c i
      · rfl
      · exfalso; exact hall ⟨i, hci⟩
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [paritySign1, hi]

private theorem sum_paritySign_mul {n : ℕ} (a b : Fin n → Bool) :
    ∑ x : Fin n → Bool, paritySign a x * paritySign b x = if a = b then (2 : ℝ) ^ n else 0 := by
  simp_rw [paritySign_mul]
  rw [sum_paritySign]
  by_cases hab : a = b
  · subst hab; simp [xorVec_self]
  · have hne : xorVec a b ≠ fun _ => false := by
      intro h
      apply hab
      ext i
      have hi := congrFun h i
      cases ha : a i <;> cases hb : b i <;> simp [xorVec, ha, hb] at hi ⊢
    simp [hab, hne]

/-- Orthogonality and involution of the normalized Walsh–Hadamard matrix: `H * H = 1`. -/
theorem walshHadamard_mul_self (n : ℕ) :
    walshHadamard n * walshHadamard n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  simp only [walshHadamard, Matrix.of_apply]
  have hrew :
      ∑ x : Fin n → Bool,
        (paritySign a x / Real.sqrt ((2 : ℝ) ^ n)) *
        (paritySign x b / Real.sqrt ((2 : ℝ) ^ n)) =
      (∑ x : Fin n → Bool, paritySign a x * paritySign b x) / (2 : ℝ) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [paritySign_comm x b, div_mul_div_comm, Real.mul_self_sqrt hpos.le]
  rw [hrew, sum_paritySign_mul]
  split_ifs
  · exact div_self hpos.ne'
  · exact zero_div _

/-- **Lemma 6.6 (PDF pp. 19-20)**: Any XOR-structured matrix `G(a, b) = g(a ⊕ b)` is
unitarily diagonalized by the Walsh–Hadamard matrix `H`, with eigenvalues
`(H G H)(a, b) = 2^n ĝ(a) δ_{a, b}`. -/
theorem lemma66_hadamard_diagonalizes_xor_matrix {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (a b : Fin n → Bool) :
    (walshHadamard n * xorMatrix g * walshHadamard n) a b =
      if a = b then (2 : ℝ) ^ n * unbiasedFourier g a else 0 := by
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, walshHadamard, xorMatrix, Matrix.of_apply]
  have hstep1 :
      ∑ y : Fin n → Bool,
        (∑ x : Fin n → Bool,
          (paritySign a x / Real.sqrt ((2 : ℝ) ^ n)) * g (xorVec x y)) *
        (paritySign y b / Real.sqrt ((2 : ℝ) ^ n)) =
      (1 / (2 : ℝ) ^ n) *
      ∑ y : Fin n → Bool, ∑ x : Fin n → Bool,
        g (xorVec x y) * paritySign a x * paritySign b y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [paritySign_comm y b]
    have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt hpos.le
    calc
      paritySign a x / Real.sqrt ((2 : ℝ) ^ n) * g (xorVec x y) *
          (paritySign b y / Real.sqrt ((2 : ℝ) ^ n))
        = (g (xorVec x y) * paritySign a x * paritySign b y) /
          (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n)) := by ring
      _ = 1 / (2 : ℝ) ^ n * (g (xorVec x y) * paritySign a x * paritySign b y) := by
          rw [hsq]; ring
  rw [hstep1]
  -- Substitute z = xorVec x y for fixed y
  have hsubst : ∀ y : Fin n → Bool,
      ∑ x : Fin n → Bool, g (xorVec x y) * paritySign a x * paritySign b y =
      (∑ z : Fin n → Bool, g z * paritySign a z) * (paritySign a y * paritySign b y) := by
    intro y
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => xorVec x y
        invFun := fun z => xorVec z y
        left_inv := fun x => xorVec_involutive x y
        right_inv := fun z => xorVec_involutive z y }
    rw [← Equiv.sum_comp e.symm]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    change g (xorVec (xorVec z y) y) * paritySign a (xorVec z y) * paritySign b y = _
    rw [xorVec_involutive, paritySign_xor_right]
    ring
  simp_rw [hsubst]
  rw [← Finset.mul_sum, sum_paritySign_mul]
  unfold unbiasedFourier
  split_ifs
  · field_simp [hpos.ne']
  · ring

/-- **Corollary 6.7 (PDF p. 20)**: When `G(a, b) = g(a ⊕ b)` has nonnegative unbiased
Fourier coefficients `ĝ(j) ≥ 0`, its positive semidefinite matrix square root
`S = H diag(√(2^n ĝ(j))) H` satisfies `S * S = G` and has constant diagonal entries
`S(a, a) = (1 / √(2^n)) ∑_j √ĝ(j)`. -/
theorem corollary67_xor_matrix_sqrt_diag {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (hg : ∀ j, 0 ≤ unbiasedFourier g j) :
    let S : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      walshHadamard n *
        Matrix.diagonal (fun j => Real.sqrt ((2 : ℝ) ^ n * unbiasedFourier g j)) *
      walshHadamard n
    S * S = xorMatrix g ∧
      ∀ a : Fin n → Bool,
        S a a = (1 / Real.sqrt ((2 : ℝ) ^ n)) *
          ∑ j : Fin n → Bool, Real.sqrt (unbiasedFourier g j) := by
  intro S
  have hpos : 0 < (2 : ℝ) ^ n := by positivity
  have hH2 : walshHadamard n * walshHadamard n = 1 := walshHadamard_mul_self n
  constructor
  · -- Show S * S = xorMatrix g
    let D : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
      Matrix.diagonal (fun j => Real.sqrt ((2 : ℝ) ^ n * unbiasedFourier g j))
    have hdiag : D * D = Matrix.diagonal (fun j => (2 : ℝ) ^ n * unbiasedFourier g j) := by
      dsimp only [D]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext j
      exact Real.mul_self_sqrt (mul_nonneg hpos.le (hg j))
    have hS2 : S * S =
        walshHadamard n *
          Matrix.diagonal (fun j => (2 : ℝ) ^ n * unbiasedFourier g j) *
        walshHadamard n := by
      change (walshHadamard n * D * walshHadamard n) *
        (walshHadamard n * D * walshHadamard n) = _
      calc
        walshHadamard n * D * walshHadamard n * (walshHadamard n * D * walshHadamard n)
          = walshHadamard n * D * (walshHadamard n * walshHadamard n) * D * walshHadamard n := by
            simp only [Matrix.mul_assoc]
        _ = walshHadamard n * (D * D) * walshHadamard n := by
            rw [hH2, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hdiag]
    rw [hS2]
    have hGdiag :
        walshHadamard n * xorMatrix g * walshHadamard n =
        Matrix.diagonal (fun j => (2 : ℝ) ^ n * unbiasedFourier g j) := by
      ext a b
      rw [lemma66_hadamard_diagonalizes_xor_matrix, Matrix.diagonal_apply]
    rw [← hGdiag]
    calc
      walshHadamard n * (walshHadamard n * xorMatrix g * walshHadamard n) * walshHadamard n
        = (walshHadamard n * walshHadamard n) * xorMatrix g *
            (walshHadamard n * walshHadamard n) := by
          simp only [Matrix.mul_assoc]
      _ = xorMatrix g := by rw [hH2, Matrix.one_mul, Matrix.mul_one]
  · -- Compute diagonal entry S a a
    intro a
    dsimp only [S]
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, walshHadamard, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp2 : paritySign a j * paritySign j a = 1 := by
      rw [paritySign_comm j a, paritySign_mul, xorVec_self]
      unfold paritySign
      exact Finset.prod_eq_one fun i _ => by simp [paritySign1]
    rw [Real.sqrt_mul hpos.le]
    have hsq_pos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr hpos
    calc
      paritySign a j / Real.sqrt ((2 : ℝ) ^ n) *
          (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (unbiasedFourier g j)) *
          (paritySign j a / Real.sqrt ((2 : ℝ) ^ n))
        = (paritySign a j * paritySign j a) *
          (Real.sqrt ((2 : ℝ) ^ n) / Real.sqrt ((2 : ℝ) ^ n)) *
          (1 / Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (unbiasedFourier g j)) := by ring
      _ = 1 / Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt (unbiasedFourier g j) := by
          rw [hp2, div_self hsq_pos.ne', one_mul, one_mul]

end QatlibQuantumMachineLearning.Papers.CaroBoolLin19
