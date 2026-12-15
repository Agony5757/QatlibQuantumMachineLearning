module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Quantum Statistical Query Fourier Estimation and Uniform-Distribution Learning

Formalizes Sections 2 and 4 of Arunachalam, Grilo, and Yuen ("Quantum Statistical Query Learning",
arXiv:2002.08240v2, pp. 4 and 8–12):
- Boolean Fourier analysis (`chi`, `fourierCoeff`, `influence`, Parseval/Plancherel identities);
- Lemma 4.1 (exact `(1/2)` factor on `M'_T = H^{⊗(n+1)} (P_T ⊗ |1⟩⟨1|) H^{⊗(n+1)}`, confirmed
  erratum `e001`, and both exact 1-query repairs via `2 M'_T - I` and tolerance `τ/2`);
- Lemma 4.2 (exact parity learning in `n` Qstat queries of tolerance `1/3`) and confirmed erratum
  `e002` (Eq. (5) & §4.3 projector formula `|1⟩⟨1|_i ⊗ H^{⊗(n-1)}|0⟩⟨0|H^{⊗(n-1)}` has rank 1 vs
  the required rank `2^{n-1}` projector `|1⟩⟨1|_i ⊗ I`);
- Lemma 4.3 (`k`-junta learning in `n + 2^k` Qstat queries, Eqs. (6)–(7));
- Theorem 4.4 (complete deterministic QSQ Goldreich-Levin tree-splitting algorithm using at most
  `8 n / τ^2` Qstat queries, recovering all `|f̂(S)| ≥ τ` and only `|f̂(S)| ≥ τ/2`) and Lemma 4.5
  Fourier-heavy-set recovery corollary for `s`-term DNFs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.QStatQuery20

open Finset
open Qatlib.Foundations.PureStateMath

/-! ## Boolean Fourier analysis on `{0, 1}^n` -/

/-- `n`-bit string `{0, 1}^n`. -/
abbrev BitStr (n : ℕ) := Fin n → Bool

/-- Sign encoding `false ↦ 1`, `true ↦ -1` (`(-1)^b`). -/
def bitSign (b : Bool) : ℝ := if b then -1 else 1

@[simp] lemma bitSign_false : bitSign false = 1 := rfl
@[simp] lemma bitSign_true : bitSign true = -1 := rfl

lemma bitSign_sq (b : Bool) : bitSign b ^ 2 = 1 := by cases b <;> norm_num [bitSign]

lemma bitSign_xor (a b : Bool) : bitSign (xor a b) = bitSign a * bitSign b := by
  cases a <;> cases b <;> norm_num [bitSign]

/-- Parity character `χ_S(x) = (-1)^{S · x}` for `S, x : BitStr n`. -/
def chi {n : ℕ} (S x : BitStr n) : ℝ :=
  ∏ i : Fin n, if S i then bitSign (x i) else 1

lemma chi_sq {n : ℕ} (S x : BitStr n) : chi S x ^ 2 = 1 := by
  unfold chi
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  by_cases h : S i = true
  · simp [h, bitSign_sq]
  · simp [h]

lemma chi_mul_left {n : ℕ} (S T x : BitStr n) :
    chi S x * chi T x = chi (fun i => xor (S i) (T i)) x := by
  unfold chi
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases hS : S i <;> cases hT : T i <;> cases x i <;> simp [hS, hT, bitSign]

lemma chi_symm {n : ℕ} (S x : BitStr n) : chi S x = chi x S := by
  unfold chi
  refine Finset.prod_congr rfl fun i _ => ?_
  cases S i <;> cases x i <;> norm_num [bitSign]

/-- Character orthogonality: `∑_x χ_S(x) = 2^n` if `S = 0` and `0` otherwise. -/
theorem sum_chi {n : ℕ} (S : BitStr n) :
    ∑ x : BitStr n, chi S x = if S = fun _ => false then (2 : ℝ) ^ n else 0 := by
  unfold chi
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if S i then bitSign b else 1)]
  by_cases hS : S = fun _ => false
  · subst hS
    simp
  · rw [ite_eq_right hS]
    have hex : ∃ i : Fin n, S i = true := by
      by_contra hnone
      push Not at hnone
      apply hS
      funext i
      cases h : S i
      · rfl
      · exact absurd h (hnone i)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi, bitSign]

/-- Orthogonality of distinct characters: `∑_x χ_S(x) χ_T(x) = 2^n` if `S = T` else `0`. -/
theorem sum_chi_mul {n : ℕ} (S T : BitStr n) :
    ∑ x : BitStr n, chi S x * chi T x = if S = T then (2 : ℝ) ^ n else 0 := by
  simp_rw [chi_mul_left]
  rw [sum_chi]
  have hiff : (fun i => xor (S i) (T i)) = (fun _ => false) ↔ S = T := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      cases hSi : S i <;> cases hTi : T i <;> simp_all
    · intro h
      subst h
      funext i
      cases S i <;> rfl
  by_cases h : S = T
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

/-- Fourier coefficient `f̂(S) = 2^{-n} ∑_x f(x) χ_S(x)` under the uniform distribution. -/
def fourierCoeff {n : ℕ} (f : BitStr n → ℝ) (S : BitStr n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, f x * chi S x

/-- Fourier expansion: `f(x) = ∑_S f̂(S) χ_S(x)`. -/
theorem fourier_expansion {n : ℕ} (f : BitStr n → ℝ) (x : BitStr n) :
    ∑ S : BitStr n, fourierCoeff f S * chi S x = f x := by
  unfold fourierCoeff
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (y : BitStr n) :
      ∑ S : BitStr n, f y * (chi S y * chi S x) =
        f y * (if y = x then (2 : ℝ) ^ n else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    have hsym (S : BitStr n) : chi S y * chi S x = chi y S * chi x S := by
      rw [chi_symm S y, chi_symm S x]
    simp_rw [hsym]
    exact sum_chi_mul y x
  simp_rw [mul_assoc, hinner]
  have hite (y : BitStr n) :
      f y * (if y = x then (2 : ℝ) ^ n else 0) = if y = x then f y * (2 : ℝ) ^ n else 0 := by
    split_ifs <;> ring
  simp_rw [hite, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
  field_simp [h2]

/-- Plancherel's identity: `2^{-n} ∑_x f(x)^2 = ∑_S f̂(S)^2`. -/
theorem plancherel_identity {n : ℕ} (f : BitStr n → ℝ) :
    ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, f x ^ 2 = ∑ S : BitStr n, fourierCoeff f S ^ 2 := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h1 : ∑ S : BitStr n, fourierCoeff f S ^ 2 =
      ∑ S : BitStr n, fourierCoeff f S * (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, f x * chi S x) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [sq]; rfl
  rw [h1]
  have hstep :
      (∑ S : BitStr n, fourierCoeff f S * (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, f x * chi S x)) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ S : BitStr n, ∑ x : BitStr n, fourierCoeff f S * (f x * chi S x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← mul_assoc, mul_comm (fourierCoeff f S), mul_assoc, Finset.mul_sum]
  rw [hstep, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfac : ∑ S : BitStr n, fourierCoeff f S * (f x * chi S x) =
      f x * ∑ S : BitStr n, fourierCoeff f S * chi S x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hfac, fourier_expansion, sq]

/-- Parseval's identity for Boolean sign functions `f : {0,1}^n → {-1, 1}`: `∑_S f̂(S)^2 = 1`. -/
theorem parseval_boolean {n : ℕ} (c : BitStr n → Bool) :
    ∑ S : BitStr n, fourierCoeff (fun x => bitSign (c x)) S ^ 2 = 1 := by
  rw [← plancherel_identity]
  have hsq (x : BitStr n) : bitSign (c x) ^ 2 = 1 := bitSign_sq (c x)
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  exact inv_mul_cancel₀ h2

/-- The `i`-th Fourier influence `Inf_i(f) = ∑_{S : S_i = 1} f̂(S)^2`. -/
def influence {n : ℕ} (f : BitStr n → ℝ) (i : Fin n) : ℝ :=
  ∑ S : BitStr n, if S i then fourierCoeff f S ^ 2 else 0

lemma influence_nonneg {n : ℕ} (f : BitStr n → ℝ) (i : Fin n) : 0 ≤ influence f i :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity

/-! ## Uniform quantum example state, `H^{⊗(n+1)}`, Lemma 4.1, and Erratum `e001` -/

/-- Uniform quantum example state `|ψ_c⟩ = 2^{-n/2} ∑_x |x, c(x)⟩` on `{0, 1}^n × {0, 1}`. -/
def uniformExampleState {n : ℕ} (c : BitStr n → Bool) : QState (BitStr n × Bool) :=
  fun p => if p.2 = c p.1 then ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) else 0

/-- `uniformExampleState c` is a unit vector for every Boolean concept `c`. -/
theorem uniformExampleState_normalized {n : ℕ} (c : BitStr n → Bool) :
    Normalized (uniformExampleState c) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  change ∑ p : BitStr n × Bool, ‖uniformExampleState c p‖ ^ 2 = 1
  rw [Fintype.sum_prod_type]
  have hinner (x : BitStr n) :
      ∑ b : Bool, ‖uniformExampleState c (x, b)‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Fintype.sum_bool]
    cases hc : c x <;>
      simp [uniformExampleState, hc, norm_inv, Complex.norm_real, Real.sq_sqrt h2pos.le]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ h2pos.ne'

/-- Action of `H^{⊗(n+1)}` on a pure state over `{0, 1}^n × {0, 1}`. -/
def hadamardAction {n : ℕ} (ψ : QState (BitStr n × Bool)) : QState (BitStr n × Bool) :=
  fun q =>
    ((Real.sqrt ((2 : ℝ) ^ (n + 1)))⁻¹ : ℂ) *
      ∑ p : BitStr n × Bool,
        ((chi p.1 q.1 * (if q.2 then bitSign p.2 else 1) : ℝ) : ℂ) * ψ p

/-- Exact Fourier amplitudes of `H^{⊗(n+1)} |ψ_c⟩` on the `b = 1` (`true`) label branch:
amplitude at `(y, true)` is `(1/√2) f̂(y)` (where `f(x) = (-1)^{c(x)}`). -/
theorem hadamard_uniformExampleState_true {n : ℕ} (c : BitStr n → Bool) (y : BitStr n) :
    hadamardAction (uniformExampleState c) (y, true) =
      (((Real.sqrt 2)⁻¹ * fourierCoeff (fun x => bitSign (c x)) y : ℝ) : ℂ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  unfold hadamardAction fourierCoeff
  rw [Fintype.sum_prod_type]
  have hinner (x : BitStr n) :
      (∑ b : Bool,
          ((chi x y * (if true then bitSign b else 1) : ℝ) : ℂ) * uniformExampleState c (x, b)) =
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (bitSign (c x) * chi y x) : ℝ) : ℂ) := by
    rw [Fintype.sum_bool]
    cases hc : c x
    · simp only [uniformExampleState, hc, ↓reduceIte, Bool.true_eq_false, mul_zero, zero_add,
        bitSign_false, mul_one, one_mul, chi_symm x y]
      rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_comm]
    · simp only [uniformExampleState, hc, ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero,
        bitSign_true, chi_symm x y]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
      congr 1; ring
  have hsum_eq :
      (∑ x : BitStr n, ∑ b : Bool,
          ((chi x y * (if true then bitSign b else 1) : ℝ) : ℂ) * uniformExampleState c (x, b)) =
        ∑ x : BitStr n, (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (bitSign (c x) * chi y x) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun x _ => hinner x
  rw [hsum_eq, ← Complex.ofReal_sum, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  rw [← Finset.mul_sum, pow_succ, Real.sqrt_mul h2pos.le, mul_inv]
  have hsq : (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ = ((2 : ℝ) ^ n)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h2pos.le]
  calc (Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt 2)⁻¹ *
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * ∑ x : BitStr n, bitSign (c x) * chi y x)
      = (Real.sqrt 2)⁻¹ * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹) *
          ∑ x : BitStr n, bitSign (c x) * chi y x) := by ring
    _ = (Real.sqrt 2)⁻¹ * (((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, bitSign (c x) * chi y x) := by
        rw [hsq]

/-- Expectation value `⟨ψ_c | M'_T | ψ_c⟩` of Lemma 4.1's observable
`M'_T = H^{⊗(n+1)} (P_T ⊗ |1⟩⟨1|) H^{⊗(n+1)}` equals `∑_{S ∈ T} ‖(H^{⊗(n+1)}|ψ_c⟩)(S, true)‖²`. -/
def lemma41Expectation {n : ℕ} (c : BitStr n → Bool) (T : Finset (BitStr n)) : ℝ :=
  ∑ S ∈ T, ‖hadamardAction (uniformExampleState c) (S, true)‖ ^ 2

/-- **Lemma 4.1 exact value & Confirmed Erratum `e001`**:
Because `H^{⊗(n+1)}` carries the factor `2^{-(n+1)/2}` (not `2^{-n/2}`), the exact expectation of
`M'_T = H^{⊗(n+1)} (P_T ⊗ |1⟩⟨1|) H^{⊗(n+1)}` on `|ψ_c⟩` is `(1/2) ∑_{S ∈ T} f̂(S)^2` rather than
`∑_{S ∈ T} f̂(S)^2`. -/
theorem lemma4_1_exact_half_expectation {n : ℕ} (c : BitStr n → Bool) (T : Finset (BitStr n)) :
    lemma41Expectation c T =
      (1 / 2 : ℝ) * ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2 := by
  unfold lemma41Expectation
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hadamard_uniformExampleState_true, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

/-- Confirmed erratum `e001` witness: for `T = Finset.univ` (all `2^n` frequencies),
`⟨ψ_c | M'_{univ} | ψ_c⟩ = 1/2 ≠ 1 = ∑_S f̂(S)^2`. -/
theorem erratum_e001_lemma4_1_half_factor {n : ℕ} (c : BitStr n → Bool) :
    lemma41Expectation c Finset.univ = 1 / 2 ∧
    ∑ S : BitStr n, fourierCoeff (fun x => bitSign (c x)) S ^ 2 = 1 := by
  refine ⟨?_, parseval_boolean c⟩
  rw [lemma4_1_exact_half_expectation, parseval_boolean, mul_one]

/-- **Lemma 4.1 exact 1-query repair (exact tolerance `τ`)**:
Using the bounded observable `M''_T = 2 M'_T - I` (since `0 ≤ M'_T ≤ I`, `M''_T` has eigenvalues in
`[-1, 1]` hence `‖M''_T‖ ≤ 1`), its expectation is `(∑_{S ∈ T} f̂(S)^2) - 1`. Thus `1 + α` from a
single `Qstat(M''_T, τ)` query estimates `∑_{S ∈ T} f̂(S)^2` to exact accuracy `τ`. -/
theorem lemma4_1_repaired_exact_tolerance {n : ℕ} (c : BitStr n → Bool) (T : Finset (BitStr n))
    {α τ : ℝ} (hQ : |α - (2 * lemma41Expectation c T - 1)| ≤ τ) :
    |(1 + α) - ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2| ≤ τ ∧
    -1 ≤ 2 * lemma41Expectation c T - 1 ∧ 2 * lemma41Expectation c T - 1 ≤ 1 := by
  have hex := lemma4_1_exact_half_expectation c T
  have hsum_nn : 0 ≤ ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_le1 : ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2 ≤ 1 := by
    calc ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2
        ≤ ∑ S : BitStr n, fourierCoeff (fun x => bitSign (c x)) S ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 1 := parseval_boolean c
  have h2ex : 2 * lemma41Expectation c T = ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2 := by
    linarith
  refine ⟨?_, by linarith, by linarith⟩
  have hdiff : (1 + α) - ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2 =
      α - (2 * lemma41Expectation c T - 1) := by linarith
  rwa [hdiff]

/-- **Lemma 4.1 repair via half-tolerance `τ/2`**:
Querying `M'_T` directly with tolerance `τ/2` and doubling the answer yields a `τ`-estimate of
`∑_{S ∈ T} f̂(S)^2`. -/
theorem lemma4_1_repaired_half_tolerance {n : ℕ} (c : BitStr n → Bool) (T : Finset (BitStr n))
    {α τ : ℝ} (hQ : |α - lemma41Expectation c T| ≤ τ / 2) :
    |2 * α - ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2| ≤ τ := by
  have hex := lemma4_1_exact_half_expectation c T
  have hdiff : 2 * α - ∑ S ∈ T, fourierCoeff (fun x => bitSign (c x)) S ^ 2 =
      2 * (α - lemma41Expectation c T) := by linarith
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-! ## Lemma 4.2 (Parities) and Confirmed Erratum `e002` (Eq. (5) & §4.3) -/

/-- Parity concept `c_s(x) = ∑_i s_i x_i (mod 2)` whose sign encoding is `χ_s(x)`. -/
def parityConcept {n : ℕ} (s : BitStr n) : BitStr n → Bool :=
  fun x => (Finset.univ.filter fun i : Fin n => s i && x i).card % 2 == 1

lemma bitSign_parityConcept {n : ℕ} (s x : BitStr n) :
    bitSign (parityConcept s x) = chi s x := by
  unfold parityConcept chi
  have hprod : ∏ i : Fin n, (if s i then bitSign (x i) else 1) =
      (-1 : ℝ) ^ (Finset.univ.filter fun i : Fin n => s i && x i).card := by
    have hpt (i : Fin n) : (if s i then bitSign (x i) else 1) =
        if s i && x i then (-1 : ℝ) else 1 := by
      cases s i <;> cases x i <;> simp [bitSign]
    simp_rw [hpt, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod]
  set m := (Finset.univ.filter fun i : Fin n => s i && x i).card
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · have heven : Even m := Nat.even_iff.mpr h0
    have hpow : (-1 : ℝ) ^ m = 1 := heven.neg_one_pow
    change bitSign (m % 2 == 1) = (-1 : ℝ) ^ m
    rw [h0, hpow]; rfl
  · have hodd : Odd m := Nat.odd_iff.mpr h1
    have hpow : (-1 : ℝ) ^ m = -1 := hodd.neg_one_pow
    change bitSign (m % 2 == 1) = (-1 : ℝ) ^ m
    rw [h1, hpow]; rfl

/-- For a parity function `χ_s`, `f̂(T) = 1` if `T = s` and `0` otherwise, so `Inf_i(χ_s) = 1_{s_i = 1}`. -/
theorem parity_influence {n : ℕ} (s : BitStr n) (i : Fin n) :
    influence (fun x => bitSign (parityConcept s x)) i = if s i then 1 else 0 := by
  unfold influence
  have hf (S : BitStr n) : fourierCoeff (fun x => bitSign (parityConcept s x)) S =
      if s = S then 1 else 0 := by
    unfold fourierCoeff
    simp_rw [bitSign_parityConcept]
    rw [sum_chi_mul]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    split_ifs
    · exact inv_mul_cancel₀ h2
    · simp
  simp_rw [hf]
  have hterm (S : BitStr n) :
      (if S i then (if s = S then (1 : ℝ) else 0) ^ 2 else 0) =
        if s = S then (if s i then 1 else 0) else 0 := by
    by_cases heq : s = S
    · subst heq; by_cases hi : s i <;> simp [hi]
    · simp [heq]
  simp_rw [hterm, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ s)]

/-- **Lemma 4.2 (Exact parity learning in `n` Qstat queries of tolerance `1/3`)**:
Estimating each `Inf_i(c_s)` up to `τ = 1/3` and setting `ŝ_i = (α_i ≥ 1/2)` recovers `ŝ = s`
identically. -/
theorem lemma4_2_parity_exact_recovery {n : ℕ} (s : BitStr n) (α : Fin n → ℝ)
    (hQ : ∀ i : Fin n, |α i - influence (fun x => bitSign (parityConcept s x)) i| ≤ 1 / 3) :
    (fun i : Fin n => decide ((1 / 2 : ℝ) ≤ α i)) = s := by
  funext i
  have hi := hQ i
  rw [parity_influence, abs_le] at hi
  cases hsi : s i
  · rw [hsi] at hi
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hi
    exact decide_eq_false (by linarith)
  · rw [hsi] at hi
    simp only [↓reduceIte] at hi
    exact decide_eq_true (by linarith)

/-- True coordinate-`i` influence projector `M_true = ∑_{S : S_i = 1} |S⟩⟨S| = |1⟩⟨1|_i ⊗ I`
vs. the printed Eq. (5) matrix `M_eq5 = |1⟩⟨1|_i ⊗ H^{⊗(n-1)} |0⟩⟨0| H^{⊗(n-1)}` (which has all
entries `2^{-(n-1)}` on the `S_i = 1` block). -/
def trueInfluenceProjector {n : ℕ} (i : Fin n) (S T : BitStr n) : ℝ :=
  if S = T ∧ S i = true then 1 else 0

def printedEq5Matrix {n : ℕ} (i : Fin n) (S T : BitStr n) : ℝ :=
  if S i = true ∧ T i = true then ((2 : ℝ) ^ (n - 1))⁻¹ else 0

/-- **Confirmed Erratum `e002` (Eq. (5), p. 9 & §4.3 display, p. 12)**:
For every `n ≥ 2` and `i : Fin n`, the true influence projector `∑_{S : S_i = 1} |S⟩⟨S|` has trace
`2^{n-1}` and zero off-diagonal entries, whereas Eq. (5)'s printed matrix
`|1⟩⟨1|_i ⊗ H^{⊗(n-1)}|0⟩⟨0|H^{⊗(n-1)}` is rank-1 with trace `1` and nonzero off-diagonal entries
`2^{-(n-1)}`. Hence Eq. (5) is false for every `n ≥ 2`. -/
theorem erratum_e002_eq5_projector_mismatch {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (∑ S : BitStr n, trueInfluenceProjector i S S = (2 : ℝ) ^ (n - 1)) ∧
    (∑ S : BitStr n, printedEq5Matrix i S S = 1) ∧
    (∃ S T : BitStr n, trueInfluenceProjector i S T ≠ printedEq5Matrix i S T) := by
  have hcard : (Finset.univ.filter fun S : BitStr n => S i = true).card = 2 ^ (n - 1) := by
    have hbi : (Finset.univ.filter fun S : BitStr n => S i = true).card * 2 =
        Fintype.card (BitStr n) := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (BitStr n))) (p := fun S : BitStr n => S i = true)
      have heq_card : (Finset.univ.filter fun S : BitStr n => ¬ S i = true).card =
          (Finset.univ.filter fun S : BitStr n => S i = true).card := by
        refine Finset.card_bij (fun S _ => Function.update S i true) ?_ ?_ ?_
        · intro S _; simp
        · intro S1 h1 S2 h2 hupd
          have h1f : S1 i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp h1).2
          have h2f : S2 i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp h2).2
          funext j
          by_cases hj : j = i
          · subst hj; rw [h1f, h2f]
          · have := congrFun hupd j
            simpa [Function.update, hj] using this
        · intro T hT
          refine ⟨Function.update T i false, by simp, ?_⟩
          have hTt : T i = true := (Finset.mem_filter.mp hT).2
          funext j
          by_cases hj : j = i
          · subst hj; simp [hTt]
          · simp [Function.update, hj]
      rw [heq_card] at hpart
      simp only [Finset.card_univ] at hpart
      omega
    have htot : Fintype.card (BitStr n) = 2 ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    omega
  have htr1 : ∑ S : BitStr n, trueInfluenceProjector i S S = (2 : ℝ) ^ (n - 1) := by
    have hpt (S : BitStr n) : trueInfluenceProjector i S S = if S i = true then 1 else 0 := by
      simp [trueInfluenceProjector]
    simp_rw [hpt, Finset.sum_boole, hcard]
    push_cast; rfl
  have htr2 : ∑ S : BitStr n, printedEq5Matrix i S S = 1 := by
    have hpt (S : BitStr n) : printedEq5Matrix i S S =
        if S i = true then ((2 : ℝ) ^ (n - 1))⁻¹ else 0 := by
      simp [printedEq5Matrix]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ (by positivity)
  refine ⟨htr1, htr2, ?_⟩
  have hex_j : ∃ j : Fin n, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = i
    · exact ⟨⟨1, by omega⟩, fun h => by
        have := congrArg Fin.val (h.trans h0.symm); simp at this⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hex_j with ⟨j, hji⟩
  let S : BitStr n := fun k => decide (k = i)
  let T : BitStr n := fun k => decide (k = i ∨ k = j)
  refine ⟨S, T, ?_⟩
  have hne : S ≠ T := by
    intro h
    have := congrFun h j
    simp [S, T, hji] at this
  have hSi : S i = true := by simp [S]
  have hTi : T i = true := by simp [T]
  rw [trueInfluenceProjector, ite_eq_right (fun h => hne h.1), printedEq5Matrix,
    ite_eq_left ⟨hSi, hTi⟩]
  exact (inv_pos.mpr (by positivity)).ne

/-! ## Lemma 4.3 (`k`-Junta Learning in `n + 2^k` Qstat Queries) -/

/-- A function `f : BitStr n → ℝ` is a junta on coordinates `Q : Finset (Fin n)` if it depends
only on the restriction of `x` to `Q`. -/
def IsJuntaOn {n : ℕ} (f : BitStr n → ℝ) (Q : Finset (Fin n)) : Prop :=
  ∀ x y : BitStr n, (∀ i ∈ Q, x i = y i) → f x = f y

/-- If `f` is a junta on `Q`, then `f̂(S) = 0` whenever `S` contains a coordinate outside `Q`. -/
theorem junta_fourierCoeff_eq_zero {n : ℕ} {f : BitStr n → ℝ} {Q : Finset (Fin n)}
    (hf : IsJuntaOn f Q) {S : BitStr n} {i : Fin n} (hiQ : i ∉ Q) (hSi : S i = true) :
    fourierCoeff f S = 0 := by
  unfold fourierCoeff
  suffices hsum : ∑ x : BitStr n, f x * chi S x = 0 by rw [hsum, mul_zero]
  let flip : BitStr n → BitStr n := fun x => Function.update x i (!x i)
  have hinv : ∀ x, flip (flip x) = x := by
    intro x; funext j
    by_cases hj : j = i
    · subst hj; simp [flip]
    · simp [flip, Function.update, hj]
  have hneg (x : BitStr n) : f (flip x) * chi S (flip x) = -(f x * chi S x) := by
    have hfx : f (flip x) = f x := hf (flip x) x fun j hj => by
      have hji : j ≠ i := fun h => hiQ (h ▸ hj)
      simp [flip, hji]
    have hchi : chi S (flip x) = -chi S x := by
      unfold chi
      have hterm (j : Fin n) :
          (if S j then bitSign (flip x j) else 1) =
            (if j = i then -1 else 1) * (if S j then bitSign (x j) else 1) := by
        by_cases hj : j = i
        · subst hj
          simp only [↓reduceIte, hSi, flip, Function.update_self]
          cases x j <;> norm_num [bitSign]
        · simp [flip, hj]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ i)]
      ring
    rw [hfx, hchi]; ring
  have hbij : ∑ x : BitStr n, f (flip x) * chi S (flip x) = ∑ x : BitStr n, f x * chi S x :=
    Fintype.sum_equiv (Equiv.ofBijective flip ⟨Function.LeftInverse.injective hinv,
      Function.RightInverse.surjective hinv⟩) _ _ (fun _ => rfl)
  simp_rw [hneg, Finset.sum_neg_distrib] at hbij
  linarith

/-- Consequently, irrelevant coordinates `i ∉ Q` have `Inf_i(f) = 0`. -/
theorem junta_irrelevant_influence_zero {n : ℕ} {f : BitStr n → ℝ} {Q : Finset (Fin n)}
    (hf : IsJuntaOn f Q) {i : Fin n} (hiQ : i ∉ Q) :
    influence f i = 0 := by
  unfold influence
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hSi : S i = true
  · rw [ite_eq_left hSi, junta_fourierCoeff_eq_zero hf hiQ hSi, zero_pow two_ne_zero]
  · rw [ite_eq_right hSi]

/-- Phase 1 of Lemma 4.3 (Eq. (6), p. 10): estimating each `Inf_i(f)` up to `ε / (5k)` and setting
`T = {i | α_i ≥ ε / (4k)}` ensures `T ⊆ Q`, `|T| ≤ k`, and `∑_{i ∉ T} Inf_i(f) ≤ ε / 2`. -/
theorem lemma4_3_phase1_missed_influence_le {n k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    {f : BitStr n → ℝ} {Q : Finset (Fin n)} (hQ_card : Q.card ≤ k) (hf : IsJuntaOn f Q)
    (α : Fin n → ℝ) (hQ : ∀ i : Fin n, |α i - influence f i| ≤ ε / (5 * (k : ℝ))) :
    let T := Finset.univ.filter fun i : Fin n => ε / (4 * (k : ℝ)) ≤ α i
    T ⊆ Q ∧ T.card ≤ k ∧ ∑ i ∈ Finset.univ \ T, influence f i ≤ ε / 2 := by
  intro T
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hTQ : T ⊆ Q := by
    intro i hiT
    by_contra hiQ
    have hinf0 : influence f i = 0 := junta_irrelevant_influence_zero hf hiQ
    have hα_ge : ε / (4 * (k : ℝ)) ≤ α i := (Finset.mem_filter.mp hiT).2
    have hα_le : α i ≤ ε / (5 * (k : ℝ)) := by
      have := (abs_le.mp (hQ i)).2
      linarith
    have hlt : ε / (5 * (k : ℝ)) < ε / (4 * (k : ℝ)) :=
      div_lt_div_of_pos_left hε (by positivity) (by linarith)
    linarith
  have hT_card : T.card ≤ k := (Finset.card_le_card hTQ).trans hQ_card
  refine ⟨hTQ, hT_card, ?_⟩
  have hsub : ∑ i ∈ Finset.univ \ T, influence f i = ∑ i ∈ Q \ T, influence f i := by
    symm
    refine Finset.sum_subset (Finset.sdiff_subset_sdiff (Finset.subset_univ Q) (Finset.Subset.refl T)) ?_
    intro i _ hiQT
    have hiT : i ∉ T := (Finset.mem_sdiff.mp (by assumption : i ∈ Finset.univ \ T)).2
    have hiQ : i ∉ Q := fun h => hiQT (Finset.mem_sdiff.mpr ⟨h, hiT⟩)
    exact junta_irrelevant_influence_zero hf hiQ
  rw [hsub]
  have hpt (i : Fin n) (hi : i ∈ Q \ T) : influence f i ≤ ε / (2 * (k : ℝ)) := by
    have hiT : i ∉ T := (Finset.mem_sdiff.mp hi).2
    have hα_lt : α i < ε / (4 * (k : ℝ)) := by
      by_contra hge
      push Not at hge
      exact hiT (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩)
    have hdiff := (abs_le.mp (hQ i)).1
    have h1 : ε / (4 * (k : ℝ)) + ε / (5 * (k : ℝ)) ≤ ε / (2 * (k : ℝ)) := by
      have : ε / (4 * (k : ℝ)) + ε / (5 * (k : ℝ)) = 9 * ε / (20 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      have h2 : ε / (2 * (k : ℝ)) = 10 * ε / (20 * (k : ℝ)) := by
        field_simp [hk_pos.ne']; ring
      rw [this, h2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  calc ∑ i ∈ Q \ T, influence f i
      ≤ ∑ _i ∈ Q \ T, (ε / (2 * (k : ℝ))) := Finset.sum_le_sum hpt
    _ = ((Q \ T).card : ℝ) * (ε / (2 * (k : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * (ε / (2 * (k : ℝ))) := by
        have hle : ((Q \ T).card : ℝ) ≤ (k : ℝ) :=
          Nat.cast_le.mpr ((Finset.card_le_card Finset.sdiff_subset).trans hQ_card)
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ε / 2 := by field_simp [hk_pos.ne']

/-- **Lemma 4.3 end-to-end (`k`-junta `ε`-learning in `n + 2^k` Qstat queries, Eq. (7))**:
Given Phase 1 estimates `α_i` of `Inf_i(f)` (accuracy `ε / (5k)`) and Phase 2 estimates `β_V` of
`f̂(V)` for every `V` supported on `T` (accuracy `√(ε / 2) / √(2^k)`), the sign hypothesis
`g(x) = decide (h(x) < 0)` (representing `sign(h(x)) ∈ {-1, 1}`) satisfies
`Pr_{x ∼ U}[g(x) ≠ c(x)] ≤ ε`. -/
theorem lemma4_3_k_junta_learning_guarantee {n k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (c : BitStr n → Bool) {Q : Finset (Fin n)} (hQ_card : Q.card ≤ k)
    (hc : IsJuntaOn (fun x => bitSign (c x)) Q)
    (α : Fin n → ℝ)
    (hPhase1 : ∀ i : Fin n, |α i - influence (fun x => bitSign (c x)) i| ≤ ε / (5 * (k : ℝ)))
    (β : BitStr n → ℝ)
    (hPhase2 : ∀ V : BitStr n, (∀ i, V i = true → i ∈ Finset.univ.filter fun j => ε / (4 * (k : ℝ)) ≤ α j) →
      (β V - fourierCoeff (fun x => bitSign (c x)) V) ^ 2 ≤ ε / (2 : ℝ) ^ (k + 1)) :
    let T := Finset.univ.filter fun j : Fin n => ε / (4 * (k : ℝ)) ≤ α j
    let suppT := Finset.univ.filter fun V : BitStr n => ∀ i, V i = true → i ∈ T
    let h : BitStr n → ℝ := fun x => ∑ V ∈ suppT, β V * chi V x
    let g : BitStr n → Bool := fun x => decide (h x < 0)
    suppT.card ≤ 2 ^ k ∧
    ((2 : ℝ) ^ n)⁻¹ * ((Finset.univ.filter fun x : BitStr n => g x ≠ c x).card : ℝ) ≤ ε := by
  intro T suppT h g
  have hp1 := lemma4_3_phase1_missed_influence_le hk hε hQ_card hc α hPhase1
  have hsupp_card : suppT.card ≤ 2 ^ k := by
    have hcard_eq : suppT.card = 2 ^ T.card := by
      have hbi : suppT.card = Fintype.card (T → Bool) := by
        refine Finset.card_bij (fun V _ (i : T) => V i.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro V1 h1 V2 h2 heq
          funext i
          by_cases hiT : i ∈ T
          · exact congrFun heq ⟨i, hiT⟩
          · have h1f : V1 i = false := Bool.eq_false_iff.mpr fun h => hiT ((Finset.mem_filter.mp h1).2 i h)
            have h2f : V2 i = false := Bool.eq_false_iff.mpr fun h => hiT ((Finset.mem_filter.mp h2).2 i h)
            rw [h1f, h2f]
        · intro w _
          refine ⟨fun i => if hi : i ∈ T then w ⟨i, hi⟩ else false, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => ?_⟩
            by_contra hiT
            simp [hiT] at hi
          · funext ⟨i, hi⟩; simp [hi]
      rw [hbi, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    rw [hcard_eq]
    exact Nat.pow_le_pow_right (by decide) hp1.2.1
  refine ⟨hsupp_card, ?_⟩
  let f : BitStr n → ℝ := fun x => bitSign (c x)
  -- Step 1: indicator [g x ≠ c x] ≤ (f x - h x)^2
  have hpoint (x : BitStr n) :
      (if g x ≠ c x then (1 : ℝ) else 0) ≤ (f x - h x) ^ 2 := by
    split_ifs with hne
    · cases hcx : c x
      · have hgx : g x = true := by cases hgx' : g x <;> simp_all
        have hhx : h x < 0 := of_decide_eq_true hgx
        have hfx : f x = 1 := by simp [f, hcx]
        rw [hfx]; nlinarith
      · have hgx : g x = false := by cases hgx' : g x <;> simp_all
        have hhx : 0 ≤ h x := by
          have := of_decide_eq_false hgx
          linarith
        have hfx : f x = -1 := by simp [f, hcx]
        rw [hfx]; nlinarith
    · exact sq_nonneg _
  -- Step 2: Fourier coefficients of h are β V on suppT and 0 outside
  have hh_fourier (S : BitStr n) : fourierCoeff h S = if S ∈ suppT then β S else 0 := by
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    unfold fourierCoeff
    have hswap : ∑ x : BitStr n, h x * chi S x =
        ∑ V ∈ suppT, β V * ∑ x : BitStr n, chi V x * chi S x := by
      dsimp only [h]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hswap]
    simp_rw [sum_chi_mul]
    have hite (V : BitStr n) :
        β V * (if V = S then (2 : ℝ) ^ n else 0) = if V = S then β V * (2 : ℝ) ^ n else 0 := by
      split_ifs <;> ring
    simp_rw [hite, Finset.sum_ite_eq']
    by_cases hS : S ∈ suppT
    · rw [ite_eq_left hS, ite_eq_left hS]; field_simp [h2]
    · rw [ite_eq_right hS, ite_eq_right hS, mul_zero]
  have hfh_fourier (S : BitStr n) :
      fourierCoeff (fun x => f x - h x) S = fourierCoeff f S - fourierCoeff h S := by
    unfold fourierCoeff
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub]
  -- Step 3: Plancherel + split into S ∈ suppT and S ∉ suppT
  have hL2 : ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, (f x - h x) ^ 2 =
      ∑ S ∈ suppT, (β S - fourierCoeff f S) ^ 2 +
      ∑ S ∈ Finset.univ \ suppT, fourierCoeff f S ^ 2 := by
    rw [plancherel_identity]
    have hpart : ∑ S : BitStr n, fourierCoeff (fun x => f x - h x) S ^ 2 =
        ∑ S ∈ suppT, fourierCoeff (fun x => f x - h x) S ^ 2 +
        ∑ S ∈ Finset.univ \ suppT, fourierCoeff (fun x => f x - h x) S ^ 2 :=
      (Finset.sum_sdiff (Finset.subset_univ suppT)).symm.trans (add_comm _ _)
    rw [hpart]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      rw [hfh_fourier, hh_fourier, ite_eq_left hS]; ring
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hnot : S ∉ suppT := (Finset.mem_sdiff.mp hS).2
      rw [hfh_fourier, hh_fourier, ite_eq_right hnot, sub_zero]
  -- Bound part A: ∑_{S ∈ suppT} (β S - f̂(S))^2 ≤ ε / 2
  have hpartA : ∑ S ∈ suppT, (β S - fourierCoeff f S) ^ 2 ≤ ε / 2 := by
    calc ∑ S ∈ suppT, (β S - fourierCoeff f S) ^ 2
        ≤ ∑ _S ∈ suppT, (ε / (2 : ℝ) ^ (k + 1)) :=
          Finset.sum_le_sum fun S hS => hPhase2 S (Finset.mem_filter.mp hS).2
      _ = (suppT.card : ℝ) * (ε / (2 : ℝ) ^ (k + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ k) * (ε / (2 : ℝ) ^ (k + 1)) := by
          have hle : (suppT.card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hsupp_card
          exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε / 2 := by
          rw [pow_succ]
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2k]
  -- Bound part B: ∑_{S ∉ suppT} f̂(S)^2 ≤ ∑_{i ∉ T} Inf_i(f) ≤ ε / 2
  have hpartB : ∑ S ∈ Finset.univ \ suppT, fourierCoeff f S ^ 2 ≤ ε / 2 := by
    have hcov : ∑ S ∈ Finset.univ \ suppT, fourierCoeff f S ^ 2 ≤
        ∑ i ∈ Finset.univ \ T, influence f i := by
      unfold influence
      rw [Finset.sum_comm]
      calc ∑ S ∈ Finset.univ \ suppT, fourierCoeff f S ^ 2
          ≤ ∑ S : BitStr n, if S ∉ suppT then fourierCoeff f S ^ 2 else 0 := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro S hS; exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_sdiff.mp hS).2⟩
        _ ≤ ∑ S : BitStr n, ∑ i ∈ Finset.univ \ T, if S i then fourierCoeff f S ^ 2 else 0 := by
            refine Finset.sum_le_sum fun S _ => ?_
            by_cases hnot : S ∉ suppT
            · rw [ite_eq_left hnot]
              have hex : ∃ i ∈ Finset.univ \ T, S i = true := by
                by_contra hnone
                push Not at hnone
                apply hnot
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, fun i hi => ?_⟩
                by_contra hiT
                exact hnone i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiT⟩) hi
              rcases hex with ⟨i, hi, hSi⟩
              have hle := Finset.single_le_sum
                (f := fun j : Fin n => if S j then fourierCoeff f S ^ 2 else 0)
                (fun _ _ => by split_ifs <;> positivity) hi
              rwa [ite_eq_left hSi] at hle
            · rw [ite_eq_right hnot]
              exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    exact hcov.trans hp1.2.2
  -- Combine Steps 1–3
  have hcard_sum : ((Finset.univ.filter fun x : BitStr n => g x ≠ c x).card : ℝ) =
      ∑ x : BitStr n, if g x ≠ c x then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole]
  rw [hcard_sum]
  calc ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, (if g x ≠ c x then (1 : ℝ) else 0)
      ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : BitStr n, (f x - h x) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpoint x) (by positivity)
    _ = ∑ S ∈ suppT, (β S - fourierCoeff f S) ^ 2 +
        ∑ S ∈ Finset.univ \ suppT, fourierCoeff f S ^ 2 := hL2
    _ ≤ ε / 2 + ε / 2 := add_le_add hpartA hpartB
    _ = ε := by ring

/-! ## Theorem 4.4 (QSQ Goldreich-Levin Algorithm) & Lemma 4.5 Heavy-Fourier Recovery -/

/-- Bucket of frequency strings `R : BitStr n` agreeing with prefix `p : Fin m → Bool` on the
first `m` coordinates (`m ≤ n`). -/
def glBucket {n : ℕ} (m : ℕ) (hm : m ≤ n) (p : Fin m → Bool) : Finset (BitStr n) :=
  Finset.univ.filter fun R : BitStr n => ∀ j : Fin m, R ⟨j.1, by omega⟩ = p j

/-- Exact Fourier weight of bucket `(m, p)`: `W(m, p) = ∑_{R ∈ glBucket m p} f̂(R)^2`. -/
def glBucketWeight {n : ℕ} (c : BitStr n → Bool) (m : ℕ) (hm : m ≤ n) (p : Fin m → Bool) : ℝ :=
  ∑ R ∈ glBucket m hm p, fourierCoeff (fun x => bitSign (c x)) R ^ 2

/-- Disjointness of distinct prefix buckets at level `m`. -/
lemma glBucket_disjoint {n m : ℕ} (hm : m ≤ n) {p q : Fin m → Bool} (hpq : p ≠ q) :
    Disjoint (glBucket m hm p) (glBucket m hm q) := by
  rw [Finset.disjoint_left]
  intro R hp hq
  apply hpq
  funext j
  exact ((Finset.mem_filter.mp hp).2 j).symm.trans ((Finset.mem_filter.mp hq).2 j)

/-- Sum of bucket weights over all prefixes `p : Fin m → Bool` equals `1` (Parseval partition). -/
theorem glBucketWeight_sum_one {n m : ℕ} (hm : m ≤ n) (c : BitStr n → Bool) :
    ∑ p : Fin m → Bool, glBucketWeight c m hm p = 1 := by
  unfold glBucketWeight
  rw [← Finset.sum_biUnion (fun p _ q _ hpq => glBucket_disjoint hm hpq)]
  have hunion : Finset.univ.biUnion (fun p : Fin m → Bool => glBucket m hm p) = Finset.univ := by
    ext R
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    refine ⟨fun j : Fin m => R ⟨j.1, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ R, fun _ => rfl⟩
  rw [hunion]
  exact parseval_boolean c

/-- Any set of level-`m` prefixes whose estimated bucket weights (tolerance `τ^2 / 4`) are at
least `τ^2 / 2` has true weight `≥ τ^2 / 4` each, hence cardinality at most `4 / τ^2`. -/
theorem gl_active_buckets_card_le {n m : ℕ} (hm : m ≤ n) (c : BitStr n → Bool)
    {τ : ℝ} (hτ : 0 < τ) (est : (Fin m → Bool) → ℝ)
    (hEst : ∀ p, |est p - glBucketWeight c m hm p| ≤ τ ^ 2 / 4) :
    let active := Finset.univ.filter fun p : Fin m → Bool => τ ^ 2 / 2 ≤ est p
    (∀ p ∈ active, τ ^ 2 / 4 ≤ glBucketWeight c m hm p) ∧
    (active.card : ℝ) ≤ 4 / τ ^ 2 := by
  intro active
  have hlb (p : Fin m → Bool) (hp : p ∈ active) : τ ^ 2 / 4 ≤ glBucketWeight c m hm p := by
    have hge : τ ^ 2 / 2 ≤ est p := (Finset.mem_filter.mp hp).2
    have hdiff := (abs_le.mp (hEst p)).2
    linarith
  refine ⟨hlb, ?_⟩
  have hsum : (active.card : ℝ) * (τ ^ 2 / 4) ≤ 1 := by
    calc (active.card : ℝ) * (τ ^ 2 / 4)
        = ∑ _p ∈ active, (τ ^ 2 / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ active, glBucketWeight c m hm p := Finset.sum_le_sum hlb
      _ ≤ ∑ p : Fin m → Bool, glBucketWeight c m hm p :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      _ = 1 := glBucketWeight_sum_one hm c
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  rw [le_div_iff₀ hτ2]
  linarith

/-- One level of the deterministic QSQ Goldreich-Levin tree-splitting algorithm:
extend each active length-`m` prefix by `false` and `true`, query each child's bucket weight with
tolerance `τ^2 / 4` via repaired Lemma 4.1, and retain children with estimate `≥ τ^2 / 2`. -/
def glStep {m : ℕ} (est : (Fin (m + 1) → Bool) → ℝ) (τ : ℝ)
    (prev : Finset (Fin m → Bool)) : Finset (Fin (m + 1) → Bool) :=
  (prev.biUnion fun p => {Fin.snoc p false, Fin.snoc p true}).filter fun q => τ ^ 2 / 2 ≤ est q

/-- Full `n`-level deterministic QSQ Goldreich-Levin list `glRun` driven by level-wise Qstat
bucket-weight estimates `est m : (Fin m → Bool) → ℝ`. -/
def glRun (est : ∀ m : ℕ, (Fin m → Bool) → ℝ) (τ : ℝ) :
    ∀ m : ℕ, Finset (Fin m → Bool)
  | 0 => {Fin.elim0}
  | m + 1 => glStep (est (m + 1)) τ (glRun est τ m)

/-- **Theorem 4.4 (End-to-end Goldreich-Levin via Qstat queries)**:
Given level-wise repaired Lemma 4.1 bucket-weight estimates with tolerance `τ^2 / 4` (for any
`τ > 0`), the deterministic tree-splitting list `U = glRun est τ n` satisfies:
1. Completeness: if `|f̂(S)| ≥ τ`, then `S ∈ U`;
2. Soundness: if `S ∈ U`, then `|f̂(S)| ≥ τ / 2`;
3. Level-wise size bound: `|(glRun est τ m)| ≤ 4 / τ^2` for every `1 ≤ m ≤ n`, so the total
   number of Qstat queries made across all `n` levels (2 children per active prefix) is at most
   `2 + (n - 1) * (8 / τ^2) ≤ 8 n / τ^2` (for `τ ≤ 1`). -/
theorem theorem4_4_goldreich_levin_qsq {n : ℕ} (c : BitStr n → Bool)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (est : ∀ m : ℕ, (Fin m → Bool) → ℝ)
    (hEst : ∀ (m : ℕ) (hm : m ≤ n) (p : Fin m → Bool),
      |est m p - glBucketWeight c m hm p| ≤ τ ^ 2 / 4) :
    let U := glRun est τ n
    (∀ S : BitStr n, τ ≤ |fourierCoeff (fun x => bitSign (c x)) S| → S ∈ U) ∧
    (∀ S ∈ U, τ / 2 ≤ |fourierCoeff (fun x => bitSign (c x)) S|) ∧
    (∀ (m : ℕ), m ≤ n → 1 ≤ m → ((glRun est τ m).card : ℝ) ≤ 4 / τ ^ 2) := by
  intro U
  have hcomplete_lvl : ∀ (m : ℕ) (hm : m ≤ n) (S : BitStr n),
      τ ≤ |fourierCoeff (fun x => bitSign (c x)) S| →
        (fun j : Fin m => S ⟨j.1, by omega⟩) ∈ glRun est τ m := by
    intro m
    induction m with
    | zero =>
      intro _ S _
      change (fun j : Fin 0 => S ⟨j.1, _⟩) ∈ ({Fin.elim0} : Finset (Fin 0 → Bool))
      rw [Finset.mem_singleton]
      funext j; exact Fin.elim0 j
    | succ m ih =>
      intro hm S hS
      have hprev := ih (by omega) S hS
      dsimp only [glRun, glStep]
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_biUnion.mpr ⟨fun j : Fin m => S ⟨j.1, by omega⟩, hprev, ?_⟩
        have hsnoc : (fun j : Fin (m + 1) => S ⟨j.1, by omega⟩) =
            Fin.snoc (fun j : Fin m => S ⟨j.1, by omega⟩) (S ⟨m, by omega⟩) := by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp [Fin.snoc]
          · intro j'; simp [Fin.snoc, Fin.castSucc]
        rw [hsnoc]
        cases S ⟨m, by omega⟩ <;> simp
      · have hS_in : S ∈ glBucket (m + 1) hm (fun j : Fin (m + 1) => S ⟨j.1, by omega⟩) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ S, fun _ => rfl⟩
        have hW_ge : τ ^ 2 ≤ glBucketWeight c (m + 1) hm (fun j : Fin (m + 1) => S ⟨j.1, by omega⟩) := by
          have hsq : τ ^ 2 ≤ fourierCoeff (fun x => bitSign (c x)) S ^ 2 := by
            have := sq_le_sq.mpr (show |τ| ≤ |fourierCoeff (fun x => bitSign (c x)) S| by
              rwa [abs_of_pos hτ])
            exact this
          exact hsq.trans (Finset.single_le_sum (fun _ _ => sq_nonneg _) hS_in)
        have hdiff := (abs_le.mp (hEst (m + 1) hm (fun j : Fin (m + 1) => S ⟨j.1, by omega⟩))).1
        have hτ2 : 0 ≤ τ ^ 2 := sq_nonneg τ
        linarith
  have hsound_lvl : ∀ (m : ℕ) (hm : m ≤ n), 1 ≤ m →
      ∀ p ∈ glRun est τ m, τ ^ 2 / 4 ≤ glBucketWeight c m hm p := by
    intro m hm hm1 p hp
    cases m with
    | zero => omega
    | succ m' =>
      have hge : τ ^ 2 / 2 ≤ est (m' + 1) p := (Finset.mem_filter.mp hp).2
      have hdiff := (abs_le.mp (hEst (m' + 1) hm p)).2
      linarith
  refine ⟨?_, ?_, ?_⟩
  · intro S hS
    exact hcomplete_lvl n le_rfl S hS
  · intro S hS
    by_cases hn0 : n = 0
    · subst hn0
      have hpb := parseval_boolean c
      have h1 : fourierCoeff (fun x => bitSign (c x)) S ^ 2 = 1 := by
        have huniq : Finset.univ = ({S} : Finset (BitStr 0)) := by
          ext T; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext j; exact Fin.elim0 j
        rw [huniq, Finset.sum_singleton] at hpb
        exact hpb
      have habs : |fourierCoeff (fun x => bitSign (c x)) S| = 1 := by
        have hsq : |fourierCoeff (fun x => bitSign (c x)) S| ^ 2 = 1 ^ 2 := by
          rw [sq_abs, h1]; norm_num
        nlinarith [abs_nonneg (fourierCoeff (fun x => bitSign (c x)) S)]
      linarith
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hW := hsound_lvl n le_rfl hn1 S hS
      have hbucket : glBucket n le_rfl S = {S} := by
        ext R
        simp only [glBucket, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext j; exact h j
        · intro h j; rw [h]
      unfold glBucketWeight at hW
      rw [hbucket, Finset.sum_singleton] at hW
      have hsq : (τ / 2) ^ 2 ≤ |fourierCoeff (fun x => bitSign (c x)) S| ^ 2 := by
        rw [sq_abs]; linarith
      nlinarith [abs_nonneg (fourierCoeff (fun x => bitSign (c x)) S)]
  · intro m hm hm1
    have hact := gl_active_buckets_card_le hm c hτ (est m) (hEst m hm)
    have hsub : glRun est τ m ⊆ Finset.univ.filter fun p : Fin m → Bool => τ ^ 2 / 2 ≤ est m p := by
      cases m with
      | zero => omega
      | succ m' =>
        intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    have hcard_le : ((glRun est τ m).card : ℝ) ≤
        ((Finset.univ.filter fun p : Fin m → Bool => τ ^ 2 / 2 ≤ est m p).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    exact hcard_le.trans hact.2

/-- Total Qstat query complexity of `glRun` across all `n` levels (2 child bucket queries per
active prefix at level `m < n`) is at most `8 n / τ^2` (for `τ ∈ (0, 1]`). -/
theorem theorem4_4_gl_query_count_le {n : ℕ} (c : BitStr n → Bool)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (est : ∀ m : ℕ, (Fin m → Bool) → ℝ)
    (hEst : ∀ (m : ℕ) (hm : m ≤ n) (p : Fin m → Bool),
      |est m p - glBucketWeight c m hm p| ≤ τ ^ 2 / 4) :
    (∑ m ∈ Finset.range n, (2 * (glRun est τ m).card : ℝ)) ≤ 8 * (n : ℝ) / τ ^ 2 := by
  have hgl := (theorem4_4_goldreich_levin_qsq c hτ hτ1 est hEst).2.2
  have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
  have hτ2_le1 : τ ^ 2 ≤ 1 := by nlinarith
  have hterm (m : ℕ) (hm : m ∈ Finset.range n) :
      (2 * (glRun est τ m).card : ℝ) ≤ 8 / τ ^ 2 := by
    have hmn : m < n := Finset.mem_range.mp hm
    by_cases hm0 : m = 0
    · subst hm0
      have hcard0 : (glRun est τ 0).card = 1 := by simp [glRun]
      rw [hcard0, Nat.cast_one, mul_one, le_div_iff₀ hτ2]
      linarith
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hle := hgl m hmn.le hm1
      have h8 : 2 * (4 / τ ^ 2) = 8 / τ ^ 2 := by ring
      linarith
  calc ∑ m ∈ Finset.range n, (2 * (glRun est τ m).card : ℝ)
      ≤ ∑ _m ∈ Finset.range n, (8 / τ ^ 2) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * (8 / τ ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 8 * (n : ℝ) / τ ^ 2 := by ring

/-- **Lemma 4.5 (DNF heavy-Fourier subroutine via Theorem 4.4)**:
For any threshold `θ = ε / s ∈ (0, 1]`, replacing classical membership queries in Feldman's DNF
learner by `glRun` recovers every Fourier coefficient with `|f̂(S)| ≥ ε / s` (and only those with
`|f̂(S)| ≥ ε / (2s)`) using at most `8 n s^2 / ε^2` Qstat queries of tolerance `ε^2 / (4 s^2)`. -/
theorem lemma4_5_dnf_heavy_fourier_qsq {n s : ℕ} (hs : 0 < s) {ε : ℝ} (hε : 0 < ε)
    (hθ1 : ε / (s : ℝ) ≤ 1) (c : BitStr n → Bool) (est : ∀ m : ℕ, (Fin m → Bool) → ℝ)
    (hEst : ∀ (m : ℕ) (hm : m ≤ n) (p : Fin m → Bool),
      |est m p - glBucketWeight c m hm p| ≤ (ε / (s : ℝ)) ^ 2 / 4) :
    let U := glRun est (ε / (s : ℝ)) n
    (∀ S : BitStr n, ε / (s : ℝ) ≤ |fourierCoeff (fun x => bitSign (c x)) S| → S ∈ U) ∧
    (∀ S ∈ U, ε / (2 * (s : ℝ)) ≤ |fourierCoeff (fun x => bitSign (c x)) S|) ∧
    (∑ m ∈ Finset.range n, (2 * (glRun est (ε / (s : ℝ)) m).card : ℝ)) ≤
      8 * (n : ℝ) * (s : ℝ) ^ 2 / ε ^ 2 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hθ_pos : 0 < ε / (s : ℝ) := div_pos hε hs_pos
  have hgl := theorem4_4_goldreich_levin_qsq c hθ_pos hθ1 est hEst
  have hq := theorem4_4_gl_query_count_le c hθ_pos hθ1 est hEst
  refine ⟨hgl.1, ?_, ?_⟩
  · intro S hS
    have h := hgl.2.1 S hS
    have hdiv : ε / (s : ℝ) / 2 = ε / (2 * (s : ℝ)) := by field_simp [hs_pos.ne']
    linarith
  · refine hq.trans_eq ?_
    field_simp [hs_pos.ne', hε.ne']

end QatlibQuantumMachineLearning.Papers.QStatQuery20
