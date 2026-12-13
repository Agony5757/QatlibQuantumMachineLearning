module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Covert Verifiable Quantum Phase States Against Unidirectional and i.i.d. Ancilla-Free Adversaries

Formalization of Section 5 of:
* Abhishek Anand, Matthias C. Caro, Ari Karchmer, and Saachi Mutreja,
  "Covert Quantum Learning: Privately and Verifiably Learning from Quantum Data",
  arXiv:2510.07193v1 (2025).

Covers:
* **Section 5 Observation 4** (p. 34): impossibility of simultaneous `(ε, δ_c)`-completeness and
  Version-2 `(δ_s, δ_leak)`-privacy against general bidirectional quantum adversaries with quantum
  memory whenever single-copy phase learning succeeds and `δ_s < 1 - δ_c`.
* **Section 5.1 Theorem 8** (Algorithm 1, Eqs. (21)–(22), pp. 37–39): non-i.i.d. phase state
  certification soundness threshold (`|ω̂ - E[ω]| ≤ ε / (4n)` + `E[ω] ≤ 1 - ε/n` implies
  `ω̂ < 1 - 3ε/(4n)` rejection).
* **Section 5.2 Algorithms 2 & 3, Observation 5, Theorem 9** (Eqs. (17)–(18), (23)–(25), pp. 40–41):
  - Exact diagonal Pauli-`Z` mask `Z^r` and quantum phase oracle `O_f^{QPh}` commutation
    `Z^r O_f^{QPh} Z^r = O_f^{QPh}`, proving Algorithm 2/3 unit-probability completeness;
  - Exact Boolean Walsh orthogonality proving Eq. (24):
    `(1 / 2^n) ∑_r |ψ_f^{(r)}⟩⟨ψ_f^{(r)}| = (1 / 2^n) • I` (identical maximally mixed state
    independent of `f`, hence perfect unidirectional privacy `ρ_FQ = ρ_F ⊗ I / 2^n`);
  - Generalization to arbitrary non-uniform superpositions `∑_x α_x |x⟩` (p. 41).
* **Section 5.3 Observations 6–7 & Theorem 10** (Algorithm 6, Eqs. (54)–(63), pp. 48–51):
  - Exact completeness of the Hadamard/masked basis `∑_r |ψ^{(r)}⟩⟨ψ^{(r)}| = I` and invariance of
    `I / 2^n` under any mixed-unitary channel `E(·) = ∑_i p_i U_i (·) U_i†` conjugated by
    `O_f^{QPh}` (Observation 6, Eqs. (56)–(57));
  - Pre-oracle measurement fidelity drop `F ≤ (1 - δ_leak) + δ_leak / 2 = 1 - δ_leak / 2`
    (Observation 7, Eqs. (58), (63));
  - `m`-copy leakage-detection gap `ε_leak = 1 - (1 - δ_leak / 2)^m ≥ δ_leak / 2` (Theorem 10).
* **Section 5.4 Corollaries 3–4**: distinguishing robustness from fidelity `F ≥ 1 - ε` via
  trace-distance bound `√ε`, and separation margin preservation `p_succ(σ) ≥ p_succ(ideal) - √ε`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CovertQLearn25

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Observation 4 Impossibility & Theorem 8 Certification Threshold -/

/-- **Observation 4 (Impossibility Against General Bidirectional Quantum Adversaries, p. 34)**:
If an adversary with quantum memory swaps in `|+⟩^{⊗n}`, learns `f` from a single phase-state copy,
and simulates `O_f^{QPh}` identically, then the learner's acceptance probability under the adversary
equals its honest acceptance probability `p_honest ≥ 1 - δ_c`, while the adversary extracts `f` with
probability `δ_leak = 1`. Thus Version-2 privacy (`p_adv ≤ δ_s`) is impossible whenever
`δ_c + δ_s < 1`. -/
theorem observation4_bidirectional_impossibility {p_honest p_adv δc δs : ℝ}
    (hcomp : 1 - δc ≤ p_honest) (hindist : p_adv = p_honest) (hpriv : p_adv ≤ δs) :
    1 ≤ δc + δs := by
  linarith

/-- **Theorem 8 Certification Threshold Soundness (Section 5.1 Algorithm 1, pp. 37–38)**:
If `n ≥ 1`, `ε > 0`, the shadow-overlap estimate satisfies `|ω̂ - E_ω| ≤ ε / (4 n)`, and low
fidelity `⟨ψ_f | ρ | ψ_f⟩ < 1 - ε` implies `E_ω ≤ 1 - ε / n` (Theorem 5), then necessarily
`ω̂ ≤ 1 - 3 ε / (4 n)` (strictly `< 1 - 3 ε / (4 n)` when the estimation error is strict), causing
Algorithm 1 to reject. Conversely, for ideal copies `E_ω = 1` and `ω̂ = 1 ≥ 1 - 3 ε / (4 n)`,
Algorithm 1 accepts with probability `1`. -/
theorem theorem8_certification_threshold {n : ℕ} {ε Eω ωHat : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε) :
    (Eω ≤ 1 - ε / (n : ℝ) → |ωHat - Eω| < ε / (4 * (n : ℝ)) →
      ωHat < 1 - 3 * ε / (4 * (n : ℝ))) ∧
    (1 - 3 * ε / (4 * (n : ℝ)) < 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn)
  constructor
  · intro hE hdiff
    have hhi : ωHat - Eω < ε / (4 * (n : ℝ)) := (abs_lt.mp hdiff).2
    have hrew : ε / (n : ℝ) - ε / (4 * (n : ℝ)) = 3 * ε / (4 * (n : ℝ)) := by
      field_simp [ne_of_gt hn_pos]; ring
    linarith
  · have hpos : 0 < 3 * ε / (4 * (n : ℝ)) := by positivity
    linarith

/-! ## Section 2: Exact Phase Oracle, Pauli-Z Masking, and Observation 5 (Algorithms 2 & 3) -/

/-- Sign factor `(-1)^b : ℂ` for a Boolean `b`. -/
def boolSign (b : Bool) : ℂ := if b then -1 else 1

/-- Boolean inner product `r · x = (∑_i 1[r_i ∧ x_i]) mod 2` on `Fin n → Bool`. -/
def boolDot {n : ℕ} (r x : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if r i && x i then (1 : ℕ) else 0) % 2 = 1)

/-- Helper: `boolSign (xor a b) = boolSign a * boolSign b`. -/
theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> simp [boolSign]

/-- Helper: `star (boolSign b) = boolSign b` and `boolSign b * boolSign b = 1`. -/
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

theorem star_boolSign (b : Bool) : star (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

/-- Exact multiplicative character form of `boolSign (boolDot r x)`:
`boolSign (boolDot r x) = ∏ i : Fin n, boolSign (r i && x i)`. -/
theorem boolSign_boolDot {n : ℕ} (r x : Fin n → Bool) :
    boolSign (boolDot r x) = ∏ i : Fin n, boolSign (r i && x i) := by
  unfold boolDot
  have hgen : ∀ (s : Finset (Fin n)) (f : Fin n → Bool),
      boolSign (decide ((∑ i ∈ s, if f i then (1 : ℕ) else 0) % 2 = 1)) =
      ∏ i ∈ s, boolSign (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [boolSign]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.prod_cons, ← ih]
      set k : ℕ := ∑ i ∈ s, if f i then (1 : ℕ) else 0
      cases hfa : f a
      · simp [boolSign]
      · simp only [↓reduceIte, boolSign]
        by_cases hk : k % 2 = 1
        · have h1 : (1 + k) % 2 ≠ 1 := by omega
          simp [hk, h1]
        · have h1 : (1 + k) % 2 = 1 := by omega
          simp [hk, h1]
  exact hgen Finset.univ (fun i => r i && x i)

/-- Exact Boolean Walsh orthogonality on `Fin n → Bool`:
`∑_{r : Fin n → Bool} boolSign (boolDot r x) * boolSign (boolDot r y) = if x = y then 2^n else 0`. -/
theorem walsh_sum_orthogonality {n : ℕ} (x y : Fin n → Bool) :
    ∑ r : Fin n → Bool, boolSign (boolDot r x) * boolSign (boolDot r y) =
      if x = y then ((2 ^ n : ℕ) : ℂ) else 0 := by
  have hterm : ∀ r : Fin n → Bool,
      boolSign (boolDot r x) * boolSign (boolDot r y) =
      ∏ i : Fin n, boolSign (r i && xor (x i) (y i)) := by
    intro r
    rw [boolSign_boolDot, boolSign_boolDot, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro i _
    rw [← boolSign_xor]
    cases r i <;> cases x i <;> cases y i <;> rfl
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => boolSign (b && xor (x i) (y i)))]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Bool.xor_self, Bool.and_false, boolSign, Fintype.sum_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i₀ : Fin n, x i₀ ≠ y i₀ := by
      by_contra hall
      apply hxy; funext i; by_contra hi; exact hall ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ i₀)
    have hxor : xor (x i₀) (y i₀) = true := by
      cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all
    simp [hxor, boolSign]

/-- Diagonal quantum phase oracle `O_f^{QPh} |x⟩ = (-1)^{f(x)} |x⟩` (Eq. (17)). -/
def phaseOracle {n : ℕ} (f : (Fin n → Bool) → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (fun x => boolSign (f x))

/-- Diagonal Pauli-`Z` masking operator `Z^r |x⟩ = (-1)^{r · x} |x⟩` (Algorithm 2). -/
def pauliZMask {n : ℕ} (r : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal (fun x => boolSign (boolDot r x))

/-- Ideal quantum phase state `|ψ_f^{Ph}⟩ = 2^{-n/2} ∑_x (-1)^{f(x)} |x⟩` (Eq. (18)). -/
noncomputable def phaseState {n : ℕ} (f : (Fin n → Bool) → Bool) : (Fin n → Bool) → ℂ :=
  fun x => (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * boolSign (f x)

/-- Masked phase state `|ψ_f^{(r)}⟩ = 2^{-n/2} ∑_x (-1)^{r·x ⊕ f(x)} |x⟩` (Algorithm 2 Step 3). -/
noncomputable def maskedPhaseState {n : ℕ} (f : (Fin n → Bool) → Bool) (r : Fin n → Bool) :
    (Fin n → Bool) → ℂ :=
  fun x => (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * boolSign (boolDot r x) * boolSign (f x)

/-- Rank-1 density projector `|ψ⟩⟨ψ|`. -/
def ketBra {α : Type*} (ψ : α → ℂ) : Matrix α α ℂ :=
  Matrix.of fun x y => ψ x * star (ψ y)

/-- **Observation 5(i) Completeness of Algorithms 2 & 3 (Section 5.2, p. 40)**:
The Pauli-`Z` mask `Z^r` commutes with `O_f^{QPh}` and satisfies `Z^r O_f^{QPh} Z^r = O_f^{QPh}`
(and `O_f^{QPh}` is unitary and self-adjoint). Consequently, applying `Z^r` after the oracle yields
the exact phase state `|ψ_f^{Ph}⟩` with probability `1`. -/
theorem observation5_completeness_commutation {n : ℕ}
    (f : (Fin n → Bool) → Bool) (r : Fin n → Bool) :
    pauliZMask r * phaseOracle f * pauliZMask r = phaseOracle f ∧
    (phaseOracle f)ᴴ * phaseOracle f = 1 ∧
    (∀ x : Fin n → Bool, boolSign (boolDot r x) * maskedPhaseState f r x = phaseState f x) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold pauliZMask phaseOracle
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    calc boolSign (boolDot r x) * boolSign (f x) * boolSign (boolDot r x)
        = (boolSign (boolDot r x) * boolSign (boolDot r x)) * boolSign (f x) := by ring
      _ = boolSign (f x) := by rw [boolSign_mul_self, one_mul]
  · unfold phaseOracle
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [Matrix.mul_apply, Matrix.diagonal_apply, star_boolSign, boolSign_mul_self]
    · simp [Matrix.mul_apply, Matrix.diagonal_apply, hxy]
  · intro x
    unfold maskedPhaseState phaseState
    calc boolSign (boolDot r x) * ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * boolSign (boolDot r x) * boolSign (f x))
        = (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * (boolSign (boolDot r x) * boolSign (boolDot r x)) * boolSign (f x) := by ring
      _ = (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * boolSign (f x) := by rw [boolSign_mul_self, mul_one]

/-- **Observation 5(ii) Perfect Unidirectional Privacy (Section 5.2 Eq. (24), pp. 40–41)**:
Averaging the oracle response `|ψ_f^{(r)}⟩⟨ψ_f^{(r)}|` uniformly over the private mask
`r ∈ {0, 1}^n` yields the EXACT maximally mixed state `(1 / 2^n) • I` for EVERY Boolean function `f`:
  `(1 / 2^n) ∑_r |ψ_f^{(r)}⟩⟨ψ_f^{(r)}| = (1 / 2^n) • I`.
Since the reduced state on the eavesdropper's quantum channel is independent of `f`, the joint
classical-quantum state factorizes as `ρ_{FQ} = ρ_F ⊗ (I / 2^n)` and leaks zero information. -/
theorem observation5_unidirectional_privacy_eq24 {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (∑ r : Fin n → Bool, ketBra (maskedPhaseState f r)) =
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h2n_ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h2n_pos)
  have hsqrt_sq : ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)) *
      star ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)) = (1 : ℂ) / ((2 ^ n : ℕ) : ℂ) := by
    have hreal : (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) =
        ((2 ^ n : ℕ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (le_of_lt h2n_pos)
    have hsq_ne : (Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) ≠ 0 := by
      intro h; rw [h, zero_mul] at hreal; exact h2n_ne hreal.symm
    simp only [one_div, map_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_inv, hreal]
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, ketBra, Matrix.of_apply, maskedPhaseState,
    smul_eq_mul, Matrix.one_apply]
  have hsum : ∑ r : Fin n → Bool,
      ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * boolSign (boolDot r x) * boolSign (f x)) *
      star ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * boolSign (boolDot r y) * boolSign (f y)) =
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) * (boolSign (f x) * boolSign (f y)) *
        (∑ r : Fin n → Bool, boolSign (boolDot r x) * boolSign (boolDot r y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    simp only [star_mul, star_boolSign]
    have hrew : ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * boolSign (boolDot r x) * boolSign (f x)) *
        (boolSign (f y) * (boolSign (boolDot r y) * star (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ))) =
        ((1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ) * star (1 / Real.sqrt ((2 ^ n : ℕ) : ℝ) : ℂ)) *
        (boolSign (f x) * boolSign (f y)) *
        (boolSign (boolDot r x) * boolSign (boolDot r y)) := by ring
    rw [hrew, hsqrt_sq]
  rw [hsum, walsh_sum_orthogonality x y]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, boolSign_mul_self, mul_one]
    field_simp [h2n_ne]
  · simp [hxy]

/-- **Non-Uniform Superposition Privacy Generalization (Section 5.2, p. 41)**:
Replacing `|+⟩^{⊗n}` by an arbitrary superposition `∑_x α_x |x⟩`, averaging over random `Z^r`
masks yields the diagonal decohered density matrix `diag(|α_x|²)`, still completely independent of `f`! -/
theorem observation5_nonuniform_superposition_privacy {n : ℕ}
    (f : (Fin n → Bool) → Bool) (α : (Fin n → Bool) → ℂ) :
    let ψr : (Fin n → Bool) → (Fin n → Bool) → ℂ :=
      fun r x => α x * boolSign (boolDot r x) * boolSign (f x)
    ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (∑ r : Fin n → Bool, ketBra (ψr r)) =
      Matrix.diagonal (fun x => α x * star (α x)) := by
  dsimp only
  have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h2n_ne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt h2n_pos)
  ext x y
  simp only [Matrix.smul_apply, Matrix.sum_apply, ketBra, Matrix.of_apply, smul_eq_mul,
    Matrix.diagonal_apply]
  have hsum : ∑ r : Fin n → Bool,
      (α x * boolSign (boolDot r x) * boolSign (f x)) *
      star (α y * boolSign (boolDot r y) * boolSign (f y)) =
      (α x * star (α y)) * (boolSign (f x) * boolSign (f y)) *
        (∑ r : Fin n → Bool, boolSign (boolDot r x) * boolSign (boolDot r y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r _
    simp only [star_mul, star_boolSign]; ring
  rw [hsum, walsh_sum_orthogonality x y]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, boolSign_mul_self, mul_one]
    field_simp [h2n_ne]
  · simp [hxy]

/-! ## Section 3: i.i.d. Ancilla-Free Adversaries — Observations 6–7 & Theorem 10 (Section 5.3) -/

/-- **Observation 6 (Measurement-Free Ancilla-Free Privacy, Section 5.3 Eqs. (54)–(57), p. 48)**:
(i) The Hadamard/masked basis `{|ψ^{(r)}⟩}_r` is a complete orthonormal resolution of identity:
    `∑_r |ψ^{(r)}⟩⟨ψ^{(r)}| = I`.
(ii) For ANY mixed-unitary channel `E(M) = ∑_j p_j U_j M U_j†` (`∑ p_j = 1`, `U_j U_j† = I`),
     conjugating `E(I / 2^n)` by `O_f^{QPh}` leaves the maximally mixed state `I / 2^n` invariant:
     `O_f^{QPh} E(I / 2^n) (O_f^{QPh})† = I / 2^n`, independent of `f`! -/
theorem observation6_mixed_unitary_privacy {n : ℕ} {J : Type*} [Fintype J]
    (f : (Fin n → Bool) → Bool)
    (p : J → ℝ) (hp : ∑ j : J, p j = 1)
    (U : J → Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : ∀ j : J, U j * (U j)ᴴ = 1) :
    let ψ0 : (Fin n → Bool) → (Fin n → Bool) → ℂ := maskedPhaseState (fun _ => false)
    let ρPre : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (∑ r : Fin n → Bool, ketBra (ψ0 r))
    let Eρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      ∑ j : J, (p j : ℂ) • (U j * ρPre * (U j)ᴴ)
    ρPre = ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) ∧
    phaseOracle f * Eρ * (phaseOracle f)ᴴ =
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  dsimp only
  have hρPre : ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) •
      (∑ r : Fin n → Bool, ketBra (maskedPhaseState (fun _ => false) r)) =
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
    observation5_unidirectional_privacy_eq24 (fun _ => false)
  refine ⟨hρPre, ?_⟩
  rw [hρPre]
  have hE : ∑ j : J, (p j : ℂ) • (U j * (((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) •
      (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * (U j)ᴴ) =
      ((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    have hterm : ∀ j : J, (p j : ℂ) • (U j * (((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) •
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) * (U j)ᴴ) =
        (p j : ℂ) • (((1 : ℂ) / ((2 ^ n : ℕ) : ℂ)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
      intro j
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU j]
    simp_rw [hterm]
    rw [← Finset.sum_smul]
    have hpC : (∑ j : J, (p j : ℂ)) = 1 := by exact_mod_cast hp
    rw [hpC, one_smul]
  rw [hE, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hOunit : phaseOracle f * (phaseOracle f)ᴴ = 1 := by
    have hH : (phaseOracle f)ᴴ = phaseOracle f := by
      unfold phaseOracle
      ext x y
      by_cases hxy : x = y
      · subst hxy; simp [Matrix.conjTranspose_apply, star_boolSign]
      · simp [Matrix.conjTranspose_apply, hxy, Ne.symm hxy]
    rw [hH]
    have h := (observation5_completeness_commutation f (fun _ => false)).2.1
    rwa [hH] at h
  rw [hOunit]

/-- **Observation 7 & Theorem 10 Fidelity-Drop and `m`-Copy Leakage Gap (Section 5.3 Eqs. (58), (63))**:
(i) If a pre-oracle measurement happens with probability `δ_leak ∈ [0, 1]` and reduces bipartite
    fidelity to at most `1/2` (from Schmidt rank `≤ 2^{n-1}` vs `2^n`, Eq. (63)), then the
    averaged single-copy fidelity satisfies `F ≤ (1 - δ_leak) · 1 + δ_leak · (1/2) = 1 - δ_leak / 2`.
(ii) Across `m ≥ 1` i.i.d. copies, `F^m ≤ (1 - δ_leak / 2)^m = 1 - ε_leak`, where the detection
     gap satisfies `δ_leak / 2 ≤ ε_leak := 1 - (1 - δ_leak / 2)^m < 1` for `δ_leak ∈ (0, 1]`. -/
theorem observation7_and_theorem10_fidelity_drop {δ_leak F_free F_meas : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hδ0 : 0 ≤ δ_leak) (hδ1 : δ_leak ≤ 1)
    (hfree : F_free ≤ 1) (hmeas : F_meas ≤ 1 / 2) :
    let F_avg := (1 - δ_leak) * F_free + δ_leak * F_meas
    let ε_leak := 1 - (1 - δ_leak / 2) ^ m
    F_avg ≤ 1 - δ_leak / 2 ∧
    (0 ≤ F_avg → F_avg ^ m ≤ 1 - ε_leak) ∧
    δ_leak / 2 ≤ ε_leak := by
  dsimp only
  have havg : (1 - δ_leak) * F_free + δ_leak * F_meas ≤ 1 - δ_leak / 2 := by nlinarith
  have h1m_le1 : 1 - δ_leak / 2 ≤ 1 := by linarith
  have h1m_nn : 0 ≤ 1 - δ_leak / 2 := by linarith
  have hpow_le : (1 - δ_leak / 2) ^ m ≤ 1 - δ_leak / 2 := by
    have hstep : ∀ k : ℕ, 1 ≤ k → (1 - δ_leak / 2) ^ k ≤ 1 - δ_leak / 2 := by
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
        rw [pow_succ]
        have hk'_le : (1 - δ_leak / 2) ^ k' ≤ 1 := pow_le_one₀ h1m_nn h1m_le1
        nlinarith
    exact hstep m hm
  refine ⟨havg, ?_, by linarith⟩
  intro hnn
  have h := pow_le_pow_left₀ hnn havg m
  linarith

/-! ## Section 4: Corollaries 3–4 Distinguishing Robustness via Fidelity-to-Trace-Distance -/

/-- **Corollaries 3–4 Distinguishing Robustness Bound (Section 5.4, p. 42 & p. 53)**:
If a quantum distinguishing algorithm `A` succeeds on the ideal `m`-copy phase state with
probability at least `p_ideal`, and the certified state `σ` satisfies fidelity `F ≥ 1 - ε`
(`0 ≤ ε ≤ 1`), then by Fuchs–van de Graaf `D(σ, |ψ⟩⟨ψ|) ≤ √(1 - F) ≤ √ε` the success probability
on `σ` is at least `p_ideal - √ε`. In particular, if `p_ideal ≥ 3/4` and `ε ≤ 1/64`, then
`p_succ ≥ 5/8 > 1/2`, enabling majority-vote amplification to arbitrary error `δ`. -/
theorem corollaries34_distinguishing_robustness {p_ideal p_actual F ε : ℝ}
    (hF : 1 - ε ≤ F)
    (hFvdG : p_ideal - p_actual ≤ Real.sqrt (1 - F)) :
    p_ideal - Real.sqrt ε ≤ p_actual ∧
    (3 / 4 ≤ p_ideal → ε ≤ 1 / 64 → 5 / 8 ≤ p_actual) := by
  have hsqrt : Real.sqrt (1 - F) ≤ Real.sqrt ε := Real.sqrt_le_sqrt (by linarith)
  have h1 : p_ideal - Real.sqrt ε ≤ p_actual := by linarith
  refine ⟨h1, ?_⟩
  intro hp hε64
  have hsq : Real.sqrt ε ≤ 1 / 8 := by
    have h := Real.sqrt_le_sqrt hε64
    have h64 : Real.sqrt (1 / 64 : ℝ) = 1 / 8 := by
      rw [show (1 / 64 : ℝ) = (1 / 8) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

end QatlibQuantumMachineLearning.Papers.CovertQLearn25
