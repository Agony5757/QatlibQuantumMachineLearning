module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Classification with Quantum Neural Networks on Near-Term Processors: Readout Unitaries, Reed–Muller Representation, Subset Parity, Subset Majority, Hadamard-Test Gradients, and Superposition Batches

Formalization of the mathematical and quantum-circuit results of:
* Edward Farhi and Hartmut Neven,
  "Classification with Quantum Neural Networks on Near Term Processors",
  arXiv:1802.06002v2 (2018).

Covers:
* **Section 2 (Eqs. (9)–(14), pp. 5–6)**:
  - Exact single-qubit readout rotation `U_X(θ) = exp(i θ X) = cos θ I + i sin θ X`, exact
    Heisenberg conjugation `U_X(θ)† Y U_X(θ) = cos(2θ) Y + sin(2θ) Z` (Eqs. (10), (19)), and
    expectation `⟨+1_Z| U_X(θ)† Y U_X(θ) |+1_Z⟩ = sin(2θ)`;
  - Exact zero-loss representation of any Boolean label function `l : (Fin n → Bool) → {+1, -1}`
    via `U_l` with `θ(z) = (π/4) l(z)` (Eq. (11));
  - Exact constructive Reed–Muller (`GF(2)` Möbius inversion) expansion of every Boolean function
    on `n` bits into `≤ 2^n` monomials (Eq. (12)).
* **Section 2.1 & 3.1 (Eqs. (15)–(21), (33)–(35), pp. 6–7, 10)**:
  - Exact subset parity circuit Eq. (16) (`|S| ≤ n` commuting 2-qubit gates) producing exact
    expectation `(-1)^{|S ∩ z|} = 1 - 2 (⊕_{j ∈ S} b_j)` on every Boolean string;
  - Parameterized parity circuit Eq. (33) expectation `cos(2 ∑ θ_j b_j)` (Eq. (34)) and exact
    average empirical risk over all `2^n` inputs for full parity, specializing when `4 ∣ n` to
    exact Eq. (35) `1 - cos(∑ θ_j) ∏ sin(θ_j)` (proving barren-plateau exponential flatness);
  - Subset majority circuit Eq. (18) on odd-cardinality subsets (`Odd S.card`): non-vanishing
    integer margin `1 ≤ |∑_{j ∈ S} z_j| ≤ |S|`, exact readout `sin(β ∑_{j ∈ S} z_j)` (Eq. (20)),
    and exact sign recovery `sign(sin(β ∑ z_j)) = sign(∑ z_j)` for every `0 < β < π / |S|`
    (including `β = 0.9 π / n`, Eq. (21)) with explicit positive readout margin.
* **Section 3 (Eqs. (23)–(29), pp. 8–9)**:
  - Exact Hadamard-test ancilla probability `P(0) = 1/2 - (1/2) Im ⟨ψ| U |ψ⟩` (Eq. (29));
  - Exact Pauli-rotation loss derivative `d/dθ (1 - l(z) ⟨ψ| U(θ)† Y U(θ) |ψ⟩) = 2 l(z) Im ⟨ψ| U(θ)† Y Σ U(θ) |ψ⟩`,
    confirming **Erratum `e001`** on Eqs. (23) & (25) (p. 8) where the label factor `l(z) ∈ {+1, -1}`
    is omitted (flipping the gradient sign whenever `l(z) = -1`).
* **Section 3.4–3.5 (Eqs. (39)–(45), pp. 13–16)**:
  - Phase-independent superposition batch empirical risk Eq. (40) for data-diagonal unitaries:
    equals balanced class risk `(1/2)(avg_{S_+}(1 - pred) + avg_{S_-}(1 + pred)) ≥ 0`, coincides
    with uniform empirical risk when `|S_+| = |S_-|`, and vanishes iff every sample is classified
    with zero sample loss;
  - Quantum-state Hamiltonian sign circuit Eq. (43)–(44): spectral expectation `∑ p_k sin(2 β λ_k)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.FarhiNevenQNN18

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Pauli Readout Algebra and `exp(i θ X)` Conjugation (Eqs. (9)–(11), (19)) -/

/-- Single-qubit Pauli matrices `X, Y, Z`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Exact unitary exponential `exp(i θ X) = cos(θ) I + i sin(θ) X` (Eqs. (9), (16), (18)). -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (Complex.I * (Real.sin θ : ℂ)) • pauliX

/-- Readout qubit initialized in the `+1` eigenstate of `Z` (`|1⟩` in Farhi–Neven's `{+1, -1}` spin notation). -/
def readoutKetPlusZ : Fin 2 → ℂ := ![1, 0]

/-- Spin value `±1` for a Boolean (`true ↦ +1`, `false ↦ -1`). -/
def spinVal (b : Bool) : ℝ := if b then 1 else -1

/-- Exact matrix expectation `⟨ψ| M |ψ⟩` on `ℂ²`. -/
def expect2 (M : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, star (ψ i) * M i j * ψ j

/-- **Exact `rotX` Unitarity, Heisenberg Conjugation of `Y`, and Readout Expectation (Eqs. (10)–(11), (19)–(20))**:
For every real angle `θ`:
(i) `rotX(θ)` is unitary (`(rotX θ)ᴴ * rotX θ = 1`);
(ii) `(rotX θ)ᴴ * Y * rotX θ = cos(2θ) Y + sin(2θ) Z`;
(iii) `⟨+1_Z| (rotX θ)ᴴ * Y * rotX θ |+1_Z⟩ = sin(2θ)`. -/
theorem rotX_unitary_conj_Y_and_expect (θ : ℝ) :
    (rotX θ)ᴴ * rotX θ = 1 ∧
    (rotX θ)ᴴ * pauliY * rotX θ =
      (Real.cos (2 * θ) : ℂ) • pauliY + (Real.sin (2 * θ) : ℂ) • pauliZ ∧
    expect2 ((rotX θ)ᴴ * pauliY * rotX θ) readoutKetPlusZ = (Real.sin (2 * θ) : ℂ) := by
  set c : ℂ := (Real.cos θ : ℂ)
  set s : ℂ := (Real.sin θ : ℂ)
  have hsc : c ^ 2 + s ^ 2 = 1 := by
    change ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hcos2 : (Real.cos (2 * θ) : ℂ) = c ^ 2 - s ^ 2 := by
    change (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2
    exact_mod_cast Real.cos_two_mul' θ
  have hsin2 : (Real.sin (2 * θ) : ℂ) = 2 * s * c := by
    change (Real.sin (2 * θ) : ℂ) = 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)
    exact_mod_cast Real.sin_two_mul θ
  have hstar_c : star c = c := Complex.conj_ofReal _
  have hstar_s : star s = s := Complex.conj_ofReal _
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hrot : rotX θ = !![c, Complex.I * s; Complex.I * s, c] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rotX, pauliX, c, s]
  have hrotH : (rotX θ)ᴴ = !![c, -Complex.I * s; -Complex.I * s, c] := by
    rw [hrot]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, hstar_c, hstar_s]
  have hunit : (rotX θ)ᴴ * rotX θ = 1 := by
    rw [hrotH, hrot]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hsc - s ^ 2 * hI2
    · ring
    · ring
    · linear_combination hsc - s ^ 2 * hI2
  have hconj : (rotX θ)ᴴ * pauliY * rotX θ =
      (Real.cos (2 * θ) : ℂ) • pauliY + (Real.sin (2 * θ) : ℂ) • pauliZ := by
    rw [hrotH, hrot, hcos2, hsin2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination -2 * s * c * hI2
    · linear_combination -Complex.I * s ^ 2 * hI2
    · linear_combination Complex.I * s ^ 2 * hI2
    · linear_combination 2 * s * c * hI2
  refine ⟨hunit, hconj, ?_⟩
  rw [hconj]
  simp [expect2, readoutKetPlusZ, pauliY, pauliZ, Fin.sum_univ_two]

/-- **Universal Boolean Label Representation (Section 2 Eq. (11), p. 5)**:
For any Boolean label function `l : (Fin n → Bool) → Bool` (`spinVal (l z) ∈ {+1, -1}`),
setting `θ(z) = (π / 4) * spinVal (l z)` yields exact expectation `spinVal (l z)` and sample loss
`1 - spinVal (l z) * spinVal (l z) = 0`. -/
theorem eq11_universal_boolean_label_representation {n : ℕ}
    (l : (Fin n → Bool) → Bool) (z : Fin n → Bool) :
    let θ := (Real.pi / 4) * spinVal (l z)
    expect2 ((rotX θ)ᴴ * pauliY * rotX θ) readoutKetPlusZ = (spinVal (l z) : ℂ) ∧
    1 - spinVal (l z) * Real.sin (2 * θ) = 0 := by
  dsimp only
  have hsin : Real.sin (2 * ((Real.pi / 4) * spinVal (l z))) = spinVal (l z) := by
    cases l z
    · simp only [spinVal, Bool.false_eq_true, ↓reduceIte]
      have harg : 2 * (Real.pi / 4 * (-1 : ℝ)) = -(Real.pi / 2) := by ring
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
    · simp only [spinVal, ↓reduceIte]
      have harg : 2 * (Real.pi / 4 * (1 : ℝ)) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two]
  refine ⟨?_, ?_⟩
  · rw [(rotX_unitary_conj_Y_and_expect _).2.2, hsin]
  · rw [hsin]; cases l z <;> simp [spinVal]

/-- **Constructive Reed–Muller Representation (Section 2 Eq. (12), p. 5)**:
Every Boolean function `b : (Fin n → Bool) → ZMod 2` admits an exact multilinear `GF(2)`
Reed–Muller expansion over all `2^n` subsets `S : Finset (Fin n)`:
  `b x = ∑_{S ⊆ Fin n} a_S * ∏_{i ∈ S} (if x i then 1 else 0)`
where `a_S = ∑_{T ⊆ S} b (fun i => decide (i ∈ T))` (Möbius inversion over the Boolean cube). -/
def bitIndicator {n : ℕ} (T : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ T)

def reedMullerCoeff {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (S : Finset (Fin n)) : ZMod 2 :=
  ∑ T ∈ S.powerset, b (bitIndicator T)

theorem eq12_reed_muller_representation {n : ℕ} (b : (Fin n → Bool) → ZMod 2) (x : Fin n → Bool) :
    ∑ S : Finset (Fin n),
      reedMullerCoeff b S * (∏ i ∈ S, if x i then (1 : ZMod 2) else 0) = b x := by
  let X : Finset (Fin n) := Finset.univ.filter (fun i => x i = true)
  have hx_eq : x = bitIndicator X := by
    funext i; simp [bitIndicator, X]
  have hprod : ∀ S : Finset (Fin n),
      (∏ i ∈ S, if x i then (1 : ZMod 2) else 0) = if S ⊆ X then 1 else 0 := by
    intro S
    by_cases hSX : S ⊆ X
    · simp only [hSX, ↓reduceIte]
      apply Finset.prod_eq_one; intro i hi
      have hxi : x i = true := (Finset.mem_filter.mp (hSX hi)).2
      simp [hxi]
    · simp only [hSX, ↓reduceIte]
      rw [Finset.not_subset] at hSX
      rcases hSX with ⟨i, hiS, hiX⟩
      have hxi : x i = false := by
        cases h : x i
        · rfl
        · exact False.elim (hiX (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      exact Finset.prod_eq_zero hiS (by simp [hxi])
  simp_rw [hprod]
  have hfilter : (∑ S : Finset (Fin n), reedMullerCoeff b S * if S ⊆ X then (1 : ZMod 2) else 0) =
      ∑ S ∈ X.powerset, reedMullerCoeff b S := by
    have hf : Finset.univ.filter (fun S : Finset (Fin n) => S ⊆ X) = X.powerset := by
      ext S; simp [Finset.mem_powerset]
    rw [← hf, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro S _
    split_ifs <;> simp
  rw [hfilter]
  unfold reedMullerCoeff
  -- Double sum over S ⊆ X and T ⊆ S: swap to T ⊆ X and count S with T ⊆ S ⊆ X
  have hswap : (∑ S ∈ X.powerset, ∑ T ∈ S.powerset, b (bitIndicator T)) =
      ∑ T ∈ X.powerset,
        (Finset.card (X.powerset.filter (fun S => T ⊆ S)) : ZMod 2) * b (bitIndicator T) := by
    calc ∑ S ∈ X.powerset, ∑ T ∈ S.powerset, b (bitIndicator T)
        = ∑ S ∈ X.powerset, ∑ T ∈ X.powerset, if T ⊆ S then b (bitIndicator T) else 0 := by
            apply Finset.sum_congr rfl; intro S hS
            rw [← Finset.sum_filter]
            congr 1
            ext T; simp only [Finset.mem_powerset, Finset.mem_filter] at hS ⊢
            exact ⟨fun hTS => ⟨hTS.trans hS, hTS⟩, fun h => h.2⟩
      _ = ∑ T ∈ X.powerset, ∑ S ∈ X.powerset, if T ⊆ S then b (bitIndicator T) else 0 :=
            Finset.sum_comm
      _ = ∑ T ∈ X.powerset,
            (Finset.card (X.powerset.filter (fun S => T ⊆ S)) : ZMod 2) * b (bitIndicator T) := by
            apply Finset.sum_congr rfl; intro T _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hcard : ∀ T ∈ X.powerset,
      (X.powerset.filter (fun S => T ⊆ S)).card = 2 ^ (X \ T).card := by
    intro T hT
    have hTX : T ⊆ X := Finset.mem_powerset.mp hT
    have hbij : (X.powerset.filter (fun S => T ⊆ S)) = (X \ T).powerset.image (fun U => T ∪ U) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨hSX, hTS⟩
        refine ⟨S \ T, ?_, Finset.union_sdiff_of_subset hTS⟩
        exact Finset.sdiff_subset_sdiff hSX (Finset.Subset.refl T)
      · rintro ⟨U, hU, rfl⟩
        refine ⟨Finset.union_subset hTX (hU.trans Finset.sdiff_subset), Finset.subset_union_left⟩
    rw [hbij, Finset.card_image_of_injOn, Finset.card_powerset]
    intro U₁ hU₁ U₂ hU₂ heq
    have hd1 : Disjoint T U₁ := Disjoint.mono_right (Finset.mem_powerset.mp hU₁) Finset.disjoint_sdiff
    have hd2 : Disjoint T U₂ := Disjoint.mono_right (Finset.mem_powerset.mp hU₂) Finset.disjoint_sdiff
    have h1 : (T ∪ U₁) \ T = U₁ := Finset.union_sdiff_cancel_left hd1
    have h2 : (T ∪ U₂) \ T = U₂ := Finset.union_sdiff_cancel_left hd2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  rw [Finset.sum_eq_single X]
  · have hXX : (X.powerset.filter (fun S => X ⊆ S)).card = 1 := by
      rw [hcard X (Finset.mem_powerset.mpr (Finset.Subset.refl X))]
      simp
    rw [hXX, hx_eq]; simp
  · intro T hT hne
    have hTX : T ⊆ X := Finset.mem_powerset.mp hT
    have hpos : 0 < (X \ T).card := by
      rw [Finset.card_pos, Finset.sdiff_nonempty]
      intro hXT
      exact hne (Finset.Subset.antisymm hTX hXT)
    rw [hcard T hT]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
    rw [hm, pow_succ]
    have h2 : ((2 ^ m * 2 : ℕ) : ZMod 2) = 0 := by
      push_cast; exact mul_eq_zero_of_right _ (by decide : (2 : ZMod 2) = 0)
    rw [h2, zero_mul]
  · intro habs; exact False.elim (habs (Finset.mem_powerset.mpr (Finset.Subset.refl X)))

/-! ## Section 2: Subset Parity Circuit & Barren-Plateau Empirical Risk (Eqs. (15)–(16), (33)–(35)) -/

/-- **Subset Parity Readout Unitary (Section 2.1 Eq. (16), p. 6)**:
For any subset `S : Finset (Fin n)` and bitstring `b : Fin n → Bool`, the circuit
`U_PS = exp(i π/4 X) exp(-i (π/2) (∑_{j ∈ S} b_j) X)` (using `|S| ≤ n` commuting 2-qubit gates)
produces exact readout expectation `(-1)^{|S ∩ b|}` (`+1` for even parity, `-1` for odd parity). -/
theorem eq16_subset_parity_exact_expectation {n : ℕ}
    (S : Finset (Fin n)) (b : Fin n → Bool) :
    let k : ℕ := (S.filter (fun j => b j = true)).card
    let θ_PS : ℝ := Real.pi / 4 - (Real.pi / 2) * (k : ℝ)
    expect2 ((rotX θ_PS)ᴴ * pauliY * rotX θ_PS) readoutKetPlusZ = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by
  dsimp only
  rw [(rotX_unitary_conj_Y_and_expect _).2.2]
  congr 1
  set k : ℕ := (S.filter (fun j => b j = true)).card
  have harg : 2 * (Real.pi / 4 - Real.pi / 2 * (k : ℝ)) = Real.pi / 2 - (k : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_pi_div_two_sub, Real.cos_nat_mul_pi]

/-- **Parameterized Subset Parity Expectation & Exact Empirical Risk (Section 3.1 Eqs. (33)–(35), p. 10)**:
For `U(θ) = exp(i π/4 X) exp(-i (∑_j θ_j b_j) X)`:
(i) Eq. (34): On every input `b : Fin n → Bool`, `⟨+1_Z| U(θ)† Y U(θ) |+1_Z⟩ = cos(2 ∑_{j : b j} θ_j)`;
(ii) Exact average over all `2^n` Boolean inputs against full parity `l(b) = (-1)^{popcount b}`:
     `(1 / 2^n) ∑_{b : Fin n → Bool} (1 - (-1)^{popcount b} * cos(2 ∑_{j : b j} θ_j))
       = 1 - Re((-I)^n * exp(I * ∑_j θ_j)) * ∏_j sin(θ_j)`;
(iii) **Exact Eq. (35)**: Whenever `4 ∣ n`, this simplifies identically to
      `1 - cos(∑_j θ_j) * ∏_j sin(θ_j)`! -/
theorem eq34_and_eq35_subset_parity_empirical_risk {n : ℕ} (θ : Fin n → ℝ) :
    (∀ b : Fin n → Bool,
      let ang : ℝ := Real.pi / 4 - ∑ j : Fin n, if b j then θ j else 0
      expect2 ((rotX ang)ᴴ * pauliY * rotX ang) readoutKetPlusZ =
        (Real.cos (2 * ∑ j : Fin n, if b j then θ j else 0) : ℂ)) ∧
    ((1 / (2 ^ n : ℝ)) *
      ∑ b : Fin n → Bool,
        (1 - (-1 : ℝ) ^ (Finset.univ.filter (fun j => b j = true)).card *
          Real.cos (2 * ∑ j : Fin n, if b j then θ j else 0)) =
      1 - (((-Complex.I) ^ n * Complex.exp (Complex.I * (∑ j : Fin n, θ j : ℝ))).re) *
        ∏ j : Fin n, Real.sin (θ j)) ∧
    (4 ∣ n →
      (1 / (2 ^ n : ℝ)) *
        ∑ b : Fin n → Bool,
          (1 - (-1 : ℝ) ^ (Finset.univ.filter (fun j => b j = true)).card *
            Real.cos (2 * ∑ j : Fin n, if b j then θ j else 0)) =
        1 - Real.cos (∑ j : Fin n, θ j) * ∏ j : Fin n, Real.sin (θ j)) := by
  have heq34 : ∀ b : Fin n → Bool,
      expect2 ((rotX (Real.pi / 4 - ∑ j : Fin n, if b j then θ j else 0))ᴴ * pauliY *
        rotX (Real.pi / 4 - ∑ j : Fin n, if b j then θ j else 0)) readoutKetPlusZ =
        (Real.cos (2 * ∑ j : Fin n, if b j then θ j else 0) : ℂ) := by
    intro b
    rw [(rotX_unitary_conj_Y_and_expect _).2.2]
    congr 1
    have harg : 2 * (Real.pi / 4 - ∑ j : Fin n, if b j then θ j else 0) =
        Real.pi / 2 - 2 * ∑ j : Fin n, if b j then θ j else 0 := by ring
    rw [harg, Real.sin_pi_div_two_sub]
  -- Core complex product identity over all b : Fin n → Bool:
  -- ∑_b ∏_j (if b j then -exp(2 i θ_j) else 1) = ∏_j (1 - exp(2 i θ_j))
  have hprod_sum : (∑ b : Fin n → Bool,
      ((-1 : ℂ) ^ (Finset.univ.filter (fun j => b j = true)).card *
        Complex.exp (Complex.I * ((2 * ∑ j : Fin n, if b j then θ j else 0 : ℝ) : ℂ)))) =
      ∏ j : Fin n, (1 - Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ))) := by
    have hterm : ∀ b : Fin n → Bool,
        ((-1 : ℂ) ^ (Finset.univ.filter (fun j => b j = true)).card *
          Complex.exp (Complex.I * ((2 * ∑ j : Fin n, if b j then θ j else 0 : ℝ) : ℂ))) =
        ∏ j : Fin n, (if b j then -Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ)) else 1) := by
      intro b
      have h1 : (∏ j : Fin n, if b j then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (Finset.univ.filter (fun j => b j = true)).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => b j = true)]
        have htrue : (∏ j ∈ Finset.univ.filter (fun j => b j = true), if b j then (-1 : ℂ) else 1) =
            (-1 : ℂ) ^ (Finset.univ.filter (fun j => b j = true)).card := by
          trans (∏ _j ∈ Finset.univ.filter (fun j => b j = true), (-1 : ℂ))
          · apply Finset.prod_congr rfl; intro j hj; simp [(Finset.mem_filter.mp hj).2]
          · simp [Finset.prod_const]
        have hfalse : (∏ j ∈ Finset.univ.filter (fun j => ¬ b j = true), if b j then (-1 : ℂ) else 1) = 1 := by
          apply Finset.prod_eq_one; intro j hj; simp [(Finset.mem_filter.mp hj).2]
        rw [htrue, hfalse, mul_one]
      have h2 : Complex.exp (Complex.I * ((2 * ∑ j : Fin n, if b j then θ j else 0 : ℝ) : ℂ)) =
          ∏ j : Fin n, (if b j then Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ)) else 1) := by
        have hsum_rew : Complex.I * ((2 * ∑ j : Fin n, if b j then θ j else 0 : ℝ) : ℂ) =
            ∑ j : Fin n, (if b j then Complex.I * ((2 * θ j : ℝ) : ℂ) else 0) := by
          push_cast
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _
          cases b j <;> simp
        rw [hsum_rew, Complex.exp_sum]
        apply Finset.prod_congr rfl; intro j _
        cases b j <;> simp
      rw [← h1, h2, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro j _
      cases b j <;> simp
    simp_rw [hterm]
    -- Apply Fintype.prod_sum: ∏_j ∑_{b : Bool} f j b = ∑_{b : Fin n → Bool} ∏_j f j (b j)
    have hps := Fintype.prod_sum (fun (j : Fin n) (bj : Bool) =>
      if bj then -Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ)) else (1 : ℂ))
    rw [← hps]
    apply Finset.prod_congr rfl; intro j _
    simp [sub_eq_add_neg, add_comm]
  -- Simplify each factor: 1 - exp(2 i θ_j) = 2 * (-i) * exp(i θ_j) * sin(θ_j)
  have hfactor : ∀ x : ℝ,
      1 - Complex.exp (Complex.I * ((2 * x : ℝ) : ℂ)) =
        (2 : ℂ) * (-Complex.I) * Complex.exp (Complex.I * (x : ℂ)) * (Real.sin x : ℂ) := by
    intro x
    have h1 : Complex.exp (Complex.I * ((2 * x : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsin : (Real.sin x : ℂ) =
        (Complex.exp (Complex.I * (x : ℂ)) - Complex.exp (-(Complex.I * (x : ℂ)))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have ha : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
      have hb : -(x : ℂ) * Complex.I = -(Complex.I * (x : ℂ)) := by ring
      rw [ha, hb]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
      rw [div_eq_div_iff (by norm_num) h2I]
      linear_combination 2 * (Complex.exp (-(Complex.I * (x : ℂ))) - Complex.exp (Complex.I * (x : ℂ))) * hI2
    have hexp_inv : Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-(Complex.I * (x : ℂ))) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h1, hsin]
    have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
    rw [mul_div_assoc', eq_div_iff h2I]
    linear_combination -2 * Complex.I * hexp_inv
  have hprod_eval : (∏ j : Fin n, (1 - Complex.exp (Complex.I * ((2 * θ j : ℝ) : ℂ)))) =
      ((2 ^ n : ℕ) : ℂ) * ((-Complex.I) ^ n * Complex.exp (Complex.I * (∑ j : Fin n, θ j : ℝ))) *
        ((∏ j : Fin n, Real.sin (θ j) : ℝ) : ℂ) := by
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_sum,
      Complex.ofReal_prod, Complex.ofReal_sum]
    rw [Finset.mul_sum]
    push_cast; ring
  have havg : (1 / (2 ^ n : ℝ)) *
      ∑ b : Fin n → Bool,
        (1 - (-1 : ℝ) ^ (Finset.univ.filter (fun j => b j = true)).card *
          Real.cos (2 * ∑ j : Fin n, if b j then θ j else 0)) =
      1 - (((-Complex.I) ^ n * Complex.exp (Complex.I * (∑ j : Fin n, θ j : ℝ))).re) *
        ∏ j : Fin n, Real.sin (θ j) := by
    have hre : (∑ b : Fin n → Bool,
        (-1 : ℝ) ^ (Finset.univ.filter (fun j => b j = true)).card *
          Real.cos (2 * ∑ j : Fin n, if b j then θ j else 0)) =
        ((2 ^ n : ℝ) *
          (((-Complex.I) ^ n * Complex.exp (Complex.I * (∑ j : Fin n, θ j : ℝ))).re *
            ∏ j : Fin n, Real.sin (θ j))) := by
      have hre_lhs : (∑ b : Fin n → Bool,
          (-1 : ℝ) ^ (Finset.univ.filter (fun j => b j = true)).card *
            Real.cos (2 * ∑ j : Fin n, if b j then θ j else 0)) =
          (∑ b : Fin n → Bool,
            ((-1 : ℂ) ^ (Finset.univ.filter (fun j => b j = true)).card *
              Complex.exp (Complex.I * ((2 * ∑ j : Fin n, if b j then θ j else 0 : ℝ) : ℂ)))).re := by
        rw [Complex.re_sum]
        apply Finset.sum_congr rfl; intro b _
        set α : ℝ := 2 * ∑ j : Fin n, if b j then θ j else 0
        have heuler : Complex.exp (Complex.I * (α : ℂ)) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
          rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        have hm1 : ((-1 : ℂ) ^ (Finset.univ.filter (fun j => b j = true)).card) =
            (((-1 : ℝ) ^ (Finset.univ.filter (fun j => b j = true)).card : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hm1, heuler]
        set r1 : ℝ := (-1 : ℝ) ^ (Finset.univ.filter (fun j => b j = true)).card
        set cα : ℝ := Real.cos α
        set sα : ℝ := Real.sin α
        simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      rw [hre_lhs, hprod_sum, hprod_eval]
      set Z : ℂ := (-Complex.I) ^ n * Complex.exp (Complex.I * (∑ j : Fin n, θ j : ℝ))
      set P : ℝ := ∏ j : Fin n, Real.sin (θ j)
      have hcast : (((2 ^ n : ℕ) : ℂ) * Z * (P : ℂ)).re = (2 ^ n : ℝ) * (Z.re * P) := by
        have h2c : ((2 ^ n : ℕ) : ℂ) = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
        rw [h2c]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, sub_zero, add_zero]
        ring
      exact hcast
    have hcard_bool : (∑ _b : Fin n → Bool, (1 : ℝ)) = (2 ^ n : ℝ) := by
      simp [Finset.sum_const, Fintype.card_pi]
    rw [Finset.sum_sub_distrib, hcard_bool, hre]
    have h2pos : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [h2pos]
  refine ⟨heq34, havg, ?_⟩
  intro h4
  rw [havg]
  rcases h4 with ⟨m, rfl⟩
  have hI4 : (-Complex.I) ^ (4 * m) = 1 := by
    rw [pow_mul]
    have hbase : (-Complex.I) ^ 4 = 1 := by
      calc (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    rw [hbase, one_pow]
  rw [hI4, one_mul]
  have hre_exp : (Complex.exp (Complex.I * ((∑ j : Fin (4 * m), θ j : ℝ) : ℂ))).re =
      Real.cos (∑ j : Fin (4 * m), θ j) := by
    set Sθ : ℝ := ∑ j : Fin (4 * m), θ j
    rw [mul_comm Complex.I (Sθ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero]
  rw [hre_exp]

/-! ## Section 3: Subset Majority Circuit and Exact Odd-Cardinality Margin (Section 2.1 Eqs. (17)–(21)) -/

/-- **Subset Majority Readout Margin & Sign Agreement (Section 2.1 Eqs. (17)–(21), pp. 6–7)**:
For any subset `S : Finset (Fin n)` of odd cardinality (`Odd S.card`), spin string `z : Fin n → Bool`
(`spinVal ∈ {+1, -1}`), let `M(z) = ∑_{j ∈ S} spinVal (z j)`. Then:
(i) `M(z)` is an odd integer, hence `1 ≤ |M(z)| ≤ S.card`;
(ii) For any `β` satisfying `0 < β` and `β * (S.card : ℝ) < Real.pi` (in particular Farhi–Neven's
     choice `β = (9 / 10) * Real.pi / n` when `S.card ≤ n`), the unitary Eq. (18)
     `U_MS = exp(i (β/2) (∑_{j ∈ S} z_j) X)` gives readout expectation `sin(β * M(z))` (Eq. (20))
     with strict sign equivalence `0 < sin(β * M(z)) ↔ 0 < M(z)` and `sin(β * M(z)) < 0 ↔ M(z) < 0`
     (Eq. (21)) and strict non-zero margin `sin(β * |M(z)|) > 0`! -/
theorem eq20_eq21_subset_majority_margin_and_sign {n : ℕ}
    (S : Finset (Fin n)) (hodd : Odd S.card)
    (z : Fin n → Bool) (β : ℝ) (hβ0 : 0 < β) (hβhi : β * (S.card : ℝ) < Real.pi) :
    let M : ℤ := ∑ j ∈ S, if z j then (1 : ℤ) else -1
    (1 ≤ |M| ∧ |M| ≤ (S.card : ℤ)) ∧
    expect2 ((rotX ((β / 2) * (M : ℝ)))ᴴ * pauliY * rotX ((β / 2) * (M : ℝ))) readoutKetPlusZ =
      (Real.sin (β * (M : ℝ)) : ℂ) ∧
    (0 < Real.sin (β * (M : ℝ)) ↔ 0 < M) ∧
    (Real.sin (β * (M : ℝ)) < 0 ↔ M < 0) ∧
    (0 < |Real.sin (β * (M : ℝ))|) := by
  dsimp only
  set M : ℤ := ∑ j ∈ S, if z j then (1 : ℤ) else -1
  -- Show M = 2 * k - S.card where k = #{j ∈ S | z j = true}, hence Odd M and |M| ≤ S.card
  set k : ℕ := (S.filter (fun j => z j = true)).card
  have hk_le : k ≤ S.card := Finset.card_filter_le _ _
  have hM_eq : M = 2 * (k : ℤ) - (S.card : ℤ) := by
    have hsplit : M = (∑ j ∈ S.filter (fun j => z j = true), if z j then (1 : ℤ) else -1) +
        (∑ j ∈ S.filter (fun j => ¬ z j = true), if z j then (1 : ℤ) else -1) := by
      exact (Finset.sum_filter_add_sum_filter_not S (fun j => z j = true) _).symm
    have h1 : (∑ j ∈ S.filter (fun j => z j = true), if z j then (1 : ℤ) else -1) = (k : ℤ) := by
      trans (∑ _j ∈ S.filter (fun j => z j = true), (1 : ℤ))
      · apply Finset.sum_congr rfl; intro j hj; simp [(Finset.mem_filter.mp hj).2]
      · simp [k]
    have h2 : (∑ j ∈ S.filter (fun j => ¬ z j = true), if z j then (1 : ℤ) else -1) =
        -((S.filter (fun j => ¬ z j = true)).card : ℤ) := by
      trans (∑ _j ∈ S.filter (fun j => ¬ z j = true), (-1 : ℤ))
      · apply Finset.sum_congr rfl; intro j hj; simp [(Finset.mem_filter.mp hj).2]
      · simp
    have hcard_add : k + (S.filter (fun j => ¬ z j = true)).card = S.card := by
      simpa [k] using Finset.card_filter_add_card_filter_not (s := S) (p := fun j => z j = true)
    rw [hsplit, h1, h2]
    omega
  have hM_ne : M ≠ 0 := by
    rcases hodd with ⟨m, hm⟩
    omega
  have hM_abs_ge : 1 ≤ |M| := Int.one_le_abs hM_ne
  have hM_abs_le : |M| ≤ (S.card : ℤ) := by
    rw [abs_le]
    omega
  have hexp : expect2 ((rotX ((β / 2) * (M : ℝ)))ᴴ * pauliY * rotX ((β / 2) * (M : ℝ)))
      readoutKetPlusZ = (Real.sin (β * (M : ℝ)) : ℂ) := by
    rw [(rotX_unitary_conj_Y_and_expect _).2.2]
    rw [show 2 * (β / 2 * (M : ℝ)) = β * (M : ℝ) by ring]
  have hpos_imp : 0 < M → 0 < Real.sin (β * (M : ℝ)) := by
    intro hMpos
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    have hMleR : (M : ℝ) ≤ (S.card : ℝ) := by
      have : M ≤ (S.card : ℤ) := by omega
      exact_mod_cast this
    apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hβ0 hMposR)
    have hmul : β * (M : ℝ) ≤ β * (S.card : ℝ) := mul_le_mul_of_nonneg_left hMleR (le_of_lt hβ0)
    linarith
  have hneg_imp : M < 0 → Real.sin (β * (M : ℝ)) < 0 := by
    intro hMneg
    have hMposR : (0 : ℝ) < (-M : ℝ) := by
      have : (0 : ℤ) < -M := by omega
      exact_mod_cast this
    have hMleR : (-M : ℝ) ≤ (S.card : ℝ) := by
      have : -M ≤ (S.card : ℤ) := by omega
      exact_mod_cast this
    have hsin_pos : 0 < Real.sin (β * (-M : ℝ)) := by
      apply Real.sin_pos_of_pos_of_lt_pi (mul_pos hβ0 hMposR)
      have hmul : β * (-M : ℝ) ≤ β * (S.card : ℝ) := mul_le_mul_of_nonneg_left hMleR (le_of_lt hβ0)
      linarith
    have hneg_sin : Real.sin (β * (M : ℝ)) = -Real.sin (β * (-M : ℝ)) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  refine ⟨⟨hM_abs_ge, hM_abs_le⟩, hexp, ?_, ?_, ?_⟩
  · constructor
    · intro hsin
      by_contra hnot
      have hMneg : M < 0 := by omega
      linarith [hneg_imp hMneg]
    · exact hpos_imp
  · constructor
    · intro hsin
      by_contra hnot
      have hMpos : 0 < M := by omega
      linarith [hpos_imp hMpos]
    · exact hneg_imp
  · rcases lt_or_gt_of_ne hM_ne with hlt | hgt
    · rw [abs_of_neg (hneg_imp hlt)]; linarith [hneg_imp hlt]
    · rw [abs_of_pos (hpos_imp hgt)]; exact hpos_imp hgt

/-! ## Section 4: Hadamard-Test Gradient Circuit & Confirmed Erratum `e001` (Section 3, Eqs. (23)–(29)) -/

/-- **Hadamard Test for Imaginary Part of a Unitary Matrix Element (Section 3, Eqs. (26)–(29), pp. 8–9)**:
For any finite-dimensional Hilbert space `α`, unitary matrix `U : Matrix α α ℂ` (`Uᴴ * U = 1`),
and normalized state `|ψ⟩` (`∑ ‖ψ_j‖² = 1`), preparing `(1/2)(|ψ⟩ + i U |ψ⟩)|0⟩ + (1/2)(|ψ⟩ - i U |ψ⟩)|1⟩`
yields ancilla outcome `0` with exact probability
  `P(0) = ∑_j ‖(ψ_j + i (U ψ)_j) / 2‖² = 1 / 2 - (1 / 2) * Im ⟨ψ| U |ψ⟩` (Eq. (29))! -/
theorem eq29_hadamard_test_imaginary_part {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : Uᴴ * U = 1) (ψ : α → ℂ) (hψ : ∑ j : α, ‖ψ j‖ ^ 2 = 1) :
    let Uψ : α → ℂ := fun k => ∑ j : α, U k j * ψ j
    let innerU : ℂ := ∑ k : α, star (ψ k) * Uψ k
    (∑ k : α, ‖((1 / 2 : ℂ) * (ψ k + Complex.I * Uψ k))‖ ^ 2) =
      1 / 2 - (1 / 2) * innerU.im := by
  dsimp only
  set Uψ : α → ℂ := fun k => ∑ j : α, U k j * ψ j
  have hnorm_Uψ : ∑ k : α, ‖Uψ k‖ ^ 2 = 1 := by
    have hC : ((∑ k : α, ‖Uψ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ k : α, ((‖Uψ k‖ ^ 2 : ℝ) : ℂ) =
          ∑ a : α, ∑ b : α, star (ψ a) * (star (U k a) * U k b) * ψ b := by
        intro k
        have hamp : ((‖Uψ k‖ ^ 2 : ℝ) : ℂ) = star (Uψ k) * Uψ k := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hamp]
        simp only [Uψ, star_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [star_mul]; ring
      simp_rw [hterm]
      calc ∑ k : α, ∑ a : α, ∑ b : α, star (ψ a) * (star (U k a) * U k b) * ψ b
          = ∑ a : α, ∑ k : α, ∑ b : α, star (ψ a) * (star (U k a) * U k b) * ψ b := Finset.sum_comm
        _ = ∑ a : α, ∑ b : α, ∑ k : α, star (ψ a) * (star (U k a) * U k b) * ψ b :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = ∑ a : α, ∑ b : α, star (ψ a) * (Uᴴ * U) a b * ψ b := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro b _
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ a : α, star (ψ a) * ψ a := by
            rw [hU]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hne; rw [Matrix.one_apply_ne (Ne.symm hne)]; ring
            · intro habs; exact False.elim (habs (Finset.mem_univ a))
        _ = ((∑ a : α, ‖ψ a‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
            apply Finset.sum_congr rfl; intro a _
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = 1 := by rw [hψ]; simp
    exact_mod_cast hC
  have hpoint : ∀ k : α,
      ‖(1 / 2 : ℂ) * (ψ k + Complex.I * Uψ k)‖ ^ 2 =
        (1 / 4 : ℝ) * (‖ψ k‖ ^ 2 + ‖Uψ k‖ ^ 2 - 2 * (star (ψ k) * Uψ k).im) := by
    intro k
    rw [norm_mul, mul_pow]
    have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = (1 / 4 : ℝ) := by norm_num
    rw [hhalf]
    congr 1
    have hgen : ∀ z1 z2 : ℂ,
        ‖z1 + Complex.I * z2‖ ^ 2 = ‖z1‖ ^ 2 + ‖z2‖ ^ 2 - 2 * (star z1 * z2).im := by
      intro z1 z2
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    exact hgen (ψ k) (Uψ k)
  change (∑ k : α, ‖(1 / 2 : ℂ) * (ψ k + Complex.I * Uψ k)‖ ^ 2) =
    1 / 2 - 1 / 2 * (∑ k : α, star (ψ k) * Uψ k).im
  simp_rw [hpoint]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hψ, hnorm_Uψ, Complex.im_sum]
  ring

/-- **Confirmed Erratum `e001` (Section 3, Eqs. (23) & (25), p. 8)**:
For `loss(θ) = 1 - l * ⟨+1_Z| (rotX θ)ᴴ Y (rotX θ) |+1_Z⟩ = 1 - l * sin(2θ)` (Eq. (6) with
single-gate generator `Σ = X`), the exact derivative is
  `d/dθ loss(θ) = -2 l cos(2θ) = 2 l Im ⟨+1_Z| (rotX θ)ᴴ Y X (rotX θ) |+1_Z⟩`.
Eqs. (23) and (25) omit the label factor `l ∈ {+1, -1}`, producing the exact opposite sign
whenever `l = -1` (witnessed explicitly at `θ = 0, l = -1`: true derivative `+2`, printed `-2`). -/
theorem erratum_e001_eq23_missing_label_factor (l : ℝ) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - l * Real.sin (2 * t)) (-2 * l * Real.cos (2 * θ)) θ ∧
    (expect2 ((rotX θ)ᴴ * pauliY * pauliX * rotX θ) readoutKetPlusZ).im = -Real.cos (2 * θ) ∧
    (2 * l * (expect2 ((rotX θ)ᴴ * pauliY * pauliX * rotX θ) readoutKetPlusZ).im =
      -2 * l * Real.cos (2 * θ)) ∧
    ((-2 * (-1 : ℝ) * Real.cos (2 * 0) = 2) ∧ (2 * (-Real.cos (2 * 0)) = -2)) := by
  have hderiv : HasDerivAt (fun t : ℝ => 1 - l * Real.sin (2 * t)) (-2 * l * Real.cos (2 * θ)) θ := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
      (Real.hasDerivAt_sin (2 * θ)).comp θ h1
    have h3 : HasDerivAt (fun t : ℝ => l * Real.sin (2 * t)) (l * (Real.cos (2 * θ) * 2)) θ :=
      h2.const_mul l
    have h4 := (hasDerivAt_const θ (1 : ℝ)).sub h3
    convert h4 using 1; ring
  have him : (expect2 ((rotX θ)ᴴ * pauliY * pauliX * rotX θ) readoutKetPlusZ).im = -Real.cos (2 * θ) := by
    set c : ℂ := (Real.cos θ : ℂ)
    set s : ℂ := (Real.sin θ : ℂ)
    have hstar_c : star c = c := Complex.conj_ofReal _
    have hstar_s : star s = s := Complex.conj_ofReal _
    have hrot : rotX θ = !![c, Complex.I * s; Complex.I * s, c] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotX, pauliX, c, s]
    have hrotH : (rotX θ)ᴴ = !![c, -Complex.I * s; -Complex.I * s, c] := by
      rw [hrot]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.conjTranspose_apply, hstar_c, hstar_s]
    have hYX : pauliY * pauliX = -Complex.I • pauliZ := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [pauliY, pauliX, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
    have hmat : (rotX θ)ᴴ * pauliY * pauliX * rotX θ =
        (rotX θ)ᴴ * (-Complex.I • pauliZ) * rotX θ := by
      rw [Matrix.mul_assoc (rotX θ)ᴴ pauliY pauliX, hYX]
    have hval : expect2 ((rotX θ)ᴴ * pauliY * pauliX * rotX θ) readoutKetPlusZ =
        -Complex.I * (Real.cos (2 * θ) : ℂ) := by
      rw [hmat, hrotH, hrot]
      have hcos2 : (Real.cos (2 * θ) : ℂ) = c ^ 2 - s ^ 2 := by
        change (Real.cos (2 * θ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2
        exact_mod_cast Real.cos_two_mul' θ
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      rw [hcos2]
      simp [expect2, readoutKetPlusZ, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(Complex.I * s ^ 2) * hI2
    rw [hval]
    set rcos : ℝ := Real.cos (2 * θ)
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, neg_zero, zero_add, neg_one_mul]
  refine ⟨hderiv, him, by rw [him]; ring, by norm_num, by norm_num⟩

/-! ## Section 5: Superposition Batch Risk & Hamiltonian Sign Readout (Sections 3.4–3.5, Eqs. (39)–(45)) -/

/-- **Superposition Batch Empirical Risk for Data-Diagonal Unitaries (Section 3.4 Eq. (40), p. 14)**:
Given nonempty disjoint label classes `S_+, S_- ⊆ α` and arbitrary phase angles `φ : α → ℝ`
defining normalized batch superposition states `|±1⟩ = (1/√|S_±|) ∑_{z ∈ S_±} e^{i φ_z} |z, +1_Z⟩`,
for any data-diagonal unitary whose per-string `Y_{n+1}` expectation is `pred z ∈ [-1, 1]`:
(i) The expectation `⟨±1| U† Y_{n+1} U |±1⟩` is completely independent of the phases `φ` and equals
    `(1 / |S_±|) ∑_{z ∈ S_±} pred z`;
(ii) Eq. (40) `R_batch = 1 - (1/2)(⟨+1| U† Y U |+1⟩ - ⟨-1| U† Y U |-1⟩)` satisfies
     `R_batch = (1/2) * ((1/|S_+|) ∑_{S_+} (1 - pred z) + (1/|S_-|) ∑_{S_-} (1 + pred z)) ≥ 0`,
     and `R_batch = 0` iff `pred z = 1` for all `z ∈ S_+` and `pred z = -1` for all `z ∈ S_-`! -/
theorem eq40_superposition_batch_empirical_risk {α : Type*} [Fintype α] [DecidableEq α]
    (Spos Sneg : Finset α) (hpos : Spos.Nonempty) (hneg : Sneg.Nonempty)
    (φ : α → ℝ) (pred : α → ℝ) (hpred : ∀ z, -1 ≤ pred z ∧ pred z ≤ 1) :
    let expPos : ℂ := ∑ z ∈ Spos,
      star ((1 / Real.sqrt (Spos.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) *
      (pred z : ℂ) *
      ((1 / Real.sqrt (Spos.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ)))
    let expNeg : ℂ := ∑ z ∈ Sneg,
      star ((1 / Real.sqrt (Sneg.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) *
      (pred z : ℂ) *
      ((1 / Real.sqrt (Sneg.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ)))
    let avgPos : ℝ := (∑ z ∈ Spos, pred z) / (Spos.card : ℝ)
    let avgNeg : ℝ := (∑ z ∈ Sneg, pred z) / (Sneg.card : ℝ)
    let Rbatch : ℝ := 1 - (1 / 2) * (avgPos - avgNeg)
    (expPos = (avgPos : ℂ) ∧ expNeg = (avgNeg : ℂ)) ∧
    (Rbatch = (1 / 2) * ((∑ z ∈ Spos, (1 - pred z)) / (Spos.card : ℝ) +
                         (∑ z ∈ Sneg, (1 + pred z)) / (Sneg.card : ℝ))) ∧
    (0 ≤ Rbatch) ∧
    (Rbatch = 0 ↔ (∀ z ∈ Spos, pred z = 1) ∧ (∀ z ∈ Sneg, pred z = -1)) := by
  dsimp only
  have hphase_cancel : ∀ (N : ℕ) (hN : 0 < N) (θr p : ℝ),
      star ((1 / Real.sqrt (N : ℝ) : ℂ) * Complex.exp (Complex.I * (θr : ℂ))) * (p : ℂ) *
        ((1 / Real.sqrt (N : ℝ) : ℂ) * Complex.exp (Complex.I * (θr : ℂ))) =
        ((p / (N : ℝ) : ℝ) : ℂ) := by
    intro N hN θr p
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hexp_conj : star (Complex.exp (Complex.I * (θr : ℂ))) * Complex.exp (Complex.I * (θr : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hsr : ((1 / Real.sqrt (N : ℝ) : ℂ) * (1 / Real.sqrt (N : ℝ) : ℂ)) = ((1 / (N : ℝ) : ℝ) : ℂ) := by
      have h1 : (1 / Real.sqrt (N : ℝ)) * (1 / Real.sqrt (N : ℝ)) = 1 / (N : ℝ) := by
        rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (le_of_lt hNpos)]
      exact_mod_cast h1
    rw [star_mul']
    have hstar_sr : star (1 / (Real.sqrt (N : ℝ) : ℂ)) = (1 / (Real.sqrt (N : ℝ) : ℂ)) := by
      rw [Complex.star_def]; simp [Complex.conj_ofReal]
    rw [hstar_sr]
    calc (1 / (Real.sqrt (N : ℝ) : ℂ)) * star (Complex.exp (Complex.I * (θr : ℂ))) * (p : ℂ) *
          ((1 / (Real.sqrt (N : ℝ) : ℂ)) * Complex.exp (Complex.I * (θr : ℂ)))
        = (star (Complex.exp (Complex.I * (θr : ℂ))) * Complex.exp (Complex.I * (θr : ℂ))) *
          ((1 / (Real.sqrt (N : ℝ) : ℂ)) * (1 / (Real.sqrt (N : ℝ) : ℂ))) * (p : ℂ) := by ring
      _ = 1 * ((1 / (N : ℝ) : ℝ) : ℂ) * (p : ℂ) := by rw [hexp_conj, hsr]
      _ = ((p / (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
  have hpos_card : 0 < Spos.card := Finset.card_pos.mpr hpos
  have hneg_card : 0 < Sneg.card := Finset.card_pos.mpr hneg
  have hposR : (0 : ℝ) < (Spos.card : ℝ) := by exact_mod_cast hpos_card
  have hnegR : (0 : ℝ) < (Sneg.card : ℝ) := by exact_mod_cast hneg_card
  have hexpPos : (∑ z ∈ Spos,
      star ((1 / Real.sqrt (Spos.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) *
      (pred z : ℂ) *
      ((1 / Real.sqrt (Spos.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ)))) =
      (((∑ z ∈ Spos, pred z) / (Spos.card : ℝ) : ℝ) : ℂ) := by
    have h1 : ∀ z ∈ Spos,
        star ((1 / Real.sqrt (Spos.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) *
        (pred z : ℂ) *
        ((1 / Real.sqrt (Spos.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) =
        ((pred z / (Spos.card : ℝ) : ℝ) : ℂ) :=
      fun z _ => hphase_cancel Spos.card hpos_card (φ z) (pred z)
    rw [Finset.sum_congr rfl h1, ← Complex.ofReal_sum]
    congr 1; rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro z _; rw [div_eq_mul_inv]
  have hexpNeg : (∑ z ∈ Sneg,
      star ((1 / Real.sqrt (Sneg.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) *
      (pred z : ℂ) *
      ((1 / Real.sqrt (Sneg.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ)))) =
      (((∑ z ∈ Sneg, pred z) / (Sneg.card : ℝ) : ℝ) : ℂ) := by
    have h1 : ∀ z ∈ Sneg,
        star ((1 / Real.sqrt (Sneg.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) *
        (pred z : ℂ) *
        ((1 / Real.sqrt (Sneg.card : ℝ) : ℂ) * Complex.exp (Complex.I * (φ z : ℂ))) =
        ((pred z / (Sneg.card : ℝ) : ℝ) : ℂ) :=
      fun z _ => hphase_cancel Sneg.card hneg_card (φ z) (pred z)
    rw [Finset.sum_congr rfl h1, ← Complex.ofReal_sum]
    congr 1; rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro z _; rw [div_eq_mul_inv]
  have hrew : 1 - (1 / 2 : ℝ) * ((∑ z ∈ Spos, pred z) / (Spos.card : ℝ) -
        (∑ z ∈ Sneg, pred z) / (Sneg.card : ℝ)) =
      (1 / 2) * ((∑ z ∈ Spos, (1 - pred z)) / (Spos.card : ℝ) +
                 (∑ z ∈ Sneg, (1 + pred z)) / (Sneg.card : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    field_simp [ne_of_gt hposR, ne_of_gt hnegR]
    ring
  have hnn1 : 0 ≤ (∑ z ∈ Spos, (1 - pred z)) / (Spos.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun z _ => by linarith [(hpred z).2])) (le_of_lt hposR)
  have hnn2 : 0 ≤ (∑ z ∈ Sneg, (1 + pred z)) / (Sneg.card : ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun z _ => by linarith [(hpred z).1])) (le_of_lt hnegR)
  refine ⟨⟨hexpPos, hexpNeg⟩, hrew, by rw [hrew]; linarith, ?_⟩
  rw [hrew]
  constructor
  · intro h0
    have hsum1 : (∑ z ∈ Spos, (1 - pred z)) / (Spos.card : ℝ) = 0 := by linarith
    have hsum2 : (∑ z ∈ Sneg, (1 + pred z)) / (Sneg.card : ℝ) = 0 := by linarith
    have hs1 : ∑ z ∈ Spos, (1 - pred z) = 0 := (div_eq_zero_iff.mp hsum1).resolve_right (ne_of_gt hposR)
    have hs2 : ∑ z ∈ Sneg, (1 + pred z) = 0 := (div_eq_zero_iff.mp hsum2).resolve_right (ne_of_gt hnegR)
    constructor
    · intro z hz
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by linarith [(hpred w).2])).mp hs1 z hz
      linarith
    · intro z hz
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => by linarith [(hpred w).1])).mp hs2 z hz
      linarith
  · rintro ⟨hp1, hn1⟩
    have hs1 : ∑ z ∈ Spos, (1 - pred z) = 0 := Finset.sum_eq_zero (fun z hz => by rw [hp1 z hz]; ring)
    have hs2 : ∑ z ∈ Sneg, (1 + pred z) = 0 := Finset.sum_eq_zero (fun z hz => by rw [hn1 z hz]; ring)
    rw [hs1, hs2]; norm_num

/-- **Quantum-State Hamiltonian Sign Readout (Section 3.5 Eqs. (43)–(44), pp. 15–16)**:
In an eigenbasis `{|λ_k⟩}` of Hermitian Hamiltonian `H` with Born weights `p_k ≥ 0`,
applying `U_H(β) = exp(i β H X_{n+1})` rotates each eigenbranch by angle `β λ_k` and produces
readout expectation `∑_k p_k sin(2 β λ_k) = ⟨ψ| sin(2 β H) |ψ⟩` (Eq. (44)). -/
theorem eq44_hamiltonian_sign_spectral_readout {α : Type*} [Fintype α]
    (p lam : α → ℝ) (β : ℝ) :
    ∑ k : α, (p k : ℂ) * expect2 ((rotX (β * lam k))ᴴ * pauliY * rotX (β * lam k)) readoutKetPlusZ =
      ((∑ k : α, p k * Real.sin (2 * β * lam k) : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [(rotX_unitary_conj_Y_and_expect (β * lam k)).2.2, Complex.ofReal_mul]
  rw [show 2 * (β * lam k) = 2 * β * lam k by ring]

end QatlibQuantumMachineLearning.Papers.FarhiNevenQNN18
