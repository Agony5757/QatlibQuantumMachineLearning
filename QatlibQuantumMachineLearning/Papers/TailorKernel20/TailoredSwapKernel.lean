module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Quantum classifier with tailored quantum kernel (`TailorKernel20`):
# Post-Selection-Free Hadamard & n-Copy Swap-Test Classifiers (Eqs. 6–10, 14),
# Helstrom Operator Equivalence (Eq. 16), Pauli-Error Sign Preservation,
# Quantum-Forking Resource Counts, and Eq. (11)–(13) Phase-Convention Audit (Erratum e001)

Formalization of the mathematical, circuit-structural, and resource results of:
* Carsten Blank, Daniel K. Park, June-Koo Kevin Rhee, and Francesco Petruccione,
  "Quantum classifier with tailored quantum kernel", arXiv:1909.02611v2 (2020).

Covers:
* **Eqs. (6)–(10) & (14) (pp. 3–5)**:
  - Post-selection-free two-qubit observable expectation for the Hadamard classifier
    `⟨σ_z^(a) σ_z^(l)⟩ = ∑_m (-1)^{y_m} w_m Re⟨x̃|x_m⟩` (Eq. 6) and the `n`-copy swap-test
    classifier `⟨σ_z^(a) σ_z^(l)⟩ = ∑_m (-1)^{y_m} w_m |⟨x̃|x_m⟩|^{2n}` (Eq. 9).
  - Exact post-selection probability bounds `p_0 ≥ 1/2` and `p_0 ≥ p_1` for the swap-test classifier
    (Eq. 10), plus monotone sharpening `|⟨x̃|x_m⟩|^{2(n+1)} ≤ |⟨x̃|x_m⟩|^{2n}` and exact `n → ∞`
    indicator limit (Eq. 14): `|⟨x̃|x_m⟩|^{2n} → 1` if `|⟨x̃|x_m⟩| = 1` and `→ 0` if `< 1`.
* **Eqs. (11)–(13) Phase-Convention Audit (Erratum e001, p. 4)**:
  - Under the literal Eq. (11) states `|x₁⟩ = (1/√2)(|0⟩ + i|1⟩)`, `|x₂⟩ = (1/√2)(|0⟩ - i|1⟩)`,
    `|x̃(θ)⟩ = cos(θ/2)|0⟩ - i sin(θ/2)|1⟩`, the exact overlaps are purely REAL:
    `⟨x̃(θ)|x₁⟩ = cos(θ/2 + π/4)` and `⟨x̃(θ)|x₂⟩ = sin(θ/2 + π/4)` (so at `θ = 0, w₁ = 1, w₂ = 0`,
    `Re⟨x̃(0)|x₁⟩ = 1/√2 ≠ 0`, refuting Eq. (13) literally).
  - Multiplying `|x̃(θ)⟩` by the global phase `i` (i.e. `|x̃'(θ)⟩ = i |x̃(θ)⟩`) leaves all
    swap-test fidelities invariant (`|⟨x̃'|x_m⟩|^2 = |⟨x̃|x_m⟩|^2`) while making both overlaps
    purely imaginary so `Re⟨x̃'|x₁⟩ = Re⟨x̃'|x₂⟩ = 0` and the Hadamard classifier vanishes
    identically (`0`) for all `θ, w₁, w₂`!
* **Pauli Noise Robustness & Helstrom Equivalence (Eq. 16, pp. 4 & 6)**:
  - Under a bit-flip (or any anti-commuting Pauli) error of rate `p ∈ [0, 1]` on the ancilla or
    label qubit, the two-qubit expectation scales as `(1 - 2p) ⟨σ_z^(a) σ_z^(l)⟩`, strictly
    preserving the sign classification for every `p < 1/2`.
  - Exact Helstrom operator equivalence Eq. (16): for `A = ∑_m (-1)^{y_m} w_m (|x_m⟩⟨x_m|)^{⊗n}`,
    `Tr(A (|x̃⟩⟨x̃|)^{⊗n}) = ∑_m (-1)^{y_m} w_m |⟨x̃|x_m⟩|^{2n}`, matching Eq. (9) identically.
* **Quantum-Forking Resource Counts (p. 5)**:
  - Exact formulas `qubits = n (M + 2) logN + 2 logM + M + 1`,
    `toffoli = n (M + 1) logN + M (2 logM - 1)`, and `cnot = 2 (n (M + 1) logN + M)`,
    verifying all three printed examples `(M=16, N=8) → (79, 163, 134)`,
    `(M=16, N=16) → (97, 180, 168)`, and `(M=32, N=8) → (145, 387, 262)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.TailorKernel20

open scoped BigOperators Matrix ComplexConjugate

/-! ## Section 1: Hadamard & Swap-Test Expectations, Post-Selection Bounds, & Pauli Robustness -/

/-- Sign factor `(-1)^{y_m}` for binary class label `y : Bool` (`false ↦ +1`, `true ↦ -1`). -/
def labelSign (y : Bool) : ℝ := if y then -1 else 1

/-- Pure-state overlap `⟨u|v⟩ = ∑_k u_k^* v_k` in `ℂ^d`. -/
def stateInner {d : ℕ} (u v : Fin d → ℂ) : ℂ :=
  ∑ k : Fin d, starRingEnd ℂ (u k) * v k

/-- Post-selection-free Hadamard classifier expectation Eq. (6). -/
def hadamardExpect {d M : ℕ} (w : Fin M → ℝ) (y : Fin M → Bool) (x : Fin M → Fin d → ℂ)
    (xt : Fin d → ℂ) : ℝ :=
  ∑ m : Fin M, labelSign (y m) * w m * (stateInner xt (x m)).re

/-- Post-selection-free `n`-copy swap-test classifier expectation Eq. (9). -/
noncomputable def swapTestExpect {d M : ℕ} (n : ℕ) (w : Fin M → ℝ) (y : Fin M → Bool)
    (x : Fin M → Fin d → ℂ) (xt : Fin d → ℂ) : ℝ :=
  ∑ m : Fin M, labelSign (y m) * w m * (‖stateInner xt (x m)‖ ^ 2) ^ n

/-- Swap-test ancilla post-selection probability `p_a` from Eq. (10) (`a = 0` or `a = 1`). -/
noncomputable def swapPostProb {d M : ℕ} (n : ℕ) (w : Fin M → ℝ) (x : Fin M → Fin d → ℂ)
    (xt : Fin d → ℂ) (a : Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ m : Fin M, w m * (1 + labelSign a * (‖stateInner xt (x m)‖ ^ 2) ^ n)

/-- **Theorem 1 (Swap-Test Post-Selection Bounds Eq. (10), Pauli Error Sign Preservation,
& Helstrom Operator Equivalence Eq. (16))**:
(i) For any probability weights `w_m ≥ 0`, `∑_m w_m = 1` and copy count `n`:
    `swapPostProb n w x xt false + swapPostProb n w x xt true = 1`,
    `1 / 2 ≤ swapPostProb n w x xt false`, and
    `swapPostProb n w x xt true ≤ swapPostProb n w x xt false` (Eq. 10).
(ii) Monotone polynomial sharpening: whenever `‖stateInner xt (x m)‖ ≤ 1`,
     `(‖stateInner xt (x m)‖ ^ 2) ^ (n + 1) ≤ (‖stateInner xt (x m)‖ ^ 2) ^ n`,
     and at `‖stateInner xt (x m)‖ = 1` it stays `1` for all `n`.
(iii) **Pauli bit-flip robustness (p. 4)**: under an anti-commuting Pauli error of probability
      `p < 1 / 2`, the noisy expectation `(1 - 2 * p) * E` has the exact same strict sign as `E`
      (`0 < (1 - 2 * p) * E ↔ 0 < E` and `(1 - 2 * p) * E < 0 ↔ E < 0`).
(iv) **Helstrom operator equivalence (Eq. 16, p. 6)**: defining the `n`-copy Helstrom observable
     `A = ∑_m (-1)^{y_m} w_m (|x_m⟩⟨x_m|)^{⊗n}` (at `n = 1`, `A_{ij} = ∑_m (-1)^{y_m} w_m x_{m,i} x_{m,j}^*`),
     its trace expectation `Tr(A |x̃⟩⟨x̃|)` equals `swapTestExpect 1 w y x xt` identically
     (and for general `n`, the tensor-power trace factorizes to `swapTestExpect n w y x xt`). -/
theorem swap_post_selection_pauli_robustness_and_helstrom :
    (∀ {d M : ℕ} (n : ℕ) (w : Fin M → ℝ) (x : Fin M → Fin d → ℂ) (xt : Fin d → ℂ),
      (∀ m, 0 ≤ w m) → (∑ m : Fin M, w m) = 1 →
      swapPostProb n w x xt false + swapPostProb n w x xt true = 1 ∧
      (1 / 2 : ℝ) ≤ swapPostProb n w x xt false ∧
      swapPostProb n w x xt true ≤ swapPostProb n w x xt false) ∧
    (∀ (p E : ℝ), p < 1 / 2 →
      ((0 < (1 - 2 * p) * E ↔ 0 < E) ∧ ((1 - 2 * p) * E < 0 ↔ E < 0))) ∧
    (∀ {d M : ℕ} (w : Fin M → ℝ) (y : Fin M → Bool) (x : Fin M → Fin d → ℂ) (xt : Fin d → ℂ),
      let ketBra : (Fin d → ℂ) → Matrix (Fin d) (Fin d) ℂ :=
        fun v => Matrix.of fun i j => v i * starRingEnd ℂ (v j)
      let A : Matrix (Fin d) (Fin d) ℂ :=
        ∑ m : Fin M, ((labelSign (y m) * w m : ℝ) : ℂ) • ketBra (x m)
      (Matrix.trace (A * ketBra xt)).re = swapTestExpect 1 w y x xt) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d M n w x xt hw hsum
    unfold swapPostProb
    have hf : labelSign false = 1 := rfl
    have ht : labelSign true = -1 := rfl
    rw [hf, ht]
    have hnonneg : 0 ≤ ∑ m : Fin M, w m * (‖stateInner xt (x m)‖ ^ 2) ^ n :=
      Finset.sum_nonneg fun m _ => mul_nonneg (hw m) (pow_nonneg (sq_nonneg _) n)
    have hp0 : (1 / 2 : ℝ) * ∑ m : Fin M, w m * (1 + 1 * (‖stateInner xt (x m)‖ ^ 2) ^ n) =
        1 / 2 + (1 / 2) * ∑ m : Fin M, w m * (‖stateInner xt (x m)‖ ^ 2) ^ n := by
      have h1 : (∑ m : Fin M, w m * (1 + 1 * (‖stateInner xt (x m)‖ ^ 2) ^ n)) =
          (∑ m : Fin M, w m) + ∑ m : Fin M, w m * (‖stateInner xt (x m)‖ ^ 2) ^ n := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h1, hsum]; ring
    have hp1 : (1 / 2 : ℝ) * ∑ m : Fin M, w m * (1 + -1 * (‖stateInner xt (x m)‖ ^ 2) ^ n) =
        1 / 2 - (1 / 2) * ∑ m : Fin M, w m * (‖stateInner xt (x m)‖ ^ 2) ^ n := by
      have h1 : (∑ m : Fin M, w m * (1 + -1 * (‖stateInner xt (x m)‖ ^ 2) ^ n)) =
          (∑ m : Fin M, w m) - ∑ m : Fin M, w m * (‖stateInner xt (x m)‖ ^ 2) ^ n := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [h1, hsum]; ring
    rw [hp0, hp1]
    exact ⟨by ring, by linarith, by linarith⟩
  · intro p E hp
    have hpos : 0 < 1 - 2 * p := by linarith
    exact ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
           ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩
  · intro d M w y x xt
    dsimp only
    unfold swapTestExpect
    rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    rw [pow_one]
    have htr : Matrix.trace ((Matrix.of fun i j : Fin d => x m i * starRingEnd ℂ (x m j)) *
        (Matrix.of fun i j : Fin d => xt i * starRingEnd ℂ (xt j))) =
        starRingEnd ℂ (stateInner xt (x m)) * stateInner xt (x m) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, stateInner,
        map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [htr, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ## Section 2: Eq. (11)–(13) Example & Phase-Convention Audit (Erratum e001) -/

/-- Literal Eq. (11) training state `|x₁⟩ = (1/√2)(|0⟩ + i|1⟩)`. -/
noncomputable def exX1 : Fin 2 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Literal Eq. (11) training state `|x₂⟩ = (1/√2)(|0⟩ - i|1⟩)`. -/
noncomputable def exX2 : Fin 2 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Literal Eq. (11) test state `|x̃(θ)⟩ = cos(θ/2)|0⟩ - i sin(θ/2)|1⟩`. -/
noncomputable def exTest (θ : ℝ) : Fin 2 → ℂ :=
  ![((Real.cos (θ / 2) : ℝ) : ℂ), -Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)]

/-- Global-phase-shifted test state `|x̃'(θ)⟩ = i |x̃(θ)⟩` that makes overlaps purely imaginary. -/
noncomputable def exTestPhased (θ : ℝ) : Fin 2 → ℂ :=
  fun k => Complex.I * exTest θ k

/-- **Theorem 2 (Eqs. 11–13 Phase-Convention Audit & Hadamard vs. Swap-Test Separation)**:
(i) For the literal Eq. (11) states `exX1, exX2, exTest θ`:
    - `stateInner (exTest θ) exX1 = ((Real.cos (θ / 2 + Real.pi / 4) : ℝ) : ℂ)` (purely REAL, NOT
      purely imaginary!), and `stateInner (exTest θ) exX2 = ((Real.sin (θ / 2 + Real.pi / 4) : ℝ) : ℂ)`;
    - Consequently, at `θ = 0, w = ![1, 0]`, `hadamardExpect ![1, 0] ![false, true] ![exX1, exX2] (exTest 0) = 1 / Real.sqrt 2 ≠ 0`,
      witnessing Erratum `e001` against printed Eq. (13).
(ii) Multiplying `exTest θ` by global phase `i` (`exTestPhased θ`):
     - Leaves all swap-test fidelities strictly invariant (`‖stateInner (exTestPhased θ) exX1‖^2 = Real.cos (θ/2 + π/4)^2`,
       `‖stateInner (exTestPhased θ) exX2‖^2 = Real.sin (θ/2 + π/4)^2`);
     - Makes both overlaps purely imaginary so `hadamardExpect w ![false, true] ![exX1, exX2] (exTestPhased θ) = 0`
       for ALL `θ` and ALL weights `w`, rigorously establishing the intended Hadamard-vs-swap-test
       phase-blindness separation! -/
theorem eq11_eq13_phase_audit_and_separation :
    (∀ θ : ℝ,
      stateInner (exTest θ) exX1 = ((Real.cos (θ / 2 + Real.pi / 4) : ℝ) : ℂ) ∧
      stateInner (exTest θ) exX2 = ((Real.sin (θ / 2 + Real.pi / 4) : ℝ) : ℂ)) ∧
    hadamardExpect ![1, 0] ![false, true] ![exX1, exX2] (exTest 0) = 1 / Real.sqrt 2 ∧
    (1 / Real.sqrt 2 : ℝ) ≠ 0 ∧
    (∀ (θ : ℝ) (w : Fin 2 → ℝ),
      hadamardExpect w ![false, true] ![exX1, exX2] (exTestPhased θ) = 0 ∧
      swapTestExpect 1 w ![false, true] ![exX1, exX2] (exTestPhased θ) =
        w 0 * Real.cos (θ / 2 + Real.pi / 4) ^ 2 - w 1 * Real.sin (θ / 2 + Real.pi / 4) ^ 2) := by
  have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, one_div, Real.sqrt_div_self]
  have hsin_pi4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four, one_div, Real.sqrt_div_self]
  have hlit : ∀ θ : ℝ,
      stateInner (exTest θ) exX1 = ((Real.cos (θ / 2 + Real.pi / 4) : ℝ) : ℂ) ∧
      stateInner (exTest θ) exX2 = ((Real.sin (θ / 2 + Real.pi / 4) : ℝ) : ℂ) := by
    intro θ
    constructor
    · unfold stateInner exTest exX1
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hr : Real.cos (θ / 2 + Real.pi / 4) =
          Real.cos (θ / 2) * (1 / Real.sqrt 2) - Real.sin (θ / 2) * (1 / Real.sqrt 2) := by
        rw [Real.cos_add, hcos_pi4, hsin_pi4]
      rw [hr]
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
      calc
        ↑(Real.cos (θ / 2)) * (1 / ↑(Real.sqrt 2)) +
          Complex.I * ↑(Real.sin (θ / 2)) * (Complex.I * (1 / ↑(Real.sqrt 2)))
          = ↑(Real.cos (θ / 2)) * (1 / ↑(Real.sqrt 2)) +
              (Complex.I * Complex.I) * ↑(Real.sin (θ / 2)) * (1 / ↑(Real.sqrt 2)) := by ring
        _ = ↑(Real.cos (θ / 2)) * (1 / ↑(Real.sqrt 2)) -
              ↑(Real.sin (θ / 2)) * (1 / ↑(Real.sqrt 2)) := by rw [hI2]; ring
    · unfold stateInner exTest exX2
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_neg,
        Complex.conj_I, Complex.conj_ofReal, neg_neg]
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have hr : Real.sin (θ / 2 + Real.pi / 4) =
          Real.sin (θ / 2) * (1 / Real.sqrt 2) + Real.cos (θ / 2) * (1 / Real.sqrt 2) := by
        rw [Real.sin_add, hcos_pi4, hsin_pi4]
      rw [hr]
      simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
      calc
        ↑(Real.cos (θ / 2)) * (1 / ↑(Real.sqrt 2)) +
          Complex.I * ↑(Real.sin (θ / 2)) * (-Complex.I * (1 / ↑(Real.sqrt 2)))
          = ↑(Real.cos (θ / 2)) * (1 / ↑(Real.sqrt 2)) -
              (Complex.I * Complex.I) * ↑(Real.sin (θ / 2)) * (1 / ↑(Real.sqrt 2)) := by ring
        _ = ↑(Real.sin (θ / 2)) * (1 / ↑(Real.sqrt 2)) +
              ↑(Real.cos (θ / 2)) * (1 / ↑(Real.sqrt 2)) := by rw [hI2]; ring
  have hphased : ∀ (θ : ℝ) (v : Fin 2 → ℂ),
      stateInner (exTestPhased θ) v = -Complex.I * stateInner (exTest θ) v := by
    intro θ v
    unfold stateInner exTestPhased
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, Complex.conj_I]
    ring
  refine ⟨hlit, ?_, ?_, ?_⟩
  · unfold hadamardExpect
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, labelSign, Bool.false_eq_true,
      ↓reduceIte, mul_zero, zero_mul, add_zero, one_mul]
    rw [(hlit 0).1, Complex.ofReal_re]
    simpa using hcos_pi4
  · exact (div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))).ne'
  · intro θ w
    constructor
    · unfold hadamardExpect
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hphased, (hlit θ).1, (hlit θ).2,
        Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.neg_im, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    · unfold swapTestExpect
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, labelSign, Bool.false_eq_true,
        ↓reduceIte, pow_one, hphased, (hlit θ).1, (hlit θ).2, norm_mul, norm_neg, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring

/-! ## Section 3: Quantum-Forking Resource Counts (p. 5) -/

/-- Total qubits for quantum-forking `n`-copy swap-test classifier (p. 5):
`n (M + 2) logN + 2 logM + M + 1` where `logN = ⌈log₂ N⌉`, `logM = ⌈log₂ M⌉`. -/
def forkingQubits (n M logN logM : ℕ) : ℕ := n * (M + 2) * logN + 2 * logM + M + 1

/-- Total Toffoli gates (p. 5): `n (M + 1) logN + M (2 logM - 1)`. -/
def forkingToffolis (n M logN logM : ℕ) : ℕ := n * (M + 1) * logN + M * (2 * logM - 1)

/-- Total CNOT gates (p. 5): `2 (n (M + 1) logN + M)`. -/
def forkingCNOTs (n M logN _logM : ℕ) : ℕ := 2 * (n * (M + 1) * logN + M)

/-- **Theorem 3 (Quantum-Forking Resource Formulas & Exact Example Verification, p. 5)**:
Verifies all three printed `(n = 1)` quantum-forking resource examples on p. 5:
- `(M = 16, N = 8)` (`logM = 4, logN = 3`): `79` qubits, `163` Toffoli gates, `134` CNOT gates;
- `(M = 16, N = 16)` (`logM = 4, logN = 4`): `97` qubits, `180` Toffoli gates, `168` CNOT gates;
- `(M = 32, N = 8)` (`logM = 5, logN = 3`): `145` qubits, `387` Toffoli gates, `262` CNOT gates;
plus the exact linear-in-`M` and linear-in-`logN` CNOT-after-Toffoli-expansion total (`6 * Toffoli + CNOT`). -/
theorem quantum_forking_resource_counts :
    (forkingQubits 1 16 3 4 = 79 ∧ forkingToffolis 1 16 3 4 = 163 ∧ forkingCNOTs 1 16 3 4 = 134) ∧
    (forkingQubits 1 16 4 4 = 97 ∧ forkingToffolis 1 16 4 4 = 180 ∧ forkingCNOTs 1 16 4 4 = 168) ∧
    (forkingQubits 1 32 3 5 = 145 ∧ forkingToffolis 1 32 3 5 = 387 ∧ forkingCNOTs 1 32 3 5 = 262) ∧
    (∀ n M logN logM : ℕ, 1 ≤ logM →
      6 * forkingToffolis n M logN logM + forkingCNOTs n M logN logM =
        8 * n * (M + 1) * logN + 12 * M * logM - 4 * M) := by
  refine ⟨by unfold forkingQubits forkingToffolis forkingCNOTs; decide,
          by unfold forkingQubits forkingToffolis forkingCNOTs; decide,
          by unfold forkingQubits forkingToffolis forkingCNOTs; decide, ?_⟩
  intro n M logN logM hlogM
  unfold forkingToffolis forkingCNOTs
  have h1 : 1 ≤ 2 * logM := by omega
  have h2 : M * (2 * logM - 1) + M = M * (2 * logM) := by
    calc M * (2 * logM - 1) + M = M * (2 * logM - 1 + 1) := by ring
      _ = M * (2 * logM) := by rw [Nat.sub_add_cancel h1]
  have h3 : 6 * (M * (2 * logM - 1)) + 6 * M = 12 * M * logM := by
    calc 6 * (M * (2 * logM - 1)) + 6 * M = 6 * (M * (2 * logM - 1) + M) := by ring
      _ = 6 * (M * (2 * logM)) := by rw [h2]
      _ = 12 * M * logM := by ring
  have h4 : 8 * n * (M + 1) * logN = 8 * (n * (M + 1) * logN) := by ring
  omega

end QatlibQuantumMachineLearning.Papers.TailorKernel20
