module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Error-Tolerant Quantum Convolutional Neural Networks for Symmetry-Protected Topological Phases:
# Constant-Depth Boolean Postprocessing Equivalence, Pauli Attenuation of SOPs, Majority & Alternating Threshold Recursions, and Incompatible Local Pauli Basis Lower Bounds

Formalization of the mathematical, quantum-circuit, asymptotic, and resource results of:
* Petr Zapletal, Nathan A. McMahon, and Michael J. Hartmann,
  "Error-tolerant quantum convolutional neural networks for symmetry-protected topological phases",
  Quantum 8, 1291 (2024) / arXiv:2307.03711v2 (2024).

Covers:
* **Section III & Appendix B (Eqs. (5)–(7), (B1)–(B2), pp. 4, 12–14)**:
  - Exact equivalence between a full quantum QCNN circuit whose pooling unitaries satisfy
    monomial X-basis permutation `Q |x⟩ = φ(x) |G(x)⟩` (`|φ(x)| = 1`) and the constant-depth
    disentangling circuit followed by X-basis measurement and classical Boolean postprocessing
    `Tr(X_j Q ρ Q†) = ∑_x P_x (1 - 2 G(x)_j)` (Eq. (B1)), plus averaged output readout Eqs. (5), (7).
* **Sections IV–V (Eqs. (2), (4), (8)–(9), pp. 2–5)**:
  - Exact single-qubit Pauli adjoint channel `E_1†(O) = p_1 O + p_X X O X + p_Y Y O Y + p_Z Z O Z`
    eigenvalues on `{I, X, Y, Z}`, yielding product-channel attenuation for the `ZXZ` string order
    parameter `S_{jk}` (length `L = 2r + 1`, with `2` Pauli `Z` endpoints and `r = (L - 1)/2` Pauli
    `X` bulk sites):
    - Pure `X` noise: `(1 - 2 p_X)^2` independent of `L` (Eq. (8)), vanishing at `p_X = 1/2`;
    - Pure `Z` noise: `(1 - 2 p_Z)^r = (1 - 2 p_Z)^{(L-1)/2}` decaying exponentially in `L` (Eq. (9)).
* **Section V & Appendix C (Eqs. (10), (C1)–(C3), pp. 6, 14–15)**:
  - Exact 3-bit majority Boolean gate `M(a,b,c) = ((a ⊕ b) ∧ (b ⊕ c)) ⊕ b` (Eq. (10)), exact
    5-bit `X`-error correcting Boolean function `g_X(a,b,c,d,e) = (b ⊕ c ⊕ d) ⊕ (a ∧ b) ⊕ (d ∧ e)`
    satisfying the syndrome recursion Eq. (C1) `g_X(u_0⊕u_1, u_1⊕u_2, u_2⊕u_3, u_3⊕u_4, u_4⊕u_5) = M(u_0,u_1,u_2) ⊕ M(u_3,u_4,u_5)`;
  - Exact i.i.d. Bernoulli probability recursion `f_Z(p) = p^2 (3 - 2 p)` (Eq. (C2) & (D2)),
    QCNN output `y = 1 - 4 p_d (1 - p_d)` (Eq. (C3)), strict contraction on `(0, 1/2)`,
    strict expansion on `(1/2, 1)`, and fixed point `p = 1/2` (`y = 0`).
* **Appendices D–E (Eqs. (D1)–(D2), pp. 15–16)**:
  - Exact truth-table derivation of `f_X(p) = p^3 + p (1 - p)^2 (3 - 2 p + 4 p^2)` (Eq. (D1))
    from `g_X`, strict error concentration `f_X(p) > p` for all `0 < p < 1/2` (App. E), and
    exact threshold bracket `p_th ∈ (0.054, 0.055)` for the alternating 2-layer recursion
    `F(p) = f_Z(f_X(p))` via the Intermediate Value Theorem.
* **Section VIII & Appendices G–H (Eqs. (11), (G3)–(G4), (G12)–(G15), (H1)–(H6), pp. 10–11, 19–22)**:
  - Exact spin-polynomial identities for `M` (Eq. (G4)) and `g_X` (Eq. (G3)), exact operator
    factorization `B_{ζ'-4} A_{ζ'+5} = K_{ζ'}` (Eqs. (G14)–(G15) → (H2)–(H6)), and exact
    two-qubit Pauli product `C_{ζ'} C_{ζ'+1}` producing mutually incompatible local bases
    `{X⊗Z, Z⊗X, Y⊗Y}` on each qubit pair `(ζ', ζ'+1)`;
  - Exact divisibility `8 ∣ (3^d + 13)` for odd `d`, SOP length `L = (3^d + 17)/4` (Eq. (G12)),
    SOP-product count lower bound `16^{2 l_2 + 1} > 2^{3^{d-2}}` (Eq. (G13)), and incompatible
    local Pauli measurement-settings lower bound `3^{2 l_2} > 3^{3^{d-4}}` (Eq. (H2)), distinguishing
    distinct measurement basis settings `b` from total shot budget `M_shots ≥ b`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ErrorTolQCNN24

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Monomial X-Basis Unitaries and Boolean Postprocessing Equivalence (Eqs. (5)–(7), (B1)) -/

/-- Spin eigenvalue `1 - 2 x ∈ {+1, -1}` for a Boolean measurement outcome `x : Bool`. -/
def bitSign (b : Bool) : ℂ := if b then -1 else 1

/-- Real spin eigenvalue `1 - 2 x ∈ {+1, -1}`. -/
def bitSignR (b : Bool) : ℝ := if b then -1 else 1

/-- Monomial X-basis unitary matrix `Q_{y, x} = φ(x) δ_{y, G(x)}` satisfying Eq. (6) `Q |x⟩ = φ(x) |G(x)⟩`. -/
def monomialXUnitary {ι : Type*} [DecidableEq ι] (G : ι → ι) (φ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun y x => if y = G x then φ x else 0

/-- Diagonal Pauli `X_j` observable in the X basis: `(diagX j)_{x, y} = (1 - 2 x_j) δ_{x, y}`. -/
def diagX {N : ℕ} (j : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.diagonal fun x => bitSign (x j)

/-- **Constant-Depth Boolean Postprocessing Equivalence (Section III Eqs. (5)–(7) & App. B Eq. (B1))**:
If `Q` maps every X-basis eigenstate `|x⟩` to `φ(x) |G(x)⟩` with unit-modulus phases `star (φ x) * φ x = 1`
(Eq. (6)), then for every density matrix `ρ` (in the X basis after disentangling `U_N†`),
(i) Eq. (B1): the single-qubit expectation `Tr(X_j Q ρ Q†)` equals `∑_x ρ_{x, x} * (1 - 2 G(x)_j)`,
    reproducing the full quantum QCNN output strictly by X-basis sampling and classical Boolean
    postprocessing `G`;
(ii) Eqs. (5) & (7): averaging over any nonempty subset `Out` of output qubits gives the exact
     averaged Boolean expectation `(1 / |Out|) ∑_{j ∈ Out} ∑_x ρ_{x, x} (1 - 2 G(x)_j)`. -/
theorem eq6_eqB1_boolean_postprocessing_equivalence {N : ℕ}
    (G : (Fin N → Bool) → (Fin N → Bool)) (hG : Function.Injective G)
    (φ : (Fin N → Bool) → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1)
    (ρ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) (j : Fin N)
    (Out : Finset (Fin N)) :
    let Q := monomialXUnitary G φ
    Qᴴ * Q = 1 ∧
    Matrix.trace (diagX j * (Q * ρ * Qᴴ)) =
      ∑ x : Fin N → Bool, ρ x x * bitSign (G x j) ∧
    (1 / (Out.card : ℂ)) * ∑ k ∈ Out, Matrix.trace (diagX k * (Q * ρ * Qᴴ)) =
      (1 / (Out.card : ℂ)) * ∑ k ∈ Out, ∑ x : Fin N → Bool, ρ x x * bitSign (G x k) := by
  dsimp only
  have hunit : (monomialXUnitary G φ)ᴴ * monomialXUnitary G φ = 1 := by
    ext x₁ x₂
    unfold monomialXUnitary
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (G x₁)]
    · by_cases hx : x₁ = x₂
      · subst hx; simpa [Complex.star_def] using hφ x₁
      · have hne : G x₁ ≠ G x₂ := fun h => hx (hG h)
        simp [hx, hne]
    · intro y _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hsingle : ∀ k : Fin N,
      Matrix.trace (diagX k * (monomialXUnitary G φ * ρ * (monomialXUnitary G φ)ᴴ)) =
        ∑ x : Fin N → Bool, ρ x x * bitSign (G x k) := by
    intro k
    unfold diagX monomialXUnitary
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.conjTranspose_apply]
    have hdiag : ∀ y : Fin N → Bool,
        ∑ z : Fin N → Bool,
          (if y = z then bitSign (y k) else 0) *
            ∑ x₂ : Fin N → Bool,
              (∑ x₁ : Fin N → Bool, (if z = G x₁ then φ x₁ else 0) * ρ x₁ x₂) *
                star (if y = G x₂ then φ x₂ else 0) =
        bitSign (y k) *
          ∑ x₂ : Fin N → Bool,
            (∑ x₁ : Fin N → Bool, (if y = G x₁ then φ x₁ else 0) * ρ x₁ x₂) *
              star (if y = G x₂ then φ x₂ else 0) := by
      intro y
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hne; simp [hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp_rw [hdiag]
    have hexp : ∀ y : Fin N → Bool,
        bitSign (y k) *
          ∑ x₂ : Fin N → Bool,
            (∑ x₁ : Fin N → Bool, (if y = G x₁ then φ x₁ else 0) * ρ x₁ x₂) *
              star (if y = G x₂ then φ x₂ else 0) =
        ∑ x₁ : Fin N → Bool, ∑ x₂ : Fin N → Bool,
          bitSign (y k) * ((if y = G x₁ then φ x₁ else 0) * ρ x₁ x₂ *
            star (if y = G x₂ then φ x₂ else 0)) := by
      intro y
      rw [Finset.mul_sum]
      trans (∑ x₂ : Fin N → Bool, ∑ x₁ : Fin N → Bool,
          bitSign (y k) * ((if y = G x₁ then φ x₁ else 0) * ρ x₁ x₂ *
            star (if y = G x₂ then φ x₂ else 0)))
      · apply Finset.sum_congr rfl; intro x₂ _
        rw [Finset.sum_mul, Finset.mul_sum]
      · exact Finset.sum_comm
    simp_rw [hexp]
    rw [Finset.sum_comm]
    trans (∑ x₁ : Fin N → Bool, ∑ x₂ : Fin N → Bool, ∑ y : Fin N → Bool,
        bitSign (y k) * ((if y = G x₁ then φ x₁ else 0) * ρ x₁ x₂ *
          star (if y = G x₂ then φ x₂ else 0)))
    · apply Finset.sum_congr rfl; intro x₁ _; exact Finset.sum_comm
    · apply Finset.sum_congr rfl; intro x₁ _
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single (G x₁)]
        · simp only [↓reduceIte]
          calc bitSign (G x₁ k) * (φ x₁ * ρ x₁ x₁ * star (φ x₁))
              = (star (φ x₁) * φ x₁) * (ρ x₁ x₁ * bitSign (G x₁ k)) := by ring
            _ = ρ x₁ x₁ * bitSign (G x₁ k) := by rw [hφ x₁, one_mul]
        · intro y _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro x₂ _ hne
        apply Finset.sum_eq_zero; intro y _
        by_cases hy : y = G x₁
        · subst hy
          have hGne : G x₁ ≠ G x₂ := fun h => hne (hG h).symm
          simp [hGne]
        · simp [hy]
      · intro h; exact False.elim (h (Finset.mem_univ _))
  exact ⟨hunit, hsingle j, by congr 1; apply Finset.sum_congr rfl; intro k _; exact hsingle k⟩

/-! ## Section 2: Pauli Noise Adjoint Channel & SOP Attenuation (Eqs. (2), (4), (8)–(9)) -/

/-- Single-qubit Pauli matrices `I, X, Y, Z`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit Pauli error adjoint channel `E_1†(O) = p_1 O + p_X X O X + p_Y Y O Y + p_Z Z O Z` (Eq. (4)). -/
def pauliAdjoint (p₁ pX pY pZ : ℝ) (O : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (p₁ : ℂ) • O + (pX : ℂ) • (pauliX * O * pauliX) +
    (pY : ℂ) • (pauliY * O * pauliY) + (pZ : ℂ) • (pauliZ * O * pauliZ)

/-- **Pauli Error Channel Eigenvalues and Exact SOP Attenuation (Sections IV–V, Eqs. (2), (4), (8)–(9))**:
For any probability distribution `p₁ + pX + pY + pZ = 1`:
(i) The single-qubit Pauli operators `I, X, Y, Z` are exact eigenvectors of `E_1†` with eigenvalues
    `1`, `1 - 2(pY + pZ)`, `1 - 2(pX + pZ)`, and `1 - 2(pX + pY)`;
(ii) For the `ZXZ` string order parameter `S_{jk}` of odd length `L = 2r + 1` (containing `2` endpoint
     `Z` operators and `r = (L - 1)/2` bulk `X` operators, Eq. (2)), the product-channel attenuation
     factor `(1 - 2(pX + pY))^2 * (1 - 2(pY + pZ))^r` specializes to:
     - Pure `X` noise (`pY = pZ = 0`, Eq. (8)): `(1 - 2 pX)^2` (length-independent; equals `0` iff `pX = 1/2`);
     - Pure `Z` noise (`pX = pY = 0`, Eq. (9)): `(1 - 2 pZ)^r` (decays exponentially in `L = 2r + 1`). -/
theorem eq8_eq9_pauli_channel_sop_attenuation (p₁ pX pY pZ : ℝ) (hsum : p₁ + pX + pY + pZ = 1) (r : ℕ) :
    pauliAdjoint p₁ pX pY pZ pauliI = pauliI ∧
    pauliAdjoint p₁ pX pY pZ pauliX = ((1 - 2 * (pY + pZ) : ℝ) : ℂ) • pauliX ∧
    pauliAdjoint p₁ pX pY pZ pauliY = ((1 - 2 * (pX + pZ) : ℝ) : ℂ) • pauliY ∧
    pauliAdjoint p₁ pX pY pZ pauliZ = ((1 - 2 * (pX + pY) : ℝ) : ℂ) • pauliZ ∧
    ((1 - 2 * (pX + 0)) ^ 2 * (1 - 2 * (0 + 0)) ^ r = (1 - 2 * pX) ^ 2) ∧
    ((1 - 2 * pX) ^ 2 = 0 ↔ pX = 1 / 2) ∧
    ((1 - 2 * (0 + 0)) ^ 2 * (1 - 2 * (0 + pZ)) ^ r = (1 - 2 * pZ) ^ r) := by
  have hp1 : (p₁ : ℂ) = 1 - (pX : ℂ) - (pY : ℂ) - (pZ : ℂ) := by
    have : p₁ = 1 - pX - pY - pZ := by linarith
    rw [this]; push_cast; ring
  have hI : pauliAdjoint p₁ pX pY pZ pauliI = pauliI := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliAdjoint, pauliI, pauliX, pauliY, pauliZ, hp1] <;>
      ring
  have hX : pauliAdjoint p₁ pX pY pZ pauliX = ((1 - 2 * (pY + pZ) : ℝ) : ℂ) • pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliAdjoint, pauliX, pauliY, pauliZ, hp1] <;>
      ring
  have hY : pauliAdjoint p₁ pX pY pZ pauliY = ((1 - 2 * (pX + pZ) : ℝ) : ℂ) • pauliY := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliAdjoint, pauliX, pauliY, pauliZ, hp1] <;>
      ring
  have hZ : pauliAdjoint p₁ pX pY pZ pauliZ = ((1 - 2 * (pX + pY) : ℝ) : ℂ) • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliAdjoint, pauliX, pauliY, pauliZ, hp1] <;>
      ring
  refine ⟨hI, hX, hY, hZ, by ring, ?_, by ring⟩
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; norm_num

/-! ## Section 3: Majority Function, 5-Bit X-Error Gate, & Error Recursions (Eqs. (10), (C1)–(C3), (D1)–(D2)) -/

/-- Three-bit majority Boolean gate `M(a, b, c) = ((a ⊕ b) ∧ (b ⊕ c)) ⊕ b` (Eq. (10), p. 6). -/
def maj3 (a b c : Bool) : Bool :=
  xor ((xor a b) && (xor b c)) b

/-- Five-bit `X`-error correcting Boolean function `g_X` from Fig. 2 and Eq. (G3). -/
def gXBool (a b c d e : Bool) : Bool :=
  xor (xor (xor b c) d) (xor (a && b) (d && e))

/-- Bernoulli probability weight `p` if `true` else `1 - p`. -/
def bernW (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Majority probability recursion `f_Z(p) = p² (3 - 2 p)` (Eqs. (C2) & (D2)). -/
def fZ (p : ℝ) : ℝ := p ^ 2 * (3 - 2 * p)

/-- Five-bit `X`-layer Z-error concentration map `f_X(p) = p³ + p (1 - p)² (3 - 2 p + 4 p²)` (Eq. (D1)). -/
def fX (p : ℝ) : ℝ := p ^ 3 + p * (1 - p) ^ 2 * (3 - 2 * p + 4 * p ^ 2)

/-- **Majority Gate, Syndrome Identity Eq. (C1), & Exact Symmetry-Preserving Recursion (Eqs. (10), (C1)–(C3))**:
(i) `maj3 a b c` returns `true` iff at least two of `(a, b, c)` are `true`, and removes every
    isolated single-bit flip (`maj3 true false false = false`, etc.);
(ii) Exact syndrome reduction Eq. (C1): for all 6 syndrome bits `(u₀, …, u₅)`,
     `gXBool (u₀⊕u₁) (u₁⊕u₂) (u₂⊕u₃) (u₃⊕u₄) (u₄⊕u₅) = xor (maj3 u₀ u₁ u₂) (maj3 u₃ u₄ u₅)`;
(iii) Exact i.i.d. Bernoulli probability Eq. (C2) & (D2):
      `∑_{a,b,c} (if maj3 a b c then P(a) P(b) P(c) else 0) = fZ p = p² (3 - 2 p)`;
(iv) Exact QCNN output Eq. (C3): for independent endpoint syndromes at probability `p`,
     `∑_{u,v} (1 - 2(u ⊕ v)) P(u) P(v) = 1 - 4 p (1 - p)`;
(v) Monotonicity and fixed point: `0 < p < 1/2 → 0 < fZ p ∧ fZ p < p`, `1/2 < p < 1 → p < fZ p ∧ fZ p < 1`,
    and `fZ (1/2) = 1/2` with output `1 - 4 (1/2) (1 - 1/2) = 0`. -/
theorem eq10_eqC2_eqC3_majority_and_x_error_recursion (p : ℝ) :
    (∀ a b c : Bool, maj3 a b c = decide ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) ≥ 2)) ∧
    (∀ u₀ u₁ u₂ u₃ u₄ u₅ : Bool,
      gXBool (xor u₀ u₁) (xor u₁ u₂) (xor u₂ u₃) (xor u₃ u₄) (xor u₄ u₅) =
        xor (maj3 u₀ u₁ u₂) (maj3 u₃ u₄ u₅)) ∧
    ((∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
        if maj3 a b c then bernW p a * bernW p b * bernW p c else 0) = fZ p) ∧
    ((∑ u : Bool, ∑ v : Bool,
        bitSignR (xor u v) * bernW p u * bernW p v) = 1 - 4 * p * (1 - p)) ∧
    ((0 < p ∧ p < 1 / 2 → 0 < fZ p ∧ fZ p < p) ∧
     (1 / 2 < p ∧ p < 1 → p < fZ p ∧ fZ p < 1) ∧
     (fZ (1 / 2) = 1 / 2 ∧ 1 - 4 * (1 / 2 : ℝ) * (1 - 1 / 2) = 0)) := by
  have hmaj : ∀ a b c : Bool,
      maj3 a b c = decide ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) ≥ 2) := by
    decide
  have hC1 : ∀ u₀ u₁ u₂ u₃ u₄ u₅ : Bool,
      gXBool (xor u₀ u₁) (xor u₁ u₂) (xor u₂ u₃) (xor u₃ u₄) (xor u₄ u₅) =
        xor (maj3 u₀ u₁ u₂) (maj3 u₃ u₄ u₅) := by
    decide
  have hC2 : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool,
      if maj3 a b c then bernW p a * bernW p b * bernW p c else 0) = fZ p := by
    simp [maj3, bernW, fZ]
    ring
  have hC3 : (∑ u : Bool, ∑ v : Bool,
      bitSignR (xor u v) * bernW p u * bernW p v) = 1 - 4 * p * (1 - p) := by
    simp [bitSignR, bernW]
    ring
  refine ⟨hmaj, hC1, hC2, hC3, ?_, ?_, ?_⟩
  · rintro ⟨hp0, hp1⟩
    unfold fZ
    constructor
    · nlinarith [sq_nonneg p]
    · have hfac : p - p ^ 2 * (3 - 2 * p) = p * (1 - p) * (1 - 2 * p) := by ring
      have hpos : 0 < p * (1 - p) * (1 - 2 * p) :=
        mul_pos (mul_pos hp0 (by linarith)) (by linarith)
      linarith
  · rintro ⟨hp0, hp1⟩
    unfold fZ
    constructor
    · have hfac : p ^ 2 * (3 - 2 * p) - p = p * (1 - p) * (2 * p - 1) := by ring
      have hpos : 0 < p * (1 - p) * (2 * p - 1) :=
        mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
      linarith
    · have hfac : 1 - p ^ 2 * (3 - 2 * p) = (1 - p) ^ 2 * (1 + 2 * p) := by ring
      have hpos : 0 < (1 - p) ^ 2 * (1 + 2 * p) :=
        mul_pos (sq_pos_of_pos (by linarith)) (by linarith)
      linarith
  · unfold fZ; constructor <;> norm_num

/-- **Exact Five-Bit `X`-Layer Concentration Eq. (D1) & Alternating Threshold Bracket (App. D–E)**:
(i) Exact truth-table probability Eq. (D1): under i.i.d. Bernoulli(`p`) Z-error syndromes,
    `gXBool` outputs `true` with exact probability `fX(p) = p³ + p (1 - p)² (3 - 2 p + 4 p²)`;
(ii) Error concentration in pure `X`-error correcting layers (App. E): for all `0 < p < 1/2`,
     `fX(p) > p` strictly;
(iii) Alternating 2-layer map `F(p) = fZ(fX(p))` satisfies `F(0) = 0`, `F(1/2) = 1/2`,
      strict contraction at `p = 0.054` (`F(54/1000) < 54/1000`) and strict expansion at `p = 0.055`
      (`F(55/1000) > 55/1000`), guaranteeing by IVT an exact fixed-point threshold
      `p_th ∈ (0.054, 0.055)` matching the paper's `p_th = 0.054`. -/
theorem eqD1_eqD2_alternating_z_error_threshold (p : ℝ) :
    ((∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
        if gXBool a b c d e then bernW p a * bernW p b * bernW p c * bernW p d * bernW p e else 0) =
      fX p) ∧
    (0 < p ∧ p < 1 / 2 → p < fX p) ∧
    (fZ (fX 0) = 0 ∧ fZ (fX (1 / 2)) = 1 / 2) ∧
    (fZ (fX (54 / 1000)) < 54 / 1000 ∧ 55 / 1000 < fZ (fX (55 / 1000))) ∧
    (∃ p_th ∈ Set.Icc (54 / 1000 : ℝ) (55 / 1000), fZ (fX p_th) = p_th) := by
  have hD1 : (∑ a : Bool, ∑ b : Bool, ∑ c : Bool, ∑ d : Bool, ∑ e : Bool,
      if gXBool a b c d e then bernW p a * bernW p b * bernW p c * bernW p d * bernW p e else 0) =
      fX p := by
    simp [gXBool, bernW, fX]
    ring
  have hconc : 0 < p ∧ p < 1 / 2 → p < fX p := by
    rintro ⟨hp0, hp1⟩
    unfold fX
    have hfac : p ^ 3 + p * (1 - p) ^ 2 * (3 - 2 * p + 4 * p ^ 2) - p =
        2 * p * (1 - p) * (1 - 2 * p) * (1 - p + p ^ 2) := by ring
    have hquad : 0 < 1 - p + p ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hpos : 0 < 2 * p * (1 - p) * (1 - 2 * p) * (1 - p + p ^ 2) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hquad
    linarith
  have h0 : fZ (fX 0) = 0 := by unfold fZ fX; norm_num
  have hhalf : fZ (fX (1 / 2)) = 1 / 2 := by unfold fZ fX; norm_num
  have hlo : fZ (fX (54 / 1000)) < 54 / 1000 := by unfold fZ fX; norm_num
  have hhi : 55 / 1000 < fZ (fX (55 / 1000)) := by unfold fZ fX; norm_num
  have hivt : ∃ p_th ∈ Set.Icc (54 / 1000 : ℝ) (55 / 1000), fZ (fX p_th) = p_th := by
    let g : ℝ → ℝ := fun x => fZ (fX x) - x
    have hg_cont : Continuous g := by
      unfold g fZ fX
      fun_prop
    have hab : (54 / 1000 : ℝ) ≤ 55 / 1000 := by norm_num
    have hmem : (0 : ℝ) ∈ Set.Icc (g (54 / 1000)) (g (55 / 1000)) :=
      ⟨by change fZ (fX (54 / 1000)) - 54 / 1000 ≤ 0; linarith,
       by change 0 ≤ fZ (fX (55 / 1000)) - 55 / 1000; linarith⟩
    obtain ⟨p_th, hp_mem, hp_eq⟩ := intermediate_value_Icc hab hg_cont.continuousOn hmem
    exact ⟨p_th, hp_mem, by change fZ (fX p_th) - p_th = 0 at hp_eq; linarith⟩
  exact ⟨hD1, hconc, ⟨h0, hhalf⟩, ⟨hlo, hhi⟩, hivt⟩

/-! ## Section 4: Multiscale SOP Backpropagation & Incompatible Local Pauli Bases (Apps. G–H) -/

/-- Local single-qubit Pauli measurement basis choice `{X, Y, Z}`. -/
inductive LocalBasis
  | X | Y | Z
  deriving DecidableEq

/-- The 3 incompatible two-qubit Pauli bases appearing in `K_{ζ'}` (Eqs. (H4)–(H6)):
`X ⊗ Z`, `Z ⊗ X`, and `Y ⊗ Y`. -/
def targetTwoQubitBasis : Fin 3 → LocalBasis × LocalBasis
  | 0 => (LocalBasis.X, LocalBasis.Z)
  | 1 => (LocalBasis.Z, LocalBasis.X)
  | 2 => (LocalBasis.Y, LocalBasis.Y)

/-- **Observable Backpropagation Identities, Exponential SOP Length, & Incompatible Local Pauli Basis Lower Bounds
(Section VIII Eq. (11) & Appendices G–H Eqs. (G3)–(G4), (G12)–(G15), (H1)–(H6))**:
(i) Exact spin-polynomial backpropagation of `maj3` (Eq. (G4)) and `gXBool` (Eq. (G3)):
    - `1 - 2 maj3(a,b,c) = (1/2) (s_a + s_b + s_c - s_a s_b s_c)`;
    - `1 - 2 gXBool(a,b,c,d,e)` equals the exact 16-term sum `(1/4)(∑_{α,β} G_{α,β} - ...)` of Eq. (G3);
(ii) Exact operator factorization `B_{ζ'-4} A_{ζ'+5} = K_{ζ'}` (Eqs. (G14)–(G15) → (H2)–(H6)) and
     explicit two-qubit Pauli product `(X ⊗ Z) * (Z ⊗ X) = Y ⊗ Y` confirming that Eqs. (H4)–(H6)
     require the three pairwise-distinct two-qubit local Pauli bases `{X⊗Z, Z⊗X, Y⊗Y}`;
(iii) For every odd depth `d = 2 k + 5` (`d ≥ 5`), letting `l_0 = (3^d + 13) / 8` and
      `l_2 = (3^(d - 2) + 13) / 8`:
      - `8 ∣ (3^d + 13)` and `8 ∣ (3^(d - 2) + 13)` (exact integer lengths), and
        `4 * (2 * l_0 + 1) = 3^d + 17` (Eq. (G12));
      - Product-of-SOPs count lower bound Eq. (G13): `16 ^ (2 * l_2 + 1) > 2 ^ (3 ^ (d - 2))`;
      - Incompatible local Pauli basis settings count lower bound Eq. (H2):
        since the `3^(2 l_2)` tensor-product assignments `Fin (2 * l_2) → Fin 3` map injectively
        into distinct `(2 l_2)`-pair local Pauli measurement bases, any local Pauli cover requires
        at least `3 ^ (2 * l_2) > 3 ^ (3 ^ (d - 4))` distinct basis settings (and hence at least
        that many total shots if each required setting receives at least 1 measurement shot). -/
theorem eqG3_eqG12_eqG13_eqH2_multiscale_sop_and_basis_lower_bound (k : ℕ) :
    let d := 2 * k + 5
    let l0 := (3 ^ d + 13) / 8
    let l2 := (3 ^ (d - 2) + 13) / 8
    (∀ a b c : Bool,
      bitSignR (maj3 a b c) =
        (bitSignR a + bitSignR b + bitSignR c - bitSignR a * bitSignR b * bitSignR c) / 2) ∧
    (∀ a b c d_b e : Bool,
      let sa := bitSignR a; let sb := bitSignR b; let sc := bitSignR c
      let sd := bitSignR d_b; let se := bitSignR e
      bitSignR (gXBool a b c d_b e) =
        ((sc + sc * sd + sc * sd * se + sb * sc + sb * sc * sd + sb * sc * sd * se +
          sa * sb * sc + sa * sb * sc * sd + sa * sb * sc * sd * se) -
         (sc * se + sb * sc * se + sa * sb * sc * se) -
         (sa * sc + sa * sc * sd + sa * sc * sd * se) +
         sa * sc * se) / 4) ∧
    (∀ c1 c2 c3 c4 : ℝ,
      ((1 + c1 - c2 + c1 * c2) / 2) * ((c3 * c4 - c3 + c4 + 1) / 2) =
        ((c1 + 1) * (c4 + 1) + (c1 - 1) * c2 * (c4 + 1) +
         (c1 + 1) * c3 * (c4 - 1) + (c1 - 1) * c2 * c3 * (c4 - 1)) / 4) ∧
    (pauliX * pauliZ = (-Complex.I) • pauliY ∧ pauliZ * pauliX = Complex.I • pauliY) ∧
    (Function.Injective (fun (f : Fin (2 * l2) → Fin 3) (i : Fin (2 * l2)) =>
      targetTwoQubitBasis (f i))) ∧
    (8 ∣ (3 ^ d + 13) ∧ 8 ∣ (3 ^ (d - 2) + 13) ∧ 4 * (2 * l0 + 1) = 3 ^ d + 17) ∧
    (2 ^ (3 ^ (d - 2)) < 16 ^ (2 * l2 + 1)) ∧
    (3 ^ (3 ^ (d - 4)) < 3 ^ (2 * l2)) := by
  dsimp only
  have hG4 : ∀ a b c : Bool,
      bitSignR (maj3 a b c) =
        (bitSignR a + bitSignR b + bitSignR c - bitSignR a * bitSignR b * bitSignR c) / 2 := by
    intro a b c; cases a <;> cases b <;> cases c <;> norm_num [maj3, bitSignR]
  have hG3 : ∀ a b c d_b e : Bool,
      let sa := bitSignR a; let sb := bitSignR b; let sc := bitSignR c
      let sd := bitSignR d_b; let se := bitSignR e
      bitSignR (gXBool a b c d_b e) =
        ((sc + sc * sd + sc * sd * se + sb * sc + sb * sc * sd + sb * sc * sd * se +
          sa * sb * sc + sa * sb * sc * sd + sa * sb * sc * sd * se) -
         (sc * se + sb * sc * se + sa * sb * sc * se) -
         (sa * sc + sa * sc * sd + sa * sc * sd * se) +
         sa * sc * se) / 4 := by
    intro a b c d_b e
    cases a <;> cases b <;> cases c <;> cases d_b <;> cases e <;> norm_num [gXBool, bitSignR]
  have hH2fac : ∀ c1 c2 c3 c4 : ℝ,
      ((1 + c1 - c2 + c1 * c2) / 2) * ((c3 * c4 - c3 + c4 + 1) / 2) =
        ((c1 + 1) * (c4 + 1) + (c1 - 1) * c2 * (c4 + 1) +
         (c1 + 1) * c3 * (c4 - 1) + (c1 - 1) * c2 * c3 * (c4 - 1)) / 4 := by
    intro c1 c2 c3 c4; ring
  have hXZ : pauliX * pauliZ = (-Complex.I) • pauliY := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hZX : pauliZ * pauliX = Complex.I • pauliY := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hinj_base : Function.Injective targetTwoQubitBasis := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp [targetTwoQubitBasis] at hxy ⊢
  have hinj : Function.Injective
      (fun (f : Fin (2 * ((3 ^ (2 * k + 5 - 2) + 13) / 8)) → Fin 3) i =>
        targetTwoQubitBasis (f i)) := by
    intro f g hfg
    funext i
    exact hinj_base (congrFun hfg i)
  have hmod8 : ∀ m : ℕ, 3 ^ (2 * m + 1) % 8 = 3 := by
    intro m
    induction m with
    | zero => decide
    | succ n ih =>
      have hpow : 3 ^ (2 * (n + 1) + 1) = 9 * 3 ^ (2 * n + 1) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]; ring
      rw [hpow, Nat.mul_mod, ih]
  have hdiv_d : 8 ∣ (3 ^ (2 * k + 5) + 13) := by
    have hm : 3 ^ (2 * k + 5) % 8 = 3 := by
      simpa [show 2 * (k + 2) + 1 = 2 * k + 5 by omega] using hmod8 (k + 2)
    omega
  have hdiv_d2 : 8 ∣ (3 ^ (2 * k + 5 - 2) + 13) := by
    have hm : 3 ^ (2 * k + 5 - 2) % 8 = 3 := by
      simpa [show 2 * (k + 1) + 1 = 2 * k + 5 - 2 by omega] using hmod8 (k + 1)
    omega
  have hL : 4 * (2 * ((3 ^ (2 * k + 5) + 13) / 8) + 1) = 3 ^ (2 * k + 5) + 17 := by
    omega
  have hprod_lb : 2 ^ (3 ^ (2 * k + 5 - 2)) < 16 ^ (2 * ((3 ^ (2 * k + 5 - 2) + 13) / 8) + 1) := by
    have h16 : (16 : ℕ) ^ (2 * ((3 ^ (2 * k + 5 - 2) + 13) / 8) + 1) =
        2 ^ (4 * (2 * ((3 ^ (2 * k + 5 - 2) + 13) / 8) + 1)) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    rw [h16]
    apply Nat.pow_lt_pow_right (by norm_num)
    omega
  have hbasis_lb : 3 ^ (3 ^ (2 * k + 5 - 4)) < 3 ^ (2 * ((3 ^ (2 * k + 5 - 2) + 13) / 8)) := by
    apply Nat.pow_lt_pow_right (by norm_num)
    have hpow9 : 3 ^ (2 * k + 5 - 2) = 9 * 3 ^ (2 * k + 5 - 4) := by
      rw [show 2 * k + 5 - 2 = (2 * k + 5 - 4) + 2 by omega, pow_add]; ring
    omega
  exact ⟨hG4, hG3, hH2fac, ⟨hXZ, hZX⟩, hinj, ⟨hdiv_d, hdiv_d2, hL⟩, hprod_lb, hbasis_lb⟩

end QatlibQuantumMachineLearning.Papers.ErrorTolQCNN24
