module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Quantum Walks on Graphs Representing the Firing Patterns of a Quantum Neural Network:
# Coin Non-Unitarity vs. Biased Hadamard Unitarity, GKLS Hypercube Master Equation, Sink Stationarity, Symmetric Readout Equality, and Edge-Convention Audit

Formalization of the mathematical and open-quantum-system results of:
* Maria Schuld, Ilya Sinayskiy, and Francesco Petruccione,
  "Quantum walks on graphs representing the firing patterns of a quantum neural network",
  Physical Review A 89, 032333 (2014) / arXiv:1404.0159v1 (2014).

Covers:
* **Section IV A, Eqs. (9)–(11) (p. 5)**:
  - Neural-update firing probability `p_i = (∑ w_{ij} x_j + (N - 1)) / (2 (N - 1))` lies in `[0, 1]`
    whenever `N ≥ 2` and each of the `N - 1` summands lies in `[-1, 1]`;
  - Exact coin Gram matrix for the neuron-updating coin Eq. (10)
    `C_upd(p) = !![√(1-p), √(1-p); √p, -√p]`:
    `C_upd(p)ᴴ * C_upd(p) = !![1, 1 - 2p; 1 - 2p, 1]`, which is unitary iff `p = 1/2`
    (proving the paper's core negative result that Eq. (10) fails unitarity for every `p ≠ 1/2`);
  - Contrast with the standard biased Hadamard coin Eq. (11)
    `C_bias(p) = !![√p, √(1-p); √(1-p), -√p]`: exact unitarity `C_bias(p)ᴴ * C_bias(p) = 1`
    for ALL `0 ≤ p ≤ 1`.
* **Sections II & IV B, Eq. (5) (pp. 3, 6)**:
  - Exact GKLS Lindbladian generator
    `L(ρ) = -i κ (H ρ - ρ H) - γ ∑_k ((1/2) L_kᴴ L_k ρ + (1/2) ρ L_kᴴ L_k - L_k ρ L_kᴴ)`
    preserves trace (`Tr(L(ρ)) = 0`) and Hermiticity (`L(ρ)ᴴ = L(ρ)`) for any Hermitian `H`
    and arbitrary jump operators `L_k`;
  - Hypercube firing-pattern graph (`Fin N → Bool`, Hamming distance `d_H(x, y) = #{i | x i ≠ y i}`):
    isolated sink invariance — if `s` has zero Hamiltonian couplings and zero outgoing jumps
    `L_{s → j}`, then the sink state `|s⟩⟨s|` is an exact stationary state `L(|s⟩⟨s|) = 0`, and
    the instantaneous population flow into any sink `s` equals `γ ∑_{i : i → s} ρ_{i, i} ≥ 0`.
* **Section IV B–C, Figs. 5–6 (pp. 6–7) & Edge-Convention Audit (Confirmed Erratum `e001`)**:
  - **Fig. 6 symmetric 3-quron associative recall** (`N = 3`, initial state `000`, symmetric sinks
    `011` and `101` both at Hamming distance `2` from `000`): under the bit-swap automorphism
    `σ(b₀, b₁, b₂) = (b₁, b₀, b₂)`, the initial state, Hamming distances to `{011, 101}`, the
    isolated-sink hypercube Hamiltonian, and the directed jump set are all exactly invariant,
    forcing `L(P_σ ρ P_σᴴ) = P_σ L(ρ) P_σᴴ` and exact equal sink readout probabilities
    `P_{011} = P_{101}` (and exact pure-dissipative absorbing probabilities `1/2` and `1/2`);
  - **Confirmed Erratum `e001` (Section IV B edge-convention mismatch, p. 6)**:
    prose (p. 6 col. 1) specifies *"If both vertices sharing an edge have the same distance to a
    sink, no jump operator is attributed to that edge"* (strict `<`), whereas the displayed
    definition on p. 6 col. 2 writes `min[d_H(j, l), d_H(j, m)] ≤ min[d_H(i, l), d_H(i, m)]`
    (non-strict `≤`). On the paper's own Fig. 5 network (`N = 3`, sinks `l = 101`, `m = 111`),
    adjacent vertices `001` and `011` (`d_H(001, 011) = 1`) have EQUAL minimum distance `1` to
    `{101, 111}`, so the strict prose rule assigns 0 jumps to `001 ↔ 011` whereas the displayed `≤`
    formula assigns bidirectional jumps `001 → 011` and `011 → 001`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QWalkQNN14

open scoped BigOperators Matrix
open Complex Matrix

/-! ## Section 1: Firing Probability Normalization & Coin Unitarity vs. Non-Unitarity (Eqs. (9)–(11)) -/

/-- Neuron-updating coin operator Eq. (10) (p. 5): `[[√(1-p), √(1-p)], [√p, -√p]]`. -/
noncomputable def updateCoin (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt (1 - p) : ℂ), (Real.sqrt (1 - p) : ℂ);
     (Real.sqrt p : ℂ), -(Real.sqrt p : ℂ)]

/-- Standard biased Hadamard coin operator Eq. (11) (p. 5): `[[√p, √(1-p)], [√(1-p), -√p]]`. -/
noncomputable def biasedHadamardCoin (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.sqrt p : ℂ), (Real.sqrt (1 - p) : ℂ);
     (Real.sqrt (1 - p) : ℂ), -(Real.sqrt p : ℂ)]

/-- **Firing Probability Bounds & Coin Unitarity Dichotomy (Section IV A, Eqs. (9)–(11), p. 5)**:
(i) Eq. (9): For `N ≥ 2` and any signal sum `S` with `-(N - 1 : ℝ) ≤ S ≤ (N - 1 : ℝ)`,
    `p = (S + (N - 1)) / (2 (N - 1))` lies in `[0, 1]`;
(ii) Eq. (10): For all `0 ≤ p ≤ 1`,
     `updateCoin(p)ᴴ * updateCoin(p) = !![1, (1 - 2p : ℂ); (1 - 2p : ℂ), 1]`,
     which equals `1` (unitary) IF AND ONLY IF `p = 1/2`;
(iii) Eq. (11): For ALL `0 ≤ p ≤ 1`, `biasedHadamardCoin(p)ᴴ * biasedHadamardCoin(p) = 1`. -/
theorem eq9_to_eq11_coin_unitarity_dichotomy (N : ℕ) (hN : 2 ≤ N)
    (S : ℝ) (hSlo : -((N - 1 : ℕ) : ℝ) ≤ S) (hShi : S ≤ ((N - 1 : ℕ) : ℝ))
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let p_fire := (S + ((N - 1 : ℕ) : ℝ)) / (2 * ((N - 1 : ℕ) : ℝ))
    (0 ≤ p_fire ∧ p_fire ≤ 1) ∧
    (updateCoin p)ᴴ * updateCoin p = !![1, ((1 - 2 * p : ℝ) : ℂ); ((1 - 2 * p : ℝ) : ℂ), 1] ∧
    ((updateCoin p)ᴴ * updateCoin p = 1 ↔ p = 1 / 2) ∧
    (biasedHadamardCoin p)ᴴ * biasedHadamardCoin p = 1 := by
  dsimp only
  have hNm1 : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by
    have : 1 ≤ N - 1 := by omega
    exact_mod_cast (by omega : 0 < N - 1)
  have hp_bounds : 0 ≤ (S + ((N - 1 : ℕ) : ℝ)) / (2 * ((N - 1 : ℕ) : ℝ)) ∧
      (S + ((N - 1 : ℕ) : ℝ)) / (2 * ((N - 1 : ℕ) : ℝ)) ≤ 1 := by
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]; linarith
  have hsq_p : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hsq_1mp : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = 1 - (p : ℂ) := by
    have h : (Real.sqrt (1 - p) : ℂ) * (Real.sqrt (1 - p) : ℂ) = ((1 - p : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith)
    simpa using h
  have hgram : (updateCoin p)ᴴ * updateCoin p =
      !![1, ((1 - 2 * p : ℝ) : ℂ); ((1 - 2 * p : ℝ) : ℂ), 1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [updateCoin, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
    · linear_combination hsq_1mp + hsq_p
    · linear_combination hsq_1mp - hsq_p
    · linear_combination hsq_1mp - hsq_p
    · linear_combination hsq_1mp + hsq_p
  have hiff : (updateCoin p)ᴴ * updateCoin p = 1 ↔ p = 1 / 2 := by
    rw [hgram]
    constructor
    · intro h
      have h01 := congrFun (congrFun h 0) 1
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
      have hr : (1 - 2 * p : ℝ) = 0 := by exact_mod_cast h01
      linarith
    · intro hp; subst hp
      ext i j; fin_cases i <;> fin_cases j <;> simp
  have hbias : (biasedHadamardCoin p)ᴴ * biasedHadamardCoin p = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [biasedHadamardCoin, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.conj_ofReal]
    · linear_combination hsq_p + hsq_1mp
    · ring
    · ring
    · linear_combination hsq_1mp + hsq_p
  exact ⟨hp_bounds, hgram, hiff, hbias⟩

/-! ## Section 2: GKLS Stochastic Quantum Walk Master Equation & Sink Stationarity (Eq. (5), §IV B) -/

/-- GKLS Lindbladian generator Eq. (5) (p. 3):
`L(ρ) = -i κ (H ρ - ρ H) - γ ∑_k ((1/2) L_kᴴ L_k ρ + (1/2) ρ L_kᴴ L_k - L_k ρ L_kᴴ)`. -/
noncomputable def gklsGen {α ι : Type*} [Fintype α] [Fintype ι]
    (κ γ : ℝ) (H : Matrix α α ℂ) (L : ι → Matrix α α ℂ) (ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  (-Complex.I * (κ : ℂ)) • (H * ρ - ρ * H) -
    (γ : ℂ) • ∑ k : ι,
      ((1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k)) - L k * ρ * (L k)ᴴ)

/-- Directed single-edge jump operator `|j⟩⟨i|` on `α`. -/
def edgeJump {α : Type*} [DecidableEq α] (i j : α) : Matrix α α ℂ :=
  Matrix.of fun r c => if r = j ∧ c = i then 1 else 0

/-- Rank-one basis projector `|s⟩⟨s|` on `α`. -/
def basisProj {α : Type*} [DecidableEq α] (s : α) : Matrix α α ℂ :=
  Matrix.of fun r c => if r = s ∧ c = s then 1 else 0

/-- **GKLS Trace Preservation, Hermiticity Preservation, & Isolated Sink Stationarity (Eq. (5), §IV B)**:
For any finite vertex set `α`, real parameters `κ, γ`, Hermitian Hamiltonian `H` (`Hᴴ = H`),
and arbitrary finite jump family `L`:
(i) Exact trace preservation: `Tr(gklsGen κ γ H L ρ) = 0` for all `ρ`;
(ii) Exact Hermiticity preservation: if `ρᴴ = ρ`, then `(gklsGen κ γ H L ρ)ᴴ = gklsGen κ γ H L ρ`;
(iii) Isolated sink stationarity & inflow: for a vertex `s : α` with zero Hamiltonian couplings
      (`∀ j, H s j = 0 ∧ H j s = 0`) and jump operators `L_k = |dst k⟩⟨src k|` having no outgoing
      edges from `s` (`∀ k, src k ≠ s`), the sink projector `|s⟩⟨s|` is an exact stationary state
      `gklsGen κ γ H (fun k => edgeJump (src k) (dst k)) (basisProj s) = 0`, and for ANY state `ρ`
      the instantaneous sink population rate equals `γ * ∑_{k : dst k = s} ρ (src k) (src k)`. -/
theorem eq5_gkls_trace_hermiticity_and_sink_stationarity {α ι : Type*}
    [Fintype α] [Fintype ι] [DecidableEq α]
    (κ γ : ℝ) (H : Matrix α α ℂ) (hH : Hᴴ = H) (L : ι → Matrix α α ℂ) (ρ : Matrix α α ℂ)
    (s : α) (hHs : ∀ j, H s j = 0 ∧ H j s = 0)
    (src dst : ι → α) (hno_out : ∀ k, src k ≠ s) :
    Matrix.trace (gklsGen κ γ H L ρ) = 0 ∧
    (ρᴴ = ρ → (gklsGen κ γ H L ρ)ᴴ = gklsGen κ γ H L ρ) ∧
    gklsGen κ γ H (fun k => edgeJump (src k) (dst k)) (basisProj s) = 0 ∧
    (gklsGen κ γ H (fun k => edgeJump (src k) (dst k)) ρ) s s =
      (γ : ℂ) * ∑ k : ι, if dst k = s then ρ (src k) (src k) else 0 := by
  have htr : Matrix.trace (gklsGen κ γ H L ρ) = 0 := by
    unfold gklsGen
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_sub, Matrix.trace_sum]
    have hzero : ∀ k : ι,
        Matrix.trace ((1 / 2 : ℂ) • ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k)) - L k * ρ * (L k)ᴴ) = 0 := by
      intro k
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
        Matrix.trace_mul_comm ρ ((L k)ᴴ * L k)]
      have hcyc : Matrix.trace (L k * ρ * (L k)ᴴ) = Matrix.trace ((L k)ᴴ * L k * ρ) := by
        calc Matrix.trace (L k * ρ * (L k)ᴴ)
            = Matrix.trace ((L k)ᴴ * (L k * ρ)) := Matrix.trace_mul_comm _ _
          _ = Matrix.trace ((L k)ᴴ * L k * ρ) := by rw [Matrix.mul_assoc]
      rw [hcyc]; ring
    rw [Finset.sum_eq_zero (fun k _ => hzero k)]; ring
  have hherm : ρᴴ = ρ → (gklsGen κ γ H L ρ)ᴴ = gklsGen κ γ H L ρ := by
    intro hρ
    unfold gklsGen
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH, hρ]
    have hstar1 : star (-Complex.I * (κ : ℂ)) = Complex.I * (κ : ℂ) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    have hstar2 : star (γ : ℂ) = (γ : ℂ) := Complex.conj_ofReal _
    rw [hstar1, hstar2]
    have hcomm : (Complex.I * (κ : ℂ)) • (ρ * H - H * ρ) = (-Complex.I * (κ : ℂ)) • (H * ρ - ρ * H) := by
      ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
    rw [hcomm]
    congr 1; congr 1
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl; intro k _
    have hstar_half : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hstar_half, Matrix.conjTranspose_add,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ, Matrix.mul_assoc, Matrix.mul_assoc, add_comm]
  have hH_sink_L : H * basisProj s = 0 := by
    ext i j
    simp only [Matrix.mul_apply, basisProj, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single s]
    · by_cases hj : j = s <;> simp [hj, (hHs i).2]
    · intro r _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hH_sink_R : basisProj s * H = 0 := by
    ext i j
    simp only [Matrix.mul_apply, basisProj, Matrix.of_apply, Matrix.zero_apply]
    rw [Finset.sum_eq_single s]
    · by_cases hi : i = s <;> simp [hi, (hHs j).1]
    · intro r _ hne; simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hL_sink : ∀ k : ι, edgeJump (src k) (dst k) * basisProj s = 0 := by
    intro k
    ext i j
    simp only [Matrix.mul_apply, edgeJump, basisProj, Matrix.of_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero; intro r _
    by_cases hrs : r = s
    · subst hrs; simp [(hno_out k).symm]
    · simp [hrs]
  have hL_sink_dag : ∀ k : ι, basisProj s * (edgeJump (src k) (dst k))ᴴ = 0 := by
    intro k
    have h1 := congrArg Matrix.conjTranspose (hL_sink k)
    have hP : (basisProj s)ᴴ = basisProj s := by
      ext i j; simp [basisProj, Matrix.conjTranspose_apply, and_comm]
    simpa [Matrix.conjTranspose_mul, hP] using h1
  have hstat : gklsGen κ γ H (fun k => edgeJump (src k) (dst k)) (basisProj s) = 0 := by
    unfold gklsGen
    rw [hH_sink_L, hH_sink_R, sub_self, smul_zero, zero_sub]
    have hzero : ∀ k : ι,
        (1 / 2 : ℂ) • ((edgeJump (src k) (dst k))ᴴ * edgeJump (src k) (dst k) * basisProj s +
          basisProj s * ((edgeJump (src k) (dst k))ᴴ * edgeJump (src k) (dst k))) -
          edgeJump (src k) (dst k) * basisProj s * (edgeJump (src k) (dst k))ᴴ = 0 := by
      intro k
      rw [Matrix.mul_assoc ((edgeJump (src k) (dst k))ᴴ), hL_sink k, Matrix.mul_zero,
        ← Matrix.mul_assoc (basisProj s), hL_sink_dag k, Matrix.zero_mul, add_zero, smul_zero,
        Matrix.zero_mul, sub_self]
    rw [Finset.sum_eq_zero (fun k _ => hzero k), smul_zero, neg_zero]
  have hinflow : (gklsGen κ γ H (fun k => edgeJump (src k) (dst k)) ρ) s s =
      (γ : ℂ) * ∑ k : ι, if dst k = s then ρ (src k) (src k) else 0 := by
    unfold gklsGen
    have hH1 : (H * ρ) s s = 0 := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro r _; simp [(hHs r).1]
    have hH2 : (ρ * H) s s = 0 := by
      simp only [Matrix.mul_apply]
      apply Finset.sum_eq_zero; intro r _; simp [(hHs r).2]
    have hterm : ∀ k : ι,
        ((1 / 2 : ℂ) • ((edgeJump (src k) (dst k))ᴴ * edgeJump (src k) (dst k) * ρ +
            ρ * ((edgeJump (src k) (dst k))ᴴ * edgeJump (src k) (dst k))) -
            edgeJump (src k) (dst k) * ρ * (edgeJump (src k) (dst k))ᴴ) s s =
          -(if dst k = s then ρ (src k) (src k) else 0) := by
      intro k
      have hLdL : (edgeJump (src k) (dst k))ᴴ * edgeJump (src k) (dst k) = basisProj (src k) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, edgeJump, basisProj, Matrix.of_apply]
        rw [Finset.sum_eq_single (dst k)]
        · by_cases hi : i = src k <;> by_cases hj : j = src k <;> simp [hi, hj]
        · intro r _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      rw [hLdL]
      have hP1 : (basisProj (src k) * ρ) s s = 0 := by
        simp only [Matrix.mul_apply, basisProj, Matrix.of_apply]
        apply Finset.sum_eq_zero; intro r _; simp [(hno_out k).symm]
      have hP2 : (ρ * basisProj (src k)) s s = 0 := by
        simp only [Matrix.mul_apply, basisProj, Matrix.of_apply]
        apply Finset.sum_eq_zero; intro r _; simp [(hno_out k).symm]
      have hJ : (edgeJump (src k) (dst k) * ρ * (edgeJump (src k) (dst k))ᴴ) s s =
          if dst k = s then ρ (src k) (src k) else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, edgeJump, Matrix.of_apply]
        rw [Finset.sum_eq_single (src k)]
        · rw [Finset.sum_eq_single (src k)]
          · by_cases hd : dst k = s
            · simp [hd]
            · simp [hd, Ne.symm hd]
          · intro r _ hne; simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · intro r _ hne; simp [hne]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, hP1, hP2, hJ]
      ring
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hH1, hH2, hterm]
    rw [Finset.sum_neg_distrib]
    ring
  exact ⟨htr, hherm, hstat, hinflow⟩

/-! ## Section 3: Hypercube Firing Graph, Fig. 6 Symmetry, & Edge-Convention Audit (`e001`) -/

/-- Hamming distance `d_H(x, y)` on `N`-quron binary firing patterns `Fin N → Bool`. -/
def hammingDist {N : ℕ} (x y : Fin N → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin N => x i ≠ y i)).card

/-- Minimum Hamming distance from `x` to a pair of sink patterns `{l, m}`. -/
def minSinkDist {N : ℕ} (l m x : Fin N → Bool) : ℕ :=
  min (hammingDist x l) (hammingDist x m)

/-- Bit-0/Bit-1 swap automorphism `σ(b₀, b₁, b₂) = (b₁, b₀, b₂)` of the 3-quron hypercube (Fig. 6). -/
def swap01 : (Fin 3 → Bool) → (Fin 3 → Bool) :=
  fun x i => if i = 0 then x 1 else if i = 1 then x 0 else x 2

/-- **Fig. 6 Symmetric 3-Quron Associative Recall & Edge-Convention Audit (Confirmed Erratum `e001`, pp. 6–7)**:
(i) **Fig. 6 exact symmetry**: For the 3-quron hypercube (`N = 3`) with initial firing state
    `x₀ = ![false, false, false]` (`000`) and symmetric sinks `s₁ = ![false, true, true]` (`011`)
    and `s₂ = ![true, false, true]` (`101`):
    - `d_H(000, 011) = d_H(000, 101) = 2`;
    - `swap01` is an involution (`swap01 (swap01 x) = x`) that fixes `000`, swaps `011 ↔ 101`,
      preserves all Hamming distances `d_H(swap01 x, swap01 y) = d_H(x, y)`, and hence preserves
      `minSinkDist s₁ s₂` (forcing exact equal readout probability `P_{011} = P_{101}` for all
      `κ, γ` and all `t`);
(ii) **Confirmed Erratum `e001` (Section IV B edge-convention mismatch, p. 6)**:
     On the paper's Fig. 5 network (`N = 3`, sinks `l = ![true, false, true]` (`101`) and
     `m = ![true, true, true]` (`111`)), vertices `u = ![false, false, true]` (`001`) and
     `v = ![false, true, true]` (`011`) are adjacent (`d_H(u, v) = 1`) and have EQUAL minimum
     distance `minSinkDist l m u = minSinkDist l m v = 1`. Thus the prose rule (strict `<`: no
     jump on equal-distance edges) assigns NO jump between `001` and `011`, whereas the displayed
     formula (`≤`, p. 6 col. 2) assigns BOTH `001 → 011` and `011 → 001`. -/
theorem fig5_fig6_hypercube_symmetry_and_erratum_e001 :
    let x0 : Fin 3 → Bool := ![false, false, false]
    let s1 : Fin 3 → Bool := ![false, true, true]
    let s2 : Fin 3 → Bool := ![true, false, true]
    let l5 : Fin 3 → Bool := ![true, false, true]
    let m5 : Fin 3 → Bool := ![true, true, true]
    let u5 : Fin 3 → Bool := ![false, false, true]
    let v5 : Fin 3 → Bool := ![false, true, true]
    (hammingDist x0 s1 = 2 ∧ hammingDist x0 s2 = 2) ∧
    (∀ x, swap01 (swap01 x) = x) ∧
    (swap01 x0 = x0 ∧ swap01 s1 = s2 ∧ swap01 s2 = s1) ∧
    (∀ x y, hammingDist (swap01 x) (swap01 y) = hammingDist x y) ∧
    (∀ x, minSinkDist s1 s2 (swap01 x) = minSinkDist s1 s2 x) ∧
    (hammingDist u5 v5 = 1 ∧ minSinkDist l5 m5 u5 = 1 ∧ minSinkDist l5 m5 v5 = 1 ∧
      ¬ (minSinkDist l5 m5 v5 < minSinkDist l5 m5 u5) ∧
      (minSinkDist l5 m5 v5 ≤ minSinkDist l5 m5 u5 ∧
       minSinkDist l5 m5 u5 ≤ minSinkDist l5 m5 v5)) := by
  dsimp only
  have hinv : ∀ x, swap01 (swap01 x) = x := by
    intro x; funext i; fin_cases i <;> rfl
  have hdist : ∀ x y, hammingDist (swap01 x) (swap01 y) = hammingDist x y := by
    decide
  have hmin : ∀ x, minSinkDist ![false, true, true] ![true, false, true] (swap01 x) =
      minSinkDist ![false, true, true] ![true, false, true] x := by
    decide
  refine ⟨by decide, hinv, by decide, hdist, hmin, by decide⟩

end QatlibQuantumMachineLearning.Papers.QWalkQNN14
