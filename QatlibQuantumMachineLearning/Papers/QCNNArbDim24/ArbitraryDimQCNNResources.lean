module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Optimizing Quantum Convolutional Neural Network Architectures for Arbitrary Data Dimension (`QCNNArbDim24`):
# Ceiling-Halving & Parity Schedule, Exact Resource Identities across All Four Strategies,
# Table 3 Five-Qubit Reconstruction, Power-of-Two Unused-Ancilla Audit, and Ancilla-Reuse Channel Distinction

Formalization of the mathematical, circuit-resource, and channel-structural results of:
* Changwon Lee, Israel F. Araujo, Dongha Kim, Junghan Lee, Siheon Park, Ju-Young Ryu, and Daniel K. Park,
  "Optimizing Quantum Convolutional Neural Network Architectures for Arbitrary Data Dimension",
  arXiv:2403.19099v1 (2024).

Covers:
* **Sections 3.1–3.2, Tables 1–2 (pp. 5–8)**:
  - For any input width `K ≥ 2` and `m = ⌈log₂ K⌉` (`2^{m-1} < K ≤ 2^m`), layer `i ∈ {0, …, m - 1}`
    (0-indexed, corresponding to the paper's `i + 1 ∈ {1, …, m}`) has width
    `layerWidth K i = ⌈K / 2^i⌉ = (K + 2^i - 1) / 2^i` and odd-parity indicator
    `layerParity K i = layerWidth K i % 2 ∈ {0, 1}`.
  - Exact ceiling-halving recursion: `layerWidth K (i + 1) = (layerWidth K i + layerParity K i) / 2`
    (with `layerWidth K (m - 1) = 2`, always even).
  - Exact binary-complement identity:
    `2 ^ m - K = ∑ i : Fin (m - 1), layerParity K i.1 * 2 ^ i.1`!
    Consequences:
    (a) Layer-wise ancilla count `∑_{i < m - 1} Y_i ≤ 2^m - K` ALWAYS (never exceeds classical data
        padding ancillas), with equality iff `Y_i = 0` for all `i ≥ 1` (`K = 2^m` or `K = 2^m - 1`);
    (b) Power-of-two unused-ancilla boundary: `∑_{i < m - 1} Y_i = 0 ↔ K = 2 ^ m` (clarifying
        Table 2's stated `1` ancilla for single-ancilla padding: when `K = 2^m`, `0` ancillary wires
        are needed; when `K < 2^m`, `1 ≤ ∑_{i < m - 1} Y_i ≤ m - 1`).
  - Exact parameterized gate counts & depth formulas across all four strategies (Classical data
    padding, Skip pooling, Layer-wise qubit padding, Single-ancilla qubit padding) with general
    conv/pool parameter counts `(pConv, pPool)` and repetitions `l : Fin m → ℕ`:
    - `skipDepth - padDepth = ∑_{i < m - 1} Y_i * l_i`;
    - `padParamsOff - skipParamsOff = ∑_{i < m - 1} Y_i * (pConv * l_i + pPool)` (giving
      `∑ Y_i (l_i + 1)` at unit `pConv = pPool = 1`, matching §3.2.1 p. 7 exactly!);
    - Exact ordering `skipParamsOff ≤ padParamsOff ≤ classicalParamsOff` for all `K ≥ 2`.
* **Section 4.1–4.2, Fig. 5 & Table 3 (pp. 8–9)**:
  - Exact reconstruction of every entry of Table 3 at `K = 5, m = 3, l = (1, 1, 1)` under
    Ansatz Set 1 `(pConv = 2, pPool = 2)` and Ansatz Set 2 `(pConv = 15, pPool = 0)`:
    ancillas `(3, 0, 2, 1)`, depths `(8, 10, 8, 8)`, shared params `(12, 45)`, unshared params
    `(40, 26, 34, 34)` and `(195, 135, 165, 165)`.
* **Section 3.2.2 Channel Non-Equivalence Witness (p. 7)**:
  - Layer-wise qubit padding introduces a fresh `|0⟩⟨0|` ancilla at layer 2, whereas single-ancilla
    qubit padding reuses the unreset ancilla from layer 1. Exhibited explicitly via a 2-layer
    `SWAP`-based unitary pair (identical circuit depth and parameter count) where the fresh-ancilla
    output density matrix is `|0⟩⟨0|` (`Z`-expectation `+1`) while the reused-ancilla output
    density matrix is `|1⟩⟨1|` (`Z`-expectation `-1`), proving equal resource counts do not imply
    equal quantum channels.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QCNNArbDim24

open scoped BigOperators Matrix

/-! ## Section 1: Ceiling-Halving & Parity Schedule (Tables 1–2) -/

/-- Layer width `⌈K / 2^i⌉` (0-indexed layer `i`, matching the paper's `(i + 1)`-th layer). -/
def layerWidth (K i : ℕ) : ℕ := (K + 2 ^ i - 1) / 2 ^ i

/-- Odd-parity indicator `Y_i := ⌈K / 2^i⌉ mod 2 ∈ {0, 1}`. -/
def layerParity (K i : ℕ) : ℕ := layerWidth K i % 2

/-- Classical data padding ancillary qubit count `2^m - K`. -/
def classicalAncillas (K m : ℕ) : ℕ := 2 ^ m - K

/-- Layer-wise qubit padding ancillary qubit count `∑_{i < m - 1} Y_i`. -/
def layerwiseAncillas (K m : ℕ) : ℕ := ∑ i : Fin (m - 1), layerParity K i.1

/-- Minimal single-ancilla qubit padding ancillary count (`0` if `K = 2^m`, `1` otherwise). -/
def singleAncillaNeeded (K m : ℕ) : ℕ := min 1 (layerwiseAncillas K m)

/-- Base circuit depth `∑_{i < m} (2 l_i + 1) - l_{m - 1}` shared by Classical, Layer-wise, and
Single-ancilla padding (Tables 1–2). -/
def baseDepth {m : ℕ} (hm : 0 < m) (l : Fin m → ℕ) : ℕ :=
  (∑ i : Fin m, (2 * l i + 1)) - l ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩

/-- Skip-pooling circuit depth `baseDepth + ∑_{i < m - 1} Y_i l_i` (Table 1). -/
def skipDepth {m : ℕ} (hm : 0 < m) (K : ℕ) (l : Fin m → ℕ) : ℕ :=
  baseDepth hm l + ∑ i : Fin (m - 1), layerParity K i.1 * l ⟨i.1, by omega⟩

/-- Shared-parameter total across all four strategies: `∑_{i < m} (pConv * l_i + pPool)`. -/
def sharedParams {m : ℕ} (pConv pPool : ℕ) (l : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, (pConv * l i + pPool)

/-- Unshared-parameter count for Classical data padding (`2^{m - i}` conv gates and `2^{m - 1 - i}`
pool gates in layer `i < m - 1`, plus final 2-qubit layer `l_{m - 1}` conv and `1` pool). -/
def classicalParamsOff {m : ℕ} (hm : 0 < m) (pConv pPool : ℕ) (l : Fin m → ℕ) : ℕ :=
  (∑ i : Fin (m - 1), (2 ^ (m - i.1) * l ⟨i.1, by omega⟩ * pConv + 2 ^ (m - 1 - i.1) * pPool)) +
    (l ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ * pConv + pPool)

/-- Unshared-parameter count for Skip pooling (`w_i` conv gates and `(w_i - Y_i) / 2` pool gates in
layer `i < m - 1`, plus final 2-qubit layer). -/
def skipParamsOff {m : ℕ} (hm : 0 < m) (K pConv pPool : ℕ) (l : Fin m → ℕ) : ℕ :=
  (∑ i : Fin (m - 1),
    (layerWidth K i.1 * l ⟨i.1, by omega⟩ * pConv +
      ((layerWidth K i.1 - layerParity K i.1) / 2) * pPool)) +
    (l ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ * pConv + pPool)

/-- Unshared-parameter count for Layer-wise & Single-ancilla qubit padding (`w_i + Y_i` conv gates
and `(w_i + Y_i) / 2` pool gates in layer `i < m - 1`, plus final 2-qubit layer). -/
def qubitPadParamsOff {m : ℕ} (hm : 0 < m) (K pConv pPool : ℕ) (l : Fin m → ℕ) : ℕ :=
  (∑ i : Fin (m - 1),
    ((layerWidth K i.1 + layerParity K i.1) * l ⟨i.1, by omega⟩ * pConv +
      ((layerWidth K i.1 + layerParity K i.1) / 2) * pPool)) +
    (l ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ * pConv + pPool)

private lemma layerWidth_eq_pred_div (K i : ℕ) (hK : 1 ≤ K) :
    layerWidth K i = (K - 1) / 2 ^ i + 1 := by
  unfold layerWidth
  have hpow : 0 < 2 ^ i := Nat.two_pow_pos i
  have hrew : K + 2 ^ i - 1 = (K - 1) + 2 ^ i := by omega
  rw [hrew, Nat.add_div_right _ hpow]

private lemma layerParity_eq_complement_bit (K i : ℕ) (hK : 1 ≤ K) :
    layerParity K i = 1 - ((K - 1) / 2 ^ i) % 2 := by
  unfold layerParity
  rw [layerWidth_eq_pred_div K i hK]
  omega

private lemma sum_complement_bits :
    ∀ (k x : ℕ), x < 2 ^ k →
      ∑ i : Fin k, (1 - (x / 2 ^ i.1) % 2) * 2 ^ i.1 = 2 ^ k - 1 - x := by
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [pow_zero] at hx ⊢
    simp [show x = 0 by omega]
  | succ k ih =>
    intro x hx
    have hdiv : x / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.div_one, mul_one, Fin.val_succ]
    have hshift :
        ∑ i : Fin k, (1 - (x / 2 ^ (i.1 + 1)) % 2) * 2 ^ (i.1 + 1) =
          2 * ∑ i : Fin k, (1 - ((x / 2) / 2 ^ i.1) % 2) * 2 ^ i.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hshift, ih (x / 2) hdiv]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- **Theorem 1 (Ceiling-Halving Recursion, Binary-Complement Ancilla Identity, & Unused-Ancilla
Boundary, §§3.1–3.2 & Tables 1–2)**:
For every input width `K ≥ 2` and `m ≥ 1` with `2 ^ (m - 1) < K ≤ 2 ^ m`:
(i) Exact ceiling-halving recursion: `layerWidth K (i + 1) = (layerWidth K i + layerParity K i) / 2`,
    and the final layer width is always `layerWidth K (m - 1) = 2` (even);
(ii) Exact binary-complement identity:
     `2 ^ m - K = ∑ i : Fin (m - 1), layerParity K i.1 * 2 ^ i.1`;
(iii) Layer-wise ancilla count never exceeds classical data padding:
      `layerwiseAncillas K m ≤ classicalAncillas K m` and `layerwiseAncillas K m ≤ m - 1`;
(iv) **Unused-ancilla characterization**: `layerwiseAncillas K m = 0 ↔ K = 2 ^ m`, so when
     `K = 2 ^ m` zero ancillas are needed (`singleAncillaNeeded K m = 0`), whereas whenever
     `K < 2 ^ m` at least one layer is odd (`singleAncillaNeeded K m = 1 ≤ layerwiseAncillas K m`). -/
theorem ceiling_halving_and_binary_ancilla_identities
    (K m : ℕ) (hm : 1 ≤ m) (hlo : 2 ^ (m - 1) < K) (hhi : K ≤ 2 ^ m) :
    (∀ i : ℕ, layerWidth K (i + 1) = (layerWidth K i + layerParity K i) / 2) ∧
    layerWidth K (m - 1) = 2 ∧
    classicalAncillas K m = ∑ i : Fin (m - 1), layerParity K i.1 * 2 ^ i.1 ∧
    layerwiseAncillas K m ≤ classicalAncillas K m ∧
    layerwiseAncillas K m ≤ m - 1 ∧
    (layerwiseAncillas K m = 0 ↔ K = 2 ^ m) ∧
    (K = 2 ^ m → singleAncillaNeeded K m = 0) ∧
    (K < 2 ^ m → singleAncillaNeeded K m = 1 ∧ 1 ≤ layerwiseAncillas K m) := by
  have hK1 : 1 ≤ K := by
    have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega
  have hrec : ∀ i : ℕ, layerWidth K (i + 1) = (layerWidth K i + layerParity K i) / 2 := by
    intro i
    unfold layerParity
    rw [layerWidth_eq_pred_div K (i + 1) hK1, layerWidth_eq_pred_div K i hK1,
      pow_succ, ← Nat.div_div_eq_div_mul]
    set q := (K - 1) / 2 ^ i
    omega
  have hlast : layerWidth K (m - 1) = 2 := by
    rw [layerWidth_eq_pred_div K (m - 1) hK1]
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hq : (K - 1) / 2 ^ (m - 1) = 1 := by
      have hpos : 0 < 2 ^ (m - 1) := Nat.two_pow_pos (m - 1)
      have hle1 : 2 ^ (m - 1) ≤ K - 1 := by omega
      have hlt2 : K - 1 < 2 * 2 ^ (m - 1) := by omega
      have hge := Nat.div_le_div_right hle1 (c := 2 ^ (m - 1))
      rw [Nat.div_self hpos] at hge
      have hlt := Nat.div_lt_of_lt_mul (by linarith : K - 1 < 2 ^ (m - 1) * 2)
      omega
    omega
  have hbin : classicalAncillas K m = ∑ i : Fin (m - 1), layerParity K i.1 * 2 ^ i.1 := by
    unfold classicalAncillas
    have hsum := sum_complement_bits m (K - 1) (by omega)
    have htop : (K - 1) / 2 ^ (m - 1) = 1 := by
      have h := hlast
      rw [layerWidth_eq_pred_div K (m - 1) hK1] at h
      omega
    have hcast :
        ∑ i : Fin m, (1 - ((K - 1) / 2 ^ i.1) % 2) * 2 ^ i.1 =
          (∑ i : Fin (m - 1), (1 - ((K - 1) / 2 ^ i.1) % 2) * 2 ^ i.1) +
            (1 - ((K - 1) / 2 ^ (m - 1)) % 2) * 2 ^ (m - 1) := by
      generalize hk : m - 1 = k
      have hm_eq : m = k + 1 := by omega
      subst hm_eq
      rw [Fin.sum_univ_castSucc]
      simp
    rw [htop] at hcast
    simp only [Nat.one_mod, Nat.sub_self, zero_mul, add_zero] at hcast
    rw [hcast] at hsum
    have hcongr :
        ∑ i : Fin (m - 1), layerParity K i.1 * 2 ^ i.1 =
          ∑ i : Fin (m - 1), (1 - ((K - 1) / 2 ^ i.1) % 2) * 2 ^ i.1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [layerParity_eq_complement_bit K i.1 hK1]
    rw [hcongr, hsum]
    omega
  have hle_class : layerwiseAncillas K m ≤ classicalAncillas K m := by
    rw [hbin]
    unfold layerwiseAncillas
    refine Finset.sum_le_sum fun i _ => ?_
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos i.1)
  have hle_m : layerwiseAncillas K m ≤ m - 1 := by
    unfold layerwiseAncillas
    calc
      ∑ i : Fin (m - 1), layerParity K i.1 ≤ ∑ _i : Fin (m - 1), 1 :=
        Finset.sum_le_sum fun i _ => by unfold layerParity; omega
      _ = m - 1 := by simp
  have hzero_iff : layerwiseAncillas K m = 0 ↔ K = 2 ^ m := by
    constructor
    · intro h0
      unfold layerwiseAncillas at h0
      have hall : ∀ i : Fin (m - 1), layerParity K i.1 = 0 := by
        intro i
        have := Finset.sum_eq_zero_iff.mp h0 i (Finset.mem_univ i)
        exact this
      have hcl0 : classicalAncillas K m = 0 := by
        rw [hbin]
        exact Finset.sum_eq_zero fun i _ => by rw [hall i, zero_mul]
      unfold classicalAncillas at hcl0
      omega
    · intro hpow
      have hcl0 : classicalAncillas K m = 0 := by unfold classicalAncillas; omega
      omega
  refine ⟨hrec, hlast, hbin, hle_class, hle_m, hzero_iff, ?_, ?_⟩
  · intro hpow
    unfold singleAncillaNeeded
    rw [hzero_iff.mpr hpow]
    simp
  · intro hlt
    have hne : layerwiseAncillas K m ≠ 0 := fun h0 => hlt.ne (hzero_iff.mp h0)
    have hge1 : 1 ≤ layerwiseAncillas K m := Nat.one_le_iff_ne_zero.mpr hne
    exact ⟨Nat.min_eq_left hge1, hge1⟩

/-! ## Section 2: General Resource Ordering & Exact Table 3 Reconstruction (Tables 1–3) -/

/-- **Theorem 2 (Exact Strategy Comparisons & Table 3 Five-Qubit Reconstruction, §§3.1–3.2, Tables 1–3)**:
(i) For every `K ≥ 2`, `m ≥ 1` (`2^{m-1} < K ≤ 2^m`), `(pConv, pPool)`, and `l : Fin m → ℕ`:
    - `qubitPadParamsOff hm K pConv pPool l = skipParamsOff hm K pConv pPool l + ∑ i : Fin (m - 1), layerParity K i.1 * (pConv * l i + pPool)`
      (exact §3.2.1 p. 7 identity);
    - `skipParamsOff hm K pConv pPool l ≤ qubitPadParamsOff hm K pConv pPool l`;
    - `qubitPadParamsOff hm K pConv pPool l ≤ classicalParamsOff hm pConv pPool l`;
(ii) Exact Table 3 reconstruction at `K = 5, m = 3, l = (1, 1, 1)` under Ansatz Set 1 `(2, 2)` and
     Ansatz Set 2 `(15, 0)`:
     - Ancillas: Classical `3`, Skip `0`, Layer-wise `2`, Single-ancilla `1`;
     - Depths: Classical/Layer-wise/Single-ancilla `8`, Skip `10`;
     - Parameter-sharing ON: Ansatz Set 1 `12`, Ansatz Set 2 `45`;
     - Parameter-sharing OFF: Ansatz Set 1 `(40, 26, 34, 34)`, Ansatz Set 2 `(195, 135, 165, 165)`. -/
theorem resource_comparisons_and_table3_reconstruction :
    (∀ (K m pConv pPool : ℕ) (hm : 0 < m) (_hlo : 2 ^ (m - 1) < K) (_hhi : K ≤ 2 ^ m)
      (l : Fin m → ℕ),
      qubitPadParamsOff hm K pConv pPool l =
        skipParamsOff hm K pConv pPool l +
          ∑ i : Fin (m - 1), layerParity K i.1 * (pConv * l ⟨i.1, by omega⟩ + pPool) ∧
      skipParamsOff hm K pConv pPool l ≤ qubitPadParamsOff hm K pConv pPool l ∧
      qubitPadParamsOff hm K pConv pPool l ≤ classicalParamsOff hm pConv pPool l) ∧
    (let l5 : Fin 3 → ℕ := fun _ => 1
     let hm3 : 0 < 3 := by omega
     classicalAncillas 5 3 = 3 ∧ layerwiseAncillas 5 3 = 2 ∧ singleAncillaNeeded 5 3 = 1 ∧
     baseDepth hm3 l5 = 8 ∧ skipDepth hm3 5 l5 = 10 ∧
     sharedParams 2 2 l5 = 12 ∧ sharedParams 15 0 l5 = 45 ∧
     classicalParamsOff hm3 2 2 l5 = 40 ∧ skipParamsOff hm3 5 2 2 l5 = 26 ∧
     qubitPadParamsOff hm3 5 2 2 l5 = 34 ∧
     classicalParamsOff hm3 15 0 l5 = 195 ∧ skipParamsOff hm3 5 15 0 l5 = 135 ∧
     qubitPadParamsOff hm3 5 15 0 l5 = 165) := by
  refine ⟨?_, ?_⟩
  · intro K m pConv pPool hm hlo hhi l
    have hdiff :
        qubitPadParamsOff hm K pConv pPool l =
          skipParamsOff hm K pConv pPool l +
            ∑ i : Fin (m - 1), layerParity K i.1 * (pConv * l ⟨i.1, by omega⟩ + pPool) := by
      unfold qubitPadParamsOff skipParamsOff
      have hsum :
          ∑ i : Fin (m - 1),
              ((layerWidth K i.1 + layerParity K i.1) * l ⟨i.1, by omega⟩ * pConv +
                ((layerWidth K i.1 + layerParity K i.1) / 2) * pPool) =
            (∑ i : Fin (m - 1),
              (layerWidth K i.1 * l ⟨i.1, by omega⟩ * pConv +
                ((layerWidth K i.1 - layerParity K i.1) / 2) * pPool)) +
            ∑ i : Fin (m - 1), layerParity K i.1 * (pConv * l ⟨i.1, by omega⟩ + pPool) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hpar : (layerWidth K i.1 + layerParity K i.1) / 2 =
            (layerWidth K i.1 - layerParity K i.1) / 2 + layerParity K i.1 := by
          unfold layerParity
          omega
        rw [hpar]
        ring
      rw [hsum]
      omega
    have hle1 : skipParamsOff hm K pConv pPool l ≤ qubitPadParamsOff hm K pConv pPool l := by
      rw [hdiff]
      exact Nat.le_add_right _ _
    have hle2 : qubitPadParamsOff hm K pConv pPool l ≤ classicalParamsOff hm pConv pPool l := by
      unfold qubitPadParamsOff classicalParamsOff
      have hK1 : 1 ≤ K := by
        have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
        omega
      refine Nat.add_le_add_right (Finset.sum_le_sum fun i _ => ?_) _
      have hwle : layerWidth K i.1 + layerParity K i.1 ≤ 2 ^ (m - i.1) := by
        rw [layerWidth_eq_pred_div K i.1 hK1]
        have hpow : 2 ^ m = 2 ^ i.1 * 2 ^ (m - i.1) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hlt : (K - 1) / 2 ^ i.1 < 2 ^ (m - i.1) :=
          Nat.div_lt_of_lt_mul (by omega : K - 1 < 2 ^ i.1 * 2 ^ (m - i.1))
        have heven : 2 ∣ 2 ^ (m - i.1) := by
          have : m - i.1 = (m - 1 - i.1) + 1 := by omega
          rw [this, pow_succ']
          exact dvd_mul_right 2 _
        rcases heven with ⟨q, hq⟩
        have hpar_eq : layerParity K i.1 = ((K - 1) / 2 ^ i.1 + 1) % 2 := by
          unfold layerParity
          rw [layerWidth_eq_pred_div K i.1 hK1]
        rw [hpar_eq]
        omega
      have hhalf : (layerWidth K i.1 + layerParity K i.1) / 2 ≤ 2 ^ (m - 1 - i.1) := by
        have hpow2 : 2 ^ (m - i.1) = 2 * 2 ^ (m - 1 - i.1) := by
          rw [show m - i.1 = (m - 1 - i.1) + 1 by omega, pow_succ']
        omega
      exact Nat.add_le_add
        (Nat.mul_le_mul_right pConv (Nat.mul_le_mul_right _ hwle))
        (Nat.mul_le_mul_right pPool hhalf)
    exact ⟨hdiff, hle1, hle2⟩
  · dsimp only
    unfold classicalAncillas layerwiseAncillas singleAncillaNeeded baseDepth skipDepth
      sharedParams classicalParamsOff skipParamsOff qubitPadParamsOff layerParity layerWidth
    decide

/-! ## Section 3: Channel Non-Equivalence of Fresh vs. Reused Ancilla (§3.2.2) -/

/-- Two-qubit `SWAP` matrix on `Fin 2 × Fin 2` (unitary & Hermitian). -/
def swap2Q : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Partial trace over the ancilla (second register) of a `Fin 2 × Fin 2` density matrix. -/
def traceAncilla (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => ∑ q : Fin 2, ρ (a, q) (b, q)

/-- Partial trace over the data (first register) of a `Fin 2 × Fin 2` density matrix, yielding the
retained ancilla state passed to the next odd layer in single-ancilla qubit padding (§3.2.2). -/
def traceData (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => ∑ d : Fin 2, ρ (d, a) (d, b)

/-- Product density matrix `ρ_data ⊗ ρ_anc` on `Fin 2 × Fin 2`. -/
def prodRho (ρD ρA : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.of fun p q => ρD p.1 q.1 * ρA p.2 q.2

/-- **Theorem 3 (Section 3.2.2 Channel Non-Equivalence Witness)**:
Consider two identical `SWAP` layers acting on `(data, ancilla)` initialized at `|1⟩⟨1| ⊗ |0⟩⟨0|`:
- After layer 1 (`SWAP`), the retained ancilla state is `traceData ρ₁ = |1⟩⟨1|` (NOT `|0⟩⟨0|`).
- In **layer-wise qubit padding** (introducing a fresh `|0⟩⟨0|` ancilla at layer 2), the layer-2
  output data state is `|0⟩⟨0|` (`Z`-expectation `+1`).
- In **single-ancilla qubit padding** (reusing the unreset ancilla `traceData ρ₁ = |1⟩⟨1|` with the
  exact same layer-2 unitary, circuit depth, and parameter count), the layer-2 output data state is
  `|1⟩⟨1|` (`Z`-expectation `-1`), strictly different from `|0⟩⟨0|`.
Thus identical resource counts between layer-wise and single-ancilla qubit padding do NOT imply
identical quantum channels. -/
theorem ancilla_reuse_channel_nonequivalence :
    let ket0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let ket1 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let sigmaZ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let ρ1 := swap2Q * prodRho ket1 ket0 * swap2Qᵀ
    let data1 := traceAncilla ρ1
    let anc1 := traceData ρ1
    let outFresh := traceAncilla (swap2Q * prodRho data1 ket0 * swap2Qᵀ)
    let outReused := traceAncilla (swap2Q * prodRho data1 anc1 * swap2Qᵀ)
    swap2Qᵀ * swap2Q = 1 ∧
    data1 = ket0 ∧ anc1 = ket1 ∧
    outFresh = ket0 ∧ outReused = ket1 ∧
    outFresh ≠ outReused ∧
    Matrix.trace (sigmaZ * outFresh) = 1 ∧ Matrix.trace (sigmaZ * outReused) = -1 := by
  dsimp only
  have hunit : swap2Qᵀ * swap2Q = 1 := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [swap2Q, Matrix.mul_apply, Fintype.sum_prod_type]
  have hd1 : traceAncilla (swap2Q * prodRho !![0, 0; 0, 1] !![1, 0; 0, 0] * swap2Qᵀ) =
      !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceAncilla, swap2Q, prodRho, Matrix.mul_apply, Fintype.sum_prod_type]
  have ha1 : traceData (swap2Q * prodRho !![0, 0; 0, 1] !![1, 0; 0, 0] * swap2Qᵀ) =
      !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceData, swap2Q, prodRho, Matrix.mul_apply, Fintype.sum_prod_type]
  have hfresh :
      traceAncilla (swap2Q * prodRho !![1, 0; 0, 0] !![1, 0; 0, 0] * swap2Qᵀ) = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceAncilla, swap2Q, prodRho, Matrix.mul_apply, Fintype.sum_prod_type]
  have hreuse :
      traceAncilla (swap2Q * prodRho !![1, 0; 0, 0] !![0, 0; 0, 1] * swap2Qᵀ) = !![0, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [traceAncilla, swap2Q, prodRho, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hd1, ha1, hfresh, hreuse]
  refine ⟨hunit, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) heq
    norm_num at h00
  · simp [Matrix.trace]
  · simp [Matrix.trace]

end QatlibQuantumMachineLearning.Papers.QCNNArbDim24
