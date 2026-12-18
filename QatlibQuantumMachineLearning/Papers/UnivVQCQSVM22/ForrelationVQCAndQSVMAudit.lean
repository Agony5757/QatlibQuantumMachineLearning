/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Universal Expressiveness of VQC and QSVM via `k`-Forrelation (`UnivVQCQSVM22`)

Formalization and source-level mathematical audit of:
Jonas Jäger and Roman V. Krems,
*Universal expressiveness of variational quantum classifiers and quantum kernels for support vector
machines*, `arXiv:2207.05865v2` (Feb 2023).

## Contents

1. **Forrelation Circuit Amplitude, Odd-`k` Even-Width Gadget, Training Samples & Resource Counts (`c001` + `e003`)**:
   - Real orthogonal `n`-qubit Hadamard `H^{⊗n}` and `k`-Forrelation circuit
     `U_F = H^{⊗n} U_{f_k} H^{⊗n} ... U_{f_1} H^{⊗n}` (Eq. (2), p. 2), proving the exact amplitude
     identity `⟨0^n | U_F | 0^n⟩ = Φ_{f_1, ..., f_k}` (Eq. (1) & Eq. (27)) for arbitrary `k ≥ 1`.
   - Exact 2-qubit Eq. (28) gadget `H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} = SWAP H^{⊗2}` and its
     general even-width `n = 2 m` pairwise extension adding `4 m - 1` functions (`3 m` `CZ` gates +
     `m - 1` constants) that converts even `k` to odd `k + 4 m - 1` while preserving `Φ` exactly.
   - Explicit valid positive (`posSample n`, `U_F |0^n⟩ = |0^n⟩`, `|Φ|² = 1`) and negative
     (`negSample n j`, cancelling cubic pair + final linear flip `Z_j`, `U_F |0^n⟩ = |e_j⟩`,
     `|Φ|² = 0`) `k = 5` training instances for `n ≥ 3`, plus multi-hot input size `k n` and
     fixed-ansatz Eq. (18) gate count `k (C(n,1) + C(n,2) + C(n,3)) ≤ k n³`:
     `forrelation_amplitude_even_gadget_samples_and_gates`.
   - Confirmed counterexample `erratum_e003_odd_n_ancilla_gadget_scales_forrelation_by_inv_sqrt2`
     refuting p. 7 Theorem 1's odd-`n` ancilla claim: pairing qubit `n` with an ancilla in `|0⟩`
     under Eq. (28) leaves the ancilla in `|+⟩` (NOT `|0⟩`) and scales `Φ` by `1 / √2` (halving
     `|Φ|²` and dropping `3/5` to `3/(5√2) < 3/5`).

2. **VQC Strict Separation Threshold & Two-Sample QSVM Dual Optimum (`c002` + `e001`)**:
   - Proves the exact strict VQC separation equivalence
     `(9/25 > (1 - b)/2 ∧ 1/10000 < (1 - b)/2) ↔ (7/25 < b ∧ b < 4999/5000)` (with `(7/25, 4999/5000)
     ⊆ [-1, 1]`) and exact two-sample orthogonal QSVM dual optimum `α₁ = α₂ = min 1 C` for Eqs.
     (10)–(13): `vqc_strict_separation_and_two_sample_qsvm_dual_optimum`.
   - Confirmed counterexample `erratum_e001_p3_eq7_minus_seven_twentyfifths_false` refuting p. 3
     Eq. (7)'s printed lower bound `b > -7/25` (at `b = 0 > -7/25`, `(1 - b)/2 = 1/2 > 9/25`).

3. **Failure of Two-Example Fixed-Axis QSVM Proof vs. Repaired Existential QSVM (`c003` + `e002`)**:
   - Confirmed counterexample `erratum_e002_eq17_two_example_qsvm_fixed_axis_false` proving on
     `n ≥ 3, k = 5` with `x^- = negSample n 0` (`|z⟩ = |e_0⟩`) and negative test `s_- = negSample n 1`
     (`|e_1⟩`) that `|⟨0^n | e_1⟩|² = 0 ≤ 1/10000` yet `|⟨e_0 | e_1⟩|² = 0 < 9999/10000` (directly
     refuting p. 4 Eq. (17)'s claim for any `z ≠ 0^n`), misclassifying `s_-` as `+1` for every
     `b ∈ (7 α / 25, 4999 α / 5000)`, and proving that NO `(α, b)` with `α ≥ 0` can simultaneously
     separate a boundary positive state `(9/25, 16/25)` from `s_-` `(0, 0)`.
   - Repaired existential separation `repaired_existential_qsvm_forrelation_separation` proving both
     (a) exact two-example QSVM separation via the 1-qubit projected binary-outcome kernel
     `k'(x, y) = p_0(x) p_0(y) + (1 - p_0(x))(1 - p_0(y))` (and `n = 1` where `2^n - 1 = 1`), and
     (b) exact `2^n`-example dual separation for the unmodified `n`-qubit Forrelation fidelity
     kernel spanning all `2^n - 1` nonzero basis states.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.UnivVQCQSVM22

open scoped BigOperators

/-! ## Section 1: Forrelation Circuit, Amplitude Identity, Odd-`k` Gadget & Samples (`c001`, `e003`) -/

/-- `n`-qubit computational basis bitstrings `{0, 1}^n`. -/
abbrev Bitstr (n : ℕ) := Fin n → Fin 2

/-- All-zeros bitstring `0^n`. -/
def zeroBitstr {n : ℕ} : Bitstr n := fun _ => 0

/-- Single-bit-flip basis state `e_j` with `1` in position `j` and `0` elsewhere. -/
def singleBit {n : ℕ} (j : Fin n) : Bitstr n := fun i => if i = j then 1 else 0

/-- Binary inner product `x · y = ∑_i x_i y_i` (in `ℕ`). -/
def bitDot {n : ℕ} (x y : Bitstr n) : ℕ :=
  ∑ i : Fin n, (x i).1 * (y i).1

/-- Sign factor `(-1)^m : ℝ`. -/
def signPow (m : ℕ) : ℝ := (-1 : ℝ) ^ m

/-- `n`-qubit real Hadamard matrix `H^{⊗n}_{x,y} = 2^{-n/2} (-1)^{x · y}`. -/
noncomputable def hadamardMat (n : ℕ) : Matrix (Bitstr n) (Bitstr n) ℝ :=
  fun x y => (1 / Real.sqrt ((2 : ℝ) ^ n)) * signPow (bitDot x y)

/-- Diagonal phase oracle `U_f = diag(f)` for a Boolean function `f : {0,1}^n → {-1, +1}`. -/
def phaseOracle {n : ℕ} (f : Bitstr n → ℝ) : Matrix (Bitstr n) (Bitstr n) ℝ :=
  Matrix.diagonal f

/-- `k`-Forrelation quantum circuit Eq. (2): `U_F = H^{⊗n} U_{f_k} H^{⊗n} ... U_{f_1} H^{⊗n}`. -/
noncomputable def forrelUnitary (n : ℕ) : List (Bitstr n → ℝ) → Matrix (Bitstr n) (Bitstr n) ℝ
  | [] => hadamardMat n
  | f :: fs => forrelUnitary n fs * phaseOracle f * hadamardMat n

/-- Exact Eq. (1) / Eq. (27) `k`-Forrelation quantity `Φ_{f_1,...,f_k}` for `k ≥ 1`. -/
noncomputable def forrelPhi {n k : ℕ} (f : Fin k → Bitstr n → ℝ) : ℝ :=
  (1 / Real.sqrt ((2 : ℝ) ^ n) ^ (k + 1)) *
    ∑ xs : Fin k → Bitstr n,
      (∏ i : Fin k, f i (xs i)) *
      (∏ i : Fin (k - 1), signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)))

/-- Constant `+1` Boolean function `f(x) = 1`. -/
def constOne {n : ℕ} : Bitstr n → ℝ := fun _ => 1

/-- Linear single-bit phase function `f(x) = (-1)^{x_j}` (implements `Z_j`). -/
def linearZ {n : ℕ} (j : Fin n) : Bitstr n → ℝ :=
  fun x => if x j = 1 then -1 else 1

/-- Quadratic 2-bit phase function `f(x) = (-1)^{x_i x_j}` (implements `CZ_{i,j}`). -/
def quadCZ {n : ℕ} (i j : Fin n) : Bitstr n → ℝ :=
  fun x => if x i = 1 ∧ x j = 1 then -1 else 1

/-- Cubic 3-bit phase function `f(x) = (-1)^{x_i x_j x_l}` (implements `CCZ_{i,j,l}`). -/
def cubicCCZ {n : ℕ} (i j l : Fin n) : Bitstr n → ℝ :=
  fun x => if x i = 1 ∧ x j = 1 ∧ x l = 1 then -1 else 1

/-- Valid `k = 5` positive sample for `n ≥ 3` (Eq. (3), p. 3: cancelling cubic pair `f₁ = f₃`). -/
def posSample (n : ℕ) (hn : 3 ≤ n) : List (Bitstr n → ℝ) :=
  let c := cubicCCZ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  [c, constOne, c, constOne, constOne]

/-- Valid `k = 5` negative sample for `n ≥ 3` flipping qubit `j` (cancelling cubic pair `f₁ = f₃`
satisfying the 3-bit PromiseBQP-completeness condition, followed by linear phase flip `f₅ = Z_j`). -/
def negSample (n : ℕ) (hn : 3 ≤ n) (j : Fin n) : List (Bitstr n → ℝ) :=
  let c := cubicCCZ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  [c, constOne, c, constOne, linearZ j]

/-- Pairwise bitstring swap permutation on `2 m` qubits swapping `(2p, 2p + 1)` for each `p < m`. -/
def pairSwapBits {m : ℕ} (x : Bitstr (2 * m)) : Bitstr (2 * m) :=
  fun i => if h : i.1 % 2 = 0 then x ⟨i.1 + 1, by omega⟩ else x ⟨i.1 - 1, by omega⟩

/-- Permutation matrix `SWAP_{pairs}` implementing `pairSwapBits` on `2 m` qubits. -/
def pairSwapMat (m : ℕ) : Matrix (Bitstr (2 * m)) (Bitstr (2 * m)) ℝ :=
  fun x y => if x = pairSwapBits y then 1 else 0

/-- 2-qubit swap matrix `SWAP` on `Bitstr 2`. -/
def swapMat2 : Matrix (Bitstr 2) (Bitstr 2) ℝ :=
  fun x y => if x 0 = y 1 ∧ x 1 = y 0 then 1 else 0

/-- Even-width (`n = 2 m`) odd-`k` padding list of `4 m - 1` Boolean functions (`m ≥ 1`):
`m` blocks of three `quadCZ (2p) (2p+1)` separated by `m - 1` `constOne` functions (p. 7). -/
def evenWidthPadding : (m : ℕ) → List (Bitstr (2 * m) → ℝ)
  | 0 => []
  | 1 =>
    let cz : Bitstr (2 * 1) → ℝ := quadCZ ⟨0, by omega⟩ ⟨1, by omega⟩
    [cz, cz, cz]
  | m + 2 =>
    let emb : (Bitstr (2 * (m + 1)) → ℝ) → (Bitstr (2 * (m + 2)) → ℝ) :=
      fun f x => f (fun i => x ⟨i.1, by omega⟩)
    let czLast : Bitstr (2 * (m + 2)) → ℝ :=
      quadCZ ⟨2 * (m + 1), by omega⟩ ⟨2 * (m + 1) + 1, by omega⟩
    (evenWidthPadding (m + 1)).map emb ++ [constOne, czLast, czLast, czLast]

/-- Multi-hot encoding input dimensionality `k · n` (p. 2). -/
def multiHotDim (k n : ℕ) : ℕ := k * n

/-- Fixed-ansatz Eq. (18) gate count across `k` layers: `k · (C(n,1) + C(n,2) + C(n,3))` (p. 5). -/
def fixedAnsatzGates (k n : ℕ) : ℕ :=
  k * (Nat.choose n 1 + Nat.choose n 2 + Nat.choose n 3)

/-- Fidelity quantum kernel `k(x, y) = (⟨0^n | U_{F(x)}^T U_{F(y)} | 0^n⟩)²` (Eq. (9), p. 4). -/
noncomputable def forrelKernel (n : ℕ) (fs gs : List (Bitstr n → ℝ)) : ℝ :=
  (∑ x : Bitstr n, (forrelUnitary n fs) x zeroBitstr * (forrelUnitary n gs) x zeroBitstr) ^ 2

private lemma signPow_add (a b : ℕ) : signPow (a + b) = signPow a * signPow b := by
  unfold signPow; exact pow_add (-1 : ℝ) a b

private lemma signPow_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    signPow (∑ i ∈ s, g i) = ∏ i ∈ s, signPow (g i) := by
  unfold signPow
  rw [Finset.prod_pow_eq_pow_sum]

private lemma bitDot_zero_left {n : ℕ} (y : Bitstr n) : bitDot zeroBitstr y = 0 := by
  simp [bitDot, zeroBitstr]

private lemma bitDot_zero_right {n : ℕ} (x : Bitstr n) : bitDot x zeroBitstr = 0 := by
  simp [bitDot, zeroBitstr]

private lemma sum_signPow_bitDot_mul (n : ℕ) (x y : Bitstr n) :
    (∑ z : Bitstr n, signPow (bitDot x z) * signPow (bitDot z y)) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  have hterm : ∀ z : Bitstr n,
      signPow (bitDot x z) * signPow (bitDot z y) =
        ∏ i : Fin n, signPow (((x i).1 + (y i).1) * (z i).1) := by
    intro z
    rw [← signPow_add, ← signPow_sum]
    unfold bitDot
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  calc (∑ z : Bitstr n, signPow (bitDot x z) * signPow (bitDot z y))
      = ∑ z : Bitstr n, ∏ i : Fin n, signPow (((x i).1 + (y i).1) * (z i).1) :=
        Finset.sum_congr rfl fun z _ => hterm z
    _ = ∏ i : Fin n, ∑ b : Fin 2, signPow (((x i).1 + (y i).1) * b.1) :=
        (Fintype.prod_sum (fun i (b : Fin 2) => signPow (((x i).1 + (y i).1) * b.1))).symm
    _ = ∏ i : Fin n, (if x i = y i then (2 : ℝ) else 0) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [Fin.sum_univ_two]
        generalize x i = a
        generalize y i = b
        fin_cases a <;> fin_cases b <;> simp [signPow] <;> norm_num
    _ = if x = y then (2 : ℝ) ^ n else 0 := by
        split_ifs with hxy
        · subst hxy
          simp
        · have hex : ∃ i : Fin n, x i ≠ y i := by
            by_contra hall
            push Not at hall
            exact hxy (funext hall)
          rcases hex with ⟨i, hi⟩
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma hadamardMat_mul_self (n : ℕ) : hadamardMat n * hadamardMat n = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  unfold hadamardMat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfac : ∑ z : Bitstr n,
      (1 / Real.sqrt ((2 : ℝ) ^ n) * signPow (bitDot x z)) *
      (1 / Real.sqrt ((2 : ℝ) ^ n) * signPow (bitDot z y)) =
      (1 / (2 : ℝ) ^ n) * ∑ z : Bitstr n, signPow (bitDot x z) * signPow (bitDot z y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
      Real.mul_self_sqrt (le_of_lt hpos)
    calc (1 / Real.sqrt ((2 : ℝ) ^ n) * signPow (bitDot x z)) *
          (1 / Real.sqrt ((2 : ℝ) ^ n) * signPow (bitDot z y))
        = (1 / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n))) *
            (signPow (bitDot x z) * signPow (bitDot z y)) := by ring
      _ = 1 / (2 : ℝ) ^ n * (signPow (bitDot x z) * signPow (bitDot z y)) := by rw [hsq]
  rw [hfac, sum_signPow_bitDot_mul]
  split_ifs with hxy
  · field_simp [ne_of_gt hpos]
  · ring

private lemma phaseOracle_constOne (n : ℕ) : phaseOracle (constOne (n := n)) = 1 := by
  ext x y
  unfold phaseOracle constOne
  simp [Matrix.diagonal, Matrix.one_apply]

private lemma phaseOracle_mul_self {n : ℕ} (f : Bitstr n → ℝ) (hf : ∀ x, f x ^ 2 = 1) :
    phaseOracle f * phaseOracle f = 1 := by
  ext x y
  unfold phaseOracle
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hxy
  · subst hxy; have := hf x; nlinarith
  · rfl

private lemma forrelUnitary_append (n : ℕ) (fs gs : List (Bitstr n → ℝ)) :
    forrelUnitary n (fs ++ gs) =
      forrelUnitary n gs * hadamardMat n * forrelUnitary n fs := by
  induction fs with
  | nil =>
    simp only [List.nil_append, forrelUnitary, Matrix.mul_assoc, hadamardMat_mul_self,
      Matrix.mul_one]
  | cons f fs ih =>
    simp only [List.cons_append, forrelUnitary, ih, Matrix.mul_assoc]

private lemma forrelUnitary_append_constOne (n : ℕ) (fs gs : List (Bitstr n → ℝ)) :
    forrelUnitary n (fs ++ constOne :: gs) = forrelUnitary n gs * forrelUnitary n fs := by
  rw [forrelUnitary_append]
  have h1 : forrelUnitary n (constOne :: gs) = forrelUnitary n gs * hadamardMat n := by
    simp only [forrelUnitary, phaseOracle_constOne, Matrix.mul_one]
  rw [h1, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (hadamardMat n) (hadamardMat n), hadamardMat_mul_self, Matrix.one_mul]

private lemma posSample_unitary_eq_one (n : ℕ) (hn : 3 ≤ n) :
    forrelUnitary n (posSample n hn) = 1 := by
  unfold posSample
  set c : Bitstr n → ℝ := cubicCCZ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  have hc2 : ∀ x, c x ^ 2 = 1 := by
    intro x; unfold c cubicCCZ; split_ifs <;> norm_num
  simp only [forrelUnitary, phaseOracle_constOne, Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hadamardMat n) (hadamardMat n), hadamardMat_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc (hadamardMat n) (hadamardMat n), hadamardMat_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc (phaseOracle c) (phaseOracle c), phaseOracle_mul_self c hc2, Matrix.one_mul]
  exact hadamardMat_mul_self n

private lemma negSample_unitary_eq_x (n : ℕ) (hn : 3 ≤ n) (j : Fin n) :
    forrelUnitary n (negSample n hn j) = hadamardMat n * phaseOracle (linearZ j) * hadamardMat n := by
  unfold negSample
  set c : Bitstr n → ℝ := cubicCCZ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
  have hc2 : ∀ x, c x ^ 2 = 1 := by
    intro x; unfold c cubicCCZ; split_ifs <;> norm_num
  simp only [forrelUnitary, phaseOracle_constOne, Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hadamardMat n) (hadamardMat n), hadamardMat_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc (hadamardMat n) (hadamardMat n), hadamardMat_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc (phaseOracle c) (phaseOracle c), phaseOracle_mul_self c hc2, Matrix.one_mul]

private lemma hadamard_linearZ_hadamard_col0 {n : ℕ} (j : Fin n) (x : Bitstr n) :
    (hadamardMat n * phaseOracle (linearZ j) * hadamardMat n) x zeroBitstr =
      if x = singleBit j then (1 : ℝ) else 0 := by
  rw [Matrix.mul_apply]
  have hdiag : ∀ z : Bitstr n,
      (hadamardMat n * phaseOracle (linearZ j)) x z = hadamardMat n x z * linearZ j z :=
    fun z => Matrix.mul_diagonal _ _ x z
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) = (2 : ℝ) ^ n :=
    Real.mul_self_sqrt (le_of_lt hpos)
  have hstep : ∑ z : Bitstr n, (hadamardMat n * phaseOracle (linearZ j)) x z *
      hadamardMat n z zeroBitstr =
      (1 / (2 : ℝ) ^ n) * ∑ z : Bitstr n, signPow (bitDot x z) * linearZ j z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hdiag z]
    unfold hadamardMat
    rw [bitDot_zero_right]
    have hs0 : signPow 0 = 1 := by simp [signPow]
    rw [hs0]
    calc (1 / Real.sqrt ((2 : ℝ) ^ n) * signPow (bitDot x z) * linearZ j z) *
          (1 / Real.sqrt ((2 : ℝ) ^ n) * 1)
        = (1 / (Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n))) *
            (signPow (bitDot x z) * linearZ j z) := by ring
      _ = 1 / (2 : ℝ) ^ n * (signPow (bitDot x z) * linearZ j z) := by rw [hsq]
  rw [hstep]
  have hlin : ∀ z : Bitstr n, linearZ j z = signPow (bitDot z (singleBit j)) := by
    intro z
    have hdot : bitDot z (singleBit j) = (z j).1 := by
      unfold bitDot singleBit
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hdot]
    unfold linearZ signPow
    generalize z j = b
    fin_cases b <;> simp
  have hsum : ∑ z : Bitstr n, signPow (bitDot x z) * linearZ j z =
      if x = singleBit j then (2 : ℝ) ^ n else 0 := by
    calc ∑ z : Bitstr n, signPow (bitDot x z) * linearZ j z
        = ∑ z : Bitstr n, signPow (bitDot x z) * signPow (bitDot z (singleBit j)) :=
          Finset.sum_congr rfl fun z _ => by rw [hlin z]
      _ = if x = singleBit j then (2 : ℝ) ^ n else 0 := sum_signPow_bitDot_mul n x (singleBit j)
  rw [hsum]
  split_ifs
  · field_simp [ne_of_gt hpos]
  · ring

private lemma forrelUnitary_entry_zero {n : ℕ} :
    ∀ {k : ℕ} (hk : 1 ≤ k) (f : Fin k → Bitstr n → ℝ) (y : Bitstr n),
      (forrelUnitary n (List.ofFn f)) y zeroBitstr =
        (1 / Real.sqrt ((2 : ℝ) ^ n) ^ (k + 1)) *
          ∑ xs : Fin k → Bitstr n,
            signPow (bitDot y (xs ⟨k - 1, by omega⟩)) *
            (∏ i : Fin k, f i (xs i)) *
            (∏ i : Fin (k - 1), signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)))
  | 0, hk, _, _ => by omega
  | 1, _, f, y => by
    have hlist : List.ofFn f = [f 0] := by simp [List.ofFn_succ]
    rw [hlist]
    simp only [forrelUnitary, phaseOracle]
    rw [Matrix.mul_apply]
    have h1 : ∀ z : Bitstr n, (hadamardMat n * Matrix.diagonal (f 0)) y z =
        hadamardMat n y z * f 0 z := fun z => Matrix.mul_diagonal _ _ y z
    simp only [h1]
    have hequiv : (∑ xs : Fin 1 → Bitstr n,
        signPow (bitDot y (xs ⟨1 - 1, by omega⟩)) * (∏ i : Fin 1, f i (xs i)) *
          (∏ i : Fin 0, signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)))) =
        ∑ z : Bitstr n, signPow (bitDot y z) * f 0 z := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Bitstr n)) _ _ fun xs => ?_
      simp [Equiv.funUnique]
    rw [hequiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold hadamardMat
    rw [bitDot_zero_right]
    have hs0 : signPow 0 = 1 := by simp [signPow]
    rw [hs0]
    ring
  | k + 2, _, f, y => by
    let g : Fin (k + 1) → Bitstr n → ℝ := fun i => f i.castSucc
    let flast : Bitstr n → ℝ := f (Fin.last (k + 1))
    have hlist : List.ofFn f = List.ofFn g ++ [flast] := by
      rw [List.ofFn_succ']
      simp [g, flast]
    rw [hlist, forrelUnitary_append]
    have hlast_u : forrelUnitary n [flast] * hadamardMat n = hadamardMat n * phaseOracle flast := by
      simp only [forrelUnitary]
      rw [Matrix.mul_assoc, hadamardMat_mul_self, Matrix.mul_one]
    rw [hlast_u, Matrix.mul_apply]
    have hmul : ∀ z : Bitstr n,
        (hadamardMat n * phaseOracle flast) y z = hadamardMat n y z * flast z :=
      fun z => Matrix.mul_diagonal _ _ y z
    simp only [hmul]
    have ih := fun z => forrelUnitary_entry_zero (n := n) (k := k + 1) (by omega) g z
    simp only [ih]
    let e : (Fin (k + 2) → Bitstr n) ≃ (Bitstr n × (Fin (k + 1) → Bitstr n)) :=
      { toFun := fun xs => (xs (Fin.last (k + 1)), fun i => xs i.castSucc)
        invFun := fun p => Fin.snoc p.2 p.1
        left_inv := fun xs => by
          ext i
          refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
        right_inv := fun p => by
          ext <;> simp }
    have hstep_sum :
        (∑ xs : Fin (k + 2) → Bitstr n,
          signPow (bitDot y (xs ⟨k + 2 - 1, by omega⟩)) *
          (∏ i : Fin (k + 2), f i (xs i)) *
          (∏ i : Fin (k + 2 - 1), signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)))) =
        ∑ z : Bitstr n, ∑ xs : Fin (k + 1) → Bitstr n,
          signPow (bitDot y z) *
          (flast z * ∏ i : Fin (k + 1), g i (xs i)) *
          (signPow (bitDot (xs ⟨k, by omega⟩) z) *
            ∏ i : Fin k, signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩))) := by
      rw [Fintype.sum_equiv e _
        (fun p : Bitstr n × (Fin (k + 1) → Bitstr n) =>
          signPow (bitDot y p.1) *
          (flast p.1 * ∏ i : Fin (k + 1), g i (p.2 i)) *
          (signPow (bitDot (p.2 ⟨k, by omega⟩) p.1) *
            ∏ i : Fin k, signPow (bitDot (p.2 ⟨i.1, by omega⟩) (p.2 ⟨i.1 + 1, by omega⟩))))]
      · rw [Fintype.sum_prod_type]
      · intro xs
        dsimp only [e]
        have hprod1 : (∏ i : Fin (k + 2), f i (xs i)) =
            flast (xs (Fin.last (k + 1))) * ∏ i : Fin (k + 1), g i (xs i.castSucc) := by
          rw [Fin.prod_univ_castSucc, mul_comm]
        have hprod2 : (∏ i : Fin (k + 1),
            signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩))) =
            signPow (bitDot (xs ⟨k, by omega⟩) (xs (Fin.last (k + 1)))) *
            (∏ i : Fin k, signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩))) := by
          rw [Fin.prod_univ_castSucc, mul_comm]
          rfl
        rw [hprod1]
        change signPow (bitDot y (xs (Fin.last (k + 1)))) * _ *
            (∏ i : Fin (k + 1), signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩))) = _
        rw [hprod2]
        rfl
    rw [hstep_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun xs _ => ?_
    unfold hadamardMat
    have hcomm : bitDot z (xs ⟨k + 1 - 1, by omega⟩) = bitDot (xs ⟨k, by omega⟩) z := by
      unfold bitDot
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hpeq : (∏ i : Fin (k + 1 - 1),
        signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩))) =
        ∏ i : Fin k, signPow (bitDot (xs ⟨i.1, by omega⟩) (xs ⟨i.1 + 1, by omega⟩)) := rfl
    rw [hcomm, hpeq]
    have hpow : Real.sqrt ((2 : ℝ) ^ n) ^ (k + 2 + 1) =
        Real.sqrt ((2 : ℝ) ^ n) * Real.sqrt ((2 : ℝ) ^ n) ^ (k + 1 + 1) := by
      rw [pow_succ']
    rw [hpow]
    ring

/-- Exact 2-qubit Eq. (28) gadget: `H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} = SWAP H^{⊗2}` (p. 7). -/
private lemma eq28_two_qubit_gadget :
    forrelUnitary 2 [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1] = swapMat2 * hadamardMat 2 := by
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 2) = 2 := by
    rw [show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
  have hH : ∀ x y : Bitstr 2, hadamardMat 2 x y = (1 / 2 : ℝ) * signPow (bitDot x y) := by
    intro x y; unfold hadamardMat; rw [hsqrt]
  have hbit2 : ∀ (x : Bitstr 2), x = ![x 0, x 1] := fun x => by
    funext i; fin_cases i <;> rfl
  ext x y
  rw [hbit2 x, hbit2 y]
  generalize x 0 = a0; generalize x 1 = a1
  generalize y 0 = b0; generalize y 1 = b1
  have hsum : ∀ (g : Bitstr 2 → ℝ),
      ∑ z : Bitstr 2, g z = g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
    intro g
    let e2 : Bitstr 2 ≃ Fin 2 × Fin 2 :=
      { toFun := fun z => (z 0, z 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun z => (hbit2 z).symm
        right_inv := fun p => by ext <;> rfl }
    rw [Fintype.sum_equiv e2 _ (fun p => g ![p.1, p.2]) (fun z => by dsimp [e2]; rw [← hbit2 z])]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  simp only [forrelUnitary, phaseOracle, Matrix.mul_apply, Matrix.diagonal_apply, hH, hsum,
    mul_ite, mul_zero]
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp [swapMat2, quadCZ, bitDot, signPow, Fin.sum_univ_two] <;> norm_num

/-- Tensor factorization of `forrelUnitary (a + b)` when functions depend only on prefix `a` qubits
or suffix `b` qubits: splits `Bitstr (a + b) ≃ Bitstr a × Bitstr b`. -/
private def splitBitstr {a b : ℕ} : Bitstr (a + b) ≃ Bitstr a × Bitstr b where
  toFun x := (fun i => x ⟨i.1, by omega⟩, fun j => x ⟨a + j.1, by omega⟩)
  invFun p i := if h : i.1 < a then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - a, by omega⟩
  left_inv x := by
    funext i
    dsimp only
    split_ifs with h
    · rfl
    · congr 1; ext; dsimp; omega
  right_inv p := by
    ext i
    · dsimp only
      have hi : i.1 < a := i.2
      simp [hi]
    · dsimp only
      have hnot : ¬(a + i.1 < a) := by omega
      simp [hnot]

private lemma hadamardMat_split {a b : ℕ} (x y : Bitstr (a + b)) :
    hadamardMat (a + b) x y =
      hadamardMat a (splitBitstr x).1 (splitBitstr y).1 *
      hadamardMat b (splitBitstr x).2 (splitBitstr y).2 := by
  unfold hadamardMat
  have hsqrt : Real.sqrt ((2 : ℝ) ^ (a + b)) =
      Real.sqrt ((2 : ℝ) ^ a) * Real.sqrt ((2 : ℝ) ^ b) := by
    rw [pow_add, Real.sqrt_mul (by positivity)]
  have hdot : bitDot x y =
      bitDot (splitBitstr x).1 (splitBitstr y).1 + bitDot (splitBitstr x).2 (splitBitstr y).2 := by
    unfold bitDot splitBitstr
    rw [Fin.sum_univ_add]
    rfl
  rw [hsqrt, hdot, signPow_add]
  ring

private lemma forrelUnitary_prefix_emb {a b : ℕ} (fs : List (Bitstr a → ℝ))
    (x y : Bitstr (a + b)) :
    forrelUnitary (a + b) (fs.map fun f z => f (splitBitstr z).1) x y =
      forrelUnitary a fs (splitBitstr x).1 (splitBitstr y).1 *
      (if fs.length % 2 = 0 then
        hadamardMat b (splitBitstr x).2 (splitBitstr y).2
      else if (splitBitstr x).2 = (splitBitstr y).2 then 1 else 0) := by
  induction fs generalizing x y with
  | nil =>
    simp only [List.map_nil, List.length_nil, Nat.zero_mod, ↓reduceIte, forrelUnitary]
    exact hadamardMat_split x y
  | cons f fs ih =>
    simp only [List.map_cons, List.length_cons, forrelUnitary]
    rw [Matrix.mul_apply]
    have hdiag : ∀ z : Bitstr (a + b),
        (forrelUnitary (a + b) (fs.map fun (g : Bitstr a → ℝ) w => g (splitBitstr (a := a) (b := b) w).1) *
          phaseOracle (fun w => f (splitBitstr (a := a) (b := b) w).1)) x z =
        forrelUnitary (a + b) (fs.map fun (g : Bitstr a → ℝ) w => g (splitBitstr (a := a) (b := b) w).1) x z *
          f (splitBitstr (a := a) (b := b) z).1 := fun z => Matrix.mul_diagonal _ _ x z
    simp only [hdiag, ih, hadamardMat_split]
    rw [Fintype.sum_equiv splitBitstr _
      (fun p : Bitstr a × Bitstr b =>
        (forrelUnitary a fs (splitBitstr x).1 p.1 *
          (if fs.length % 2 = 0 then hadamardMat b (splitBitstr x).2 p.2
           else if (splitBitstr x).2 = p.2 then 1 else 0)) *
          f p.1 * (hadamardMat a p.1 (splitBitstr y).1 * hadamardMat b p.2 (splitBitstr y).2))
      (fun z => rfl)]
    rw [Fintype.sum_prod_type]
    have hfact :
        (∑ za : Bitstr a, ∑ zb : Bitstr b,
          (forrelUnitary a fs (splitBitstr x).1 za *
            (if fs.length % 2 = 0 then hadamardMat b (splitBitstr x).2 zb
             else if (splitBitstr x).2 = zb then 1 else 0)) *
            f za * (hadamardMat a za (splitBitstr y).1 * hadamardMat b zb (splitBitstr y).2)) =
        (∑ za : Bitstr a, forrelUnitary a fs (splitBitstr x).1 za * f za *
            hadamardMat a za (splitBitstr y).1) *
        (∑ zb : Bitstr b,
          (if fs.length % 2 = 0 then hadamardMat b (splitBitstr x).2 zb
           else if (splitBitstr x).2 = zb then 1 else 0) *
            hadamardMat b zb (splitBitstr y).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun za _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun zb _ => by ring
    rw [hfact]
    have ha_eq : (∑ za : Bitstr a, forrelUnitary a fs (splitBitstr x).1 za * f za *
        hadamardMat a za (splitBitstr y).1) =
        (forrelUnitary a fs * phaseOracle f * hadamardMat a) (splitBitstr x).1 (splitBitstr y).1 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun za _ => ?_
      unfold phaseOracle
      rw [Matrix.mul_diagonal]
    rw [ha_eq]
    congr 1
    by_cases hpar : fs.length % 2 = 0
    · have hpar1 : (fs.length + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte, hpar1]
      have hmul := congrFun (congrFun (hadamardMat_mul_self b) (splitBitstr x).2) (splitBitstr y).2
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      exact hmul
    · have hpar1 : (fs.length + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte, hpar1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]

private lemma forrelUnitary_suffix_emb {a b : ℕ} (gs : List (Bitstr b → ℝ))
    (x y : Bitstr (a + b)) :
    forrelUnitary (a + b) (gs.map fun g z => g (splitBitstr z).2) x y =
      (if gs.length % 2 = 0 then
        hadamardMat a (splitBitstr x).1 (splitBitstr y).1
      else if (splitBitstr x).1 = (splitBitstr y).1 then 1 else 0) *
      forrelUnitary b gs (splitBitstr x).2 (splitBitstr y).2 := by
  induction gs generalizing x y with
  | nil =>
    simp only [List.map_nil, List.length_nil, Nat.zero_mod, ↓reduceIte, forrelUnitary]
    exact hadamardMat_split x y
  | cons g gs ih =>
    simp only [List.map_cons, List.length_cons, forrelUnitary]
    rw [Matrix.mul_apply]
    have hdiag : ∀ z : Bitstr (a + b),
        (forrelUnitary (a + b) (gs.map fun (h : Bitstr b → ℝ) w => h (splitBitstr (a := a) (b := b) w).2) *
          phaseOracle (fun w => g (splitBitstr (a := a) (b := b) w).2)) x z =
        forrelUnitary (a + b) (gs.map fun (h : Bitstr b → ℝ) w => h (splitBitstr (a := a) (b := b) w).2) x z *
          g (splitBitstr (a := a) (b := b) z).2 := fun z => Matrix.mul_diagonal _ _ x z
    simp only [hdiag, ih, hadamardMat_split]
    rw [Fintype.sum_equiv splitBitstr _
      (fun p : Bitstr a × Bitstr b =>
        ((if gs.length % 2 = 0 then hadamardMat a (splitBitstr x).1 p.1
          else if (splitBitstr x).1 = p.1 then 1 else 0) *
          forrelUnitary b gs (splitBitstr x).2 p.2) *
          g p.2 * (hadamardMat a p.1 (splitBitstr y).1 * hadamardMat b p.2 (splitBitstr y).2))
      (fun z => rfl)]
    rw [Fintype.sum_prod_type]
    have hfact :
        (∑ za : Bitstr a, ∑ zb : Bitstr b,
          ((if gs.length % 2 = 0 then hadamardMat a (splitBitstr x).1 za
            else if (splitBitstr x).1 = za then 1 else 0) *
            forrelUnitary b gs (splitBitstr x).2 zb) *
            g zb * (hadamardMat a za (splitBitstr y).1 * hadamardMat b zb (splitBitstr y).2)) =
        (∑ za : Bitstr a,
          (if gs.length % 2 = 0 then hadamardMat a (splitBitstr x).1 za
           else if (splitBitstr x).1 = za then 1 else 0) *
            hadamardMat a za (splitBitstr y).1) *
        (∑ zb : Bitstr b, forrelUnitary b gs (splitBitstr x).2 zb * g zb *
            hadamardMat b zb (splitBitstr y).2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun za _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun zb _ => by ring
    rw [hfact]
    have hb_eq : (∑ zb : Bitstr b, forrelUnitary b gs (splitBitstr x).2 zb * g zb *
        hadamardMat b zb (splitBitstr y).2) =
        (forrelUnitary b gs * phaseOracle g * hadamardMat b) (splitBitstr x).2 (splitBitstr y).2 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun zb _ => ?_
      unfold phaseOracle
      rw [Matrix.mul_diagonal]
    rw [hb_eq]
    congr 1
    by_cases hpar : gs.length % 2 = 0
    · have hpar1 : (gs.length + 1) % 2 ≠ 0 := by omega
      simp only [hpar, ↓reduceIte, hpar1]
      have hmul := congrFun (congrFun (hadamardMat_mul_self a) (splitBitstr x).1) (splitBitstr y).1
      rw [Matrix.mul_apply, Matrix.one_apply] at hmul
      exact hmul
    · have hpar1 : (gs.length + 1) % 2 = 0 := by omega
      simp only [hpar, ↓reduceIte, hpar1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ]

private lemma evenWidthPadding_length (m : ℕ) (hm : 1 ≤ m) :
    (evenWidthPadding m).length = 4 * m - 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [evenWidthPadding]
    | succ j =>
      simp only [evenWidthPadding, List.length_append, List.length_map, List.length_cons,
        List.length_nil]
      have h := ih (by omega)
      omega

private lemma pairSwapBits_involutive {m : ℕ} (w : Bitstr (2 * m)) :
    pairSwapBits (pairSwapBits w) = w := by
  funext i
  unfold pairSwapBits
  by_cases h1 : i.1 % 2 = 0
  · have h2 : ¬((i.1 + 1) % 2 = 0) := by omega
    simp only [h1, ↓reduceDIte, h2, Nat.add_sub_cancel]
  · have h2 : (i.1 - 1) % 2 = 0 := by omega
    simp only [h1, ↓reduceDIte, h2]
    congr 1; ext; dsimp; omega

private lemma pairSwapMat_mul_hadamard (m : ℕ) (u v : Bitstr (2 * m)) :
    (pairSwapMat m * hadamardMat (2 * m)) u v = hadamardMat (2 * m) (pairSwapBits u) v := by
  rw [Matrix.mul_apply]
  have hinv : ∀ z : Bitstr (2 * m), (u = pairSwapBits z) ↔ (z = pairSwapBits u) := by
    intro z
    constructor <;> (intro h; subst h; exact (pairSwapBits_involutive _).symm)
  calc ∑ z : Bitstr (2 * m), pairSwapMat m u z * hadamardMat (2 * m) z v
      = ∑ z : Bitstr (2 * m), (if z = pairSwapBits u then hadamardMat (2 * m) z v else 0) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        unfold pairSwapMat; simp [hinv z]
    _ = hadamardMat (2 * m) (pairSwapBits u) v := by simp

private lemma evenWidthPadding_unitary (m : ℕ) (hm : 1 ≤ m) :
    forrelUnitary (2 * m) (evenWidthPadding m) = pairSwapMat m * hadamardMat (2 * m) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hpad : evenWidthPadding 1 = [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1] := rfl
      have hsw : pairSwapMat 1 = swapMat2 := by
        ext x y
        unfold pairSwapMat swapMat2
        have hiff : (x = pairSwapBits y) ↔ (x 0 = y 1 ∧ x 1 = y 0) := by
          constructor
          · intro h
            exact ⟨by simpa [pairSwapBits] using congrFun h 0,
                   by simpa [pairSwapBits] using congrFun h 1⟩
          · rintro ⟨h0, h1⟩
            funext i
            fin_cases i
            · simpa [pairSwapBits] using h0
            · simpa [pairSwapBits] using h1
        by_cases hc : x 0 = y 1 ∧ x 1 = y 0
        · simp only [hiff, hc]
        · simp only [hiff, hc, ↓reduceIte]
      simpa [hpad, hsw] using eq28_two_qubit_gadget
    | succ j =>
      set m' := j + 1
      have hm' : 1 ≤ m' := by omega
      have hstep : evenWidthPadding (m' + 1) =
          (evenWidthPadding m').map (fun f (z : Bitstr (2 * m' + 2)) => f (splitBitstr (a := 2 * m') (b := 2) z).1) ++
          constOne :: ([quadCZ 0 1, quadCZ 0 1, quadCZ 0 1].map fun g (z : Bitstr (2 * m' + 2)) =>
            g (splitBitstr (a := 2 * m') (b := 2) z).2) := by
        conv_lhs => unfold evenWidthPadding
        simp only [List.map_cons, List.map_nil]
        rfl
      rw [show forrelUnitary (2 * (j + 2)) (evenWidthPadding (j + 2)) =
          forrelUnitary (2 * m' + 2) (evenWidthPadding (m' + 1)) from rfl]
      rw [hstep, forrelUnitary_append_constOne]
      ext x y
      rw [Matrix.mul_apply]
      have hlen1 : (evenWidthPadding m').length % 2 ≠ 0 := by
        rw [evenWidthPadding_length m' hm']; omega
      have hlen2 : ([quadCZ (0 : Fin 2) 1, quadCZ 0 1, quadCZ 0 1]).length % 2 ≠ 0 := by decide
      have hL := fun z => forrelUnitary_suffix_emb (a := 2 * m') (b := 2)
        [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1] x z
      have hR := fun z => forrelUnitary_prefix_emb (a := 2 * m') (b := 2)
        (evenWidthPadding m') z y
      simp only [hL, hR, hlen1, hlen2, ↓reduceIte, ih hm', eq28_two_qubit_gadget]
      rw [Fintype.sum_equiv (splitBitstr (a := 2 * m') (b := 2)) _
        (fun p : Bitstr (2 * m') × Bitstr 2 =>
          ((if (splitBitstr (a := 2 * m') (b := 2) x).1 = p.1 then (1 : ℝ) else 0) *
            (swapMat2 * hadamardMat 2) (splitBitstr (a := 2 * m') (b := 2) x).2 p.2) *
          ((pairSwapMat m' * hadamardMat (2 * m')) p.1 (splitBitstr (a := 2 * m') (b := 2) y).1 *
            (if p.2 = (splitBitstr (a := 2 * m') (b := 2) y).2 then (1 : ℝ) else 0)))
        (fun z => rfl)]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hperm2 : ∀ (u v : Bitstr 2),
          (swapMat2 * hadamardMat 2) u v = hadamardMat 2 ![u 1, u 0] v := by
        intro u v
        rw [Matrix.mul_apply]
        have hinv : ∀ z : Bitstr 2, (u 0 = z 1 ∧ u 1 = z 0) ↔ (z = ![u 1, u 0]) := by
          intro z
          constructor
          · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> [exact h1.symm; exact h0.symm]
          · intro h; subst h; exact ⟨rfl, rfl⟩
        calc ∑ z : Bitstr 2, swapMat2 u z * hadamardMat 2 z v
            = ∑ z : Bitstr 2, (if z = ![u 1, u 0] then hadamardMat 2 z v else 0) := by
              refine Finset.sum_congr rfl fun z _ => ?_
              unfold swapMat2; simp [hinv z]
          _ = hadamardMat 2 ![u 1, u 0] v := by simp
      rw [pairSwapMat_mul_hadamard m', hperm2, pairSwapMat_mul_hadamard (m' + 1)]
      let px : Bitstr (2 * m' + 2) := pairSwapBits (m := m' + 1) x
      let y' : Bitstr (2 * m' + 2) := y
      change hadamardMat 2 ![(splitBitstr (a := 2 * m') (b := 2) x).2 1,
          (splitBitstr (a := 2 * m') (b := 2) x).2 0] (splitBitstr (a := 2 * m') (b := 2) y').2 *
          hadamardMat (2 * m') (pairSwapBits (splitBitstr (a := 2 * m') (b := 2) x).1)
            (splitBitstr (a := 2 * m') (b := 2) y').1 =
        hadamardMat (2 * m' + 2) px y'
      rw [hadamardMat_split (a := 2 * m') (b := 2) px y']
      have hsp1 : (splitBitstr (a := 2 * m') (b := 2) px).1 =
          pairSwapBits (splitBitstr (a := 2 * m') (b := 2) x).1 := rfl
      have hsp2 : (splitBitstr (a := 2 * m') (b := 2) px).2 =
          ![(splitBitstr (a := 2 * m') (b := 2) x).2 1, (splitBitstr (a := 2 * m') (b := 2) x).2 0] := by
        funext i
        fin_cases i
        · dsimp only [splitBitstr, px, pairSwapBits, Equiv.coe_fn_mk, Fin.zero_eta, Fin.val_zero,
            Matrix.cons_val_zero]
          have h0 : (2 * m' + 0) % 2 = 0 := by omega
          simp only [h0, ↓reduceDIte]
          congr 1
        · dsimp only [splitBitstr, px, pairSwapBits, Equiv.coe_fn_mk, Fin.mk_one, Fin.val_one,
            Matrix.cons_val_one, Matrix.head_cons]
          have h1 : ¬((2 * m' + 1) % 2 = 0) := by omega
          simp only [h1, ↓reduceDIte]
          congr 1
      rw [hsp1, hsp2, mul_comm]

/-- **Claim `c001` (Definition 1, Theorem 1 even-width, Eqs. (1)–(3), (18), (27)–(28), pp. 2–3, 5–7)**:
(1) **Exact Forrelation Amplitude Identity (Eqs. (1)–(2))**: For any `n` and `k ≥ 1` Boolean
    functions `f : Fin k → Bitstr n → ℝ`, `⟨0^n | U_F | 0^n⟩ = Φ_{f_1,...,f_k}`.
(2) **Exact 2-Qubit Eq. (28) & Even-Width `n = 2 m` Odd-`k` Padding Gadget**:
    `H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} CZ H^{⊗2} = SWAP H^{⊗2}`, and for every `m ≥ 1` and list `fs` on
    `2 m` qubits, appending `evenWidthPadding m` adds `4 m - 1` (odd) functions whose unitary is
    `pairSwapMat m * forrelUnitary (2 m) fs`, preserving the Forrelation amplitude `⟨0^{2m}|U_F|0^{2m}⟩`
    identically.
(3) **Valid `k = 5` Positive & Negative Training Samples (`n ≥ 3`)**: `posSample n` satisfies
    `U_F = I` (`|Φ|² = 1 ≥ 9/25`) and `negSample n j` maps `|0^n⟩ ↦ |e_j⟩` (`|Φ|² = 0 ≤ 1/10000`,
    orthogonal to `|0^n⟩`, with distinct flips `j₁ ≠ j₂` mutually orthogonal).
(4) **Encoding Dimension & Fixed-Ansatz Gate Count (p. 2 & p. 5 Eq. (18))**: Multi-hot encoding
    dimension is `k n` and Eq. (18)'s fixed-ansatz gate count `k (C(n,1) + C(n,2) + C(n,3))` is
    bounded above by `k n³` for all `n ≥ 1`. -/
theorem forrelation_amplitude_even_gadget_samples_and_gates :
    (∀ {n k : ℕ}, 1 ≤ k → ∀ f : Fin k → Bitstr n → ℝ,
      (forrelUnitary n (List.ofFn f)) zeroBitstr zeroBitstr = forrelPhi f) ∧
    (forrelUnitary 2 [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1] = swapMat2 * hadamardMat 2) ∧
    (∀ {m : ℕ}, 1 ≤ m → ∀ fs : List (Bitstr (2 * m) → ℝ),
      (evenWidthPadding m).length = 4 * m - 1 ∧
      forrelUnitary (2 * m) (fs ++ evenWidthPadding m) = pairSwapMat m * forrelUnitary (2 * m) fs ∧
      (forrelUnitary (2 * m) (fs ++ evenWidthPadding m)) zeroBitstr zeroBitstr =
        (forrelUnitary (2 * m) fs) zeroBitstr zeroBitstr) ∧
    (∀ {n : ℕ} (hn : 3 ≤ n) (j : Fin n),
      (posSample n hn).length = 5 ∧
      (negSample n hn j).length = 5 ∧
      (forrelUnitary n (posSample n hn)) zeroBitstr zeroBitstr = 1 ∧
      (forrelUnitary n (negSample n hn j)) zeroBitstr zeroBitstr = 0 ∧
      (forrelUnitary n (negSample n hn j)) (singleBit j) zeroBitstr = 1 ∧
      forrelKernel n (posSample n hn) (posSample n hn) = 1 ∧
      forrelKernel n (negSample n hn j) (negSample n hn j) = 1 ∧
      forrelKernel n (posSample n hn) (negSample n hn j) = 0) ∧
    (∀ (k n : ℕ), 1 ≤ n →
      multiHotDim k n = k * n ∧
      fixedAnsatzGates k n ≤ k * n ^ 3) := by
  refine ⟨?_, eq28_two_qubit_gadget, ?_, ?_, ?_⟩
  · intro n k hk f
    rw [forrelUnitary_entry_zero hk f zeroBitstr]
    unfold forrelPhi
    congr 1
    refine Finset.sum_congr rfl fun xs _ => ?_
    rw [bitDot_zero_left]
    simp [signPow]
  · intro m hm fs
    have hlen := evenWidthPadding_length m hm
    have hu : forrelUnitary (2 * m) (fs ++ evenWidthPadding m) =
        pairSwapMat m * forrelUnitary (2 * m) fs := by
      rw [forrelUnitary_append, evenWidthPadding_unitary m hm, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc (hadamardMat (2 * m)) (hadamardMat (2 * m)),
        hadamardMat_mul_self, Matrix.one_mul]
    refine ⟨hlen, hu, ?_⟩
    rw [hu, Matrix.mul_apply]
    have hzero : ∀ z : Bitstr (2 * m), (zeroBitstr = pairSwapBits z) ↔ (z = zeroBitstr) := by
      intro z
      constructor
      · intro h
        funext i
        by_cases hev : i.1 % 2 = 0
        · have h1 := congrFun h ⟨i.1 + 1, by omega⟩
          unfold pairSwapBits zeroBitstr at h1
          have hodd : ¬((i.1 + 1) % 2 = 0) := by omega
          simp only [hodd, ↓reduceDIte, Nat.add_sub_cancel] at h1
          change z i = 0
          exact h1.symm
        · have h0 := congrFun h ⟨i.1 - 1, by omega⟩
          unfold pairSwapBits zeroBitstr at h0
          have hev' : (i.1 - 1) % 2 = 0 := by omega
          have hsub : i.1 - 1 + 1 = i.1 := by omega
          simp only [hev', ↓reduceDIte] at h0
          change z i = 0
          simpa [hsub] using h0.symm
      · intro h; subst h; funext i; unfold pairSwapBits zeroBitstr; split_ifs <;> rfl
    calc ∑ z : Bitstr (2 * m), pairSwapMat m zeroBitstr z * (forrelUnitary (2 * m) fs) z zeroBitstr
        = ∑ z : Bitstr (2 * m),
            if z = zeroBitstr then (forrelUnitary (2 * m) fs) z zeroBitstr else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold pairSwapMat; simp [hzero z]
      _ = (forrelUnitary (2 * m) fs) zeroBitstr zeroBitstr := by simp
  · intro n hn j
    have hposU := posSample_unitary_eq_one n hn
    have hnegU := negSample_unitary_eq_x n hn j
    have hne : (zeroBitstr : Bitstr n) ≠ singleBit j := by
      intro h
      have hj := congrFun h j
      simp [zeroBitstr, singleBit] at hj
    have hneg_col : ∀ x : Bitstr n,
        (forrelUnitary n (negSample n hn j)) x zeroBitstr = if x = singleBit j then 1 else 0 := by
      intro x; rw [hnegU]; exact hadamard_linearZ_hadamard_col0 j x
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hposU]; simp
    · rw [hneg_col]; simp [hne]
    · rw [hneg_col]; simp
    · unfold forrelKernel
      simp [hposU, Matrix.one_apply]
    · unfold forrelKernel
      simp [hneg_col]
    · unfold forrelKernel
      simp [hposU, hneg_col, Matrix.one_apply, hne.symm]
  · intro k n hn
    refine ⟨rfl, ?_⟩
    unfold fixedAnsatzGates
    refine Nat.mul_le_mul_left k ?_
    have h1 : Nat.choose n 1 = n := Nat.choose_one_right n
    have hc2 : 2 * Nat.choose n 2 = n * (n - 1) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 2
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero,
        mul_one] at h
      have h2 : Nat.succ 1 * Nat.succ 0 = 2 := rfl
      rw [h2] at h
      linarith [mul_comm (n - 1) n]
    have hc3 : 6 * Nat.choose n 3 = n * (n - 1) * (n - 2) := by
      have h := Nat.descFactorial_eq_factorial_mul_choose n 3
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial, Nat.sub_zero,
        mul_one] at h
      have h6 : Nat.succ 2 * (Nat.succ 1 * Nat.succ 0) = 6 := rfl
      rw [h6] at h
      have hlhs : (n - 2) * ((n - 1) * n) = n * (n - 1) * (n - 2) := by ring
      linarith
    have hsharp : 6 * (Nat.choose n 1 + Nat.choose n 2 + Nat.choose n 3) ≤ 6 * n ^ 3 := by
      have hsum6 : 6 * (Nat.choose n 1 + Nat.choose n 2 + Nat.choose n 3) =
          6 * n + 3 * (n * (n - 1)) + n * (n - 1) * (n - 2) := by omega
      rw [hsum6]
      cases n with
      | zero => omega
      | succ m =>
        cases m with
        | zero => norm_num
        | succ r =>
          have hsub1 : r + 1 + 1 - 1 = r + 1 := by omega
          have hsub2 : r + 1 + 1 - 2 = r := by omega
          rw [hsub1, hsub2]
          zify
          nlinarith [sq_nonneg (r : ℤ)]
    omega

/-- **Confirmed Erratum `e003` (Methods Theorem 1 odd-`n` ancilla claim, p. 7)**:
Theorem 1 (p. 7) asserts that for odd `n`, introducing an ancilla qubit initialized to `|0⟩` and
applying the Eq. (28) pairwise 2-qubit gadget leaves the `(n + 1)`-th qubit in `|0⟩` and leaves
`Φ_{f_1,...,f_k}` unaffected. On `n = 1, k = 2` (`f₁ = f₂ = constOne`):
(1) The original Forrelation amplitude is `Φ_orig = 1 / √2` (`|Φ_orig|² = 1/2`).
(2) The 2-qubit ancilla-padded circuit `[constOne, constOne, quadCZ 0 1, quadCZ 0 1, quadCZ 0 1]`
    maps `|00⟩` to `|+⟩ ⊗ |+⟩`, with nonzero amplitude `1/2` on `|01⟩` (so the ancilla does NOT
    end up in `|0⟩`) and Forrelation amplitude `Φ_ext = 1/2 = Φ_orig / √2 ≠ Φ_orig` (halving
    `|Φ|²` from `1/2` to `1/4`).
(3) In particular, scaling the positive promise boundary `3/5` by `1 / √2` drops it strictly below
    `3/5` (`3 / (5 √2) < 3/5`). -/
theorem erratum_e003_odd_n_ancilla_gadget_scales_forrelation_by_inv_sqrt2 :
    (forrelUnitary 1 [constOne, constOne]) zeroBitstr zeroBitstr = 1 / Real.sqrt 2 ∧
    (forrelUnitary 2 ([constOne, constOne] ++ [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1]))
      zeroBitstr zeroBitstr = 1 / 2 ∧
    (forrelUnitary 2 ([constOne, constOne] ++ [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1]))
      ![0, 1] zeroBitstr = 1 / 2 ∧
    (forrelUnitary 2 ([constOne, constOne] ++ [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1]))
      zeroBitstr zeroBitstr ≠
      (forrelUnitary 1 [constOne, constOne]) zeroBitstr zeroBitstr ∧
    (3 / 5 : ℝ) / Real.sqrt 2 < 3 / 5 := by
  have horig : (forrelUnitary 1 [constOne, constOne]) zeroBitstr zeroBitstr = 1 / Real.sqrt 2 := by
    have hU : forrelUnitary 1 [constOne, constOne] = hadamardMat 1 := by
      simp only [forrelUnitary, phaseOracle_constOne, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hadamardMat 1) (hadamardMat 1), hadamardMat_mul_self, Matrix.one_mul]
    rw [hU]
    unfold hadamardMat
    rw [bitDot_zero_left]
    simp [signPow]
  have hextU : forrelUnitary 2 ([constOne, constOne] ++ [quadCZ 0 1, quadCZ 0 1, quadCZ 0 1]) =
      swapMat2 * hadamardMat 2 := by
    rw [forrelUnitary_append, eq28_two_qubit_gadget]
    have h2 : forrelUnitary 2 [constOne, constOne] = hadamardMat 2 := by
      simp only [forrelUnitary, phaseOracle_constOne, Matrix.mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hadamardMat 2) (hadamardMat 2), hadamardMat_mul_self, Matrix.one_mul]
    rw [h2, Matrix.mul_assoc, hadamardMat_mul_self, Matrix.mul_one]
  have hext_entry : ∀ x : Bitstr 2, (swapMat2 * hadamardMat 2) x zeroBitstr = 1 / 2 := by
    intro x
    rw [Matrix.mul_apply]
    have hinv : ∀ z : Bitstr 2, (x 0 = z 1 ∧ x 1 = z 0) ↔ (z = ![x 1, x 0]) := by
      intro z
      constructor
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> [exact h1.symm; exact h0.symm]
      · intro h; subst h; exact ⟨rfl, rfl⟩
    calc ∑ z : Bitstr 2, swapMat2 x z * hadamardMat 2 z zeroBitstr
        = ∑ z : Bitstr 2, if z = ![x 1, x 0] then hadamardMat 2 z zeroBitstr else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold swapMat2; simp [hinv z]
      _ = hadamardMat 2 ![x 1, x 0] zeroBitstr := by simp
      _ = 1 / 2 := by
          unfold hadamardMat
          rw [bitDot_zero_right]
          have hsq : Real.sqrt ((2 : ℝ) ^ 2) = 2 := by
            rw [show (2 : ℝ) ^ 2 = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]
          rw [hsq]; simp [signPow]
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  refine ⟨horig, ?_, ?_, ?_, ?_⟩
  · rw [hextU]; exact hext_entry zeroBitstr
  · rw [hextU]; exact hext_entry ![0, 1]
  · rw [horig, hextU, hext_entry zeroBitstr]
    intro h
    have hmul : (1 / 2 : ℝ) * Real.sqrt 2 = 1 := by
      have := congrArg (· * Real.sqrt 2) h
      field_simp [ne_of_gt hsqrt2_pos] at this
      linarith
    linarith
  · rw [div_lt_iff₀ hsqrt2_pos]
    nlinarith

/-! ## Section 2: VQC Strict Inequalities & Two-Sample QSVM Dual Optimum (`c002`, `e001`) -/

/-- Two-sample SVM dual objective Eq. (10) (p. 4) for `y₁ = +1, y₂ = -1` and orthogonal unit-norm
samples (`k(x⁺, x⁺) = k(x⁻, x⁻) = 1`, `k(x⁺, x⁻) = 0`), after imposing `α₁ = α₂ = α`. -/
noncomputable def twoSampleDualObj (α : ℝ) : ℝ :=
  (α + α) - (1 / 2) * (α * α * 1 + α * α * 1 - α * α * 0 - α * α * 0)

/-- **Claim `c002` (VQC Eqs. (4)–(8), pp. 3–4; QSVM Dual Eqs. (10)–(13), p. 4)**:
(1) **Exact VQC Strict Separation Threshold**: The VQC decision rule `p_{+1}(x) > (1/2)(1 - b)`
    strictly separates every `Π_+` instance (`p_{+1} ≥ 9/25`) from every `Π_-` instance
    (`p_{+1} ≤ 1/10000`) iff `b ∈ (7/25, 4999/5000)`, which is a nonempty subset of `[-1, 1]`
    (witnessed by `b = 1/2`).
(2) **Exact Two-Sample QSVM Dual Optimum**: Under `y₁ = +1, y₂ = -1`, Eq. (11) forces `α₁ = α₂ = α`;
    for orthogonal unit-norm training samples (`k(x⁺, x⁻) = 0`), the concave dual objective equals
    `2 α - α²`, uniquely maximized on `[0, C]` (`C ≥ 0`) at `α* = min 1 C` (giving `α* = 1`
    whenever `C ≥ 1`). -/
theorem vqc_strict_separation_and_two_sample_qsvm_dual_optimum :
    (∀ b : ℝ,
      ((9 / 25 : ℝ) > (1 / 2) * (1 - b) ∧ (1 / 10000 : ℝ) < (1 / 2) * (1 - b)) ↔
      (7 / 25 < b ∧ b < 4999 / 5000)) ∧
    (∀ b : ℝ, 7 / 25 < b → b < 4999 / 5000 →
      -1 ≤ b ∧ b ≤ 1 ∧
      (∀ p : ℝ, 9 / 25 ≤ p → p > (1 / 2) * (1 - b)) ∧
      (∀ p : ℝ, p ≤ 1 / 10000 → p < (1 / 2) * (1 - b))) ∧
    ((7 / 25 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 4999 / 5000) ∧
    (∀ (α₁ α₂ : ℝ), α₁ * 1 + α₂ * (-1) = 0 ↔ α₁ = α₂) ∧
    (∀ (C : ℝ), 0 ≤ C →
      let α_star := min 1 C
      0 ≤ α_star ∧ α_star ≤ C ∧
      (∀ α : ℝ, twoSampleDualObj α = 2 * α - α ^ 2) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ C → twoSampleDualObj α ≤ twoSampleDualObj α_star) ∧
      (∀ α : ℝ, 0 ≤ α → α ≤ C → twoSampleDualObj α = twoSampleDualObj α_star → α = α_star)) := by
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · intro b; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  · intro b h1 h2
    refine ⟨by linarith, by linarith, fun p hp => by linarith, fun p hp => by linarith⟩
  · intro α₁ α₂; constructor <;> intro h <;> linarith
  · intro C hC
    dsimp only
    have hobj : ∀ α : ℝ, twoSampleDualObj α = 2 * α - α ^ 2 := fun α => by
      unfold twoSampleDualObj; ring
    refine ⟨le_min (by norm_num) hC, min_le_right 1 C, hobj, ?_, ?_⟩
    · intro α hα0 hαC
      rw [hobj, hobj]
      by_cases hC1 : C ≤ 1
      · have hmin : min 1 C = C := min_eq_right hC1
        rw [hmin]
        nlinarith [sq_nonneg (C - α)]
      · have hmin : min 1 C = 1 := min_eq_left (le_of_not_ge hC1)
        rw [hmin]
        nlinarith [sq_nonneg (α - 1)]
    · intro α hα0 hαC heq
      rw [hobj, hobj] at heq
      by_cases hC1 : C ≤ 1
      · have hmin : min 1 C = C := min_eq_right hC1
        rw [hmin] at heq ⊢
        have hfact : (C - α) * (2 - C - α) = 0 := by linarith
        rcases mul_eq_zero.mp hfact with h1 | h2
        · linarith
        · have : α = 1 ∧ C = 1 := by constructor <;> linarith
          linarith
      · have hmin : min 1 C = 1 := min_eq_left (le_of_not_ge hC1)
        rw [hmin] at heq ⊢
        nlinarith [sq_nonneg (α - 1)]

/-- **Confirmed Erratum `e001` (VQC Eq. (7), p. 3)**:
Page 3 states after Eq. (7) that `p_{+1}(x) ≥ 9/25 > (1/2)(1 - b)` holds whenever `b` is chosen
greater than `-7/25` (contradicting p. 4's `b ∈ (7/25, 4999/5000)`). For `b = 0 > -7/25` (and
every `b ∈ (-7/25, 7/25]`), `(1/2)(1 - b) ≥ 9/25`, violating Eq. (7) on boundary positive states
with `p_{+1}(x) = 9/25`. -/
theorem erratum_e001_p3_eq7_minus_seven_twentyfifths_false :
    (-(7 / 25 : ℝ) < 0 ∧ (9 / 25 : ℝ) ≤ (1 / 2) * (1 - 0)) ∧
    (∀ b : ℝ, -(7 / 25 : ℝ) < b → b ≤ 7 / 25 → ¬((9 / 25 : ℝ) > (1 / 2) * (1 - b))) := by
  exact ⟨by norm_num, fun b _ hb hgt => by linarith⟩

/-! ## Section 3: Two-Example Fixed-Axis QSVM Counterexample & Repaired Separation (`e002`, `c003`) -/

/-- Two-example QSVM decision score Eq. (14)–(15) (p. 4):
`α (k(x⁺, s) - k(x⁻, s)) + b`. -/
noncomputable def twoExampleQSVMScore (n : ℕ) (x_pos x_neg s : List (Bitstr n → ℝ)) (α b : ℝ) : ℝ :=
  α * (forrelKernel n x_pos s - forrelKernel n x_neg s) + b

/-- **Confirmed Erratum `e002` (Two-Example QSVM Eq. (17), p. 4)**:
Page 4 claims for any negative test instance `s ∈ Π_-` (`|⟨0^n|U_{F(s)}|0^n⟩|² ≤ 1/10000`) that
`|⟨z|U_{F(s)}|0^n⟩|² ≥ 9999/10000` *"for any `z ≠ 0^n`"*, conflating a single basis probability with
the sum over all `2^n - 1` nonzero bitstrings. For EVERY `n ≥ 3` and `k = 5`, taking `x⁺ = posSample n`,
`x⁻ = negSample n 0` (`|z⟩ = |e_0⟩`), and negative test instance `s_- = negSample n 1` (`|e_1⟩`,
using the cancelling cubic pair and distinct final linear phase flip `Z_1`):
(1) `s_-` is a valid `Π_-` instance (`k(x⁺, s_-) = |⟨0^n|e_1⟩|² = 0 ≤ 1/10000`),
(2) `k(x⁻, s_-) = |⟨e_0|e_1⟩|² = 0 < 9999/10000`, directly refuting Eq. (17),
(3) for every `α > 0` and every `b ∈ (7 α / 25, 4999 α / 5000)`, Eq. (15)'s QSVM decision score is
    strictly positive (`= b > 0`), misclassifying `s_-` as `+1`, and
(4) NO `(α, b)` with `α ≥ 0` can simultaneously assign a positive score to a boundary positive
    state `(p_0, p_z) = (9/25, 16/25)` and a negative score to `s_-` `(0, 0)`. -/
theorem erratum_e002_eq17_two_example_qsvm_fixed_axis_false :
    (∀ {n : ℕ} (hn : 3 ≤ n),
      let j₀ : Fin n := ⟨0, by omega⟩
      let j₁ : Fin n := ⟨1, by omega⟩
      let x_pos := posSample n hn
      let x_neg := negSample n hn j₀
      let s_neg := negSample n hn j₁
      forrelKernel n x_pos s_neg = 0 ∧
      forrelKernel n x_neg s_neg = 0 ∧
      forrelKernel n x_neg s_neg < 9999 / 10000 ∧
      (∀ {α b : ℝ}, 0 < α → 7 * α / 25 < b → b < 4999 * α / 5000 →
        0 < twoExampleQSVMScore n x_pos x_neg s_neg α b)) ∧
    (∀ (α b : ℝ), 0 ≤ α →
      ¬(0 < α * (9 / 25 - 16 / 25) + b ∧ α * (0 - 0) + b < 0)) := by
  constructor
  · intro n hn
    dsimp only
    set j₀ : Fin n := ⟨0, by omega⟩
    set j₁ : Fin n := ⟨1, by omega⟩
    have hjne : j₀ ≠ j₁ := by
      intro h; have := congrArg Fin.val h; simp [j₀, j₁] at this
    have hbit_ne : singleBit j₀ ≠ singleBit j₁ := by
      intro h
      have h0 := congrFun h j₀
      simp [singleBit, hjne] at h0
    have h0_ne : (zeroBitstr : Bitstr n) ≠ singleBit j₁ := by
      intro h
      have h1 := congrFun h j₁
      simp [zeroBitstr, singleBit] at h1
    have hposU := posSample_unitary_eq_one n hn
    have hneg0 : ∀ x, (forrelUnitary n (negSample n hn j₀)) x zeroBitstr =
        if x = singleBit j₀ then 1 else 0 := fun x => by
      rw [negSample_unitary_eq_x]; exact hadamard_linearZ_hadamard_col0 j₀ x
    have hneg1 : ∀ x, (forrelUnitary n (negSample n hn j₁)) x zeroBitstr =
        if x = singleBit j₁ then 1 else 0 := fun x => by
      rw [negSample_unitary_eq_x]; exact hadamard_linearZ_hadamard_col0 j₁ x
    have hk_pos : forrelKernel n (posSample n hn) (negSample n hn j₁) = 0 := by
      unfold forrelKernel
      simp [hposU, hneg1, Matrix.one_apply, h0_ne.symm]
    have hk_neg : forrelKernel n (negSample n hn j₀) (negSample n hn j₁) = 0 := by
      unfold forrelKernel
      simp [hneg0, hneg1, hbit_ne.symm]
    refine ⟨hk_pos, hk_neg, by rw [hk_neg]; norm_num, ?_⟩
    intro α b hα hb1 _
    unfold twoExampleQSVMScore
    rw [hk_pos, hk_neg]
    linarith
  · intro α b hα ⟨h1, h2⟩
    linarith

/-- Projected 1-qubit binary-outcome kernel `k'(p, q) = p q + (1 - p)(1 - q)` (equivalently
`n = 1` where `2^n - 1 = 1` so `|⟨z|ψ⟩|² = 1 - p_0` holds identically). -/
def binaryOutcomeKernel (p q : ℝ) : ℝ :=
  p * q + (1 - p) * (1 - q)

/-- **Claim `c003` (Repaired Existential QSVM Expressiveness for `k`-Forrelation, p. 4)**:
Distinguishes the invalid fixed-`z` two-example proof (`e002`) from valid QSVM separation of
`k`-Forrelation:
(1) **Repaired 2-Example Projected Binary-Outcome Kernel**: Using `k'(p_0(x), p_0(y)) =
    p_0(x) p_0(y) + (1 - p_0(x))(1 - p_0(y))` (equivalently `n = 1` or a 1-qubit ancilla readout
    encoding `√p_0 |0⟩ + √(1 - p_0) |1⟩`), `x⁺` (`p_0 = 1`) and `x⁻` (`p_0 = 0`) are orthogonal
    unit-norm samples (`k'(1, 1) = k'(0, 0) = 1`, `k'(1, 0) = 0`), and the two-example QSVM score
    `α (k'(1, p_0) - k'(0, p_0)) + b = α (2 p_0 - 1) + b` strictly separates ALL `Π_+` (`p_0 ≥ 9/25`)
    from ALL `Π_-` (`p_0 ≤ 1/10000`) for every `α > 0` and `b ∈ (7 α / 25, 4999 α / 5000)`.
(2) **Unmodified `n`-Qubit Fidelity Kernel via Full Nonzero-Basis Dual (`2^n` Examples)**: For any
    `n ≥ 1` and normalized state `p : Bitstr n → ℝ` (`∑_x p x = 1`), placing dual weight `+α` on
    `|0^n⟩` and `-α / (2^n - 1)` on each of the `2^n - 1` nonzero basis states `z ≠ 0^n` satisfies
    the dual balance constraint `α - ∑_{z ≠ 0^n} α / (2^n - 1) = 0` and yields the exact score
    `α (p 0^n - (1 - p 0^n) / (2^n - 1)) + b`, which strictly separates all `p 0^n ≥ 9/25` from
    all `p 0^n ≤ 1/10000` whenever `b` lies in the nonempty open interval
    `(α (16 / (25 (2^n - 1)) - 9/25), α (9999 / (10000 (2^n - 1)) - 1/10000))`. -/
theorem repaired_existential_qsvm_forrelation_separation :
    (binaryOutcomeKernel 1 1 = 1 ∧
     binaryOutcomeKernel 0 0 = 1 ∧
     binaryOutcomeKernel 1 0 = 0 ∧
     ∀ {α b : ℝ}, 0 < α → 7 * α / 25 < b → b < 4999 * α / 5000 →
       (∀ p : ℝ, 9 / 25 ≤ p → 0 < α * (binaryOutcomeKernel 1 p - binaryOutcomeKernel 0 p) + b) ∧
       (∀ p : ℝ, p ≤ 1 / 10000 → α * (binaryOutcomeKernel 1 p - binaryOutcomeKernel 0 p) + b < 0)) ∧
    (∀ {n : ℕ}, 1 ≤ n →
      let M : ℝ := (2 : ℝ) ^ n - 1
      0 < M ∧
      (∀ (α : ℝ), α - ∑ _z ∈ Finset.univ.erase (zeroBitstr (n := n)), (α / M) = 0) ∧
      (∀ (p : Bitstr n → ℝ), (∑ x : Bitstr n, p x) = 1 →
        ∀ (α b : ℝ),
          α * p zeroBitstr - (∑ z ∈ Finset.univ.erase (zeroBitstr (n := n)), (α / M) * p z) + b =
            α * (p zeroBitstr - (1 - p zeroBitstr) / M) + b) ∧
      (∀ {α b : ℝ}, 0 < α →
        α * ((16 / 25) / M - 9 / 25) < b →
        b < α * ((9999 / 10000) / M - 1 / 10000) →
        (∀ p : ℝ, 9 / 25 ≤ p → 0 < α * (p - (1 - p) / M) + b) ∧
        (∀ p : ℝ, p ≤ 1 / 10000 → α * (p - (1 - p) / M) + b < 0)) ∧
      (∀ {α : ℝ}, 0 < α →
        α * ((16 / 25) / M - 9 / 25) < α * ((9999 / 10000) / M - 1 / 10000))) := by
  constructor
  · refine ⟨by unfold binaryOutcomeKernel; norm_num, by unfold binaryOutcomeKernel; norm_num,
      by unfold binaryOutcomeKernel; norm_num, ?_⟩
    intro α b hα hb1 hb2
    constructor
    · intro p hp
      unfold binaryOutcomeKernel
      nlinarith
    · intro p hp
      unfold binaryOutcomeKernel
      nlinarith
  · intro n hn
    dsimp only
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have hnat : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      exact_mod_cast hnat
    have hMpos : (0 : ℝ) < (2 : ℝ) ^ n - 1 := by linarith
    have hcard : ((Finset.univ.erase (zeroBitstr (n := n))).card : ℝ) = (2 : ℝ) ^ n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
      have h1le : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
      rw [Nat.cast_sub h1le]
      push_cast
      rfl
    refine ⟨hMpos, ?_, ?_, ?_, ?_⟩
    · intro α
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      field_simp [ne_of_gt hMpos]
      ring
    · intro p hp α b
      have hrem : ∑ z ∈ Finset.univ.erase (zeroBitstr (n := n)), p z = 1 - p zeroBitstr := by
        have hadd := Finset.add_sum_erase Finset.univ p (Finset.mem_univ (zeroBitstr (n := n)))
        linarith
      rw [← Finset.mul_sum, hrem]
      ring
    · intro α b hα hb1 hb2
      have hdiv_mono : ∀ {x y : ℝ}, x ≤ y → x / ((2 : ℝ) ^ n - 1) ≤ y / ((2 : ℝ) ^ n - 1) :=
        fun hxy => div_le_div_of_nonneg_right hxy (le_of_lt hMpos)
      constructor
      · intro p hp
        have hsub : (1 - p) / ((2 : ℝ) ^ n - 1) ≤ (16 / 25) / ((2 : ℝ) ^ n - 1) :=
          hdiv_mono (by linarith)
        nlinarith
      · intro p hp
        have hsub : (9999 / 10000) / ((2 : ℝ) ^ n - 1) ≤ (1 - p) / ((2 : ℝ) ^ n - 1) :=
          hdiv_mono (by linarith)
        nlinarith
    · intro α hα
      have hMne : (2 : ℝ) ^ n - 1 ≠ 0 := ne_of_gt hMpos
      have hgap : (16 / 25 : ℝ) / ((2 : ℝ) ^ n - 1) - 9 / 25 <
          (9999 / 10000) / ((2 : ℝ) ^ n - 1) - 1 / 10000 := by
        have h1 : (16 / 25 : ℝ) / ((2 : ℝ) ^ n - 1) < (9999 / 10000) / ((2 : ℝ) ^ n - 1) :=
          div_lt_div_of_pos_right (by norm_num) hMpos
        linarith
      exact mul_lt_mul_of_pos_left hgap hα

end QatlibQuantumMachineLearning.Papers.UnivVQCQSVM22
