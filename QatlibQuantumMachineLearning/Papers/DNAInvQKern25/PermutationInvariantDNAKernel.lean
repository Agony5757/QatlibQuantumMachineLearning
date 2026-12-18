/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic

/-!
# Permutation-Invariant Quantum Kernel for DNA Sequences (`DNAInvQKern25`)

Formalization and source-level mathematical audit of:
Chenyu Shi, Gabriele Leoni, Mauro Petrillo, Antonio Puertas Gallardo, and Hao Wang,
*Compare Similarities Between DNA Sequences Using Permutation-Invariant Quantum Kernel*,
`arXiv:2503.05465v3` (2 Dec 2025).

## Contents

1. **Abstract EDM Metric, Pairwise Transposition Bounds & Eq. (2) Audit (`c001` + `e001`)**:
   - Exact abstract Edit Distance with Move operations (`OneEdmStep`, `EdmPath`, `edmDist`) on
     finite strings over an arbitrary alphabet (`insert`, `delete`, `subst`, contiguous substring
     `move`), proving all metric axioms, adjacent transposition cost `≤ 1` (`|D_E(x,y) -
     D_E(Π_{i,i+1}(x), Π_{i,i+1}(y))| ≤ 2`), and repaired general transposition cost `≤ 2`
     (`|D_E(x,y) - D_E(Π_{ij}(x), Π_{ij}(y))| ≤ 4`):
     `edm_metric_and_repaired_swap_insensitivity`.
   - Confirmed counterexample `erratum_e001_edm_one_move_and_eq2_counterexample` refuting both
     the one-move premise in Section 2.3 p. 4 (`D_E([A, T, G], [G, T, A]) = 2 > 1`) and
     Equation (2) itself (`|D_E(x, y) - D_E(Π_{ij}(x), Π_{ij}(y))| ≤ 2`) on the 12-base DNA
     pair `x = GATCAGCTGCTG`, `y = GCTGCTATCAGG`, `Π_{2,4}` (`D_E(x, y) = 1` vs.
     `D_E(Π_{2,4}(x), Π_{2,4}(y)) ≥ 4`, proved unconditionally via the 3-new-bigrams-per-step
     invariant).

2. **SIC-POVM Nucleotide Encoding, Equiangular Overlaps & Fig. 4 Audit (`c002` + `e002`)**:
   - Repaired single-qubit encoding `encodeGate` with `α* = arccos(-1/3)` preparing the exact
     Table 1 SIC-POVM tetrahedron states with pairwise equiangularity
     `|⟨ψ_a | ψ_b⟩|² = if a = b then 1 else 1/3`:
     `sic_povm_equiangular_encoding_and_repaired_circuit`.
   - Confirmed counterexample `erratum_e002_fig4_bloch_angle_breaks_equiangularity` refuting
     Figure 4 (p. 6)'s printed angle `α = arccos(-1/√3)`: it yields
     `|⟨A | T_fig4⟩|² = (1 - 1/√3)/2 < 1/3` and `|⟨T_fig4 | G_fig4⟩|² = 1/2 ≠ |⟨A | T_fig4⟩|²`,
     breaking both Table 1 state fidelity and pairwise mutual equality.

3. **Tensor Covariance, Permutation-Invariant Layers & Multi-Layer Re-Uploading Kernel (`c003`)**:
   - Exact tensor covariance `V(Π(x)) = U_Π V(x) U_Πᴴ` for all `Π ∈ S_n`, permutation invariance
     of `R_y(θ₁)^{⊗ n}`, `R_z(θ₂)^{⊗ n}`, `R_{NX}(θ₃) = exp(-i (θ₃/2) X^{⊗ n})`, and their
     product `paramLayer`, exact kernel Frobenius-trace identity `K_θ(x, y) = |⟨0| W(y)ᴴ W(x) |0⟩|²
     = Tr(ρ_θ(x) ρ_θ(y)) ∈ [0, 1]`, symmetry, unit diagonal, Gram PSDness, and exact permutation
     invariance `K_θ(Π(x), Π(y)) = K_θ(x, y)` for both single-layer (Eq. (7)) and arbitrary
     `L`-layer data re-uploading circuits (Fig. 6):
     `tensor_covariance_and_reuploading_kernel_invariance`.

4. **Algebraic `R_{NX}` Compilation, Elementary Gate Count & Hoeffding Shot Complexity (`c004`)**:
   - Exact Hadamard conjugation `H^{⊗ n} R_{NZ}(θ) H^{⊗ n} = R_{NX}(θ)`, exact elementary gate
     bound `≤ 16 L n` and `3 L` trainable parameters for word length `n` and `L` re-uploading
     layers, unbiased Bernoulli shot estimator on `Fin M → Bool`, exact two-sided Hoeffding tail
     `Pr(|K̂ - K_θ| > ε) ≤ 2 exp(-2 M ε²)`, shot complexity `M ≥ log(2/δ) / (2 ε²)`, and total
     elementary gate budget `≤ 16 M L n`:
     `reuploading_gate_and_hoeffding_shot_complexity`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.DNAInvQKern25

open scoped BigOperators Matrix ComplexOrder
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open QatlibQuantumMachineLearning.Concepts.Probability

/-! ## Section 1: Abstract EDM Metric, Swap Bounds & Eq. (2) Counterexample (`c001`, `e001`) -/

/-- The four DNA nucleotide bases (`A, T, G, C`). -/
inductive Base where
  | A | T | G | C
  deriving DecidableEq, Repr

instance : Fintype Base where
  elems := {.A, .T, .G, .C}
  complete := by
    intro b
    cases b <;> simp

/-- Single-step edit operation in Edit Distance with Move operations (EDM):
single-character insertion, deletion, substitution, or contiguous substring move. -/
inductive OneEdmStep {α : Type*} : List α → List α → Prop where
  | insert (p q : List α) (c : α) :
      OneEdmStep (p ++ q) (p ++ c :: q)
  | delete (p q : List α) (c : α) :
      OneEdmStep (p ++ c :: q) (p ++ q)
  | subst (p q : List α) (c c' : α) :
      OneEdmStep (p ++ c :: q) (p ++ c' :: q)
  | move (p m q r₁ r₂ : List α) (h : p ++ q = r₁ ++ r₂) :
      OneEdmStep (p ++ m ++ q) (r₁ ++ m ++ r₂)

/-- `EdmPath k u v` means `v` is reachable from `u` in exactly `k` EDM steps. -/
inductive EdmPath {α : Type*} : ℕ → List α → List α → Prop where
  | refl (u : List α) : EdmPath 0 u u
  | step {k : ℕ} {u v w : List α} :
      OneEdmStep u v → EdmPath k v w → EdmPath (k + 1) u w

private theorem oneEdmStep_symm {α : Type*} {u v : List α} (h : OneEdmStep u v) :
    OneEdmStep v u := by
  cases h with
  | insert p q c => exact OneEdmStep.delete p q c
  | delete p q c => exact OneEdmStep.insert p q c
  | subst p q c c' => exact OneEdmStep.subst p q c' c
  | move p m q r₁ r₂ h => exact OneEdmStep.move r₁ m r₂ p q h.symm

private theorem edmPath_trans {α : Type*} {k m : ℕ} {u v w : List α}
    (h1 : EdmPath k u v) (h2 : EdmPath m v w) : EdmPath (k + m) u w := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    have h := EdmPath.step hs (ih h2)
    simpa [Nat.succ_add] using h

private theorem edmPath_symm {α : Type*} {k : ℕ} {u v : List α} (h : EdmPath k u v) :
    EdmPath k v u := by
  induction h with
  | refl u => exact EdmPath.refl u
  | step hs _ ih =>
    have h1 : EdmPath 1 _ _ := EdmPath.step (oneEdmStep_symm hs) (EdmPath.refl _)
    simpa [Nat.add_comm] using edmPath_trans ih h1

private theorem edmPath_to_nil {α : Type*} (u : List α) : EdmPath u.length u [] := by
  induction u with
  | nil => exact EdmPath.refl []
  | cons c t ih =>
    have hs : OneEdmStep (c :: t) t := by
      simpa using OneEdmStep.delete [] t c
    simpa [List.length_cons] using EdmPath.step hs ih

/-- Every pair of finite lists is connected by an EDM path of length at most `u.length + v.length`. -/
theorem edmPath_exists {α : Type*} (u v : List α) : ∃ k, EdmPath k u v :=
  ⟨u.length + v.length, edmPath_trans (edmPath_to_nil u) (edmPath_symm (edmPath_to_nil v))⟩

/-- Exact Edit Distance with Move operations (`D_E`) on finite lists over `α`. -/
noncomputable def edmDist {α : Type*} (u v : List α) : ℕ :=
  open Classical in Nat.find (edmPath_exists u v)

/-- Adjacent symbol pairs (directed bigrams) of a list. -/
def bigrams {α : Type*} : List α → List (α × α)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: bigrams (b :: t)

/-- At most one boundary bigram created by concatenating `a` and `b`. -/
def seam {α : Type*} (a b : List α) : List (α × α) :=
  match a.getLast?, b.head? with
  | some x, some y => [(x, y)]
  | _, _ => []

/-- Pairwise swap `Π_{ij}` of list entries at 0-based positions `i` and `j`. -/
def swapList {α : Type*} (l : List α) (i j : ℕ) : List α :=
  if hi : i < l.length then
    if hj : j < l.length then
      (l.set i l[j]).set j l[i]
    else l
  else l

private theorem edmDist_spec {α : Type*} (u v : List α) : EdmPath (edmDist u v) u v := by
  classical
  exact Nat.find_spec (edmPath_exists u v)

private theorem edmDist_le_of_path {α : Type*} {k : ℕ} {u v : List α} (h : EdmPath k u v) :
    edmDist u v ≤ k := by
  classical
  exact Nat.find_min' (edmPath_exists u v) h

private theorem edmDist_eq_zero_iff {α : Type*} (u v : List α) : edmDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    have hp := edmDist_spec u v
    rw [h] at hp
    cases hp
    rfl
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (edmDist_le_of_path (EdmPath.refl u))

private theorem edmDist_symm {α : Type*} (u v : List α) : edmDist u v = edmDist v u := by
  apply le_antisymm
  · exact edmDist_le_of_path (edmPath_symm (edmDist_spec v u))
  · exact edmDist_le_of_path (edmPath_symm (edmDist_spec u v))

private theorem edmDist_triangle {α : Type*} (u v w : List α) :
    edmDist u w ≤ edmDist u v + edmDist v w :=
  edmDist_le_of_path (edmPath_trans (edmDist_spec u v) (edmDist_spec v w))

private theorem swapList_comm {α : Type*} (l : List α) (i j : ℕ) :
    swapList l i j = swapList l j i := by
  unfold swapList
  by_cases hi : i < l.length
  · by_cases hj : j < l.length
    · simp only [hi, hj, dite_true]
      by_cases hij : i = j
      · subst hij; rfl
      · exact List.set_comm l[j] l[i] hij
    · simp [hi, hj]
  · simp [hi]

private theorem swapList_decomp {α : Type*} (l : List α) {i j : ℕ}
    (hij : i < j) (hj : j < l.length) :
    ∃ (p mid q : List α) (a b : α),
      p.length = i ∧
      mid.length = j - i - 1 ∧
      l = p ++ a :: (mid ++ b :: q) ∧
      swapList l i j = p ++ b :: (mid ++ a :: q) := by
  have hi : i < l.length := lt_trans hij hj
  set p := l.take i
  set mid := (l.drop (i + 1)).take (j - i - 1)
  set q := l.drop (j + 1)
  have hp : p.length = i := List.length_take_of_le (le_of_lt hi)
  have hm : mid.length = j - i - 1 := by
    rw [List.length_take_of_le]; rw [List.length_drop]; omega
  have hq : q.length = l.length - (j + 1) := List.length_drop
  have hl_eq : l = p ++ l[i] :: (mid ++ l[j] :: q) := by
    have h1 : l = p ++ l[i] :: l.drop (i + 1) := by
      have ht := (List.take_append_drop i l).symm
      rw [List.drop_eq_getElem_cons hi] at ht; exact ht
    have h2 : l.drop (i + 1) = mid ++ l[j] :: q := by
      have hlen : j - i - 1 < (l.drop (i + 1)).length := by rw [List.length_drop]; omega
      have ht := (List.take_append_drop (j - i - 1) (l.drop (i + 1))).symm
      have hd := List.drop_eq_getElem_cons hlen
      rw [hd] at ht
      rw [List.getElem_drop, List.drop_drop] at ht
      have hidx1 : i + 1 + (j - i - 1) = j := by omega
      have hidx2 : i + 1 + (j - i - 1 + 1) = j + 1 := by omega
      simpa [mid, q, hidx1, hidx2] using ht
    conv_lhs => rw [h1, h2]
  refine ⟨p, mid, q, l[i], l[j], hp, hm, hl_eq, ?_⟩
  set a := l[i]
  set b := l[j]
  unfold swapList
  simp only [hi, hj, dite_true]
  apply List.ext_getElem
  · simp [hp, hm, hq]; omega
  · intro k hk1 hk2
    have hkl : k < l.length := by simpa using hk1
    by_cases hkj : k = j
    · subst hkj
      rw [List.getElem_set_self]
      rw [List.getElem_append_right (by omega)]
      have hk' : k - p.length = (k - i - 1) + 1 := by omega
      simp only [hk', List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      have hk'' : k - i - 1 - mid.length = 0 := by omega
      simp [hk'']; rfl
    · rw [List.getElem_set_ne (Ne.symm hkj)]
      by_cases hki : k = i
      · subst hki
        rw [List.getElem_set_self]
        rw [List.getElem_append_right (by omega)]
        simp [hp]; rfl
      · rw [List.getElem_set_ne (Ne.symm hki)]
        have hget : l[k]'hkl =
            (p ++ a :: (mid ++ b :: q))[k]'(by simpa [← hl_eq] using hkl) := by
          simp [← hl_eq]
        rw [hget]
        by_cases hlt_i : k < i
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have hk_pos : ∃ d, k - p.length = d + 1 := ⟨k - i - 1, by omega⟩
          rcases hk_pos with ⟨d, hd⟩
          simp only [hd, List.getElem_cons_succ]
          by_cases hlt_j : k < j
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hd_pos : ∃ e, d - mid.length = e + 1 := ⟨k - j - 1, by omega⟩
            rcases hd_pos with ⟨e, he⟩
            simp [he]

private theorem edmDist_swap_adj_le_one {α : Type*} (l : List α) (i : ℕ) :
    edmDist l (swapList l i (i + 1)) ≤ 1 := by
  by_cases hj : i + 1 < l.length
  · obtain ⟨p, mid, q, a, b, _, hmid, hl, hsw⟩ := swapList_decomp l (Nat.lt_succ_self i) hj
    have hmnil : mid = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hmnil
    have hs : OneEdmStep (p ++ [a] ++ (b :: q)) ((p ++ [b]) ++ [a] ++ q) :=
      OneEdmStep.move p [a] (b :: q) (p ++ [b]) q (by simp)
    have hs' : OneEdmStep l (swapList l i (i + 1)) := by
      rw [hsw, hl]
      simpa [List.append_assoc] using hs
    exact edmDist_le_of_path (EdmPath.step hs' (EdmPath.refl _))
  · have hsame : swapList l i (i + 1) = l := by unfold swapList; simp [hj]
    rw [hsame, (edmDist_eq_zero_iff l l).mpr rfl]
    omega

private theorem edmDist_swap_le_two {α : Type*} (l : List α) (i j : ℕ) :
    edmDist l (swapList l i j) ≤ 2 := by
  have hlt : ∀ {i j : ℕ}, i < j → edmDist l (swapList l i j) ≤ 2 := by
    intro i j hij
    by_cases hj : j < l.length
    · obtain ⟨p, mid, q, a, b, _, _, hl, hsw⟩ := swapList_decomp l hij hj
      -- Two pure contiguous substring moves: move [a] past (mid ++ [b]), then move [b] before mid.
      have hstep1 : OneEdmStep (p ++ [a] ++ (mid ++ b :: q))
          ((p ++ mid ++ [b]) ++ [a] ++ q) :=
        OneEdmStep.move p [a] (mid ++ b :: q) (p ++ mid ++ [b]) q (by simp [List.append_assoc])
      have hstep2 : OneEdmStep ((p ++ mid) ++ [b] ++ (a :: q))
          (p ++ [b] ++ (mid ++ a :: q)) :=
        OneEdmStep.move (p ++ mid) [b] (a :: q) p (mid ++ a :: q) (by simp [List.append_assoc])
      have hstep1' : OneEdmStep l ((p ++ mid) ++ [b] ++ (a :: q)) := by
        simpa [hl, List.append_assoc] using hstep1
      have hstep2' : OneEdmStep ((p ++ mid) ++ [b] ++ (a :: q)) (swapList l i j) := by
        simpa [hsw, List.append_assoc] using hstep2
      exact edmDist_le_of_path (EdmPath.step hstep1' (EdmPath.step hstep2' (EdmPath.refl _)))
    · have hsame : swapList l i j = l := by unfold swapList; simp [hj]
      rw [hsame, (edmDist_eq_zero_iff l l).mpr rfl]
      omega
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij
  · have hsame : swapList l i i = l := by
      unfold swapList
      by_cases hi : i < l.length
      · simp [hi]
      · simp [hi]
    rw [hsame, (edmDist_eq_zero_iff l l).mpr rfl]
    omega
  · rw [swapList_comm]
    exact hlt hji

/-- **Claim `c001` (§§2.2–2.3, Eq. (2) repaired)**:
`edmDist` is a metric on finite strings over any alphabet; adjacent transpositions `Π_{i, i+1}`
cost at most `1` move and therefore satisfy Equation (2) (`|D_E(x, y) - D_E(Π_{i,i+1}(x),
Π_{i,i+1}(y))| ≤ 2`); and general transpositions `Π_{ij}` cost at most `2` moves, yielding the
repaired universal pairwise permutation insensitivity bound
`|D_E(x, y) - D_E(Π_{ij}(x), Π_{ij}(y))| ≤ 4`. -/
theorem edm_metric_and_repaired_swap_insensitivity :
    (∀ {α : Type*} (u v w : List α),
      (edmDist u v = 0 ↔ u = v) ∧
      edmDist u v = edmDist v u ∧
      edmDist u w ≤ edmDist u v + edmDist v w) ∧
    (∀ {α : Type*} (x y : List α) (i : ℕ),
      edmDist x (swapList x i (i + 1)) ≤ 1 ∧
      |(edmDist x y : ℤ) - (edmDist (swapList x i (i + 1)) (swapList y i (i + 1)) : ℤ)| ≤ 2) ∧
    (∀ {α : Type*} (x y : List α) (i j : ℕ),
      edmDist x (swapList x i j) ≤ 2 ∧
      |(edmDist x y : ℤ) - (edmDist (swapList x i j) (swapList y i j) : ℤ)| ≤ 4) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α u v w
    exact ⟨edmDist_eq_zero_iff u v, edmDist_symm u v, edmDist_triangle u v w⟩
  · intro α x y i
    have hx := edmDist_swap_adj_le_one x i
    have hy := edmDist_swap_adj_le_one y i
    refine ⟨hx, ?_⟩
    have h1 : edmDist x y ≤ edmDist x (swapList x i (i + 1)) +
        (edmDist (swapList x i (i + 1)) (swapList y i (i + 1)) +
         edmDist (swapList y i (i + 1)) y) :=
      le_trans (edmDist_triangle x (swapList x i (i + 1)) y)
        (Nat.add_le_add_left (edmDist_triangle _ (swapList y i (i + 1)) y) _)
    have h2 : edmDist (swapList x i (i + 1)) (swapList y i (i + 1)) ≤
        edmDist (swapList x i (i + 1)) x +
        (edmDist x y + edmDist y (swapList y i (i + 1))) :=
      le_trans (edmDist_triangle _ x _)
        (Nat.add_le_add_left (edmDist_triangle x y _) _)
    rw [edmDist_symm (swapList y i (i + 1)) y] at h1
    rw [edmDist_symm (swapList x i (i + 1)) x] at h2
    rw [abs_le]
    omega
  · intro α x y i j
    have hx := edmDist_swap_le_two x i j
    have hy := edmDist_swap_le_two y i j
    refine ⟨hx, ?_⟩
    have h1 : edmDist x y ≤ edmDist x (swapList x i j) +
        (edmDist (swapList x i j) (swapList y i j) +
         edmDist (swapList y i j) y) :=
      le_trans (edmDist_triangle x (swapList x i j) y)
        (Nat.add_le_add_left (edmDist_triangle _ (swapList y i j) y) _)
    have h2 : edmDist (swapList x i j) (swapList y i j) ≤
        edmDist (swapList x i j) x +
        (edmDist x y + edmDist y (swapList y i j)) :=
      le_trans (edmDist_triangle _ x _)
        (Nat.add_le_add_left (edmDist_triangle x y _) _)
    rw [edmDist_symm (swapList y i j) y] at h1
    rw [edmDist_symm (swapList x i j) x] at h2
    rw [abs_le]
    omega

-- Bigram lower-bound machinery for Erratum e001

private theorem bigrams_append_subset {α : Type*} (a b : List α) :
    ∀ x ∈ bigrams (a ++ b), x ∈ bigrams a ∨ x ∈ bigrams b ∨ x ∈ seam a b := by
  induction a with
  | nil =>
    intro x hx
    exact Or.inr (Or.inl hx)
  | cons u t ih =>
    cases t with
    | nil =>
      cases b with
      | nil => intro x hx; cases hx
      | cons v s =>
        intro x hx
        simp only [List.cons_append, List.nil_append, bigrams, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inr (Or.inr (by simp [seam]))
        · exact Or.inr (Or.inl hx)
    | cons w t' =>
      intro x hx
      simp only [List.cons_append, bigrams, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl (by simp [bigrams])
      · rcases ih x hx with h1 | h2 | h3
        · exact Or.inl (by simp [bigrams, h1])
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ?_)
          simpa [seam] using h3

private theorem bigrams_subset_append_left {α : Type*} (a b : List α) :
    ∀ x ∈ bigrams a, x ∈ bigrams (a ++ b) := by
  induction a with
  | nil => intro x hx; cases hx
  | cons u t ih =>
    cases t with
    | nil => intro x hx; cases hx
    | cons w t' =>
      intro x hx
      simp only [bigrams, List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [bigrams]
      · simp only [List.cons_append, bigrams, List.mem_cons]
        exact Or.inr (ih x hx)

private theorem bigrams_subset_append_right {α : Type*} (a b : List α) :
    ∀ x ∈ bigrams b, x ∈ bigrams (a ++ b) := by
  induction a with
  | nil => intro x hx; exact hx
  | cons u t ih =>
    cases t with
    | nil =>
      cases b with
      | nil => intro x hx; cases hx
      | cons v s =>
        intro x hx
        simp [bigrams, hx]
    | cons w t' =>
      intro x hx
      simp only [List.cons_append, bigrams, List.mem_cons]
      exact Or.inr (ih x hx)

private theorem seam_toFinset_card_le_one {α : Type*} [DecidableEq α] (a b : List α) :
    (seam a b).toFinset.card ≤ 1 := by
  unfold seam
  cases a.getLast? <;> cases b.head? <;> simp

private theorem oneEdmStep_bigrams_sdiff_card_le {α : Type*} [DecidableEq α]
    {u v : List α} (h : OneEdmStep u v) :
    ((bigrams v).toFinset \ (bigrams u).toFinset).card ≤ 3 := by
  cases h with
  | insert p q c =>
    have hsub : (bigrams (p ++ c :: q)).toFinset \ (bigrams (p ++ q)).toFinset ⊆
        (seam p (c :: q)).toFinset ∪ (seam [c] q).toFinset := by
      intro x hx
      simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_union] at hx ⊢
      rcases bigrams_append_subset p (c :: q) x hx.1 with hp | hcq | hs1
      · exact False.elim (hx.2 (bigrams_subset_append_left p q x hp))
      · have hcq' : x ∈ bigrams ([c] ++ q) := hcq
        rcases bigrams_append_subset [c] q x hcq' with hc | hq | hs2
        · cases hc
        · exact False.elim (hx.2 (bigrams_subset_append_right p q x hq))
        · exact Or.inr hs2
      · exact Or.inl hs1
    calc
      ((bigrams (p ++ c :: q)).toFinset \ (bigrams (p ++ q)).toFinset).card
          ≤ ((seam p (c :: q)).toFinset ∪ (seam [c] q).toFinset).card := Finset.card_le_card hsub
      _ ≤ (seam p (c :: q)).toFinset.card + (seam [c] q).toFinset.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (seam_toFinset_card_le_one _ _) (seam_toFinset_card_le_one _ _)
      _ ≤ 3 := by omega
  | delete p q c =>
    have hsub : (bigrams (p ++ q)).toFinset \ (bigrams (p ++ c :: q)).toFinset ⊆
        (seam p q).toFinset := by
      intro x hx
      simp only [Finset.mem_sdiff, List.mem_toFinset] at hx ⊢
      rcases bigrams_append_subset p q x hx.1 with hp | hq | hs
      · exact False.elim (hx.2 (bigrams_subset_append_left p (c :: q) x hp))
      · have hq' : x ∈ bigrams (c :: q) := bigrams_subset_append_right [c] q x hq
        exact False.elim (hx.2 (bigrams_subset_append_right p (c :: q) x hq'))
      · exact hs
    calc
      ((bigrams (p ++ q)).toFinset \ (bigrams (p ++ c :: q)).toFinset).card
          ≤ (seam p q).toFinset.card := Finset.card_le_card hsub
      _ ≤ 1 := seam_toFinset_card_le_one _ _
      _ ≤ 3 := by omega
  | subst p q c c' =>
    have hsub : (bigrams (p ++ c' :: q)).toFinset \ (bigrams (p ++ c :: q)).toFinset ⊆
        (seam p (c' :: q)).toFinset ∪ (seam [c'] q).toFinset := by
      intro x hx
      simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_union] at hx ⊢
      rcases bigrams_append_subset p (c' :: q) x hx.1 with hp | hcq | hs1
      · exact False.elim (hx.2 (bigrams_subset_append_left p (c :: q) x hp))
      · have hcq' : x ∈ bigrams ([c'] ++ q) := hcq
        rcases bigrams_append_subset [c'] q x hcq' with hc | hq | hs2
        · cases hc
        · have hq' : x ∈ bigrams (c :: q) := bigrams_subset_append_right [c] q x hq
          exact False.elim (hx.2 (bigrams_subset_append_right p (c :: q) x hq'))
        · exact Or.inr hs2
      · exact Or.inl hs1
    calc
      ((bigrams (p ++ c' :: q)).toFinset \ (bigrams (p ++ c :: q)).toFinset).card
          ≤ ((seam p (c' :: q)).toFinset ∪ (seam [c'] q).toFinset).card := Finset.card_le_card hsub
      _ ≤ (seam p (c' :: q)).toFinset.card + (seam [c'] q).toFinset.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (seam_toFinset_card_le_one _ _) (seam_toFinset_card_le_one _ _)
      _ ≤ 3 := by omega
  | move p m q r₁ r₂ heq =>
    have hsub : (bigrams (r₁ ++ m ++ r₂)).toFinset \ (bigrams (p ++ m ++ q)).toFinset ⊆
        (seam p q).toFinset ∪ ((seam r₁ (m ++ r₂)).toFinset ∪ (seam m r₂).toFinset) := by
      intro x hx
      simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_union] at hx ⊢
      have hx1 : x ∈ bigrams (r₁ ++ (m ++ r₂)) := by simpa [List.append_assoc] using hx.1
      have h_in_pq : ∀ y ∈ bigrams (r₁ ++ r₂), y ∈ bigrams (p ++ m ++ q) ∨ y ∈ seam p q := by
        intro y hy
        rw [← heq] at hy
        rcases bigrams_append_subset p q y hy with hp | hq | hs
        · exact Or.inl (bigrams_subset_append_left (p ++ m) q y
            (bigrams_subset_append_left p m y hp))
        · exact Or.inl (bigrams_subset_append_right (p ++ m) q y hq)
        · exact Or.inr hs
      rcases bigrams_append_subset r₁ (m ++ r₂) x hx1 with hr1 | hmr2 | hs1
      · rcases h_in_pq x (bigrams_subset_append_left r₁ r₂ x hr1) with hu | hspq
        · exact False.elim (hx.2 hu)
        · exact Or.inl hspq
      · rcases bigrams_append_subset m r₂ x hmr2 with hm | hr2 | hs2
        · have hmu : x ∈ bigrams (p ++ m ++ q) :=
            bigrams_subset_append_left (p ++ m) q x (bigrams_subset_append_right p m x hm)
          exact False.elim (hx.2 hmu)
        · rcases h_in_pq x (bigrams_subset_append_right r₁ r₂ x hr2) with hu | hspq
          · exact False.elim (hx.2 hu)
          · exact Or.inl hspq
        · exact Or.inr (Or.inr hs2)
      · exact Or.inr (Or.inl hs1)
    calc
      ((bigrams (r₁ ++ m ++ r₂)).toFinset \ (bigrams (p ++ m ++ q)).toFinset).card
          ≤ ((seam p q).toFinset ∪ ((seam r₁ (m ++ r₂)).toFinset ∪ (seam m r₂).toFinset)).card :=
            Finset.card_le_card hsub
      _ ≤ (seam p q).toFinset.card +
            ((seam r₁ (m ++ r₂)).toFinset ∪ (seam m r₂).toFinset).card := Finset.card_union_le _ _
      _ ≤ (seam p q).toFinset.card +
            ((seam r₁ (m ++ r₂)).toFinset.card + (seam m r₂).toFinset.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ 1 + (1 + 1) :=
            Nat.add_le_add (seam_toFinset_card_le_one _ _)
              (Nat.add_le_add (seam_toFinset_card_le_one _ _) (seam_toFinset_card_le_one _ _))
      _ = 3 := by omega

/-- **Auxiliary lemma (`s001`)**: Every `k`-step EDM path creates at most `3 k` new directed
bigrams not already present in the starting string. -/
theorem edmPath_bigrams_sdiff_card_le {α : Type*} [DecidableEq α]
    {k : ℕ} {u v : List α} (h : EdmPath k u v) :
    ((bigrams v).toFinset \ (bigrams u).toFinset).card ≤ 3 * k := by
  induction h with
  | refl u => simp
  | @step k u v w hs _ ih =>
    have hsub : (bigrams w).toFinset \ (bigrams u).toFinset ⊆
        ((bigrams w).toFinset \ (bigrams v).toFinset) ∪
        ((bigrams v).toFinset \ (bigrams u).toFinset) := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
      by_cases hv : x ∈ (bigrams v).toFinset
      · exact Or.inr ⟨hv, hx.2⟩
      · exact Or.inl ⟨hx.1, hv⟩
    have hstep := oneEdmStep_bigrams_sdiff_card_le hs
    calc
      ((bigrams w).toFinset \ (bigrams u).toFinset).card
          ≤ (((bigrams w).toFinset \ (bigrams v).toFinset) ∪
              ((bigrams v).toFinset \ (bigrams u).toFinset)).card := Finset.card_le_card hsub
      _ ≤ ((bigrams w).toFinset \ (bigrams v).toFinset).card +
            ((bigrams v).toFinset \ (bigrams u).toFinset).card := Finset.card_union_le _ _
      _ ≤ 3 * k + 3 := Nat.add_le_add ih hstep
      _ = 3 * (k + 1) := by omega

private theorem not_oneEdmStep_ATG_GTA : ¬OneEdmStep [Base.A, Base.T, Base.G] [Base.G, Base.T, Base.A] := by
  intro h
  generalize hu : [Base.A, Base.T, Base.G] = u at h
  generalize hv : [Base.G, Base.T, Base.A] = v at h
  cases h with
  | insert p q c =>
    have hl1 := congrArg List.length hu
    have hl2 := congrArg List.length hv
    simp at hl1 hl2; omega
  | delete p q c =>
    have hl1 := congrArg List.length hu
    have hl2 := congrArg List.length hv
    simp at hl1 hl2; omega
  | subst p q c c' =>
    rcases p with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hu hv
      rcases hu with ⟨rfl, rfl⟩; simp at hv
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu hv
      rcases hu with ⟨rfl, _⟩; simp at hv
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu hv
      rcases hu with ⟨rfl, _⟩; simp at hv
    · simp only [List.cons_append, List.cons.injEq] at hu hv
      rcases hu with ⟨rfl, _⟩; simp at hv
  | move p m q r₁ r₂ heq =>
    cases m with
    | nil =>
      simp only [List.append_nil] at hu hv
      rw [← hu, ← hv] at heq
      cases heq
    | cons x rest =>
      cases rest with
      | nil =>
        -- m = [x]: only 3 positions in [A, T, G] and 3 in [G, T, A]
        have hp_cases : (p = [] ∧ x = Base.A ∧ q = [Base.T, Base.G]) ∨
            (p = [Base.A] ∧ x = Base.T ∧ q = [Base.G]) ∨
            (p = [Base.A, Base.T] ∧ x = Base.G ∧ q = []) := by
          rcases p with _ | ⟨p0, _ | ⟨p1, _ | ⟨p2, pt⟩⟩⟩
          · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu
            rcases hu with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
            rcases hu with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
            rcases hu with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
          · simp at hu
        have hr_cases : (r₁ = [] ∧ x = Base.G ∧ r₂ = [Base.T, Base.A]) ∨
            (r₁ = [Base.G] ∧ x = Base.T ∧ r₂ = [Base.A]) ∨
            (r₁ = [Base.G, Base.T] ∧ x = Base.A ∧ r₂ = []) := by
          rcases r₁ with _ | ⟨r0, _ | ⟨r1, _ | ⟨r2, rt⟩⟩⟩
          · simp only [List.nil_append, List.cons_append, List.cons.injEq] at hv
            rcases hv with ⟨rfl, rfl⟩; exact Or.inl ⟨rfl, rfl, rfl⟩
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl⟩; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
          · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hv
            rcases hv with ⟨rfl, rfl, rfl, rfl⟩; exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
          · simp at hv
        rcases hp_cases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        rcases hr_cases with ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ | ⟨rfl, hx, rfl⟩ <;>
        simp at hx heq
      | cons y tail =>
        -- m has length ≥ 2, so (x, y) ∈ bigrams m ⊆ bigrams [A, T, G] ∩ bigrams [G, T, A] = ∅!
        have hmem_m : (x, y) ∈ bigrams (x :: y :: tail) := by simp [bigrams]
        have hmem_u : (x, y) ∈ bigrams [Base.A, Base.T, Base.G] := by
          rw [hu]
          exact bigrams_subset_append_left (p ++ x :: y :: tail) q _
            (bigrams_subset_append_right p (x :: y :: tail) _ hmem_m)
        have hmem_v : (x, y) ∈ bigrams [Base.G, Base.T, Base.A] := by
          rw [hv]
          exact bigrams_subset_append_left (r₁ ++ x :: y :: tail) r₂ _
            (bigrams_subset_append_right r₁ (x :: y :: tail) _ hmem_m)
        simp [bigrams] at hmem_u hmem_v
        rcases hmem_u with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hmem_v

/-- **Confirmed Erratum `e001` (§2.3, Eq. (2) & proof, p. 4)**:
(1) Refutes the Section 2.3 one-move premise: for the distant transposition `Π_{0,2}` on
`[A, T, G]`, `swapList [A, T, G] 0 2 = [G, T, A]` cannot be reached in one EDM step
(`edmDist [A, T, G] [G, T, A] = 2 > 1`).
(2) Directly refutes Equation (2) (`|D_E(x, y) - D_E(Π_{ij}(x), Π_{ij}(y))| ≤ 2`) on the
12-base DNA pair `x = GATCAGCTGCTG`, `y = GCTGCTATCAGG` under `Π_{2,4}`:
`D_E(x, y) = 1`, whereas `Π_{2,4}(y)` contains `10` distinct directed bigrams absent from
`Π_{2,4}(x)`, forcing `D_E(Π_{2,4}(x), Π_{2,4}(y)) ≥ 4` and therefore
`|D_E(x, y) - D_E(Π_{2,4}(x), Π_{2,4}(y))| ≥ 3 > 2`. -/
theorem erratum_e001_edm_one_move_and_eq2_counterexample :
    (let u := [Base.A, Base.T, Base.G]
     let v := swapList u 0 2
     v = [Base.G, Base.T, Base.A] ∧
     ¬OneEdmStep u v ∧
     edmDist u v = 2 ∧
     1 < edmDist u v) ∧
    (let x : List Base := [.G, .A, .T, .C, .A, .G, .C, .T, .G, .C, .T, .G]
     let y : List Base := [.G, .C, .T, .G, .C, .T, .A, .T, .C, .A, .G, .G]
     let sx := swapList x 2 4
     let sy := swapList y 2 4
     edmDist x y = 1 ∧
     ((bigrams sy).toFinset \ (bigrams sx).toFinset).card = 10 ∧
     4 ≤ edmDist sx sy ∧
     3 ≤ |(edmDist x y : ℤ) - (edmDist sx sy : ℤ)| ∧
     ¬(|(edmDist x y : ℤ) - (edmDist sx sy : ℤ)| ≤ 2)) := by
  constructor
  · dsimp only
    have hv : swapList [Base.A, Base.T, Base.G] 0 2 = [Base.G, Base.T, Base.A] := by decide
    rw [hv]
    have hle : edmDist [Base.A, Base.T, Base.G] [Base.G, Base.T, Base.A] ≤ 2 := by
      rw [← hv]; exact edmDist_swap_le_two [Base.A, Base.T, Base.G] 0 2
    have hge : 2 ≤ edmDist [Base.A, Base.T, Base.G] [Base.G, Base.T, Base.A] := by
      by_contra hlt
      push Not at hlt
      have hp := edmDist_spec [Base.A, Base.T, Base.G] [Base.G, Base.T, Base.A]
      match h : edmDist [Base.A, Base.T, Base.G] [Base.G, Base.T, Base.A] with
      | 0 =>
        rw [h] at hp; cases hp
      | 1 =>
        rw [h] at hp
        cases hp with
        | step hs hrest =>
          cases hrest
          exact not_oneEdmStep_ATG_GTA hs
      | _ + 2 => omega
    exact ⟨rfl, not_oneEdmStep_ATG_GTA, by omega, by omega⟩
  · dsimp only
    set x : List Base := [.G, .A, .T, .C, .A, .G, .C, .T, .G, .C, .T, .G]
    set y : List Base := [.G, .C, .T, .G, .C, .T, .A, .T, .C, .A, .G, .G]
    have hstep_xy : OneEdmStep x y := by
      have hm := OneEdmStep.move
        [Base.G, Base.A, Base.T, Base.C, Base.A, Base.G]
        [Base.C, Base.T, Base.G, Base.C, Base.T]
        [Base.G]
        [Base.G]
        [Base.A, Base.T, Base.C, Base.A, Base.G, Base.G]
        (by decide)
      simpa [x, y] using hm
    have hxy_le : edmDist x y ≤ 1 :=
      edmDist_le_of_path (EdmPath.step hstep_xy (EdmPath.refl y))
    have hxy_ne0 : edmDist x y ≠ 0 := by
      intro h0
      have hEq := (edmDist_eq_zero_iff x y).mp h0
      exact absurd hEq (by decide)
    have hxy : edmDist x y = 1 := by omega
    have hcard : ((bigrams (swapList y 2 4)).toFinset \
        (bigrams (swapList x 2 4)).toFinset).card = 10 := by decide
    have hbound : 10 ≤ 3 * edmDist (swapList x 2 4) (swapList y 2 4) := by
      rw [← hcard]
      exact edmPath_bigrams_sdiff_card_le (edmDist_spec (swapList x 2 4) (swapList y 2 4))
    have hge4 : 4 ≤ edmDist (swapList x 2 4) (swapList y 2 4) := by omega
    refine ⟨hxy, hcard, hge4, ?_, ?_⟩
    · rw [hxy]
      simp only [Nat.cast_one]
      have hneg : (1 : ℤ) - (edmDist (swapList x 2 4) (swapList y 2 4) : ℤ) ≤ -3 := by omega
      have habs : |(1 : ℤ) - (edmDist (swapList x 2 4) (swapList y 2 4) : ℤ)| =
          -((1 : ℤ) - (edmDist (swapList x 2 4) (swapList y 2 4) : ℤ)) :=
        abs_of_nonpos (by omega)
      rw [habs]; omega
    · rw [hxy, abs_le]
      simp only [Nat.cast_one]
      omega

/-! ## Section 2: SIC-POVM Encoding, Equiangular Overlaps & Fig. 4 Erratum (`c002`, `e002`) -/

/-- Standard complex inner product `⟨u | v⟩ = ∑ i, conj(u i) * v i`. -/
def innerC {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i, star (u i) * v i

/-- Squared Euclidean norm `‖u‖² = ∑ i, |u i|²`. -/
def normSqC {ι : Type*} [Fintype ι] (u : ι → ℂ) : ℝ :=
  ∑ i, Complex.normSq (u i)

/-- Finite-dimensional unitarity predicate `Uᴴ * U = 1 ∧ U * Uᴴ = 1`. -/
def IsUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- Single-qubit computational basis ket `|0⟩`. -/
def ket0 : Fin 2 → ℂ := ![1, 0]

/-- Single-qubit `R_y(α)` rotation gate. -/
noncomputable def ryGate (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos (α / 2) : ℂ), -(Real.sin (α / 2) : ℂ);
     (Real.sin (α / 2) : ℂ),  (Real.cos (α / 2) : ℂ)]

/-- Single-qubit phase gate `P(φ) = diag(1, e^{i φ})`. -/
noncomputable def phaseGate (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, Complex.exp (Complex.I * (φ : ℂ))]

/-- Single-qubit `R_z(θ)` rotation gate `diag(e^{-i θ/2}, e^{i θ/2})`. -/
noncomputable def rzGate (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)), 0;
     0, Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))]

/-- Single-qubit Pauli `X` gate. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli `Z` gate. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit Hadamard gate `H`. -/
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • !![1, 1; 1, -1]

/-- Repaired tetrahedron polar angle `α* = arccos(-1/3)` giving `cos(α*/2) = 1/√3`
and `sin(α*/2) = √(2/3)`. -/
noncomputable def sicAngle : ℝ := Real.arccos (-1 / 3)

/-- Erroneous polar angle printed in Figure 4 (p. 6): `α_fig4 = arccos(-1/√3)`. -/
noncomputable def fig4PrintedAngle : ℝ := Real.arccos (-1 / Real.sqrt 3)

/-- Single-qubit nucleotide encoding gate parameterized by polar angle `α`. -/
noncomputable def baseGateWithAngle (α : ℝ) : Base → Matrix (Fin 2) (Fin 2) ℂ
  | .A => 1
  | .T => ryGate α
  | .G => phaseGate (2 * Real.pi / 3) * ryGate α
  | .C => phaseGate (4 * Real.pi / 3) * ryGate α

/-- Repaired Table 1 SIC-POVM single-qubit encoding gate (`α = arccos(-1/3)`). -/
noncomputable def encodeGate (b : Base) : Matrix (Fin 2) (Fin 2) ℂ :=
  baseGateWithAngle sicAngle b

/-- Table 1 SIC-POVM nucleotide states on one qubit. -/
noncomputable def table1State : Base → Fin 2 → ℂ
  | .A => ![1, 0]
  | .T => ![(1 / Real.sqrt 3 : ℝ), (Real.sqrt (2 / 3) : ℝ)]
  | .G => ![(1 / Real.sqrt 3 : ℝ),
            (Real.sqrt (2 / 3) : ℝ) * Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))]
  | .C => ![(1 / Real.sqrt 3 : ℝ),
            (Real.sqrt (2 / 3) : ℝ) * Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))]

private theorem ryGate_isUnitary (α : ℝ) : IsUnitary (ryGate α) := by
  have hcs : ((Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (α / 2)
  have hsc : star (Real.cos (α / 2) : ℂ) = (Real.cos (α / 2) : ℂ) := Complex.conj_ofReal _
  have hss : star (Real.sin (α / 2) : ℂ) = (Real.sin (α / 2) : ℂ) := Complex.conj_ofReal _
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [ryGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ite_true, ite_false,
        star_neg, hsc, hss]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs

private theorem phaseGate_isUnitary (φ : ℝ) : IsUnitary (phaseGate φ) := by
  have hstar : star (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  have hprod : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hprod' : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [mul_comm]; exact hprod
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [phaseGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ite_true, ite_false, star_one, star_zero, hstar, hprod, hprod',
        mul_one, mul_zero, zero_mul, add_zero, zero_add]

private theorem rzGate_isUnitary (θ : ℝ) : IsUnitary (rzGate θ) := by
  have hs1 : star (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    simp
  have hs2 : star (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hp1 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hp2 : Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) = 1 := by
    rw [mul_comm]; exact hp1
  constructor <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [rzGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one,
        Fin.reduceEq, ite_true, ite_false, star_zero, hs1, hs2, hp1, hp2,
        mul_zero, zero_mul, add_zero, zero_add]

private theorem unitary_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : IsUnitary A) (hB : IsUnitary B) : IsUnitary (A * B) := by
  constructor
  · calc (A * B)ᴴ * (A * B) = Bᴴ * (Aᴴ * A) * B := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Bᴴ * B := by rw [hA.1, Matrix.mul_one]
    _ = 1 := hB.1
  · calc (A * B) * (A * B)ᴴ = A * (B * Bᴴ) * Aᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = A * Aᴴ := by rw [hB.2, Matrix.mul_one]
    _ = 1 := hA.2

private theorem baseGateWithAngle_isUnitary (α : ℝ) (b : Base) :
    IsUnitary (baseGateWithAngle α b) := by
  cases b with
  | A => exact ⟨by simp [baseGateWithAngle], by simp [baseGateWithAngle]⟩
  | T => exact ryGate_isUnitary α
  | G => exact unitary_mul (phaseGate_isUnitary _) (ryGate_isUnitary α)
  | C => exact unitary_mul (phaseGate_isUnitary _) (ryGate_isUnitary α)

private theorem exp_two_pi_div_three :
    Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

private theorem exp_four_pi_div_three :
    Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) =
      (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I]
  have hcos : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
    have h1 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h1, Real.cos_add_pi, Real.cos_pi_div_three]; ring
  have hsin : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
    have h1 : 4 * Real.pi / 3 = Real.pi / 3 + Real.pi := by ring
    rw [h1, Real.sin_add_pi, Real.sin_pi_div_three]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  push_cast; ring

private theorem cos_sin_half_sicAngle :
    Real.cos (sicAngle / 2) = 1 / Real.sqrt 3 ∧
    Real.sin (sicAngle / 2) = Real.sqrt (2 / 3) := by
  have hcos : Real.cos sicAngle = -1 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have h0 : 0 ≤ sicAngle / 2 := by
    have : 0 ≤ sicAngle := Real.arccos_nonneg (-1 / 3); linarith
  have hpi : sicAngle / 2 ≤ Real.pi / 2 := by
    have : sicAngle ≤ Real.pi := Real.arccos_le_pi (-1 / 3); linarith
  have hc_nn : 0 ≤ Real.cos (sicAngle / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
  have hs_nn : 0 ≤ Real.sin (sicAngle / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have h2mul : Real.cos sicAngle = 2 * Real.cos (sicAngle / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (sicAngle / 2)
    have h2 : 2 * (sicAngle / 2) = sicAngle := by ring
    rw [h2] at h; exact h
  have hc2 : Real.cos (sicAngle / 2) ^ 2 = 1 / 3 := by linarith
  have hs2 : Real.sin (sicAngle / 2) ^ 2 = 2 / 3 := by
    have := Real.cos_sq_add_sin_sq (sicAngle / 2); linarith
  constructor
  · have h := congrArg Real.sqrt hc2
    rw [Real.sqrt_sq hc_nn, Real.sqrt_div (by norm_num), Real.sqrt_one] at h
    exact h
  · have h := congrArg Real.sqrt hs2
    rw [Real.sqrt_sq hs_nn] at h
    exact h

private theorem overlap_angle_T_G (α : ℝ) :
    let c := Real.cos (α / 2) ^ 2
    let s := Real.sin (α / 2) ^ 2
    Complex.normSq (innerC (baseGateWithAngle α .T *ᵥ ket0)
      (baseGateWithAngle α .G *ᵥ ket0)) = c ^ 2 - c * s + s ^ 2 := by
  dsimp only
  have hvec : innerC (baseGateWithAngle α .T *ᵥ ket0) (baseGateWithAngle α .G *ᵥ ket0) =
      ((Real.cos (α / 2) ^ 2 : ℝ) : ℂ) +
      ((Real.sin (α / 2) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
    simp only [innerC, baseGateWithAngle, ryGate, phaseGate, ket0, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.star_def, Complex.conj_ofReal, mul_one, mul_zero, add_zero, zero_add, one_mul, zero_mul]
    push_cast; ring
  rw [hvec, exp_two_pi_div_three]
  set c := Real.cos (α / 2) ^ 2
  set s := Real.sin (α / 2) ^ 2
  have hsplit : (c : ℂ) + (s : ℂ) * ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) =
      (((c - s / 2 : ℝ) : ℂ) + ((s * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hsplit, Complex.normSq_apply]
  have hre : (((c - s / 2 : ℝ) : ℂ) + ((s * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).re =
      c - s / 2 := by simp
  have him : (((c - s / 2 : ℝ) : ℂ) + ((s * Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I).im =
      s * Real.sqrt 3 / 2 := by simp
  rw [hre, him]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq3]

/-- **Claim `c002` (§3.2, Table 1 & repaired Fig. 4)**:
With repaired Bloch angle `α* = arccos(-1/3)`, every `encodeGate b` is unitary, prepares the
exact Table 1 SIC-POVM state `encodeGate b *ᵥ ket0 = table1State b` of unit norm, and yields
exact pairwise equiangular overlaps `|⟨ψ_a | ψ_b⟩|² = if a = b then 1 else 1/3`. -/
theorem sic_povm_equiangular_encoding_and_repaired_circuit :
    (∀ b : Base, IsUnitary (encodeGate b)) ∧
    (∀ b : Base, encodeGate b *ᵥ ket0 = table1State b) ∧
    (∀ b : Base, normSqC (table1State b) = 1) ∧
    (∀ a b : Base,
      Complex.normSq (innerC (table1State a) (table1State b)) = if a = b then 1 else 1 / 3) := by
  have hcs := cos_sin_half_sicAngle
  have hprep : ∀ b : Base, encodeGate b *ᵥ ket0 = table1State b := by
    intro b
    cases b with
    | A =>
      simp [encodeGate, baseGateWithAngle, table1State, ket0]
    | T =>
      ext i; fin_cases i <;>
        simp [encodeGate, baseGateWithAngle, ryGate, table1State, ket0, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, hcs.1, hcs.2]
    | G =>
      ext i; fin_cases i <;>
        simp [encodeGate, baseGateWithAngle, ryGate, phaseGate, table1State, ket0, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hcs.1, hcs.2, mul_comm]
    | C =>
      ext i; fin_cases i <;>
        simp [encodeGate, baseGateWithAngle, ryGate, phaseGate, table1State, ket0, Matrix.mulVec,
          dotProduct, Matrix.mul_apply, Fin.sum_univ_two, hcs.1, hcs.2, mul_comm]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hinv3 : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, hsq3]
  have hoverlap : ∀ a b : Base,
      Complex.normSq (innerC (table1State a) (table1State b)) = if a = b then 1 else 1 / 3 := by
    intro a b
    have hnorm_e2 : Complex.normSq (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) = 1 := by
      rw [exp_two_pi_div_three, Complex.normSq_apply]; simp; nlinarith [hsq3]
    have hnorm_e4 : Complex.normSq (Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) = 1 := by
      rw [exp_four_pi_div_three, Complex.normSq_apply]; simp; nlinarith [hsq3]
    have hstar_e2 : star (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) := by
      rw [exp_two_pi_div_three, exp_four_pi_div_three]
      simp [sub_eq_add_neg]
    have hstar_e4 : star (Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
      rw [exp_two_pi_div_three, exp_four_pi_div_three]
      simp [sub_eq_add_neg]
    have he2e4 : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) = 1 := by
      rw [exp_two_pi_div_three, exp_four_pi_div_three]
      apply Complex.ext <;> simp <;> nlinarith [hsq3]
    have he2sq : Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) := by
      rw [exp_two_pi_div_three, exp_four_pi_div_three]
      apply Complex.ext <;> simp <;> nlinarith [hsq3]
    have he4sq : Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) := by
      rw [exp_two_pi_div_three, exp_four_pi_div_three]
      apply Complex.ext <;> simp <;> nlinarith [hsq3]
    have hval_e2 : Complex.normSq ((1 / 3 : ℂ) + (2 / 3 : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) = 1 / 3 := by
      rw [exp_two_pi_div_three, Complex.normSq_apply]; simp; nlinarith [hsq3]
    have hval_e4 : Complex.normSq ((1 / 3 : ℂ) + (2 / 3 : ℂ) *
        Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) = 1 / 3 := by
      rw [exp_four_pi_div_three, Complex.normSq_apply]; simp; nlinarith [hsq3]
    have hprod_inv3 : ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ) = (1 / 3 : ℂ) := by
      have h : (1 / Real.sqrt 3) * (1 / Real.sqrt 3) = (1 / 3 : ℝ) := by rw [← sq]; exact hinv3
      calc ((1 / Real.sqrt 3 : ℝ) : ℂ) * ((1 / Real.sqrt 3 : ℝ) : ℂ)
          = (((1 / Real.sqrt 3) * (1 / Real.sqrt 3) : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
        _ = ((1 / 3 : ℝ) : ℂ) := by rw [h]
        _ = (1 / 3 : ℂ) := by push_cast; rfl
    have hprod_23 : ((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ) = (2 / 3 : ℂ) := by
      have h : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = (2 / 3 : ℝ) := by rw [← sq]; exact hsq23
      calc ((Real.sqrt (2 / 3) : ℝ) : ℂ) * ((Real.sqrt (2 / 3) : ℝ) : ℂ)
          = ((Real.sqrt (2 / 3) * Real.sqrt (2 / 3) : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
        _ = ((2 / 3 : ℝ) : ℂ) := by rw [h]
        _ = (2 / 3 : ℂ) := by push_cast; rfl
    have hns_inv3 : Complex.normSq ((1 / Real.sqrt 3 : ℝ) : ℂ) = 1 / 3 := by
      rw [Complex.normSq_ofReal, ← sq]; exact hinv3
    have hstar_r1 : star ((1 / Real.sqrt 3 : ℝ) : ℂ) = ((1 / Real.sqrt 3 : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    have hstar_r2 : star ((Real.sqrt (2 / 3) : ℝ) : ℂ) = ((Real.sqrt (2 / 3) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    cases a <;> cases b <;>
      simp only [innerC, table1State, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        star_mul', star_one, star_zero, hstar_r1, hstar_r2, hstar_e2, hstar_e4,
        zero_mul, mul_zero, one_mul, mul_one, add_zero,
        ite_true, ite_false, reduceCtorEq]
    · simp
    · exact hns_inv3
    · exact hns_inv3
    · exact hns_inv3
    · exact hns_inv3
    · rw [hprod_inv3, hprod_23]; norm_num
    · convert hval_e2 using 1; congr 1
      linear_combination hprod_inv3 + Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) * hprod_23
    · convert hval_e4 using 1; congr 1
      linear_combination hprod_inv3 + Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) * hprod_23
    · exact hns_inv3
    · convert hval_e4 using 1; congr 1
      linear_combination hprod_inv3 + Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) * hprod_23
    · convert Complex.normSq_one using 1; congr 1
      linear_combination hprod_inv3 +
        (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) * hprod_23 +
        (2 / 3 : ℂ) * he2e4
    · convert hval_e2 using 1; congr 1
      linear_combination hprod_inv3 +
        (Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) * hprod_23 +
        (2 / 3 : ℂ) * he4sq
    · exact hns_inv3
    · convert hval_e2 using 1; congr 1
      linear_combination hprod_inv3 + Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) * hprod_23
    · convert hval_e4 using 1; congr 1
      linear_combination hprod_inv3 +
        (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) * hprod_23 +
        (2 / 3 : ℂ) * he2sq
    · convert Complex.normSq_one using 1; congr 1
      linear_combination hprod_inv3 +
        (Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((4 * Real.pi / 3 : ℝ) : ℂ))) * hprod_23 +
        (2 / 3 : ℂ) * he2e4
  refine ⟨fun b => baseGateWithAngle_isUnitary sicAngle b, hprep, ?_, hoverlap⟩
  intro b
  have hself : innerC (table1State b) (table1State b) = (normSqC (table1State b) : ℂ) := by
    simp only [innerC, normSqC, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  have hnn : 0 ≤ normSqC (table1State b) :=
    Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hsq : normSqC (table1State b) ^ 2 = 1 := by
    have h1 := hoverlap b b
    simp only [ite_true] at h1
    rw [hself, Complex.normSq_ofReal] at h1
    simpa [sq] using h1
  nlinarith

/-- **Confirmed Erratum `e002` (§3.2, Figure 4, p. 6)**:
Figure 4 prints `α = arccos(-1/√3)` instead of `α* = arccos(-1/3)`. Under the printed circuit:
(1) `|⟨A | T_fig4⟩|² = (1 - 1/√3)/2 < 1/3` (disagreeing with Table 1's `1/3`),
(2) `|⟨T_fig4 | G_fig4⟩|² = 1/2`, and
(3) `|⟨A | T_fig4⟩|² < |⟨T_fig4 | G_fig4⟩|²`, breaking mutual equality (equiangularity) of the
four nucleotide states. -/
theorem erratum_e002_fig4_bloch_angle_breaks_equiangularity :
    let ψ := fun b => baseGateWithAngle fig4PrintedAngle b *ᵥ ket0
    Complex.normSq (innerC (ψ .A) (ψ .T)) = (1 - 1 / Real.sqrt 3) / 2 ∧
    Complex.normSq (innerC (ψ .A) (ψ .T)) < 1 / 3 ∧
    Complex.normSq (innerC (ψ .T) (ψ .G)) = 1 / 2 ∧
    Complex.normSq (innerC (ψ .A) (ψ .T)) < Complex.normSq (innerC (ψ .T) (ψ .G)) ∧
    Complex.normSq (innerC (ψ .A) (ψ .T)) ≠ Complex.normSq (innerC (ψ .T) (ψ .G)) := by
  dsimp only
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    have : Real.sqrt 1 < Real.sqrt 3 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  have hsqrt3_lt3 : Real.sqrt 3 < 3 := by
    have : Real.sqrt 3 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hsqrt3_pos : 0 < Real.sqrt 3 := by linarith
  have hinv_le1 : 1 / Real.sqrt 3 ≤ 1 := by
    rw [div_le_one hsqrt3_pos]; linarith
  have hinv_gt_third : 1 / 3 < 1 / Real.sqrt 3 := by
    rw [div_lt_div_iff₀ (by norm_num) hsqrt3_pos]; linarith
  have hcos : Real.cos fig4PrintedAngle = -(1 / Real.sqrt 3) := by
    have hneg : -1 / Real.sqrt 3 = -(1 / Real.sqrt 3) := by ring
    unfold fig4PrintedAngle
    rw [hneg]
    exact Real.cos_arccos (by linarith) (by linarith [div_pos one_pos hsqrt3_pos])
  have h2mul : Real.cos fig4PrintedAngle = 2 * Real.cos (fig4PrintedAngle / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (fig4PrintedAngle / 2)
    have h2 : 2 * (fig4PrintedAngle / 2) = fig4PrintedAngle := by ring
    rw [h2] at h; exact h
  have hc : Real.cos (fig4PrintedAngle / 2) ^ 2 = (1 - 1 / Real.sqrt 3) / 2 := by linarith
  have hs : Real.sin (fig4PrintedAngle / 2) ^ 2 = (1 + 1 / Real.sqrt 3) / 2 := by
    have := Real.cos_sq_add_sin_sq (fig4PrintedAngle / 2); linarith
  have hAT : Complex.normSq (innerC (baseGateWithAngle fig4PrintedAngle .A *ᵥ ket0)
      (baseGateWithAngle fig4PrintedAngle .T *ᵥ ket0)) = (1 - 1 / Real.sqrt 3) / 2 := by
    have hinner : innerC (baseGateWithAngle fig4PrintedAngle .A *ᵥ ket0)
        (baseGateWithAngle fig4PrintedAngle .T *ᵥ ket0) =
        (Real.cos (fig4PrintedAngle / 2) : ℂ) := by
      simp [innerC, baseGateWithAngle, ryGate, ket0, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hinner, Complex.normSq_ofReal, ← sq, hc]
  have hTG : Complex.normSq (innerC (baseGateWithAngle fig4PrintedAngle .T *ᵥ ket0)
      (baseGateWithAngle fig4PrintedAngle .G *ᵥ ket0)) = 1 / 2 := by
    rw [overlap_angle_T_G, hc, hs]
    have hsq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [hsq]
  refine ⟨hAT, ?_, hTG, ?_, ?_⟩
  · rw [hAT]; linarith
  · rw [hAT, hTG]; linarith
  · rw [hAT, hTG]; linarith

/-! ## Section 3: Tensor Covariance & Multi-Layer Re-Uploading Kernel Invariance (`c003`) -/

/-- Computational basis index for an `n`-qubit register. -/
abbrev Bitstring (n : ℕ) := Fin n → Fin 2

/-- All-zero `n`-qubit computational basis state `|0⟩^{⊗ n}`. -/
def ketZero (n : ℕ) : Bitstring n → ℂ :=
  fun s => if s = 0 then 1 else 0

/-- Tensor-product operator `⨂_{k=0}^{n-1} G_k` on `n` qubits. -/
def tensorOp {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  Matrix.of fun s t => ∏ k : Fin n, G k (s k) (t k)

/-- Qubit-permutation unitary `U_σ` (`U_σ |s⟩` relabels wire `k` to wire `σ k`). -/
def permOp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  Matrix.of fun s t => if t = s ∘ σ then 1 else 0

/-- Action of a permutation `σ ∈ S_n` on a length-`n` DNA sequence: `(Π_σ x)(σ k) = x(k)`. -/
def permWord {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Base) : Fin n → Base :=
  x ∘ (σ.symm : Fin n → Fin n)

/-- Single-layer tensor encoding `V(x) = ⨂_k encodeGate(x_k)`. -/
noncomputable def encodeLayer (n : ℕ) (x : Fin n → Base) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  tensorOp fun k => encodeGate (x k)

/-- Global `n`-qubit Pauli operator `X^{⊗ n}`. -/
def pauliXTensor (n : ℕ) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  tensorOp fun _ => pauliX

/-- Global `n`-qubit Pauli operator `Z^{⊗ n}`. -/
def pauliZTensor (n : ℕ) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  tensorOp fun _ => pauliZ

/-- Global `n`-qubit Hadamard layer `H^{⊗ n}`. -/
noncomputable def hadamardTensor (n : ℕ) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  tensorOp fun _ => hadamard

/-- Multi-qubit entangling rotation `R_{NX}(θ) = exp(-i (θ/2) X^{⊗ n})`. -/
noncomputable def rnxGate (n : ℕ) (θ : ℝ) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) -
    (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliXTensor n

/-- Multi-qubit `Z`-parity rotation `R_{NZ}(θ) = exp(-i (θ/2) Z^{⊗ n})`. -/
noncomputable def rnzGate (n : ℕ) (θ : ℝ) : Matrix (Bitstring n) (Bitstring n) ℂ :=
  (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) -
    (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliZTensor n

/-- Section 3.3 / Figure 5 permutation-invariant parameterized layer:
`U(θ₁, θ₂, θ₃) = R_{NX}(θ₃) · R_z(θ₂)^{⊗ n} · R_y(θ₁)^{⊗ n}`. -/
noncomputable def paramLayer (n : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  rnxGate n θ₃ * tensorOp (fun _ => rzGate θ₂) * tensorOp (fun _ => ryGate θ₁)

/-- Predicate that a unitary `U` is permutation-invariant (`U_σ U U_σᴴ = U` for all `σ ∈ S_n`). -/
def IsPermInvariant {n : ℕ} (U : Matrix (Bitstring n) (Bitstring n) ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permOp σ * U * (permOp σ)ᴴ = U

/-- Multi-layer data re-uploading feature unitary (Fig. 6): for `layers = [U₁, …, U_L]`,
applies `U₁`, then `V(x)`, then `U₂`, then `V(x)`, …, ending with `V(x)`. -/
noncomputable def reuploadUnitary (n : ℕ)
    (layers : List (Matrix (Bitstring n) (Bitstring n) ℂ)) (x : Fin n → Base) :
    Matrix (Bitstring n) (Bitstring n) ℂ :=
  match layers with
  | [] => 1
  | U :: rest => reuploadUnitary n rest x * encodeLayer n x * U

/-- Pure density operator `|ψ⟩⟨ψ|` for a state vector `ψ`. -/
def ketBra {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Variational quantum kernel `K_θ(x, y) = |⟨0| W(y)ᴴ W(x) |0⟩|²` for `W = reuploadUnitary`. -/
noncomputable def dnaKernel (n : ℕ)
    (layers : List (Matrix (Bitstring n) (Bitstring n) ℂ)) (x y : Fin n → Base) : ℝ :=
  Complex.normSq (innerC (reuploadUnitary n layers y *ᵥ ketZero n)
    (reuploadUnitary n layers x *ᵥ ketZero n))

/-- **Auxiliary lemma (`s001`)**: Product, adjoint, and unitarity rules for `n`-qubit tensor
product operators `tensorOp`. -/
theorem tensorOp_mul_conj_and_unitary {n : ℕ}
    (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun k => A k * B k) ∧
    (tensorOp A)ᴴ = tensorOp (fun k => (A k)ᴴ) ∧
    tensorOp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 ∧
    ((∀ k, IsUnitary (A k)) → IsUnitary (tensorOp A)) := by
  have hmul : tensorOp A * tensorOp B = tensorOp (fun k => A k * B k) := by
    ext s t
    simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
    have hps := Fintype.prod_sum (fun (k : Fin n) (b : Fin 2) => A k (s k) b * B k b (t k))
    rw [hps]
    apply Finset.sum_congr rfl
    intro u _
    exact (Finset.prod_mul_distrib).symm
  have hconj : (tensorOp A)ᴴ = tensorOp (fun k => (A k)ᴴ) := by
    ext s t
    simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  have hone : tensorOp (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    ext s t
    simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
    by_cases h : s = t
    · subst h; simp
    · simp only [h, ite_false]
      have hex : ∃ k, s k ≠ t k := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  refine ⟨hmul, hconj, hone, ?_⟩
  intro hA
  constructor
  · rw [hconj]
    have h1 : tensorOp (fun k => (A k)ᴴ) * tensorOp A = tensorOp (fun k => (A k)ᴴ * A k) := by
      ext s t
      simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
      rw [Fintype.prod_sum (fun (k : Fin n) (b : Fin 2) => (A k)ᴴ (s k) b * A k b (t k))]
      apply Finset.sum_congr rfl
      intro u _; exact (Finset.prod_mul_distrib).symm
    rw [h1]
    simp only [fun k => (hA k).1, hone]
  · rw [hconj]
    have h1 : tensorOp A * tensorOp (fun k => (A k)ᴴ) = tensorOp (fun k => A k * (A k)ᴴ) := by
      ext s t
      simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
      rw [Fintype.prod_sum (fun (k : Fin n) (b : Fin 2) => A k (s k) b * (A k)ᴴ b (t k))]
      apply Finset.sum_congr rfl
      intro u _; exact (Finset.prod_mul_distrib).symm
    rw [h1]
    simp only [fun k => (hA k).2, hone]

private theorem permOp_conjTranspose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permOp σ)ᴴ = permOp σ.symm := by
  ext s t
  simp only [permOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : s = t ∘ σ ↔ t = s ∘ σ.symm := by
    constructor <;> intro h <;> funext k
    · have := congrFun h (σ.symm k)
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using this.symm
    · have := congrFun h (σ k)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this.symm
  by_cases h1 : s = t ∘ σ
  · have h2 : t = s ∘ σ.symm := hiff.mp h1
    split_ifs
    simp
  · have h2 : t ≠ s ∘ σ.symm := mt hiff.mpr h1
    split_ifs
    simp

private theorem permOp_isUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : IsUnitary (permOp σ) := by
  have hmul : ∀ τ₁ τ₂ : Equiv.Perm (Fin n),
      (permOp τ₁ * permOp τ₂) = Matrix.of fun s t => if t = (s ∘ τ₁) ∘ τ₂ then 1 else 0 := by
    intro τ₁ τ₂
    ext s t
    simp only [permOp, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (s ∘ τ₁)]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  constructor
  · rw [permOp_conjTranspose, hmul]
    ext s t
    have hcomp : (s ∘ σ.symm) ∘ σ = s := by ext k; simp
    simp only [Matrix.of_apply, hcomp, Matrix.one_apply, eq_comm]
  · rw [permOp_conjTranspose, hmul]
    ext s t
    have hcomp : (s ∘ σ) ∘ σ.symm = s := by ext k; simp
    simp only [Matrix.of_apply, hcomp, Matrix.one_apply, eq_comm]

private theorem permOp_conj_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Bitstring n) (Bitstring n) ℂ) (s t : Bitstring n) :
    (permOp σ * M * (permOp σ)ᴴ) s t = M (s ∘ σ) (t ∘ σ) := by
  rw [permOp_conjTranspose]
  simp only [Matrix.mul_apply, permOp, Matrix.of_apply]
  have h1 : ∀ u, (∑ v, (if v = s ∘ σ then (1 : ℂ) else 0) * M v u) = M (s ∘ σ) u := by
    intro u
    rw [Finset.sum_eq_single (s ∘ σ)]
    · simp
    · intro v _ hv; simp [hv]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [h1]
  rw [Finset.sum_eq_single (t ∘ σ)]
  · have hcomp : t = (t ∘ σ) ∘ σ.symm := by ext k; simp
    simp only [← hcomp, ite_true, mul_one]
  · intro u _ hu
    have hne : t ≠ u ∘ σ.symm := by
      intro h; apply hu; funext k
      have := congrFun h (σ k)
      simpa only [Function.comp_apply, Equiv.symm_apply_apply] using this.symm
    simp only [hne, ite_false, mul_zero]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem permOp_conj_tensorOp {n : ℕ} (σ : Equiv.Perm (Fin n))
    (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    permOp σ * tensorOp G * (permOp σ)ᴴ = tensorOp (G ∘ σ.symm) := by
  ext s t
  rw [permOp_conj_apply]
  simp only [tensorOp, Matrix.of_apply, Function.comp_apply]
  exact Fintype.prod_equiv σ _ _ fun k => by simp

private theorem permOp_mulVec_ketZero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permOp σ *ᵥ ketZero n = ketZero n := by
  ext s
  simp only [Matrix.mulVec, dotProduct, permOp, ketZero, Matrix.of_apply]
  rw [Finset.sum_eq_single (s ∘ σ)]
  · have hiff : s ∘ σ = 0 ↔ s = 0 := by
      constructor
      · intro h; ext k; have := congrFun h (σ.symm k); simpa using this
      · intro h; subst h; rfl
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs, mt hiff.mp hs]
  · intro u _ hu; simp [hu]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem rnxGate_isUnitary_and_permInv (n : ℕ) (θ : ℝ) :
    IsUnitary (rnxGate n θ) ∧ IsPermInvariant (rnxGate n θ) := by
  have hX_self : pauliX * pauliX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hX_herm : pauliXᴴ = pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hXt_sq : pauliXTensor n * pauliXTensor n = 1 := by
    unfold pauliXTensor
    rw [(tensorOp_mul_conj_and_unitary (fun _ : Fin n => pauliX) (fun _ => pauliX)).1]
    simp only [hX_self]
    exact (tensorOp_mul_conj_and_unitary (fun _ : Fin n => pauliX) (fun _ => pauliX)).2.2.1
  have hXt_herm : (pauliXTensor n)ᴴ = pauliXTensor n := by
    unfold pauliXTensor
    rw [(tensorOp_mul_conj_and_unitary (fun _ : Fin n => pauliX) (fun _ => pauliX)).2.1]
    simp only [hX_herm]
  have hcs : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hconj : (rnxGate n θ)ᴴ =
      (Real.cos (θ / 2) : ℂ) • (1 : Matrix (Bitstring n) (Bitstring n) ℂ) +
      (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliXTensor n := by
    simp only [rnxGate, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hXt_herm, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    ext s t; simp
  have hU : IsUnitary (rnxGate n θ) := by
    constructor
    · rw [hconj, rnxGate]
      calc _ = ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) •
                (1 : Matrix (Bitstring n) (Bitstring n) ℂ) := by
              simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, hXt_sq]
              ext s t; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring_nf; simp [Complex.I_sq]
        _ = 1 := by rw [hcs, one_smul]
    · rw [hconj, rnxGate]
      calc _ = ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2) •
                (1 : Matrix (Bitstring n) (Bitstring n) ℂ) := by
              simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.one_mul, Matrix.mul_one, hXt_sq]
              ext s t; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring_nf; simp [Complex.I_sq]
        _ = 1 := by rw [hcs, one_smul]
  refine ⟨hU, ?_⟩
  intro σ
  have hP := permOp_isUnitary σ
  have hXinv : permOp σ * pauliXTensor n * (permOp σ)ᴴ = pauliXTensor n :=
    permOp_conj_tensorOp σ (fun _ : Fin n => pauliX)
  simp only [rnxGate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, hP.2, hXinv]

private theorem permInv_mul {n : ℕ} {A B : Matrix (Bitstring n) (Bitstring n) ℂ}
    (hA : IsPermInvariant A) (hB : IsPermInvariant B) : IsPermInvariant (A * B) := by
  intro σ
  have hP := permOp_isUnitary σ
  calc permOp σ * (A * B) * (permOp σ)ᴴ
      = (permOp σ * A * (permOp σ)ᴴ) * (permOp σ * B * (permOp σ)ᴴ) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc (permOp σ)ᴴ (permOp σ), hP.1, Matrix.one_mul]
    _ = A * B := by rw [hA σ, hB σ]

private theorem paramLayer_isUnitary_and_permInv (n : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    IsUnitary (paramLayer n θ₁ θ₂ θ₃) ∧ IsPermInvariant (paramLayer n θ₁ θ₂ θ₃) := by
  have hrnx := rnxGate_isUnitary_and_permInv n θ₃
  have hrzU : IsUnitary (tensorOp fun _ : Fin n => rzGate θ₂) :=
    (tensorOp_mul_conj_and_unitary (fun _ : Fin n => rzGate θ₂) (fun _ => 1)).2.2.2
      (fun _ => rzGate_isUnitary θ₂)
  have hryU : IsUnitary (tensorOp fun _ : Fin n => ryGate θ₁) :=
    (tensorOp_mul_conj_and_unitary (fun _ : Fin n => ryGate θ₁) (fun _ => 1)).2.2.2
      (fun _ => ryGate_isUnitary θ₁)
  have hrzP : IsPermInvariant (tensorOp fun _ : Fin n => rzGate θ₂) := fun σ =>
    permOp_conj_tensorOp σ (fun _ : Fin n => rzGate θ₂)
  have hryP : IsPermInvariant (tensorOp fun _ : Fin n => ryGate θ₁) := fun σ =>
    permOp_conj_tensorOp σ (fun _ : Fin n => ryGate θ₁)
  exact ⟨unitary_mul (unitary_mul hrnx.1 hrzU) hryU,
         permInv_mul (permInv_mul hrnx.2 hrzP) hryP⟩

private theorem innerC_mulVec_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (u v : ι → ℂ) :
    innerC (A *ᵥ u) v = innerC u (Aᴴ *ᵥ v) := by
  simp only [innerC, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem unitary_preserves_innerC {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : IsUnitary U) (u v : ι → ℂ) :
    innerC (U *ᵥ u) (U *ᵥ v) = innerC u v := by
  rw [innerC_mulVec_left, Matrix.mulVec_mulVec, hU.1, Matrix.one_mulVec]

private theorem innerC_conj {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    star (innerC u v) = innerC v u := by
  simp only [innerC, star_sum, star_mul', star_star]
  apply Finset.sum_congr rfl
  intro i _; ring

private theorem ketBra_trace {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) :
    (ketBra ψ * ketBra φ).trace = innerC φ ψ * innerC ψ φ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ketBra, Matrix.of_apply,
    innerC, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem normSq_innerC_le {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    Complex.normSq (innerC u v) ≤ normSqC u * normSqC v := by
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, Complex.normSq (u i * v j - u j * v i) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have hid : (∑ i : ι, ∑ j : ι, Complex.normSq (u i * v j - u j * v i)) =
      2 * (normSqC u * normSqC v - Complex.normSq (innerC u v)) := by
    have hterm : ∀ i j : ι,
        (Complex.normSq (u i * v j - u j * v i) : ℂ) =
          (Complex.normSq (u i) : ℂ) * (Complex.normSq (v j) : ℂ) +
          (Complex.normSq (u j) : ℂ) * (Complex.normSq (v i) : ℂ) -
          (star (u i) * v i) * (star (v j) * u j) -
          (star (v i) * u i) * (star (u j) * v j) := by
      intro i j
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_conj_mul_self]
      simp only [map_sub, map_mul, Complex.star_def]
      ring
    have hc : ((∑ i : ι, ∑ j : ι, Complex.normSq (u i * v j - u j * v i) : ℝ) : ℂ) =
        ((2 * (normSqC u * normSqC v - Complex.normSq (innerC u v)) : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, hterm]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : (∑ i : ι, ∑ j : ι, (Complex.normSq (u i) : ℂ) * (Complex.normSq (v j) : ℂ)) =
          (normSqC u : ℂ) * (normSqC v : ℂ) := by
        simp only [normSqC, Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hs2 : (∑ i : ι, ∑ j : ι, (Complex.normSq (u j) : ℂ) * (Complex.normSq (v i) : ℂ)) =
          (normSqC u : ℂ) * (normSqC v : ℂ) := by
        rw [Finset.sum_comm]; exact hs1
      have hs3 : (∑ i : ι, ∑ j : ι, (star (u i) * v i) * (star (v j) * u j)) =
          innerC u v * innerC v u := by
        simp only [innerC, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hs4 : (∑ i : ι, ∑ j : ι, (star (v i) * u i) * (star (u j) * v j)) =
          innerC v u * innerC u v := by
        simp only [innerC, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hs1, hs2, hs3, hs4]
      have hni : (Complex.normSq (innerC u v) : ℂ) = innerC v u * innerC u v := by
        rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, innerC_conj]
      push_cast; rw [hni]; ring
    exact Complex.ofReal_injective hc
  linarith

private theorem reuploadUnitary_unitary_and_covariant {n : ℕ}
    (layers : List (Matrix (Bitstring n) (Bitstring n) ℂ))
    (hU : ∀ U ∈ layers, IsUnitary U)
    (hP : ∀ U ∈ layers, IsPermInvariant U) :
    (∀ x, IsUnitary (reuploadUnitary n layers x)) ∧
    (∀ σ x, reuploadUnitary n layers (permWord σ x) =
      permOp σ * reuploadUnitary n layers x * (permOp σ)ᴴ) := by
  induction layers with
  | nil =>
    refine ⟨fun _ => ⟨by simp [reuploadUnitary], by simp [reuploadUnitary]⟩, fun σ _ => ?_⟩
    simp [reuploadUnitary, (permOp_isUnitary σ).2]
  | cons U rest ih =>
    have hU_U : IsUnitary U := hU U (by simp)
    have hP_U : IsPermInvariant U := hP U (by simp)
    have hih := ih (fun W hW => hU W (by simp [hW])) (fun W hW => hP W (by simp [hW]))
    have hV_U : ∀ x, IsUnitary (encodeLayer n x) := fun x =>
      (tensorOp_mul_conj_and_unitary (fun k => encodeGate (x k)) (fun _ => 1)).2.2.2
        (fun k => baseGateWithAngle_isUnitary sicAngle (x k))
    have hV_cov : ∀ σ x, encodeLayer n (permWord σ x) =
        permOp σ * encodeLayer n x * (permOp σ)ᴴ := fun σ x =>
      (permOp_conj_tensorOp σ (fun k => encodeGate (x k))).symm
    refine ⟨fun x => unitary_mul (unitary_mul (hih.1 x) (hV_U x)) hU_U, fun σ x => ?_⟩
    have hPσ := permOp_isUnitary σ
    simp only [reuploadUnitary]
    rw [hih.2 σ x, hV_cov σ x]
    conv_lhs => rw [← hP_U σ]
    simp only [Matrix.mul_assoc]
    have hcancel : ∀ M : Matrix (Bitstring n) (Bitstring n) ℂ,
        (permOp σ)ᴴ * (permOp σ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, hPσ.1, Matrix.one_mul]
    rw [hcancel, hcancel]

/-- **Claim `c003` (§3.1, §§3.3–3.4, Eqs. (3)–(7), Figs. 2, 5, 6)**:
(1) Tensor covariance `V(Π_σ(x)) = U_σ V(x) U_σᴴ` holds for all permutations `σ ∈ S_n`
(specializing to swaps `Π_{ij}` where `U_σᴴ = U_σ`).
(2) The Figure 5 parameterized layer `paramLayer n θ₁ θ₂ θ₃` is unitary and permutation-invariant
for every `σ ∈ S_n`.
(3) For arbitrary `L`-layer data re-uploading over unitary permutation-invariant layers (including
both the single-layer Eq. (7) circuit and `L`-layer Fig. 6 repetitions of `paramLayer`), the
variational quantum kernel `K_θ(x, y)` equals the zero-state measurement probability
`|⟨0| W(y)ᴴ W(x) |0⟩|²` and Frobenius trace `Tr(ρ_θ(x) ρ_θ(y))`, lies in `[0, 1]`, is symmetric,
equals `1` on the diagonal, has a positive semidefinite Gram matrix on every finite sample set,
and is exactly permutation-invariant: `K_θ(Π_σ(x), Π_σ(y)) = K_θ(x, y)`. -/
theorem tensor_covariance_and_reuploading_kernel_invariance :
    (∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Base),
      encodeLayer n (permWord σ x) = permOp σ * encodeLayer n x * (permOp σ)ᴴ) ∧
    (∀ {n : ℕ} (θ₁ θ₂ θ₃ : ℝ),
      IsUnitary (paramLayer n θ₁ θ₂ θ₃) ∧ IsPermInvariant (paramLayer n θ₁ θ₂ θ₃)) ∧
    (∀ {n : ℕ} (layers : List (Matrix (Bitstring n) (Bitstring n) ℂ)),
      (∀ U ∈ layers, IsUnitary U) →
      (∀ U ∈ layers, IsPermInvariant U) →
      (∀ x y : Fin n → Base,
        let Wx := reuploadUnitary n layers x
        let Wy := reuploadUnitary n layers y
        let ρx := ketBra (Wx *ᵥ ketZero n)
        let ρy := ketBra (Wy *ᵥ ketZero n)
        dnaKernel n layers x y = Complex.normSq (innerC (ketZero n) ((Wyᴴ * Wx) *ᵥ ketZero n)) ∧
        (dnaKernel n layers x y : ℂ) = (ρx * ρy).trace ∧
        0 ≤ dnaKernel n layers x y ∧
        dnaKernel n layers x y ≤ 1 ∧
        dnaKernel n layers x y = dnaKernel n layers y x ∧
        dnaKernel n layers x x = 1) ∧
      (∀ {m : ℕ} (xs : Fin m → Fin n → Base) (c : Fin m → ℝ),
        0 ≤ ∑ a : Fin m, ∑ b : Fin m, c a * c b * dnaKernel n layers (xs a) (xs b)) ∧
      (∀ (σ : Equiv.Perm (Fin n)) (x y : Fin n → Base),
        dnaKernel n layers (permWord σ x) (permWord σ y) = dnaKernel n layers x y)) ∧
    (∀ {n L : ℕ} (θ₁ θ₂ θ₃ : Fin L → ℝ) (σ : Equiv.Perm (Fin n)) (x y : Fin n → Base),
      let layers := List.ofFn fun l : Fin L => paramLayer n (θ₁ l) (θ₂ l) (θ₃ l)
      dnaKernel n layers (permWord σ x) (permWord σ y) = dnaKernel n layers x y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n σ x
    exact (permOp_conj_tensorOp σ (fun k => encodeGate (x k))).symm
  · intro n θ₁ θ₂ θ₃
    exact paramLayer_isUnitary_and_permInv n θ₁ θ₂ θ₃
  · intro n layers hU hP
    have hW := reuploadUnitary_unitary_and_covariant layers hU hP
    have hzero_norm : normSqC (ketZero n) = 1 := by
      simp only [normSqC, ketZero]
      rw [Finset.sum_eq_single (0 : Bitstring n)]
      · simp
      · intro s _ hs; simp [hs]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hnorm_W : ∀ x, normSqC (reuploadUnitary n layers x *ᵥ ketZero n) = 1 := by
      intro x
      have h1 : innerC (reuploadUnitary n layers x *ᵥ ketZero n)
          (reuploadUnitary n layers x *ᵥ ketZero n) = innerC (ketZero n) (ketZero n) :=
        unitary_preserves_innerC (hW.1 x) _ _
      have hself : ∀ u : Bitstring n → ℂ, innerC u u = (normSqC u : ℂ) := fun u => by
        simp only [innerC, normSqC, Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro i _; rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
      rw [hself, hself, hzero_norm] at h1
      exact Complex.ofReal_injective h1
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      dsimp only
      have hamp : innerC (reuploadUnitary n layers y *ᵥ ketZero n)
          (reuploadUnitary n layers x *ᵥ ketZero n) =
          innerC (ketZero n) (((reuploadUnitary n layers y)ᴴ * reuploadUnitary n layers x) *ᵥ ketZero n) := by
        rw [innerC_mulVec_left, Matrix.mulVec_mulVec]
      have htr : (dnaKernel n layers x y : ℂ) =
          (ketBra (reuploadUnitary n layers x *ᵥ ketZero n) *
           ketBra (reuploadUnitary n layers y *ᵥ ketZero n)).trace := by
        rw [ketBra_trace, dnaKernel, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, innerC_conj,
          mul_comm]
      have hle1 : dnaKernel n layers x y ≤ 1 := by
        have hb := normSq_innerC_le (reuploadUnitary n layers y *ᵥ ketZero n)
          (reuploadUnitary n layers x *ᵥ ketZero n)
        rw [hnorm_W y, hnorm_W x, mul_one] at hb
        exact hb
      have hsymm : dnaKernel n layers x y = dnaKernel n layers y x := by
        simp only [dnaKernel]
        rw [← innerC_conj, Complex.star_def, Complex.normSq_conj]
      have hdiag : dnaKernel n layers x x = 1 := by
        simp only [dnaKernel]
        rw [unitary_preserves_innerC (hW.1 x)]
        have hself : innerC (ketZero n) (ketZero n) = (normSqC (ketZero n) : ℂ) := by
          simp only [innerC, normSqC, Complex.ofReal_sum]
          apply Finset.sum_congr rfl
          intro i _; rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
        rw [hself, hzero_norm]; simp
      exact ⟨by simp only [dnaKernel, hamp], htr, Complex.normSq_nonneg _, hle1, hsymm, hdiag⟩
    · intro m xs c
      have hgram : ∑ a : Fin m, ∑ b : Fin m, c a * c b * dnaKernel n layers (xs a) (xs b) =
          ∑ s : Bitstring n, ∑ t : Bitstring n,
            Complex.normSq (∑ a : Fin m, (c a : ℂ) *
              (reuploadUnitary n layers (xs a) *ᵥ ketZero n) s *
              star ((reuploadUnitary n layers (xs a) *ᵥ ketZero n) t)) := by
        apply Complex.ofReal_injective
        simp only [Complex.ofReal_sum]
        have hlhs : (∑ a : Fin m, ∑ b : Fin m,
            ((c a * c b * dnaKernel n layers (xs a) (xs b) : ℝ) : ℂ)) =
            ∑ a : Fin m, ∑ b : Fin m, (c a : ℂ) * (c b : ℂ) *
              (innerC (reuploadUnitary n layers (xs b) *ᵥ ketZero n)
                (reuploadUnitary n layers (xs a) *ᵥ ketZero n) *
               innerC (reuploadUnitary n layers (xs a) *ᵥ ketZero n)
                (reuploadUnitary n layers (xs b) *ᵥ ketZero n)) := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          have hns : (dnaKernel n layers (xs a) (xs b) : ℂ) =
              innerC (reuploadUnitary n layers (xs b) *ᵥ ketZero n)
                (reuploadUnitary n layers (xs a) *ᵥ ketZero n) *
              innerC (reuploadUnitary n layers (xs a) *ᵥ ketZero n)
                (reuploadUnitary n layers (xs b) *ᵥ ketZero n) := by
            rw [dnaKernel, Complex.normSq_eq_conj_mul_self, ← Complex.star_def, innerC_conj, mul_comm]
          push_cast; rw [hns]
        rw [hlhs]
        let ψ := fun a : Fin m => reuploadUnitary n layers (xs a) *ᵥ ketZero n
        have hrhs : (∑ s : Bitstring n, ∑ t : Bitstring n,
            (Complex.normSq (∑ a : Fin m, (c a : ℂ) * ψ a s * star (ψ a t)) : ℂ)) =
            ∑ a : Fin m, ∑ b : Fin m, (c a : ℂ) * (c b : ℂ) *
              (∑ s : Bitstring n, star (ψ b s) * ψ a s) *
              (∑ t : Bitstring n, star (ψ a t) * ψ b t) := by
          let F : Bitstring n → Bitstring n → Fin m → Fin m → ℂ := fun s t a b =>
            ((c a : ℂ) * (c b : ℂ)) * (star (ψ b s) * ψ a s) * (star (ψ a t) * ψ b t)
          have hexp : ∀ s t : Bitstring n,
              (Complex.normSq (∑ a : Fin m, (c a : ℂ) * ψ a s * star (ψ a t)) : ℂ) =
              ∑ a : Fin m, ∑ b : Fin m, F s t a b := by
            intro s t
            rw [Complex.normSq_eq_conj_mul_self, ← Complex.star_def, star_sum,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro b _
            dsimp only [F]
            simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
            rw [show (starRingEnd ℂ) ((starRingEnd ℂ) (ψ a t)) = ψ a t from Complex.conj_conj _]
            ring
          simp_rw [hexp]
          have hswap4 : (∑ s : Bitstring n, ∑ t : Bitstring n, ∑ a : Fin m, ∑ b : Fin m, F s t a b) =
              ∑ a : Fin m, ∑ b : Fin m, ∑ s : Bitstring n, ∑ t : Bitstring n, F s t a b := by
            calc (∑ s, ∑ t, ∑ a, ∑ b, F s t a b)
                = ∑ s, ∑ a, ∑ t, ∑ b, F s t a b := by
                  apply Finset.sum_congr rfl; intro s _; exact Finset.sum_comm
              _ = ∑ a, ∑ s, ∑ t, ∑ b, F s t a b := Finset.sum_comm
              _ = ∑ a, ∑ s, ∑ b, ∑ t, F s t a b := by
                  apply Finset.sum_congr rfl; intro a _
                  apply Finset.sum_congr rfl; intro s _
                  exact Finset.sum_comm
              _ = ∑ a, ∑ b, ∑ s, ∑ t, F s t a b := by
                  apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
          rw [hswap4]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          simp only [F, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hrhs]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        simp only [innerC, ψ]; ring
      rw [hgram]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    · intro σ x y
      simp only [dnaKernel]
      rw [hW.2 σ x, hW.2 σ y]
      have hPσ := permOp_isUnitary σ
      have hket_inv : (permOp σ)ᴴ *ᵥ ketZero n = ketZero n := by
        rw [permOp_conjTranspose]; exact permOp_mulVec_ketZero σ.symm
      rw [← Matrix.mulVec_mulVec, hket_inv, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hket_inv, ← Matrix.mulVec_mulVec]
      rw [unitary_preserves_innerC hPσ]
  · intro n L θ₁ θ₂ θ₃ σ x y
    dsimp only
    let layers := List.ofFn fun l : Fin L => paramLayer n (θ₁ l) (θ₂ l) (θ₃ l)
    have hU : ∀ U ∈ layers, IsUnitary U := by
      intro U hU
      rw [List.mem_ofFn] at hU
      rcases hU with ⟨l, rfl⟩
      exact (paramLayer_isUnitary_and_permInv n (θ₁ l) (θ₂ l) (θ₃ l)).1
    have hP : ∀ U ∈ layers, IsPermInvariant U := by
      intro U hU
      rw [List.mem_ofFn] at hU
      rcases hU with ⟨l, rfl⟩
      exact (paramLayer_isUnitary_and_permInv n (θ₁ l) (θ₂ l) (θ₃ l)).2
    have hW := reuploadUnitary_unitary_and_covariant layers hU hP
    simp only [dnaKernel]
    rw [hW.2 σ x, hW.2 σ y]
    have hPσ := permOp_isUnitary σ
    have hket_inv : (permOp σ)ᴴ *ᵥ ketZero n = ketZero n := by
      rw [permOp_conjTranspose]; exact permOp_mulVec_ketZero σ.symm
    rw [← Matrix.mulVec_mulVec, hket_inv, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hket_inv, ← Matrix.mulVec_mulVec]
    rw [unitary_preserves_innerC hPσ]

/-! ## Section 4: `R_{NX}` Compilation, Gate Count & Hoeffding Shot Complexity (`c004`) -/

/-- Number of elementary single-qubit gates (`R_y`, `P`) in `encodeGate b`. -/
def baseGateCount : Base → ℕ
  | .A => 0
  | .T => 1
  | .G => 2
  | .C => 2

/-- Total single-qubit gates in encoding layer `V(x)`. -/
def encodingGateCount {n : ℕ} (x : Fin n → Base) : ℕ :=
  ∑ k : Fin n, baseGateCount (x k)

/-- Elementary 1-qubit gates in one Figure 5 parameterized layer (`n` `R_y`, `n` `R_z`,
plus `2n` `H` and `1` `R_z(θ₃)` from the `H^{⊗ n} R_{NZ}(θ₃) H^{⊗ n}` compilation). -/
def paramLayer1QGates (n : ℕ) : ℕ :=
  4 * n + if n = 0 then 0 else 1

/-- CNOT ladder gates in the `R_{NZ}(θ₃)` compilation (`2(n - 1)` for `n ≥ 1`). -/
def paramLayerCNOTs (n : ℕ) : ℕ :=
  if n = 0 then 0 else 2 * (n - 1)

/-- Total elementary gates in one Figure 5 parameterized layer. -/
def paramLayerTotalGates (n : ℕ) : ℕ :=
  paramLayer1QGates n + paramLayerCNOTs n

/-- Total elementary gates for a single execution of the `L`-layer re-uploading kernel circuit
comparing `x` and `y` (`L` forward + `L` adjoint copies of `V` and `U`). -/
def kernelCircuitGates {n : ℕ} (L : ℕ) (x y : Fin n → Base) : ℕ :=
  L * (encodingGateCount x + encodingGateCount y + 2 * paramLayerTotalGates n)

/-- Trainable parameters in an `L`-layer permutation-invariant kernel circuit (`3 L`). -/
def trainableParamCount (L : ℕ) : ℕ := 3 * L

/-- Single-shot Bernoulli measurement distribution on `Bool` (`true` = `|0⟩^{⊗ n}` outcome). -/
def bernoulliDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  prob := fun b => if b then p else 1 - p
  nonneg := fun b => by cases b <;> dsimp <;> linarith
  sum_one := by simp

/-- Indicator value of a single `|0⟩^{⊗ n}` measurement shot (`true ↦ 1`, `false ↦ 0`). -/
def shotVal : Bool → ℝ
  | true => 1
  | false => 0

/-- Independent `M`-shot product distribution on `Fin M → Bool`. -/
def iidShotDist (M : ℕ) (d : FinDist Bool) : FinDist (Fin M → Bool) where
  prob := fun ω => ∏ r : Fin M, d.prob (ω r)
  nonneg := fun ω => Finset.prod_nonneg fun r _ => d.nonneg (ω r)
  sum_one := by
    have h := (Fintype.prod_sum (fun (_ : Fin M) (b : Bool) => d.prob b)).symm
    rw [h]
    exact Finset.prod_eq_one fun _ _ => d.sum_one

private theorem hadamard_mul_self : hadamard * hadamard = 1 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have h : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, one_pow, hsq2]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2
        = (((1 / Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]
      _ = ((1 / 2 : ℝ) : ℂ) := by rw [h]
      _ = (1 / 2 : ℂ) := by push_cast; rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamard, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.one_apply, ite_true, ite_false, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
  · linear_combination 2 * hinv2
  · ring
  · ring
  · linear_combination 2 * hinv2

private theorem hadamard_conj_pauliZ : hadamard * pauliZ * hadamard = pauliX := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    have h : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by rw [div_pow, one_pow, hsq2]
    calc ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2
        = (((1 / Real.sqrt 2) ^ 2 : ℝ) : ℂ) := by rw [Complex.ofReal_pow]
      _ = ((1 / 2 : ℝ) : ℂ) := by rw [h]
      _ = (1 / 2 : ℂ) := by push_cast; rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [hadamard, pauliZ, pauliX, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
  · ring
  · linear_combination 2 * hinv2
  · linear_combination 2 * hinv2
  · ring

private theorem bernoulli_mgf_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (bernoulliDist p hp0 hp1).expect (fun b => Real.exp (t * (shotVal b - p))) ≤
      Real.exp (t ^ 2 / 8) := by
  have hsum : (bernoulliDist p hp0 hp1).expect (fun b => Real.exp (t * (shotVal b - p))) =
      p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (t * (0 - p)) := by
    simp [FinDist.expect, bernoulliDist, shotVal]
  rw [hsum]
  by_cases hpz : p = 0
  · subst hpz; simp; exact div_nonneg (sq_nonneg t) (by norm_num)
  by_cases hpone : p = 1
  · subst hpone; simp; exact div_nonneg (sq_nonneg t) (by norm_num)
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
  have h1p_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hpone]
  -- Define φ(u) = log(1 - p + p * exp(u)) - p * u - u^2 / 8 and show φ(u) ≤ 0 via φ'(0) = 0, φ'' ≤ 0
  let denom : ℝ → ℝ := fun u => (1 - p) + p * Real.exp u
  have hdenom_pos : ∀ u, 0 < denom u := fun u => by
    dsimp only [denom]; positivity
  let φ : ℝ → ℝ := fun u => Real.log (denom u) - p * u - u ^ 2 / 8
  let φ' : ℝ → ℝ := fun u => p * Real.exp u / denom u - p - u / 4
  have hderiv1 : ∀ u, HasDerivAt φ (φ' u) u := by
    intro u
    have hd : HasDerivAt denom (p * Real.exp u) u := by
      have h1 := (Real.hasDerivAt_exp u).const_mul p
      simpa [denom] using h1.const_add (1 - p)
    have hlog := hd.log (ne_of_gt (hdenom_pos u))
    have hlin : HasDerivAt (fun x => p * x) p u := by simpa using (hasDerivAt_id u).const_mul p
    have hquad : HasDerivAt (fun x => x ^ 2 / 8) (u / 4) u := by
      have hq1 := (hasDerivAt_pow 2 u).div_const (8 : ℝ)
      have hq2 : ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 8 = u / 4 := by norm_num; ring
      rwa [hq2] at hq1
    exact (hlog.sub hlin).sub hquad
  have hderiv2 : ∀ u, HasDerivAt φ'
      ((1 - p) * p * Real.exp u / denom u ^ 2 - 1 / 4) u := by
    intro u
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul p
    have hden : HasDerivAt denom (p * Real.exp u) u := by
      simpa [denom] using hnum.const_add (1 - p)
    have hq := hnum.div hden (ne_of_gt (hdenom_pos u))
    have hq' : HasDerivAt (fun x => p * Real.exp x / denom x)
        ((1 - p) * p * Real.exp u / denom u ^ 2) u := by
      convert hq using 1
      dsimp only [denom]; ring
    have hsub1 := hq'.sub (hasDerivAt_const u p)
    have hsub2 := hsub1.sub ((hasDerivAt_id u).div_const (4 : ℝ))
    convert hsub2 using 1
    · ext x; simp [φ']
    · ring
  have hderiv2_le : ∀ u, deriv φ' u ≤ 0 := by
    intro u
    rw [(hderiv2 u).deriv]
    have hd2 : 0 < denom u ^ 2 := sq_pos_of_pos (hdenom_pos u)
    rw [sub_nonpos, div_le_iff₀ hd2]
    dsimp only [denom]
    nlinarith [sq_nonneg ((1 - p) - p * Real.exp u)]
  have hφ'_anti : Antitone φ' :=
    antitone_of_deriv_nonpos (fun u => (hderiv2 u).differentiableAt) hderiv2_le
  have hφ'0 : φ' 0 = 0 := by
    dsimp only [φ', denom]; simp
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ, denom]; simp
  have hφ_le : φ t ≤ 0 := by
    by_cases ht : 0 ≤ t
    · have h := antitoneOn_of_deriv_nonpos (convex_Ici (0 : ℝ))
        (fun u _ => (hderiv1 u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv1 u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv1 u).deriv]
          have : φ' u ≤ φ' 0 := hφ'_anti (le_of_lt (by simpa [interior_Ici] using hu))
          linarith [hφ'0])
      have := h (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht
      linarith [hφ0]
    · push Not at ht
      have h := monotoneOn_of_deriv_nonneg (convex_Iic (0 : ℝ))
        (fun u _ => (hderiv1 u).continuousAt.continuousWithinAt)
        (fun u _ => (hderiv1 u).differentiableAt.differentiableWithinAt)
        (fun u hu => by
          rw [(hderiv1 u).deriv]
          have : φ' 0 ≤ φ' u := hφ'_anti (le_of_lt (by simpa [interior_Iic] using hu))
          linarith [hφ'0])
      have := h (le_of_lt ht) (le_rfl : (0 : ℝ) ∈ Set.Iic 0) (le_of_lt ht)
      linarith [hφ0]
  have hlog_le : Real.log (denom t) ≤ p * t + t ^ 2 / 8 := by
    dsimp only [φ] at hφ_le; linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (hdenom_pos t)] at hexp_le
  have hmul_pos : 0 < Real.exp (-p * t) := Real.exp_pos _
  have hstep := mul_le_mul_of_nonneg_left hexp_le (le_of_lt hmul_pos)
  calc p * Real.exp (t * (1 - p)) + (1 - p) * Real.exp (t * (0 - p))
      = Real.exp (-p * t) * denom t := by
        dsimp only [denom]
        rw [mul_add, ← mul_assoc, mul_comm (Real.exp (-p * t)) p, mul_assoc, ← Real.exp_add]
        have h1 : -p * t + t = t * (1 - p) := by ring
        have h2 : -p * t = t * (0 - p) := by ring
        rw [h1, h2]; ring
    _ ≤ Real.exp (-p * t) * Real.exp (p * t + t ^ 2 / 8) := hstep
    _ = Real.exp (t ^ 2 / 8) := by
        rw [← Real.exp_add]; congr 1; ring

private theorem iidShotDist_expect_prod (M : ℕ) (d : FinDist Bool) (g : Fin M → Bool → ℝ) :
    (iidShotDist M d).expect (fun ω => ∏ r : Fin M, g r (ω r)) =
      ∏ r : Fin M, d.expect (g r) := by
  simp only [FinDist.expect, iidShotDist]
  have hps := Fintype.prod_sum (fun (r : Fin M) (b : Bool) => d.prob b * g r b)
  rw [hps]
  apply Finset.sum_congr rfl
  intro ω _
  exact (Finset.prod_mul_distrib).symm

private theorem iidShotDist_expect_coord (M : ℕ) (d : FinDist Bool) (r₀ : Fin M) (f : Bool → ℝ) :
    (iidShotDist M d).expect (fun ω => f (ω r₀)) = d.expect f := by
  let g : Fin M → Bool → ℝ := fun r b => if r = r₀ then f b else 1
  have h1 : (fun ω : Fin M → Bool => f (ω r₀)) = fun ω => ∏ r : Fin M, g r (ω r) := by
    ext ω
    symm
    rw [Finset.prod_eq_single r₀]
    · simp [g]
    · intro r _ hr; simp [g, hr]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h1, iidShotDist_expect_prod]
  rw [Finset.prod_eq_single r₀]
  · simp [g]
  · intro r _ hr
    simp only [g, hr, ite_false, FinDist.expect, mul_one]
    exact d.sum_one
  · intro h; exact False.elim (h (Finset.mem_univ _))

private theorem iidShotDist_upper_tail (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let d := bernoulliDist p hp0 hp1
    let emp := fun ω : Fin M → Bool => (∑ r : Fin M, shotVal (ω r)) / (M : ℝ)
    eventProb (iidShotDist M d) (Finset.univ.filter fun ω => ε < emp ω - p) ≤
      Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  dsimp only
  set d := bernoulliDist p hp0 hp1
  set emp := fun ω : Fin M → Bool => (∑ r : Fin M, shotVal (ω r)) / (M : ℝ)
  set S := Finset.univ.filter fun ω : Fin M → Bool => ε < emp ω - p
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set t : ℝ := 4 * ε
  have ht_pos : 0 < t := by positivity
  -- Markov's inequality on exp(t * ∑ (shotVal - p))
  have hmarkov : Real.exp (t * (M : ℝ) * ε) * eventProb (iidShotDist M d) S ≤
      (iidShotDist M d).expect (fun ω => ∏ r : Fin M, Real.exp (t * (shotVal (ω r) - p))) := by
    rw [eventProb, Finset.mul_sum, FinDist.expect]
    have hle1 : ∑ ω ∈ S, Real.exp (t * (M : ℝ) * ε) * (iidShotDist M d).prob ω ≤
        ∑ ω ∈ S, (iidShotDist M d).prob ω * ∏ r : Fin M, Real.exp (t * (shotVal (ω r) - p)) := by
      apply Finset.sum_le_sum
      intro ω hω
      have hgt : ε < emp ω - p := (Finset.mem_filter.mp hω).2
      have hsum_eq : ∑ r : Fin M, t * (shotVal (ω r) - p) = t * (M : ℝ) * (emp ω - p) := by
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, emp]
        field_simp
      rw [← Real.exp_sum, hsum_eq, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_pos ht_pos hMpos])) ((iidShotDist M d).nonneg ω)
    refine le_trans hle1 (Finset.sum_le_univ_sum_of_nonneg fun ω => ?_)
    exact mul_nonneg ((iidShotDist M d).nonneg ω) (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hmgf : (iidShotDist M d).expect (fun ω => ∏ r : Fin M, Real.exp (t * (shotVal (ω r) - p))) ≤
      Real.exp ((M : ℝ) * (t ^ 2 / 8)) := by
    rw [iidShotDist_expect_prod M d (fun _ b => Real.exp (t * (shotVal b - p)))]
    have hnn : 0 ≤ d.expect (fun b => Real.exp (t * (shotVal b - p))) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (d.nonneg b) (le_of_lt (Real.exp_pos _))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hnn (bernoulli_mgf_le p hp0 hp1 t) M
  have hcomb := le_trans hmarkov hmgf
  have hexp_pos : 0 < Real.exp (t * (M : ℝ) * ε) := Real.exp_pos _
  rw [← le_div_iff₀' hexp_pos] at hcomb
  refine le_trans hcomb (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 1; dsimp only [t]; ring

private theorem iidShotDist_lower_tail (M : ℕ) (hM : 1 ≤ M) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    let d := bernoulliDist p hp0 hp1
    let emp := fun ω : Fin M → Bool => (∑ r : Fin M, shotVal (ω r)) / (M : ℝ)
    eventProb (iidShotDist M d) (Finset.univ.filter fun ω => ε < p - emp ω) ≤
      Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
  dsimp only
  set d := bernoulliDist p hp0 hp1
  set emp := fun ω : Fin M → Bool => (∑ r : Fin M, shotVal (ω r)) / (M : ℝ)
  set S := Finset.univ.filter fun ω : Fin M → Bool => ε < p - emp ω
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set t : ℝ := -(4 * ε)
  have hmarkov : Real.exp (4 * ε * (M : ℝ) * ε) * eventProb (iidShotDist M d) S ≤
      (iidShotDist M d).expect (fun ω => ∏ r : Fin M, Real.exp (t * (shotVal (ω r) - p))) := by
    rw [eventProb, Finset.mul_sum, FinDist.expect]
    have hle1 : ∑ ω ∈ S, Real.exp (4 * ε * (M : ℝ) * ε) * (iidShotDist M d).prob ω ≤
        ∑ ω ∈ S, (iidShotDist M d).prob ω * ∏ r : Fin M, Real.exp (t * (shotVal (ω r) - p)) := by
      apply Finset.sum_le_sum
      intro ω hω
      have hgt : ε < p - emp ω := (Finset.mem_filter.mp hω).2
      have hsum_eq : ∑ r : Fin M, t * (shotVal (ω r) - p) = 4 * ε * (M : ℝ) * (p - emp ω) := by
        simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, emp, t]
        field_simp; ring
      rw [← Real.exp_sum, hsum_eq, mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by nlinarith [mul_pos hε hMpos])) ((iidShotDist M d).nonneg ω)
    refine le_trans hle1 (Finset.sum_le_univ_sum_of_nonneg fun ω => ?_)
    exact mul_nonneg ((iidShotDist M d).nonneg ω) (Finset.prod_nonneg fun _ _ => le_of_lt (Real.exp_pos _))
  have hmgf : (iidShotDist M d).expect (fun ω => ∏ r : Fin M, Real.exp (t * (shotVal (ω r) - p))) ≤
      Real.exp ((M : ℝ) * (t ^ 2 / 8)) := by
    rw [iidShotDist_expect_prod M d (fun _ b => Real.exp (t * (shotVal b - p)))]
    have hnn : 0 ≤ d.expect (fun b => Real.exp (t * (shotVal b - p))) :=
      Finset.sum_nonneg fun b _ => mul_nonneg (d.nonneg b) (le_of_lt (Real.exp_pos _))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hnn (bernoulli_mgf_le p hp0 hp1 t) M
  have hcomb := le_trans hmarkov hmgf
  have hexp_pos : 0 < Real.exp (4 * ε * (M : ℝ) * ε) := Real.exp_pos _
  rw [← le_div_iff₀' hexp_pos] at hcomb
  refine le_trans hcomb (le_of_eq ?_)
  rw [← Real.exp_sub]
  congr 1; dsimp only [t]; ring

/-- **Claim `c004` (§§3.4–3.5, Gate & Sample Complexity)**:
(1) Exact algebraic compilation `H^{⊗ n} R_{NZ}(θ) H^{⊗ n} = R_{NX}(θ)`.
(2) Elementary gate counts as explicit functions of word length `n` and re-uploading depth `L`:
`encodingGateCount x ≤ 2 n`, `paramLayerTotalGates n ≤ 6 n`,
`kernelCircuitGates L x y ≤ 16 L n`, and `trainableParamCount L = 3 L` (giving `72` parameters
at `L = 24` as in §4.1).
(3) Exact finite-shot Hoeffding sample complexity for estimating any kernel value
`K_θ(x, y) ∈ [0, 1]` via `M` i.i.d. `|0⟩^{⊗ n}` measurement shots: the empirical frequency is
unbiased, satisfies the two-sided Hoeffding bound `Pr(|K̂ - K_θ| > ε) ≤ 2 exp(-2 M ε²)`, achieves
additive error `≤ ε` with confidence `≥ 1 - δ` whenever `M ≥ log(2/δ) / (2 ε²)`, and requires
at most `16 M L n` elementary gates in total. -/
theorem reuploading_gate_and_hoeffding_shot_complexity :
    (∀ (n : ℕ) (θ : ℝ),
      hadamardTensor n * rnzGate n θ * hadamardTensor n = rnxGate n θ) ∧
    (∀ {n : ℕ} (L : ℕ) (x y : Fin n → Base),
      encodingGateCount x ≤ 2 * n ∧
      paramLayerTotalGates n ≤ 6 * n ∧
      kernelCircuitGates L x y ≤ 16 * L * n ∧
      trainableParamCount 24 = 72) ∧
    (∀ {n M : ℕ} (L : ℕ) (layers : List (Matrix (Bitstring n) (Bitstring n) ℂ))
      (hU : ∀ U ∈ layers, IsUnitary U)
      (hP : ∀ U ∈ layers, IsPermInvariant U)
      (x y : Fin n → Base) {ε δ : ℝ},
        1 ≤ M → 0 < ε → 0 < δ →
        let p := dnaKernel n layers x y
        have hp0 : 0 ≤ p := (tensor_covariance_and_reuploading_kernel_invariance.2.2.1
          layers hU hP).1 x y |>.2.2.1
        have hp1 : p ≤ 1 := (tensor_covariance_and_reuploading_kernel_invariance.2.2.1
          layers hU hP).1 x y |>.2.2.2.1
        let d := bernoulliDist p hp0 hp1
        let emp := fun ω : Fin M → Bool => (∑ r : Fin M, shotVal (ω r)) / (M : ℝ)
        (iidShotDist M d).expect emp = p ∧
        eventProb (iidShotDist M d) (Finset.univ.filter fun ω => ε < |emp ω - p|) ≤
          2 * Real.exp (-2 * (M : ℝ) * ε ^ 2) ∧
        (Real.log (2 / δ) / (2 * ε ^ 2) ≤ (M : ℝ) →
          1 - δ ≤ eventProb (iidShotDist M d) (Finset.univ.filter fun ω => |emp ω - p| ≤ ε) ∧
          M * kernelCircuitGates L x y ≤ 16 * M * L * n)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n θ
    have hH2 : hadamardTensor n * hadamardTensor n = 1 := by
      rw [hadamardTensor,
        (tensorOp_mul_conj_and_unitary (fun _ : Fin n => hadamard) (fun _ : Fin n => hadamard)).1]
      simp only [hadamard_mul_self]
      exact (tensorOp_mul_conj_and_unitary (fun _ : Fin n => hadamard) (fun _ : Fin n => hadamard)).2.2.1
    have hHZ : hadamardTensor n * pauliZTensor n * hadamardTensor n = pauliXTensor n := by
      rw [hadamardTensor, pauliZTensor, pauliXTensor,
        (tensorOp_mul_conj_and_unitary (fun _ : Fin n => hadamard) (fun _ => pauliZ)).1,
        (tensorOp_mul_conj_and_unitary (fun _ : Fin n => hadamard * pauliZ) (fun _ => hadamard)).1]
      simp only [hadamard_conj_pauliZ]
    simp only [rnzGate, rnxGate, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hH2, hHZ]
  · intro n L x y
    have henc : ∀ w : Fin n → Base, encodingGateCount w ≤ 2 * n := fun w => by
      calc encodingGateCount w = ∑ k : Fin n, baseGateCount (w k) := rfl
        _ ≤ ∑ _k : Fin n, 2 := Finset.sum_le_sum fun k _ => by cases w k <;> decide
        _ = 2 * n := by simp [Nat.mul_comm]
    have hparam : paramLayerTotalGates n ≤ 6 * n := by
      unfold paramLayerTotalGates paramLayer1QGates paramLayerCNOTs
      split_ifs <;> omega
    have hkern : kernelCircuitGates L x y ≤ 16 * L * n := by
      unfold kernelCircuitGates
      have hx := henc x
      have hy := henc y
      calc L * (encodingGateCount x + encodingGateCount y + 2 * paramLayerTotalGates n)
          ≤ L * (2 * n + 2 * n + 2 * (6 * n)) := Nat.mul_le_mul_left L (by omega)
        _ = 16 * L * n := by ring
    exact ⟨henc x, hparam, hkern, rfl⟩
  · intro n M L layers hU hP x y ε δ hM hε hδ
    dsimp only
    set p := dnaKernel n layers x y
    have hkern_props := (tensor_covariance_and_reuploading_kernel_invariance.2.2.1 layers hU hP).1 x y
    have hp0 : 0 ≤ p := hkern_props.2.2.1
    have hp1 : p ≤ 1 := hkern_props.2.2.2.1
    set d := bernoulliDist p hp0 hp1
    set emp := fun ω : Fin M → Bool => (∑ r : Fin M, shotVal (ω r)) / (M : ℝ)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hunb : (iidShotDist M d).expect emp = p := by
      have hlin : (iidShotDist M d).expect emp =
          (∑ r : Fin M, (iidShotDist M d).expect (fun ω => shotVal (ω r))) / (M : ℝ) := by
        simp only [FinDist.expect, emp, Finset.sum_div, mul_div_assoc', Finset.mul_sum]
        rw [Finset.sum_comm]
      rw [hlin]
      have hcoord : ∀ r : Fin M, (iidShotDist M d).expect (fun ω => shotVal (ω r)) = p := fun r => by
        rw [iidShotDist_expect_coord]
        simp [FinDist.expect, d, bernoulliDist, shotVal]
      simp_rw [hcoord]
      simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hMpos]
    have htail : eventProb (iidShotDist M d) (Finset.univ.filter fun ω => ε < |emp ω - p|) ≤
        2 * Real.exp (-2 * (M : ℝ) * ε ^ 2) := by
      set Sabs := Finset.univ.filter fun ω : Fin M → Bool => ε < |emp ω - p|
      set Sup := Finset.univ.filter fun ω : Fin M → Bool => ε < emp ω - p
      set Slo := Finset.univ.filter fun ω : Fin M → Bool => ε < p - emp ω
      have hsub : Sabs ⊆ Sup ∪ Slo := by
        intro ω hω
        simp only [Sabs, Sup, Slo, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_union] at hω ⊢
        rcases lt_abs.mp hω with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (by linarith)
      have hle_u : eventProb (iidShotDist M d) Sabs ≤
          eventProb (iidShotDist M d) Sup + eventProb (iidShotDist M d) Slo := by
        calc eventProb (iidShotDist M d) Sabs
            ≤ eventProb (iidShotDist M d) (Sup ∪ Slo) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => (iidShotDist M d).nonneg ω
          _ ≤ eventProb (iidShotDist M d) Sup + eventProb (iidShotDist M d) Slo := by
              unfold eventProb
              have := Finset.sum_union_inter (s₁ := Sup) (s₂ := Slo) (f := (iidShotDist M d).prob)
              have hi : 0 ≤ ∑ ω ∈ Sup ∩ Slo, (iidShotDist M d).prob ω :=
                Finset.sum_nonneg fun ω _ => (iidShotDist M d).nonneg ω
              linarith
      have hu := iidShotDist_upper_tail M hM p hp0 hp1 hε
      have hl := iidShotDist_lower_tail M hM p hp0 hp1 hε
      linarith
    refine ⟨hunb, htail, ?_⟩
    intro hbudget
    have h2e : 0 < 2 * ε ^ 2 := by positivity
    have hlog_le : Real.log (2 / δ) ≤ 2 * (M : ℝ) * ε ^ 2 := by
      have h1 := (div_le_iff₀ h2e).mp hbudget
      linarith
    have hexp_le : 2 * Real.exp (-2 * (M : ℝ) * ε ^ 2) ≤ δ := by
      have h1 : Real.exp (-2 * (M : ℝ) * ε ^ 2) ≤ Real.exp (-Real.log (2 / δ)) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
      have h2 : (2 / δ)⁻¹ = δ / 2 := by field_simp
      rw [h2] at h1
      linarith
    have hcompl : eventProb (iidShotDist M d) (Finset.univ.filter fun ω => |emp ω - p| ≤ ε) +
        eventProb (iidShotDist M d) (Finset.univ.filter fun ω => ε < |emp ω - p|) = 1 := by
      unfold eventProb
      have hdisj : Disjoint
          (Finset.univ.filter fun ω : Fin M → Bool => |emp ω - p| ≤ ε)
          (Finset.univ.filter fun ω : Fin M → Bool => ε < |emp ω - p|) := by
        rw [Finset.disjoint_filter]
        intro ω _ h1 h2; linarith
      rw [← Finset.sum_union hdisj]
      have hunion : (Finset.univ.filter fun ω : Fin M → Bool => |emp ω - p| ≤ ε) ∪
          (Finset.univ.filter fun ω : Fin M → Bool => ε < |emp ω - p|) = Finset.univ := by
        ext ω; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact le_or_gt _ _
      rw [hunion]
      exact (iidShotDist M d).sum_one
    have hgates : kernelCircuitGates L x y ≤ 16 * L * n := by
      have henc : ∀ w : Fin n → Base, encodingGateCount w ≤ 2 * n := fun w => by
        calc encodingGateCount w = ∑ k : Fin n, baseGateCount (w k) := rfl
          _ ≤ ∑ _k : Fin n, 2 := Finset.sum_le_sum fun k _ => by cases w k <;> decide
          _ = 2 * n := by simp [Nat.mul_comm]
      have hparam : paramLayerTotalGates n ≤ 6 * n := by
        unfold paramLayerTotalGates paramLayer1QGates paramLayerCNOTs
        split_ifs <;> omega
      unfold kernelCircuitGates
      have hx := henc x
      have hy := henc y
      calc L * (encodingGateCount x + encodingGateCount y + 2 * paramLayerTotalGates n)
          ≤ L * (2 * n + 2 * n + 2 * (6 * n)) := Nat.mul_le_mul_left L (by omega)
        _ = 16 * L * n := by ring
    refine ⟨by linarith, ?_⟩
    calc M * kernelCircuitGates L x y ≤ M * (16 * L * n) := Nat.mul_le_mul_left M hgates
      _ = 16 * M * L * n := by ring

end QatlibQuantumMachineLearning.Papers.DNAInvQKern25
