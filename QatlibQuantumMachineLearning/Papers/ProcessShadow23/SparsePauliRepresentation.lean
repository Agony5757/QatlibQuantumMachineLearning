module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparseThresholdScale
public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparseTrainingCost
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Compact sparse Pauli-word representation, counted local Pauli coefficient
expansion, counted sparse-word comparison and grouping, qubit-degree term
bounds, sparse low-weight enumeration, and sparse stabilizer feature evaluation
for Algorithm 1 of Wadhwa & Doosti (arXiv:2310.02075v4). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ permMatrix)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped RealInnerProductSpace

/-- Compact sparse representation of an `n`-qubit Pauli word as a list of
`(site, axis)` pairs where `axis : Fin 3` encodes `X, Y, Z` (`axis.succ : Fin 4`). -/
abbrev SparsePauliWord (n : ℕ) := List (Fin n × Fin 3)

/-- A sparse Pauli word is canonical when its active sites are strictly
increasing, giving a unique normal form without duplicate sites. -/
def IsCanonicalSparseWord {n : ℕ} (w : SparsePauliWord n) : Prop :=
  (w.map Prod.fst).Pairwise (· < ·)

/-- Convert a sparse Pauli word to its dense `Fin n → Fin 4` function. -/
def sparseWordToDense {n : ℕ} : SparsePauliWord n → (Fin n → Fin 4)
  | [] => fun _ => 0
  | (site, axis) :: rest => fun i => if i = site then axis.succ else sparseWordToDense rest i

private theorem sparseWordToDense_eq_zero_of_notMem {n : ℕ} {w : SparsePauliWord n} {i : Fin n}
    (h : i ∉ w.map Prod.fst) : sparseWordToDense w i = 0 := by
  induction w with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [sparseWordToDense, h.1, ih h.2]

private theorem canonical_notMem_tail {n : ℕ} {s : Fin n} {a : Fin 3} {tl : SparsePauliWord n}
    (hCan : IsCanonicalSparseWord ((s, a) :: tl)) : s ∉ tl.map Prod.fst := by
  have hPair := List.pairwise_cons.mp hCan
  intro hMem
  exact (lt_irrefl s) (hPair.1 s hMem)

private theorem canonical_head_le_of_mem {n : ℕ} {s : Fin n} {a : Fin 3} {tl : SparsePauliWord n}
    (hCan : IsCanonicalSparseWord ((s, a) :: tl)) {i : Fin n}
    (hMem : i ∈ ((s, a) :: tl).map Prod.fst) : s ≤ i := by
  have hPair := List.pairwise_cons.mp hCan
  simp only [List.map_cons, List.mem_cons] at hMem
  rcases hMem with rfl | hTl
  · exact le_rfl
  · exact le_of_lt (hPair.1 i hTl)

/-- For a canonical sparse Pauli word, a site is nonidentity in the dense word
if and only if it appears in the sparse list. -/
theorem sparse_word_to_dense_ne_zero_iff {n : ℕ} {w : SparsePauliWord n}
    (hCan : IsCanonicalSparseWord w) (i : Fin n) :
    sparseWordToDense w i ≠ 0 ↔ i ∈ w.map Prod.fst := by
  induction w with
  | nil => simp [sparseWordToDense]
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    have hTlCan : IsCanonicalSparseWord tl := (List.pairwise_cons.mp hCan).2
    by_cases his : i = s
    · subst his
      simp [sparseWordToDense]
    · simp [sparseWordToDense, his, ih hTlCan]

/-- The Pauli weight of a canonical sparse Pauli word equals its list length. -/
theorem pauli_weight_sparse_word {n : ℕ} {w : SparsePauliWord n}
    (hCan : IsCanonicalSparseWord w) :
    pauliWeight (sparseWordToDense w) = w.length := by
  unfold pauliWeight
  have hEq : Finset.univ.filter (fun i : Fin n => sparseWordToDense w i ≠ 0) =
      (w.map Prod.fst).toFinset := by
    ext i
    simp [sparse_word_to_dense_ne_zero_iff hCan]
  have hNodup : (w.map Prod.fst).Nodup := hCan.imp ne_of_lt
  rw [hEq, List.toFinset_card_of_nodup hNodup, List.length_map]

/-- Canonical sparse Pauli words are uniquely determined by their dense Pauli
word: two canonical sparse words represent the same Pauli string if and only if
they are list-equal. -/
theorem canonical_sparse_word_inj {n : ℕ} {w₁ w₂ : SparsePauliWord n}
    (h₁ : IsCanonicalSparseWord w₁) (h₂ : IsCanonicalSparseWord w₂) :
    sparseWordToDense w₁ = sparseWordToDense w₂ ↔ w₁ = w₂ := by
  constructor
  · intro hEq
    induction w₁ generalizing w₂ with
    | nil =>
      cases w₂ with
      | nil => rfl
      | cons hd₂ tl₂ =>
        rcases hd₂ with ⟨s₂, a₂⟩
        have hVal := congrFun hEq s₂
        simp only [sparseWordToDense, ↓reduceIte] at hVal
        exact (Fin.succ_ne_zero a₂ hVal.symm).elim
    | cons hd₁ tl₁ ih =>
      rcases hd₁ with ⟨s₁, a₁⟩
      cases w₂ with
      | nil =>
        have hVal := congrFun hEq s₁
        simp only [sparseWordToDense, ↓reduceIte] at hVal
        exact (Fin.succ_ne_zero a₁ hVal).elim
      | cons hd₂ tl₂ =>
        rcases hd₂ with ⟨s₂, a₂⟩
        have h1Tl : IsCanonicalSparseWord tl₁ := (List.pairwise_cons.mp h₁).2
        have h2Tl : IsCanonicalSparseWord tl₂ := (List.pairwise_cons.mp h₂).2
        have hs1Mem : s₁ ∈ ((s₂, a₂) :: tl₂).map Prod.fst := by
          rw [← sparse_word_to_dense_ne_zero_iff h₂, ← hEq]
          simp [sparseWordToDense]
        have hs2Mem : s₂ ∈ ((s₁, a₁) :: tl₁).map Prod.fst := by
          rw [← sparse_word_to_dense_ne_zero_iff h₁, hEq]
          simp [sparseWordToDense]
        have hsEq : s₁ = s₂ := le_antisymm
          (canonical_head_le_of_mem h₁ hs2Mem)
          (canonical_head_le_of_mem h₂ hs1Mem)
        subst hsEq
        have haEq : a₁ = a₂ := by
          have hVal := congrFun hEq s₁
          simp only [sparseWordToDense, ↓reduceIte] at hVal
          exact Fin.succ_inj.mp hVal
        subst haEq
        have hTlEq : sparseWordToDense tl₁ = sparseWordToDense tl₂ := by
          funext i
          by_cases his : i = s₁
          · subst his
            rw [sparseWordToDense_eq_zero_of_notMem (canonical_notMem_tail h₁),
              sparseWordToDense_eq_zero_of_notMem (canonical_notMem_tail h₂)]
          · have hVal := congrFun hEq i
            simpa [sparseWordToDense, his] using hVal
        rw [ih h1Tl h2Tl hTlEq]
  · intro h
    rw [h]

/-- Counted elementwise equality test for two compact sparse Pauli words.
Each step inspects one `(site, axis)` entry and returns immediately on mismatch. -/
def compareSparsePauliWord {n : ℕ} : SparsePauliWord n → SparsePauliWord n → Bool × ℕ
  | [], [] => (true, 1)
  | [], _ :: _ => (false, 1)
  | _ :: _, [] => (false, 1)
  | (s₁, a₁) :: t₁, (s₂, a₂) :: t₂ =>
    if s₁ = s₂ ∧ a₁ = a₂ then
      let rest := compareSparsePauliWord t₁ t₂
      (rest.1, rest.2 + 1)
    else (false, 1)

/-- `compareSparsePauliWord` decides list equality (and hence dense Pauli
equality for canonical words) in at most `min w₁.length w₂.length + 1` steps,
independently of the register size `n`. -/
theorem compare_sparse_pauli_word_spec {n : ℕ} (w₁ w₂ : SparsePauliWord n) :
    ((compareSparsePauliWord w₁ w₂).1 = true ↔ w₁ = w₂) ∧
      (compareSparsePauliWord w₁ w₂).2 ≤ min w₁.length w₂.length + 1 := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ <;> simp [compareSparsePauliWord]
  | cons hd₁ t₁ ih =>
    rcases hd₁ with ⟨s₁, a₁⟩
    cases w₂ with
    | nil => simp [compareSparsePauliWord]
    | cons hd₂ t₂ =>
      rcases hd₂ with ⟨s₂, a₂⟩
      by_cases h : s₁ = s₂ ∧ a₁ = a₂
      · rcases h with ⟨rfl, rfl⟩
        obtain ⟨hIff, hCost⟩ := ih t₂
        refine ⟨?_, ?_⟩
        · simp [compareSparsePauliWord, hIff]
        · simp only [compareSparsePauliWord, and_self, ↓reduceIte, List.length_cons]
          omega
      · refine ⟨?_, ?_⟩
        · simp only [compareSparsePauliWord, h, ↓reduceIte, Bool.false_eq_true, false_iff]
          intro hEq
          have hHd := Prod.mk.inj (List.cons.inj hEq).1
          exact h hHd
        · simp only [compareSparsePauliWord, h, ↓reduceIte, List.length_cons]
          omega

/-- Single-qubit Pauli monomial column map: `X` and `Y` flip the basis bit,
while `I` and `Z` preserve it. -/
def pauliFlip (a : Fin 4) (b : Bool) : Bool :=
  if a = 1 ∨ a = 2 then !b else b

/-- Single-qubit Pauli monomial nonzero matrix entry at row `b`. -/
noncomputable def pauliEntry (a : Fin 4) (b : Bool) : ℂ :=
  if a = 0 ∨ a = 1 then 1
  else if a = 2 then (if b then Complex.I else -Complex.I)
  else (if b then -1 else 1)

private theorem pauliBool_eq_monomial (a : Fin 4) (x y : Bool) :
    pauliBool a x y = if y = pauliFlip a x then pauliEntry a x else 0 := by
  fin_cases a <;> cases x <;> cases y <;>
    norm_num [pauliBool, pauliYBool, PauliX, PauliZ, permMatrix, pauliFlip, pauliEntry]

private theorem pauliWord_eq_monomial {m : ℕ} (p : Fin m → Fin 4) (x y : Reg m) :
    pauliWord p x y =
      if y = (fun j => pauliFlip (p j) (x j)) then ∏ j, pauliEntry (p j) (x j) else 0 := by
  unfold pauliWord
  simp_rw [pauliBool_eq_monomial]
  by_cases h : y = (fun j => pauliFlip (p j) (x j))
  · subst h
    simp
  · rw [ite_eq_right h]
    have hNe : ∃ j : Fin m, y j ≠ pauliFlip (p j) (x j) := by
      by_contra hAll
      push Not at hAll
      exact h (funext hAll)
    obtain ⟨j, hj⟩ := hNe
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Explicit duplicate-free list of all `2^m` computational-basis bitstrings on
`m` qubits. -/
def allRegList : (m : ℕ) → List (Reg m)
  | 0 => [Fin.elim0]
  | m + 1 => (allRegList m).map (Fin.cons false) ++ (allRegList m).map (Fin.cons true)

private theorem allRegList_length (m : ℕ) : (allRegList m).length = 2 ^ m := by
  induction m with
  | zero => simp [allRegList]
  | succ m ih =>
    simp [allRegList, ih, pow_succ]
    ring

private theorem allRegList_mem {m : ℕ} (x : Reg m) : x ∈ allRegList m := by
  induction m with
  | zero =>
    have h : x = Fin.elim0 := Subsingleton.elim _ _
    subst h
    simp [allRegList]
  | succ m ih =>
    simp only [allRegList, List.mem_append, List.mem_map]
    cases hx : x 0
    · exact Or.inl ⟨Fin.tail x, ih (Fin.tail x), by rw [← hx, Fin.cons_self_tail]⟩
    · exact Or.inr ⟨Fin.tail x, ih (Fin.tail x), by rw [← hx, Fin.cons_self_tail]⟩

private theorem allRegList_nodup (m : ℕ) : (allRegList m).Nodup := by
  induction m with
  | zero => simp [allRegList]
  | succ m ih =>
    refine List.nodup_append'.mpr
      ⟨ih.map (Fin.cons_right_injective (α := fun _ : Fin (m + 1) => Bool) false),
       ih.map (Fin.cons_right_injective (α := fun _ : Fin (m + 1) => Bool) true), ?_⟩
    intro x hx₁ hx₂
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hx₂
    have h0 := congrFun hEq 0
    simp at h0

private theorem sum_allRegList {m : ℕ} {M : Type*} [AddCommMonoid M] (f : Reg m → M) :
    ((allRegList m).map f).sum = ∑ x : Reg m, f x := by
  have hFin : (allRegList m).toFinset = Finset.univ := by
    ext x
    simp [allRegList_mem]
  rw [← hFin, ← Finset.sum_map_toList]
  exact ((List.toFinset_toList (allRegList_nodup m)).map f).sum_eq.symm

/-- Counted evaluation of the unique nonzero column and phase of `pauliWord p`
on basis row `x`. Each qubit contributes one bit-flip and one phase update. -/
noncomputable def evalLocalPauliMonomial :
    {m : ℕ} → (Fin m → Fin 4) → Reg m → (Reg m × ℂ) × ℕ
  | 0, _, _ => ((Fin.elim0, 1), 1)
  | _ + 1, p, x =>
    let tail := evalLocalPauliMonomial (Fin.tail p) (Fin.tail x)
    ((Fin.cons (pauliFlip (p 0) (x 0)) tail.1.1,
      pauliEntry (p 0) (x 0) * tail.1.2),
      tail.2 + 2)

private theorem evalLocalPauliMonomial_spec {m : ℕ} (p : Fin m → Fin 4) (x : Reg m) :
    (evalLocalPauliMonomial p x).1.1 = (fun j => pauliFlip (p j) (x j)) ∧
      (evalLocalPauliMonomial p x).1.2 = (∏ j, pauliEntry (p j) (x j)) ∧
      (evalLocalPauliMonomial p x).2 = 2 * m + 1 := by
  induction m with
  | zero =>
    refine ⟨Subsingleton.elim _ _, ?_, rfl⟩
    simp [evalLocalPauliMonomial]
  | succ m ih =>
    obtain ⟨hCol, hPhase, hCost⟩ := ih (Fin.tail p) (Fin.tail x)
    refine ⟨?_, ?_, ?_⟩
    · funext j
      refine Fin.cases ?_ ?_ j
      · simp [evalLocalPauliMonomial]
      · intro k
        simp [evalLocalPauliMonomial, hCol, Fin.tail]
    · simp only [evalLocalPauliMonomial, hPhase, Fin.prod_univ_succ, Fin.tail]
    · simp only [evalLocalPauliMonomial, hCost]
      omega

private noncomputable def sumLocalPauliRows {m : ℕ}
    (A : HermitianMat (Reg m) ℂ) (p : Fin m → Fin 4) : List (Reg m) → ℝ × ℕ
  | [] => (0, 0)
  | x :: xs =>
    let mono := evalLocalPauliMonomial p x
    let rest := sumLocalPauliRows A p xs
    ((mono.1.2 * A.mat mono.1.1 x).re + rest.1, mono.2 + rest.2 + 3)

private theorem sumLocalPauliRows_spec {m : ℕ}
    (A : HermitianMat (Reg m) ℂ) (p : Fin m → Fin 4) (xs : List (Reg m)) :
    (sumLocalPauliRows A p xs).1 =
        (xs.map fun x => ((∏ j, pauliEntry (p j) (x j)) *
          A.mat (fun j => pauliFlip (p j) (x j)) x).re).sum ∧
      (sumLocalPauliRows A p xs).2 = xs.length * (2 * m + 4) := by
  induction xs with
  | nil => simp [sumLocalPauliRows]
  | cons x xs ih =>
    obtain ⟨hCol, hPhase, hCost⟩ := evalLocalPauliMonomial_spec p x
    obtain ⟨hVal, hOps⟩ := ih
    refine ⟨?_, ?_⟩
    · simp [sumLocalPauliRows, hCol, hPhase, hVal]
    · simp only [sumLocalPauliRows, hCost, hOps, List.length_cons]
      ring

/-- Counted construction of all `2^m` computational-basis bitstrings on `m`
qubits, charging both `map` passes and the `append` traversal at each level. -/
def allRegListCounted : (m : ℕ) → List (Reg m) × ℕ
  | 0 => ([Fin.elim0], 1)
  | m + 1 =>
    let prev := allRegListCounted m
    let l0 := prev.1.map (Fin.cons false)
    let l1 := prev.1.map (Fin.cons true)
    (l0 ++ l1, prev.2 + 3 * prev.1.length + 1)

private theorem allRegListCounted_spec (m : ℕ) :
    (allRegListCounted m).1 = allRegList m ∧
      (allRegListCounted m).2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => simp [allRegListCounted, allRegList]
  | succ m ih =>
    obtain ⟨hList, hCost⟩ := ih
    refine ⟨by simp [allRegListCounted, allRegList, hList], ?_⟩
    simp only [allRegListCounted, hList, allRegList_length, pow_succ]
    have hPos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    nlinarith

/-- Counted evaluation of `localPauliCoefficient A p` exploiting the monomial
row structure of `pauliWord p`, summing over the `2^m` basis rows directly
rather than multiplying dense `2^m × 2^m` matrices. Charges constructing
`allRegList m`, evaluating each monomial row, reading `A.mat`, accumulating the
real trace, and scaling by `(1/2)^m` (under the unit-cost RAM and real/complex
arithmetic model). -/
@[no_expose] noncomputable def countedLocalPauliCoeff {m : ℕ}
    (A : HermitianMat (Reg m) ℂ) (p : Fin m → Fin 4) : ℝ × ℕ :=
  let regs := allRegListCounted m
  let traceSum := sumLocalPauliRows A p regs.1
  ((1 / 2 : ℝ) ^ m * traceSum.1, regs.2 + traceSum.2 + m + 1)

/-- `countedLocalPauliCoeff A p` computes the exact `localPauliCoefficient A p`
with explicit operation count at most `2^m * (2 * m + 8) + m + 1` (including
constructing the `2^m` basis bitstrings). -/
theorem counted_local_pauli_coeff_spec {m : ℕ}
    (A : HermitianMat (Reg m) ℂ) (p : Fin m → Fin 4) :
    (countedLocalPauliCoeff A p).1 = localPauliCoefficient A p ∧
      (countedLocalPauliCoeff A p).2 ≤ 2 ^ m * (2 * m + 8) + m + 1 := by
  obtain ⟨hRegList, hRegCost⟩ := allRegListCounted_spec m
  obtain ⟨hVal, hOps⟩ := sumLocalPauliRows_spec A p (allRegList m)
  refine ⟨?_, ?_⟩
  · unfold countedLocalPauliCoeff localPauliCoefficient
    dsimp only
    rw [hRegList, hVal, sum_allRegList, HermitianMat.inner_eq_re_trace]
    congr 1
    change (∑ x : Reg m, ((∏ j, pauliEntry (p j) (x j)) *
      A.mat (fun j => pauliFlip (p j) (x j)) x).re) = (pauliWord p * A.mat).trace.re
    rw [← Complex.re_sum]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [pauliWord_eq_monomial, ite_mul, zero_mul]
    simp
  · unfold countedLocalPauliCoeff
    dsimp only
    rw [hRegList, hOps, allRegList_length]
    nlinarith

/-- Insert one `(site, axis)` entry into a canonical sparse Pauli word while
maintaining strictly increasing site order, counting visited nodes. -/
def insertSparseSite {n : ℕ} (site : Fin n) (axis : Fin 3) :
    SparsePauliWord n → SparsePauliWord n × ℕ
  | [] => ([(site, axis)], 1)
  | (s, a) :: rest =>
    if site < s then ((site, axis) :: (s, a) :: rest, 1)
    else
      let ins := insertSparseSite site axis rest
      ((s, a) :: ins.1, ins.2 + 1)

private theorem insertSparseSite_mem_sites {n : ℕ} (site : Fin n) (axis : Fin 3)
    (w : SparsePauliWord n) (i : Fin n) :
    i ∈ (insertSparseSite site axis w).1.map Prod.fst ↔ i = site ∨ i ∈ w.map Prod.fst := by
  induction w with
  | nil => simp [insertSparseSite]
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    by_cases hlt : site < s
    · simp [insertSparseSite, hlt]
    · simp only [insertSparseSite, hlt, ↓reduceIte, List.map_cons, List.mem_cons, ih]
      tauto

private theorem insertSparseSite_canonical {n : ℕ} (site : Fin n) (axis : Fin 3)
    {w : SparsePauliWord n} (hCan : IsCanonicalSparseWord w)
    (hNotMem : site ∉ w.map Prod.fst) :
    IsCanonicalSparseWord (insertSparseSite site axis w).1 := by
  induction w with
  | nil => simp [insertSparseSite, IsCanonicalSparseWord]
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    have hPair := List.pairwise_cons.mp hCan
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    by_cases hlt : site < s
    · rw [insertSparseSite, ite_eq_left hlt]
      rw [IsCanonicalSparseWord, List.map_cons, List.pairwise_cons]
      refine ⟨?_, hCan⟩
      intro j hj
      simp only [List.map_cons, List.mem_cons] at hj
      rcases hj with rfl | hjTl
      · exact hlt
      · exact lt_trans hlt (hPair.1 j hjTl)
    · have hsLt : s < site := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hNotMem.1)
      rw [insertSparseSite, ite_eq_right hlt]
      rw [IsCanonicalSparseWord, List.map_cons, List.pairwise_cons]
      refine ⟨?_, ih hPair.2 hNotMem.2⟩
      intro j hj
      rw [insertSparseSite_mem_sites] at hj
      rcases hj with rfl | hjTl
      · exact hsLt
      · exact hPair.1 j hjTl

private theorem insertSparseSite_dense {n : ℕ} (site : Fin n) (axis : Fin 3)
    {w : SparsePauliWord n} (hNotMem : site ∉ w.map Prod.fst) (i : Fin n) :
    sparseWordToDense (insertSparseSite site axis w).1 i =
      if i = site then axis.succ else sparseWordToDense w i := by
  induction w with
  | nil => simp [insertSparseSite, sparseWordToDense]
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hNotMem
    by_cases hlt : site < s
    · simp [insertSparseSite, hlt, sparseWordToDense]
    · simp only [insertSparseSite, hlt, ↓reduceIte, sparseWordToDense, ih hNotMem.2]
      by_cases his : i = s
      · subst his
        simp [Ne.symm hNotMem.1]
      · simp [his]

private theorem insertSparseSite_len_cost {n : ℕ} (site : Fin n) (axis : Fin 3)
    (w : SparsePauliWord n) :
    (insertSparseSite site axis w).1.length = w.length + 1 ∧
      (insertSparseSite site axis w).2 ≤ w.length + 1 := by
  induction w with
  | nil => simp [insertSparseSite]
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    by_cases hlt : site < s
    · simp [insertSparseSite, hlt]
    · simp only [insertSparseSite, hlt, ↓reduceIte, List.length_cons]
      exact ⟨by omega, by omega⟩

private noncomputable def localWordToCanonicalSparseAux {n : ℕ} (sites : Finset (Fin n))
    (p : Fin sites.card → Fin 4) : List (Fin sites.card) → SparsePauliWord n × ℕ
  | [] => ([], 1)
  | j :: js =>
    let rest := localWordToCanonicalSparseAux sites p js
    if hj : p j = 0 then (rest.1, rest.2 + 1)
    else
      let site : Fin n := ((supportIndex sites).symm j).val
      let axis : Fin 3 := (p j).pred hj
      let ins := insertSparseSite site axis rest.1
      (ins.1, rest.2 + ins.2 + 1)

private theorem localWordToCanonicalSparseAux_spec {n : ℕ} (sites : Finset (Fin n))
    (p : Fin sites.card → Fin 4) (js : List (Fin sites.card)) (hNodup : js.Nodup) :
    let res := localWordToCanonicalSparseAux sites p js
    IsCanonicalSparseWord res.1 ∧
      res.1.length ≤ js.length ∧
      (∀ i : Fin n, i ∈ res.1.map Prod.fst →
        ∃ j ∈ js, ((supportIndex sites).symm j).val = i) ∧
      (∀ i : Fin n, sparseWordToDense res.1 i =
        if hi : i ∈ sites then
          if supportIndex sites ⟨i, hi⟩ ∈ js then p (supportIndex sites ⟨i, hi⟩) else 0
        else 0) ∧
      res.2 ≤ js.length * (js.length + 2) + 1 := by
  induction js with
  | nil =>
    simp [localWordToCanonicalSparseAux, IsCanonicalSparseWord, sparseWordToDense]
  | cons j js ih =>
    simp only [List.nodup_cons] at hNodup
    obtain ⟨hCan, hLen, hMem, hDense, hCost⟩ := ih hNodup.2
    unfold localWordToCanonicalSparseAux
    by_cases hj : p j = 0
    · simp only [hj, ↓reduceDIte]
      refine ⟨hCan, by simp [List.length_cons]; omega, ?_, ?_, ?_⟩
      · intro i hi
        obtain ⟨k, hk, hEq⟩ := hMem i hi
        exact ⟨k, List.mem_cons_of_mem j hk, hEq⟩
      · intro i
        rw [hDense i]
        by_cases hi : i ∈ sites
        · simp only [hi, ↓reduceDIte, List.mem_cons]
          by_cases hEq : supportIndex sites ⟨i, hi⟩ = j
          · rw [hEq, hj]
            simp [hNodup.1]
          · simp [hEq]
        · simp [hi]
      · simp only [List.length_cons]
        nlinarith
    · simp only [hj, ↓reduceDIte]
      let site : Fin n := ((supportIndex sites).symm j).val
      let axis : Fin 3 := (p j).pred hj
      have hNotMem : site ∉ (localWordToCanonicalSparseAux sites p js).1.map Prod.fst := by
        intro hIn
        obtain ⟨k, hk, hkEq⟩ := hMem site hIn
        have hSubEq : (supportIndex sites).symm k = (supportIndex sites).symm j :=
          Subtype.ext hkEq
        have hkj : k = j := (supportIndex sites).symm.injective hSubEq
        exact hNodup.1 (hkj ▸ hk)
      obtain ⟨hInsLen, hInsCost⟩ := insertSparseSite_len_cost site axis
        (localWordToCanonicalSparseAux sites p js).1
      refine ⟨insertSparseSite_canonical site axis hCan hNotMem, ?_, ?_, ?_, ?_⟩
      · rw [hInsLen, List.length_cons]
        omega
      · intro i hi
        rw [insertSparseSite_mem_sites] at hi
        rcases hi with rfl | hiRest
        · exact ⟨j, List.mem_cons_self, rfl⟩
        · obtain ⟨k, hk, hEq⟩ := hMem i hiRest
          exact ⟨k, List.mem_cons_of_mem j hk, hEq⟩
      · intro i
        rw [insertSparseSite_dense site axis hNotMem i, hDense i]
        by_cases hi : i ∈ sites
        · simp only [hi, ↓reduceDIte, List.mem_cons]
          by_cases hEq : i = site
          · have hIdx : supportIndex sites ⟨i, hi⟩ = j := by
              have hSub : (⟨i, hi⟩ : sites) = (supportIndex sites).symm j := Subtype.ext hEq
              rw [hSub, Equiv.apply_symm_apply]
            rw [ite_eq_left hEq, ite_eq_left (Or.inl hIdx), hIdx]
            exact Fin.succ_pred (p j) hj
          · have hIdxNe : supportIndex sites ⟨i, hi⟩ ≠ j := by
              intro hIdx
              apply hEq
              have := congrArg (fun x => ((supportIndex sites).symm x).val) hIdx
              simpa [site] using this
            rw [ite_eq_right hEq]
            simp [hIdxNe]
        · have hNe : i ≠ site := fun hEq => hi (hEq ▸ ((supportIndex sites).symm j).property)
          simp [hi, hNe]
      · simp only [List.length_cons]
        nlinarith

/-- Convert a local Pauli word on `sites` into its canonical compact sparse
representation on the full `n`-qubit register, counting `finRange` generation,
every visited site, and every ordered insertion step (taking random-access
`supportIndex` lookup as an `O(1)` primitive). -/
@[no_expose] noncomputable def localWordToCanonicalSparse {n : ℕ} (sites : Finset (Fin n))
    (p : Fin sites.card → Fin 4) : SparsePauliWord n × ℕ :=
  let res := localWordToCanonicalSparseAux sites p (List.finRange sites.card)
  (res.1, res.2 + sites.card)

/-- `localWordToCanonicalSparse` produces the unique canonical sparse word
matching `extendPauliSupport sites p`, of length at most `sites.card`, in at
most `sites.card * (sites.card + 3) + 1` steps. -/
theorem local_word_to_canonical_sparse_spec {n : ℕ} (sites : Finset (Fin n))
    (p : Fin sites.card → Fin 4) :
    let res := localWordToCanonicalSparse sites p
    IsCanonicalSparseWord res.1 ∧
      res.1.length ≤ sites.card ∧
      sparseWordToDense res.1 = extendPauliSupport sites p ∧
      res.2 ≤ sites.card * (sites.card + 3) + 1 := by
  obtain ⟨hCan, hLen, _, hDense, hCost⟩ :=
    localWordToCanonicalSparseAux_spec sites p (List.finRange sites.card) (List.nodup_finRange _)
  refine ⟨hCan, by simpa [localWordToCanonicalSparse] using hLen, ?_, ?_⟩
  · funext i
    change sparseWordToDense (localWordToCanonicalSparseAux sites p (List.finRange sites.card)).1 i = _
    rw [hDense i]
    unfold extendPauliSupport
    by_cases hi : i ∈ sites <;> simp [hi]
  · unfold localWordToCanonicalSparse
    dsimp only
    rw [List.length_finRange] at hCost
    nlinarith

/-- Explicit duplicate-free list of all `4^m` local Pauli words on `m` qubits. -/
def allLocalPauliWords : (m : ℕ) → List (Fin m → Fin 4)
  | 0 => [Fin.elim0]
  | m + 1 =>
    (List.finRange 4).flatMap fun a => (allLocalPauliWords m).map (Fin.cons a)

private theorem allLocalPauliWords_length (m : ℕ) : (allLocalPauliWords m).length = 4 ^ m := by
  induction m with
  | zero => simp [allLocalPauliWords]
  | succ m ih =>
    simp [allLocalPauliWords, List.length_flatMap, ih, pow_succ]
    ring

private theorem allLocalPauliWords_mem {m : ℕ} (p : Fin m → Fin 4) : p ∈ allLocalPauliWords m := by
  induction m with
  | zero =>
    have h : p = Fin.elim0 := Subsingleton.elim _ _
    subst h
    simp [allLocalPauliWords]
  | succ m ih =>
    simp only [allLocalPauliWords, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    exact ⟨p 0, Fin.tail p, ih (Fin.tail p), Fin.cons_self_tail p⟩

private theorem allLocalPauliWords_nodup (m : ℕ) : (allLocalPauliWords m).Nodup := by
  induction m with
  | zero => simp [allLocalPauliWords]
  | succ m ih =>
    refine List.nodup_flatMap.mpr ⟨fun a _ =>
      ih.map (Fin.cons_right_injective (α := fun _ : Fin (m + 1) => Fin 4) a), ?_⟩
    apply (List.nodup_finRange 4).imp
    intro a b hab p hp hq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hq
    have h0 : a = b := by simpa using (congrFun hEq 0).symm
    exact hab h0

private theorem sum_allLocalPauliWords {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin m → Fin 4) → M) :
    ((allLocalPauliWords m).map f).sum = ∑ p : Fin m → Fin 4, f p := by
  have hFin : (allLocalPauliWords m).toFinset = Finset.univ := by
    ext p
    simp [allLocalPauliWords_mem]
  rw [← hFin, ← Finset.sum_map_toList]
  exact ((List.toFinset_toList (allLocalPauliWords_nodup m)).map f).sum_eq.symm

/-- Counted construction of all `4^m` local Pauli words on `m` qubits, charging
all four `map` passes and the `flatMap` concatenation at each level. -/
def allLocalPauliWordsCounted : (m : ℕ) → List (Fin m → Fin 4) × ℕ
  | 0 => ([Fin.elim0], 1)
  | m + 1 =>
    let prev := allLocalPauliWordsCounted m
    let words := (List.finRange 4).flatMap fun a => prev.1.map (Fin.cons a)
    (words, prev.2 + 8 * prev.1.length + 4)

private theorem allLocalPauliWordsCounted_spec (m : ℕ) :
    (allLocalPauliWordsCounted m).1 = allLocalPauliWords m ∧
      (allLocalPauliWordsCounted m).2 ≤ 4 * 4 ^ m := by
  induction m with
  | zero => simp [allLocalPauliWordsCounted, allLocalPauliWords]
  | succ m ih =>
    obtain ⟨hList, hCost⟩ := ih
    refine ⟨by simp [allLocalPauliWordsCounted, allLocalPauliWords, hList], ?_⟩
    simp only [allLocalPauliWordsCounted, hList, allLocalPauliWords_length, pow_succ]
    have hPos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by decide)
    nlinarith

private noncomputable def expandLocalWordsList {n : ℕ} (sites : Finset (Fin n))
    (A : HermitianMat (Reg sites.card) ℂ) :
    List (Fin sites.card → Fin 4) → List (SparsePauliWord n × ℝ) × ℕ
  | [] => ([], 0)
  | p :: ps =>
    let w := localWordToCanonicalSparse sites p
    let c := countedLocalPauliCoeff A p
    let rest := expandLocalWordsList sites A ps
    ((w.1, c.1) :: rest.1, w.2 + c.2 + rest.2 + 1)

private theorem expandLocalWordsList_spec {n : ℕ} (sites : Finset (Fin n))
    (A : HermitianMat (Reg sites.card) ℂ) (ps : List (Fin sites.card → Fin 4)) :
    let res := expandLocalWordsList sites A ps
    res.1 = ps.map (fun p => ((localWordToCanonicalSparse sites p).1, localPauliCoefficient A p)) ∧
      res.2 ≤ ps.length * (2 ^ sites.card * (2 * sites.card + 8) +
        sites.card * (sites.card + 4) + 3) := by
  induction ps with
  | nil => simp [expandLocalWordsList]
  | cons p ps ih =>
    obtain ⟨hList, hOps⟩ := ih
    obtain ⟨_, _, _, hSparseCost⟩ := local_word_to_canonical_sparse_spec sites p
    obtain ⟨hCoeffVal, hCoeffCost⟩ := counted_local_pauli_coeff_spec A p
    refine ⟨?_, ?_⟩
    · simp [expandLocalWordsList, hList, hCoeffVal]
    · simp only [expandLocalWordsList, List.length_cons]
      have hStep : (localWordToCanonicalSparse sites p).2 +
          (countedLocalPauliCoeff A p).2 + 1 ≤
          2 ^ sites.card * (2 * sites.card + 8) + sites.card * (sites.card + 4) + 3 := by
        nlinarith
      nlinarith

/-- Expand a single few-body Hermitian term into canonical sparse Pauli rows,
counting local-word enumeration (`allLocalPauliWordsCounted`), every local
coefficient expansion, and every sparse-support canonicalization. -/
@[no_expose] noncomputable def expandFewBodyTermSparse {n : ℕ} (sites : Finset (Fin n))
    (A : HermitianMat (Reg sites.card) ℂ) : List (SparsePauliWord n × ℝ) × ℕ :=
  let words := allLocalPauliWordsCounted sites.card
  let expanded := expandLocalWordsList sites A words.1
  (expanded.1, words.2 + expanded.2)

private noncomputable def expandFewBodyTermsList {n : ℕ} {I : Type*}
    (sites : I → Finset (Fin n)) (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ) :
    List I → List (SparsePauliWord n × ℝ) × ℕ
  | [] => ([], 0)
  | i :: rest =>
    let cur := expandFewBodyTermSparse (sites i) (A i)
    let tail := expandFewBodyTermsList sites A rest
    (cur.1 ++ tail.1, cur.2 + tail.2 + cur.1.length + 1)

/-- Insert a sparse Pauli row into a grouped list using `compareSparsePauliWord`,
charging every internal site-axis comparison and list traversal step. -/
def insertSparseGroupedRow {n : ℕ} (row : SparsePauliWord n × ℝ) :
    List (SparsePauliWord n × ℝ) → List (SparsePauliWord n × ℝ) × ℕ
  | [] => ([row], 1)
  | head :: tail =>
    let cmp := compareSparsePauliWord head.1 row.1
    if cmp.1 then
      ((head.1, head.2 + row.2) :: tail, cmp.2 + 2)
    else
      let ins := insertSparseGroupedRow row tail
      (head :: ins.1, cmp.2 + ins.2 + 2)

/-- Group duplicate sparse Pauli words by summing their coefficients, charging
all internal sparse-word comparisons and list traversals. -/
def groupSparsePauliRows {n : ℕ} :
    List (SparsePauliWord n × ℝ) → List (SparsePauliWord n × ℝ) × ℕ
  | [] => ([], 0)
  | row :: tail =>
    let grouped := groupSparsePauliRows tail
    let ins := insertSparseGroupedRow row grouped.1
    (ins.1, grouped.2 + ins.2 + 1)

/-- Sum absolute values of coefficients in a list of sparse Pauli rows,
charging one absolute value and one addition per row. -/
def sumAbsSparseRows {n : ℕ} : List (SparsePauliWord n × ℝ) → ℝ × ℕ
  | [] => (0, 0)
  | row :: tail =>
    let rest := sumAbsSparseRows tail
    (|row.2| + rest.1, rest.2 + 2)

/-- Sum of coefficients matching `key` in a list of sparse Pauli rows. -/
def sparseCoeffAt {n : ℕ} (key : SparsePauliWord n)
    (rows : List (SparsePauliWord n × ℝ)) : ℝ :=
  (rows.map fun row => if row.1 = key then row.2 else 0).sum

private theorem sparseCoeffAt_insert {n : ℕ} (row : SparsePauliWord n × ℝ)
    (key : SparsePauliWord n) (rows : List (SparsePauliWord n × ℝ)) :
    sparseCoeffAt key (insertSparseGroupedRow row rows).1 =
      (if row.1 = key then row.2 else 0) + sparseCoeffAt key rows := by
  induction rows with
  | nil => simp [insertSparseGroupedRow, sparseCoeffAt]
  | cons head tail ih =>
    have hCmp := (compare_sparse_pauli_word_spec head.1 row.1).1
    by_cases hEq : head.1 = row.1
    · have hTrue : (compareSparsePauliWord head.1 row.1).1 = true := hCmp.mpr hEq
      rw [insertSparseGroupedRow]
      simp only [hTrue, ↓reduceIte]
      by_cases hKey : row.1 = key
      · simp only [sparseCoeffAt, List.map_cons, List.sum_cons, hEq, hKey, ↓reduceIte]
        ring
      · simp [sparseCoeffAt, hEq, hKey]
    · have hFalse : (compareSparsePauliWord head.1 row.1).1 = false := by
        cases hc : (compareSparsePauliWord head.1 row.1).1
        · rfl
        · exact (hEq (hCmp.mp hc)).elim
      rw [insertSparseGroupedRow]
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, sparseCoeffAt, List.map_cons,
        List.sum_cons] at ih ⊢
      rw [ih]
      ring

private theorem insertSparseGroupedRow_keys {n : ℕ} (row : SparsePauliWord n × ℝ)
    (rows : List (SparsePauliWord n × ℝ)) (key : SparsePauliWord n) :
    key ∈ (insertSparseGroupedRow row rows).1.map Prod.fst ↔
      key = row.1 ∨ key ∈ rows.map Prod.fst := by
  induction rows with
  | nil => simp [insertSparseGroupedRow]
  | cons head tail ih =>
    have hCmp := (compare_sparse_pauli_word_spec head.1 row.1).1
    by_cases hEq : head.1 = row.1
    · have hTrue : (compareSparsePauliWord head.1 row.1).1 = true := hCmp.mpr hEq
      rw [insertSparseGroupedRow]
      simp only [hTrue, ↓reduceIte, List.map_cons, List.mem_cons]
      simp [hEq]
    · have hFalse : (compareSparsePauliWord head.1 row.1).1 = false := by
        cases hc : (compareSparsePauliWord head.1 row.1).1
        · rfl
        · exact (hEq (hCmp.mp hc)).elim
      rw [insertSparseGroupedRow]
      simp [hFalse, ih, or_left_comm]

private theorem insertSparseGroupedRow_nodup {n : ℕ} (row : SparsePauliWord n × ℝ)
    (rows : List (SparsePauliWord n × ℝ)) (hNodup : (rows.map Prod.fst).Nodup) :
    ((insertSparseGroupedRow row rows).1.map Prod.fst).Nodup := by
  induction rows with
  | nil => simp [insertSparseGroupedRow]
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    have hCmp := (compare_sparse_pauli_word_spec head.1 row.1).1
    by_cases hEq : head.1 = row.1
    · have hTrue : (compareSparsePauliWord head.1 row.1).1 = true := hCmp.mpr hEq
      rw [insertSparseGroupedRow]
      simpa [hTrue] using hNodup
    · have hFalse : (compareSparsePauliWord head.1 row.1).1 = false := by
        cases hc : (compareSparsePauliWord head.1 row.1).1
        · rfl
        · exact (hEq (hCmp.mp hc)).elim
      rw [insertSparseGroupedRow]
      simp only [hFalse, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons,
        insertSparseGroupedRow_keys, not_or]
      exact ⟨⟨hEq, hNodup.1⟩, ih hNodup.2⟩

private theorem insertSparseGroupedRow_size_cost {n κ : ℕ} (row : SparsePauliWord n × ℝ)
    (hRow : row.1.length ≤ κ) (rows : List (SparsePauliWord n × ℝ))
    (hRows : ∀ r ∈ rows, r.1.length ≤ κ) :
    (insertSparseGroupedRow row rows).1.length ≤ rows.length + 1 ∧
      (∀ r ∈ (insertSparseGroupedRow row rows).1, r.1.length ≤ κ) ∧
      (insertSparseGroupedRow row rows).2 ≤ rows.length * (κ + 3) + 1 := by
  induction rows with
  | nil =>
    refine ⟨by simp [insertSparseGroupedRow], ?_, by simp [insertSparseGroupedRow]⟩
    intro r hr
    simp only [insertSparseGroupedRow, List.mem_singleton] at hr
    rw [hr]
    exact hRow
  | cons head tail ih =>
    have hHead : head.1.length ≤ κ := hRows head List.mem_cons_self
    have hTail : ∀ r ∈ tail, r.1.length ≤ κ := fun r hr => hRows r (List.mem_cons_of_mem head hr)
    have hCmpCost : (compareSparsePauliWord head.1 row.1).2 ≤ κ + 1 := by
      have h := (compare_sparse_pauli_word_spec head.1 row.1).2
      omega
    obtain ⟨hLen, hBound, hCost⟩ := ih hTail
    cases hc : (compareSparsePauliWord head.1 row.1).1
    · simp only [insertSparseGroupedRow, hc, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrTl
        · exact hHead
        · exact hBound r hrTl
      · nlinarith
    · simp only [insertSparseGroupedRow, hc, ↓reduceIte, List.length_cons]
      refine ⟨by omega, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrTl
        · exact hHead
        · exact hTail r hrTl
      · nlinarith

/-- Grouping `L` sparse Pauli rows of word length at most `κ` produces at most
`L` distinct-key rows preserving every word's summed coefficient, with total
internal comparison and traversal cost at most `L * (L + 1) * (κ + 3)`. -/
theorem group_sparse_pauli_rows_spec {n κ : ℕ} (rows : List (SparsePauliWord n × ℝ))
    (hRows : ∀ r ∈ rows, r.1.length ≤ κ) :
    let grouped := groupSparsePauliRows rows
    grouped.1.length ≤ rows.length ∧
      (grouped.1.map Prod.fst).Nodup ∧
      (∀ key, key ∈ grouped.1.map Prod.fst ↔ key ∈ rows.map Prod.fst) ∧
      (∀ key, sparseCoeffAt key grouped.1 = sparseCoeffAt key rows) ∧
      (∀ r ∈ grouped.1, r.1.length ≤ κ) ∧
      grouped.2 ≤ rows.length * (rows.length + 1) * (κ + 3) := by
  induction rows with
  | nil =>
    simp [groupSparsePauliRows]
  | cons row tail ih =>
    have hRow : row.1.length ≤ κ := hRows row List.mem_cons_self
    have hTail : ∀ r ∈ tail, r.1.length ≤ κ := fun r hr => hRows r (List.mem_cons_of_mem row hr)
    obtain ⟨hLen, hNodup, hKeys, hCoeff, hLenEach, hCost⟩ := ih hTail
    obtain ⟨hInsLen, hInsEach, hInsCost⟩ :=
      insertSparseGroupedRow_size_cost row hRow (groupSparsePauliRows tail).1 hLenEach
    refine ⟨?_, insertSparseGroupedRow_nodup row _ hNodup, ?_, ?_, hInsEach, ?_⟩
    · simp only [groupSparsePauliRows, List.length_cons]
      omega
    · intro key
      simp [groupSparsePauliRows, insertSparseGroupedRow_keys, hKeys]
    · intro key
      rw [groupSparsePauliRows, sparseCoeffAt_insert, hCoeff]
      rfl
    · simp only [groupSparsePauliRows, List.length_cons]
      nlinarith

private theorem sumAbsSparseRows_spec {n : ℕ} (rows : List (SparsePauliWord n × ℝ)) :
    (sumAbsSparseRows rows).1 = (rows.map fun r => |r.2|).sum ∧
      (sumAbsSparseRows rows).2 = 2 * rows.length := by
  induction rows with
  | nil => simp [sumAbsSparseRows]
  | cons r rs ih =>
    simp [sumAbsSparseRows, ih.1, ih.2]
    omega

private theorem sparseCoeffAt_zero {n : ℕ} (key : SparsePauliWord n)
    (rows : List (SparsePauliWord n × ℝ)) (hAbs : key ∉ rows.map Prod.fst) :
    sparseCoeffAt key rows = 0 := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hAbs
    change (if row.1 = key then row.2 else 0) + sparseCoeffAt key rest = 0
    simp [Ne.symm hAbs.1, ih hAbs.2]

private theorem sum_abs_nodup_sparse_rows {n : ℕ} (rows : List (SparsePauliWord n × ℝ))
    (hNodup : (rows.map Prod.fst).Nodup) :
    (rows.map fun row => |row.2|).sum =
      ∑ key ∈ (rows.map Prod.fst).toFinset, |sparseCoeffAt key rows| := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    have hAbs : row.1 ∉ (rest.map Prod.fst).toFinset := by simpa using hNodup.1
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hAbs]
    congr 1
    · change |row.2| = |(if row.1 = row.1 then row.2 else 0) + sparseCoeffAt row.1 rest|
      simp [sparseCoeffAt_zero row.1 rest hNodup.1]
    · rw [ih hNodup.2]
      apply Finset.sum_congr rfl
      intro key hMem
      have hNe : row.1 ≠ key := fun h => hAbs (h ▸ hMem)
      change |sparseCoeffAt key rest| = |(if row.1 = key then row.2 else 0) + sparseCoeffAt key rest|
      simp [hNe]

/-- End-to-end counted computation of `‖O‖_{Pauli,1}` for a few-body Hermitian
observable `O = ∑ i ∈ terms, embedFewBody (sites i) (A i)`: expands every local
matrix into canonical sparse Pauli rows, groups duplicates using counted sparse
word comparisons, and sums the absolute coefficients. -/
@[no_expose] noncomputable def countedFewBodyPauliOneNorm {n : ℕ} {I : Type*}
    (terms : List I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ) : ℝ × ℕ :=
  let expanded := expandFewBodyTermsList sites A terms
  let grouped := groupSparsePauliRows expanded.1
  let total := sumAbsSparseRows grouped.1
  (total.1, expanded.2 + grouped.2 + total.2)

/-- Per-local-term expansion cost ceiling at locality `κ` (including local word
and basis-bitstring list construction, monomial coefficient expansion, sparse
canonicalization, and list concatenation). -/
def localTermExpansionCap (κ : ℕ) : ℕ :=
  4 ^ κ * (2 ^ κ * (2 * κ + 8) + κ * (κ + 4) + 8) + 1

/-- End-to-end correctness and full operation-count bound for computing
`‖O‖_{Pauli,1}` from few-body Hermitian matrix inputs: includes local Pauli
coefficient expansion, canonical sparse-support construction, list
concatenation, internal sparse-word comparisons during grouping, and absolute
summation. -/
theorem counted_few_body_pauli_one_norm_spec {n κ : ℕ} {I : Type*} [DecidableEq I]
    (terms : Finset I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
    (hSites : ∀ i ∈ terms, (sites i).card ≤ κ) :
    let res := countedFewBodyPauliOneNorm terms.toList sites A
    let L := terms.card * 4 ^ κ
    res.1 = observablePauliOneNorm (∑ i ∈ terms, embedFewBody (sites i) (A i)) ∧
      res.2 ≤ terms.card * localTermExpansionCap κ + L * (L + 1) * (κ + 3) + 2 * L := by
  classical
  dsimp only
  let exp := expandFewBodyTermsList sites A terms.toList
  have hExpSpec : ∀ (ts : List I), (∀ i ∈ ts, (sites i).card ≤ κ) →
      let e := expandFewBodyTermsList sites A ts
      e.1 = ts.flatMap (fun i => (allLocalPauliWords (sites i).card).map
          (fun p => ((localWordToCanonicalSparse (sites i) p).1, localPauliCoefficient (A i) p))) ∧
      e.1.length ≤ ts.length * 4 ^ κ ∧
      (∀ r ∈ e.1, IsCanonicalSparseWord r.1 ∧ r.1.length ≤ κ) ∧
      e.2 ≤ ts.length * localTermExpansionCap κ := by
    intro ts hTs
    induction ts with
    | nil => simp [expandFewBodyTermsList]
    | cons i rest ih =>
      have hi : (sites i).card ≤ κ := hTs i List.mem_cons_self
      have hRest : ∀ j ∈ rest, (sites j).card ≤ κ :=
        fun j hj => hTs j (List.mem_cons_of_mem i hj)
      obtain ⟨hListR, hLenR, hCanR, hCostR⟩ := ih hRest
      obtain ⟨hWordList, hWordCost⟩ := allLocalPauliWordsCounted_spec (sites i).card
      obtain ⟨hListC, hCostC⟩ := expandLocalWordsList_spec (sites i) (A i)
        (allLocalPauliWords (sites i).card)
      have hCurList : (expandFewBodyTermSparse (sites i) (A i)).1 =
          (allLocalPauliWords (sites i).card).map
            (fun p => ((localWordToCanonicalSparse (sites i) p).1, localPauliCoefficient (A i) p)) := by
        unfold expandFewBodyTermSparse
        dsimp only
        rw [hWordList]
        exact hListC
      have hCurLen : (expandFewBodyTermSparse (sites i) (A i)).1.length = 4 ^ (sites i).card := by
        rw [hCurList, List.length_map, allLocalPauliWords_length]
      have hPow4 : 4 ^ (sites i).card ≤ 4 ^ κ := Nat.pow_le_pow_right (by decide) hi
      have hPow2 : 2 ^ (sites i).card ≤ 2 ^ κ := Nat.pow_le_pow_right (by decide) hi
      have hCurCan : ∀ r ∈ (expandFewBodyTermSparse (sites i) (A i)).1,
          IsCanonicalSparseWord r.1 ∧ r.1.length ≤ κ := by
        intro r hr
        rw [hCurList, List.mem_map] at hr
        obtain ⟨p, _, rfl⟩ := hr
        obtain ⟨hc, hl, _, _⟩ := local_word_to_canonical_sparse_spec (sites i) p
        exact ⟨hc, hl.trans hi⟩
      have hCurCost : (expandFewBodyTermSparse (sites i) (A i)).2 +
          (expandFewBodyTermSparse (sites i) (A i)).1.length + 1 ≤ localTermExpansionCap κ := by
        rw [hCurLen]
        have hCostC' : (expandFewBodyTermSparse (sites i) (A i)).2 ≤
            4 * 4 ^ (sites i).card +
              4 ^ (sites i).card * (2 ^ (sites i).card * (2 * (sites i).card + 8) +
                (sites i).card * ((sites i).card + 4) + 3) := by
          unfold expandFewBodyTermSparse
          dsimp only
          rw [hWordList]
          rw [allLocalPauliWords_length] at hCostC
          omega
        have hInner :
            2 ^ (sites i).card * (2 * (sites i).card + 8) + (sites i).card * ((sites i).card + 4) + 8 ≤
              2 ^ κ * (2 * κ + 8) + κ * (κ + 4) + 8 := by
          have h1 : 2 ^ (sites i).card * (2 * (sites i).card + 8) ≤ 2 ^ κ * (2 * κ + 8) :=
            Nat.mul_le_mul hPow2 (by omega)
          have h2 : (sites i).card * ((sites i).card + 4) ≤ κ * (κ + 4) :=
            Nat.mul_le_mul hi (by omega)
          omega
        have hMul :
            4 ^ (sites i).card *
                (2 ^ (sites i).card * (2 * (sites i).card + 8) +
                  (sites i).card * ((sites i).card + 4) + 8) ≤
              4 ^ κ * (2 ^ κ * (2 * κ + 8) + κ * (κ + 4) + 8) :=
          Nat.mul_le_mul hPow4 hInner
        unfold localTermExpansionCap
        linarith
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [expandFewBodyTermsList, hCurList, hListR]
      · simp only [expandFewBodyTermsList, List.length_append, hCurLen, List.length_cons]
        nlinarith
      · intro r hr
        simp only [expandFewBodyTermsList, List.mem_append] at hr
        rcases hr with hrC | hrR
        · exact hCurCan r hrC
        · exact hCanR r hrR
      · simp only [expandFewBodyTermsList, List.length_cons]
        nlinarith
  have hSitesList : ∀ i ∈ terms.toList, (sites i).card ≤ κ := fun i hi =>
    hSites i (Finset.mem_toList.mp hi)
  obtain ⟨hExpList, hExpLen, hExpCan, hExpCost⟩ := hExpSpec terms.toList hSitesList
  have hExpLen' : exp.1.length ≤ terms.card * 4 ^ κ := by
    simpa [exp, Finset.length_toList] using hExpLen
  have hExpCost' : exp.2 ≤ terms.card * localTermExpansionCap κ := by
    simpa [exp, Finset.length_toList] using hExpCost
  obtain ⟨hGrpLen, hGrpNodup, hGrpKeys, hGrpCoeff, _, hGrpCost⟩ :=
    group_sparse_pauli_rows_spec exp.1 (fun r hr => (hExpCan r hr).2)
  obtain ⟨hAbsVal, hAbsCost⟩ := sumAbsSparseRows_spec (groupSparsePauliRows exp.1).1
  refine ⟨?_, ?_⟩
  · let entries := terms.sigma (fun i => (Finset.univ : Finset (Fin (sites i).card → Fin 4)))
    let wDense := fun row : (Σ i : I, Fin (sites i).card → Fin 4) => extendPauliSupport (sites row.1) row.2
    let wSparse := fun row : (Σ i : I, Fin (sites i).card → Fin 4) =>
      (localWordToCanonicalSparse (sites row.1) row.2).1
    let cVal := fun row : (Σ i : I, Fin (sites i).card → Fin 4) => localPauliCoefficient (A row.1) row.2
    have hScale := (few_body_threshold_scale_eq_grouped terms sites A hSites).1
    dsimp only at hScale
    rw [hScale]
    change (sumAbsSparseRows (groupSparsePauliRows exp.1).1).1 = _
    rw [hAbsVal, sum_abs_nodup_sparse_rows _ hGrpNodup]
    have hKeysEq : ((groupSparsePauliRows exp.1).1.map Prod.fst).toFinset = entries.image wSparse := by
      ext key
      rw [List.mem_toFinset, hGrpKeys]
      simp only [exp, hExpList, List.map_flatMap, List.map_map, Function.comp_def,
        List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_image, entries,
        Finset.mem_sigma, Finset.mem_univ, and_true, wSparse]
      constructor
      · rintro ⟨i, hi, p, _, rfl⟩
        exact ⟨⟨i, p⟩, hi, rfl⟩
      · rintro ⟨⟨i, p⟩, hi, rfl⟩
        exact ⟨i, hi, p, allLocalPauliWords_mem p, rfl⟩
    rw [hKeysEq]
    have hSumFlatMap : ∀ (l : List I) (g : I → List ℝ),
        (l.flatMap g).sum = (l.map fun a => (g a).sum).sum := by
      intro l g
      induction l with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.sum_append, ih]
    have hSparseCoeff (key : SparsePauliWord n) :
        sparseCoeffAt key (groupSparsePauliRows exp.1).1 =
          ∑ row ∈ entries, if key = wSparse row then cVal row else 0 := by
      rw [hGrpCoeff key]
      change (exp.1.map fun row => if row.1 = key then row.2 else 0).sum = _
      rw [show exp.1 = _ from hExpList, List.map_flatMap, hSumFlatMap]
      have hTermSum : ∀ i : I,
          (((allLocalPauliWords (sites i).card).map
              (fun p => ((localWordToCanonicalSparse (sites i) p).1, localPauliCoefficient (A i) p))).map
              (fun row => if row.1 = key then row.2 else 0)).sum =
            ∑ p : Fin (sites i).card → Fin 4,
              if key = (localWordToCanonicalSparse (sites i) p).1 then localPauliCoefficient (A i) p else 0 := by
        intro i
        rw [List.map_map, Function.comp_def]
        rw [sum_allLocalPauliWords]
        apply Finset.sum_congr rfl
        intro p _
        simp [eq_comm]
      simp_rw [hTermSum]
      rw [Finset.sum_map_toList, Finset.sum_sigma]
    simp_rw [hSparseCoeff]
    have hCanMem : ∀ key ∈ entries.image wSparse, IsCanonicalSparseWord key := by
      intro key hKey
      obtain ⟨⟨i, p⟩, _, rfl⟩ := Finset.mem_image.mp hKey
      exact (local_word_to_canonical_sparse_spec (sites i) p).1
    have hDenseImg : (entries.image wSparse).image sparseWordToDense = entries.image wDense := by
      rw [Finset.image_image]
      apply Finset.image_congr
      intro row _
      exact (local_word_to_canonical_sparse_spec (sites row.1) row.2).2.2.1
    have hRhsEq :
        (∑ p ∈ entries.image wDense, |∑ row ∈ entries, if p = wDense row then cVal row else 0|) =
          ∑ key ∈ entries.image wSparse,
            |∑ row ∈ entries, if sparseWordToDense key = wDense row then cVal row else 0| := by
      rw [← hDenseImg, Finset.sum_image]
      intro k₁ hk₁ k₂ hk₂ hEq
      exact (canonical_sparse_word_inj (hCanMem k₁ hk₁) (hCanMem k₂ hk₂)).mp hEq
    change (∑ key ∈ entries.image wSparse, |∑ row ∈ entries, if key = wSparse row then cVal row else 0|) =
      ∑ p ∈ entries.image wDense, |∑ row ∈ entries, if p = wDense row then cVal row else 0|
    rw [hRhsEq]
    apply Finset.sum_congr rfl
    intro key hKey
    congr 1
    apply Finset.sum_congr rfl
    intro row _
    have hCanKey := hCanMem key hKey
    have hCanRow := (local_word_to_canonical_sparse_spec (sites row.1) row.2).1
    have hDenseRow : sparseWordToDense (wSparse row) = wDense row :=
      (local_word_to_canonical_sparse_spec (sites row.1) row.2).2.2.1
    have hIff : key = wSparse row ↔ sparseWordToDense key = wDense row := by
      rw [← hDenseRow, canonical_sparse_word_inj hCanKey hCanRow]
    simp [hIff]
  · change exp.2 + (groupSparsePauliRows exp.1).2 + (sumAbsSparseRows (groupSparsePauliRows exp.1).1).2 ≤ _
    rw [hAbsCost]
    have hMulMono : exp.1.length * (exp.1.length + 1) * (κ + 3) ≤
        terms.card * 4 ^ κ * (terms.card * 4 ^ κ + 1) * (κ + 3) := by
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul hExpLen' (Nat.add_le_add_right hExpLen' 1)
    have hAbsMono : 2 * (groupSparsePauliRows exp.1).1.length ≤ 2 * (terms.card * 4 ^ κ) :=
      Nat.mul_le_mul_left 2 (hGrpLen.trans hExpLen')
    omega

/-- Double-counting bound for Theorem 1's qubit-degree hypothesis ("each qubit
is acted on by at most `c` few-body terms"): the total number of terms is at
most `c * n` plus the number of empty-support constant terms. -/
theorem few_body_term_count_le_of_qubit_degree {n c : ℕ} {I : Type*} [DecidableEq I]
    (terms : Finset I) (sites : I → Finset (Fin n))
    (hDeg : ∀ q : Fin n, (terms.filter fun i => q ∈ sites i).card ≤ c) :
    terms.card ≤ c * n + (terms.filter fun i => sites i = ∅).card := by
  classical
  have hSplit := Finset.card_filter_add_card_filter_not (s := terms) (p := fun i => sites i = ∅)
  have hNonemptyCount : (terms.filter fun i => ¬ sites i = ∅).card ≤
      ∑ i ∈ terms, (sites i).card := by
    calc
      (terms.filter fun i => ¬ sites i = ∅).card
          = ∑ _i ∈ terms.filter (fun i => ¬ sites i = ∅), 1 := by simp
      _ ≤ ∑ i ∈ terms.filter (fun i => ¬ sites i = ∅), (sites i).card := by
        apply Finset.sum_le_sum
        intro i hi
        have hNe : (sites i).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (Finset.mem_filter.mp hi).2
        exact hNe.card_pos
      _ ≤ ∑ i ∈ terms, (sites i).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hDouble :
      (∑ i ∈ terms, (sites i).card) =
        ∑ q : Fin n, (terms.filter fun i => q ∈ sites i).card := by
    calc
      ∑ i ∈ terms, (sites i).card
          = ∑ i ∈ terms, ∑ q : Fin n, if q ∈ sites i then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro i _
            simp [Finset.sum_ite_mem]
      _ = ∑ q : Fin n, ∑ i ∈ terms, if q ∈ sites i then 1 else 0 := Finset.sum_comm
      _ = ∑ q : Fin n, (terms.filter fun i => q ∈ sites i).card := by
            apply Finset.sum_congr rfl
            intro q _
            rw [Finset.card_filter]
  have hSumLe : (∑ q : Fin n, (terms.filter fun i => q ∈ sites i).card) ≤ c * n := by
    calc
      ∑ q : Fin n, (terms.filter fun i => q ∈ sites i).card
          ≤ ∑ _q : Fin n, c := Finset.sum_le_sum fun q _ => hDeg q
      _ = n * c := by simp
      _ = c * n := Nat.mul_comm n c
  omega

/-- Corollary when every few-body term acts on at least one qubit:
`terms.card ≤ c * n`. -/
theorem few_body_nonempty_term_count_le_of_qubit_degree {n c : ℕ} {I : Type*} [DecidableEq I]
    (terms : Finset I) (sites : I → Finset (Fin n))
    (hNonempty : ∀ i ∈ terms, (sites i).Nonempty)
    (hDeg : ∀ q : Fin n, (terms.filter fun i => q ∈ sites i).card ≤ c) :
    terms.card ≤ c * n := by
  have h := few_body_term_count_le_of_qubit_degree terms sites hDeg
  have hZero : (terms.filter fun i => sites i = ∅).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    exact (hNonempty i hi).ne_empty
  omega

private def prependSparseAt {n : ℕ} (site : Fin n) (words : List (SparsePauliWord n)) :
    List (SparsePauliWord n) :=
  (List.finRange 3).flatMap fun a => words.map (fun w => (site, a) :: w)

private theorem mem_prependSparseAt {n : ℕ} {site : Fin n} {words : List (SparsePauliWord n)}
    {w : SparsePauliWord n} :
    w ∈ prependSparseAt site words ↔
      ∃ a : Fin 3, ∃ tail ∈ words, w = (site, a) :: tail := by
  simp only [prependSparseAt, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
  constructor
  · rintro ⟨a, tail, hTail, rfl⟩
    exact ⟨a, tail, hTail, rfl⟩
  · rintro ⟨a, tail, hTail, rfl⟩
    exact ⟨a, tail, hTail, rfl⟩

private theorem length_prependSparseAt {n : ℕ} (site : Fin n) (words : List (SparsePauliWord n)) :
    (prependSparseAt site words).length = 3 * words.length := by
  simp [prependSparseAt, List.length_flatMap]
  omega

private theorem nodup_prependSparseAt {n : ℕ} (site : Fin n) {words : List (SparsePauliWord n)}
    (hNodup : words.Nodup) : (prependSparseAt site words).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => hNodup.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
  apply (List.nodup_finRange 3).imp
  intro a b hab w hw₁ hw₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw₁
  obtain ⟨_, _, hEq⟩ := List.mem_map.mp hw₂
  exact hab (Prod.mk.inj (List.cons.inj hEq).1).2.symm

private def enumerateSparseSuffix (n : ℕ) : (rem : ℕ) → rem ≤ n → ℕ → List (SparsePauliWord n) × ℕ
  | 0, _, _ => ([[]], 1)
  | _ + 1, _, 0 => ([[]], 1)
  | r + 1, hr, k + 1 =>
    let site : Fin n := ⟨n - (r + 1), by omega⟩
    let withoutSite := enumerateSparseSuffix n r (by omega) (k + 1)
    let withTail := enumerateSparseSuffix n r (by omega) k
    let extended := prependSparseAt site withTail.1
    let words := withoutSite.1 ++ extended
    -- Charge 3*len(withTail) for the three map/cons passes, 3*len(withTail) for flatMap
    -- concatenation, len(withoutSite) for the outer append traversal, plus 3 for branch overhead.
    (words, withoutSite.2 + withTail.2 + withoutSite.1.length + 6 * withTail.1.length + 3)

/-- Directly enumerate all canonical compact sparse Pauli words on `n` qubits
of weight at most `k`, without dense `Fin n → Fin 4` allocations or site-index
shifting. The counter charges empty-word creation, all three `map`/`cons`
extensions, `flatMap` concatenation, and outer list-append traversal. -/
@[no_expose] def enumerateSparsePauliWords (n k : ℕ) : List (SparsePauliWord n) × ℕ :=
  enumerateSparseSuffix n n le_rfl k

private theorem enumerateSparseSuffix_spec (n : ℕ) :
    ∀ (rem : ℕ) (hr : rem ≤ n) (k : ℕ),
      let res := enumerateSparseSuffix n rem hr k
      (∀ w : SparsePauliWord n, w ∈ res.1 ↔
        IsCanonicalSparseWord w ∧ w.length ≤ k ∧ ∀ x ∈ w, n - rem ≤ x.1.val) ∧
      res.1.Nodup ∧
      res.2 ≤ 3 * (rem + 1) * res.1.length := by
  intro rem
  induction rem with
  | zero =>
    intro hr k
    refine ⟨?_, by simp [enumerateSparseSuffix], by simp [enumerateSparseSuffix]⟩
    intro w
    simp only [enumerateSparseSuffix, List.mem_singleton, Nat.sub_zero]
    constructor
    · rintro rfl
      simp [IsCanonicalSparseWord]
    · rintro ⟨_, _, hGe⟩
      cases w with
      | nil => rfl
      | cons hd tl =>
        have h := hGe hd List.mem_cons_self
        omega
  | succ r ih =>
    intro hr k
    cases k with
    | zero =>
      refine ⟨?_, by simp [enumerateSparseSuffix], by simp [enumerateSparseSuffix]; omega⟩
      intro w
      simp only [enumerateSparseSuffix, List.mem_singleton]
      constructor
      · rintro rfl
        simp [IsCanonicalSparseWord]
      · rintro ⟨_, hLen, _⟩
        exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)
    | succ k =>
      have hr' : r ≤ n := by omega
      obtain ⟨hMem0, hNodup0, hCost0⟩ := ih hr' (k + 1)
      obtain ⟨hMem1, hNodup1, hCost1⟩ := ih hr' k
      let site : Fin n := ⟨n - (r + 1), by omega⟩
      have hSiteVal : site.val = n - (r + 1) := rfl
      have hStepVal : n - r = site.val + 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro w
        simp only [enumerateSparseSuffix, List.mem_append, mem_prependSparseAt]
        constructor
        · rintro (hw0 | ⟨a, tail, hTail, rfl⟩)
          · obtain ⟨hCan, hLen, hGe⟩ := (hMem0 w).mp hw0
            exact ⟨hCan, hLen, fun x hx => by have := hGe x hx; omega⟩
          · obtain ⟨hCan, hLen, hGe⟩ := (hMem1 tail).mp hTail
            refine ⟨?_, by simp [List.length_cons]; omega, ?_⟩
            · simp only [IsCanonicalSparseWord, List.map_cons, List.pairwise_cons]
              refine ⟨?_, hCan⟩
              intro j hj
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hj
              have hGeX := hGe x hx
              show site.val < x.1.val
              omega
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hxTl
              · dsimp [site]
                omega
              · have := hGe x hxTl; omega
        · rintro ⟨hCan, hLen, hGe⟩
          cases w with
          | nil =>
            exact Or.inl ((hMem0 []).mpr ⟨by simp [IsCanonicalSparseWord], Nat.zero_le _, by simp⟩)
          | cons hd tl =>
            rcases hd with ⟨s, a⟩
            have hPair := List.pairwise_cons.mp hCan
            have hsGe : n - (r + 1) ≤ s.val := hGe (s, a) List.mem_cons_self
            by_cases hsEq : s = site
            · subst hsEq
              refine Or.inr ⟨a, tl, (hMem1 tl).mpr ⟨hPair.2, ?_, ?_⟩, rfl⟩
              · simp only [List.length_cons] at hLen; omega
              · intro x hx
                have hLt : site < x.1 := hPair.1 x.1 (List.mem_map_of_mem hx)
                change site.val < x.1.val at hLt
                omega
            · have hsGt : n - r ≤ s.val := by
                have hNeVal : s.val ≠ site.val := fun h => hsEq (Fin.ext h)
                omega
              refine Or.inl ((hMem0 ((s, a) :: tl)).mpr ⟨hCan, hLen, ?_⟩)
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hxTl
              · exact hsGt
              · have hLt : s < x.1 := hPair.1 x.1 (List.mem_map_of_mem hxTl)
                change s.val < x.1.val at hLt
                omega
      · simp only [enumerateSparseSuffix]
        refine List.nodup_append'.mpr ⟨hNodup0, nodup_prependSparseAt site hNodup1, ?_⟩
        intro w hw0 hw1
        obtain ⟨_, _, hGe⟩ := (hMem0 w).mp hw0
        obtain ⟨a, tail, _, rfl⟩ := mem_prependSparseAt.mp hw1
        have hBad := hGe (site, a) List.mem_cons_self
        dsimp [site] at hBad
        omega
      · simp only [enumerateSparseSuffix, List.length_append, length_prependSparseAt]
        have hPos0 : 1 ≤ (enumerateSparseSuffix n r hr' (k + 1)).1.length := by
          have hNil : [] ∈ (enumerateSparseSuffix n r hr' (k + 1)).1 :=
            (hMem0 []).mpr ⟨by simp [IsCanonicalSparseWord], Nat.zero_le _, by simp⟩
          exact List.length_pos_of_mem hNil
        have hPos1 : 1 ≤ (enumerateSparseSuffix n r hr' k).1.length := by
          have hNil : [] ∈ (enumerateSparseSuffix n r hr' k).1 :=
            (hMem1 []).mpr ⟨by simp [IsCanonicalSparseWord], Nat.zero_le _, by simp⟩
          exact List.length_pos_of_mem hNil
        nlinarith

/-- Full specification of `enumerateSparsePauliWords`: emits each canonical
compact sparse Pauli word of weight at most `k` once, bijects via
`sparseWordToDense` onto all dense words of weight at most `k`, and runs within
`3 * (n + 1) * |W_k|` operations (charging empty words, all `map`/`cons`
extensions, `flatMap` concatenation, and outer list-append traversals). -/
theorem enumerate_sparse_pauli_words_spec (n k : ℕ) :
    let res := enumerateSparsePauliWords n k
    (∀ w : SparsePauliWord n, w ∈ res.1 ↔ IsCanonicalSparseWord w ∧ w.length ≤ k) ∧
      res.1.Nodup ∧
      (res.1.map sparseWordToDense).Nodup ∧
      (∀ p : Fin n → Fin 4, p ∈ res.1.map sparseWordToDense ↔ pauliWeight p ≤ k) ∧
      res.1.length = Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} ∧
      res.2 ≤ 3 * (n + 1) * ((k + 1) * (3 * max n 1) ^ k) := by
  obtain ⟨hMem, hNodup, hCost⟩ := enumerateSparseSuffix_spec n n le_rfl k
  have hMem' : ∀ w : SparsePauliWord n,
      w ∈ (enumerateSparsePauliWords n k).1 ↔ IsCanonicalSparseWord w ∧ w.length ≤ k := by
    intro w
    simpa [enumerateSparsePauliWords] using hMem w
  have hNodup' : (enumerateSparsePauliWords n k).1.Nodup := hNodup
  have hDenseNodup : ((enumerateSparsePauliWords n k).1.map sparseWordToDense).Nodup := by
    refine List.nodup_map_iff_inj_on hNodup' |>.mpr ?_
    intro w₁ hw₁ w₂ hw₂ hEq
    exact (canonical_sparse_word_inj ((hMem' w₁).mp hw₁).1 ((hMem' w₂).mp hw₂).1).mp hEq
  have hDenseMem : ∀ p : Fin n → Fin 4,
      p ∈ (enumerateSparsePauliWords n k).1.map sparseWordToDense ↔ pauliWeight p ≤ k := by
    intro p
    constructor
    · intro hp
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hCan, hLen⟩ := (hMem' w).mp hw
      rwa [pauli_weight_sparse_word hCan]
    · intro hp
      let sites : Finset (Fin n) := Finset.univ
      let pLocal : Fin sites.card → Fin 4 := fun j => p ((supportIndex sites).symm j).val
      let w := (localWordToCanonicalSparse sites pLocal).1
      obtain ⟨hCan, _, hDense, _⟩ := local_word_to_canonical_sparse_spec sites pLocal
      have hDenseP : sparseWordToDense w = p := by
        rw [hDense]
        funext i
        have hi : i ∈ sites := Finset.mem_univ i
        simp [extendPauliSupport, hi, pLocal]
      have hLen : w.length ≤ k := by
        rw [← pauli_weight_sparse_word hCan, hDenseP]
        exact hp
      exact List.mem_map.mpr ⟨w, (hMem' w).mpr ⟨hCan, hLen⟩, hDenseP⟩
  have hLenEq : (enumerateSparsePauliWords n k).1.length =
      Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} := by
    have hToFin : ((enumerateSparsePauliWords n k).1.map sparseWordToDense).toFinset =
        Finset.univ.filter (fun p => pauliWeight p ≤ k) := by
      ext p
      simp [hDenseMem]
    calc
      (enumerateSparsePauliWords n k).1.length
          = ((enumerateSparsePauliWords n k).1.map sparseWordToDense).length := by simp
      _ = ((enumerateSparsePauliWords n k).1.map sparseWordToDense).toFinset.card :=
          (List.toFinset_card_of_nodup hDenseNodup).symm
      _ = (Finset.univ.filter (fun p => pauliWeight p ≤ k)).card := by rw [hToFin]
      _ = Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} := (Fintype.card_subtype _).symm
  refine ⟨hMem', hNodup', hDenseNodup, hDenseMem, hLenEq, ?_⟩
  have hCost' : (enumerateSparsePauliWords n k).2 ≤
      3 * (n + 1) * (enumerateSparsePauliWords n k).1.length := hCost
  rw [hLenEq] at hCost'
  exact hCost'.trans (Nat.mul_le_mul_left _ (card_low_degree_pauli_le n k))

/-- Summing any function over the compact sparse enumeration equals summing
over all dense Pauli words of weight at most `k`. -/
theorem sum_enumerate_sparse_pauli_words {n k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin n → Fin 4) → M) :
    ((enumerateSparsePauliWords n k).1.map fun w => f (sparseWordToDense w)).sum =
      ∑ p ∈ Finset.univ.filter (fun p => pauliWeight p ≤ k), f p := by
  obtain ⟨_, _, hDenseNodup, hDenseMem, _, _⟩ := enumerate_sparse_pauli_words_spec n k
  have hToFin : ((enumerateSparsePauliWords n k).1.map sparseWordToDense).toFinset =
      Finset.univ.filter (fun p => pauliWeight p ≤ k) := by
    ext p
    simp [hDenseMem]
  have hMap : (enumerateSparsePauliWords n k).1.map (fun w => f (sparseWordToDense w)) =
      ((enumerateSparsePauliWords n k).1.map sparseWordToDense).map f := by
    rw [List.map_map]
    rfl
  rw [hMap, ← hToFin, ← Finset.sum_map_toList]
  exact ((List.toFinset_toList hDenseNodup).map f).sum_eq.symm

/-- Direct sparse evaluation of `stabilizerWordFeature` by scanning only the
stored active `(site, axis)` list. Each active site charges one sample read,
one axis comparison, and one product update (3 operations). -/
def evalSparseStabilizerFeature {n : ℕ} :
    SparsePauliWord n → StabilizerDraw n → ℝ × ℕ
  | [], _ => (1, 1)
  | (site, axis) :: rest, sample =>
    let tail := evalSparseStabilizerFeature rest sample
    let factor : ℝ := if axis = (sample site).1 then stabilizerSign (sample site).2 else 0
    (factor * tail.1, tail.2 + 3)

/-- For any canonical sparse Pauli word, `evalSparseStabilizerFeature` computes
the exact physical stabilizer feature `stabilizerWordFeature` in `3 * w.length + 1`
operations (independent of `n`). -/
theorem eval_sparse_stabilizer_feature_spec {n : ℕ} {w : SparsePauliWord n}
    (hCan : IsCanonicalSparseWord w) (sample : StabilizerDraw n) :
    (evalSparseStabilizerFeature w sample).1 =
        stabilizerWordFeature (sparseWordToDense w) sample ∧
      (evalSparseStabilizerFeature w sample).2 = 3 * w.length + 1 := by
  induction w with
  | nil =>
    refine ⟨?_, rfl⟩
    rw [← sparse_stabilizer_feature_eq]
    simp [evalSparseStabilizerFeature, sparseStabilizerFeature, sparseWordToDense]
  | cons hd tl ih =>
    rcases hd with ⟨s, a⟩
    have hTlCan : IsCanonicalSparseWord tl := (List.pairwise_cons.mp hCan).2
    have hNotMem : s ∉ tl.map Prod.fst := canonical_notMem_tail hCan
    obtain ⟨hVal, hCost⟩ := ih hTlCan
    refine ⟨?_, by simp [evalSparseStabilizerFeature, hCost]; omega⟩
    rw [← sparse_stabilizer_feature_eq] at hVal ⊢
    simp only [evalSparseStabilizerFeature, hVal, sparseStabilizerFeature]
    have hSupp :
        Finset.univ.filter (fun i : Fin n => sparseWordToDense ((s, a) :: tl) i ≠ 0) =
          insert s (Finset.univ.filter (fun i : Fin n => sparseWordToDense tl i ≠ 0)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        sparse_word_to_dense_ne_zero_iff hCan, sparse_word_to_dense_ne_zero_iff hTlCan,
        List.map_cons, List.mem_cons]
    have hsNotIn : s ∉ Finset.univ.filter (fun i : Fin n => sparseWordToDense tl i ≠ 0) := by
      intro hIn
      exact hNotMem ((sparse_word_to_dense_ne_zero_iff hTlCan s).mp (Finset.mem_filter.mp hIn).2)
    rw [hSupp, Finset.prod_insert hsNotIn]
    congr 1
    · simp only [sparseWordToDense, ↓reduceIte, Fin.succ_inj]
    · apply Finset.prod_congr rfl
      intro i hi
      have his : i ≠ s := fun h => hsNotIn (h ▸ hi)
      simp [sparseWordToDense, his]

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
