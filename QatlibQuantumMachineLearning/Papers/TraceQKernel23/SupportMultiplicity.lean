module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin

/-!
# Support multiplicities of Pauli words

A size-`S` subsystem contributes each global Pauli word whose nonidentity positions lie in that
subsystem. Counting all such contributions gives the degeneracy and weight-layer sizes used in
Eq. (C8) of arXiv:2311.13552v1.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.TraceQKernel23

open Finset

/-- The positions where a Pauli word has a nonidentity letter. -/
def pauliSupport {n : ℕ} (a : Fin n → Fin 4) : Finset (Fin n) :=
  univ.filter fun i => a i ≠ 0

@[simp] theorem mem_pauliSupport {n : ℕ} (a : Fin n → Fin 4) (i : Fin n) :
    i ∈ pauliSupport a ↔ a i ≠ 0 := by
  simp [pauliSupport]

/-- The size-`S` subsystems of an `n`-qubit system. -/
def localSupportChoices (n S : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard S

@[simp] theorem mem_localSupportChoices {n S : ℕ} (s : Finset (Fin n)) :
    s ∈ localSupportChoices n S ↔ s.card = S := by
  simp [localSupportChoices]

@[simp] theorem card_localSupportChoices (n S : ℕ) :
    (localSupportChoices n S).card = n.choose S := by
  simp [localSupportChoices, card_powersetCard]

/-- The number of size-`S` subsystems on which a global word can occur. -/
def pauliSupportMultiplicity {n : ℕ} (S : ℕ) (a : Fin n → Fin 4) : ℕ :=
  ((localSupportChoices n S).filter fun s => pauliSupport a ⊆ s).card

/-- A compatible subsystem fills its remaining positions from the complement of the support. -/
theorem pauliSupportMultiplicity_eq_choose {n S : ℕ} (a : Fin n → Fin 4)
    (h : (pauliSupport a).card ≤ S) :
    pauliSupportMultiplicity S a = (n - (pauliSupport a).card).choose (S - (pauliSupport a).card) := by
  simpa [pauliSupportMultiplicity, localSupportChoices] using
    card_filter_powersetCard_subset (pauliSupport a) univ S (subset_univ _) h

/-- A subsystem smaller than the support cannot contribute the word. -/
theorem pauliSupportMultiplicity_eq_zero {n S : ℕ} (a : Fin n → Fin 4)
    (h : S < (pauliSupport a).card) : pauliSupportMultiplicity S a = 0 := by
  apply card_eq_zero.mpr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro s hs
  obtain ⟨hs, hsub⟩ := mem_filter.mp hs
  exact h.not_ge ((card_le_card hsub).trans_eq ((mem_localSupportChoices s).mp hs))

private theorem card_pauliCoordinateWords {n : ℕ} (s : Finset (Fin n)) (A : Finset (Fin 4)) :
    (Fintype.piFinset fun i : Fin n => if i ∈ s then A else {0}).card = A.card ^ s.card := by
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_singleton, Fintype.prod_ite_mem, prod_const]

/-- The set of global Pauli words that act trivially outside a given subsystem. -/
def pauliWordsSupported {n : ℕ} (s : Finset (Fin n)) : Finset (Fin n → Fin 4) :=
  univ.filter fun a => pauliSupport a ⊆ s

/-- A fixed subsystem permits all four Pauli letters on each of its positions. -/
theorem card_pauliWords_supported {n : ℕ} (s : Finset (Fin n)) :
    (pauliWordsSupported s).card = 4 ^ s.card := by
  let A : Finset (Fin 4) := univ
  have hset : pauliWordsSupported s = Fintype.piFinset fun i => if i ∈ s then A else {0} := by
    ext a
    simp only [pauliWordsSupported, mem_filter, mem_univ, true_and, Fintype.mem_piFinset,
      Finset.subset_iff, mem_pauliSupport]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simp [hi, A]
      · have hzero : a i = 0 := Classical.byContradiction fun hne => hi (h hne)
        simp [hi, hzero]
    · intro h i ha
      by_contra hi
      exact ha (by simpa [hi] using h i)
  rw [hset, card_pauliCoordinateWords]
  simp [A]

/-- A prescribed support admits three nonidentity letters at each of its positions. -/
theorem card_pauliWords_exact_support {n : ℕ} (s : Finset (Fin n)) :
    ((univ : Finset (Fin n → Fin 4)).filter fun a => pauliSupport a = s).card = 3 ^ s.card := by
  let A : Finset (Fin 4) := univ.erase 0
  have hset : (univ.filter fun a => pauliSupport a = s) =
      Fintype.piFinset fun i => if i ∈ s then A else {0} := by
    ext a
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, Finset.ext_iff, mem_pauliSupport]
    constructor
    · intro h i
      by_cases hi : i ∈ s <;> simpa [A, hi] using h i
    · intro h i
      by_cases hi : i ∈ s <;> simpa [A, hi] using h i
  rw [hset, card_pauliCoordinateWords]
  simp [A, card_erase_of_mem (mem_univ (0 : Fin 4))]

/-- The number of weight-`H` global Pauli words is the number of supports times the number of
letter assignments per support. -/
theorem card_pauliWords_weight (n H : ℕ) :
    ((univ : Finset (Fin n → Fin 4)).filter fun a => (pauliSupport a).card = H).card =
      n.choose H * 3 ^ H := by
  have hfilter : ((univ : Finset (Fin n → Fin 4)).filter fun a => (pauliSupport a).card = H) =
      univ.filter (fun a => pauliSupport a ∈ localSupportChoices n H) := by
    ext a
    simp
  rw [hfilter, ← sum_card_fiberwise_eq_card_filter _ _ pauliSupport]
  simp_rw [card_pauliWords_exact_support]
  rw [← card_localSupportChoices]
  exact sum_const_nat fun s hs => by rw [(mem_localSupportChoices s).mp hs]

/-- Counting word-subsystem pairs by subsystem yields the total multiplicity. -/
theorem sum_pauliSupportMultiplicity (n S : ℕ) :
    (∑ a : Fin n → Fin 4, pauliSupportMultiplicity S a) = n.choose S * 4 ^ S := by
  calc
    _ = ∑ s ∈ localSupportChoices n S, (pauliWordsSupported s).card := by
      simp only [pauliSupportMultiplicity, pauliWordsSupported, card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ = _ := by
      simp_rw [card_pauliWords_supported]
      rw [← card_localSupportChoices]
      exact sum_const_nat fun s hs => by rw [(mem_localSupportChoices s).mp hs]

end QatlibQuantumMachineLearning.Papers.TraceQKernel23
