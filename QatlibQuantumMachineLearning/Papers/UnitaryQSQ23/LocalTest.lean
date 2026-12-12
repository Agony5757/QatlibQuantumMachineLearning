module

public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.PrefixSearch

/-!
# Local Pauli queries (Remark 3.1, Eqs. (80)–(81), arXiv:2310.02254v3)

The two registers retain the original input-first ordering. Product matrix
entries pair the two bits at each site. Unconstrained sites contribute the identity.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool)
open Matrix Finset

variable {n : ℕ}

/-- One entry of a Bell projector in the paired register at a single site. -/
noncomputable def bellEntry (a : Fin 4) (i j k l : Bool) : ℂ :=
  (1 / 2 : ℂ) * pauliBool a j i * pauliBool a k l

/-- The product-set observable factors into independent tests on the input-output pairs. -/
theorem pauliTest_product (letters : Fin n → Finset (Fin 4)) (i j k l : Reg n) :
    pauliTest (Fintype.piFinset letters) (i,j) (k,l) =
      ∏ t, ∑ a ∈ letters t, bellEntry a (i t) (j t) (k t) (l t) := by
  rw [Finset.prod_univ_sum, pauliTest, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h : star (pauliWord p l k) = pauliWord p k l :=
    congrArg (fun B => B k l) (word_adjoint p)
  simp only [choi, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply, entries, h]
  simp only [pauliWord, bellEntry, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- Allowed letters on a fixed or unconstrained site of an indicator string. -/
def prefixLetters (s : List (Fin 4)) (t : Fin n) : Finset (Fin 4) :=
  if ht : t.val < s.length then {s[t.val]} else univ

/-- Eq. (106) as a product of singleton and unrestricted alphabets. -/
theorem cylinder_product (s : List (Fin 4)) (hs : s.length ≤ n) :
    cylinder n s = Fintype.piFinset (prefixLetters s) := by
  ext p
  simp only [cylinder, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  have len : ((List.ofFn p).take s.length).length = s.length := by simp [hs]
  constructor
  · intro he t
    by_cases ht : t.val < s.length
    · simp only [prefixLetters, dite_eq_left ht, mem_singleton]
      have h := congrArg (fun u : List (Fin 4) => u[t.val]?) he
      simpa [List.getElem?_take, ht] using h
    · simp [prefixLetters, ht]
  · intro h
    apply List.ext_getElem len
    intro t _ ht
    have he := h ⟨t, lt_of_lt_of_le ht hs⟩
    simpa [prefixLetters, ht] using he

/-- Eq. (81) entrywise. Specified letters contribute Bell projectors,
and the remaining pairs contribute two identity factors per site. -/
theorem prefix_test_entry (s : List (Fin 4)) (hs : s.length ≤ n) (i j k l : Reg n) :
    pauliTest (cylinder n s) (i,j) (k,l) = ∏ t : Fin n,
      if ht : t.val < s.length then bellEntry s[t.val] (i t) (j t) (k t) (l t)
      else (if k t = i t then 1 else 0) * (if l t = j t then 1 else 0) := by
  rw [cylinder_product s hs, pauliTest_product]
  refine Finset.prod_congr rfl fun t _ => ?_
  by_cases h : t.val < s.length
  · simp [prefixLetters, h]
  · simp only [prefixLetters, dite_eq_right h, bellEntry]
    exact bool_resolution _ _ _ _

/-- Eq. (80). Subtracting a single identity-letter answer from one
estimates the site's influence at the same tolerance. -/
theorem influence_query (U : Matrix.unitaryGroup (Reg n) ℂ) (j : Fin n)
    (τ reply : ℝ) (hτ : 0 ≤ τ)
    (ha : accepts (choiState U) (pauliTest (univ.filter fun p => p j = 0)) τ reply) :
    |1 - reply - ∑ p ∈ univ.filter (fun p => p j ≠ 0), ‖pauliCoefficient U.val p‖ ^ 2| ≤ τ := by
  have herr := (one_query_iff U _ _ _ hτ).mp ha
  have hsum := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun p : Fin n → Fin 4 => p j = 0) (fun p => ‖pauliCoefficient U.val p‖ ^ 2)
  rw [pauli_mass_one] at hsum
  rw [← hsum, add_sub_right_comm, add_sub_cancel_right, abs_sub_comm]
  exact herr

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23
