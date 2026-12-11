module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.FewBodyObservables

/-! Exact sparse evaluation of Algorithm 1's observable scale. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped RealInnerProductSpace

/-- Given any sparse Pauli representation, merge duplicate words before
taking absolute values. This computes the exact threshold scale in
Algorithm 1 from the input terms, including cancellations. -/
theorem observable_pauli_one_norm_eq_sparse {n : ℕ} {I : Type*}
    (terms : Finset I) (w : I → Fin n → Fin 4) (c : I → ℝ) :
    observablePauliOneNorm (∑ i ∈ terms, c i • pauliObservable (w i)) =
      ∑ p ∈ terms.image w, |∑ i ∈ terms, if p = w i then c i else 0| := by
  have hCoeff (p : Fin n → Fin 4) :
      (1/2 : ℝ)^n * inner ℝ (pauliObservable p) (∑ i ∈ terms, c i • pauliObservable (w i)) =
        ∑ i ∈ terms, if p = w i then c i else 0 := by
    rw [inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_right, HermitianMat.inner_eq_re_trace]
    change (1/2 : ℝ)^n * (c i * (pauliWord p * pauliWord (w i)).trace.re) = _
    rw [pauli_word_trace_mul]
    by_cases h : p = w i
    · have hscale : (1/2 : ℝ)^n * (2:ℝ)^n = 1 := by
        rw [← mul_pow]
        norm_num
      simp only [h, ite_true, ← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_pow, Complex.ofReal_re]
      calc
        _ = c i * ((1/2 : ℝ)^n * (2:ℝ)^n) := by ring
        _ = _ := by rw [hscale, mul_one]
    · simp [h]
  unfold observablePauliOneNorm
  simp_rw [hCoeff]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro p _ hAbsent
  rw [Finset.sum_eq_zero, abs_zero]
  intro i hi
  exact ite_eq_right (fun h => hAbsent (Finset.mem_image.mpr ⟨i, hi, h.symm⟩))

/-- For the local-matrix inputs, the exact threshold scale uses the
grouped local Pauli expansions. The number of local entries before
grouping is bounded by the input term count times four to the locality. -/
theorem few_body_threshold_scale_eq_grouped {n κ : ℕ} {I : Type*}
    (terms : Finset I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
    (hSites : ∀ i ∈ terms, (sites i).card ≤ κ) :
    let entries := terms.sigma (fun i => (Finset.univ : Finset (Fin (sites i).card → Fin 4)))
    let w := fun row : (Σ i : I, Fin (sites i).card → Fin 4) => extendPauliSupport (sites row.1) row.2
    let c := fun row : (Σ i : I, Fin (sites i).card → Fin 4) => localPauliCoefficient (A row.1) row.2
    observablePauliOneNorm (∑ i ∈ terms, embedFewBody (sites i) (A i)) =
      (∑ p ∈ entries.image w, |∑ row ∈ entries, if p = w row then c row else 0|) ∧
      entries.card ≤ terms.card * 4^κ := by
  intro entries w c
  have hExpanded : (∑ i ∈ terms, embedFewBody (sites i) (A i)) =
      ∑ row ∈ entries, c row • pauliObservable (w row) := by
    rw [show entries = terms.sigma _ from rfl, Finset.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => embedded_few_body_pauli_expansion (sites i) (A i))
  refine ⟨hExpanded ▸ observable_pauli_one_norm_eq_sparse entries w c, ?_⟩
  change (terms.sigma (fun i => (Finset.univ : Finset (Fin (sites i).card → Fin 4)))).card ≤ _
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _i ∈ terms, 4^κ := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by decide) (hSites i hi)
    _ = _ := by simp

section Grouping

variable {K R : Type*} [DecidableEq K] [AddCommMonoid R]

private def coeffAt (key : K) (rows : List (K × R)) : R :=
  (rows.map fun row => if row.1 = key then row.2 else 0).sum

private def insertCoeff (row : K × R) : List (K × R) → List (K × R) × ℕ
  | [] => ([row], 0)
  | head :: tail =>
    if head.1 = row.1 then ((head.1, head.2 + row.2) :: tail, 1)
    else
      let inserted := insertCoeff row tail
      (head :: inserted.1, inserted.2 + 1)

/-- Merge duplicate sparse coefficients, retaining the accumulated coefficient
even when it cancels to zero. Count one key equality test for each visited row. -/
def groupSparseCoeffs : List (K × R) → List (K × R) × ℕ
  | [] => ([], 0)
  | row :: tail =>
    let grouped := groupSparseCoeffs tail
    let inserted := insertCoeff row grouped.1
    (inserted.1, grouped.2 + inserted.2)

private theorem coeffAt_insert (row : K × R) (key : K) (rows : List (K × R)) :
    coeffAt key (insertCoeff row rows).1 =
      (if row.1 = key then row.2 else 0) + coeffAt key rows := by
  induction rows with
  | nil => simp [insertCoeff, coeffAt]
  | cons head tail ih =>
    by_cases equal : head.1 = row.1
    · by_cases atKey : row.1 = key <;>
        simp [insertCoeff, coeffAt, equal, atKey, add_comm, add_assoc]
    · rw [insertCoeff, ite_eq_right (fun eq => (equal eq).elim)]
      simp only [coeffAt, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      ac_rfl

private theorem mem_keys_insert (row : K × R) (key : K) (rows : List (K × R)) :
    key ∈ ((insertCoeff row rows).1.map Prod.fst) ↔ key = row.1 ∨ key ∈ rows.map Prod.fst := by
  induction rows with
  | nil => simp [insertCoeff]
  | cons head tail ih =>
    by_cases equal : head.1 = row.1 <;>
      simp [insertCoeff, equal, ih, or_left_comm]

private theorem insert_keys_nodup (row : K × R) (rows : List (K × R))
    (distinct : (rows.map Prod.fst).Nodup) : ((insertCoeff row rows).1.map Prod.fst).Nodup := by
  induction rows with
  | nil => simp [insertCoeff]
  | cons head tail ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    by_cases equal : head.1 = row.1
    · simpa [insertCoeff, equal] using distinct
    · simpa [insertCoeff, equal, mem_keys_insert, distinct.1] using ih distinct.2

private theorem insert_size_cost (row : K × R) (rows : List (K × R)) :
    (insertCoeff row rows).1.length ≤ rows.length + 1 ∧
    (insertCoeff row rows).2 ≤ rows.length := by
  induction rows with
  | nil => simp [insertCoeff]
  | cons head tail ih =>
    by_cases equal : head.1 = row.1 <;> simp [insertCoeff, equal, ih]

private theorem group_coeffAt (key : K) (rows : List (K × R)) :
    coeffAt key (groupSparseCoeffs rows).1 = coeffAt key rows := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rw [groupSparseCoeffs, coeffAt_insert, ih]
    rfl

private theorem group_keys (rows : List (K × R)) (key : K) :
    key ∈ (groupSparseCoeffs rows).1.map Prod.fst ↔ key ∈ rows.map Prod.fst := by
  induction rows with
  | nil => rfl
  | cons row tail ih =>
    rw [groupSparseCoeffs, mem_keys_insert, ih]
    simp

private theorem group_keys_nodup (rows : List (K × R)) :
    ((groupSparseCoeffs rows).1.map Prod.fst).Nodup := by
  induction rows with
  | nil => simp [groupSparseCoeffs]
  | cons row tail ih =>
    exact insert_keys_nodup row _ ih

/-- A list of `L` sparse entries produces at most `L` groups and needs at most
`0 + 1 + ... + (L - 1)` key tests. The count excludes computing the entries and
the internal cost of each key test. -/
theorem sparse_grouping_size_cost (rows : List (K × R)) :
    (groupSparseCoeffs rows).1.length ≤ rows.length ∧
    (groupSparseCoeffs rows).2 ≤ ∑ i ∈ Finset.range rows.length, i := by
  induction rows with
  | nil => simp [groupSparseCoeffs]
  | cons row tail ih =>
    have inserted := insert_size_cost row (groupSparseCoeffs tail).1
    simp only [groupSparseCoeffs, List.length_cons, Finset.sum_range_succ]
    exact ⟨by omega, by omega⟩

end Grouping

private theorem coeffAt_zero {K : Type*} [DecidableEq K] (key : K) (rows : List (K × ℝ))
    (absent : key ∉ rows.map Prod.fst) : coeffAt key rows = 0 := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    change (if row.1 = key then row.2 else 0) + coeffAt key rest = 0
    simp [Ne.symm absent.1, ih absent.2]

private theorem abs_group_sum {K : Type*} [DecidableEq K] (rows : List (K × ℝ))
    (distinct : (rows.map Prod.fst).Nodup) :
    (rows.map fun row => |row.2|).sum =
      ∑ key ∈ (rows.map Prod.fst).toFinset, |coeffAt key rows| := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    have absent : row.1 ∉ (rest.map Prod.fst).toFinset := by simpa using distinct.1
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert absent]
    congr 1
    · change |row.2| = |(if row.1 = row.1 then row.2 else 0) + coeffAt row.1 rest|
      simp [coeffAt_zero row.1 rest distinct.1]
    · rw [ih distinct.2]
      apply Finset.sum_congr rfl
      intro key member
      have different : row.1 ≠ key := fun same => absent (same ▸ member)
      change |coeffAt key rest| = |(if row.1 = key then row.2 else 0) + coeffAt key rest|
      simp [different]

private theorem abs_grouped_evaluation {K I : Type*} [DecidableEq K]
    (entries : Finset I) (w : I → K) (c : I → ℝ) :
    ((groupSparseCoeffs (entries.toList.map (fun i => (w i, c i)))).1.map
      fun row => |row.2|).sum =
      ∑ key ∈ entries.image w, |∑ i ∈ entries, if key = w i then c i else 0| := by
  let rows := entries.toList.map (fun i => (w i, c i))
  rw [abs_group_sum _ (group_keys_nodup _)]
  have keys : ((groupSparseCoeffs rows).1.map Prod.fst).toFinset = entries.image w := by
    ext key
    rw [List.mem_toFinset, group_keys]
    simp [rows, List.map_map, Function.comp_def, Finset.mem_image]
  rw [keys]
  apply Finset.sum_congr rfl
  intro key _
  rw [group_coeffAt]
  simp only [coeffAt, List.map_map, Function.comp_def, Finset.sum_map_toList, eq_comm]

/-- Algorithm 1's Pauli one-norm can be computed by grouping the expanded
local Pauli rows in a list and then summing their absolute coefficients.
For each observable, the number of key tests is bounded by the sum of
all smaller nonnegative integers than the number of expanded rows.
The same triangular bound also holds using the input term count times
four to the locality as an upper bound on that row count. -/
theorem few_body_threshold_scale_grouping_cost {n κ : ℕ} {I : Type*}
    (terms : Finset I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
    (hSites : ∀ i ∈ terms, (sites i).card ≤ κ) :
    let entries := terms.sigma (fun i => (Finset.univ : Finset (Fin (sites i).card → Fin 4)))
    let rows := entries.toList.map (fun row =>
      (extendPauliSupport (sites row.1) row.2, localPauliCoefficient (A row.1) row.2))
    let grouped := groupSparseCoeffs rows
    observablePauliOneNorm (∑ i ∈ terms, embedFewBody (sites i) (A i)) =
      (grouped.1.map fun row => |row.2|).sum ∧
    grouped.2 ≤ ∑ i ∈ Finset.range rows.length, i ∧
    grouped.2 ≤ ∑ i ∈ Finset.range (terms.card * 4^κ), i := by
  intro entries rows grouped
  obtain ⟨scale, count⟩ := few_body_threshold_scale_eq_grouped terms sites A hSites
  have rowCost := (sparse_grouping_size_cost rows).2
  refine ⟨scale.trans (abs_grouped_evaluation _ _ _).symm, rowCost, ?_⟩
  exact rowCost.trans
    (Finset.sum_le_sum_of_subset
      (Finset.range_mono (by simpa only [rows, List.length_map, Finset.length_toList] using count)))

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
