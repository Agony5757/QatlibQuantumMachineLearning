module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliThresholdLearning
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

/-! Counting the low-degree coefficients for the training resource bound. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

private def prependPauli {n : ℕ} (a : Fin 4) (words : List (Fin n → Fin 4)) :
    List (Fin (n + 1) → Fin 4) :=
  words.map (Fin.cons a)

private def prependNonzeroPaulis {n : ℕ} (words : List (Fin n → Fin 4)) :
    List (Fin (n + 1) → Fin 4) :=
  (List.finRange 3).flatMap (fun a => prependPauli a.succ words)

/-- Enumerate the retained words by extending suffixes that already fit
the remaining weight budget. The counter records the creation of an empty word and
each prefix extension. The three nonidentity prefixes share the smaller suffix list. -/
@[no_expose] def enumeratePauliWords : (n k : ℕ) → List (Fin n → Fin 4) × ℕ
  | 0, _ => ([Fin.elim0], 1)
  | n + 1, 0 =>
    let zero := enumeratePauliWords n 0
    let words := prependPauli 0 zero.1
    (words, zero.2 + words.length)
  | n + 1, k + 1 =>
    let zero := enumeratePauliWords n (k + 1)
    let nonzero := enumeratePauliWords n k
    let words := prependPauli 0 zero.1 ++ prependNonzeroPaulis nonzero.1
    (words, zero.2 + nonzero.2 + words.length)

private theorem mem_prependPauli {n : ℕ} {a : Fin 4} {xs : List (Fin n → Fin 4)}
    {p : Fin (n + 1) → Fin 4} : p ∈ prependPauli a xs ↔ p 0 = a ∧ Fin.tail p ∈ xs := by
  constructor
  · rintro hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨Fin.cons_zero _ _, by simpa using hq⟩
  · rintro ⟨h, hp⟩
    exact List.mem_map.mpr ⟨Fin.tail p, hp, h ▸ Fin.cons_self_tail p⟩

private theorem mem_prependNonzeroPaulis {n : ℕ} {xs : List (Fin n → Fin 4)}
    {p : Fin (n + 1) → Fin 4} :
    p ∈ prependNonzeroPaulis xs ↔ p 0 ≠ 0 ∧ Fin.tail p ∈ xs := by
  simp only [prependNonzeroPaulis, List.mem_flatMap, List.mem_finRange, true_and, mem_prependPauli]
  constructor
  · rintro ⟨a, h, hp⟩
    rw [h]
    exact ⟨Fin.succ_ne_zero a, hp⟩
  · rintro ⟨ha, hp⟩
    obtain ⟨a, h⟩ := Fin.exists_succ_eq_of_ne_zero ha
    exact ⟨a, h.symm, hp⟩

private theorem pauliWeight_head {n : ℕ} (p : Fin (n + 1) → Fin 4) :
    pauliWeight p = (if p 0 ≠ 0 then 1 else 0) + pauliWeight (Fin.tail p) := by
  unfold pauliWeight
  rw [Finset.card_filter, Fin.sum_univ_succ, Finset.card_filter]
  rfl

/-- The enumeration produces exactly the words of weight at most the
requested cutoff, including the empty register and cutoffs above the register size. -/
theorem mem_enumerate_pauli_words {n k : ℕ} (p : Fin n → Fin 4) :
    p ∈ (enumeratePauliWords n k).1 ↔ pauliWeight p ≤ k := by
  induction n generalizing k with
  | zero =>
    have h : p = Fin.elim0 := Subsingleton.elim _ _
    subst p
    simp [enumeratePauliWords, pauliWeight]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [enumeratePauliWords, mem_prependPauli, ih, pauliWeight_head]
      by_cases h : p 0 = 0 <;> simp [h]
    | succ k =>
      simp only [enumeratePauliWords, List.mem_append, mem_prependPauli, mem_prependNonzeroPaulis,
        ih, pauliWeight_head]
      by_cases h : p 0 = 0 <;> simp [h, Nat.add_comm 1]

private theorem nodup_prependPauli {n : ℕ} (a : Fin 4) {xs : List (Fin n → Fin 4)}
    (h : xs.Nodup) : (prependPauli a xs).Nodup :=
  h.map (Fin.cons_right_injective (α := fun _ : Fin (n + 1) => Fin 4) a)

private theorem nodup_prependNonzeroPaulis {n : ℕ} {xs : List (Fin n → Fin 4)}
    (h : xs.Nodup) : (prependNonzeroPaulis xs).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun a _ => nodup_prependPauli a.succ h, ?_⟩
  apply (List.nodup_finRange 3).imp
  intro a b hab p hp hq
  exact hab (Fin.succ_inj.mp ((mem_prependPauli.mp hp).1.symm.trans (mem_prependPauli.mp hq).1))

/-- Each retained word is emitted once. Different prefixes give disjoint lists,
including the identity prefix and the three possible nonidentity prefixes. -/
theorem enum_pauli_words_nodup (n k : ℕ) : (enumeratePauliWords n k).1.Nodup := by
  induction n generalizing k with
  | zero => simp [enumeratePauliWords]
  | succ n ih =>
    cases k with
    | zero => exact nodup_prependPauli 0 (ih 0)
    | succ k =>
      refine List.nodup_append'.mpr ⟨nodup_prependPauli 0 (ih (k + 1)),
        nodup_prependNonzeroPaulis (ih k), ?_⟩
      intro p hp hq
      exact (mem_prependNonzeroPaulis.mp hq).1 (mem_prependPauli.mp hp).1

private theorem enum_pauli_toFinset (n k : ℕ) :
    (enumeratePauliWords n k).1.toFinset = Finset.univ.filter (fun p => pauliWeight p ≤ k) := by
  ext p
  simp [mem_enumerate_pauli_words]

/-- Summing over the generated list gives exactly the sum over all low-weight
words in the register. The equality uses duplicate-free enumeration. -/
theorem sum_enumerated_pauli_words {n k : ℕ} {M : Type*} [AddCommMonoid M]
    (f : (Fin n → Fin 4) → M) :
    (((enumeratePauliWords n k).1).map f).sum =
      ∑ p ∈ Finset.univ.filter (fun p => pauliWeight p ≤ k), f p := by
  rw [← enum_pauli_toFinset, ← Finset.sum_map_toList]
  exact ((List.toFinset_toList (enum_pauli_words_nodup n k)).map f).sum_eq.symm

private theorem length_prependNonzeroPaulis {n : ℕ} (xs : List (Fin n → Fin 4)) :
    (prependNonzeroPaulis xs).length = 3 * xs.length := by
  simp [prependNonzeroPaulis, prependPauli, List.length_flatMap]
  omega

/-- The enumeration uses at most one register-length factor times its final
list length in empty-word and prefix-extension operations. The count does not
include list copying, measurement queries, or evaluation of the retained features. -/
theorem enum_pauli_words_cost (n k : ℕ) :
    (enumeratePauliWords n k).2 ≤ (n + 1) * (enumeratePauliWords n k).1.length := by
  induction n generalizing k with
  | zero => simp [enumeratePauliWords]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [enumeratePauliWords, prependPauli, List.length_map]
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (ih 0) _
    | succ k =>
      simp only [enumeratePauliWords, List.length_append, length_prependNonzeroPaulis,
        prependPauli, List.length_map]
      rw [Nat.add_mul, one_mul]
      apply Nat.add_le_add_right
      refine (Nat.add_le_add (ih (k + 1)) (ih k)).trans ?_
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

private theorem card_pauli_weight_eq_le (n weight : ℕ) :
    Fintype.card {p : Fin n → Fin 4 // pauliWeight p = weight} ≤ n.choose weight * 3^weight := by
  let Sites := ↥(Finset.univ.powersetCard weight : Finset (Finset (Fin n)))
  let W := {p : Fin n → Fin 4 // pauliWeight p = weight}
  let support (p : W) := (Finset.univ.filter fun i => p.val i ≠ 0)
  have hCard (p : W) : (support p).card = weight := p.property
  let index (p : W) : Sites := ⟨support p, Finset.mem_powersetCard_univ.mpr (hCard p)⟩
  let encode (p : W) : Σ s : Sites, s.val → Fin 3 :=
    ⟨index p, fun i => (p.val i).pred (Finset.mem_filter.mp i.property).2⟩
  let decode (data : Σ s : Sites, s.val → Fin 3) (i : Fin n) : Fin 4 :=
    if hi : i ∈ data.1.val then (data.2 ⟨i, hi⟩).succ else 0
  have hDecode (p : W) (i : Fin n) : decode (encode p) i = p.val i := by
    by_cases hp : p.val i = 0
    · have hout : i ∉ (encode p).1.val := by simp [encode, index, support, hp]
      simp [decode, hout, hp]
    · have hin : i ∈ (encode p).1.val := by simp [encode, index, support, hp]
      simp only [decode, dite_eq_left hin]
      exact Fin.succ_pred _ hp
  have hInj : Function.Injective encode := by
    intro p q he
    apply Subtype.ext
    funext i
    rw [← hDecode p i, he, hDecode q i]
  have count (s : Sites) : Fintype.card (s.val → Fin 3) = 3^weight := by
    have hc : s.val.card = weight := Finset.mem_powersetCard_univ.mp s.property
    simp [hc]
  have hSites : Fintype.card Sites = n.choose weight := by
    dsimp only [Sites]
    rw [Fintype.card_coe, Finset.card_powersetCard]
    simp
  calc
    _ ≤ Fintype.card (Σ s : Sites, s.val → Fin 3) := Fintype.card_le_of_injective encode hInj
    _ = _ := by
      rw [Fintype.card_sigma]
      simp_rw [count]
      simp [hSites]

/-- Every possible low-degree feature is counted by the size of its support
and the three choices on that support. The bound also covers zero qubits
and degrees larger than the register. -/
theorem card_low_degree_pauli_le (n k : ℕ) :
    Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} ≤
      (k + 1) * (3 * max n 1)^k := by
  let L := {p : Fin n → Fin 4 // pauliWeight p ≤ k}
  let W := fun j : Fin (k + 1) => {p : Fin n → Fin 4 // pauliWeight p = j.val}
  let encode (p : L) : Σ j : Fin (k + 1), W j :=
    ⟨⟨pauliWeight p.val, Nat.lt_succ_of_le p.property⟩, ⟨p.val, rfl⟩⟩
  have hInj : Function.Injective encode := by
    intro p q h
    exact Subtype.ext (congrArg (fun s : Σ j : Fin (k + 1), W j => s.2.val) h)
  calc
    _ ≤ Fintype.card (Σ j : Fin (k + 1), W j) := Fintype.card_le_of_injective encode hInj
    _ = ∑ j, Fintype.card (W j) := Fintype.card_sigma
    _ ≤ ∑ j : Fin (k + 1), n.choose j.val * 3^j.val :=
      Finset.sum_le_sum (fun j _ => card_pauli_weight_eq_le n j.val)
    _ ≤ ∑ _j : Fin (k + 1), (3 * max n 1)^k := by
      apply Finset.sum_le_sum
      intro j _
      calc
        _ ≤ n^j.val * 3^j.val := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
        _ = (n * 3)^j.val := (mul_pow _ _ _).symm
        _ ≤ (3 * max n 1)^j.val := by
          apply Nat.pow_le_pow_left
          rw [mul_comm n 3]
          exact Nat.mul_le_mul_left _ (le_max_left _ _)
        _ ≤ (3 * max n 1)^k :=
          pow_le_pow_right₀ (by omega) (Nat.le_of_lt_succ j.isLt)
    _ = _ := by simp

/-- The number of counted prefix extensions and empty-word creations is
bounded by one register-length factor times the source low-weight count bound. -/
theorem enum_pauli_words_cost_le (n k : ℕ) :
    (enumeratePauliWords n k).2 ≤ (n + 1) * ((k + 1) * (3 * max n 1)^k) := by
  have length : (enumeratePauliWords n k).1.length =
      Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} := by
    rw [← List.toFinset_card_of_nodup (enum_pauli_words_nodup n k), enum_pauli_toFinset,
      Fintype.card_subtype]
  exact (enum_pauli_words_cost n k).trans
    (Nat.mul_le_mul_left _ (length.symm ▸ card_low_degree_pauli_le n k))

/-- A sufficient sample count for the shared stabilizer queries of one
output observable. The logarithm counts all low-degree feature failures,
and the denominator is governed by the accuracy left after oracle error. -/
theorem pauli_training_failure_bound_le (n k samples : ℕ) (accuracy τ δ : ℝ) (hδ : 0 < δ)
    (hSamples : Real.log (2 * ((k+1) * (3 * max n 1)^k : ℕ) / δ) ≤
      (samples : ℝ) * (accuracy - τ)^2 / 2) :
    (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) *
      (2 * Real.exp (-(samples : ℝ) * (accuracy - τ)^2 / 2)) ≤ δ := by
  let count : ℝ := ((k+1) * (3 * max n 1)^k : ℕ)
  have hcNat : 0 < (k+1) * (3 * max n 1)^k := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hc : 0 < count := by
    change 0 < ((((k+1) * (3 * max n 1)^k : ℕ)) : ℝ)
    exact_mod_cast hcNat
  have hArg : 0 < 2 * count / δ := by positivity
  have hCount : (Fintype.card {p : Fin n → Fin 4 // pauliWeight p ≤ k} : ℝ) ≤ count := by
    change _ ≤ ((((k+1) * (3 * max n 1)^k : ℕ)) : ℝ)
    exact_mod_cast card_low_degree_pauli_le n k
  change Real.log (2 * count / δ) ≤ (samples : ℝ) * (accuracy - τ)^2 / 2 at hSamples
  have hExp : Real.exp (-(samples : ℝ) * (accuracy - τ)^2 / 2) ≤
      Real.exp (-Real.log (2 * count / δ)) := by
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ count * (2 * Real.exp (-(samples : ℝ) * (accuracy - τ)^2 / 2)) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ ≤ count * (2 * Real.exp (-Real.log (2 * count / δ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp (by norm_num)) hc.le
    _ = δ := by
      rw [Real.exp_neg, Real.exp_log hArg]
      field_simp

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
