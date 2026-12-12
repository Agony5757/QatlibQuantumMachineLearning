module

public import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.ChoiMass
public import Mathlib.Data.List.OfFn

/-!
# Statistical Goldreich–Levin search

Algorithm 1 and Theorem 4.1 of arXiv:2310.02254v3. At depth k each live
prefix is extended by all four letters. The cost component charges every
child query before thresholding, including discarded children.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliCoefficient)

variable {n : ℕ}

/-- All words with the given initial segment in Eq. (106). -/
def cylinder (n : ℕ) (s : List (Fin 4)) : Finset (Fin n → Fin 4) :=
  Finset.univ.filter fun p => (List.ofFn p).take s.length = s

/-- The total Fourier mass under a single prefix. -/
noncomputable def weight (U : Matrix.unitaryGroup (Reg n) ℂ) (s : List (Fin 4)) : ℝ :=
  ∑ p ∈ cylinder n s, ‖pauliCoefficient U.val p‖ ^ 2

private theorem take_full (p : Fin n → Fin 4) :
    (List.ofFn p).take n = List.ofFn p :=
  List.take_of_length_le (by simp)

/-- For a full-length prefix the queried set has exactly one member. -/
theorem cylinder_full (p : Fin n → Fin 4) : cylinder n (List.ofFn p) = {p} := by
  ext q
  simp [cylinder, take_full, List.ofFn_injective.eq_iff]

/-- Distinct prefixes of a common length cover disjoint sets of Fourier terms. -/
theorem level_weight_le (U : Matrix.unitaryGroup (Reg n) ℂ) (k : ℕ)
    (S : Finset (List (Fin 4))) (hlen : ∀ s ∈ S, s.length = k) :
    ∑ s ∈ S, weight U s ≤ 1 := by
  unfold weight cylinder
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, ← pauli_mass_one U]
  refine Finset.sum_le_sum fun p _ => ?_
  simp_rw [Finset.sum_congr (s₂ := S) rfl (fun s hs =>
    show (if (List.ofFn p).take s.length = s then ‖pauliCoefficient U.val p‖ ^ 2 else 0) =
      (if (List.ofFn p).take k = s then ‖pauliCoefficient U.val p‖ ^ 2 else 0) by rw [hlen s hs])]
  rw [Finset.sum_ite_eq]
  split <;> simp

/-- All four children per retained parent, before any calls to the oracle. -/
def children (S : Finset (List (Fin 4))) : Finset (List (Fin 4)) :=
  (S ×ˢ (Finset.univ : Finset (Fin 4))).image fun p => p.1 ++ [p.2]

/-- Each extension has a unique parent and last letter. Thus all four calls
per parent in the cost recurrence correspond to distinct tested prefixes. -/
theorem children_card (S : Finset (List (Fin 4))) : (children S).card = 4 * S.card := by
  unfold children
  rw [Finset.card_image_of_injective]
  · simp [Nat.mul_comm]
  · rintro ⟨s, x⟩ ⟨t, y⟩ he
    change s ++ [x] = t ++ [y] at he
    have h := congrArg List.reverse he
    simp at h
    exact Prod.ext h.2 h.1

/-- Search frontier and cumulative number of scheduled QStat calls. -/
noncomputable def search (a : List (Fin 4) → ℝ) (γ : ℝ) :
    ℕ → Finset (List (Fin 4)) × ℕ
  | 0 => ({[]}, 0)
  | k+1 =>
    let prev := search a γ k
    ((children prev.1).filter fun s => γ^2 / 2 ≤ a s, prev.2 + 4 * prev.1.card)

/-- Each level of the search consists only of prefixes of the current length. -/
theorem search_length (a : List (Fin 4) → ℝ) (γ : ℝ) (k : ℕ) :
    ∀ s ∈ (search a γ k).1, s.length = k := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    intro s hs
    rw [search] at hs
    obtain ⟨⟨t,x⟩, h, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).1
    simp [ih t (Finset.mem_product.mp h).1]

/-- All returned strings really are full Pauli words. -/
theorem output_is_word (a : List (Fin 4) → ℝ) (γ : ℝ) (s : List (Fin 4))
    (hs : s ∈ (search a γ n).1) : ∃ p : Fin n → Fin 4, List.ofFn p = s := by
  have hlen := search_length a γ n s hs
  subst n
  exact ⟨s.get, List.ofFn_get s⟩

/-- Eq. (53) instantiated with a Pauli cylinder and the tolerance in Algorithm 1. -/
def ValidReplies (U : Matrix.unitaryGroup (Reg n) ℂ) (γ : ℝ) (a : List (Fin 4) → ℝ) : Prop :=
  ∀ s, accepts (choiState U) (pauliTest (cylinder n s)) (γ^2 / 4) (a s)

variable {U : Matrix.unitaryGroup (Reg n) ℂ} {a : List (Fin 4) → ℝ} {γ : ℝ}

private theorem reply_error (ha : ValidReplies U γ a) (s : List (Fin 4)) :
    |a s - weight U s| ≤ γ^2 / 4 :=
  (one_query_iff U _ _ _ (by positivity)).mp (ha s)

/-- Every retained nonempty prefix contains at least γ²/4 true mass. -/
theorem retained_mass (ha : ValidReplies U γ a) (k : ℕ) (s : List (Fin 4))
    (hs : s ∈ (search a γ (k+1)).1) : γ^2 / 4 ≤ weight U s := by
  rw [search] at hs
  have h : γ^2 / 2 ≤ a s := (Finset.mem_filter.mp hs).2
  linarith [(abs_le.mp (reply_error ha s)).2]

/-- Every prefix of a coefficient of magnitude at least γ survives the search. -/
theorem heavy_retained (ha : ValidReplies U γ a) (p : Fin n → Fin 4)
    (hp : γ ≤ ‖pauliCoefficient U.val p‖) (hγ : 0 < γ) (k : ℕ) (hk : k ≤ n) :
    (List.ofFn p).take k ∈ (search a γ k).1 := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · apply Finset.mem_image.mpr
      have hlt : k < (List.ofFn p).length := by simpa using hk
      exact ⟨((List.ofFn p).take k, (List.ofFn p)[k]),
        Finset.mem_product.mpr ⟨ih (by omega), Finset.mem_univ _⟩,
        (List.take_succ_eq_append_getElem hlt).symm⟩
    · let s := (List.ofFn p).take (k+1)
      have hmem : p ∈ cylinder n s := by simp [cylinder, s]
      have hmass : ‖pauliCoefficient U.val p‖ ^ 2 ≤ weight U s :=
        Finset.single_le_sum (f := fun q => ‖pauliCoefficient U.val q‖ ^ 2)
          (fun _ _ => sq_nonneg _) hmem
      change γ^2 / 2 ≤ a s
      nlinarith [(abs_le.mp (reply_error ha s)).1]

/-- Eq. (107), including the empty prefix at depth zero. -/
theorem frontier_size (ha : ValidReplies U γ a) (hγ : γ ≤ 1) (hpos : 0 < γ) (k : ℕ) :
    ((search a γ k).1.card : ℝ) * γ^2 ≤ 4 := by
  cases k with
  | zero => simp only [search, Finset.card_singleton, Nat.cast_one, one_mul]; nlinarith
  | succ k =>
    have h := (Finset.sum_le_sum (s := (search a γ (k+1)).1)
      (fun s hs => retained_mass ha k s hs)).trans
      (level_weight_le U (k+1) _ (search_length a γ (k+1)))
    rw [Finset.sum_const, nsmul_eq_mul] at h
    linarith

/-- The search uses at most 16 k/γ² calls at tolerance γ²/4 through depth k. -/
theorem search_query_count (ha : ValidReplies U γ a) (hγ : γ ≤ 1) (hpos : 0 < γ) (k : ℕ) :
    ((search a γ k).2 : ℝ) * γ^2 ≤ 16 * k := by
  induction k with
  | zero => simp [search]
  | succ k ih =>
    rw [search]
    dsimp only
    push_cast
    linarith [frontier_size ha hγ hpos k]

/-- Theorem 4.1 with an explicit query constant. Every heavy word appears,
and every reported word has magnitude at least half the threshold. -/
theorem goldreich_levin_qsq (ha : ValidReplies U γ a) (hpos : 0 < γ) (hγ : γ ≤ 1) :
    ((search a γ n).2 : ℝ) ≤ 16 * n / γ^2 ∧
    (∀ p, γ ≤ ‖pauliCoefficient U.val p‖ → List.ofFn p ∈ (search a γ n).1) ∧
    ∀ p, List.ofFn p ∈ (search a γ n).1 → γ / 2 ≤ ‖pauliCoefficient U.val p‖ := by
  refine ⟨(le_div_iff₀ (by positivity)).mpr (search_query_count ha hγ hpos n), ?_, ?_⟩
  · intro p hp
    simpa only [take_full] using heavy_retained ha p hp hpos n le_rfl
  · intro p hp
    cases n with
    | zero =>
      have he : weight U (List.ofFn p) = 1 := by
        have hc : cylinder 0 (List.ofFn p) = Finset.univ := by
          ext q
          rw [cylinder_full, Finset.mem_singleton]
          exact iff_of_true (Subsingleton.elim q p) (Finset.mem_univ _)
        rw [weight, hc, pauli_mass_one]
      rw [weight, cylinder_full, Finset.sum_singleton] at he
      nlinarith [norm_nonneg (pauliCoefficient U.val p)]
    | succ k =>
      have he := retained_mass ha k _ hp
      rw [weight, cylinder_full, Finset.sum_singleton] at he
      nlinarith [norm_nonneg (pauliCoefficient U.val p)]

end QatlibQuantumMachineLearning.Papers.UnitaryQSQ23
