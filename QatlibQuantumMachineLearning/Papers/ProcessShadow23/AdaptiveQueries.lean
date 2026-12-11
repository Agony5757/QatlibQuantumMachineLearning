module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.QueryCounting

/-! A fixed-length adaptive statistical test with an explicit randomized seed. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21 (NonidentityPauli)
open scoped RealInnerProductSpace

/-- A query policy and verdict with all internal randomness supplied by a seed.
Each query can depend on the replies at earlier positions. -/
structure AdaptiveProcessTest (n t : ℕ) (S : Type*) where
  query : S → (i : Fin t) → (Fin i.val → ℝ) → ProcessQuery (Reg n)
  decide : S → (Fin t → ℝ) → Bool

/-- The transcript produced when the test interacts with a fixed reply oracle. -/
noncomputable def AdaptiveProcessTest.transcript {n t : ℕ} {S : Type*}
    (test : AdaptiveProcessTest n t S) (s : S) (oracle : ProcessQuery (Reg n) → ℝ)
    (i : Fin t) : ℝ :=
  oracle (test.query s i fun j => test.transcript s oracle ⟨j.val, j.isLt.trans i.isLt⟩)
termination_by i.val
decreasing_by exact j.isLt

/-- An alternative oracle agreeing with the queries along a fixed
reference transcript produces that same adaptive transcript. -/
theorem transcript_eq_of_agreement {n t : ℕ} {S : Type*}
    (test : AdaptiveProcessTest n t S) (s : S)
    (reference oracle : ProcessQuery (Reg n) → ℝ)
    (agree : ∀ i, let q := test.query s i fun j =>
          test.transcript s reference ⟨j.val, j.isLt.trans i.isLt⟩
        oracle q = reference q)
    (i : Fin t) : test.transcript s oracle i = test.transcript s reference i := by
  have history : (fun j : Fin i.val => test.transcript s oracle ⟨j.val, j.isLt.trans i.isLt⟩) =
      (fun j : Fin i.val => test.transcript s reference ⟨j.val, j.isLt.trans i.isLt⟩) := by
    funext j
    exact transcript_eq_of_agreement test s reference oracle agree ⟨j.val, j.isLt.trans i.isLt⟩
  rw [AdaptiveProcessTest.transcript, AdaptiveProcessTest.transcript, history]
  exact agree i
termination_by i.val
decreasing_by exact j.isLt

/-- The finite randomized lower bound follows from ordinary testing guarantees
against admissible oracles shared across all seeds. The failure-event estimate
in the counting lemma is derived from the actual adaptive transcript. -/
theorem adaptive_pauli_query_lower_bound {n t : ℕ} {S : Type*} [Fintype S]
    (C : Finset (NonidentityPauli n)) (ε τ δ : ℝ) (hε : 3 * ε ∈ Set.Icc (-1 : ℝ) 1)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hMass : ∑ s, p s = 1)
    (test : AdaptiveProcessTest n t S)
    (hTolerance : ∀ s i history, (test.query s i history).tolerance = τ)
    (hNull : (∑ s, if test.decide s (test.transcript s nullReply) then p s else 0) ≤ δ)
    (hAlternative : ∀ a ∈ C, ∀ oracle : ProcessQuery (Reg n) → ℝ,
      (∀ q : ProcessQuery (Reg n),
        q.accepts (CPTPMap.replacement (pauliPreparation a ε hε)) (oracle q)) →
      (∑ s, if test.decide s (test.transcript s oracle) = false then p s else 0) ≤ δ) :
    (C.card : ℝ) * (1 - 2 * δ) * τ ^ 2 ≤ (t : ℝ) * (3 * ε) ^ 2 := by
  classical
  let queries := fun s (i : Fin t) =>
    test.query s i fun j => test.transcript s nullReply ⟨j.val, j.isLt.trans i.isLt⟩
  let verdict := fun s => test.decide s (test.transcript s nullReply)
  apply randomized_pauli_query_lower_bound C ε τ δ hε p hp hMass queries
    (fun s i => hTolerance s i _) verdict hNull
  intro a ha
  let reply := compatibleReply (pauliPreparation a ε hε)
  refine (Finset.sum_le_sum fun s _ => ?_).trans
    (hAlternative a ha reply (compatible_reply_admissible _))
  by_cases h : verdict s = false ∧ (∀ i, (queries s i).accepts
      (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply (queries s i)))
  · have same : test.transcript s reply = test.transcript s nullReply := by
      funext i
      apply transcript_eq_of_agreement
      intro j
      exact ite_eq_left (h.2 j)
    simp [h, verdict, same]
  · simp only [ite_eq_right h]
    split
    · exact hp s
    · rfl

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
