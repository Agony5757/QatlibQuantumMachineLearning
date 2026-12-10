module

public import QatlibQuantumMachineLearning.Papers.LearningExperiments21.ConventionalPauliLearning
import Mathlib.Tactic.Linarith

/-!
# The conventional sample-count lower bound of Theorem 1

The Appendix D.3 hard states produce two possible magnitudes for the Pauli
label revealed to the learner after its measurements. A decision rule may
use both the entire transcript and that label.
-/

set_option autoImplicit false
set_option warningAsError true

namespace QatlibQuantumMachineLearning.Papers.LearningExperiments21

open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Papers.NoisyLearn26.MainResults (tvDist)
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open scoped BigOperators ComplexOrder

noncomputable section
@[expose] public section

/-- The probability assigned by the transcript law to acceptance of the alternative. -/
def acceptanceProb {X : Type*} [Fintype X] (law : FinDist X) (accept : X → Bool) : ℝ :=
  ∑ x, if accept x then law.prob x else 0

private theorem acceptanceProb_sub_le_tv {X : Type*} [Fintype X] (nul alt : FinDist X)
    (accept : X → Bool) :
    acceptanceProb alt accept - acceptanceProb nul accept ≤ tvDist nul.prob alt.prob := by
  rw [Qatlib.Papers.NoisyLearn26.MainResults.LearningTree.tvDist_comm,
    tvDist_eq_positive_deficit]
  unfold acceptanceProb
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  cases accept x <;> simp

/-- The hard family ranges over all (4^n-1) nonidentity Pauli labels. -/
theorem card_nonidentityPauli (n : ℕ) : Fintype.card (NonidentityPauli n) = 4 ^ n - 1 := by
  classical
  simp

/-- A positive-size register has a nonidentity Pauli word. -/
theorem nonempty_nonidentityPauli {n : ℕ} (hn : 0 < n) :
    Nonempty (NonidentityPauli n) :=
  ⟨⟨fun _ => 1, fun h => by
    have h' := congrFun h (⟨0, hn⟩ : Fin n)
    simp at h'⟩⟩

/-- If both errors are at most `δ` for each revealed Pauli label, the number of
conventional copy measurements is at least
`(1 - 2 * δ) * (2^n + 1) / (9/10)^2`. The policy can choose arbitrary finite
single-copy POVMs adaptively before the label is revealed. -/
theorem conventional_pauli_sample_bound {n t : ℕ} {O : Type*} [Fintype O] (hn : 0 < n)
    (policy : ConventionalPauliPolicy n t O) (accept : NonidentityPauli n → (Fin t → O) → Bool)
    (δ : ℝ) :
    let nul := layerTreeLaw (policy.learningTree (pauliNullState n)
      pauliNullState_pos pauliNullState_trace)
    let alt := fun a : NonidentityPauli n => hiddenSignLaw
      (layerTreeLaw (policy.learningTree (pauliAlternativeState a (9 / 10))
        (pauliAlternativeState_pos a _ (by constructor <;> norm_num)) (pauliAlternativeState_trace a _)))
      (layerTreeLaw (policy.learningTree (pauliAlternativeState a (-9 / 10))
        (pauliAlternativeState_pos a _ (by constructor <;> norm_num)) (pauliAlternativeState_trace a _)))
    (∀ a, acceptanceProb nul (accept a) ≤ δ) →
    (∀ a, 1 - δ ≤ acceptanceProb (alt a) (accept a)) →
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) := by
  let nul := layerTreeLaw (policy.learningTree (pauliNullState n)
    pauliNullState_pos pauliNullState_trace)
  let alt (a : NonidentityPauli n) := hiddenSignLaw
    (layerTreeLaw (policy.learningTree (pauliAlternativeState a (9 / 10))
      (pauliAlternativeState_pos a _ (by constructor <;> norm_num)) (pauliAlternativeState_trace a _)))
    (layerTreeLaw (policy.learningTree (pauliAlternativeState a (-9 / 10))
      (pauliAlternativeState_pos a _ (by constructor <;> norm_num)) (pauliAlternativeState_trace a _)))
  dsimp only
  intro hnull halt
  change (∀ a, acceptanceProb nul (accept a) ≤ δ) at hnull
  change (∀ a, 1 - δ ≤ acceptanceProb (alt a) (accept a)) at halt
  have := nonempty_nonidentityPauli hn
  have hupper := conventional_pauli_average_tv_le policy
  dsimp only at hupper
  have hcard : 0 < (Fintype.card (NonidentityPauli n) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (NonidentityPauli n))
  have hpoint (a : NonidentityPauli n) : 1 - 2 * δ ≤ tvDist nul.prob (alt a).prob := by
    calc
      _ ≤ acceptanceProb (alt a) (accept a) - acceptanceProb nul (accept a) :=
        by linarith [halt a, hnull a]
      _ ≤ _ := acceptanceProb_sub_le_tv nul (alt a) (accept a)
  have hlow : 1 - 2 * δ ≤ (∑ a, tvDist nul.prob (alt a).prob) /
      Fintype.card (NonidentityPauli n) := (le_div_iff₀ hcard).mpr (calc
    (1 - 2 * δ) * Fintype.card (NonidentityPauli n) =
        ∑ _ : NonidentityPauli n, (1 - 2 * δ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
    _ ≤ _ := Finset.sum_le_sum (fun a _ => hpoint a))
  change (∑ a, tvDist nul.prob (alt a).prob) / Fintype.card (NonidentityPauli n) ≤ _ at hupper
  have h := hlow.trans hupper
  have hfour : 1 ≤ 4 ^ n := one_le_pow₀ (by decide : 1 ≤ (4 : ℕ))
  have htwo : 1 < (2 : ℝ) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  have hcard_eq : (Fintype.card (NonidentityPauli n) : ℝ) =
      ((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1) := by
    rw [card_nonidentityPauli, Nat.cast_sub hfour]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_right_comm]
    ring
  rw [hcard_eq] at h
  have he : ((9 / 10 : ℝ) ^ 2 * ((2 : ℝ) ^ n - 1)) /
      (((2 : ℝ) ^ n - 1) * ((2 : ℝ) ^ n + 1)) = (9 / 10 : ℝ) ^ 2 / ((2 : ℝ) ^ n + 1) := by
    field_simp [ne_of_gt (sub_pos.mpr htwo), ne_of_gt (by positivity : (0 : ℝ) < 2 ^ n + 1)]
  rw [he, ← mul_div_assoc] at h
  have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n + 1)).mp h
  exact (div_le_iff₀ (by norm_num : 0 < (9 / 10 : ℝ) ^ 2)).mpr h1

/-- Inclusion of accepted transcripts increases their total probability. -/
theorem acceptanceProb_mono {X : Type*} [Fintype X] (law : FinDist X)
    (p q : X → Bool) (h : ∀ x, p x = true → q x = true) :
    acceptanceProb law p ≤ acceptanceProb law q := by
  unfold acceptanceProb
  apply Finset.sum_le_sum
  intro x _
  cases hpx : p x
  · cases q x <;> simp [law.nonneg]
  · simp [h x hpx]

private theorem acceptanceProb_compl {X : Type*} [Fintype X] (law : FinDist X)
    (p : X → Bool) :
    acceptanceProb law p + acceptanceProb law (fun x => !p x) = 1 := by
  unfold acceptanceProb
  rw [← Finset.sum_add_distrib, ← law.sum_one]
  apply Finset.sum_congr rfl
  intro x _
  cases h : p x <;> simp [h]

private theorem acceptanceProb_hiddenSign {X : Type*} [Fintype X] (plus minus : FinDist X)
    (accept : X → Bool) :
    acceptanceProb (hiddenSignLaw plus minus) accept =
      (acceptanceProb plus accept + acceptanceProb minus accept) / 2 := by
  unfold acceptanceProb
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  cases accept x <;> simp [hiddenSignLaw]

/-- The only states used by the conventional Pauli lower bound: the maximally
mixed state and the two signed tilts of each nonidentity Pauli. -/
inductive IsPauliLearningHardState {n : ℕ} : Matrix (Reg n) (Reg n) ℂ → Prop
  | null : IsPauliLearningHardState (pauliNullState n)
  | alternative (a : NonidentityPauli n) (s : ℝ) (hs : |s| = 9 / 10) :
      IsPauliLearningHardState (pauliAlternativeState a s)

/-- Accuracy at most one quarter on the finite hard family suffices for the lower bound. -/
theorem conventional_pauli_hard_states_estimation_bound_quarter {n t : ℕ} {O : Type*} [Fintype O] (hn : 0 < n)
    (policy : ConventionalPauliPolicy n t O)
    (estimate : NonidentityPauli n → (Fin t → O) → ℝ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      IsPauliLearningHardState ρ → ∀ a : NonidentityPauli n,
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 <
          abs (estimate a leaf - abs (Matrix.trace (pauliWord a.val * ρ)).re))) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) := by
  classical
  let accept (a : NonidentityPauli n) (leaf : Fin t → O) := decide ((1 : ℝ) / 2 ≤ estimate a leaf)
  apply conventional_pauli_sample_bound hn policy accept δ
  · intro a
    have he := herror (pauliNullState n) pauliNullState_pos pauliNullState_trace .null a
    simp only [pauliNull_expectation a, abs_zero, sub_zero] at he
    refine (acceptanceProb_mono _ _ _ ?_).trans he
    intro leaf hleaf
    have hestimate : (1 : ℝ) / 2 ≤ estimate a leaf := of_decide_eq_true hleaf
    exact decide_eq_true ((by linarith : (1 : ℝ) / 4 < estimate a leaf).trans_le (le_abs_self _))
  · intro a
    have halt (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (habs : |s| = 9 / 10) :
        1 - δ ≤ acceptanceProb (layerTreeLaw (policy.learningTree (pauliAlternativeState a s)
          (pauliAlternativeState_pos a s hs) (pauliAlternativeState_trace a s))) (accept a) := by
      let law := layerTreeLaw (policy.learningTree (pauliAlternativeState a s)
        (pauliAlternativeState_pos a s hs) (pauliAlternativeState_trace a s))
      have he := herror (pauliAlternativeState a s) (pauliAlternativeState_pos a s hs)
        (pauliAlternativeState_trace a s) (.alternative a s habs) a
      rw [pauliAlternative_expectation a s, habs] at he
      have hmono : acceptanceProb law (fun leaf => !(accept a leaf)) ≤ δ := by
        refine (acceptanceProb_mono law _ _ ?_).trans he
        intro leaf hleaf
        have hestimate : estimate a leaf < (1 : ℝ) / 2 := by
          apply lt_of_not_ge
          intro h
          have ht : accept a leaf = true := decide_eq_true h
          simp [ht] at hleaf
        exact decide_eq_true ((by linarith : (1 : ℝ) / 4 < -(estimate a leaf - 9 / 10)).trans_le
          (neg_le_abs _))
      linarith [acceptanceProb_compl law (accept a)]
    have hplus := halt (9 / 10) (by constructor <;> norm_num) (by norm_num)
    have hminus := halt (-9 / 10) (by constructor <;> norm_num) (by norm_num)
    rw [acceptanceProb_hiddenSign]
    linarith

/-- It suffices to estimate the absolute expectations on the finite hard family. -/
theorem conventional_pauli_hard_states_estimation_bound {n t : ℕ} {O : Type*} [Fintype O] (hn : 0 < n)
    (policy : ConventionalPauliPolicy n t O)
    (estimate : NonidentityPauli n → (Fin t → O) → ℝ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1),
      IsPauliLearningHardState ρ → ∀ a : NonidentityPauli n,
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 ≤
          abs (estimate a leaf - abs (Matrix.trace (pauliWord a.val * ρ)).re))) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) :=
  conventional_pauli_hard_states_estimation_bound_quarter hn policy estimate δ
    (fun ρ hρ htr hhard a =>
      (acceptanceProb_mono _ _ _ fun _ h => decide_eq_true (of_decide_eq_true h).le).trans
        (herror ρ hρ htr hhard a))

/-- Estimating the absolute Pauli expectation to error less than one quarter
for every state and every postselected Pauli label requires exponentially many
single-copy measurements. -/
theorem conventional_pauli_estimation_bound {n t : ℕ} {O : Type*} [Fintype O] (hn : 0 < n)
    (policy : ConventionalPauliPolicy n t O)
    (estimate : NonidentityPauli n → (Fin t → O) → ℝ) (δ : ℝ)
    (herror : ∀ (ρ : Matrix (Reg n) (Reg n) ℂ) (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
      (a : NonidentityPauli n),
      acceptanceProb (layerTreeLaw (policy.learningTree ρ hρ htr))
        (fun leaf => decide ((1 : ℝ) / 4 ≤
          abs (estimate a leaf - abs (Matrix.trace (pauliWord a.val * ρ)).re))) ≤ δ) :
    (1 - 2 * δ) * ((2 : ℝ) ^ n + 1) / (9 / 10 : ℝ) ^ 2 ≤ (t : ℝ) :=
  conventional_pauli_hard_states_estimation_bound hn policy estimate δ
    (fun ρ hρ htr _ a => herror ρ hρ htr a)

end
end
end QatlibQuantumMachineLearning.Papers.LearningExperiments21
