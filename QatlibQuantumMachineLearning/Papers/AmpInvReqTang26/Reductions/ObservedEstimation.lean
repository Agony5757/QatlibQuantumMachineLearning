/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.AdaptiveForwardPadding
public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.ForwardSubstitution
public import Qatlib.Concepts.Query.LowerBounds.AdversaryBounds.AdvDuality.ObservedPairedExecution

@[expose] public section

/-!
# Amplitude estimation with finite adaptive forward queries

Problem 1.1 and Theorem 1.5 of [TangWright2025] use a strict additive
error criterion on the real estimate. The estimate may depend on the
complete measurement record and the terminal basis outcome. Recording
the histories and routing unused calls to a spare register gives a
fixed word with the original worst-case forward budget and the same
distribution of estimates on inputs obeying that budget.
-/

set_option autoImplicit false

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

open Matrix
open Qatlib.Concepts.AdaptiveQuery.RawProcess
open Qatlib.Concepts.AdversaryBounds.AdvDuality
open Qatlib.Concepts.QueryComplexity.AdaptiveQuery
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Papers.AmpInvReqTang26.AccessModel

section Scores

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Weight each final basis outcome by a real score that can also use the
terminal flag and the recorded intermediate measurements. -/
def observedBornScore (O : Matrix J J ℂ) (P : ObservedCircuit J) (ψ : QState J)
    (score : Bool → List (ℕ × ℕ) → J → ℝ) : ℝ :=
  ((observedTraces O P ψ).map (fun t =>
    ∑ x, score t.accepted t.outcomes x * ‖t.state x‖ ^ 2)).sum

/-- Starting at zero gives zero Born contribution for every scored readout. -/
private theorem observed_born_score_zero (O : Matrix J J ℂ) (hO : O ∈ Matrix.unitaryGroup J ℂ)
    (P : ObservedCircuit J) (hP : observedWellFormed P)
    (score : Bool → List (ℕ × ℕ) → J → ℝ) :
    observedBornScore O P 0 score = 0 := by
  have hTotal : ((observedTraces O P 0).map (fun t => branchMass t.state)).sum = 0 := by
    simpa [branchMass, MeasureProb, BornProb] using observedTraces_mass O hO P hP (0 : QState J)
  have hNonneg : ∀ p ∈ (observedTraces O P 0).map (fun t => branchMass t.state), 0 ≤ p := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    exact Finset.sum_nonneg fun x _ => sq_nonneg _
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
  have htZero : branchMass t.state = 0 :=
    List.all_zero_of_le_zero_le_of_sum_eq_zero hNonneg hTotal
      (List.mem_map.mpr ⟨t, ht, rfl⟩)
  have hSq (x : J) : ‖t.state x‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg ‖t.state y‖)).mp htZero
      x (Finset.mem_univ x)
  simp [hSq]

/-- Truncating at the pathwise query budget preserves every score on the
terminal flag, full measurement history, and final basis outcome. -/
theorem truncate_preserves_born_score_on_support (O : Matrix J J ℂ)
    (hO : O ∈ Matrix.unitaryGroup J ℂ) (P : ObservedCircuit J) (hP : observedWellFormed P)
    (n : ℕ) (ψ : QState J) (score : Bool → List (ℕ × ℕ) → J → ℝ)
    (hcap : ∀ v ∈ observedQueryVisits O P ψ, n ≤ v.1 → v.2 = 0) :
    observedBornScore O (truncateObservedQueries P n) ψ score = observedBornScore O P ψ score := by
  induction P generalizing n ψ score with
  | halt b => rfl
  | step s P ih =>
    cases s with
    | gate U =>
      simpa only [observedBornScore, truncateObservedQueries, observedTraces, List.map_map,
        Function.comp_def] using ih hP.2 n (ApplyGate U ψ) score hcap
    | query =>
      cases n with
      | zero =>
        have hz : ψ = 0 := hcap (0, ψ) List.mem_cons_self (by simp)
        subst ψ
        exact (observed_born_score_zero O hO _ (observedWellFormed_truncate _ hP 0) score).trans
          (observed_born_score_zero O hO _ hP score).symm
      | succ n =>
        have htail : ∀ v ∈ observedQueryVisits O P (ApplyGate O ψ), n ≤ v.1 → v.2 = 0 := by
          intro v hv h
          exact hcap (v.1 + 1, v.2) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
            (Nat.succ_le_succ h)
        simpa only [observedBornScore, truncateObservedQueries, observedTraces, List.map_map,
          Function.comp_def] using ih hP n (ApplyGate O ψ) score htail
  | measure k label next ih =>
    simp only [observedBornScore, truncateObservedQueries, observedTraces, List.map_flatten,
      List.sum_flatten, List.map_map, Function.comp_def, List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro o _
    have hv : ∀ v ∈ observedQueryVisits O (next o)
        (Collapse ψ (Finset.univ.filter (fun j => label j = o))), n ≤ v.1 → v.2 = 0 := by
      intro v hm h
      exact hcap v (List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨o, rfl⟩, hm⟩) h
    exact ih o (hP o) n (Collapse ψ (Finset.univ.filter fun j => label j = o))
      (fun b os x => score b ((k, o.val) :: os) x) hv
  | project M P Q ihP ihQ =>
    simp only [observedBornScore, truncateObservedQueries, observedTraces, List.map_append,
      List.sum_append, List.map_map, Function.comp_def]
    congr 1
    · exact ihP hP.2.1 n (ProjectiveBranch M false ψ)
        (fun b os x => score b ((2, 0) :: os) x) (fun v hv h =>
          hcap v (List.mem_append_left _ hv) h)
    · exact ihQ hP.2.2 n (ProjectiveBranch M true ψ)
        (fun b os x => score b ((2, 1) :: os) x) (fun v hv h =>
          hcap v (List.mem_append_right _ hv) h)

/-- A terminal branch's classical label is determined by the program
syntax, independently of the oracle and initial amplitudes. -/
theorem observed_label_syntax {Y : Type}
    (O : Matrix J J ℂ) (P : ObservedCircuit J) (ψ : QState J)
    (decode : Bool → List (ℕ × ℕ) → Y) :
    (observedTraces O P ψ).map (fun t => decode t.accepted t.outcomes) =
      (observedTraces 1 P 0).map (fun t => decode t.accepted t.outcomes) := by
  rw [← observedPairedTraces_left O 1 P ψ 0, ← observedPairedTraces_right O 1 P ψ 0]
  simp only [List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro t ht
  have h := observedPairedTraces_metadata O 1 P ψ 0 t ht
  rw [h.1, h.2.2.2.2]

end Scores

section HistoryScores

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- The real value attached to a packed history and basis element can be
computed before the oracle is supplied. Unused slots get a default
terminal record. -/
def observedSyntaxReadout (P : ObservedCircuit (I × W))
    (label : Bool → List (ℕ × ℕ) → I × W → ℝ) (h : ℕ) (x : I × W) : ℝ :=
  let tag := (observedTraces 1 P 0).getD h (emptyObservedTrace _)
  label tag.accepted tag.outcomes x

/-- Reading the actual trace's classical label agrees with the fixed syntax readout. -/
theorem observed_syntax_readout_eq (O : Matrix (I × W) (I × W) ℂ)
    (P : ObservedCircuit (I × W)) (ψ : QState (I × W))
    (label : Bool → List (ℕ × ℕ) → I × W → ℝ) (h : ℕ) (x : I × W) :
    observedSyntaxReadout P label h x =
      let tag := (observedTraces O P ψ).getD h (emptyObservedTrace _)
      label tag.accepted tag.outcomes x := by
  let d := emptyObservedTrace (I × W)
  let f := fun t : BranchTrace (I × W) => label t.accepted t.outcomes x
  have he := observed_label_syntax O P ψ (fun b hist => label b hist x)
  have hh := congrArg (fun ls : List ℝ => ls.getD h (f d)) he
  simpa only [f, d, List.getD_map, observedSyntaxReadout] using hh.symm

/-- At a horizon covering the circuit's depth, the original frontier
state at a packed index is the corresponding terminal trace state. -/
private theorem frontier_state_at_history (O : Matrix (I × W) (I × W) ℂ)
    (P : ObservedCircuit (I × W)) (ψ : QState (I × W))
    (n : ℕ) (hn : observedQueryDepth P ≤ n)
    (j : Fin (adaptiveFrontierEnumeration P n).length) :
    (fun x => adaptiveFrontierRun O P n ψ (x, adaptiveFrontierEnumerationEquiv P n j)) =
      ((observedTraces O P ψ).getD j.val (emptyObservedTrace _)).state := by
  have h := adaptiveFrontierEnumeration_final O P n hn ψ
  have hget := congrArg (fun ls : List (QState (I × W)) => ls.getD j.val 0) h
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map] at hget
  have ht := List.getD_map (observedTraces O P ψ) (emptyObservedTrace (I × W))
    BranchTrace.state (n := j.val)
  exact hget.trans ht

/-- Tracing out the spare keeps the exact Born mass of each original
history and basis element at its packed coordinate. -/
theorem packed_terminal_history_born (X : Matrix I I ℂ) (hX : X ∈ Matrix.unitaryGroup I ℂ)
    (P : ObservedCircuit (I × W)) (ψ : QState (I × W)) (n : ℕ) (hn : observedQueryDepth P ≤ n)
    (spare : QState I) (hs : Normalized spare)
    (x : I × W) (h : Fin (observedTreeNodes P + 1)) :
    let v := packSpareFrontier (adaptiveHistorySlots P n) (paddedFrontierState X P n ψ spare)
    (∑ s, ‖v (x.1, x.2, h, s)‖ ^ 2) =
      ‖((observedTraces (preparationQuery X) P ψ).getD h.val (emptyObservedTrace _)).state x‖ ^ 2 := by
  classical
  let L := adaptiveFrontierEnumeration P n
  let e := adaptiveHistorySlots P n
  let v := packSpareFrontier e (paddedFrontierState X P n ψ spare)
  let ts := observedTraces (preparationQuery X) P ψ
  have hl : L.length = ts.length := by
    have h' := congrArg List.length (adaptiveFrontierEnumeration_final (preparationQuery X) P n hn ψ)
    simpa only [L, ts, List.length_map] using h'
  change (∑ s, ‖v (x.1, x.2, h, s)‖ ^ 2) = ‖(ts.getD h.val (emptyObservedTrace _)).state x‖ ^ 2
  by_cases hh : h.val < L.length
  · let j : Fin L.length := ⟨h.val, hh⟩
    let k := adaptiveFrontierEnumerationEquiv P n j
    have hk : e k = h := by
      apply Fin.ext
      simp [adaptiveHistorySlots, e, k, j]
    have hz := congrFun (frontier_state_at_history (preparationQuery X) P ψ n hn j) x
    let p := X ^ (frontierSpareCalls P n k) *ᵥ spare
    have hp : Normalized p := normalized_applyGate (pow_mem hX _) hs
    have hf (s : I) : v (x.1, x.2, h, s) =
        p s * (ts.getD h.val (emptyObservedTrace _)).state x := by
      have he := adaptiveHistoryCoordinateMatrix_apply_image e
        (fun y => paddedFrontierState X P n ψ spare (y.1, y.2, s)) x k
      change v (x.1, x.2, e k, s) = paddedFrontierState X P n ψ spare (x, k, s) at he
      rw [hk] at he
      rw [he, padded_frontier_state_factor]
      rw [show adaptiveFrontierRun (preparationQuery X) P n ψ (x, k) =
        (ts.getD h.val (emptyObservedTrace _)).state x from hz]
    simp only [hf, norm_mul, mul_pow]
    rw [← Finset.sum_mul, hp, one_mul]
  · have hne (k : adaptiveFrontierType P n) : e k ≠ h := by
      intro hk
      have hlt : (e k).val < L.length :=
        ((adaptiveFrontierEnumerationEquiv P n).symm k).isLt
      exact hh ((congrArg Fin.val hk) ▸ hlt)
    have hv (s : I) : v (x.1, x.2, h, s) = 0 :=
      adaptiveHistoryCoordinateMatrix_apply_outside e _ x h hne
    rw [List.getD_eq_default _ _ (by rw [← hl]; exact Nat.le_of_not_lt hh)]
    simp [hv, emptyObservedTrace]

/-- Summing a padded list over any sufficiently large finite index set
gives the original list sum when the default contributes zero. -/
private theorem sum_padded_list {T : Type} (xs : List T) (dflt : T)
    (f : T → ℝ) (N : ℕ) (hN : xs.length ≤ N) (hf : f dflt = 0) :
    (∑ j : Fin N, f (xs.getD j.val dflt)) = (xs.map f).sum := by
  induction N generalizing xs with
  | zero =>
    have hz : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hN)
    simp [hz]
  | succ N ih =>
    cases xs with
    | nil => simp [hf]
    | cons x xs =>
      simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.getD_cons_zero,
        List.getD_cons_succ, List.map_cons, List.sum_cons]
      rw [ih xs (by simpa using hN)]

/-- Keeping history labels and discarding just the spare preserves any
real score on the full set of terminal outcomes. -/
theorem packed_terminal_born_score (X : Matrix I I ℂ) (hX : X ∈ Matrix.unitaryGroup I ℂ)
    (P : ObservedCircuit (I × W)) (ψ : QState (I × W)) (n : ℕ) (hn : observedQueryDepth P ≤ n)
    (spare : QState I) (hs : Normalized spare)
    (score : Bool → List (ℕ × ℕ) → I × W → ℝ) :
    let H := Fin (observedTreeNodes P + 1)
    let v := packSpareFrontier (adaptiveHistorySlots P n) (paddedFrontierState X P n ψ spare)
    (∑ z : I × (W × H × I),
       observedSyntaxReadout P score z.2.2.1.val (z.1, z.2.1) * ‖v z‖ ^ 2) =
      observedBornScore (preparationQuery X) P ψ score := by
  let H := Fin (observedTreeNodes P + 1)
  let v := packSpareFrontier (adaptiveHistorySlots P n) (paddedFrontierState X P n ψ spare)
  let ts := observedTraces (preparationQuery X) P ψ
  let d := emptyObservedTrace (I × W)
  let g (t : BranchTrace (I × W)) := ∑ x, score t.accepted t.outcomes x * ‖t.state x‖ ^ 2
  let e : H × ((I × W) × I) ≃ I × (W × H × I) :=
    { toFun := fun z => (z.2.1.1, z.2.1.2, z.1, z.2.2)
      invFun := fun z => (z.2.2.1, (z.1, z.2.1), z.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hLen : ts.length ≤ observedTreeNodes P + 1 := by
    have hl := congrArg List.length
      (adaptiveFrontierEnumeration_final (preparationQuery X) P n hn ψ)
    simp only [List.length_map, adaptiveFrontierEnumeration_length] at hl
    rw [show ts.length = _ from hl.symm]
    exact (adaptiveFrontier_card_le_nodes P n).trans (Nat.le_succ _)
  change (∑ z : I × (W × H × I),
     observedSyntaxReadout P score z.2.2.1.val (z.1, z.2.1) * ‖v z‖ ^ 2) = _
  calc
    _ = ∑ h : H, ∑ x : I × W, ∑ s : I,
          observedSyntaxReadout P score h.val x * ‖v (x.1, x.2, h, s)‖ ^ 2 := by
        rw [← e.sum_comp, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun h _ => Fintype.sum_prod_type _
    _ = ∑ h : H, g (ts.getD h.val d) := by
        apply Finset.sum_congr rfl
        intro h _
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.mul_sum, packed_terminal_history_born X hX P ψ n hn spare hs x h,
          observed_syntax_readout_eq (preparationQuery X) P ψ score]
    _ = _ := sum_padded_list ts d g _ hLen (by simp [g, d, emptyObservedTrace])

end HistoryScores

section EstimationCompiler

variable {I W : Type} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- Attaching final classical readout values does not change the
amplitudes of a preparation word. -/
private theorem preparation_run_relabel_value {A : Type} [Fintype A] [DecidableEq A]
    (Alg : PreparationAlgorithm I A) (v : I × A → ℝ) (X : Matrix I I ℂ) (n : ℕ) :
    preparationRun { Alg with value := v } X n = preparationRun Alg X n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [preparationRun, ih]

/-- A finite observed forward word can be compiled with the same query
budget and the complete real-label output distribution on every input
satisfying its pathwise query budget. The identity holds for any real
test function of the original decoded estimate. -/
theorem observed_estimation_preparation_readout (P : ObservedCircuit (I × W))
    (hP : observedWellFormed P) (ψ : QState (I × W)) (hψ : Normalized ψ)
    (start : I) (good : I → Bool) (n : ℕ)
    (label : Bool → List (ℕ × ℕ) → I × W → ℝ) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm I (Fin anc)),
      Alg.start = start ∧ Alg.goodData = good ∧
      ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
        (∀ p ∈ observedQueryVisits (preparationQuery X) P ψ, n ≤ p.1 → p.2 = 0) →
        ∀ f : ℝ → ℝ,
          (∑ z, f (Alg.value z) * ‖preparationRun Alg X n z‖ ^ 2) =
            observedBornScore (preparationQuery X) P ψ (fun b hist x => f (label b hist x)) := by
  let T := truncateObservedQueries P n
  let H := Fin (observedTreeNodes T + 1)
  let spare : QState I := Qatlib.Foundations.PureStateMath.Ket start
  have hs : Normalized spare := normalized_ket start
  have ht : observedWellFormed T := observedWellFormed_truncate P hP n
  have hb : observedQueryDepth T ≤ n :=
    (observedQueryDepth_eq_budget T).le.trans (observedQueryBudget_truncate_le P n)
  obtain ⟨C, hC, hCount, hrun⟩ := observed_forward_routed_word T ht n
  let init : QState (I × (W × H × I)) :=
    fun z => if z.2.2.1 = 0 then spare z.2.2.2 * ψ (z.1, z.2.1) else 0
  have hInit : Normalized init := by
    have hi := normalized_relabelState (spareLayout I W H)
      (normalized_tensorState (normalized_tensorState hψ (normalized_ket (0 : H))) hs)
    convert hi using 1
    funext ⟨i, w, h, s⟩
    by_cases h0 : h = 0
    · simp [init, relabelState, spareLayout, TensorState, Qatlib.Foundations.PureStateMath.Ket, h0, mul_comm]
    · simp [init, relabelState, spareLayout, TensorState, Qatlib.Foundations.PureStateMath.Ket, h0]
  let raw := forwardPreparationOfWord C hC init hInit start good
  let value : I × (W × H × I) → ℝ :=
    fun z => observedSyntaxReadout T label z.2.2.1.val (z.1, z.2.1)
  let e := Fintype.equivFin (W × H × I)
  let pack := Equiv.prodCongr (Equiv.refl I) e
  let Alg := reindexPreparationWorkspace e { raw with value := value }
  refine ⟨_, Alg, rfl, rfl, ?_⟩
  intro X hX hcap f
  have hXU : X ∈ Matrix.unitaryGroup I ℂ := Matrix.mem_unitaryGroup_iff'.mpr
    (by simpa only [Matrix.star_eq_conjTranspose] using hX)
  have hO : preparationQuery (A := W) X ∈ Matrix.unitaryGroup (I × W) ℂ :=
    tensorGate_unitary hXU (Submonoid.one_mem _)
  have hRaw : preparationRun raw X n = Run (preparationQuery X) C init :=
    (congrArg (preparationRun raw X) hCount.symm).trans
      (forward_preparation_of_word_run C hC init hInit start good X)
  have hRun : preparationRun Alg X n = relabelState pack (Run (preparationQuery X) C init) := by
    rw [reindex_preparation_workspace_run, preparation_run_relabel_value, hRaw]
  have hVal (z : I × (W × H × I)) : Alg.value (pack z) = value z := by
    change value (pack.symm (pack z)) = value z
    rw [pack.symm_apply_apply]
  have hAmplitude (z : I × (W × H × I)) :
      preparationRun Alg X n (pack z) = Run (preparationQuery X) C init z := by
    rw [hRun, relabelState_apply, pack.symm_apply_apply]
  let score := fun b hist x => f (label b hist x)
  calc
    _ = ∑ z : I × (W × H × I), f (Alg.value (pack z)) * ‖preparationRun Alg X n (pack z)‖ ^ 2 :=
      (pack.sum_comp (fun z => f (Alg.value z) * ‖preparationRun Alg X n z‖ ^ 2)).symm
    _ = ∑ z : I × (W × H × I), observedSyntaxReadout T score z.2.2.1.val (z.1, z.2.1) *
          ‖Run (preparationQuery X) C init z‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hVal, hAmplitude]
      rfl
    _ = observedBornScore (preparationQuery X) T ψ score := by
      rw [hrun X ψ spare]
      exact packed_terminal_born_score X hXU T ψ n hb spare hs score
    _ = _ := truncate_preserves_born_score_on_support (preparationQuery X) hO P hP n ψ score hcap

/-- Preserving the original estimate distribution gives the original
strict additive-error guarantee in the fixed-word contract. -/
theorem observed_estimation_preparation_contract (P : ObservedCircuit (I × W))
    (hP : observedWellFormed P) (ψ : QState (I × W)) (hψ : Normalized ψ)
    (start : I) (good : I → Bool) (n : ℕ) (eps : ℝ)
    (label : Bool → List (ℕ × ℕ) → I × W → ℝ)
    (hEstimate : ∀ X : Matrix I I ℂ, Xᴴ * X = 1 →
      (∀ p ∈ observedQueryVisits (preparationQuery X) P ψ, n ≤ p.1 → p.2 = 0) ∧
      0.99 ≤ observedBornScore (preparationQuery X) P ψ (fun b hist x =>
        if |label b hist x - preparationAmplitude start good X| < eps then 1 else 0)) :
    ∃ (anc : ℕ) (Alg : PreparationAlgorithm I (Fin anc)),
      Alg.start = start ∧ Alg.goodData = good ∧ SolvesEstimation Alg n eps := by
  obtain ⟨anc, Alg, hstart, hgood, hRead⟩ :=
    observed_estimation_preparation_readout P hP ψ hψ start good n label
  refine ⟨anc, Alg, hstart, hgood, ?_⟩
  intro X hX
  obtain ⟨hcap, hMass⟩ := hEstimate X hX
  have h := hRead X hX hcap (fun a =>
    if |a - preparationAmplitude start good X| < eps then 1 else 0)
  rw [hstart, hgood]
  simpa only [ite_mul, one_mul, zero_mul, ← h] using hMass

end EstimationCompiler

/-- **Theorem 1.5** of [TangWright2025] for finite adaptive estimation
with ordinary forward access and a worst-case query budget. -/
theorem theorem1_5_observed_forward_estimation :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧
      ∀ (d anc : ℕ) (eps : ℝ) (n : ℕ) (hd : 0 < d)
        (P : ObservedCircuit (Fin (2 * d) × Fin anc)) (hP : observedWellFormed P)
        (ψ : QState (Fin (2 * d) × Fin anc)) (hψ : Normalized ψ)
        (label : Bool → List (ℕ × ℕ) → Fin (2 * d) × Fin anc → ℝ),
        0 < eps → eps < 0.025 → 8 * C < ((2 * d : ℕ) : ℝ) →
        let start : Fin (2 * d) := ⟨0, by omega⟩
        let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
        (∀ X : Matrix (Fin (2 * d)) (Fin (2 * d)) ℂ, Xᴴ * X = 1 →
          (∀ p ∈ observedQueryVisits (preparationQuery X) P ψ, n ≤ p.1 → p.2 = 0) ∧
          0.99 ≤ observedBornScore (preparationQuery X) P ψ (fun b hist x =>
            if |label b hist x - preparationAmplitude start good X| < eps then 1 else 0)) →
        c * min ((2 * d : ℕ) : ℝ) (1 / eps ^ 2) ≤ (n : ℝ) := by
  obtain ⟨c, C, hc, hC, hFixed⟩ := theorem1_5_forward_estimation
  refine ⟨c, C, hc, hC, ?_⟩
  intro d anc eps n hd P hP ψ hψ label he hsmall hlarge
  dsimp only
  intro hEstimate
  let start : Fin (2 * d) := ⟨0, by omega⟩
  let good : Fin (2 * d) → Bool := fun i => decide (i.val < d)
  obtain ⟨m, Alg, hstart, hgood, hAlg⟩ :=
    observed_estimation_preparation_contract P hP ψ hψ start good n eps label hEstimate
  exact hFixed d m eps n Alg hd he hsmall hlarge hstart hgood hAlg

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
