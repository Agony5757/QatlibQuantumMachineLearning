module

public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotConfidence
public import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotFraction
public import Qatlib.Concepts.Coding.Stabilizers.PauliClifford.PauliBasis
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Two-stage pilot-and-completion sampling distribution, capped budgets,
calibrated guarantees, and general `n`-qubit Pauli counterexamples for
Section 5.3 of Gonçalves et al. (arXiv:2512.20588v1). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.KernelAccuracy

open Qatlib.Foundations.PureStateMath (Reg PauliX PauliZ permMatrix)
open Qatlib.Concepts.GateVocabulary.GateVocab (pauliBool pauliYBool)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)

/-- Effective total sample size in the two-stage pilot-and-completion procedure:
retaining the `m` pilot axes keeps the total at least `m`, and finite-population
sampling without replacement cannot exceed the population size `d`. -/
def effectiveTotalBudget (d m rawBudget : ℕ) : ℕ :=
  min d (max m rawBudget)

/-- Conditional probability that the final union of a retained `pilot` and a
uniform without-replacement completion from `axes \ pilot` up to `total` axes
contains an axis satisfying `good`. -/
noncomputable def stageTwoHitProb {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (pilot : Finset J) (total : ℕ) : ℝ :=
  if ∃ j ∈ pilot, good j then 1
  else axisHitProbability (axes \ pilot) good (total - pilot.card)

/-- Exact hit probability of the two-stage sampling procedure: first draw a
uniform size-`m` pilot without replacement from `axes`, then complete uniformly
without replacement from `axes \ pilot` to size `effectiveTotalBudget axes.card m (budget pilot)`. -/
noncomputable def twoStageHitProbability {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (m : ℕ) (budget : Finset J → ℕ) : ℝ :=
  (∑ pilot ∈ axes.powersetCard m,
    stageTwoHitProb axes good pilot (effectiveTotalBudget axes.card m (budget pilot))) /
    (axes.powersetCard m).card

/-- Exact upper-tail distribution `P(R̂_min(T) ≥ η)` of the final two-stage
sampled maximum score. -/
noncomputable def twoStageScoreTailProb {J : Type*} [DecidableEq J]
    (axes : Finset J) (score : J → ℝ) (m : ℕ) (budget : Finset J → ℕ) (η : ℝ) : ℝ :=
  twoStageHitProbability axes (fun j => η ≤ score j) m budget

private theorem effectiveTotalBudget_ge {d m b : ℕ} (hm : m ≤ d) :
    m ≤ effectiveTotalBudget d m b :=
  le_min hm (le_max_left m b)

private theorem effectiveTotalBudget_le {d m b : ℕ} :
    effectiveTotalBudget d m b ≤ d :=
  min_le_left d (max m b)

private theorem effectiveTotalBudget_mono {d m b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    effectiveTotalBudget d m b₁ ≤ effectiveTotalBudget d m b₂ :=
  min_le_min_left d (max_le_max_left m hb)

private theorem effectiveTotalBudget_eq_of_bounds {d m t : ℕ} (hmt : m ≤ t) (htd : t ≤ d) :
    effectiveTotalBudget d m t = t := by
  simp [effectiveTotalBudget, max_eq_right hmt, min_eq_right htd]

/-- The `rank`-th ascending order statistic (`0`-indexed) of `score` on a finite
pilot set `pilot` (returning `0` when `pilot.card ≤ rank`). For example,
`rank = (3 * (pilot.card - 1)) / 4` selects an empirical 75th percentile of the
pilot scores. -/
noncomputable def pilotOrderStatistic {J : Type*} (pilot : Finset J) (score : J → ℝ)
    (rank : ℕ) : ℝ := by
  classical
  let sorted := pilot.toList.mergeSort (fun a b => decide (score a ≤ score b))
  exact if h : rank < sorted.length then score (sorted[rank]'h) else 0

/-- Every valid order statistic (`rank < pilot.card`) of `score` on `pilot`
equals `score j` for some `j ∈ pilot`; in particular, whenever all pilot axes
share score `v`, every valid order statistic (including the 75th percentile)
equals `v`. -/
theorem pilot_order_statistic_eq_of_const {J : Type*} (pilot : Finset J)
    (score : J → ℝ) (rank : ℕ) (hrank : rank < pilot.card) {v : ℝ}
    (hConst : ∀ j ∈ pilot, score j = v) :
    pilotOrderStatistic pilot score rank = v := by
  classical
  unfold pilotOrderStatistic
  let sorted := pilot.toList.mergeSort (fun a b => decide (score a ≤ score b))
  have hLen : sorted.length = pilot.card := by
    change (pilot.toList.mergeSort _).length = pilot.card
    rw [List.length_mergeSort, Finset.length_toList]
  have hlt : rank < sorted.length := hLen ▸ hrank
  rw [dite_eq_left hlt]
  have hMemSorted : sorted[rank]'hlt ∈ sorted := List.getElem_mem hlt
  have hMemList : sorted[rank]'hlt ∈ pilot.toList :=
    (List.Perm.mem_iff (List.mergeSort_perm _ _)).mp hMemSorted
  exact hConst _ (Finset.mem_toList.mp hMemList)

/-- The tail function `twoStageScoreTailProb` equals the exact two-stage average
indicator of the event `η ≤ sampledAxisScore (pilot ∪ extra) _ score` whenever
`0 < m` (non-vacuous on the source domain `1 ≤ m ≤ axes.card`). -/
theorem two_stage_score_tail_eq_final_event {J : Type*} [DecidableEq J]
    (axes : Finset J) (score : J → ℝ) (m : ℕ) (hm0 : 0 < m)
    (budget : Finset J → ℕ) (η : ℝ) :
    twoStageScoreTailProb axes score m budget η =
      (∑ pilot ∈ axes.powersetCard m,
        let extraSize := effectiveTotalBudget axes.card m (budget pilot) - m
        let completions := (axes \ pilot).powersetCard extraSize
        ((completions.filter fun extra =>
          ∃ hNe : (pilot ∪ extra).Nonempty,
            η ≤ sampledAxisScore (pilot ∪ extra) hNe score).card : ℝ) /
          completions.card) /
        (axes.powersetCard m).card := by
  classical
  unfold twoStageScoreTailProb twoStageHitProbability
  congr 1
  apply Finset.sum_congr rfl
  intro pilot hPilot
  dsimp only
  obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp hPilot
  have hPilotNe : pilot.Nonempty := Finset.card_pos.mp (hCard ▸ hm0)
  have hSdiffCard : (axes \ pilot).card = axes.card - m := by
    rw [Finset.card_sdiff_of_subset hSub, hCard]
  have hExtraLe : effectiveTotalBudget axes.card m (budget pilot) - m ≤ (axes \ pilot).card := by
    rw [hSdiffCard]
    exact Nat.sub_le_sub_right effectiveTotalBudget_le m
  have hCompPos : 0 < (((axes \ pilot).powersetCard
      (effectiveTotalBudget axes.card m (budget pilot) - m)).card : ℝ) := by
    rw [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_pos hExtraLe
  unfold stageTwoHitProb
  rw [hCard]
  split_ifs with hHit
  · have hAll : ((axes \ pilot).powersetCard
        (effectiveTotalBudget axes.card m (budget pilot) - m)).filter
        (fun extra => ∃ hNe : (pilot ∪ extra).Nonempty,
          η ≤ sampledAxisScore (pilot ∪ extra) hNe score) =
        (axes \ pilot).powersetCard (effectiveTotalBudget axes.card m (budget pilot) - m) := by
      ext extra
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro _
      have hNe : (pilot ∪ extra).Nonempty := hPilotNe.mono Finset.subset_union_left
      exact ⟨hNe, pilot_target_le_final_score Finset.subset_union_left hNe score η hHit⟩
    rw [hAll, div_self hCompPos.ne']
  · unfold axisHitProbability
    have hFilt :
        ((axes \ pilot).powersetCard
            (effectiveTotalBudget axes.card m (budget pilot) - m)).filter
            (fun extra => ∃ j ∈ extra, η ≤ score j) =
          ((axes \ pilot).powersetCard
            (effectiveTotalBudget axes.card m (budget pilot) - m)).filter
            (fun extra => ∃ hNe : (pilot ∪ extra).Nonempty,
              η ≤ sampledAxisScore (pilot ∪ extra) hNe score) := by
      ext extra
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hNe : (pilot ∪ extra).Nonempty := hPilotNe.mono Finset.subset_union_left
      constructor
      · rintro ⟨j, hj, hScore⟩
        exact ⟨hNe, (le_sampled_axis_score_iff (pilot ∪ extra) hNe score η).2
          ⟨j, Finset.mem_union_right pilot hj, hScore⟩⟩
      · rintro ⟨hNe', hLe⟩
        obtain ⟨j, hj, hScore⟩ := (le_sampled_axis_score_iff (pilot ∪ extra) hNe' score η).1 hLe
        rcases Finset.mem_union.mp hj with hjP | hjE
        · exact (hHit ⟨j, hjP, hScore⟩).elim
        · exact ⟨j, hjE, hScore⟩
    rw [hFilt]

private theorem descFactorial_pred_mul (d k : ℕ) (hk : k ≤ d + 1) :
    d.descFactorial k * (d + 1) = (d + 1).descFactorial k * (d + 1 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkd : k ≤ d + 1 := Nat.le_of_succ_le hk
    simp only [Nat.descFactorial_succ]
    have hih := ih hkd
    have hsub1 : d + 1 - (k + 1) = d - k := by omega
    rw [hsub1]
    calc
      (d - k) * d.descFactorial k * (d + 1)
          = (d - k) * (d.descFactorial k * (d + 1)) := by ring
      _ = (d - k) * ((d + 1).descFactorial k * (d + 1 - k)) := by rw [hih]
      _ = (d + 1 - k) * (d + 1).descFactorial k * (d - k) := by ring

private theorem choose_pred_mul_eq {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    (d - 1).choose k * d = d.choose k * (d - k) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [Nat.succ_sub_one]
  have hstep := descFactorial_pred_mul d' k hk
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hstep
  have hfp : 0 < k.factorial := Nat.factorial_pos k
  have hmul : k.factorial * (d'.choose k * (d' + 1)) =
      k.factorial * ((d' + 1).choose k * (d' + 1 - k)) := by
    calc
      k.factorial * (d'.choose k * (d' + 1))
          = k.factorial * d'.choose k * (d' + 1) := by ring
      _ = k.factorial * (d' + 1).choose k * (d' + 1 - k) := hstep
      _ = k.factorial * ((d' + 1).choose k * (d' + 1 - k)) := by ring
  exact Nat.eq_of_mul_eq_mul_left hfp hmul

private theorem choose_ratio_step {b d e : ℕ} (hbd : b ≤ d) (hed : e + 1 ≤ d) :
    ((b.choose (e + 1) : ℕ) : ℝ) / (d.choose (e + 1) : ℕ) ≤
      ((b.choose e : ℕ) : ℝ) / (d.choose e : ℕ) := by
  have hd0 : 0 < (d.choose e : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_of_succ_le hed)
  have hd1 : 0 < (d.choose (e + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hed
  rw [div_le_div_iff₀ hd1 hd0]
  have hf : 0 < ((e + 1).factorial * e.factorial : ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hf
  have h1 : ((e + 1).factorial * e.factorial : ℝ) * ((b.choose (e + 1) : ℝ) * (d.choose e : ℝ)) =
      (b.descFactorial (e + 1) : ℝ) * (d.descFactorial e : ℝ) := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  have h2 : ((e + 1).factorial * e.factorial : ℝ) * ((b.choose e : ℝ) * (d.choose (e + 1) : ℝ)) =
      (b.descFactorial e : ℝ) * (d.descFactorial (e + 1) : ℝ) := by
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  rw [h1, h2]
  simp only [Nat.descFactorial_succ, Nat.cast_mul]
  have hsub : ((b - e : ℕ) : ℝ) ≤ ((d - e : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hbd e
  have hprod : 0 ≤ (b.descFactorial e : ℝ) * (d.descFactorial e : ℝ) := by positivity
  calc
    ((b - e : ℕ) : ℝ) * (b.descFactorial e : ℝ) * (d.descFactorial e : ℝ)
        = ((b - e : ℕ) : ℝ) * ((b.descFactorial e : ℝ) * (d.descFactorial e : ℝ)) := by ring
    _ ≤ ((d - e : ℕ) : ℝ) * ((b.descFactorial e : ℝ) * (d.descFactorial e : ℝ)) :=
      mul_le_mul_of_nonneg_right hsub hprod
    _ = (b.descFactorial e : ℝ) * (((d - e : ℕ) : ℝ) * (d.descFactorial e : ℝ)) := by ring

private theorem choose_ratio_antitone {b d e₁ e₂ : ℕ} (hbd : b ≤ d) (he : e₁ ≤ e₂) (he₂ : e₂ ≤ d) :
    ((b.choose e₂ : ℕ) : ℝ) / (d.choose e₂ : ℕ) ≤
      ((b.choose e₁ : ℕ) : ℝ) / (d.choose e₁ : ℕ) := by
  induction e₂ with
  | zero =>
    have h0 : e₁ = 0 := Nat.eq_zero_of_le_zero he
    subst h0
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le he with rfl | hlt
    · exact le_rfl
    · exact (choose_ratio_step hbd he₂).trans
        (ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le he₂))

/-- Exact conditional miss formula for the two-stage procedure: only pilots
drawn entirely from the below-threshold axes contribute a nonzero miss
probability in the completion stage. -/
theorem two_stage_miss_probability_eq {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (m : ℕ) (hm : m ≤ axes.card) (budget : Finset J → ℕ) :
    let bad := axes.filter (fun j => ¬ good j)
    1 - twoStageHitProbability axes good m budget =
      (∑ pilot ∈ bad.powersetCard m,
        (((bad.card - m).choose (effectiveTotalBudget axes.card m (budget pilot) - m) : ℕ) : ℝ) /
          ((axes.card - m).choose (effectiveTotalBudget axes.card m (budget pilot) - m) : ℕ)) /
      (axes.card.choose m : ℕ) := by
  classical
  dsimp only
  let pool := axes.powersetCard m
  let bad := axes.filter (fun j => ¬ good j)
  have hPoolCard : pool.card = axes.card.choose m := Finset.card_powersetCard m axes
  have hPoolPos : 0 < (pool.card : ℝ) := by
    rw [hPoolCard]
    exact_mod_cast Nat.choose_pos hm
  have hSubOne :
      1 - twoStageHitProbability axes good m budget =
        (∑ pilot ∈ pool,
          (1 - stageTwoHitProb axes good pilot
            (effectiveTotalBudget axes.card m (budget pilot)))) / pool.card := by
    unfold twoStageHitProbability
    change 1 - (∑ pilot ∈ pool, _) / (pool.card : ℝ) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self hPoolPos.ne']
  rw [hSubOne, hPoolCard]
  congr 1
  have hMissSet : pool.filter (fun pilot => ¬ ∃ j ∈ pilot, good j) = bad.powersetCard m := by
    ext pilot
    simp only [pool, bad, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hSub, hCard⟩, hNo⟩
      exact ⟨fun j hj => Finset.mem_filter.mpr ⟨hSub hj, fun hg => hNo ⟨j, hj, hg⟩⟩, hCard⟩
    · rintro ⟨hSub, hCard⟩
      exact ⟨⟨fun j hj => (Finset.mem_filter.mp (hSub hj)).1, hCard⟩,
        fun ⟨j, hj, hg⟩ => (Finset.mem_filter.mp (hSub hj)).2 hg⟩
  have hZeroHit :
      ∑ pilot ∈ pool,
          (1 - stageTwoHitProb axes good pilot
            (effectiveTotalBudget axes.card m (budget pilot))) =
        ∑ pilot ∈ bad.powersetCard m,
          (1 - stageTwoHitProb axes good pilot
            (effectiveTotalBudget axes.card m (budget pilot))) := by
    rw [← hMissSet, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro pilot _
    by_cases hHit : ∃ j ∈ pilot, good j
    · simp [stageTwoHitProb, hHit]
    · simp [hHit]
  rw [hZeroHit]
  apply Finset.sum_congr rfl
  intro pilot hPilot
  obtain ⟨hSubBad, hCard⟩ := Finset.mem_powersetCard.mp hPilot
  have hSubAxes : pilot ⊆ axes := hSubBad.trans (Finset.filter_subset _ _)
  have hNoGood : ¬ ∃ j ∈ pilot, good j := by
    rintro ⟨j, hj, hg⟩
    exact (Finset.mem_filter.mp (hSubBad hj)).2 hg
  have hSdiffCard : (axes \ pilot).card = axes.card - m := by
    rw [Finset.card_sdiff_of_subset hSubAxes, hCard]
  have hBadSdiff : (axes \ pilot).filter (fun j => ¬ good j) = bad \ pilot := by
    ext j
    simp only [bad, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hBadCard : ((axes \ pilot).filter (fun j => ¬ good j)).card = bad.card - m := by
    rw [hBadSdiff, Finset.card_sdiff_of_subset hSubBad, hCard]
  have hExtraLe : effectiveTotalBudget axes.card m (budget pilot) - m ≤ (axes \ pilot).card := by
    rw [hSdiffCard]
    exact Nat.sub_le_sub_right effectiveTotalBudget_le m
  simp only [stageTwoHitProb, hNoGood, ite_false, hCard]
  rw [axis_hit_probability_eq (axes \ pilot) good _ hExtraLe, hBadCard, hSdiffCard]
  ring

/-- When the budget is constant at `t` (`m ≤ t ≤ axes.card`), two-stage uniform
sampling without replacement has the exact same hit probability as single-stage
uniform sampling of size `t`. -/
theorem two_stage_constant_budget_eq {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    {m t : ℕ} (hmt : m ≤ t) (ht : t ≤ axes.card) :
    twoStageHitProbability axes good m (fun _ => t) = axisHitProbability axes good t := by
  have hm : m ≤ axes.card := hmt.trans ht
  have hmiss := two_stage_miss_probability_eq axes good m hm (fun _ => t)
  dsimp only at hmiss
  let bad := axes.filter (fun j => ¬ good j)
  have heff : effectiveTotalBudget axes.card m t = t := effectiveTotalBudget_eq_of_bounds hmt ht
  simp only [heff, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul] at hmiss
  have htm : 0 < (t.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hmt
  have hden1 : 0 < ((axes.card - m).choose (t - m) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right ht m)
  have hden2 : 0 < (axes.card.choose m : ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hden3 : 0 < (axes.card.choose t : ℝ) := by exact_mod_cast Nat.choose_pos ht
  have hbadMul :
      ((bad.card.choose t : ℕ) : ℝ) * (t.choose m : ℝ) =
        ((bad.card.choose m : ℕ) : ℝ) * ((bad.card - m).choose (t - m) : ℕ) := by
    exact_mod_cast Nat.choose_mul (n := bad.card) (k := t) (s := m) hmt
  have haxMul :
      ((axes.card.choose t : ℕ) : ℝ) * (t.choose m : ℝ) =
        ((axes.card.choose m : ℕ) : ℝ) * ((axes.card - m).choose (t - m) : ℕ) := by
    exact_mod_cast Nat.choose_mul (n := axes.card) (k := t) (s := m) hmt
  have hratio :
      ((bad.card.choose m : ℕ) : ℝ) *
          (((bad.card - m).choose (t - m) : ℕ) : ℝ) / ((axes.card - m).choose (t - m) : ℕ) /
          (axes.card.choose m : ℕ) =
        ((bad.card.choose t : ℕ) : ℝ) / (axes.card.choose t : ℕ) := by
    rw [div_div, div_eq_div_iff (by positivity) hden3.ne']
    apply mul_right_cancel₀ htm.ne'
    calc
      ((bad.card.choose m : ℕ) : ℝ) * ((bad.card - m).choose (t - m) : ℕ) *
            (axes.card.choose t : ℕ) * (t.choose m : ℝ)
          = ((bad.card.choose m : ℕ) : ℝ) * ((bad.card - m).choose (t - m) : ℕ) *
              ((axes.card.choose t : ℕ) * (t.choose m : ℝ)) := by ring
      _ = ((bad.card.choose t : ℕ) : ℝ) * (t.choose m : ℝ) *
            (((axes.card.choose m : ℕ) : ℝ) * ((axes.card - m).choose (t - m) : ℕ)) := by
            rw [hbadMul, haxMul]
      _ = ((bad.card.choose t : ℕ) : ℝ) *
            (((axes.card - m).choose (t - m) : ℕ) * (axes.card.choose m : ℕ)) *
            (t.choose m : ℝ) := by ring
  have hmiss2 :
      1 - twoStageHitProbability axes good m (fun _ => t) =
        ((bad.card.choose t : ℕ) : ℝ) / (axes.card.choose t : ℕ) := by
    calc
      1 - twoStageHitProbability axes good m (fun _ => t)
          = ((bad.card.choose m : ℕ) : ℝ) *
              (((bad.card - m).choose (t - m) : ℕ) : ℝ) / ((axes.card - m).choose (t - m) : ℕ) /
              (axes.card.choose m : ℕ) := by
            rw [hmiss]
            ring
      _ = ((bad.card.choose t : ℕ) : ℝ) / (axes.card.choose t : ℕ) := hratio
  rw [axis_hit_probability_eq axes good t ht]
  linarith

/-- Increasing the completion budget pointwise on every pilot cannot decrease
the two-stage hit probability. -/
theorem two_stage_hit_mono_budget {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (m : ℕ) (hm : m ≤ axes.card) {budget₁ budget₂ : Finset J → ℕ}
    (hle : ∀ pilot ∈ axes.powersetCard m, budget₁ pilot ≤ budget₂ pilot) :
    twoStageHitProbability axes good m budget₁ ≤ twoStageHitProbability axes good m budget₂ := by
  have h1 := two_stage_miss_probability_eq axes good m hm budget₁
  have h2 := two_stage_miss_probability_eq axes good m hm budget₂
  dsimp only at h1 h2
  let bad := axes.filter (fun j => ¬ good j)
  have hBadLe : bad.card ≤ axes.card := Finset.card_filter_le _ _
  have hsum :
      ∑ pilot ∈ bad.powersetCard m,
          (((bad.card - m).choose (effectiveTotalBudget axes.card m (budget₂ pilot) - m) : ℕ) : ℝ) /
            ((axes.card - m).choose (effectiveTotalBudget axes.card m (budget₂ pilot) - m) : ℕ) ≤
        ∑ pilot ∈ bad.powersetCard m,
          (((bad.card - m).choose (effectiveTotalBudget axes.card m (budget₁ pilot) - m) : ℕ) : ℝ) /
            ((axes.card - m).choose (effectiveTotalBudget axes.card m (budget₁ pilot) - m) : ℕ) := by
    apply Finset.sum_le_sum
    intro pilot hPilot
    have hInPool : pilot ∈ axes.powersetCard m :=
      Finset.powersetCard_mono (Finset.filter_subset _ _) hPilot
    exact choose_ratio_antitone
      (Nat.sub_le_sub_right hBadLe m)
      (Nat.sub_le_sub_right (effectiveTotalBudget_mono (hle pilot hInPool)) m)
      (Nat.sub_le_sub_right effectiveTotalBudget_le m)
  have hmissLe :
      1 - twoStageHitProbability axes good m budget₂ ≤
        1 - twoStageHitProbability axes good m budget₁ := by
    rw [h1, h2]
    exact div_le_div_of_nonneg_right hsum (by positivity)
  linarith

/-- Any two-stage rule whose budget is capped at `cap` (`m ≤ cap ≤ axes.card`)
has hit probability at most the single-stage hit probability at size `cap`. -/
theorem two_stage_capped_hit_le {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    {m cap : ℕ} (hmc : m ≤ cap) (hcap : cap ≤ axes.card)
    (budget : Finset J → ℕ)
    (hbound : ∀ pilot ∈ axes.powersetCard m, budget pilot ≤ cap) :
    twoStageHitProbability axes good m budget ≤ axisHitProbability axes good cap := by
  calc
    twoStageHitProbability axes good m budget
        ≤ twoStageHitProbability axes good m (fun _ => cap) :=
          two_stage_hit_mono_budget axes good m (hmc.trans hcap) hbound
    _ = axisHitProbability axes good cap :=
          two_stage_constant_budget_eq axes good hmc hcap

/-- Any two-stage rule capped at `cap` has miss probability at least the
exact hypergeometric miss fraction at size `cap`, which is strictly positive
whenever at least `cap` below-threshold axes exist. -/
theorem two_stage_capped_miss_ge {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    {m cap : ℕ} (hmc : m ≤ cap) (hcap : cap ≤ axes.card)
    (budget : Finset J → ℕ)
    (hbound : ∀ pilot ∈ axes.powersetCard m, budget pilot ≤ cap) :
    (((axes.filter (fun j => ¬ good j)).card.choose cap : ℕ) : ℝ) /
        (axes.card.choose cap : ℕ) ≤
      1 - twoStageHitProbability axes good m budget := by
  have hle := two_stage_capped_hit_le axes good hmc hcap budget hbound
  rw [axis_hit_probability_eq axes good cap hcap] at hle
  linarith

/-- When a single axis satisfies `good` and the budget is capped at a fraction
`c` of the population (`cap ≤ c * axes.card`), any two-stage pilot rule misses
that axis with probability at least `1 - c`. -/
theorem two_stage_proportional_cap_single_good_miss_ge {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (hAxes : axes.Nonempty)
    (hSingle : (axes.filter good).card = 1)
    {m cap : ℕ} (hmc : m ≤ cap) (hcap : cap ≤ axes.card)
    {c : ℝ} (hfrac : (cap : ℝ) ≤ c * axes.card)
    (budget : Finset J → ℕ)
    (hbound : ∀ pilot ∈ axes.powersetCard m, budget pilot ≤ cap) :
    1 - c ≤ 1 - twoStageHitProbability axes good m budget := by
  have hmiss := two_stage_capped_miss_ge axes good hmc hcap budget hbound
  have hCount := Finset.card_filter_add_card_filter_not (s := axes) (p := good)
  have hBadCard : (axes.filter (fun j => ¬ good j)).card = axes.card - 1 := by omega
  rw [hBadCard] at hmiss
  have hPosD : 0 < (axes.card : ℝ) := by exact_mod_cast hAxes.card_pos
  have hChoosePos : 0 < (axes.card.choose cap : ℝ) := by exact_mod_cast Nat.choose_pos hcap
  have hIdent :
      ((axes.card - 1).choose cap : ℝ) / (axes.card.choose cap : ℝ) =
        ((axes.card - cap : ℕ) : ℝ) / (axes.card : ℝ) := by
    rw [div_eq_div_iff hChoosePos.ne' hPosD.ne']
    have hNat : ((axes.card - 1).choose cap : ℝ) * (axes.card : ℝ) =
        (axes.card.choose cap : ℝ) * ((axes.card - cap : ℕ) : ℝ) := by
      exact_mod_cast choose_pred_mul_eq hAxes.card_pos hcap
    linarith
  have hLower : 1 - c ≤ ((axes.card - cap : ℕ) : ℝ) / (axes.card : ℝ) := by
    rw [Nat.cast_sub hcap, sub_div, div_self hPosD.ne']
    have : (cap : ℝ) / axes.card ≤ c := (div_le_iff₀ hPosD).2 hfrac
    linarith
  exact hLower.trans (hIdent ▸ hmiss)

/-- For any pilot size `m` and rank `r` (for example `r = ⌈m / 4⌉` for the 75th
percentile), the exact probability that at least `r` pilot axes achieve score at
least `η` equals `pilotUpperTail`. -/
theorem pilot_order_stat_exceedance_eq {J : Type*} [DecidableEq J]
    (axes : Finset J) (score : J → ℝ) (η : ℝ) (m r : ℕ) :
    pilotUpperTail axes.card (axes.filter (fun j => η ≤ score j)).card m r =
      ((((axes.powersetCard m).filter fun pilot =>
        r ≤ (pilot.filter (fun j => η ≤ score j)).card).card : ℕ) : ℚ) /
        (axes.powersetCard m).card := by
  rw [pilot_upper_tail_eq_frequency axes (axes.filter (fun j => η ≤ score j))
    (Finset.filter_subset _ _) m r]
  have hFilt :
      (axes.powersetCard m).filter (fun pilot => r ≤ (pilot ∩ axes.filter (fun j => η ≤ score j)).card) =
        (axes.powersetCard m).filter (fun pilot => r ≤ (pilot.filter (fun j => η ≤ score j)).card) := by
    ext pilot
    simp only [Finset.mem_filter]
    refine and_congr_right fun hPilot => ?_
    have hSub : pilot ⊆ axes := (Finset.mem_powersetCard.mp hPilot).1
    have hInter : pilot ∩ axes.filter (fun j => η ≤ score j) = pilot.filter (fun j => η ≤ score j) := by
      ext j
      simp only [Finset.mem_inter, Finset.mem_filter]
      exact ⟨fun ⟨hjP, _, hLe⟩ => ⟨hjP, hLe⟩, fun ⟨hjP, hLe⟩ => ⟨hjP, hSub hjP, hLe⟩⟩
    rw [hInter]
  rw [hFilt]

/-- General two-stage calibration decomposition: if a good-pilot event fails
with probability at most `α`, and every good pilot that has not already hit
`good` allocates an effective total budget at least `t₀`, then the two-stage
miss probability is at most `α` plus the hypergeometric miss probability at
size `t₀`. -/
theorem two_stage_miss_le_of_good_pilot {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    {m t₀ : ℕ} (hmt : m ≤ t₀) (ht : t₀ ≤ axes.card)
    (budget : Finset J → ℕ)
    (goodPilot : Finset J → Prop) [DecidablePred goodPilot]
    {α : ℝ}
    (hAlpha : (((axes.powersetCard m).filter (fun pilot => ¬ goodPilot pilot)).card : ℝ) /
      (axes.powersetCard m).card ≤ α)
    (hBudget : ∀ pilot ∈ axes.powersetCard m,
      goodPilot pilot → (¬ ∃ j ∈ pilot, good j) →
        t₀ ≤ effectiveTotalBudget axes.card m (budget pilot)) :
    1 - twoStageHitProbability axes good m budget ≤
      α + (((axes.filter (fun j => ¬ good j)).card.choose t₀ : ℕ) : ℝ) /
        (axes.card.choose t₀ : ℕ) := by
  classical
  have hm : m ≤ axes.card := hmt.trans ht
  have hmiss := two_stage_miss_probability_eq axes good m hm budget
  dsimp only at hmiss
  let bad := axes.filter (fun j => ¬ good j)
  let pool := axes.powersetCard m
  let badPool := bad.powersetCard m
  let f : Finset J → ℝ := fun pilot =>
    (((bad.card - m).choose (effectiveTotalBudget axes.card m (budget pilot) - m) : ℕ) : ℝ) /
      ((axes.card - m).choose (effectiveTotalBudget axes.card m (budget pilot) - m) : ℕ)
  have hBadLe : bad.card ≤ axes.card := Finset.card_filter_le _ _
  have hSplit :
      (∑ pilot ∈ badPool, f pilot) =
        (∑ pilot ∈ badPool.filter goodPilot, f pilot) +
        (∑ pilot ∈ badPool.filter (fun p => ¬ goodPilot p), f pilot) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hGoodPart :
      (∑ pilot ∈ badPool.filter goodPilot, f pilot) ≤
        (badPool.card : ℝ) *
          ((((bad.card - m).choose (t₀ - m) : ℕ) : ℝ) / ((axes.card - m).choose (t₀ - m) : ℕ)) := by
    calc
      (∑ pilot ∈ badPool.filter goodPilot, f pilot)
          ≤ ∑ _pilot ∈ badPool.filter goodPilot,
              ((((bad.card - m).choose (t₀ - m) : ℕ) : ℝ) /
                ((axes.card - m).choose (t₀ - m) : ℕ)) := by
            apply Finset.sum_le_sum
            intro pilot hPilot
            obtain ⟨hBadP, hGP⟩ := Finset.mem_filter.mp hPilot
            have hInPool : pilot ∈ pool :=
              Finset.powersetCard_mono (Finset.filter_subset _ _) hBadP
            have hNoGood : ¬ ∃ j ∈ pilot, good j := by
              rintro ⟨j, hj, hg⟩
              exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hBadP).1 hj)).2 hg
            exact choose_ratio_antitone
              (Nat.sub_le_sub_right hBadLe m)
              (Nat.sub_le_sub_right (hBudget pilot hInPool hGP hNoGood) m)
              (Nat.sub_le_sub_right effectiveTotalBudget_le m)
      _ ≤ ∑ _pilot ∈ badPool,
            ((((bad.card - m).choose (t₀ - m) : ℕ) : ℝ) /
              ((axes.card - m).choose (t₀ - m) : ℕ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            intro _ _ _
            positivity
      _ = (badPool.card : ℝ) *
            ((((bad.card - m).choose (t₀ - m) : ℕ) : ℝ) /
              ((axes.card - m).choose (t₀ - m) : ℕ)) := by
            simp
  have hBadPart :
      (∑ pilot ∈ badPool.filter (fun p => ¬ goodPilot p), f pilot) ≤
        ((pool.filter (fun p => ¬ goodPilot p)).card : ℝ) := by
    have hSub : badPool.filter (fun p => ¬ goodPilot p) ⊆ pool.filter (fun p => ¬ goodPilot p) :=
      Finset.filter_subset_filter _ (Finset.powersetCard_mono (Finset.filter_subset _ _))
    calc
      (∑ pilot ∈ badPool.filter (fun p => ¬ goodPilot p), f pilot)
          ≤ ∑ _pilot ∈ badPool.filter (fun p => ¬ goodPilot p), (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro pilot _
            have hE : effectiveTotalBudget axes.card m (budget pilot) - m ≤ axes.card - m :=
              Nat.sub_le_sub_right effectiveTotalBudget_le m
            have hPos : 0 < ((axes.card - m).choose
                (effectiveTotalBudget axes.card m (budget pilot) - m) : ℝ) := by
              exact_mod_cast Nat.choose_pos hE
            rw [div_le_one hPos]
            exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le_sub_right hBadLe m)
      _ = ((badPool.filter (fun p => ¬ goodPilot p)).card : ℝ) := by simp
      _ ≤ ((pool.filter (fun p => ¬ goodPilot p)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hSub
  have hConstEq :
      (badPool.card : ℝ) *
          ((((bad.card - m).choose (t₀ - m) : ℕ) : ℝ) / ((axes.card - m).choose (t₀ - m) : ℕ)) /
          (axes.card.choose m : ℕ) =
        ((bad.card.choose t₀ : ℕ) : ℝ) / (axes.card.choose t₀ : ℕ) := by
    have hConst := two_stage_constant_budget_eq axes good hmt ht
    have hMissConst := two_stage_miss_probability_eq axes good m hm (fun _ => t₀)
    dsimp only at hMissConst
    rw [hConst, axis_hit_probability_eq axes good t₀ ht] at hMissConst
    have heff : effectiveTotalBudget axes.card m t₀ = t₀ := effectiveTotalBudget_eq_of_bounds hmt ht
    simp only [heff, Finset.sum_const, nsmul_eq_mul] at hMissConst
    have hPoolEq : (bad.powersetCard m).card = badPool.card := rfl
    rw [hPoolEq] at hMissConst
    linarith
  have hPoolCard : (pool.card : ℝ) = (axes.card.choose m : ℕ) := by
    exact_mod_cast Finset.card_powersetCard m axes
  have hAlpha' : ((pool.filter (fun p => ¬ goodPilot p)).card : ℝ) / (pool.card : ℝ) ≤ α := hAlpha
  rw [hmiss]
  calc
    (∑ pilot ∈ badPool, f pilot) / (axes.card.choose m : ℕ)
        = ((∑ pilot ∈ badPool.filter goodPilot, f pilot) +
            (∑ pilot ∈ badPool.filter (fun p => ¬ goodPilot p), f pilot)) /
            (axes.card.choose m : ℕ) := by rw [hSplit]
    _ ≤ ((badPool.card : ℝ) *
            ((((bad.card - m).choose (t₀ - m) : ℕ) : ℝ) /
              ((axes.card - m).choose (t₀ - m) : ℕ)) +
          ((pool.filter (fun p => ¬ goodPilot p)).card : ℝ)) /
          (axes.card.choose m : ℕ) := by
          exact div_le_div_of_nonneg_right (add_le_add hGoodPart hBadPart) (by positivity)
    _ = ((badPool.card : ℝ) *
            ((((bad.card - m).choose (t₀ - m) : ℕ) : ℝ) /
              ((axes.card - m).choose (t₀ - m) : ℕ))) / (axes.card.choose m : ℕ) +
          ((pool.filter (fun p => ¬ goodPilot p)).card : ℝ) / (pool.card : ℝ) := by
          rw [add_div, hPoolCard]
    _ ≤ ((bad.card.choose t₀ : ℕ) : ℝ) / (axes.card.choose t₀ : ℕ) + α := by
          rw [hConstEq]
          exact add_le_add_right hAlpha' _
    _ = α + ((bad.card.choose t₀ : ℕ) : ℝ) / (axes.card.choose t₀ : ℕ) := add_comm _ _

/-- Calibrated completion budget driven by the exact hypergeometric lower
confidence bound `pilotLowerCount`: if the lower count is zero, fall back to the
full population `d`; otherwise apply Corollary 1's logarithmic budget with
`pilotLowerFraction`. -/
noncomputable def calibratedTwoStageBudget (d m x : ℕ) (α : ℚ) (δ : ℝ) : ℕ :=
  if pilotLowerCount d m x α = 0 then d
  else ⌈Real.log (1 / δ) / (pilotLowerFraction d m x α : ℝ)⌉₊

/-- Uncapped calibrated two-stage guarantee: combining the exact hypergeometric
lower confidence bound (`α` error budget) with Corollary 1's logarithmic budget
(`δ` error budget) achieves total miss probability at most `α + δ` for any
pilot size `m ≤ axes.card` and any nonempty set of good axes. -/
theorem two_stage_calibrated_guarantee {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (hAxes : axes.Nonempty) (hGoodNe : (axes.filter good).Nonempty)
    (m : ℕ) (hm : m ≤ axes.card)
    {α : ℚ} (hα : 0 ≤ α) {δ : ℝ} (hδ : 0 < δ) :
    let goodSet := axes.filter good
    let budget := fun pilot : Finset J =>
      calibratedTwoStageBudget axes.card m (pilot ∩ goodSet).card α δ
    1 - (α : ℝ) - δ ≤ twoStageHitProbability axes good m budget := by
  classical
  dsimp only
  let goodSet := axes.filter good
  let p := goodAxisFraction axes good
  have hpPos : 0 < p := by
    unfold p goodAxisFraction
    have h1 : (0 : ℝ) < goodSet.card := by exact_mod_cast hGoodNe.card_pos
    have h2 : (0 : ℝ) < axes.card := by exact_mod_cast hAxes.card_pos
    exact div_pos h1 h2
  let t₀ := min axes.card (max m ⌈Real.log (1 / δ) / p⌉₊)
  have hmt : m ≤ t₀ := le_min hm (le_max_left _ _)
  have ht : t₀ ≤ axes.card := min_le_left _ _
  let budget := fun pilot : Finset J =>
    calibratedTwoStageBudget axes.card m (pilot ∩ goodSet).card α δ
  let goodPilot : Finset J → Prop := fun pilot =>
    pilotLowerCount axes.card m (pilot ∩ goodSet).card α ≤ goodSet.card
  have hAlpha :
      (((axes.powersetCard m).filter (fun pilot => ¬ goodPilot pilot)).card : ℝ) /
        (axes.powersetCard m).card ≤ (α : ℝ) := by
    have hQ := pilot_lower_count_error_le axes goodSet (Finset.filter_subset _ _) m hm hα
    dsimp only at hQ
    have hEqFilter :
        (axes.powersetCard m).filter (fun pilot => ¬ goodPilot pilot) =
          (axes.powersetCard m).filter (fun pilot =>
            goodSet.card < pilotLowerCount axes.card m (pilot ∩ goodSet).card α) := by
      ext pilot
      simp [goodPilot]
    rw [hEqFilter]
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_div, Rat.cast_natCast] using hR
  have hBud : ∀ pilot ∈ axes.powersetCard m,
      goodPilot pilot → (¬ ∃ j ∈ pilot, good j) →
        t₀ ≤ effectiveTotalBudget axes.card m (budget pilot) := by
    intro pilot _ hGP _
    unfold budget calibratedTwoStageBudget effectiveTotalBudget
    split_ifs with hZero
    · exact ht.trans (le_min le_rfl (le_max_right m axes.card))
    · have hkPos : 0 < pilotLowerCount axes.card m (pilot ∩ goodSet).card α :=
        Nat.pos_of_ne_zero hZero
      have hplPos : 0 < (pilotLowerFraction axes.card m (pilot ∩ goodSet).card α : ℝ) := by
        unfold pilotLowerFraction
        push_cast
        have h1 : (0 : ℝ) < pilotLowerCount axes.card m (pilot ∩ goodSet).card α := by
          exact_mod_cast hkPos
        have h2 : (0 : ℝ) < axes.card := by exact_mod_cast hAxes.card_pos
        exact div_pos h1 h2
      have hplLe : (pilotLowerFraction axes.card m (pilot ∩ goodSet).card α : ℝ) ≤ p := by
        unfold pilotLowerFraction p goodAxisFraction
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast hGP) (by positivity)
      have hCeilLe : ⌈Real.log (1 / δ) / p⌉₊ ≤
          ⌈Real.log (1 / δ) / (pilotLowerFraction axes.card m (pilot ∩ goodSet).card α : ℝ)⌉₊ := by
        by_cases hLog : 0 ≤ Real.log (1 / δ)
        · exact Nat.ceil_mono (div_le_div_of_nonneg_left hLog hplPos hplLe)
        · have hNeg : Real.log (1 / δ) / p ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hLog) hpPos.le
          rw [Nat.ceil_eq_zero.mpr hNeg]
          exact Nat.zero_le _
      exact min_le_min_left axes.card (max_le_max_left m hCeilLe)
  have hMiss := two_stage_miss_le_of_good_pilot axes good hmt ht budget goodPilot hAlpha hBud
  have hTailLe :
      (((axes.filter (fun j => ¬ good j)).card.choose t₀ : ℕ) : ℝ) /
        (axes.card.choose t₀ : ℕ) ≤ δ := by
    by_cases hFull : t₀ = axes.card
    · rw [hFull]
      have hBadLt : (axes.filter (fun j => ¬ good j)).card < axes.card := by
        have hCount := Finset.card_filter_add_card_filter_not (s := axes) (p := good)
        have hGPos : 0 < (axes.filter good).card := hGoodNe.card_pos
        omega
      rw [Nat.choose_eq_zero_of_lt hBadLt, Nat.cast_zero, zero_div]
      exact hδ.le
    · have hLt : max m ⌈Real.log (1 / δ) / p⌉₊ < axes.card := by
        by_contra hGe
        exact hFull (min_eq_left (le_of_not_gt hGe))
      have ht0Eq : t₀ = max m ⌈Real.log (1 / δ) / p⌉₊ := min_eq_right hLt.le
      have hSize : Real.log (1 / δ) / p ≤ (t₀ : ℝ) := by
        calc
          Real.log (1 / δ) / p ≤ (⌈Real.log (1 / δ) / p⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (t₀ : ℝ) := by
            rw [ht0Eq]
            exact_mod_cast le_max_right m _
      have hCov := axis_quantile_coverage_of_log_samples axes good hAxes hpPos hδ le_rfl t₀ ht hSize
      rw [axis_hit_probability_eq axes good t₀ ht] at hCov
      linarith
  linarith

/-- Capped calibrated two-stage guarantee: capping `calibratedTwoStageBudget` at
`cap` (`m ≤ cap ≤ axes.card`) bounds the miss probability by `α` plus the
hypergeometric miss tail at `min cap (max m ⌈log(1/δ) / p⌉₊)`. In particular,
when `⌈log(1/δ) / p⌉₊ ≤ cap`, the uncapped `1 - α - δ` guarantee is preserved. -/
theorem two_stage_calibrated_capped_guarantee {J : Type*} [DecidableEq J]
    (axes : Finset J) (good : J → Prop) [DecidablePred good]
    (hAxes : axes.Nonempty) (hGoodNe : (axes.filter good).Nonempty)
    {m cap : ℕ} (hmc : m ≤ cap) (hcap : cap ≤ axes.card)
    {α : ℚ} (hα : 0 ≤ α) (δ : ℝ) :
    let goodSet := axes.filter good
    let budget := fun pilot : Finset J =>
      min cap (calibratedTwoStageBudget axes.card m (pilot ∩ goodSet).card α δ)
    let tEff := min cap (max m ⌈Real.log (1 / δ) / goodAxisFraction axes good⌉₊)
    1 - twoStageHitProbability axes good m budget ≤
      (α : ℝ) + (((axes.filter (fun j => ¬ good j)).card.choose tEff : ℕ) : ℝ) /
        (axes.card.choose tEff : ℕ) := by
  classical
  dsimp only
  let goodSet := axes.filter good
  let p := goodAxisFraction axes good
  have hpPos : 0 < p := by
    unfold p goodAxisFraction
    have h1 : (0 : ℝ) < goodSet.card := by exact_mod_cast hGoodNe.card_pos
    have h2 : (0 : ℝ) < axes.card := by exact_mod_cast hAxes.card_pos
    exact div_pos h1 h2
  let tEff := min cap (max m ⌈Real.log (1 / δ) / p⌉₊)
  have hmt : m ≤ tEff := le_min hmc (le_max_left _ _)
  have htCap : tEff ≤ cap := min_le_left _ _
  have ht : tEff ≤ axes.card := htCap.trans hcap
  let budget := fun pilot : Finset J =>
    min cap (calibratedTwoStageBudget axes.card m (pilot ∩ goodSet).card α δ)
  let goodPilot : Finset J → Prop := fun pilot =>
    pilotLowerCount axes.card m (pilot ∩ goodSet).card α ≤ goodSet.card
  have hAlpha :
      (((axes.powersetCard m).filter (fun pilot => ¬ goodPilot pilot)).card : ℝ) /
        (axes.powersetCard m).card ≤ (α : ℝ) := by
    have hQ := pilot_lower_count_error_le axes goodSet (Finset.filter_subset _ _) m (hmc.trans hcap) hα
    dsimp only at hQ
    have hEqFilter :
        (axes.powersetCard m).filter (fun pilot => ¬ goodPilot pilot) =
          (axes.powersetCard m).filter (fun pilot =>
            goodSet.card < pilotLowerCount axes.card m (pilot ∩ goodSet).card α) := by
      ext pilot
      simp [goodPilot]
    rw [hEqFilter]
    have hR := (Rat.cast_le (K := ℝ)).mpr hQ
    simpa only [Rat.cast_div, Rat.cast_natCast] using hR
  have hBud : ∀ pilot ∈ axes.powersetCard m,
      goodPilot pilot → (¬ ∃ j ∈ pilot, good j) →
        tEff ≤ effectiveTotalBudget axes.card m (budget pilot) := by
    intro pilot _ hGP _
    unfold budget calibratedTwoStageBudget effectiveTotalBudget
    refine le_min ht ?_
    split_ifs with hZero
    · exact htCap.trans ((le_min le_rfl hcap).trans (le_max_right m _))
    · have hkPos : 0 < pilotLowerCount axes.card m (pilot ∩ goodSet).card α :=
        Nat.pos_of_ne_zero hZero
      have hplPos : 0 < (pilotLowerFraction axes.card m (pilot ∩ goodSet).card α : ℝ) := by
        unfold pilotLowerFraction
        push_cast
        have h1 : (0 : ℝ) < pilotLowerCount axes.card m (pilot ∩ goodSet).card α := by
          exact_mod_cast hkPos
        have h2 : (0 : ℝ) < axes.card := by exact_mod_cast hAxes.card_pos
        exact div_pos h1 h2
      have hplLe : (pilotLowerFraction axes.card m (pilot ∩ goodSet).card α : ℝ) ≤ p := by
        unfold pilotLowerFraction p goodAxisFraction
        push_cast
        exact div_le_div_of_nonneg_right (by exact_mod_cast hGP) (by positivity)
      have hCeilLe : ⌈Real.log (1 / δ) / p⌉₊ ≤
          ⌈Real.log (1 / δ) / (pilotLowerFraction axes.card m (pilot ∩ goodSet).card α : ℝ)⌉₊ := by
        by_cases hLog : 0 ≤ Real.log (1 / δ)
        · exact Nat.ceil_mono (div_le_div_of_nonneg_left hLog hplPos hplLe)
        · have hNeg : Real.log (1 / δ) / p ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hLog) hpPos.le
          rw [Nat.ceil_eq_zero.mpr hNeg]
          exact Nat.zero_le _
      have hMaxMin :
          min cap (max m ⌈Real.log (1 / δ) / p⌉₊) ≤
            max m (min cap ⌈Real.log (1 / δ) /
              (pilotLowerFraction axes.card m (pilot ∩ goodSet).card α : ℝ)⌉₊) := by
        by_cases h1 : ⌈Real.log (1 / δ) / p⌉₊ ≤ m
        · rw [max_eq_left h1, min_eq_right hmc]
          exact le_max_left _ _
        · rw [max_eq_right (le_of_not_ge h1)]
          exact (min_le_min_left cap hCeilLe).trans (le_max_right _ _)
      exact hMaxMin
  exact two_stage_miss_le_of_good_pilot axes good hmt ht budget goodPilot hAlpha hBud

/-- Binary parity label on `n`-qubit computational basis bitstrings. -/
def parityLabel {n : ℕ} (x : Reg n) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i = true).card % 2 = 1)

/-- Diagonal Pauli expectation feature `⟨x | P_w | x⟩ = Re((pauliWord w) x x)`
for computational basis state `|x⟩` and `n`-qubit Pauli word `w`. -/
noncomputable def pauliBasisFeature {n : ℕ} (x : Reg n) (w : Fin n → Fin 4) : ℝ :=
  (pauliWord w x x).re

/-- The all-`Z` Pauli word `Z^{⊗ n}` on `n` qubits. -/
def allZWord (n : ℕ) : Fin n → Fin 4 := fun _ => (3 : Fin 4)

private theorem pauliBool_diag (a : Fin 4) (b : Bool) :
    pauliBool a b b =
      if a = 0 then (1 : ℂ)
      else if a = 3 then (if b then (-1 : ℂ) else 1)
      else 0 := by
  fin_cases a <;> cases b <;>
    norm_num [pauliBool, pauliYBool, PauliX, PauliZ, permMatrix]

private theorem pauliWord_allZ_diag {n : ℕ} (x : Reg n) :
    pauliWord (allZWord n) x x =
      if parityLabel x then (-1 : ℂ) else 1 := by
  unfold pauliWord allZWord
  have hprod :
      (∏ j : Fin n, pauliBool (3 : Fin 4) (x j) (x j)) =
        (-1 : ℂ) ^ (Finset.univ.filter fun j : Fin n => x j = true).card := by
    have hstep : ∀ j : Fin n, pauliBool (3 : Fin 4) (x j) (x j) =
        if x j = true then (-1 : ℂ) else 1 := by
      intro j
      rw [pauliBool_diag]
      simp
    simp_rw [hstep, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rw [hprod]
  unfold parityLabel
  rcases Nat.mod_two_eq_zero_or_one (Finset.univ.filter fun j : Fin n => x j = true).card with h0 | h1
  · have hEven : Even (Finset.univ.filter fun j : Fin n => x j = true).card :=
      Nat.even_iff.mpr h0
    simp [h0, hEven.neg_one_pow]
  · have hOdd : Odd (Finset.univ.filter fun j : Fin n => x j = true).card :=
      Nat.odd_iff.mpr h1
    simp [h1, hOdd.neg_one_pow]

private def flipBit {n : ℕ} (i : Fin n) (x : Reg n) : Reg n :=
  Function.update x i (!x i)

private theorem flipBit_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases hij : j = i
  · subst hij
    simp [flipBit]
  · simp [flipBit, hij]

private theorem parityLabel_flipBit {n : ℕ} (i : Fin n) (x : Reg n) :
    parityLabel (flipBit i x) = !(parityLabel x) := by
  unfold parityLabel
  let s := Finset.univ.filter (fun j : Fin n => x j = true)
  let s' := Finset.univ.filter (fun j : Fin n => flipBit i x j = true)
  have hcard : s'.card = if x i = true then s.card - 1 else s.card + 1 := by
    by_cases hxi : x i = true
    · have hs' : s' = s.erase i := by
        ext j
        simp only [s', s, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hij : j = i
        · subst hij
          simp [flipBit, hxi]
        · simp [flipBit, hij]
      have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rw [ite_eq_left hxi, hs', Finset.card_erase_of_mem hmem]
    · have hxiF : x i = false := Bool.eq_false_iff.mpr hxi
      have hs' : s' = insert i s := by
        ext j
        simp only [s', s, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and]
        by_cases hij : j = i
        · subst hij
          simp [flipBit, hxiF]
        · simp [flipBit, hij]
      have hnotmem : i ∉ s := by
        simp [s, hxiF]
      rw [ite_eq_right hxi, hs', Finset.card_insert_of_notMem hnotmem]
  change decide (s'.card % 2 = 1) = !decide (s.card % 2 = 1)
  rw [hcard]
  by_cases hxi : x i = true
  · have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩
    rw [ite_eq_left hxi]
    rcases Nat.mod_two_eq_zero_or_one s.card with h0 | h1
    · have : (s.card - 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (s.card - 1) % 2 = 0 := by omega
      simp [h1, this]
  · rw [ite_eq_right hxi]
    rcases Nat.mod_two_eq_zero_or_one s.card with h0 | h1
    · have : (s.card + 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (s.card + 1) % 2 = 0 := by omega
      simp [h1, this]

private theorem empiricalAccuracy_eq_half_of_invariant {n : ℕ} (i : Fin n)
    (classifier : Reg n → Bool)
    (hinv : ∀ x : Reg n, classifier (flipBit i x) = classifier x) :
    empiricalAccuracy (parityLabel (n := n)) classifier = 1 / 2 := by
  unfold empiricalAccuracy
  have hsum_flip :
      (∑ x : Reg n, (if classifier x = parityLabel x then (1 : ℝ) else 0)) =
        ∑ x : Reg n, (if classifier (flipBit i x) = parityLabel (flipBit i x) then (1 : ℝ) else 0) :=
    (Equiv.sum_comp (Function.Involutive.toPerm (flipBit i) (flipBit_involutive i))
      (fun x => if classifier x = parityLabel x then (1 : ℝ) else 0)).symm
  have hpair :
      (∑ x : Reg n, (if classifier x = parityLabel x then (1 : ℝ) else 0)) +
        (∑ x : Reg n, (if classifier x = parityLabel x then (1 : ℝ) else 0)) =
        (Fintype.card (Reg n) : ℝ) := by
    conv_rhs =>
      rw [show (Fintype.card (Reg n) : ℝ) = ∑ _x : Reg n, (1 : ℝ) by simp]
    conv_lhs =>
      arg 2
      rw [hsum_flip]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [hinv x, parityLabel_flipBit i x]
    cases classifier x <;> cases parityLabel x <;> norm_num
  have hcardPos : (0 : ℝ) < Fintype.card (Reg n) := by exact_mod_cast Fintype.card_pos
  have hsum :
      (∑ x : Reg n, (if classifier x = parityLabel x then (1 : ℝ) else 0)) =
        (Fintype.card (Reg n) : ℝ) / 2 := by linarith
  rw [hsum]
  field_simp

/-- On the `2^n` computational basis states with parity labels, the `n`-qubit
Pauli expectation feature map has accuracy `1` on the unique axis `Z^{⊗ n}` and
accuracy exactly `1 / 2` on all remaining `4^n - 1` Pauli axes. -/
theorem coordinate_accuracy_pauli_parity {n : ℕ} (w : Fin n → Fin 4) :
    coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n)) w =
      if w = allZWord n then 1 else 1 / 2 := by
  classical
  unfold coordinateAccuracy
  split_ifs with hw
  · subst hw
    have upper : ∀ y ∈ Set.range (fun params : ℝ × Bool =>
        empiricalAccuracy (parityLabel (n := n))
          (axisRule (pauliBasisFeature (n := n)) (allZWord n) params.1 params.2)), y ≤ 1 := by
      rintro y ⟨⟨t, flip⟩, rfl⟩
      have hcardPos : (0 : ℝ) < Fintype.card (Reg n) := by exact_mod_cast Fintype.card_pos
      unfold empiricalAccuracy
      rw [div_le_iff₀ hcardPos, one_mul]
      calc
        _ ≤ ∑ _x : Reg n, (1 : ℝ) := Finset.sum_le_sum (fun _ _ => by split <;> norm_num)
        _ = _ := by simp
    apply le_antisymm (csSup_le (Set.range_nonempty _) upper)
    apply le_csSup ⟨1, upper⟩
    refine ⟨(0, true), ?_⟩
    have hcls : axisRule (pauliBasisFeature (n := n)) (allZWord n) 0 true = parityLabel := by
      funext x
      simp only [axisRule, ite_true, pauliBasisFeature, pauliWord_allZ_diag]
      cases parityLabel x <;> norm_num
    change empiricalAccuracy (parityLabel (n := n))
      (axisRule (pauliBasisFeature (n := n)) (allZWord n) 0 true) = 1
    rw [hcls]
    unfold empiricalAccuracy
    simp
  · have hExists : ∃ i : Fin n, w i ≠ 3 := by
      by_contra hAll
      push Not at hAll
      exact hw (funext hAll)
    obtain ⟨i₀, hi₀⟩ := hExists
    have hInv : ∀ x : Reg n,
        pauliBasisFeature (flipBit i₀ x) w = pauliBasisFeature x w := by
      intro x
      unfold pauliBasisFeature pauliWord
      by_cases hXY : ∃ j : Fin n, w j ≠ 0 ∧ w j ≠ 3
      · obtain ⟨j, hj0, hj3⟩ := hXY
        have hz1 : pauliBool (w j) (flipBit i₀ x j) (flipBit i₀ x j) = 0 := by
          rw [pauliBool_diag, ite_eq_right hj0, ite_eq_right hj3]
        have hz2 : pauliBool (w j) (x j) (x j) = 0 := by
          rw [pauliBool_diag, ite_eq_right hj0, ite_eq_right hj3]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hz1,
          Finset.prod_eq_zero (Finset.mem_univ j) hz2]
      · push Not at hXY
        have hi0 : w i₀ = 0 := by
          by_contra hne
          exact hi₀ (hXY i₀ hne)
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        by_cases hji : j = i₀
        · subst hji
          rw [hi0, pauliBool_diag, pauliBool_diag]
          simp
        · simp [flipBit, hji]
    have hscore (t : ℝ) (flip : Bool) :
        empiricalAccuracy (parityLabel (n := n))
          (axisRule (pauliBasisFeature (n := n)) w t flip) = 1 / 2 := by
      apply empiricalAccuracy_eq_half_of_invariant i₀
      intro x
      simp [axisRule, hInv x]
    have hrange : Set.range (fun params : ℝ × Bool =>
        empiricalAccuracy (parityLabel (n := n))
          (axisRule (pauliBasisFeature (n := n)) w params.1 params.2)) = {1 / 2} := by
      ext y
      constructor
      · rintro ⟨⟨t, flip⟩, rfl⟩
        exact Set.mem_singleton_iff.mpr (hscore t flip)
      · intro hy
        exact ⟨(0, false), (hscore _ _).trans (Set.mem_singleton_iff.mp hy).symm⟩
    rw [hrange, csSup_singleton]

/-- Section 5.3 plug-in two-stage budget with optional cap: compute the empirical
good-axis fraction `p̂` at the pilot-chosen threshold `chooseThreshold pilot`,
apply Corollary 1's `⌈(1 / p̂) log(1 / δ)⌉₊`, and cap at `cap`. -/
noncomputable def plugInTwoStageBudget {J : Type*} [DecidableEq J]
    (score : J → ℝ) (chooseThreshold : Finset J → ℝ) (δ : ℝ) (cap : ℕ)
    (pilot : Finset J) : ℕ :=
  min cap ⌈(goodAxisFraction pilot (fun j => chooseThreshold pilot ≤ score j))⁻¹ *
    Real.log (1 / δ)⌉₊

/-- General `m`-pilot and capped-budget miss formula for the Section 5.3
plug-in rule on the `n`-qubit Pauli parity dataset: for `0 < m ≤ cap ≤ 4^n`,
any `δ : ℝ`, and any threshold rule `chooseThreshold` returning at most `1 / 2`
on constant-`1 / 2` pilots (covering `pilotOrderStatistic`, including the 75th
percentile), every pilot missing `Z^{⊗ n}` estimates `p̂ = 1`, and the exact
two-stage probability of missing `Z^{⊗ n}` equals `(4^n - t_eff) / 4^n` where
`t_eff = min cap (max m ⌈log(1 / δ)⌉₊)`. On the non-degenerate source regime
`n ≥ 1`, `1 ≤ m < 4^n`, `0 < δ < 1`, this yields a strict violation whenever
`t_eff < (1 - δ) * 4^n`. -/
theorem parity_pauli_general_pilot_miss {n m cap : ℕ}
    (hm0 : 0 < m) (hmc : m ≤ cap) (hcap : cap ≤ 4 ^ n)
    (δ : ℝ)
    (chooseThreshold : Finset (Fin n → Fin 4) → ℝ)
    (hRule : ∀ pilot : Finset (Fin n → Fin 4),
      pilot.Nonempty →
      (∀ w ∈ pilot, coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n)) w = 1 / 2) →
        chooseThreshold pilot ≤ 1 / 2) :
    let score := coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n))
    let budget := plugInTwoStageBudget score chooseThreshold δ cap
    let tEff := min cap (max m ⌈Real.log (1 / δ)⌉₊)
    (∀ pilot ∈ (Finset.univ : Finset (Fin n → Fin 4)).powersetCard m,
      allZWord n ∉ pilot →
        goodAxisFraction pilot (fun w => chooseThreshold pilot ≤ score w) = 1) ∧
    1 - twoStageHitProbability (Finset.univ : Finset (Fin n → Fin 4))
        (fun w => (1 : ℝ) ≤ score w) m budget =
      ((4 ^ n - tEff : ℕ) : ℝ) / (4 ^ n : ℕ) := by
  classical
  dsimp only
  let axes : Finset (Fin n → Fin 4) := Finset.univ
  let score := coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n))
  let good : (Fin n → Fin 4) → Prop := fun w => (1 : ℝ) ≤ score w
  let budget := plugInTwoStageBudget score chooseThreshold δ cap
  let tEff := min cap (max m ⌈Real.log (1 / δ)⌉₊)
  have hCardAxes : axes.card = 4 ^ n := by
    simp [axes, Fintype.card_pi]
  have hGoodIff (w : Fin n → Fin 4) : good w ↔ w = allZWord n := by
    dsimp [good, score]
    rw [coordinate_accuracy_pauli_parity w]
    split_ifs with hw
    · simp [hw]
    · constructor
      · intro h; norm_num at h
      · intro h; exact (hw h).elim
  have hBadSet : axes.filter (fun w => ¬ good w) = axes.erase (allZWord n) := by
    ext w
    simp [axes, hGoodIff]
  have hBadCard : (axes.filter (fun w => ¬ good w)).card = 4 ^ n - 1 := by
    rw [hBadSet, Finset.card_erase_of_mem (Finset.mem_univ _), hCardAxes]
  have hpHat : ∀ pilot ∈ axes.powersetCard m, allZWord n ∉ pilot →
      goodAxisFraction pilot (fun w => chooseThreshold pilot ≤ score w) = 1 := by
    intro pilot hPilot hNotZ
    obtain ⟨_, hCard⟩ := Finset.mem_powersetCard.mp hPilot
    have hNe : pilot.Nonempty := Finset.card_pos.mp (hCard ▸ hm0)
    have hAllHalf : ∀ w ∈ pilot, score w = 1 / 2 := by
      intro w hw
      have hne : w ≠ allZWord n := fun heq => hNotZ (heq ▸ hw)
      dsimp [score]
      rw [coordinate_accuracy_pauli_parity w, ite_eq_right hne]
    have hTh : chooseThreshold pilot ≤ 1 / 2 := hRule pilot hNe hAllHalf
    have hFilt : pilot.filter (fun w => chooseThreshold pilot ≤ score w) = pilot := by
      ext w
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hw
      rw [hAllHalf w hw]
      exact hTh
    rw [goodAxisFraction, hFilt]
    have hPos : (0 : ℝ) < pilot.card := by exact_mod_cast hNe.card_pos
    exact div_self hPos.ne'
  refine ⟨hpHat, ?_⟩
  have hm : m ≤ axes.card := by rw [hCardAxes]; exact hmc.trans hcap
  have hmiss := two_stage_miss_probability_eq axes good m hm budget
  dsimp only at hmiss
  have hEffEq : ∀ pilot ∈ (axes.filter (fun w => ¬ good w)).powersetCard m,
      effectiveTotalBudget axes.card m (budget pilot) = tEff := by
    intro pilot hPilot
    have hInPool : pilot ∈ axes.powersetCard m :=
      Finset.powersetCard_mono (Finset.filter_subset _ _) hPilot
    have hNotZ : allZWord n ∉ pilot := by
      intro hz
      have hmem := (Finset.mem_powersetCard.mp hPilot).1 hz
      exact (Finset.mem_filter.mp hmem).2 ((hGoodIff _).2 rfl)
    have hph := hpHat pilot hInPool hNotZ
    have hbud : budget pilot = min cap ⌈Real.log (1 / δ)⌉₊ := by
      simp [budget, plugInTwoStageBudget, hph]
    rw [hbud, hCardAxes]
    unfold effectiveTotalBudget tEff
    have hmax : max m (min cap ⌈Real.log (1 / δ)⌉₊) = min cap (max m ⌈Real.log (1 / δ)⌉₊) := by
      by_cases h1 : ⌈Real.log (1 / δ)⌉₊ ≤ m
      · have h2 : min cap ⌈Real.log (1 / δ)⌉₊ ≤ m := (min_le_right _ _).trans h1
        rw [max_eq_left h2, max_eq_left h1, min_eq_right hmc]
      · have h2 : m ≤ ⌈Real.log (1 / δ)⌉₊ := le_of_not_ge h1
        rw [max_eq_right h2, max_eq_right (le_min hmc h2)]
    rw [hmax, min_eq_right ((min_le_left _ _).trans hcap)]
  have hmissConst :
      1 - twoStageHitProbability axes good m budget =
        1 - twoStageHitProbability axes good m (fun _ => tEff) := by
    rw [hmiss, two_stage_miss_probability_eq axes good m hm (fun _ => tEff)]
    congr 1
    apply Finset.sum_congr rfl
    intro pilot hPilot
    have htEffLe : tEff ≤ axes.card := by
      rw [hCardAxes]
      exact (min_le_left _ _).trans hcap
    have hmLeTEff : m ≤ tEff := le_min hmc (le_max_left _ _)
    rw [hEffEq pilot hPilot, effectiveTotalBudget_eq_of_bounds hmLeTEff htEffLe]
  have htEffLe : tEff ≤ axes.card := by
    rw [hCardAxes]
    exact (min_le_left _ _).trans hcap
  have hmLeTEff : m ≤ tEff := le_min hmc (le_max_left _ _)
  rw [hmissConst, two_stage_constant_budget_eq axes good hmLeTEff htEffLe,
    axis_hit_probability_eq axes good tEff htEffLe, hBadCard, hCardAxes]
  have h4pos : 0 < 4 ^ n := by positivity
  have hPosD : (0 : ℝ) < (4 ^ n : ℕ) := by exact_mod_cast h4pos
  have hChoosePos : (0 : ℝ) < ((4 ^ n).choose tEff : ℕ) := by
    exact_mod_cast Nat.choose_pos ((min_le_left _ _).trans hcap)
  have hRatio :
      (((4 ^ n - 1).choose tEff : ℕ) : ℝ) / ((4 ^ n).choose tEff : ℕ) =
        ((4 ^ n - tEff : ℕ) : ℝ) / (4 ^ n : ℕ) := by
    rw [div_eq_div_iff hChoosePos.ne' hPosD.ne']
    have hNat : (((4 ^ n - 1).choose tEff : ℕ) : ℝ) * (4 ^ n : ℕ) =
        ((4 ^ n).choose tEff : ℕ) * ((4 ^ n - tEff : ℕ) : ℝ) := by
      exact_mod_cast choose_pred_mul_eq h4pos ((min_le_left _ _).trans hcap)
    linarith
  linarith

/-- Whenever `t_eff = min cap (max m ⌈log(1 / δ)⌉₊)` satisfies
`t_eff < (1 - δ) * 4^n`, the Section 5.3 plug-in two-stage rule on the `n`-qubit
Pauli parity dataset misses the optimal axis with probability strictly greater
than `δ`, violating the nominal failure bound at arbitrary pilot size `m` and
optional cap `cap`. -/
theorem parity_pauli_general_pilot_exceeds_delta {n m cap : ℕ}
    (hm0 : 0 < m) (hmc : m ≤ cap) (hcap : cap ≤ 4 ^ n)
    (δ : ℝ)
    (chooseThreshold : Finset (Fin n → Fin 4) → ℝ)
    (hRule : ∀ pilot : Finset (Fin n → Fin 4),
      pilot.Nonempty →
      (∀ w ∈ pilot, coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n)) w = 1 / 2) →
        chooseThreshold pilot ≤ 1 / 2)
    (hSmall : ((min cap (max m ⌈Real.log (1 / δ)⌉₊) : ℕ) : ℝ) < (1 - δ) * (4 ^ n : ℕ)) :
    let score := coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n))
    let budget := plugInTwoStageBudget score chooseThreshold δ cap
    δ < 1 - twoStageHitProbability (Finset.univ : Finset (Fin n → Fin 4))
        (fun w => (1 : ℝ) ≤ score w) m budget := by
  have hMiss := (parity_pauli_general_pilot_miss hm0 hmc hcap δ chooseThreshold hRule).2
  change δ < 1 - twoStageHitProbability (Finset.univ : Finset (Fin n → Fin 4))
      (fun w => (1 : ℝ) ≤ coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n)) w) m
      (plugInTwoStageBudget (coordinateAccuracy (pauliBasisFeature (n := n)) (parityLabel (n := n)))
        chooseThreshold δ cap)
  rw [hMiss]
  have hLe : min cap (max m ⌈Real.log (1 / δ)⌉₊) ≤ 4 ^ n := (min_le_left _ _).trans hcap
  have hPosD : (0 : ℝ) < (4 ^ n : ℕ) := by positivity
  rw [lt_div_iff₀ hPosD, Nat.cast_sub hLe]
  linarith

end QatlibQuantumMachineLearning.Papers.KernelAccuracy
