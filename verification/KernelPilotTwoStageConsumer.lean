module

import QatlibQuantumMachineLearning.Papers.KernelAccuracy.PilotTwoStage

open QatlibQuantumMachineLearning.Papers.KernelAccuracy

open scoped Classical in
/-- Ordinary consumer check: 2-qubit Pauli parity dataset (`16` axes), multi-axis
pilot (`m = 4`), explicit empirical 75th-percentile order statistic
`pilotOrderStatistic pilot score ((3 * (pilot.card - 1)) / 4)`, and uncapped
(`cap = 16`) plug-in rule at `δ = exp (-3)` giving exact miss probability
`12 / 16 > exp (-3)`. -/
example :
    let score := coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2))
    let q75 := fun pilot : Finset (Fin 2 → Fin 4) =>
      pilotOrderStatistic pilot score ((3 * (pilot.card - 1)) / 4)
    let uncapped := plugInTwoStageBudget score q75 (Real.exp (-3)) 16
    1 - twoStageHitProbability (Finset.univ : Finset (Fin 2 → Fin 4))
        (fun w => (1 : ℝ) ≤ score w) 4 uncapped = 12 / 16 ∧
      Real.exp (-3) <
        1 - twoStageHitProbability (Finset.univ : Finset (Fin 2 → Fin 4))
          (fun w => (1 : ℝ) ≤ score w) 4 uncapped := by
  dsimp only
  have hRule : ∀ pilot : Finset (Fin 2 → Fin 4), pilot.Nonempty →
      (∀ w ∈ pilot,
        coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w = 1 / 2) →
      pilotOrderStatistic pilot
        (coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)))
        ((3 * (pilot.card - 1)) / 4) ≤ 1 / 2 := by
    intro pilot hNe hHalf
    have hRank : (3 * (pilot.card - 1)) / 4 < pilot.card := by
      have hPos : 0 < pilot.card := hNe.card_pos
      omega
    rw [pilot_order_statistic_eq_of_const pilot _ _ hRank hHalf]
  have hLog : ⌈Real.log (1 / Real.exp (-3))⌉₊ = 3 := by
    rw [one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    norm_num
  have hMiss := (parity_pauli_general_pilot_miss (n := 2) (m := 4) (cap := 16)
    (by decide) (by decide) (by decide) (Real.exp (-3)) _ hRule).2
  have hEq :
      1 - twoStageHitProbability (Finset.univ : Finset (Fin 2 → Fin 4))
          (fun w => (1 : ℝ) ≤
            coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w) 4
          (plugInTwoStageBudget
            (coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)))
            (fun pilot => pilotOrderStatistic pilot
              (coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)))
              ((3 * (pilot.card - 1)) / 4)) (Real.exp (-3)) 16) = 12 / 16 := by
    rw [hMiss, hLog]
    norm_num
  refine ⟨hEq, ?_⟩
  have hExp : Real.exp (-3) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_lt_exp (show (3 : ℝ) ≠ 0 by norm_num)]
  exact parity_pauli_general_pilot_exceeds_delta (n := 2) (m := 4) (cap := 16)
    (by decide) (by decide) (by decide) (Real.exp (-3)) _ hRule (by
      rw [hLog]
      norm_num
      linarith)

open scoped Classical in
/-- Ordinary consumer check: half-population cap (`cap = 8` out of `16` axes)
forces miss probability at least `1 / 2` for any two-stage pilot rule on the
2-qubit Pauli parity dataset. -/
example (budget : Finset (Fin 2 → Fin 4) → ℕ)
    (hCap : ∀ pilot ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).powersetCard 4, budget pilot ≤ 8) :
    (1 / 2 : ℝ) ≤
      1 - twoStageHitProbability (Finset.univ : Finset (Fin 2 → Fin 4))
        (fun w => (1 : ℝ) ≤ coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w)
        4 budget := by
  have hAxes : (Finset.univ : Finset (Fin 2 → Fin 4)).Nonempty := Finset.univ_nonempty
  have hSingle : ((Finset.univ : Finset (Fin 2 → Fin 4)).filter
      (fun w => (1 : ℝ) ≤
        coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w)).card = 1 := by
    have hEq : (Finset.univ : Finset (Fin 2 → Fin 4)).filter
        (fun w => (1 : ℝ) ≤
          coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w) =
        {allZWord 2} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [coordinate_accuracy_pauli_parity w]
      split_ifs with hw
      · simp [hw]
      · constructor
        · intro h; norm_num at h
        · intro h; exact (hw h).elim
    rw [hEq, Finset.card_singleton]
  have hCard : (Finset.univ : Finset (Fin 2 → Fin 4)).card = 16 := by decide
  have h := two_stage_proportional_cap_single_good_miss_ge
    (Finset.univ : Finset (Fin 2 → Fin 4))
    (fun w => (1 : ℝ) ≤ coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w)
    hAxes hSingle (m := 4) (cap := 8) (by decide) (by omega) (c := 1 / 2)
    (by rw [hCard]; norm_num) budget hCap
  linarith

open scoped Classical in
/-- Ordinary consumer check: calibrated uncapped and capped two-stage guarantees
and tail distribution equivalence on `Fin 2 → Fin 4`. -/
example :
    let axes : Finset (Fin 2 → Fin 4) := Finset.univ
    let score := coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2))
    let good : (Fin 2 → Fin 4) → Prop := fun w => (1 : ℝ) ≤ score w
    let goodSet := axes.filter good
    let budget := fun pilot : Finset (Fin 2 → Fin 4) =>
      calibratedTwoStageBudget axes.card 4 (pilot ∩ goodSet).card (1 / 20) (1 / 20)
    1 - ((1 / 20 : ℚ) : ℝ) - (1 / 20 : ℝ) ≤ twoStageHitProbability axes good 4 budget := by
  have hGoodNe : ((Finset.univ : Finset (Fin 2 → Fin 4)).filter
      (fun w => (1 : ℝ) ≤
        coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w)).Nonempty := by
    refine ⟨allZWord 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [coordinate_accuracy_pauli_parity]
    simp
  exact two_stage_calibrated_guarantee (Finset.univ : Finset (Fin 2 → Fin 4))
    (fun w => (1 : ℝ) ≤ coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w)
    Finset.univ_nonempty hGoodNe 4 (by decide) (α := 1 / 20) (by norm_num) (δ := 1 / 20) (by norm_num)

open scoped Classical in
example :
    let axes : Finset (Fin 2 → Fin 4) := Finset.univ
    let score := coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2))
    let good : (Fin 2 → Fin 4) → Prop := fun w => (1 : ℝ) ≤ score w
    let goodSet := axes.filter good
    let budget := fun pilot : Finset (Fin 2 → Fin 4) =>
      min 8 (calibratedTwoStageBudget axes.card 4 (pilot ∩ goodSet).card (1 / 20) (1 / 20))
    let tEff := min 8 (max 4 ⌈Real.log (1 / (1 / 20 : ℝ)) / goodAxisFraction axes good⌉₊)
    1 - twoStageHitProbability axes good 4 budget ≤
      ((1 / 20 : ℚ) : ℝ) +
        (((axes.filter (fun w => ¬ good w)).card.choose tEff : ℕ) : ℝ) /
          (axes.card.choose tEff : ℕ) := by
  have hGoodNe : ((Finset.univ : Finset (Fin 2 → Fin 4)).filter
      (fun w => (1 : ℝ) ≤
        coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w)).Nonempty := by
    refine ⟨allZWord 2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [coordinate_accuracy_pauli_parity]
    simp
  exact two_stage_calibrated_capped_guarantee (Finset.univ : Finset (Fin 2 → Fin 4))
    (fun w => (1 : ℝ) ≤ coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)) w)
    Finset.univ_nonempty hGoodNe (m := 4) (cap := 8) (by decide) (by decide)
    (α := 1 / 20) (by norm_num) (1 / 20)

open scoped Classical in
example (budget : Finset (Fin 2 → Fin 4) → ℕ) (η : ℝ) :
    twoStageScoreTailProb (Finset.univ : Finset (Fin 2 → Fin 4))
        (coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2))) 4 budget η =
      (∑ pilot ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).powersetCard 4,
        let extraSize := effectiveTotalBudget (Finset.univ : Finset (Fin 2 → Fin 4)).card 4 (budget pilot) - 4
        let completions := ((Finset.univ : Finset (Fin 2 → Fin 4)) \ pilot).powersetCard extraSize
        ((completions.filter fun extra =>
          ∃ hNe : (pilot ∪ extra).Nonempty,
            η ≤ sampledAxisScore (pilot ∪ extra) hNe
              (coordinateAccuracy (pauliBasisFeature (n := 2)) (parityLabel (n := 2)))).card : ℝ) /
          completions.card) /
        ((Finset.univ : Finset (Fin 2 → Fin 4)).powersetCard 4).card :=
  two_stage_score_tail_eq_final_event _ _ 4 (by decide) budget η
