module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PACReduction

/-! # Confidence lower bound on the same padded concept class -/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MixedFidelity.FidelityMetric.FinitePOVMTraceDistance
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability

/-- A distribution supported on two inputs, assigning the second input the indicated mass. -/
noncomputable def pacTwoPointLaw {X : Type} [Fintype X] [DecidableEq X] (x y : X)
    (α : ℝ) (hα : 0 ≤ α) (hα1 : α ≤ 1) : FinDist X where
  prob z := (if z = x then 1 - α else 0) + (if z = y then α else 0)
  nonneg z := by split_ifs <;> linarith
  sum_one := by simp [sum_add_distrib, Finset.sum_ite_eq']

/-- The error dominates the mass of any input misclassified by the output hypothesis. -/
theorem paddedPACError_ge_mass {n p : ℕ} [NeZero p] (D : FinDist (Fin n × ZMod p))
    (S G : Finset (Fin n)) (y : Fin n × ZMod p)
    (h : paddedPACConcept S y ≠ paddedPACConcept G y) : D.prob y ≤ paddedPACError D S G := by
  unfold paddedPACError
  calc
    _ = (if paddedPACConcept S y = paddedPACConcept G y then 0 else D.prob y) := by simp [h]
    _ ≤ _ := Finset.single_le_sum (f := fun z : Fin n × ZMod p =>
        if paddedPACConcept S z = paddedPACConcept G z then 0 else D.prob z)
      (fun z _ => by
        split_ifs
        · exact le_rfl
        · exact D.nonneg z) (mem_univ y)

/-- Summing over the label register retains the input mass exactly when the two concepts agree. -/
private theorem pacLabelOverlap {n p : ℕ} [NeZero p] (D : FinDist (Fin n × ZMod p))
    (S T : Finset (Fin n)) (x : Fin n × ZMod p) :
    (∑ b : Bool, starRingEnd ℂ (Real.sqrt ((paddedPACExampleLaw S D).prob (x, b)) : ℂ) *
        (Real.sqrt ((paddedPACExampleLaw T D).prob (x, b)) : ℂ)) =
      ((if paddedPACConcept S x = paddedPACConcept T x then D.prob x else 0 : ℝ) : ℂ) := by
  by_cases h : paddedPACConcept S x = paddedPACConcept T x
  · rw [ite_eq_left h]
    have hterm (b : Bool) : starRingEnd ℂ (Real.sqrt ((paddedPACExampleLaw S D).prob (x, b)) : ℂ) *
        (Real.sqrt ((paddedPACExampleLaw T D).prob (x, b)) : ℂ) =
          if b = paddedPACConcept S x then (D.prob x : ℂ) else 0 := by
      by_cases hb : b = paddedPACConcept S x
      · simp [paddedPACExampleLaw, h.symm, hb, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (D.nonneg x)]
      · simp [paddedPACExampleLaw, h.symm, hb]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  · rw [ite_eq_right h, Complex.ofReal_zero]
    apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = paddedPACConcept S x
    · have ht : b ≠ paddedPACConcept T x := fun ht => h (hb.symm.trans ht)
      simp [paddedPACExampleLaw, ht]
    · simp [paddedPACExampleLaw, hb]

/-- The overlap of two example tensor powers is the agreement probability to the sample power. -/
theorem paddedPACCopies_inner_eq {n p t : ℕ} [NeZero p] (D : FinDist (Fin n × ZMod p))
    (S T : Finset (Fin n)) :
    (Inner (paddedPACCopies (t := t) S D) (paddedPACCopies T D)).re =
      (∑ x, if paddedPACConcept S x = paddedPACConcept T x then D.prob x else 0) ^ t := by
  have h : Inner (paddedPACCopies (t := t) S D) (paddedPACCopies T D) =
      (((∑ x, if paddedPACConcept S x = paddedPACConcept T x then D.prob x else 0) : ℝ) : ℂ) ^ t := by
    rw [inner_apply]
    simp only [paddedPACCopies, map_prod, ← Finset.prod_mul_distrib]
    let term (x : (Fin n × ZMod p) × Bool) : ℂ :=
      starRingEnd ℂ (Real.sqrt ((paddedPACExampleLaw S D).prob x) : ℂ) *
        (Real.sqrt ((paddedPACExampleLaw T D).prob x) : ℂ)
    change (∑ a : PACBasis n p t, ∏ r : Fin t, term (a r)) = _
    rw [← Fintype.prod_sum (fun (_ : Fin t) x => term x)]
    simp only [term]
    simp_rw [Fintype.sum_prod_type, pacLabelOverlap, ← Complex.ofReal_sum]
    simp
  rw [h, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- An output test separates successful hypotheses if the true labels differ at an input whose
mass exceeds the allowed PAC error. -/
theorem paddedPAC_testGap_ge_of_two_labels {n p t d k : ℕ} [NeZero p]
    (q : Fin d ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) d)
    {ε δ : ℝ} (hPAC : IsPaddedProperPAC q M ε δ) (D : FinDist (Fin n × ZMod p))
    (S T : ↥(couponSetChoices n k)) (y : Fin n × ZMod p)
    (hy : ε < D.prob y) (hne : paddedPACConcept S.val y ≠ paddedPACConcept T.val y) :
    1 - 2 * δ ≤ testGap
      (povmRecordLaw M _ (paddedPACCopies_density q S.val D))
      (povmRecordLaw M _ (paddedPACCopies_density q T.val D))
      (fun G => decide (paddedPACConcept G.val y = paddedPACConcept S.val y)) := by
  classical
  let LS := povmRecordLaw M _ (paddedPACCopies_density q S.val D)
  let LT := povmRecordLaw M _ (paddedPACCopies_density q T.val D)
  let accepts (G : ↥(couponSetChoices n k)) : Prop := paddedPACConcept G.val y = paddedPACConcept S.val y
  have hSa : 1 - δ ≤ ∑ G with accepts G, LS.prob G := by
    refine (hPAC S D).trans ?_
    unfold paddedPACSuccess
    apply sum_le_sum_of_subset_of_nonneg
    · intro G hG
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      by_contra hnot
      exact hy.not_ge ((paddedPACError_ge_mass D _ _ y (Ne.symm hnot)).trans (mem_filter.mp hG).2)
    · exact fun G _ _ => LS.nonneg G
  have hTa : 1 - δ ≤ ∑ G with ¬ accepts G, LT.prob G := by
    refine (hPAC T D).trans ?_
    unfold paddedPACSuccess
    apply sum_le_sum_of_subset_of_nonneg
    · intro G hG
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun hacc => ?_⟩
      have hnot : paddedPACConcept T.val y ≠ paddedPACConcept G.val y :=
        fun h => hne (hacc.symm.trans h.symm)
      exact hy.not_ge ((paddedPACError_ge_mass D _ _ y hnot).trans (mem_filter.mp hG).2)
    · exact fun G _ _ => LT.nonneg G
  have htot : (∑ G with accepts G, LT.prob G) + (∑ G with ¬ accepts G, LT.prob G) = 1 := by
    rw [sum_filter_add_sum_filter_not, LT.sum_one]
  have hdiff : 1 - 2 * δ ≤ (∑ G with accepts G, LS.prob G) - (∑ G with accepts G, LT.prob G) := by
    linarith
  unfold testGap
  simpa only [decide_eq_true_eq, accepts, LS, LT] using hdiff.trans (le_abs_self _)

/-- The finite POVM test gap is bounded by the pure-state overlap, in arbitrary coordinates. -/
theorem paddedPAC_testGap_le_inner {n p t d k : ℕ} [NeZero p]
    (q : Fin d ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) d)
    (D : FinDist (Fin n × ZMod p)) (S T : Finset (Fin n)) (test : ↥(couponSetChoices n k) → Bool) :
    testGap (povmRecordLaw M _ (paddedPACCopies_density q S D))
        (povmRecordLaw M _ (paddedPACCopies_density q T D)) test ≤
      Real.sqrt (1 - (Inner (paddedPACCopies (t := t) S D) (paddedPACCopies T D)).re ^ 2) := by
  refine (testGap_le _ _ _).trans ((measured_tv_le M _ _ _ _).trans ?_)
  let A := outerProduct (paddedPACCopies (t := t) S D)
  let B := outerProduct (paddedPACCopies (t := t) T D)
  have h : A.submatrix q q - B.submatrix q q = (A - B).submatrix q q := by ext i j; rfl
  change (A.submatrix q q - B.submatrix q q).traceNorm / 2 ≤ _
  rw [h, traceNorm_submatrix_equiv]
  exact pure_trace_distance_le_re_inner _ _ (normalized_paddedPACCopies S D)
    (normalized_paddedPACCopies T D)

/-- Any learner on two concepts with a common and a differing label needs enough copies for
the squared overlap on the hard realizable distribution to fall below four times its error. -/
theorem paddedPAC_confidence_overlap {n p t d k : ℕ} [NeZero p]
    (q : Fin d ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) d)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) (hd : δ ≤ 1 / 2)
    (hPAC : IsPaddedProperPAC q M ε δ) (S T : ↥(couponSetChoices n k))
    (x y : Fin n × ZMod p) (hcommon : paddedPACConcept S.val x = paddedPACConcept T.val x)
    (hdiff : paddedPACConcept S.val y ≠ paddedPACConcept T.val y) :
    ((1 - 2 * ε) ^ t) ^ 2 ≤ 4 * δ := by
  classical
  have hxy : x ≠ y := fun h => hdiff (by simpa only [h] using hcommon)
  let D := pacTwoPointLaw x y (2 * ε) (by positivity) (by linarith)
  have hy : ε < D.prob y := by
    change ε < (if y = x then 1 - 2 * ε else 0) + (if y = y then 2 * ε else 0)
    rw [ite_eq_right hxy.symm, ite_eq_left rfl, zero_add]
    linarith
  have ha : (∑ z, if paddedPACConcept S.val z = paddedPACConcept T.val z then D.prob z else 0) =
      1 - 2 * ε := by
    have hterm (z : Fin n × ZMod p) :
        (if paddedPACConcept S.val z = paddedPACConcept T.val z then D.prob z else 0) =
          if z = x then 1 - 2 * ε else 0 := by
      by_cases hx : z = x
      · subst z
        simp [D, pacTwoPointLaw, hcommon, hxy]
      · by_cases hz : z = y
        · subst z
          simp [hdiff, hxy.symm]
        · simp [D, pacTwoPointLaw, hx, hz]
    simp_rw [hterm]
    simp [Finset.sum_ite_eq']
  have hgap := (paddedPAC_testGap_ge_of_two_labels q M hPAC D S T y hy hdiff).trans
    (paddedPAC_testGap_le_inner q M D S.val T.val _)
  rw [paddedPACCopies_inner_eq, ha] at hgap
  have hbase : 0 ≤ 1 - 2 * ε := by linarith
  have hpower : (1 - 2 * ε) ^ t ≤ 1 := pow_le_one₀ hbase (by linarith)
  have hsq : ((1 - 2 * ε) ^ t) ^ 2 ≤ 1 := by
    simpa only [one_pow] using (sq_le_sq₀ (pow_nonneg hbase t) zero_le_one).mpr hpower
  have hq := (sq_le_sq₀ (by linarith : 0 ≤ 1 - 2 * δ) (Real.sqrt_nonneg _)).mpr hgap
  rw [Real.sq_sqrt (sub_nonneg.mpr hsq)] at hq
  nlinarith [sq_nonneg δ]

/-- Turn the squared-overlap bound into an explicit logarithmic confidence lower bound. -/
theorem paddedPAC_confidence_log_bound {t : ℕ} {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4)
    (hδ : 0 < δ) (hd : δ ≤ 1 / 16) (hmass : ((1 - 2 * ε) ^ t) ^ 2 ≤ 4 * δ) :
    Real.log (1 / δ) / (16 * ε) ≤ (t : ℝ) := by
  have hbase : 0 < 1 - 2 * ε := by linarith
  have hlog := Real.log_le_log (pow_pos (pow_pos hbase t) 2) hmass
  rw [Real.log_pow, Real.log_pow, Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hδ.ne'] at hlog
  push_cast at hlog
  have hdlog : Real.log δ ≤ - (2 * Real.log 4) := by
    have h := Real.log_le_log hδ (show δ ≤ ((4 : ℝ) ^ 2)⁻¹ by norm_num; exact hd)
    rw [Real.log_inv, Real.log_pow] at h
    simpa only [Nat.cast_ofNat] using h
  have hinv : (1 - 2 * ε)⁻¹ - 1 ≤ 4 * ε := by
    apply sub_le_iff_le_add.mpr
    rw [inv_eq_one_div, div_le_iff₀ hbase]
    nlinarith [mul_nonneg hε.le (show 0 ≤ 1 - 4 * ε by linarith)]
  have hlogbase := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase)
  rw [Real.log_inv] at hlogbase
  have hmul := mul_le_mul_of_nonneg_left (hlogbase.trans hinv) (Nat.cast_nonneg t)
  rw [div_le_iff₀ (by positivity), one_div, Real.log_inv]
  linarith

/-- Two proper padded concepts agree on a common coupon and disagree on a second coupon. -/
theorem paddedPAC_two_point_concepts {k d p : ℕ} [NeZero p] (hk : 2 ≤ k) (hd : 1 ≤ d) :
    ∃ (S T : ↥(couponSetChoices (k + d) k)) (x y : Fin (k + d) × ZMod p),
      paddedPACConcept S.val x = paddedPACConcept T.val x ∧
      paddedPACConcept S.val y ≠ paddedPACConcept T.val y := by
  classical
  let U := (univ : Finset (Fin k)).map (Fin.castLEEmb (by omega : k ≤ k + d))
  let i : Fin (k + d) := ⟨0, by omega⟩
  let j : Fin (k + d) := ⟨1, by omega⟩
  let z : Fin (k + d) := ⟨k, by omega⟩
  have hU : U.card = k := by simp [U]
  have hmem (a : Fin (k + d)) : a ∈ U ↔ a.val < k := by
    constructor
    · intro ha
      obtain ⟨b, _, rfl⟩ := mem_map.mp ha
      exact b.isLt
    · intro ha
      exact mem_map.mpr ⟨⟨a.val, ha⟩, mem_univ _, Fin.ext rfl⟩
  have hi : i ∈ U := (hmem i).mpr (by change 0 < k; omega)
  have hj : j ∈ U := (hmem j).mpr (by change 1 < k; omega)
  have hz : z ∉ U := fun hz => Nat.lt_irrefl k ((hmem z).mp hz)
  have hij : i ≠ j := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)
  have hiz : i ≠ z := fun h => (by omega : (0 : ℕ) ≠ k) (congrArg Fin.val h)
  have hjz : j ≠ z := fun h => (by omega : (1 : ℕ) ≠ k) (congrArg Fin.val h)
  let V := insert z (U.erase j)
  have hV : V.card = k := by
    rw [show V = insert z (U.erase j) from rfl,
      card_insert_of_notMem (fun h => hz (mem_erase.mp h).2), card_erase_of_mem hj, hU]
    omega
  have hiV : i ∈ V := by simp [V, hiz, hij, hi]
  have hjV : j ∉ V := by simp [V, hjz]
  refine ⟨⟨U, mem_couponSetChoices.mpr hU⟩, ⟨V, mem_couponSetChoices.mpr hV⟩,
    (i, 0), (j, 0), ?_, ?_⟩ <;> simp [paddedPACConcept, hi, hiV, hj, hjV]

/-- The fixed padded concept class also incurs the logarithmic confidence term. -/
theorem paddedPAC_confidence_lower_bound {k d p t D : ℕ} [NeZero p] (hk : 2 ≤ k) (hd : 1 ≤ d)
    (q : Fin D ≃ PACBasis (k + d) p t) (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 4) (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16)
    (hPAC : IsPaddedProperPAC q M ε δ) : Real.log (1 / δ) / (16 * ε) ≤ (t : ℝ) := by
  obtain ⟨S, T, x, y, hcommon, hdiff⟩ := paddedPAC_two_point_concepts (p := p) hk hd
  exact paddedPAC_confidence_log_bound hε he hδ hδ16
    (paddedPAC_confidence_overlap q M hε he (by linarith) hPAC S T x y hcommon hdiff)

/-- The leading and confidence terms hold simultaneously for the same padded family, with
explicit constants and parameters. -/
theorem paddedPAC_two_term_lower_bound {d p t D : ℕ} [NeZero p] (hd : 5 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 484) (hδ : 0 < δ) (hδ16 : δ ≤ 1 / 16) :
    let k := corollary43CouponCount d ε
    let l := Nat.floor (ε * (k : ℝ))
    ∀ (q : Fin D ≃ PACBasis (k + d) p t), corollary43PaddingTarget k l ≤ (p : ℝ) →
      ∀ (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D), IsPaddedProperPAC q M ε δ →
        ((d : ℝ) * Real.log (1 / ε) + Real.log (1 / δ)) / (32 * ε) ≤ (t : ℝ) := by
  intro k l q hp M hPAC
  have hk2 : 2 ≤ k := by
    have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
    have hquot : (2 : ℝ) ≤ (d : ℝ) / (5 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hkc : (2 : ℝ) ≤ (k : ℝ) := hquot.trans (Nat.le_ceil _)
    exact_mod_cast hkc
  have hleft := (corollary43_log_rate (d := d) hε he).trans
    (paddedPAC_lower_bound_corollary43 hd hε (by linarith) (by linarith) q hp M hPAC)
  have hright := paddedPAC_confidence_lower_bound hk2 (by omega) q M hε (by linarith) hδ hδ16 hPAC
  rw [div_mul_eq_mul_div] at hleft
  apply (div_le_iff₀ (by positivity)).mpr
  have hA := (div_le_iff₀ (by positivity : 0 < 10 * ε)).mp hleft
  have hB := (div_le_iff₀ (by positivity : 0 < 16 * ε)).mp hright
  nlinarith [mul_nonneg hε.le (Nat.cast_nonneg t : 0 ≤ (t : ℝ))]


end QatlibQuantumMachineLearning.Papers.ProperQPAC24
