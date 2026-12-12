module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.RestrictedCouponUniverse

/-!
# Proper quantum PAC learning of padded coupon concepts

The realizable labeled examples use the finite distribution on the input domain and a fixed
size-`k` hidden set. The coupon problem is the specialization to the uniform graph of a fixed
padding function, with a constant label qubit added to every copy (Lemma 4.2).
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset Matrix
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

/-- One basis state per input and label, and one register per sample. -/
abbrev PACBasis (n p t : ℕ) := Fin t → ((Fin n × ZMod p) × Bool)

/-- The padding-independent Boolean concept of a size-`k` hypothesis. -/
def paddedPACConcept {n p : ℕ} (S : Finset (Fin n)) (x : Fin n × ZMod p) : Bool :=
  decide (x.1 ∈ S)

/-- The joint law of a realizable input and its deterministic label. -/
noncomputable def paddedPACExampleLaw {n p : ℕ} [NeZero p] (S : Finset (Fin n))
    (D : FinDist (Fin n × ZMod p)) : FinDist ((Fin n × ZMod p) × Bool) where
  prob a := if a.2 = paddedPACConcept S a.1 then D.prob a.1 else 0
  nonneg a := by split_ifs <;> simp [D.nonneg]
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_ite_eq', D.sum_one]

/-- The tensor of independent quantum examples with square-root amplitudes. -/
noncomputable def paddedPACCopies {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (D : FinDist (Fin n × ZMod p)) (a : PACBasis n p t) : ℂ :=
  ∏ r, (Real.sqrt ((paddedPACExampleLaw S D).prob (a r)) : ℂ)

/-- The quantum example oracle produces a normalized state on every realizable law. -/
theorem normalized_paddedPACCopies {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (D : FinDist (Fin n × ZMod p)) : Normalized (paddedPACCopies (t := t) S D) := by
  unfold Normalized
  calc
    _ = ∑ a : PACBasis n p t, (paddedPACExampleLaw S D).probOf a := by
      apply sum_congr rfl
      intro a _
      rw [paddedPACCopies, FinDist.probOf, norm_prod, ← Finset.prod_pow]
      apply prod_congr rfl
      intro r _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt ((paddedPACExampleLaw S D).nonneg _)]
    _ = 1 := (paddedPACExampleLaw S D).sum_probOf t

/-- A PAC tensor input is the pure-state density operator in the POVM coordinates. -/
theorem paddedPACCopies_density {n p t d : ℕ} [NeZero p] (q : Fin d ≃ PACBasis n p t)
    (S : Finset (Fin n)) (D : FinDist (Fin n × ZMod p)) :
    IsDensityOperator ((outerProduct (paddedPACCopies S D)).submatrix q q) := by
  have h := Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_density
    (normalized_paddedPACCopies (t := t) S D)
  exact ⟨h.1.submatrix q, by rw [Matrix.trace_submatrix]; exact h.2⟩

/-- The error probability of one size-`k` hypothesis against the hidden concept. -/
noncomputable def paddedPACError {n p : ℕ} [NeZero p] (D : FinDist (Fin n × ZMod p))
    (S G : Finset (Fin n)) : ℝ :=
  ∑ x, if paddedPACConcept S x = paddedPACConcept G x then 0 else D.prob x

/-- The PAC success probability under one realizable law and a fixed hidden concept. -/
noncomputable def paddedPACSuccess {n p t d k : ℕ} [NeZero p]
    (q : Fin d ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) d) (ε : ℝ)
    (S : Finset (Fin n)) (D : FinDist (Fin n × ZMod p)) : ℝ := by
  classical
  exact ∑ G with paddedPACError D S G.val ≤ ε,
    (povmRecordLaw M _ (paddedPACCopies_density q S D)).prob G

/-- A proper learner succeeds for every concept in the class and every realizable input law. -/
def IsPaddedProperPAC {n p t d k : ℕ} [NeZero p]
    (q : Fin d ≃ PACBasis n p t) (M : FinitePOVM (↥(couponSetChoices n k)) d) (ε δ : ℝ) : Prop :=
  ∀ (S : ↥(couponSetChoices n k)) (D : FinDist (Fin n × ZMod p)),
    1 - δ ≤ paddedPACSuccess q M ε S.val D

/-- The uniform law on the graph of the hidden padding function over the hidden set. -/
noncomputable def paddedCouponGraphLaw {n p : ℕ} [NeZero p] (S : Finset (Fin n))
    (hS : S.Nonempty) (f : Fin n → ZMod p) : FinDist (Fin n × ZMod p) where
  prob x := if x.1 ∈ S ∧ x.2 = f x.1 then (S.card : ℝ)⁻¹ else 0
  nonneg x := by split_ifs <;> positivity
  sum_one := by
    rw [Fintype.sum_prod_type]
    have h (i : Fin n) : (∑ x : ZMod p, if i ∈ S ∧ x = f i then (S.card : ℝ)⁻¹ else 0) =
        if i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
      by_cases hi : i ∈ S <;> simp [hi, Finset.sum_ite_eq']
    simp_rw [h]
    rw [Fintype.sum_ite_mem]
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
    simp [nsmul_eq_mul, hcard]

/-- On the coupon graph, the PAC error counts missing hidden coupons. -/
theorem paddedPACError_graph {n p : ℕ} [NeZero p] (S G : Finset (Fin n))
    (hS : S.Nonempty) (f : Fin n → ZMod p) :
    paddedPACError (paddedCouponGraphLaw S hS f) S G = ((S \ G).card : ℝ) / S.card := by
  classical
  rw [paddedPACError, Fintype.sum_prod_type]
  have h (i : Fin n) : (∑ x : ZMod p, if paddedPACConcept S (i, x) = paddedPACConcept G (i, x)
      then 0 else (paddedCouponGraphLaw S hS f).prob (i, x)) =
      if i ∈ S \ G then (S.card : ℝ)⁻¹ else 0 := by
    by_cases hi : i ∈ S <;> by_cases hg : i ∈ G <;>
      simp [paddedPACConcept, paddedCouponGraphLaw, hi, hg, mem_sdiff, Finset.sum_ite_eq']
  simp_rw [h]
  rw [Fintype.sum_ite_mem]
  simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The isometric coordinate injection that adds the true label at every position. -/
def appendCouponLabels {n p t : ℕ} : PadBasis n p t ↪ PACBasis n p t where
  toFun a r := ((a.1 r, a.2 r), true)
  inj' := by
    intro a b h
    exact Prod.ext (funext fun r => congrArg (fun w : PACBasis n p t => (w r).1.1) h)
      (funext fun r => congrArg (fun w : PACBasis n p t => (w r).1.2) h)

/-- Appending true labels to a padded coupon sample gives the PAC graph sample amplitude. -/
theorem paddedPACCopies_graph_on_embedding {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (hS : S.Nonempty) (f : Fin n → ZMod p) (a : PadBasis n p t) :
    paddedPACCopies S (paddedCouponGraphLaw S hS f) (appendCouponLabels a) = paddedCopies S f a := by
  unfold paddedPACCopies paddedCopies
  apply prod_congr rfl
  intro r _
  by_cases hi : a.1 r ∈ S <;> by_cases hx : a.2 r = f (a.1 r) <;>
    simp [appendCouponLabels, paddedPACConcept, paddedPACExampleLaw, paddedCouponGraphLaw,
      paddedSample, copyAmplitude, hi, hx, Real.sqrt_inv, Complex.ofReal_inv]

/-- For the coupon graph, any PAC basis word carrying a false label has zero amplitude. -/
theorem paddedPACCopies_graph_zero_outside {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (hS : S.Nonempty) (f : Fin n → ZMod p) (a : PACBasis n p t)
    (ha : a ∉ Set.range (@appendCouponLabels n p t)) :
    paddedPACCopies S (paddedCouponGraphLaw S hS f) a = 0 := by
  have hn : ¬ ∀ r : Fin t, (a r).2 = true := by
    intro h
    exact ha ⟨(fun r => (a r).1.1, fun r => (a r).1.2),
      funext fun r => Prod.ext rfl (h r).symm⟩
  obtain ⟨r, hr⟩ := not_forall.mp hn
  unfold paddedPACCopies
  apply prod_eq_zero (mem_univ r)
  by_cases hi : (a r).1.1 ∈ S <;>
    simp [paddedPACConcept, paddedPACExampleLaw, paddedCouponGraphLaw, hi, hr]

/-- The appended-label injection in the finite coordinate systems of the two POVMs. -/
def appendCouponLabelsOnFin {n p t d D : ℕ} (e : Fin d ≃ PadBasis n p t)
    (q : Fin D ≃ PACBasis n p t) : Fin d ↪ Fin D :=
  e.toEmbedding.trans (appendCouponLabels.trans q.symm.toEmbedding)

/-- Compressing the PAC measurement along the label injection preserves each Born probability. -/
theorem paddedPACGraph_readout_eq {n p t d D k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (q : Fin D ≃ PACBasis n p t)
    (M : FinitePOVM (↥(couponSetChoices n k)) D) (S : Finset (Fin n)) (hS : S.Nonempty)
    (f : Fin n → ZMod p) (G : ↥(couponSetChoices n k)) :
    (povmRecordLaw M _ (paddedPACCopies_density q S (paddedCouponGraphLaw S hS f))).prob G =
      (povmRecordLaw (compressCouponPOVM (appendCouponLabelsOnFin e q) M) _
        (paddedCopies_density_on_fin e S hS f)).prob G := by
  let j := appendCouponLabelsOnFin e q
  let v := paddedPACCopies (t := t) S (paddedCouponGraphLaw S hS f)
  let A : Operator D := (outerProduct v).submatrix q q
  have hj (x : Fin d) : q (j x) = appendCouponLabels (e x) := q.apply_symm_apply _
  have hrange (x : Fin D) (hx : q x ∈ Set.range (@appendCouponLabels n p t)) : x ∈ Set.range j := by
    obtain ⟨y, hy⟩ := hx
    refine ⟨e.symm y, q.injective ?_⟩
    simpa only [hj, e.apply_symm_apply] using hy
  have hv (x : Fin D) (hx : x ∉ Set.range j) : v (q x) = 0 :=
    paddedPACCopies_graph_zero_outside S hS f _ (fun h => hx (hrange x h))
  have hsupp (x y : Fin D) (h : x ∉ Set.range j ∨ y ∉ Set.range j) : A x y = 0 := by
    rcases h with hx | hy
    · simp [A, Matrix.submatrix_apply, outerProduct_apply, hv x hx]
    · simp [A, Matrix.submatrix_apply, outerProduct_apply, hv y hy]
  have hsub : A.submatrix j j = (outerProduct (paddedCopies S f)).submatrix e e := by
    ext x y
    simp only [A, Matrix.submatrix_apply, outerProduct_apply, hj, v, paddedPACCopies_graph_on_embedding]
  rw [povmRecordLaw_prob, povmRecordLaw_prob]
  change ((M.effect G * A).trace).re =
    (((M.effect G).submatrix j j * (outerProduct (paddedCopies S f)).submatrix e e).trace).re
  rw [trace_mul_submatrix_supported j (M.effect G) A hsupp, hsub]

/-- Lemma 4.2 in the finite POVM model: the compressed learner solves the padded coupon
problem on every hidden set and padding function with the same sample count. -/
theorem lemma42_properPAC_quantum_reduction {n p t d D k : ℕ} [NeZero p] (hk : 0 < k)
    (e : Fin d ≃ PadBasis n p t) (q : Fin D ≃ PACBasis n p t)
    (M : FinitePOVM (↥(couponSetChoices n k)) D) {ε δ : ℝ}
    (hPAC : IsPaddedProperPAC q M ε δ) (S : ↥(couponSetChoices n k)) (f : Fin n → ZMod p) :
    1 - δ ≤ paddedCouponSuccessForPadding e (Nat.floor (ε * (k : ℝ))) S.val
      (couponChoice_nonempty hk S) f (compressCouponPOVM (appendCouponLabelsOnFin e q) M) := by
  classical
  let hS := couponChoice_nonempty hk S
  refine (hPAC S (paddedCouponGraphLaw S.val hS f)).trans ?_
  unfold paddedPACSuccess paddedCouponSuccessForPadding
  simp_rw [paddedPACGraph_readout_eq e q M S.val hS f]
  apply sum_le_sum_of_subset_of_nonneg
  · intro G hG
    simp only [mem_filter, mem_univ, true_and, paddedPACError_graph, paddedCouponTest,
      decide_eq_true_eq] at hG ⊢
    have hs : S.val.card = k := mem_couponSetChoices.mp S.property
    have hg : G.val.card = k := mem_couponSetChoices.mp G.property
    exact (lemma42_proper_pac_to_qpcc_reduction hk S.val G.val hs hg
      (by simpa only [hs] using hG)).2
  · exact fun G _ _ => (povmRecordLaw (compressCouponPOVM (appendCouponLabelsOnFin e q) M) _
      (paddedCopies_density_on_fin e S.val hS f)).nonneg G

/-- The PAC graph reduction transfers the real-power padding bound of Theorem 1.4. -/
theorem properPAC_qpcc_lower_bound {n p t D k : ℕ} [NeZero p]
    (q : Fin D ≃ PACBasis n p t) (hk : 0 < k) {ε δ : ℝ}
    (hn : k + 5 * Nat.floor (ε * (k : ℝ)) ≤ n) (hm : 1 ≤ Nat.floor (ε * (k : ℝ)))
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hp : (k : ℝ) ^ qpccLowerBound k (Nat.floor (ε * (k : ℝ))) δ / δ ^ 2 ≤ p)
    (M : FinitePOVM (↥(couponSetChoices n k)) D) (hPAC : IsPaddedProperPAC q M ε δ) :
    qpccLowerBound k (Nat.floor (ε * (k : ℝ))) δ ≤ (t : ℝ) := by
  classical
  let e : Fin (Fintype.card (PadBasis n p t)) ≃ PadBasis n p t := (Fintype.equivFin _).symm
  exact paddedQuantumCoupon_lower_bound_of_pointwise_success e hn hk hm hδ hδ4 hp
    (compressCouponPOVM (appendCouponLabelsOnFin e q) M) (lemma42_properPAC_quantum_reduction hk e q M hPAC)

/-- The rounded coupon count for the Corollary 4.3 concept class. -/
noncomputable def corollary43CouponCount (d : ℕ) (ε : ℝ) : ℕ := Nat.ceil ((d : ℝ) / (5 * ε))

/-- The paper's padding target for a concept class independent of the failure probability. -/
noncomputable def corollary43PaddingTarget (k l : ℕ) : ℝ :=
  64 * (k : ℝ) ^ ((k : ℝ) * Real.log (((k : ℝ) + 1) / (10 * (l : ℝ) + 1)))

/-- A positive natural padding length can meet the fixed target. -/
theorem exists_corollary43Padding (k l : ℕ) :
    ∃ p : ℕ, 0 < p ∧ corollary43PaddingTarget k l ≤ (p : ℝ) := by
  refine ⟨Nat.ceil (corollary43PaddingTarget k l) + 1, Nat.succ_pos _, ?_⟩
  exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)

/-- The original padding target suffices at fixed failure probability `1/8`. -/
theorem corollary43Padding_suffices {k l p : ℕ} (hk : 1 ≤ k)
    (hp : corollary43PaddingTarget k l ≤ (p : ℝ)) :
    (k : ℝ) ^ qpccLowerBound k l (1 / 8) / (1 / 8 : ℝ) ^ 2 ≤ p := by
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : Real.log (1 - 4 * (1 / 8 : ℝ)) ≤ 0 :=
    Real.log_nonpos (by norm_num) (by norm_num)
  have hpow : (k : ℝ) ^ qpccLowerBound k l (1 / 8) ≤
      (k : ℝ) ^ ((k : ℝ) * Real.log (((k : ℝ) + 1) / (10 * (l : ℝ) + 1))) := by
    apply Real.rpow_le_rpow_of_exponent_le hk1
    unfold qpccLowerBound
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hlog]
  calc
    _ ≤ (k : ℝ) ^ ((k : ℝ) * Real.log (((k : ℝ) + 1) / (10 * (l : ℝ) + 1))) /
          (1 / 8 : ℝ) ^ 2 := div_le_div_of_nonneg_right hpow (by norm_num)
    _ = corollary43PaddingTarget k l := by unfold corollary43PaddingTarget; ring
    _ ≤ p := hp

/-- Corollary 4.3 with an explicit leading term and the paper's fixed padding target. -/
theorem paddedPAC_lower_bound_corollary43 {d p t D : ℕ} [NeZero p] (hd : 5 ≤ d)
    {ε δ : ℝ} (hε : 0 < ε) (hε40 : ε ≤ 1 / 40) (hδ8 : δ ≤ 1 / 8) :
    let k := corollary43CouponCount d ε
    let l := Nat.floor (ε * (k : ℝ))
    ∀ (q : Fin D ≃ PACBasis (k + d) p t), corollary43PaddingTarget k l ≤ (p : ℝ) →
      ∀ (M : FinitePOVM (↥(couponSetChoices (k + d) k)) D), IsPaddedProperPAC q M ε δ →
        ((d : ℝ) / (5 * ε)) * Real.log (1 / (22 * ε)) ≤ (t : ℝ) := by
  intro k l q hp M hPAC
  obtain ⟨hk, hl, hdim, hleading⟩ :=
    corollary43_proper_pac_explicit_omega hd hε hε40 (le_refl (1 / 8 : ℝ))
  change 1 ≤ k at hk
  change 1 ≤ l at hl
  change 5 * l ≤ d at hdim
  change _ ≤ qpccLowerBound k l (1 / 8) at hleading
  have hpac8 : IsPaddedProperPAC q M ε (1 / 8) := by
    intro S P
    exact (by linarith : (1 : ℝ) - 1 / 8 ≤ 1 - δ).trans (hPAC S P)
  apply hleading.trans
  exact properPAC_qpcc_lower_bound q hk (by change k + 5 * l ≤ k + d; omega) hl
    (by norm_num) (by norm_num) (corollary43Padding_suffices hk hp) M hpac8

/-- A uniform coefficient for the usual `d/ε * log(1/ε)` rate at small error. -/
theorem corollary43_log_rate {d : ℕ} {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1 / 484) :
    ((d : ℝ) / (10 * ε)) * Real.log (1 / ε) ≤
      ((d : ℝ) / (5 * ε)) * Real.log (1 / (22 * ε)) := by
  have hlog : Real.log ((22 : ℝ) ^ 2) ≤ Real.log (1 / ε) := by
    apply Real.log_le_log (by positivity)
    rw [le_div_iff₀ hε]
    norm_num
    linarith
  rw [Real.log_pow] at hlog
  have harg : 1 / (22 * ε) = (1 / ε) / 22 := by
    rw [div_div, mul_comm ε]
  rw [harg, Real.log_div (div_ne_zero one_ne_zero hε.ne') (by norm_num : (22 : ℝ) ≠ 0)]
  have hhalf : Real.log (1 / ε) / 2 ≤ Real.log (1 / ε) - Real.log 22 := by
    push_cast at hlog
    linarith
  have hscale : (d : ℝ) / (10 * ε) = ((d : ℝ) / (5 * ε)) / 2 := by
    rw [div_div, show 5 * ε * 2 = 10 * ε by ring]
  calc
    _ = ((d : ℝ) / (5 * ε)) * (Real.log (1 / ε) / 2) := by
      rw [hscale, div_mul_eq_mul_div, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hhalf (by positivity)

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
