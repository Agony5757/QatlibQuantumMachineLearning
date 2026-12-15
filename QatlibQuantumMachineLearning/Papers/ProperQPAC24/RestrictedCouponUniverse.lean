module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponLearner
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.ForMathlib.PseudoInverse

/-!
# Restricting the coupon universe in Theorem 1.4

The reduction in §4.2 of arXiv:2403.03295v1 uses a fixed prefix of the coupon register.
On hidden sets supported in that prefix, the padded sample ensemble is supported on the
corresponding tensor subspace. The measurement compresses to this subspace, and a guess can be
filled to size `k` using prefix labels without losing any correctly guessed coupon.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Foundations.PPTMatrix.OperatorCones (psqrt conjTranspose_psqrt_mul_psqrt)
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open scoped ComplexOrder

/-- The retained coupons fit in a size-`k` set of the subuniverse. -/
theorem exists_restrictedCouponGuess {a n k : ℕ} (hk : k ≤ a) (i : Fin a ↪ Fin n)
    (G : Finset (Fin n)) (hG : G.card = k) :
    ∃ H : Finset (Fin a), (∀ x, i x ∈ G → x ∈ H) ∧ H.card = k := by
  let pre := Finset.univ.filter fun x => i x ∈ G
  have hsub : pre.map i ⊆ G := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact (Finset.mem_filter.mp hy).2
  have hpre : pre.card ≤ k := by
    simpa only [Finset.card_map, hG] using Finset.card_le_card hsub
  obtain ⟨H, hH, hcard⟩ := Finset.exists_superset_card_eq hpre (by simpa using hk)
  exact ⟨H, fun x hx => hH (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩), hcard⟩

/-- Keep the guesses inside the subuniverse and fill the remaining slots with its labels. -/
noncomputable def restrictCouponGuess {a n k : ℕ} (hk : k ≤ a) (i : Fin a ↪ Fin n)
    (G : Finset (Fin n)) (hG : G.card = k) : Finset (Fin a) :=
  (exists_restrictedCouponGuess hk i G hG).choose

/-- Restriction preserves the size of the guess. -/
theorem restrictCouponGuess_card {a n k : ℕ} (hk : k ≤ a) (i : Fin a ↪ Fin n)
    (G : Finset (Fin n)) (hG : G.card = k) : (restrictCouponGuess hk i G hG).card = k :=
  (exists_restrictedCouponGuess hk i G hG).choose_spec.2

/-- One restricted guess works for all size-`k` sets in the subuniverse. -/
theorem restrictCouponGuess_mismatches_le {a n k : ℕ} (hk : k ≤ a) (i : Fin a ↪ Fin n)
    (G : Finset (Fin n)) (hG : G.card = k) (S : Finset (Fin a)) (hS : S.card = k) :
    (restrictCouponGuess hk i G hG \ S).card ≤ (G \ S.map i).card := by
  let H := restrictCouponGuess hk i G hG
  have hH : H.card = k := restrictCouponGuess_card hk i G hG
  have hkeep (x : Fin a) (hx : i x ∈ G) : x ∈ H :=
    (exists_restrictedCouponGuess hk i G hG).choose_spec.1 x hx
  have hsub : (S \ H).map i ⊆ S.map i \ G := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨hyS, hyH⟩ := Finset.mem_sdiff.mp hy
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨y, hyS, rfl⟩, fun h => hyH (hkeep y h)⟩
  have hmiss := Finset.card_le_card hsub
  rw [Finset.card_map] at hmiss
  have h₁ := Finset.card_sdiff_add_card_inter S H
  have h₂ := Finset.card_sdiff_add_card_inter H S
  have h₃ := Finset.card_sdiff_add_card_inter (S.map i) G
  have h₄ := Finset.card_sdiff_add_card_inter G (S.map i)
  rw [Finset.inter_comm S H, hS] at h₁
  rw [Finset.inter_comm (S.map i) G, Finset.card_map, hS] at h₃
  change (H \ S).card ≤ _
  omega

/-- The coordinate embedding on the tensor power acts on each coupon register and leaves
all padding registers in place. -/
def paddedBasisEmbedding {a n p t : ℕ} (i : Fin a ↪ Fin n) :
    PadBasis a p t ↪ PadBasis n p t where
  toFun x := (i ∘ x.1, x.2)
  inj' := by
    intro x y h
    exact Prod.ext (funext fun r => i.injective (congrFun (congrArg Prod.fst h) r))
      (congrArg (fun z : PadBasis n p t => z.2) h)

/-- Tensor amplitudes on the subspace use the restriction of the padding function. -/
theorem paddedCopies_on_embedding {a n p t : ℕ} [NeZero p] (i : Fin a ↪ Fin n)
    (S : Finset (Fin a)) (f : Fin n → ZMod p) (x : PadBasis a p t) :
    paddedCopies (S.map i) f (paddedBasisEmbedding i x) = paddedCopies S (f ∘ i) x := by
  have hmem (r : Fin t) : i (x.1 r) ∈ S.map i ↔ x.1 r ∈ S := Finset.mem_map' i
  simp only [paddedCopies_apply, paddedBasisEmbedding, Function.Embedding.coeFn_mk,
    Function.comp_apply, Finset.card_map, hmem]
  rfl

private theorem paddedCopies_zero_outside {a n p t : ℕ} [NeZero p] (i : Fin a ↪ Fin n)
    (S : Finset (Fin a)) (f : Fin n → ZMod p) {x : PadBasis n p t}
    (hx : x ∉ Set.range (paddedBasisEmbedding i)) : paddedCopies (S.map i) f x = 0 := by
  classical
  rw [paddedCopies_apply, ite_eq_right]
  intro h
  have hpre (r : Fin t) : ∃ u : Fin a, i u = x.1 r := by
    obtain ⟨u, _, hu⟩ := Finset.mem_map.mp (h.1 r)
    exact ⟨u, hu⟩
  choose u hu using hpre
  exact hx ⟨(u, x.2), Prod.ext (funext hu) rfl⟩

/-- Entries of the ensemble vanish if either tensor basis index lies outside the subspace. -/
theorem paddedEnsemble_zero_outside {a n p t : ℕ} [NeZero p] (i : Fin a ↪ Fin n)
    (S : Finset (Fin a)) {x y : PadBasis n p t}
    (hxy : x ∉ Set.range (paddedBasisEmbedding i) ∨ y ∉ Set.range (paddedBasisEmbedding i)) :
    paddedEnsemble (S.map i) x y = 0 := by
  classical
  rcases hxy with hx | hy
  · simp [paddedEnsemble, Matrix.sum_apply, outerProduct_apply,
      paddedCopies_zero_outside i S _ hx]
  · simp [paddedEnsemble, Matrix.sum_apply, outerProduct_apply,
      paddedCopies_zero_outside i S _ hy]

private def splitPaddingFunction (a b p : ℕ) :
    (Fin (a + b) → ZMod p) ≃ (Fin a → ZMod p) × (Fin b → ZMod p) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl (ZMod p))).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) (ZMod p))

private theorem sum_restricted_padding {a b p : ℕ} [NeZero p] (F : (Fin a → ZMod p) → ℂ) :
    (∑ f : Fin (a + b) → ZMod p, F (f ∘ Fin.castAddEmb b)) =
      (p : ℂ) ^ b * ∑ g : Fin a → ZMod p, F g := by
  classical
  calc
    _ = ∑ fg : (Fin a → ZMod p) × (Fin b → ZMod p), F fg.1 :=
      Fintype.sum_equiv (splitPaddingFunction a b p) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp [ZMod.card, nsmul_eq_mul]

/-- Averaging the padding on unused coupon labels leaves the original ensemble on the prefix. -/
theorem paddedEnsemble_submatrix_prefix {a b p t : ℕ} [NeZero p] (S : Finset (Fin a)) :
    (paddedEnsemble (p := p) (t := t) (S.map (Fin.castAddEmb b))).submatrix
        (paddedBasisEmbedding (Fin.castAddEmb b)) (paddedBasisEmbedding (Fin.castAddEmb b)) =
      paddedEnsemble S := by
  classical
  ext x y
  simp only [Matrix.submatrix_apply, paddedEnsemble, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul, outerProduct_apply, paddedCopies_on_embedding]
  rw [sum_restricted_padding (fun g => paddedCopies S g x * starRingEnd ℂ (paddedCopies S g y)),
    ← mul_assoc, pow_add, mul_inv]
  have hp : (p : ℂ) ^ b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))
  rw [mul_assoc ((p : ℂ) ^ a)⁻¹ ((p : ℂ) ^ b)⁻¹, inv_mul_cancel₀ hp, mul_one]

/-- A positive family of effects summing to the identity gives a Qatlib finite POVM. -/
noncomputable def couponPOVMOfPositive {d : ℕ} {O : Type} [Fintype O]
    (A : O → Operator d) (hA : ∀ o, (A o).PosSemidef) (hsum : ∑ o, A o = 1) : FinitePOVM O d where
  effect := A
  effect_sum := hsum
  weight := fun _ => 1
  weight_nonneg := fun _ => zero_le_one
  factor := fun o => psqrt (A o)
  effect_eq_factor o := by
    simpa using (conjTranspose_psqrt_mul_psqrt (hA o)).symm

/-- Compression along a coordinate inclusion preserves positivity and POVM completeness. -/
noncomputable def compressCouponPOVM {d D : ℕ} {O : Type} [Fintype O]
    (j : Fin d ↪ Fin D) (E : FinitePOVM O D) : FinitePOVM O d :=
  couponPOVMOfPositive (fun o => (E.effect o).submatrix j j)
    (fun o => (E.effect_posSemidef o).submatrix j) (by
      ext x y
      have h := congrArg (fun A : Operator D => A (j x) (j y)) E.effect_sum
      simpa only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.one_apply,
        j.injective.eq_iff] using h)

/-- Born traces of a supported matrix depend only on the compression of the effect. -/
theorem trace_mul_submatrix_supported {I J : Type} [Fintype I] [Fintype J]
    (j : I ↪ J) (E A : Matrix J J ℂ)
    (hA : ∀ x y, x ∉ Set.range j ∨ y ∉ Set.range j → A x y = 0) :
    (E * A).trace = (E.submatrix j j * A.submatrix j j).trace := by
  classical
  let R : Finset J := Finset.univ.map j
  have hR (x : J) : x ∈ R ↔ x ∈ Set.range j := by simp [R, Finset.mem_map]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply]
  calc
    _ = ∑ x ∈ R, ∑ y : J, E x y * A y x := by
      symm
      exact Finset.sum_subset (Finset.subset_univ R) (fun x _ hx => by
        simp only [hR] at hx
        simp [hA _ _ (Or.inr hx)])
    _ = ∑ x ∈ R, ∑ y ∈ R, E x y * A y x := by
      apply Finset.sum_congr rfl
      intro x _
      symm
      exact Finset.sum_subset (Finset.subset_univ R) (fun y _ hy => by
        simp only [hR] at hy
        rw [hA _ _ (Or.inl hy), mul_zero])
    _ = _ := by simp only [R, Finset.sum_map]

/-- The tensor-basis embedding in the finite coordinates of two POVMs. -/
def paddedMeasurementEmbedding {a n p t d D : ℕ} (i : Fin a ↪ Fin n)
    (e : Fin d ≃ PadBasis a p t) (E : Fin D ≃ PadBasis n p t) : Fin d ↪ Fin D :=
  e.toEmbedding.trans ((paddedBasisEmbedding i).trans E.symm.toEmbedding)

/-- The compressed readout gives the same outcome law for hidden sets in the prefix. -/
theorem paddedPrefix_readout_prob_eq {a b p t d D : ℕ} [NeZero p] {O : Type} [Fintype O]
    (e : Fin d ≃ PadBasis a p t) (E : Fin D ≃ PadBasis (a + b) p t)
    (fallback : PadBasis a p t) (fallbackBig : PadBasis (a + b) p t)
    (S : Finset (Fin a)) (hS : S.Nonempty) (M : FinitePOVM O D) (o : O) :
    (povmRecordLaw M _ (paddedEnsemble_density_on_fin E fallbackBig
      (S.map (Fin.castAddEmb b)) hS.map)).prob o =
    (povmRecordLaw (compressCouponPOVM (paddedMeasurementEmbedding (Fin.castAddEmb b) e E) M)
      _ (paddedEnsemble_density_on_fin e fallback S hS)).prob o := by
  let i : Fin a ↪ Fin (a + b) := Fin.castAddEmb b
  let j := paddedMeasurementEmbedding i e E
  let A : Operator D := (paddedEnsemble (S.map i)).submatrix E E
  have hj (x : Fin d) : E (j x) = paddedBasisEmbedding i (e x) := E.apply_symm_apply _
  have hrange (x : Fin D) : E x ∈ Set.range (paddedBasisEmbedding i) → x ∈ Set.range j := by
    rintro ⟨y, hy⟩
    refine ⟨e.symm y, E.injective ?_⟩
    simpa only [hj, e.apply_symm_apply] using hy
  have hsupp (x y : Fin D) (h : x ∉ Set.range j ∨ y ∉ Set.range j) : A x y = 0 := by
    apply paddedEnsemble_zero_outside i S
    exact h.imp (fun hx hx' => hx (hrange x hx')) (fun hy hy' => hy (hrange y hy'))
  have hsub : A.submatrix j j = (paddedEnsemble S).submatrix e e := by
    ext x y
    simp only [A, Matrix.submatrix_apply, hj]
    exact congrArg (fun B : Matrix (PadBasis a p t) (PadBasis a p t) ℂ => B (e x) (e y))
      (paddedEnsemble_submatrix_prefix (b := b) S)
  rw [povmRecordLaw_prob, povmRecordLaw_prob]
  change ((M.effect o * A).trace).re =
    (((M.effect o).submatrix j j * (paddedEnsemble S).submatrix e e).trace).re
  rw [trace_mul_submatrix_supported j (M.effect o) A hsupp, hsub]

/-- Group outcomes according to a deterministic classical postprocessing map. -/
noncomputable def relabelCouponPOVM {d : ℕ} {O V : Type} [Fintype O] [Fintype V]
    [DecidableEq V] (f : O → V) (E : FinitePOVM O d) : FinitePOVM V d :=
  couponPOVMOfPositive (fun v => ∑ o, if f o = v then E.effect o else 0)
    (fun v => Matrix.posSemidef_sum _ (fun o _ => by
      split_ifs
      · exact E.effect_posSemidef o
      · exact Matrix.PosSemidef.zero)) (by
      rw [Finset.sum_comm]
      simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using E.effect_sum)

/-- The probability of a relabeled outcome is the sum of probabilities in its fiber. -/
theorem relabelCouponPOVM_prob {d : ℕ} {O V : Type} [Fintype O] [Fintype V]
    [DecidableEq V] (f : O → V) (E : FinitePOVM O d) (A : Operator d)
    (hA : IsDensityOperator A) (v : V) :
    (povmRecordLaw (relabelCouponPOVM f E) A hA).prob v =
      ∑ o, if f o = v then (povmRecordLaw E A hA).prob o else 0 := by
  simp only [povmRecordLaw_prob, relabelCouponPOVM, couponPOVMOfPositive, Finset.sum_mul,
    Matrix.trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro o _
  split_ifs <;> simp

/-- A test on relabeled outcomes has the same probability as its pullback to the old outcomes. -/
theorem relabelCouponPOVM_test {d : ℕ} {O V : Type} [Fintype O] [Fintype V]
    [DecidableEq V] (f : O → V) (E : FinitePOVM O d) (A : Operator d)
    (hA : IsDensityOperator A) (test : V → Bool) :
    (∑ v with test v = true, (povmRecordLaw (relabelCouponPOVM f E) A hA).prob v) =
      ∑ o with test (f o) = true, (povmRecordLaw E A hA).prob o := by
  simp only [relabelCouponPOVM_prob, Finset.sum_filter]
  let P (o : O) := (povmRecordLaw E A hA).prob o
  have h (v : V) :
      (if test v = true then ∑ o, if f o = v then P o else 0 else 0) =
        ∑ o, if f o = v then (if test (f o) = true then P o else 0) else 0 := by
    split_ifs with ht
    · apply Finset.sum_congr rfl
      intro o _
      by_cases hf : f o = v <;> simp [hf, ht]
    · symm
      apply Finset.sum_eq_zero
      intro o _
      by_cases hf : f o = v <;> simp [hf, ht]
  change (∑ v, if test v = true then ∑ o, if f o = v then P o else 0 else 0) = _
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, P]

/-- Compress a proper learner to the prefix and make each output a size-`k` set there. -/
noncomputable def restrictCouponLearner {a b p t d D k : ℕ} (hk : k ≤ a)
    (e : Fin d ≃ PadBasis a p t) (E : Fin D ≃ PadBasis (a + b) p t)
    (M : FinitePOVM (↥(couponSetChoices (a + b) k)) D) :
    FinitePOVM (↥(couponSetChoices a k)) d :=
  relabelCouponPOVM (fun G => ⟨restrictCouponGuess hk (Fin.castAddEmb b) G.val
      (mem_couponSetChoices.mp G.property), mem_couponSetChoices.mpr
      (restrictCouponGuess_card hk (Fin.castAddEmb b) G.val (mem_couponSetChoices.mp G.property))⟩)
    (compressCouponPOVM (paddedMeasurementEmbedding (Fin.castAddEmb b) e E) M)

/-- Success on every hidden set in the prefix is preserved by the restriction. -/
theorem restrictCouponLearner_success_le {a b p t d D k : ℕ} [NeZero p] (hk : k ≤ a)
    (e : Fin d ≃ PadBasis a p t) (E : Fin D ≃ PadBasis (a + b) p t)
    (fallback : PadBasis a p t) (fallbackBig : PadBasis (a + b) p t)
    (M : FinitePOVM (↥(couponSetChoices (a + b) k)) D) (m : ℕ)
    (S : Finset (Fin a)) (hS : S.Nonempty) (hcard : S.card = k) :
    paddedCouponSuccessAt E fallbackBig m (S.map (Fin.castAddEmb b)) hS.map M ≤
      paddedCouponSuccessAt e fallback m S hS (restrictCouponLearner hk e E M) := by
  classical
  unfold paddedCouponSuccessAt restrictCouponLearner
  rw [relabelCouponPOVM_test]
  simp_rw [← paddedPrefix_readout_prob_eq e E fallback fallbackBig S hS M]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro G hG
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, paddedCouponTest, decide_eq_true_eq] at hG ⊢
    exact (restrictCouponGuess_mismatches_le hk (Fin.castAddEmb b) G.val
      (mem_couponSetChoices.mp G.property) S hcard).trans hG
  · exact fun G _ _ => (povmRecordLaw M _ (paddedEnsemble_density_on_fin E fallbackBig _ hS.map)).nonneg G

/-- Theorem 1.4 for arbitrary `n ≥ k + 5m`, with a uniform success guarantee over the
possible hidden sets and uniformly averaged padding. -/
theorem paddedQuantumCoupon_lower_bound_of_le {n p t D k m : ℕ} [NeZero p]
    (E : Fin D ≃ PadBasis n p t) (fallbackBig : PadBasis n p t)
    (hn : k + 5 * m ≤ n) (hk : 0 < k) (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hp : (k : ℝ) ^ qpccLowerBound k m δ / δ ^ 2 ≤ p)
    (M : FinitePOVM (↥(couponSetChoices n k)) D)
    (hsuccess : ∀ S : ↥(couponSetChoices n k),
      1 - δ ≤ paddedCouponSuccessAt E fallbackBig m S.val (couponChoice_nonempty hk S) M) :
    qpccLowerBound k m δ ≤ (t : ℝ) := by
  classical
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hn
  let a := k + 5 * m
  have hka : k ≤ a := Nat.le_add_right _ _
  let e : Fin (Fintype.card (PadBasis a p t)) ≃ PadBasis a p t := (Fintype.equivFin _).symm
  let fallback : PadBasis a p t := (fun _ => ⟨0, hk.trans_le hka⟩, fun _ => 0)
  let L := restrictCouponLearner hka e E M
  apply paddedQuantumCoupon_lower_bound_all e fallback rfl hk hm hδ hδ4 hp L
  have hprior : (0 : ℝ) < (couponSetChoices a k).card := by
    exact_mod_cast (show 0 < (couponSetChoices a k).card by
      simpa [couponSetChoices, Finset.card_powersetCard] using Nat.choose_pos hka)
  unfold paddedQuantumCouponSuccess
  calc
    _ = ((couponSetChoices a k).card : ℝ)⁻¹ * ∑ _S : ↥(couponSetChoices a k), (1 - δ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hprior.ne', one_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ => ?_) (by positivity)
      have hS : S.val.card = k := mem_couponSetChoices.mp S.property
      let Sbig : ↥(couponSetChoices (a + b) k) := ⟨S.val.map (Fin.castAddEmb b),
        mem_couponSetChoices.mpr (by simpa only [Finset.card_map] using hS)⟩
      exact (hsuccess Sbig).trans (restrictCouponLearner_success_le hka e E fallback fallbackBig
        M m S.val (couponChoice_nonempty hk S) hS)

/-- The tensor of copies with fixed padding is a pure density operator. -/
theorem paddedCopies_density_on_fin {n p t d : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (S : Finset (Fin n)) (hS : S.Nonempty)
    (f : Fin n → ZMod p) : IsDensityOperator ((outerProduct (paddedCopies S f)).submatrix e e) := by
  have h := Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_density
    (normalized_paddedCopies (t := t) S hS f)
  exact ⟨h.1.submatrix e, by rw [Matrix.trace_submatrix]; exact h.2⟩

/-- Success probability on the original tensor input with one fixed padding function. -/
noncomputable def paddedCouponSuccessForPadding {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (m : ℕ) (S : Finset (Fin n)) (hS : S.Nonempty)
    (f : Fin n → ZMod p) (M : FinitePOVM (↥(couponSetChoices n k)) d) : ℝ :=
  ∑ G with paddedCouponTest m S G = true,
    (povmRecordLaw M _ (paddedCopies_density_on_fin e S hS f)).prob G

/-- The Born probabilities for the padded ensemble average the probabilities with fixed padding. -/
theorem paddedEnsemble_readout_prob_eq_mean {n p t d : ℕ} [NeZero p] {O : Type} [Fintype O]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (S : Finset (Fin n)) (hS : S.Nonempty) (M : FinitePOVM O d) (o : O) :
    (povmRecordLaw M _ (paddedEnsemble_density_on_fin e fallback S hS)).prob o =
      ((p : ℝ) ^ n)⁻¹ * ∑ f : Fin n → ZMod p,
        (povmRecordLaw M _ (paddedCopies_density_on_fin e S hS f)).prob o := by
  let B (f : Fin n → ZMod p) : Operator d := (outerProduct (paddedCopies S f)).submatrix e e
  have hsub : (paddedEnsemble S).submatrix e e = ((p : ℂ) ^ n)⁻¹ • ∑ f, B f := by
    ext x y
    simp only [paddedEnsemble, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, B]
  apply Complex.ofReal_injective
  rw [povmRecordLaw_prob_complex, hsub, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_sum, povmRecordLaw_prob_complex, B]

/-- Averaging over hidden padding commutes with the success test. -/
theorem paddedCouponSuccessAt_eq_mean {n p t d k : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (m : ℕ)
    (S : Finset (Fin n)) (hS : S.Nonempty) (M : FinitePOVM (↥(couponSetChoices n k)) d) :
    paddedCouponSuccessAt e fallback m S hS M =
      ((p : ℝ) ^ n)⁻¹ * ∑ f : Fin n → ZMod p, paddedCouponSuccessForPadding e m S hS f M := by
  unfold paddedCouponSuccessAt paddedCouponSuccessForPadding
  simp_rw [paddedEnsemble_readout_prob_eq_mean e fallback S hS M]
  rw [← Finset.mul_sum, Finset.sum_comm]

/-- Theorem 1.4 for a learner that must succeed on each unknown set and padding function. -/
theorem paddedQuantumCoupon_lower_bound_of_pointwise_success {n p t D k m : ℕ} [NeZero p]
    (e : Fin D ≃ PadBasis n p t)
    (hn : k + 5 * m ≤ n) (hk : 0 < k) (hm : 1 ≤ m) {δ : ℝ}
    (hδ : 0 < δ) (hδ4 : δ < 1 / 4)
    (hp : (k : ℝ) ^ qpccLowerBound k m δ / δ ^ 2 ≤ p)
    (M : FinitePOVM (↥(couponSetChoices n k)) D)
    (hsuccess : ∀ (S : ↥(couponSetChoices n k)) (f : Fin n → ZMod p),
      1 - δ ≤ paddedCouponSuccessForPadding e m S.val (couponChoice_nonempty hk S) f M) :
    qpccLowerBound k m δ ≤ (t : ℝ) := by
  have hnpos : 0 < n := hk.trans_le ((Nat.le_add_right k (5 * m)).trans hn)
  let fallback : PadBasis n p t := (fun _ => ⟨0, hnpos⟩, fun _ => 0)
  apply paddedQuantumCoupon_lower_bound_of_le e fallback hn hk hm hδ hδ4 hp M
  intro S
  rw [paddedCouponSuccessAt_eq_mean]
  calc
    _ = ((p : ℝ) ^ n)⁻¹ * ∑ _f : Fin n → ZMod p, (1 - δ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, nsmul_eq_mul, Nat.cast_pow]
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ => hsuccess S f) (by positivity)

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
