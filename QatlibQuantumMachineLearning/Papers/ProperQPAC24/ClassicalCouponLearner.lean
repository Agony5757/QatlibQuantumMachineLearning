module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.ClassicalCouponCompletion
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.ClassicalCouponPotential
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponCounting

/-!
# The classical coupon learner

The hidden set is uniform among all size-`k` subsets. Conditional on that set,
the sample word consists of independent uniform draws. A randomized learner
assigns a probability to each size-`k` guess after observing the word.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset

/-- All size-`k` subsets of the coupon universe. -/
def couponSetChoices (n k : ℕ) : Finset (Finset (Fin n)) :=
  (univ : Finset (Fin n)).powersetCard k

@[simp] theorem mem_couponSetChoices {n k : ℕ} {S : Finset (Fin n)} :
    S ∈ couponSetChoices n k ↔ S.card = k := by
  simp [couponSetChoices]

private theorem mem_consistentCouponSets_iff {n t k : ℕ}
    {w : Fin t → Fin n} {S : Finset (Fin n)} :
    S ∈ consistentCouponSets k w ↔ S ∈ couponSetChoices n k ∧ couponWordSupport w ⊆ S := by
  simp [consistentCouponSets]

private theorem guess_errors_compl {n : ℕ} (G S : Finset (Fin n)) :
    (G \ S).card + (Gᶜ ∩ Sᶜ).card = (Sᶜ).card := by
  have h : G \ S = Sᶜ \ Gᶜ := by
    ext x
    simp [and_comm]
  rw [h, inter_comm]
  exact card_sdiff_add_card_inter _ _

/-- A size-`k` guess can be changed to contain every observed coupon without
increasing its mismatches with any hidden set consistent with the observations. -/
theorem exists_couponGuess_with_observations {n k : ℕ} (W G : Finset (Fin n))
    (hW : W.card ≤ k) (hG : G.card = k) :
    ∃ G' : Finset (Fin n), G'.card = k ∧ W ⊆ G' ∧
      ∀ S : Finset (Fin n), W ⊆ S → (G' \ S).card ≤ (G \ S).card := by
  have hk : k ≤ n := by
    simpa [hG] using card_le_univ G
  have hGc : (Gᶜ).card = n - k := by rw [card_compl, Fintype.card_fin, hG]
  have hWc : (Wᶜ).card = n - W.card := by rw [card_compl, Fintype.card_fin]
  obtain ⟨A, hkeep, hA, hAc⟩ := exists_subsuperset_card_eq (n := n - k)
    (inter_subset_right : Gᶜ ∩ Wᶜ ⊆ Wᶜ)
    (by rw [← hGc]; exact card_le_card inter_subset_left)
    (by rw [hWc]; omega)
  refine ⟨Aᶜ, by rw [card_compl, Fintype.card_fin, hAc]; omega,
    by simpa using (compl_subset_compl.mpr hA : (Wᶜ)ᶜ ⊆ Aᶜ), ?_⟩
  intro S hWS
  have hSC : Sᶜ ⊆ Wᶜ := compl_subset_compl.mpr hWS
  have hsub : Gᶜ ∩ Sᶜ ⊆ A ∩ Sᶜ := by
    intro x hx
    obtain ⟨hg, hs⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hkeep (mem_inter.mpr ⟨hg, hSC hs⟩), hs⟩
  have h₁ := guess_errors_compl G S
  have h₂ := guess_errors_compl Aᶜ S
  rw [compl_compl] at h₂
  have hcard := card_le_card hsub
  omega

private theorem mem_consistent_iff_compl {n t k : ℕ} (w : Fin t → Fin n)
    (hk : k ≤ n) (S : Finset (Fin n)) :
    S ∈ consistentCouponSets k w ↔ Sᶜ ∈ ((couponWordSupport w)ᶜ).powersetCard (n - k) := by
  rw [mem_consistentCouponSets_iff, mem_couponSetChoices, mem_powersetCard,
    compl_subset_compl, card_compl, Fintype.card_fin]
  have hcard : S.card ≤ n := by simpa using card_le_univ S
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, hc⟩
    exact ⟨by omega, h⟩

/-- If at least `10m` coupons are unseen, a fixed size-`k` guess succeeds for
at most half of the compatible size-`k` hidden sets in a universe of size `k+5m`. -/
theorem couponGuess_count_half {n t k m : ℕ} (hn : n = k + 5 * m) (hm : 1 ≤ m)
    (w : Fin t → Fin n) (hfew : (couponWordSupport w).card + 10 * m ≤ k)
    (G : Finset (Fin n)) (hG : G.card = k) :
    ((consistentCouponSets k w).filter (fun S => (G \ S).card ≤ m)).card /
      ((consistentCouponSets k w).card : ℝ) ≤ (1 / 2 : ℝ) := by
  classical
  let H := (couponWordSupport w)ᶜ
  have hk : k ≤ n := by omega
  have hH : 15 * m ≤ H.card := by
    dsimp [H]
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨G', hG'c, hG', hbetter⟩ :=
    exists_couponGuess_with_observations (couponWordSupport w) G (by omega) hG
  have hA : G'ᶜ ⊆ H := compl_subset_compl.mpr hG'
  have hAc : (G'ᶜ).card = 5 * m := by rw [card_compl, Fintype.card_fin, hG'c]; omega
  have hdenom : (consistentCouponSets k w).card = (H.powersetCard (5 * m)).card := by
    apply card_bijective (fun S : Finset (Fin n) => Sᶜ)
    · exact Function.Involutive.bijective compl_compl
    · intro S
      simpa only [show n - k = 5 * m by omega] using mem_consistent_iff_compl w hk S
  have htest (S : Finset (Fin n)) (hS : S ∈ consistentCouponSets k w) :
      (G' \ S).card ≤ m ↔ 4 * m ≤ (G'ᶜ ∩ Sᶜ).card := by
    have hSc : S.card = k := mem_couponSetChoices.mp (mem_consistentCouponSets_iff.mp hS).1
    have h := guess_errors_compl G' S
    rw [card_compl, Fintype.card_fin, hSc] at h
    omega
  have hnum : ((consistentCouponSets k w).filter (fun S => (G' \ S).card ≤ m)).card =
      ((H.powersetCard (5 * m)).filter (fun T => 4 * m ≤ (G'ᶜ ∩ T).card)).card := by
    apply card_bijective (fun S : Finset (Fin n) => Sᶜ)
    · exact Function.Involutive.bijective compl_compl
    · intro S
      have hS : S ∈ consistentCouponSets k w ↔ Sᶜ ∈ H.powersetCard (5 * m) := by
        simpa only [show n - k = 5 * m by omega] using mem_consistent_iff_compl w hk S
      simp only [mem_filter, ← hS]
      exact and_congr_right (htest S)
  have hdom : (consistentCouponSets k w).filter (fun S => (G \ S).card ≤ m) ⊆
      (consistentCouponSets k w).filter (fun S => (G' \ S).card ≤ m) := by
    intro S hS
    obtain ⟨hSC, hhit⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hSC, (hbetter S (mem_consistentCouponSets_iff.mp hSC).2).trans hhit⟩
  calc
    _ ≤ ((consistentCouponSets k w).filter (fun S => (G' \ S).card ≤ m)).card /
        ((consistentCouponSets k w).card : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hdom) (by positivity)
    _ ≤ _ := by
      rw [hnum, hdenom, card_powersetCard]
      exact completion_guess_half H G'ᶜ hA hm hAc hH

/-- Conditional success of a randomized learner given the hidden set and the
coupon word. The accuracy condition counts guessed coupons outside the hidden set. -/
noncomputable def couponGuessSuccess {n t : ℕ} (k m : ℕ)
    (guess : (Fin t → Fin n) → Finset (Fin n) → ℝ) (S : Finset (Fin n))
    (w : Fin t → Fin n) : ℝ :=
  ∑ G ∈ couponSetChoices n k, if (G \ S).card ≤ m then guess w G else 0

/-- The joint experiment uses a uniform size-`k` hidden set, uniform coupon draws
with replacement, and the supplied distribution over size-`k` guesses. -/
noncomputable def classicalCouponSuccess {n t : ℕ} (k m : ℕ)
    (guess : (Fin t → Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  ((couponSetChoices n k).card : ℝ)⁻¹ *
    ∑ S ∈ couponSetChoices n k, ∑ w : Fin t → Fin n,
      couponWordLikelihood S w * couponGuessSuccess k m guess S w

private theorem mem_couponWords_iff_support {n t : ℕ}
    (S : Finset (Fin n)) (w : Fin t → Fin n) :
    w ∈ couponWords S t ↔ couponWordSupport w ⊆ S := by
  rw [couponWords, Fintype.mem_piFinset, couponWordSupport]
  simp [image_subset_iff]

/-- Summation against the coupon-word likelihood is the uniform average over
all words drawn from the given set. -/
theorem couponWordLikelihood_sum_mul_eq_average {n t : ℕ} (S : Finset (Fin n))
    (f : (Fin t → Fin n) → ℝ) :
    (∑ w, couponWordLikelihood S w * f w) =
      ((S.card : ℝ) ^ t)⁻¹ * ∑ w ∈ couponWords S t, f w := by
  classical
  simp_rw [couponWordLikelihood, ← mem_couponWords_iff_support, ite_mul, zero_mul]
  rw [← sum_filter, mul_sum]
  have hfilter : univ.filter (fun w => w ∈ couponWords S t) = couponWords S t := by
    ext w
    simp
  rw [hfilter]

private theorem couponGuessSuccess_sum_consistent_le {n t k m : ℕ} (w : Fin t → Fin n)
    (guess : (Fin t → Fin n) → Finset (Fin n) → ℝ)
    (hNonneg : ∀ G ∈ couponSetChoices n k, 0 ≤ guess w G)
    (hMass : ∑ G ∈ couponSetChoices n k, guess w G = 1) (b : ℝ)
    (hCount : ∀ G ∈ couponSetChoices n k,
      ((consistentCouponSets k w).filter fun S => (G \ S).card ≤ m).card ≤
        b * ((consistentCouponSets k w).card : ℝ)) :
    (∑ S ∈ consistentCouponSets k w, couponGuessSuccess k m guess S w) ≤
      b * ((consistentCouponSets k w).card : ℝ) := by
  classical
  unfold couponGuessSuccess
  rw [sum_comm]
  calc
    _ = ∑ G ∈ couponSetChoices n k,
        ((consistentCouponSets k w).filter fun S => (G \ S).card ≤ m).card * guess w G := by
      apply sum_congr rfl
      intro G _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ G ∈ couponSetChoices n k,
        (b * ((consistentCouponSets k w).card : ℝ)) * guess w G :=
      sum_le_sum fun G hG => mul_le_mul_of_nonneg_right (hCount G hG) (hNonneg G hG)
    _ = _ := by rw [← mul_sum, hMass, mul_one]

private theorem couponGuessSuccess_weighted_le {n t k m : ℕ} (w : Fin t → Fin n)
    (guess : (Fin t → Fin n) → Finset (Fin n) → ℝ) (hk : 0 < k) (b : ℝ)
    (hBound : (∑ S ∈ consistentCouponSets k w, couponGuessSuccess k m guess S w) ≤
      b * ((consistentCouponSets k w).card : ℝ)) :
    (∑ S ∈ couponSetChoices n k, couponWordLikelihood S w * couponGuessSuccess k m guess S w) ≤
      ∑ S ∈ couponSetChoices n k, couponWordLikelihood S w * b := by
  classical
  by_cases hC : (consistentCouponSets k w).Nonempty
  · let Z := ∑ S ∈ couponSetChoices n k, couponWordLikelihood S w
    have hnonneg (S : Finset (Fin n)) : 0 ≤ couponWordLikelihood S w := by
      unfold couponWordLikelihood
      split <;> positivity
    have hExists := hC
    obtain ⟨S, hS⟩ := hExists
    have ⟨hSP, hSW⟩ := mem_consistentCouponSets_iff.mp hS
    have hZ : 0 < Z := by
      refine lt_of_lt_of_le ?_ (single_le_sum (fun S _ => hnonneg S) hSP)
      have hSpos : (0 : ℝ) < S.card := by
        exact_mod_cast (mem_couponSetChoices.mp hSP).symm ▸ hk
      simp only [couponWordLikelihood, ite_eq_left hSW]
      exact inv_pos.mpr (pow_pos hSpos _)
    have hsize : (0 : ℝ) < (consistentCouponSets k w).card := by
      exact_mod_cast card_pos.mpr hC
    have hscale (S : Finset (Fin n)) (hSP : S ∈ couponSetChoices n k) :
        couponWordLikelihood S w =
          (if S ∈ consistentCouponSets k w then ((consistentCouponSets k w).card : ℝ)⁻¹ else 0) *
            Z :=
      (div_eq_iff hZ.ne').mp (couponWordPosterior hk w hC S (mem_couponSetChoices.mp hSP))
    have hfilter : (couponSetChoices n k).filter (· ∈ consistentCouponSets k w) =
        consistentCouponSets k w := by
      ext S
      exact mem_filter.trans ⟨And.right, fun h => ⟨(mem_consistentCouponSets_iff.mp h).1, h⟩⟩
    have hsum : (∑ S ∈ consistentCouponSets k w, couponGuessSuccess k m guess S w) =
        ∑ S ∈ couponSetChoices n k,
          if S ∈ consistentCouponSets k w then couponGuessSuccess k m guess S w else 0 := by
      rw [← sum_filter, hfilter]
    calc
      _ = ((consistentCouponSets k w).card : ℝ)⁻¹ * Z *
          ∑ S ∈ consistentCouponSets k w, couponGuessSuccess k m guess S w := by
        rw [hsum, mul_sum]
        apply sum_congr rfl
        intro S hSP
        rw [hscale S hSP]
        split_ifs <;> simp
      _ ≤ (((consistentCouponSets k w).card : ℝ)⁻¹ * Z) *
          (b * ((consistentCouponSets k w).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hBound (by positivity)
      _ = _ := by
        rw [← sum_mul]
        change _ = Z * b
        field_simp
  · apply sum_le_sum
    intro S hSP
    have hn : ¬ couponWordSupport w ⊆ S := fun h =>
      hC ⟨S, mem_consistentCouponSets_iff.mpr ⟨hSP, h⟩⟩
    simp [couponWordLikelihood, hn]

private theorem couponWords_distinct_count {n k t : ℕ} (S : Finset (Fin n))
    (hS : S.card = k) (q : ℕ) :
    ((couponWords S t).filter (fun w => q ≤ (couponWordSupport w).card)).card =
      (univ.filter (fun w : Fin t → Fin k => q ≤ (couponWordSupport w).card)).card := by
  classical
  let e : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hS : Fintype.card ↥S = k)).symm
  let f (x : Fin k) : Fin n := (e x).val
  have hf : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hcard (w : Fin t → Fin k) : (couponWordSupport (f ∘ w)).card = (couponWordSupport w).card := by
    rw [couponWordSupport, couponWordSupport, ← Finset.image_image, card_image_of_injective _ hf]
  symm
  refine card_bij (fun w _ => f ∘ w) ?_ ?_ ?_
  · intro w hw
    refine mem_filter.mpr ⟨?_, ?_⟩
    · exact Fintype.mem_piFinset.mpr fun r => (e (w r)).property
    · rw [hcard]
      exact (mem_filter.mp hw).2
  · intro u _ v _ huv
    exact funext fun r => hf (congrFun huv r)
  · intro w hw
    have hallowed : ∀ r, w r ∈ S := Fintype.mem_piFinset.mp (mem_filter.mp hw).1
    let u : Fin t → Fin k := fun r => e.symm ⟨w r, hallowed r⟩
    have hu : f ∘ u = w := by
      funext r
      exact congrArg Subtype.val (e.apply_symm_apply ⟨w r, hallowed r⟩)
    have hc := hcard u
    rw [hu] at hc
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, hc ▸ (mem_filter.mp hw).2⟩, hu⟩

/-- A stochastic learner succeeds with probability at most one half plus
one half of the probability of seeing at least `k-10m` distinct coupons. -/
theorem classicalCouponSuccess_le {n k t m : ℕ} (hn : n = k + 5 * m)
    (hk : 0 < k) (hm : 1 ≤ m) (hkm : 10 * m ≤ k)
    (guess : (Fin t → Fin n) → Finset (Fin n) → ℝ)
    (hNonneg : ∀ w G, G ∈ couponSetChoices n k → 0 ≤ guess w G)
    (hMass : ∀ w, ∑ G ∈ couponSetChoices n k, guess w G = 1) :
    classicalCouponSuccess k m guess ≤
      (1 + ((univ.filter (fun w : Fin t → Fin k =>
        k - 10 * m ≤ (couponWordSupport w).card)).card : ℝ) / (k : ℝ) ^ t) / 2 := by
  classical
  let b (w : Fin t → Fin n) : ℝ := if k - 10 * m ≤ (couponWordSupport w).card then 1 else 1 / 2
  let d := ((univ.filter (fun w : Fin t → Fin k =>
    k - 10 * m ≤ (couponWordSupport w).card)).card : ℝ)
  let a := (1 + d / (k : ℝ) ^ t) / 2
  have hpoint (w : Fin t → Fin n) :
      (∑ S ∈ couponSetChoices n k, couponWordLikelihood S w *
          couponGuessSuccess k m guess S w) ≤
        ∑ S ∈ couponSetChoices n k, couponWordLikelihood S w * b w := by
    apply couponGuessSuccess_weighted_le w guess hk
    apply couponGuessSuccess_sum_consistent_le w guess (hNonneg w) (hMass w)
    intro G hG
    by_cases hgood : k - 10 * m ≤ (couponWordSupport w).card
    · have hcard := card_filter_le (s := consistentCouponSets k w)
        (p := fun S => (G \ S).card ≤ m)
      simp only [b, ite_eq_left hgood, one_mul]
      exact_mod_cast hcard
    · have hfew : (couponWordSupport w).card + 10 * m ≤ k := by omega
      by_cases hc : (consistentCouponSets k w).card = 0
      · have hnil : consistentCouponSets k w = ∅ := card_eq_zero.mp hc
        simp [hnil]
      · have hpos : (0 : ℝ) < (consistentCouponSets k w).card := by
          exact_mod_cast Nat.pos_of_ne_zero hc
        have hguess := couponGuess_count_half hn hm w hfew G (mem_couponSetChoices.mp hG)
        simpa only [b, ite_eq_right hgood] using (div_le_iff₀ hpos).mp hguess
  have haverage (S : Finset (Fin n)) (hS : S ∈ couponSetChoices n k) :
      (∑ w : Fin t → Fin n, couponWordLikelihood S w * b w) = a := by
    have hs := mem_couponSetChoices.mp hS
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hs' : (S.card : ℝ) = k := by exact_mod_cast hs
    have hb : (∑ w ∈ couponWords S t, b w) =
        ((k : ℝ) ^ t + d) / 2 := by
      have hsplit :
          (∑ w ∈ couponWords S t, b w) =
            (∑ _w ∈ couponWords S t, (1 / 2 : ℝ)) +
              ∑ w ∈ couponWords S t, if k - 10 * m ≤ (couponWordSupport w).card then 1 / 2 else 0 := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro w _
        dsimp only [b]
        split_ifs <;> norm_num
      rw [hsplit, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
        couponWords_card, hs, couponWords_distinct_count S hs, Nat.cast_pow]
      dsimp only [d]
      ring
    rw [couponWordLikelihood_sum_mul_eq_average, hs', hb]
    dsimp only [a]
    field_simp
  have hprior : ((couponSetChoices n k).card : ℝ) ≠ 0 := by
    have hk' : k ≤ n := by omega
    have hchoose := Nat.choose_pos hk'
    simp only [couponSetChoices, card_powersetCard, card_univ, Fintype.card_fin]
    exact_mod_cast hchoose.ne'
  calc
    _ ≤ ((couponSetChoices n k).card : ℝ)⁻¹ *
        ∑ w : Fin t → Fin n, ∑ S ∈ couponSetChoices n k, couponWordLikelihood S w * b w := by
      unfold classicalCouponSuccess
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [sum_comm]
      exact sum_le_sum fun w _ => hpoint w
    _ = _ := by
      rw [sum_comm, sum_congr rfl haverage, sum_const, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hprior, one_mul]

/-- Below the Lemma B.3 sample threshold the true finite classical learner has
success strictly less than `1 - δ`, including randomized decision rules. -/
theorem classicalCouponSuccess_lt_of_samples_lt {n k t m : ℕ} (hn : n = k + 5 * m)
    (hk : 0 < k) (hm : 1 ≤ m) (hkm : 10 * m ≤ k) {δ : ℝ} (hδ : δ < 1 / 2)
    (ht : (t : ℝ) < (k : ℝ) * Real.log (((k : ℝ) + 1) / (10 * (m : ℝ) + 1)) +
      (k : ℝ) * Real.log (1 - 2 * δ))
    (guess : (Fin t → Fin n) → Finset (Fin n) → ℝ)
    (hNonneg : ∀ w G, G ∈ couponSetChoices n k → 0 ≤ guess w G)
    (hMass : ∀ w, ∑ G ∈ couponSetChoices n k, guess w G = 1) :
    classicalCouponSuccess k m guess < 1 - δ := by
  refine (classicalCouponSuccess_le hn hk hm hkm guess hNonneg hMass).trans_lt ?_
  have htail := coupon_distinct_tail_below (l := 10 * m) (δ := 2 * δ) hk hkm (by linarith)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using ht)
  linarith

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
