module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-!
# Proper versus Improper Quantum PAC Learning (Sinha & Nayak 2024)

Formalizes the sample-complexity lower bound chain and proper-vs-improper separation
reduction of Pulkit Sinha and Ashwin Nayak,
*Proper versus Improper Quantum PAC Learning* (arXiv:2403.03295v1, 2024):

- **Lemma B.1**: Exact telescoping geometric MGF bound showing that observing at least
  `k - l` distinct elements of a size-`k` subset with probability at least `1 - δ`
  requires at least `k ln((k + 1) / (l + 1)) + k ln(1 - δ)` samples.
- **Lemma B.2**: Hypergeometric Hoeffding bound for random completion (`l = 10 m`,
  mean `20 m / 3`, deviation `7 m / 3`, exponent `-98 m / 90 ≤ -1`), yielding
  `exp(-98 m / 90) ≤ 1 / e ≤ 1 / 2`.
- **Lemma B.3**: Classical coupon-collector failure lower bound `(2 δ)(1 / 2) = δ`
  below `k ln((k + 1) / (10 m + 1)) + k ln(1 - 2 δ)` samples.
- **Lemma 4.2**: Reduction from proper `(ε, δ)`-PAC learning of `C_{n, k, p}` to the
  Quantum Padded Coupon Collector (QPCC) problem with `l = ⌊ε k⌋` mismatches, including
  exact symmetric cardinality `|S' \ S| = |S \ S'| ≤ ⌊ε k⌋`.
- **Theorem 1.4**: QPCC sample complexity lower bound
  `t₀ = k ln((k + 1) / (10 l + 1)) + k ln(1 - 4 δ)`.
- **Corollary 4.3 & Theorem 1.3**: Explicit `Ω((d / ε) log(1 / ε))` proper quantum PAC
  sample complexity lower bound from `k = ⌊d / (5 ε)⌋` and `l = ⌊ε k⌋`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Finset

/-- Sample complexity threshold `t₀(k, l, δ) = k ln((k + 1) / (10 l + 1)) + k ln(1 - 4 δ)`
from Theorem 1.4 (PDF pp. 4 & 16). -/
noncomputable def qpccLowerBound (k l : ℕ) (δ : ℝ) : ℝ :=
  (k : ℝ) * Real.log (((k : ℝ) + 1) / (10 * (l : ℝ) + 1)) + (k : ℝ) * Real.log (1 - 4 * δ)

/-- Single geometric MGF factor `E[exp(-λ X_i)] = ((k - i + 1) / k) exp(-λ) / (1 - ((i - 1) / k) exp(-λ))`
evaluated at `λ = 1 / k` (Lemma B.1, PDF pp. 21–22). -/
noncomputable def geomMgfFactor (k i : ℕ) : ℝ :=
  (((k : ℝ) - (i : ℝ) + 1) / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))) /
    (1 - (((i : ℝ) - 1) / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))))

/-- Exact telescoping product identity used in Lemma B.1:
`∏_{i=1}^{k - l} (k - i + 1) / (k - i + 2) = (l + 1) / (k + 1)`. -/
theorem lemmaB1_telescoping_product (k l : ℕ) (hl : l ≤ k) :
    ∏ i ∈ Finset.Icc 1 (k - l), (((k : ℝ) - (i : ℝ) + 1) / ((k : ℝ) - (i : ℝ) + 2)) =
      ((l : ℝ) + 1) / ((k : ℝ) + 1) := by
  -- Induct on m = k - l
  suffices h : ∀ m : ℕ, m ≤ k →
      ∏ i ∈ Finset.Icc 1 m, (((k : ℝ) - (i : ℝ) + 1) / ((k : ℝ) - (i : ℝ) + 2)) =
        (((k - m : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) by
    have hkl : k - (k - l) = l := Nat.sub_sub_self hl
    simpa [hkl] using h (k - l) (Nat.sub_le k l)
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.prod_empty]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    exact (div_self hpos).symm
  | succ m ih =>
    intro hmk
    have hmle : m ≤ k := Nat.le_of_succ_le hmk
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.prod_insert hnotmem, ih hmle]
    have hsub1 : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub hmle
    have hsub2 : ((k - (m + 1) : ℕ) : ℝ) = (k : ℝ) - ((m + 1 : ℕ) : ℝ) := Nat.cast_sub hmk
    rw [hsub1, hsub2]
    push_cast
    have hden1 : (k : ℝ) - (m : ℝ) + 1 ≠ 0 := by
      have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmle
      linarith
    have hden2 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hden_eq : (k : ℝ) - ((m : ℝ) + 1) + 2 = (k : ℝ) - (m : ℝ) + 1 := by ring
    rw [hden_eq]
    field_simp [hden1, hden2]

private theorem geomMgfFactor_le_ratio {k i : ℕ} (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    geomMgfFactor k i ≤ ((k : ℝ) - (i : ℝ) + 1) / ((k : ℝ) - (i : ℝ) + 2) := by
  unfold geomMgfFactor
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
  have hi_ge : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hexp_ge : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    have := Real.add_one_le_exp (1 / (k : ℝ))
    linarith
  have hexp_pos : 0 < Real.exp (1 / (k : ℝ)) := Real.exp_pos _
  have hden_eq :
      1 - (((i : ℝ) - 1) / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))) =
        (Real.exp (1 / (k : ℝ)) - ((i : ℝ) - 1) / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))) := by
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne']
  have hden_ge :
      ((k : ℝ) - (i : ℝ) + 2) / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) - ((i : ℝ) - 1) / (k : ℝ) := by
    have : ((k : ℝ) - (i : ℝ) + 2) / (k : ℝ) = (1 + 1 / (k : ℝ)) - ((i : ℝ) - 1) / (k : ℝ) := by
      field_simp [hk_pos.ne']
      ring
    linarith
  have hden_pos : 0 < ((k : ℝ) - (i : ℝ) + 2) / (k : ℝ) := by
    apply div_pos _ hk_pos
    linarith
  have hden_real_pos : 0 < Real.exp (1 / (k : ℝ)) - ((i : ℝ) - 1) / (k : ℝ) :=
    lt_of_lt_of_le hden_pos hden_ge
  rw [hden_eq, mul_div_mul_right _ _ (Real.exp_pos _).ne']
  have hnum_nonneg : 0 ≤ ((k : ℝ) - (i : ℝ) + 1) / (k : ℝ) := by
    apply div_nonneg _ hk_pos.le
    linarith
  calc
    (((k : ℝ) - (i : ℝ) + 1) / (k : ℝ)) / (Real.exp (1 / (k : ℝ)) - ((i : ℝ) - 1) / (k : ℝ))
      ≤ (((k : ℝ) - (i : ℝ) + 1) / (k : ℝ)) / (((k : ℝ) - (i : ℝ) + 2) / (k : ℝ)) :=
        div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_ge
    _ = ((k : ℝ) - (i : ℝ) + 1) / ((k : ℝ) - (i : ℝ) + 2) := by
        field_simp [hk_pos.ne']

/-- **Lemma B.1 (MGF telescoping upper bound, PDF pp. 21–22)**:
Setting `s = k ln((k + 1) / (l + 1)) + c k` and `λ = 1 / k`, the Markov–Chernoff upper
bound on `Pr[∑_{i=1}^{k-l} X_i ≤ s]` collapses to `exp(c)`. -/
theorem lemmaB1_mgf_bound {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ k) (c : ℝ) :
    let s : ℝ := (k : ℝ) * Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1)) + c * (k : ℝ)
    Real.exp ((1 / (k : ℝ)) * s) * ∏ i ∈ Finset.Icc 1 (k - l), geomMgfFactor k i ≤
      Real.exp c := by
  intro s
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hfrac_pos : 0 < ((k : ℝ) + 1) / ((l : ℝ) + 1) := by positivity
  have hexp_s :
      Real.exp ((1 / (k : ℝ)) * s) = (((k : ℝ) + 1) / ((l : ℝ) + 1)) * Real.exp c := by
    have harg : (1 / (k : ℝ)) * s = Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1)) + c := by
      dsimp only [s]
      field_simp [hk_pos.ne']
    rw [harg, Real.exp_add, Real.exp_log hfrac_pos]
  have hprod_le :
      ∏ i ∈ Finset.Icc 1 (k - l), geomMgfFactor k i ≤ ((l : ℝ) + 1) / ((k : ℝ) + 1) := by
    rw [← lemmaB1_telescoping_product k l hl]
    have hstep : ∀ s : Finset ℕ,
        (∀ i ∈ s, 0 ≤ geomMgfFactor k i ∧
          geomMgfFactor k i ≤ ((k : ℝ) - (i : ℝ) + 1) / ((k : ℝ) - (i : ℝ) + 2)) →
        ∏ i ∈ s, geomMgfFactor k i ≤
          ∏ i ∈ s, (((k : ℝ) - (i : ℝ) + 1) / ((k : ℝ) - (i : ℝ) + 2)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hall
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_prop := hall a (Finset.mem_insert_self a s)
        have hs_prop : ∀ i ∈ s, 0 ≤ geomMgfFactor k i ∧
            geomMgfFactor k i ≤ ((k : ℝ) - (i : ℝ) + 1) / ((k : ℝ) - (i : ℝ) + 2) :=
          fun i hi => hall i (Finset.mem_insert_of_mem hi)
        have hnonneg_s : 0 ≤ ∏ i ∈ s, geomMgfFactor k i :=
          Finset.prod_nonneg fun i hi => (hs_prop i hi).1
        exact mul_le_mul ha_prop.2 (ih hs_prop) hnonneg_s (ha_prop.1.trans ha_prop.2)
    refine hstep (Finset.Icc 1 (k - l)) fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik : i ≤ k := (Finset.mem_Icc.mp hi).2.trans (Nat.sub_le k l)
    refine ⟨?_, geomMgfFactor_le_ratio hk hi1 hik⟩
    unfold geomMgfFactor
    have hi_le : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
    have hden_pos : 0 < 1 - (((i : ℝ) - 1) / (k : ℝ)) * Real.exp (-(1 / (k : ℝ))) := by
      have h1 : Real.exp (-(1 / (k : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (by
        have : 0 < 1 / (k : ℝ) := by positivity
        linarith)
      have h2 : ((i : ℝ) - 1) / (k : ℝ) < 1 := by
        rw [div_lt_one hk_pos]; linarith
      have h2_nonneg : 0 ≤ ((i : ℝ) - 1) / (k : ℝ) := by
        have : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
        apply div_nonneg (by linarith) hk_pos.le
      nlinarith [Real.exp_pos (-(1 / (k : ℝ)))]
    apply div_nonneg _ hden_pos.le
    apply mul_nonneg _ (Real.exp_pos _).le
    apply div_nonneg _ hk_pos.le
    linarith
  rw [hexp_s]
  calc
    (((k : ℝ) + 1) / ((l : ℝ) + 1)) * Real.exp c *
        ∏ i ∈ Finset.Icc 1 (k - l), geomMgfFactor k i
      ≤ (((k : ℝ) + 1) / ((l : ℝ) + 1)) * Real.exp c *
        (((l : ℝ) + 1) / ((k : ℝ) + 1)) := by
          exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
    _ = Real.exp c := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hl1 : (l : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1, hl1]

/-- **Lemma B.1 (sample threshold corollary, PDF p. 22)**:
Whenever `s < k ln((k + 1) / (l + 1)) + k ln(1 - δ)` with `0 ≤ δ < 1`, the MGF upper
bound is strictly less than `1 - δ`. -/
theorem lemmaB1_strict_below_threshold {k l : ℕ} (hk : 1 ≤ k) (hl : l ≤ k)
    {δ s : ℝ} (hδ : δ < 1)
    (hs : s < (k : ℝ) * Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1)) + (k : ℝ) * Real.log (1 - δ)) :
    Real.exp ((1 / (k : ℝ)) * s) * ∏ i ∈ Finset.Icc 1 (k - l), geomMgfFactor k i < 1 - δ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  let c : ℝ := (s - (k : ℝ) * Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1))) / (k : ℝ)
  have hs_eq : s = (k : ℝ) * Real.log (((k : ℝ) + 1) / ((l : ℝ) + 1)) + c * (k : ℝ) := by
    dsimp only [c]
    field_simp [hk_pos.ne']
    ring
  have hc_lt : c < Real.log (1 - δ) := by
    dsimp only [c]
    rw [div_lt_iff₀ hk_pos]
    linarith
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hbound := lemmaB1_mgf_bound hk hl c
  rw [← hs_eq] at hbound
  calc
    Real.exp ((1 / (k : ℝ)) * s) * ∏ i ∈ Finset.Icc 1 (k - l), geomMgfFactor k i
      ≤ Real.exp c := hbound
    _ < Real.exp (Real.log (1 - δ)) := Real.exp_lt_exp.mpr hc_lt
    _ = 1 - δ := Real.exp_log h1δ

/-- **Lemma B.2 (hypergeometric Hoeffding bound, PDF p. 22)**:
For `m ≥ 1` and `l = 10 m`, the hypergeometric overlap mean is `l² / (l + 5 m) = (20 / 3) m`,
the deviation `(l - m) - (20 / 3) m = (7 / 3) m`, and the Hoeffding bound evaluates to
`exp(-2 ((7 / 3) m)² / (10 m)) = exp(-(98 / 90) m) ≤ exp(-1) ≤ 1 / 2`. -/
theorem lemmaB2_hypergeometric_hoeffding_bound {m : ℕ} (hm : 1 ≤ m) :
    let l : ℝ := 10 * (m : ℝ)
    let mean : ℝ := l ^ 2 / (l + 5 * (m : ℝ))
    mean = (20 / 3 : ℝ) * (m : ℝ) ∧
      (l - (m : ℝ)) - mean = (7 / 3 : ℝ) * (m : ℝ) ∧
      Real.exp (-2 * ((l - (m : ℝ)) - mean) ^ 2 / l) ≤ Real.exp (-1) ∧
      Real.exp (-1) ≤ (1 / 2 : ℝ) := by
  intro l mean
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmean : mean = (20 / 3 : ℝ) * (m : ℝ) := by
    dsimp only [mean, l]
    field_simp [hm_pos.ne']
    ring
  have hdev : (l - (m : ℝ)) - mean = (7 / 3 : ℝ) * (m : ℝ) := by
    rw [hmean]
    dsimp only [l]
    ring
  refine ⟨hmean, hdev, ?_, ?_⟩
  · rw [hdev]
    apply Real.exp_le_exp.mpr
    dsimp only [l]
    have hsimp : -2 * ((7 / 3 : ℝ) * (m : ℝ)) ^ 2 / (10 * (m : ℝ)) = -(98 / 90 : ℝ) * (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    rw [hsimp]
    nlinarith
  · rw [Real.exp_neg]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith

/-- **Lemma B.3 (classical failure lower bound, PDF p. 23)**:
If the probability of observing at most `k - 10 m` distinct elements is at least `2 δ`
and conditioned on that event the probability of guessing within `m` mismatches is at
most `1 / 2` (Lemma B.2), then the total failure probability is at least `(2 δ)(1 / 2) = δ`. -/
theorem lemmaB3_classical_failure_lower_bound {p_few p_guess_fail p_fail δ : ℝ}
    (hδ : 0 ≤ δ)
    (hfew : 2 * δ ≤ p_few)
    (hguess : 1 / 2 ≤ p_guess_fail)
    (htotal : p_few * p_guess_fail ≤ p_fail) :
    δ ≤ p_fail := by
  nlinarith

/-- **Lemma 4.2 (proper PAC to QPCC reduction, PDF pp. 16–17)**:
If `S, S' ⊆ Fin n` both have cardinality `k ≥ 1`, then `|S' \ S| = |S \ S'|`, and
any hypothesis `g_{S'}` with uniform-on-`S` misclassification error
`|S \ S'| / k ≤ ε` has at most `⌊ε k⌋` mismatches (`|S' \ S| ≤ ⌊ε k⌋`). -/
theorem lemma42_proper_pac_to_qpcc_reduction {n k : ℕ} (hk : 1 ≤ k)
    (S S' : Finset (Fin n)) (hS : S.card = k) (hS' : S'.card = k)
    {ε : ℝ}
    (herr : ((S \ S').card : ℝ) / (k : ℝ) ≤ ε) :
    (S' \ S).card = (S \ S').card ∧ (S' \ S).card ≤ Nat.floor (ε * (k : ℝ)) := by
  have hcard_eq : (S' \ S).card = (S \ S').card := by
    have h1 : (S \ S').card + (S ∩ S').card = S.card := Finset.card_sdiff_add_card_inter S S'
    have h2 : (S' \ S).card + (S' ∩ S).card = S'.card := Finset.card_sdiff_add_card_inter S' S
    rw [Finset.inter_comm] at h2
    omega
  refine ⟨hcard_eq, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hle_real : ((S' \ S).card : ℝ) ≤ ε * (k : ℝ) := by
    rw [hcard_eq]
    exact (div_le_iff₀ hk_pos).mp herr
  exact Nat.le_floor hle_real

/-- **Theorem 1.4 (QPCC sample complexity lower bound, PDF pp. 4 & 16)**:
Combining the spectral padding comparison `opt(T₁) ≤ opt(T₂) + √(k t / p)` (Eq. 4.8)
with the classical reduction `t < t₀ → opt(T₂) < 1 - 2 δ` (Lemma 4.1 & Lemma B.3),
any QPCC learner succeeding with probability `opt(T₁) ≥ 1 - δ` for padding alphabet size
`p ≥ k t / δ²` must use at least `t₀(k, l, δ)` samples. -/
theorem theorem14_qpcc_sample_lower_bound {k l : ℕ} {t p δ opt_T1 opt_T2 : ℝ}
    (hk : 1 ≤ k) (ht_pos : 0 < t) (hδ_pos : 0 < δ)
    (hp : (k : ℝ) * t / δ ^ 2 ≤ p)
    (hT1_succ : 1 - δ ≤ opt_T1)
    (hEq48 : opt_T1 ≤ opt_T2 + Real.sqrt ((k : ℝ) * t / p))
    (hT2_below : t < qpccLowerBound k l δ → opt_T2 < 1 - 2 * δ) :
    qpccLowerBound k l δ ≤ t := by
  by_contra hlt
  have hlt : t < qpccLowerBound k l δ := lt_of_not_ge hlt
  have hT2 : opt_T2 < 1 - 2 * δ := hT2_below hlt
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  have hp_pos : 0 < p := lt_of_lt_of_le (div_pos (mul_pos hk_pos ht_pos) (sq_pos_of_pos hδ_pos)) hp
  have hratio_le : (k : ℝ) * t / p ≤ δ ^ 2 := by
    rw [div_le_iff₀ hp_pos]
    have hmul := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hp
    linarith
  have hsqrt_le : Real.sqrt ((k : ℝ) * t / p) ≤ δ := by
    calc
      Real.sqrt ((k : ℝ) * t / p) ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hratio_le
      _ = δ := Real.sqrt_sq hδ_pos.le
  linarith

/-- **Corollary 4.3 & Theorem 1.3 (explicit `Ω((d / ε) log(1 / ε))` proper quantum PAC bound,
PDF pp. 4 & 17)**:
For `d ≥ 5`, `0 < ε ≤ 1 / 40`, and `0 < δ ≤ 1 / 8`, choosing `k = ⌈d / (5 ε)⌉` and
`l = ⌊ε k⌋` satisfies `1 ≤ k`, `1 ≤ l`, `5 l ≤ d` (so `n = k + d ≥ k + 5 l`), and
`t₀(k, l, δ) ≥ (d / (5 ε)) ln(1 / (22 ε))`. -/
theorem corollary43_proper_pac_explicit_omega {d : ℕ} (hd : 5 ≤ d)
    {ε δ : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 40)
    (hδ_le : δ ≤ 1 / 8) :
    let k : ℕ := Nat.ceil ((d : ℝ) / (5 * ε))
    let l : ℕ := Nat.floor (ε * (k : ℝ))
    1 ≤ k ∧ 1 ≤ l ∧ 5 * l ≤ d ∧
      ((d : ℝ) / (5 * ε)) * Real.log (1 / (22 * ε)) ≤ qpccLowerBound k l δ := by
  intro k l
  have hd_ge5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdk_pos : 0 ≤ (d : ℝ) / (5 * ε) := by positivity
  have hk_ge : (d : ℝ) / (5 * ε) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (d : ℝ) / (5 * ε) + 1 := Nat.ceil_lt_add_one hdk_pos
  have hk_real_ge40 : (40 : ℝ) ≤ (k : ℝ) := by
    have h40 : (40 : ℝ) ≤ (d : ℝ) / (5 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hk_ge1 : 1 ≤ k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hεk_ge1 : (1 : ℝ) ≤ ε * (k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hk_ge hε_pos.le
    have hsimp : ε * ((d : ℝ) / (5 * ε)) = (d : ℝ) / 5 := by
      field_simp [hε_pos.ne']
    linarith
  have hl_ge1 : 1 ≤ l := Nat.le_floor (by simpa using hεk_ge1)
  have h5l_le : 5 * l ≤ d := by
    have hεk_lt : ε * (k : ℝ) < (d : ℝ) / 5 + ε := by
      have h1 := mul_lt_mul_of_pos_left hk_lt hε_pos
      have hsimp : ε * ((d : ℝ) / (5 * ε) + 1) = (d : ℝ) / 5 + ε := by
        field_simp [hε_pos.ne']
      linarith
    have hmod : d = 5 * (d / 5) + d % 5 := (Nat.div_add_mod d 5).symm
    have hrem : d % 5 ≤ 4 := by omega
    have hrem_real : ((d % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hrem
    have hd_real : (d : ℝ) = 5 * ((d / 5 : ℕ) : ℝ) + ((d % 5 : ℕ) : ℝ) := by
      exact_mod_cast hmod
    have hlt_succ : ε * (k : ℝ) < (((d / 5 + 1 : ℕ)) : ℝ) := by
      push_cast
      linarith
    have hl_lt : l < d / 5 + 1 := (Nat.floor_lt (by positivity)).mpr hlt_succ
    omega
  refine ⟨hk_ge1, hl_ge1, h5l_le, ?_⟩
  unfold qpccLowerBound
  have h14δ_ge : (1 / 2 : ℝ) ≤ 1 - 4 * δ := by linarith
  have h14δ_pos : 0 < 1 - 4 * δ := by linarith
  have hl_le : (l : ℝ) ≤ ε * (k : ℝ) := Nat.floor_le (by positivity)
  have hden_le : 10 * (l : ℝ) + 1 ≤ 11 * ε * (k : ℝ) := by linarith
  have hden_pos : 0 < 10 * (l : ℝ) + 1 := by positivity
  have hfrac_ge : 1 / (11 * ε) ≤ ((k : ℝ) + 1) / (10 * (l : ℝ) + 1) := by
    have h1 : (k : ℝ) / (11 * ε * (k : ℝ)) = 1 / (11 * ε) := by
      field_simp [hk_pos.ne', hε_pos.ne']
    rw [← h1]
    calc
      (k : ℝ) / (11 * ε * (k : ℝ))
        ≤ (k : ℝ) / (10 * (l : ℝ) + 1) :=
          div_le_div_of_nonneg_left hk_pos.le hden_pos hden_le
      _ ≤ ((k : ℝ) + 1) / (10 * (l : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hprod_ge : 1 / (22 * ε) ≤ (((k : ℝ) + 1) / (10 * (l : ℝ) + 1)) * (1 - 4 * δ) := by
    have hmul : (1 / (11 * ε)) * (1 / 2 : ℝ) ≤
        (((k : ℝ) + 1) / (10 * (l : ℝ) + 1)) * (1 - 4 * δ) :=
      mul_le_mul hfrac_ge h14δ_ge (by norm_num) (by positivity)
    have hsimp : (1 / (11 * ε)) * (1 / 2 : ℝ) = 1 / (22 * ε) := by
      field_simp [hε_pos.ne']
      ring
    linarith
  have hlog_ge :
      Real.log (1 / (22 * ε)) ≤
        Real.log (((k : ℝ) + 1) / (10 * (l : ℝ) + 1)) + Real.log (1 - 4 * δ) := by
    rw [← Real.log_mul (by positivity) h14δ_pos.ne']
    exact Real.log_le_log (by positivity) hprod_ge
  have hlog_nonneg : 0 ≤ Real.log (1 / (22 * ε)) := by
    apply Real.log_nonneg
    rw [one_le_div (by positivity)]
    linarith
  calc
    ((d : ℝ) / (5 * ε)) * Real.log (1 / (22 * ε))
      ≤ (k : ℝ) * Real.log (1 / (22 * ε)) :=
        mul_le_mul_of_nonneg_right hk_ge hlog_nonneg
    _ ≤ (k : ℝ) * (Real.log (((k : ℝ) + 1) / (10 * (l : ℝ) + 1)) + Real.log (1 - 4 * δ)) :=
        mul_le_mul_of_nonneg_left hlog_ge hk_pos.le
    _ = (k : ℝ) * Real.log (((k : ℝ) + 1) / (10 * (l : ℝ) + 1)) +
          (k : ℝ) * Real.log (1 - 4 * δ) := by ring

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
