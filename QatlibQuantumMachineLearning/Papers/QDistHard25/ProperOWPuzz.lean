module

public import QatlibQuantumMachineLearning.Papers.QDistHard25.ComplexityModels

/-!
# Section 3: Average-case hardness of proper distribution learning and One-Way Puzzles

Formalizes Section 3 of Hiroka, Hsieh, and Morimae (arXiv:2507.01292v1):
- **Claims 3.8 & 3.9** (`claim3_9_likelihood_dominance_prob`, `claim3_8_iid_tv_amplification`):
  strict-likelihood dominance and exponential i.i.d. TV amplification `> 1 - 2^{-t/(8ϵ²) + 1}`;
- **Claim 3.6** (`evalMLE`, `claim3_6_mle_accuracy`): explicit unbounded MLE evaluator `Eval`
  achieving `SD(D(1ⁿ, z), D(1ⁿ, z*)) ≤ 1 / (2 ϵ(n))` with probability at least `1 - 2^{-n + 1}`
  at `t(n) = 16 ϵ(n)² n`;
- **Confirmed source erratum on Claim 3.7 (Eqs. (30), (56)–(58))**:
  `claim3_7_literal_threshold_counterexample` proves that the paper's literal verifier threshold
  `3 / (2 ϵ(n))` admits `SD(D(z), D(z*)) < 1 / (2 ϵ)` and `SD(D(z*), D(h)) < 3 / (2 ϵ)` while
  `SD(D(z), D(h)) > 1 / ϵ` for every `ϵ ≥ 2`; `repaired_claim3_7_soundness` repairs `Vrfy` by
  tightening the acceptance threshold to `1 / (2 ϵ(n))` (preserving `Samp`, `t(n)`, and
  completeness `≥ 1 - 2^{-n + 1}`);
- **Lemma 3.4** (`lemma3_4_proper_qdl_implies_weak_owpuzz`, `lemma3_4_proper_qdl_implies_owpuzz`)
  and **Remark 3.2** (`remark3_2_io_proper_qdl_implies_io_weak_owpuzz`): full `(Samp, Vrfy)`
  construction with `1 - 1 / (9 δ²)`-security via the standard averaging argument and `Good_{n,z,ϵ}`;
- **Lemma 3.5 & Claims 3.10–3.13** (`nuQPRG_instance`, `checkAcceptProb`, `distinguisherB`,
  `claim3_13_all_pairs_good`, `claim3_12_bad_mu_check_le`, `claim3_10_distinguisher_on_gen`,
  `claim3_11_distinguisher_on_unif`, `lemma3_5_nuQPRG_implies_proper_qdl`): full construction of
  `(S, D)` and distinguisher `B` from a `nuQPRG`, parameterized over an arbitrary efficient
  algorithm class (instantiated for QPT in Theorem 3.3 and for `QPT^{Σ^P_3}` in Theorem 5.9);
- **Theorem 3.3** (`theorem3_3_owpuzz_iff_average_proper_qdl`) and **Theorem 3.16**
  (`theorem3_16_classical_four_way_equiv`): full bidirectional quantum equivalence and four-way
  classical equivalence (`OWFs ↔ Classical OWPuzzs ↔ Proper Classical DL ↔ Improper Classical DL`).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QDistHard25

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Claims 3.9, 3.8, and 3.6: Likelihood dominance, i.i.d. amplification, and MLE accuracy -/

/-- **Claim 3.9 (Eq. (46))**: if `SD(p, q) > α`, then `Pr_{x ← p}[p(x) > q(x)] > α`. -/
theorem claim3_9_likelihood_dominance_prob {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) {α : ℝ} (hα : α < tvDist p q) :
    α < eventProb p (Finset.univ.filter fun x => q.prob x < p.prob x) := by
  have hge : tvDist p q ≤ eventProb p (Finset.univ.filter fun x => q.prob x < p.prob x) := by
    rw [tvDist_eq_sum_pos_deficit]
    unfold eventProb
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases h : q.prob x < p.prob x
    · simp only [h, ↓reduceIte]
      rw [max_eq_right (by linarith)]
      linarith [q.nonneg x]
    · simp only [h, ↓reduceIte]
      rw [max_eq_left (by linarith)]
  exact lt_of_lt_of_le hα hge

/-- Elementary exponential comparison `exp (-x) ≤ 2 ^ (-x)` for `0 ≤ x`. -/
theorem exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have hlog2_lt_one : Real.log 2 < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have h := Real.log_lt_log (by norm_num) h2lt
    rwa [Real.log_exp] at h
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- **Claim 3.8 (Eq. (45))**: if `SD(p, q) > 1 / (2 ϵ)` with `ϵ > 0` and `t > 0`, then
`SD(p^{⊗t}, q^{⊗t}) > 1 - 2^{-t / (8 ϵ²) + 1}`. -/
theorem claim3_8_iid_tv_amplification {X : Type} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (t : ℕ) {ϵ : ℝ} (ht : 0 < t) (hϵ : 0 < ϵ)
    (hgt : 1 / (2 * ϵ) < tvDist p q) :
    1 - (2 : ℝ) ^ (-(t : ℝ) / (8 * ϵ ^ 2) + 1) < tvDist (iidDist p t) (iidDist q t) := by
  classical
  set I : ℝ := tvDist p q
  have hI_pos : 0 < I := lt_trans (by positivity) hgt
  let G : Finset X := Finset.univ.filter fun x => q.prob x < p.prob x
  let f : X → ℝ := fun x => if x ∈ G then 1 else 0
  have hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    dsimp [f]; split_ifs <;> constructor <;> norm_num
  have hfp : p.expect f = eventProb p G := by
    unfold expect eventProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [f, G]
    by_cases h : q.prob x < p.prob x <;> simp [h]
  have hfq : q.expect f = eventProb q G := by
    unfold expect eventProb
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [f, G]
    by_cases h : q.prob x < p.prob x <;> simp [h]
  have hgap : p.expect f - q.expect f = I := by
    rw [hfp, hfq]
    dsimp [I, G]
    rw [tvDist_eq_sum_pos_deficit]
    unfold eventProb
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : q.prob x < p.prob x
    · simp only [h, ↓reduceIte]
      rw [max_eq_right (sub_nonneg.mpr (le_of_lt h))]
    · simp only [h, ↓reduceIte]
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt h))]
  have hlow := hoeffding_iid_lower_interval p f t ht (by norm_num : (0 : ℝ) < 1)
    (by linarith : 0 < I / 2) hf_mem
  have hup := hoeffding_iid_upper_interval q f t ht (by norm_num : (0 : ℝ) < 1)
    (by linarith : 0 < I / 2) hf_mem
  have hconst : -2 * (t : ℝ) * (I / 2) ^ 2 / (1 - 0) ^ 2 = -(t : ℝ) * I ^ 2 / 2 := by ring
  rw [hconst] at hlow hup
  let E : Finset (Fin t → X) := Finset.univ.filter fun xs => p.expect f - I / 2 < FinDist.avg f xs
  have hE_p : 1 - Real.exp (-(t : ℝ) * I ^ 2 / 2) ≤ eventProb (iidDist p t) E := by
    have hcompl := eventProb_filter_compl (iidDist p t) (fun xs => p.expect f - I / 2 < FinDist.avg f xs)
    have hsub :
        eventProb (iidDist p t) (Finset.univ.filter fun xs => ¬ (p.expect f - I / 2 < FinDist.avg f xs)) =
        eventProb (iidDist p t) (Finset.univ.filter fun xs => FinDist.avg f xs ≤ p.expect f - I / 2) := by
      congr 1; ext xs; simp [not_lt]
    rw [hsub] at hcompl
    linarith
  have hE_q : eventProb (iidDist q t) E ≤ Real.exp (-(t : ℝ) * I ^ 2 / 2) := by
    refine le_trans (eventProb_filter_mono (iidDist q t) fun xs hxs => ?_) hup
    linarith
  have htv_ge : 1 - 2 * Real.exp (-(t : ℝ) * I ^ 2 / 2) ≤ tvDist (iidDist p t) (iidDist q t) := by
    have habs := abs_eventProb_sub_le_tvDist (iidDist p t) (iidDist q t) E
    have hle := (abs_le.mp habs).2
    linarith
  have hI_sq : 1 / (4 * ϵ ^ 2) < I ^ 2 := by
    have h1 : (1 / (2 * ϵ)) ^ 2 < I ^ 2 :=
      pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
    have h2 : (1 / (2 * ϵ)) ^ 2 = 1 / (4 * ϵ ^ 2) := by ring
    rwa [h2] at h1
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hexp_lt : -(t : ℝ) * I ^ 2 / 2 < -(t : ℝ) / (8 * ϵ ^ 2) := by
    have hmul : (t : ℝ) * (1 / (4 * ϵ ^ 2)) < (t : ℝ) * I ^ 2 :=
      mul_lt_mul_of_pos_left hI_sq htR
    have hdiv : (t : ℝ) * (1 / (4 * ϵ ^ 2)) / 2 < (t : ℝ) * I ^ 2 / 2 :=
      div_lt_div_of_pos_right hmul (by norm_num)
    have hrew : (t : ℝ) * (1 / (4 * ϵ ^ 2)) / 2 = (t : ℝ) / (8 * ϵ ^ 2) := by ring
    have hneg1 : -(t : ℝ) * I ^ 2 / 2 = -((t : ℝ) * I ^ 2 / 2) := by ring
    have hneg2 : -(t : ℝ) / (8 * ϵ ^ 2) = -((t : ℝ) / (8 * ϵ ^ 2)) := by ring
    linarith
  have hexp_strict : Real.exp (-(t : ℝ) * I ^ 2 / 2) < Real.exp (-(t : ℝ) / (8 * ϵ ^ 2)) :=
    Real.exp_lt_exp.mpr hexp_lt
  have hbase2 : Real.exp (-(t : ℝ) / (8 * ϵ ^ 2)) ≤ (2 : ℝ) ^ (-(t : ℝ) / (8 * ϵ ^ 2)) := by
    have hneg : -(t : ℝ) / (8 * ϵ ^ 2) = -((t : ℝ) / (8 * ϵ ^ 2)) := by ring
    rw [hneg]
    exact exp_neg_le_two_rpow_neg (by positivity)
  have hpow_add : (2 : ℝ) ^ (-(t : ℝ) / (8 * ϵ ^ 2) + 1) =
      2 * (2 : ℝ) ^ (-(t : ℝ) / (8 * ϵ ^ 2)) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
  rw [hpow_add]
  linarith

/-- Explicit unbounded maximum-likelihood evaluator `Eval` (Eq. (28)): returns a key `z* ∈ {0,1}ⁿ`
maximizing `Pr[xs ← D(z*)^{⊗t}]`. -/
noncomputable def evalMLE {X : Type*} [Fintype X] {n : ℕ}
    (D : BitStr n → FinDist X) (t : ℕ) (xs : Fin t → X) : BitStr n :=
  (Finset.exists_max_image (Finset.univ : Finset (BitStr n))
    (fun a => (iidDist (D a) t).prob xs)
    ⟨fun _ => false, Finset.mem_univ _⟩).choose

theorem evalMLE_maximal {X : Type*} [Fintype X] {n : ℕ}
    (D : BitStr n → FinDist X) (t : ℕ) (xs : Fin t → X) (a : BitStr n) :
    (iidDist (D a) t).prob xs ≤ (iidDist (D (evalMLE D t xs)) t).prob xs := by
  have hspec := (Finset.exists_max_image (Finset.univ : Finset (BitStr n))
    (fun b => (iidDist (D b) t).prob xs)
    ⟨fun _ => false, Finset.mem_univ _⟩).choose_spec
  exact hspec.2 a (Finset.mem_univ a)

/-- **Claim 3.6 (Eq. (29))**: for `n ≥ 1`, `ϵ ≥ 1`, `t = 16 ϵ² n`, and every `z ∈ {0,1}ⁿ`,
the MLE output `z* = Eval(xs)` satisfies `SD(D(z), D(z*)) ≤ 1 / (2 ϵ)` with probability at least
`1 - 2^{-n + 1}` over `xs ← D(z)^{⊗t}`. -/
theorem claim3_6_mle_accuracy {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}
    (hn : 1 ≤ n) (D : BitStr n → FinDist X) {ϵ : ℕ} (hϵ : 1 ≤ ϵ) (z : BitStr n) :
    let t : ℕ := 16 * ϵ ^ 2 * n
    1 - (2 : ℝ) ^ (1 - (n : ℤ)) ≤
      eventProb (iidDist (D z) t)
        (Finset.univ.filter fun xs =>
          tvDist (D z) (D (evalMLE D t xs)) ≤ 1 / (2 * (ϵ : ℝ))) := by
  classical
  intro t
  have ht_pos : 0 < t := by
    dsimp [t]
    have hϵ_pos : 0 < ϵ := lt_of_lt_of_le Nat.zero_lt_one hϵ
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
    positivity
  have hϵR : (0 : ℝ) < (ϵ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hϵ)
  let Bad : Finset (BitStr n) :=
    Finset.univ.filter fun zStar => 1 / (2 * (ϵ : ℝ)) < tvDist (D z) (D zStar)
  have hbad_single : ∀ zStar ∈ Bad,
      eventProb (iidDist (D z) t) (Finset.univ.filter fun xs => evalMLE D t xs = zStar) ≤
        (2 : ℝ) ^ (-(t : ℝ) / (8 * (ϵ : ℝ) ^ 2) + 1) := by
    intro zStar hzStar
    have hgt : 1 / (2 * (ϵ : ℝ)) < tvDist (D z) (D zStar) := (Finset.mem_filter.mp hzStar).2
    have hamp := claim3_8_iid_tv_amplification (D z) (D zStar) t ht_pos hϵR hgt
    have hdom := claim3_9_likelihood_dominance_prob (iidDist (D z) t) (iidDist (D zStar) t) hamp
    have hsub :
        eventProb (iidDist (D z) t) (Finset.univ.filter fun xs => evalMLE D t xs = zStar) ≤
        eventProb (iidDist (D z) t)
          (Finset.univ.filter fun xs => ¬ ((iidDist (D zStar) t).prob xs < (iidDist (D z) t).prob xs)) := by
      refine eventProb_filter_mono _ fun xs hxs => ?_
      have hmax := evalMLE_maximal D t xs z
      rw [hxs] at hmax
      exact not_lt.mpr hmax
    rw [eventProb_filter_compl] at hsub
    linarith
  have hbad_all :
      eventProb (iidDist (D z) t)
        (Finset.univ.filter fun xs => ¬ (tvDist (D z) (D (evalMLE D t xs)) ≤ 1 / (2 * (ϵ : ℝ)))) ≤
      (2 : ℝ) ^ (1 - (n : ℤ)) := by
    have hsub :
        eventProb (iidDist (D z) t)
          (Finset.univ.filter fun xs => ¬ (tvDist (D z) (D (evalMLE D t xs)) ≤ 1 / (2 * (ϵ : ℝ)))) ≤
        eventProb (iidDist (D z) t)
          (Finset.univ.filter fun xs => ∃ zStar : BitStr n, zStar ∈ Bad ∧ evalMLE D t xs = zStar) := by
      refine eventProb_filter_mono _ fun xs hxs => ?_
      refine ⟨evalMLE D t xs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hxs⟩, rfl⟩
    have hunion := eventProb_union_bound (iidDist (D z) t)
      (fun (zStar : BitStr n) xs => zStar ∈ Bad ∧ evalMLE D t xs = zStar)
    have hsum_le :
        (∑ zStar : BitStr n,
          eventProb (iidDist (D z) t)
            (Finset.univ.filter fun xs => zStar ∈ Bad ∧ evalMLE D t xs = zStar)) ≤
        (Fintype.card (BitStr n) : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / (8 * (ϵ : ℝ) ^ 2) + 1) := by
      calc
        ∑ zStar : BitStr n,
            eventProb (iidDist (D z) t)
              (Finset.univ.filter fun xs => zStar ∈ Bad ∧ evalMLE D t xs = zStar)
          ≤ ∑ _ : BitStr n, (2 : ℝ) ^ (-(t : ℝ) / (8 * (ϵ : ℝ) ^ 2) + 1) := by
              refine Finset.sum_le_sum fun zStar _ => ?_
              by_cases hz : zStar ∈ Bad
              · have heq : (Finset.univ.filter fun xs => zStar ∈ Bad ∧ evalMLE D t xs = zStar) =
                    (Finset.univ.filter fun xs => evalMLE D t xs = zStar) := by
                  ext xs; simp [hz]
                rw [heq]
                exact hbad_single zStar hz
              · have hemp : (Finset.univ.filter fun xs => zStar ∈ Bad ∧ evalMLE D t xs = zStar) = ∅ := by
                  ext xs; simp [hz]
                rw [hemp]
                unfold eventProb
                simp only [Finset.sum_empty]
                positivity
        _ = (Fintype.card (BitStr n) : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / (8 * (ϵ : ℝ) ^ 2) + 1) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hcalc : (Fintype.card (BitStr n) : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / (8 * (ϵ : ℝ) ^ 2) + 1) =
        (2 : ℝ) ^ (1 - (n : ℤ)) := by
      rw [card_bitStr]
      have hexp : -(t : ℝ) / (8 * (ϵ : ℝ) ^ 2) + 1 = (1 - 2 * (n : ℝ)) := by
        dsimp [t]
        push_cast
        field_simp [ne_of_gt hϵR]
        ring
      rw [hexp]
      have hcardR : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      rw [hcardR, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      have h1 : (n : ℝ) + (1 - 2 * (n : ℝ)) = ((1 - (n : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [h1, Real.rpow_intCast]
    exact le_trans hsub (le_trans hunion (by rwa [hcalc] at hsum_le))
  rw [eventProb_filter_compl] at hbad_all
  linarith

/-! ## Confirmed source erratum on Claim 3.7 (Eqs. (30), (56)–(58)) and repaired verifier -/

/-- **Confirmed source erratum (`e001`, Claim 3.7 / Eqs. (30), (56)–(58))**:
With the paper's literal verifier threshold `3 / (2 ϵ)` (Eq. (30)), for every `ϵ ≥ 2` there exist
finite distributions `D_z, D_{z*}, D_h` on `Bool` such that `SD(D_z, D_{z*}) < 1 / (2 ϵ)` and
`SD(D_{z*}, D_h) < 3 / (2 ϵ)` (so literal `Vrfy` outputs `⊤`), yet `SD(D_z, D_h) > 1 / ϵ`. -/
theorem claim3_7_literal_threshold_counterexample {ϵ : ℝ} (hϵ : 2 ≤ ϵ) :
    ∃ (pZ pStar pH : FinDist Bool),
      tvDist pZ pStar < 1 / (2 * ϵ) ∧
      tvDist pStar pH < 3 / (2 * ϵ) ∧
      1 / ϵ < tvDist pZ pH := by
  have hϵ_pos : 0 < ϵ := by linarith
  let pZ : FinDist Bool := bernoulliDist 0 le_rfl (by norm_num)
  let pStar : FinDist Bool := bernoulliDist (1 / (3 * ϵ)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
  let pH : FinDist Bool := bernoulliDist (3 / (2 * ϵ)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith)
  have htv_bern : ∀ (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1),
      tvDist (bernoulliDist a ha0 ha1) (bernoulliDist b hb0 hb1) = |a - b| := by
    intro a b ha0 ha1 hb0 hb1
    unfold tvDist bernoulliDist
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hrew : 1 - a - (1 - b) = -(a - b) := by ring
    rw [hrew, abs_neg]
    ring
  refine ⟨pZ, pStar, pH, ?_, ?_, ?_⟩
  · rw [htv_bern, zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [htv_bern]
    have hdiff : 1 / (3 * ϵ) - 3 / (2 * ϵ) = -7 / (6 * ϵ) := by
      field_simp [ne_of_gt hϵ_pos]; ring
    rw [hdiff, abs_div, abs_of_neg (by norm_num : (-7 : ℝ) < 0), abs_of_pos (by positivity)]
    norm_num
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [htv_bern, zero_sub, abs_neg, abs_of_pos (by positivity)]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- **Repaired Claim 3.7 (soundness under threshold `1 / (2 ϵ)`)**: tightening the `Vrfy` acceptance
threshold in Eq. (30) from `3 / (2 ϵ)` to `1 / (2 ϵ)` preserves `Samp` and `t(n) = 16 ϵ² n` while
ensuring both completeness `≥ 1 - 2^{-n+1}` (by Claim 3.6) and soundness `SD(D(z), D(h)) ≤ 1 / ϵ`. -/
theorem repaired_claim3_7_soundness {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : BitStr n → FinDist X) (t : ℕ) {ϵ : ℝ} (z h : BitStr n) (xs : Fin t → X)
    (hgood : tvDist (D z) (D (evalMLE D t xs)) ≤ 1 / (2 * ϵ))
    (hvrfy : tvDist (D (evalMLE D t xs)) (D h) ≤ 1 / (2 * ϵ)) :
    tvDist (D z) (D h) ≤ 1 / ϵ := by
  have htri := tvDist_triangle (D z) (D (evalMLE D t xs)) (D h)
  have hhalf : 1 / (2 * ϵ) + 1 / (2 * ϵ) = 1 / ϵ := by ring
  linarith

/-! ## Definitions 2.15, 2.17, 3.1, 3.14, 3.15 & Lemma 3.4 -/

/-- A one-way puzzle `(Samp, Vrfy)` indexed by security parameter `n`. -/
structure OWPuzz where
  Puzz : ℕ → Type
  Ans : ℕ → Type
  [fintypePuzz : ∀ n, Fintype (Puzz n)]
  [decEqPuzz : ∀ n, DecidableEq (Puzz n)]
  [fintypeAns : ∀ n, Fintype (Ans n)]
  [decEqAns : ∀ n, DecidableEq (Ans n)]
  Samp : ∀ n, FinDist (Puzz n × Ans n)
  Vrfy : ∀ n, Puzz n → Ans n → Bool

attribute [instance] OWPuzz.fintypePuzz OWPuzz.decEqPuzz OWPuzz.fintypeAns OWPuzz.decEqAns

/-- Correctness of an `OWPuzz` (Eqs. (19) & (21)): `Pr[⊤ ← Vrfy(ans, puzz)] ≥ 1 - negl(n)`. -/
def OWPuzz.Correct (P : OWPuzz) : Prop :=
  ∃ μ : ℕ → ℝ, IsNegligible μ ∧
    EventuallyAtTop (fun n =>
      1 - μ n ≤ eventProb (P.Samp n) (Finset.univ.filter fun pa => P.Vrfy n pa.1 pa.2 = true))

/-- Success probability of an adversary `B` against an `OWPuzz` at security parameter `n`. -/
def OWPuzz.advSuccess (P : OWPuzz) (B : ∀ n, P.Puzz n → FinDist (P.Ans n)) (n : ℕ) : ℝ :=
  (P.Samp n).expect fun pa =>
    eventProb (B n pa.1) (Finset.univ.filter fun ans' => P.Vrfy n pa.1 ans' = true)

/-- `(1 - 1 / p(n))`-security of an `OWPuzz` against an adversary predicate `AdvClass`
(Definitions 2.12 & 2.15, Eqs. (20) & (22)). -/
def OWPuzz.WeakSecure (P : OWPuzz)
    (AdvClass : (∀ n, P.Puzz n → FinDist (P.Ans n)) → Prop) (p : PosPoly) : Prop :=
  ∀ B, AdvClass B →
    EventuallyAtTop (fun n => P.advSuccess B n ≤ 1 - 1 / (p n : ℝ))

/-- Infinitely-often `(1 - 1 / p(n))`-security of an `OWPuzz` (Remark 3.2). -/
def OWPuzz.IOWeakSecure (P : OWPuzz)
    (AdvClass : (∀ n, P.Puzz n → FinDist (P.Ans n)) → Prop) (p : PosPoly) : Prop :=
  ∀ B, AdvClass B →
    InfinitelyOften (fun n => P.advSuccess B n ≤ 1 - 1 / (p n : ℝ))

/-- Proper distribution-learning instance `(S, D)` with output length `outLen : PosPoly`. -/
structure ProperDLInstance where
  outLen : PosPoly
  S : ∀ n, FinDist (BitStr n)
  D : ∀ n, BitStr n → FinDist (BitStr (outLen n))

/-- Average-case proper distribution learning success probability of a `t`-sample learner `A`
at accuracy `1 / ϵ(n)` (Eq. (26) / Eq. (131)). -/
noncomputable def ProperDLInstance.learnSuccess (inst : ProperDLInstance)
    (t ϵ : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n))
    (n : ℕ) : ℝ :=
  by
    classical
    exact (jointDist (inst.S n) (fun z => iidDist (inst.D n z) (t n))).expect fun zxs =>
      eventProb (A n zxs.2)
        (Finset.univ.filter fun h => tvDist (inst.D n zxs.1) (inst.D n h) ≤ 1 / (ϵ n : ℝ))

/-- Average-case hardness of proper distribution learning for instance `inst` with parameters
`(ϵ, δ)` against learner class `LearnerClass` (Definitions 3.1 & 3.14). -/
def ProperDLInstance.AvgHard (inst : ProperDLInstance)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly) : Prop :=
  ∀ (t : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)),
    LearnerClass t A →
      EventuallyAtTop (fun n => inst.learnSuccess t ϵ A n ≤ 1 - 1 / (δ n : ℝ))

/-- Infinitely-often average-case hardness of proper distribution learning (Remark 3.2). -/
def ProperDLInstance.IOAvgHard (inst : ProperDLInstance)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly) : Prop :=
  ∀ (t : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)),
    LearnerClass t A →
      InfinitelyOften (fun n => inst.learnSuccess t ϵ A n ≤ 1 - 1 / (δ n : ℝ))

/-- Explicit sample-count polynomial `t(n) = 16 ϵ(n)² max(1, n)` for Lemma 3.4. -/
def lemma3_4_samplePoly (ϵ : PosPoly) : PosPoly :=
  PosPoly.scale 16 (by norm_num) (PosPoly.mul (PosPoly.pow ϵ 2) PosPoly.idMaxOne)

/-- Explicit `(Samp, Vrfy)` OWPuzz constructed from `(S, D)` in Lemma 3.4, with the repaired
Claim 3.7 threshold `1 / (2 ϵ(n))` in `Vrfy`. -/
noncomputable def lemma3_4_owpuzz (inst : ProperDLInstance) (ϵ : PosPoly) : OWPuzz where
  Puzz n := Fin (lemma3_4_samplePoly ϵ n) → BitStr (inst.outLen n)
  Ans n := BitStr n
  Samp n :=
    mapDist Prod.swap (jointDist (inst.S n) (fun z => iidDist (inst.D n z) (lemma3_4_samplePoly ϵ n)))
  Vrfy n xs h :=
    by
      classical
      exact decide (tvDist (inst.D n (evalMLE (inst.D n) (lemma3_4_samplePoly ϵ n) xs)) (inst.D n h)
        ≤ 1 / (2 * (ϵ n : ℝ)))

/-- Correctness of `lemma3_4_owpuzz`: `Pr[⊤ ← Vrfy(puzz, ans)] ≥ 1 - 2^{-n + 1}` for all `n ≥ 1`,
hence `≥ 1 - negl(n)` (Eq. (32)). -/
theorem lemma3_4_owpuzz_correct (inst : ProperDLInstance) (ϵ : PosPoly) :
    (lemma3_4_owpuzz inst ϵ).Correct := by
  classical
  refine ⟨fun n => (2 : ℝ) ^ (1 - (n : ℤ)), isNegligible_two_pow_one_sub, ⟨1, fun n hn => ?_⟩⟩
  have hmax : max 1 n = n := max_eq_right hn
  have ht_eq : lemma3_4_samplePoly ϵ n = 16 * (ϵ n) ^ 2 * n := by
    simp [lemma3_4_samplePoly, PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.pow,
      PosPoly.idMaxOne, hmax, mul_assoc]
  have hev :
      eventProb ((lemma3_4_owpuzz inst ϵ).Samp n)
        (Finset.univ.filter fun pa => (lemma3_4_owpuzz inst ϵ).Vrfy n pa.1 pa.2 = true) =
      (inst.S n).expect fun z =>
        eventProb (iidDist (inst.D n z) (lemma3_4_samplePoly ϵ n))
          (Finset.univ.filter fun xs =>
            tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) (lemma3_4_samplePoly ϵ n) xs))
              ≤ 1 / (2 * (ϵ n : ℝ))) := by
    change eventProb
        (mapDist Prod.swap (jointDist (inst.S n) (fun z => iidDist (inst.D n z) (lemma3_4_samplePoly ϵ n))))
        (Finset.univ.filter fun pa => (lemma3_4_owpuzz inst ϵ).Vrfy n pa.1 pa.2 = true) = _
    rw [eventProb_mapDist]
    have hfilt :
        (Finset.univ.filter fun zx : BitStr n × (Fin (lemma3_4_samplePoly ϵ n) → BitStr (inst.outLen n)) =>
          Prod.swap zx ∈ Finset.univ.filter fun pa => (lemma3_4_owpuzz inst ϵ).Vrfy n pa.1 pa.2 = true) =
        (Finset.univ.filter fun zx =>
          tvDist (inst.D n zx.1) (inst.D n (evalMLE (inst.D n) (lemma3_4_samplePoly ϵ n) zx.2))
            ≤ 1 / (2 * (ϵ n : ℝ))) := by
      ext ⟨z, xs⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.swap_prod_mk, lemma3_4_owpuzz,
        decide_eq_true_eq, tvDist_comm]
    rw [hfilt]
    exact eventProb_jointDist_eq_expect (inst.S n)
      (fun z => iidDist (inst.D n z) (lemma3_4_samplePoly ϵ n))
      (fun z xs => tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) (lemma3_4_samplePoly ϵ n) xs))
        ≤ 1 / (2 * (ϵ n : ℝ)))
  dsimp only
  rw [hev]
  have hpoint : ∀ z : BitStr n,
      1 - (2 : ℝ) ^ (1 - (n : ℤ)) ≤
        eventProb (iidDist (inst.D n z) (lemma3_4_samplePoly ϵ n))
          (Finset.univ.filter fun xs =>
            tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) (lemma3_4_samplePoly ϵ n) xs))
              ≤ 1 / (2 * (ϵ n : ℝ))) := by
    intro z
    have hcast : ∀ k, k = 16 * (ϵ n) ^ 2 * n →
        1 - (2 : ℝ) ^ (1 - (n : ℤ)) ≤
          eventProb (iidDist (inst.D n z) k)
            (Finset.univ.filter fun xs =>
              tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) k xs)) ≤ 1 / (2 * (ϵ n : ℝ))) := by
      rintro _ rfl
      exact claim3_6_mle_accuracy hn (inst.D n) (ϵ.pos n) z
    exact hcast _ ht_eq
  unfold expect
  calc
    1 - (2 : ℝ) ^ (1 - (n : ℤ))
      = ∑ z : BitStr n, (inst.S n).prob z * (1 - (2 : ℝ) ^ (1 - (n : ℤ))) := by
          rw [← Finset.sum_mul, (inst.S n).sum_one, one_mul]
    _ ≤ ∑ z : BitStr n, (inst.S n).prob z *
          eventProb (iidDist (inst.D n z) (lemma3_4_samplePoly ϵ n))
            (Finset.univ.filter fun xs =>
              tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) (lemma3_4_samplePoly ϵ n) xs))
                ≤ 1 / (2 * (ϵ n : ℝ))) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint z) ((inst.S n).nonneg z)

/-- Core single-parameter transfer in Lemma 3.4 (Eqs. (33)–(43)):
if `B` breaks `lemma3_4_owpuzz inst ϵ` with success probability `≥ 1 - 1 / (9 δ²)` at security
parameter `n ≥ 1` where `2^{-n+1} ≤ 1 / (3 δ)`, then `B` (used directly as a `t`-sample learner)
learns `(S, D)` to TV error `≤ 1 / ϵ` with probability strictly greater than `1 - 1 / δ` (in fact
at least `1 - 1 / δ + 2 / (9 δ²)`). -/
theorem lemma3_4_security_step (inst : ProperDLInstance) (ϵ δ : PosPoly)
    (B : ∀ n, (Fin (lemma3_4_samplePoly ϵ n) → BitStr (inst.outLen n)) → FinDist (BitStr n))
    (n : ℕ) (hn : 1 ≤ n)
    (hnegl : (2 : ℝ) ^ (1 - (n : ℤ)) ≤ 1 / (3 * (δ n : ℝ)))
    (hbreak : 1 - 1 / (9 * ((δ n : ℝ) ^ 2)) ≤ (lemma3_4_owpuzz inst ϵ).advSuccess B n) :
    1 - 1 / (δ n : ℝ) < inst.learnSuccess (lemma3_4_samplePoly ϵ) ϵ B n := by
  classical
  set t : ℕ := lemma3_4_samplePoly ϵ n
  set J := jointDist (inst.S n) (fun z => iidDist (inst.D n z) t)
  have hδ_pos : (0 : ℝ) < (δ n : ℝ) := δ.cast_pos n
  have hadv_eq :
      (lemma3_4_owpuzz inst ϵ).advSuccess B n =
      J.expect (fun zxs =>
        eventProb (B n zxs.2)
          (Finset.univ.filter fun h =>
            tvDist (inst.D n (evalMLE (inst.D n) t zxs.2)) (inst.D n h) ≤ 1 / (2 * (ϵ n : ℝ)))) := by
    unfold OWPuzz.advSuccess lemma3_4_owpuzz
    change (mapDist Prod.swap J).expect _ = _
    unfold mapDist
    rw [expect_bindDist]
    refine Finset.sum_congr rfl fun zxs _ => ?_
    congr 1
    unfold expect pointDist
    dsimp only
    rw [Finset.sum_eq_single (Prod.swap zxs)]
    · simp only [↓reduceIte, one_mul, Prod.fst_swap, decide_eq_true_eq]
      rfl
    · intro pa _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hadv_eq] at hbreak
  let fVrfy : BitStr n × (Fin t → BitStr (inst.outLen n)) → ℝ := fun zxs =>
    eventProb (B n zxs.2)
      (Finset.univ.filter fun h =>
        tvDist (inst.D n (evalMLE (inst.D n) t zxs.2)) (inst.D n h) ≤ 1 / (2 * (ϵ n : ℝ)))
  have havg :
      1 - 1 / (3 * (δ n : ℝ)) ≤
        eventProb J (Finset.univ.filter fun zxs => 1 - 1 / (3 * (δ n : ℝ)) ≤ fVrfy zxs) := by
    refine standard_averaging_argument J fVrfy (a := 1 / (3 * (δ n : ℝ)))
      (b := 1 / (3 * (δ n : ℝ))) (by positivity) (fun zxs => eventProb_le_one _ _) ?_
    have hmul : 1 / (3 * (δ n : ℝ)) * (1 / (3 * (δ n : ℝ))) = 1 / (9 * (δ n : ℝ) ^ 2) := by
      field_simp [ne_of_gt hδ_pos]; ring
    rw [hmul]
    exact hbreak
  have hmle :
      1 - (2 : ℝ) ^ (1 - (n : ℤ)) ≤
        eventProb J (Finset.univ.filter fun zxs =>
          tvDist (inst.D n zxs.1) (inst.D n (evalMLE (inst.D n) t zxs.2)) ≤ 1 / (2 * (ϵ n : ℝ))) := by
    have hmax : max 1 n = n := max_eq_right hn
    have ht_eq : t = 16 * (ϵ n) ^ 2 * n := by
      simp [t, lemma3_4_samplePoly, PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.pow,
        PosPoly.idMaxOne, hmax, mul_assoc]
    have heq_j := eventProb_jointDist_eq_expect (inst.S n)
      (fun z => iidDist (inst.D n z) t)
      (fun z xs => tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) t xs)) ≤ 1 / (2 * (ϵ n : ℝ)))
    rw [show eventProb J
        (Finset.univ.filter fun zxs =>
          tvDist (inst.D n zxs.1) (inst.D n (evalMLE (inst.D n) t zxs.2)) ≤ 1 / (2 * (ϵ n : ℝ))) =
      (inst.S n).expect (fun z =>
        eventProb (iidDist (inst.D n z) t)
          (Finset.univ.filter fun xs =>
            tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) t xs)) ≤ 1 / (2 * (ϵ n : ℝ)))) from heq_j]
    unfold expect
    calc
      1 - (2 : ℝ) ^ (1 - (n : ℤ))
        = ∑ z : BitStr n, (inst.S n).prob z * (1 - (2 : ℝ) ^ (1 - (n : ℤ))) := by
            rw [← Finset.sum_mul, (inst.S n).sum_one, one_mul]
      _ ≤ ∑ z : BitStr n, (inst.S n).prob z *
            eventProb (iidDist (inst.D n z) t)
              (Finset.univ.filter fun xs =>
                tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) t xs)) ≤ 1 / (2 * (ϵ n : ℝ))) := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ((inst.S n).nonneg z)
          have hcast : ∀ k, k = 16 * (ϵ n) ^ 2 * n →
              1 - (2 : ℝ) ^ (1 - (n : ℤ)) ≤
                eventProb (iidDist (inst.D n z) k)
                  (Finset.univ.filter fun xs =>
                    tvDist (inst.D n z) (inst.D n (evalMLE (inst.D n) k xs)) ≤ 1 / (2 * (ϵ n : ℝ))) := by
            rintro _ rfl
            exact claim3_6_mle_accuracy hn (inst.D n) (ϵ.pos n) z
          exact hcast t ht_eq
  let Good : BitStr n × (Fin t → BitStr (inst.outLen n)) → Prop := fun zxs =>
    tvDist (inst.D n zxs.1) (inst.D n (evalMLE (inst.D n) t zxs.2)) ≤ 1 / (2 * (ϵ n : ℝ)) ∧
    1 - 1 / (3 * (δ n : ℝ)) ≤ fVrfy zxs
  have hGood_prob : 1 - 2 / (3 * (δ n : ℝ)) ≤ eventProb J (Finset.univ.filter Good) := by
    have hinter := eventProb_inter_ge J
      (fun zxs => tvDist (inst.D n zxs.1) (inst.D n (evalMLE (inst.D n) t zxs.2)) ≤ 1 / (2 * (ϵ n : ℝ)))
      (fun zxs => 1 - 1 / (3 * (δ n : ℝ)) ≤ fVrfy zxs)
    have h23 : 1 / (3 * (δ n : ℝ)) + 1 / (3 * (δ n : ℝ)) = 2 / (3 * (δ n : ℝ)) := by ring
    linarith
  have hlearn_ge :
      (1 - 2 / (3 * (δ n : ℝ))) * (1 - 1 / (3 * (δ n : ℝ))) ≤
        inst.learnSuccess (lemma3_4_samplePoly ϵ) ϵ B n := by
    unfold ProperDLInstance.learnSuccess
    change (1 - 2 / (3 * (δ n : ℝ))) * (1 - 1 / (3 * (δ n : ℝ))) ≤ J.expect _
    unfold expect
    calc
      (1 - 2 / (3 * (δ n : ℝ))) * (1 - 1 / (3 * (δ n : ℝ)))
        ≤ eventProb J (Finset.univ.filter Good) * (1 - 1 / (3 * (δ n : ℝ))) := by
            refine mul_le_mul_of_nonneg_right hGood_prob ?_
            have h1 : (1 : ℝ) ≤ (δ n : ℝ) := Nat.one_le_cast.mpr (δ.pos n)
            have h2 : 1 / (3 * (δ n : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith
            linarith
      _ = ∑ zxs ∈ Finset.univ.filter Good, J.prob zxs * (1 - 1 / (3 * (δ n : ℝ))) := by
            unfold eventProb
            rw [Finset.sum_mul]
      _ ≤ ∑ zxs ∈ Finset.univ.filter Good,
            J.prob zxs * eventProb (B n zxs.2)
              (Finset.univ.filter fun h => tvDist (inst.D n zxs.1) (inst.D n h) ≤ 1 / (ϵ n : ℝ)) := by
            refine Finset.sum_le_sum fun zxs hzxs => mul_le_mul_of_nonneg_left ?_ (J.nonneg zxs)
            have hG : Good zxs := (Finset.mem_filter.mp hzxs).2
            have hmono : fVrfy zxs ≤
                eventProb (B n zxs.2)
                  (Finset.univ.filter fun h => tvDist (inst.D n zxs.1) (inst.D n h) ≤ 1 / (ϵ n : ℝ)) :=
              eventProb_filter_mono (B n zxs.2) fun h hh =>
                repaired_claim3_7_soundness (inst.D n) t zxs.1 h zxs.2 hG.1 hh
            exact le_trans hG.2 hmono
      _ ≤ ∑ zxs : BitStr n × (Fin t → BitStr (inst.outLen n)),
            J.prob zxs * eventProb (B n zxs.2)
              (Finset.univ.filter fun h => tvDist (inst.D n zxs.1) (inst.D n h) ≤ 1 / (ϵ n : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun zxs =>
              mul_nonneg (J.nonneg zxs) (eventProb_nonneg _ _)
  have hprod :
      1 - 1 / (δ n : ℝ) < (1 - 2 / (3 * (δ n : ℝ))) * (1 - 1 / (3 * (δ n : ℝ))) := by
    have hident :
        (1 - 2 / (3 * (δ n : ℝ))) * (1 - 1 / (3 * (δ n : ℝ))) - (1 - 1 / (δ n : ℝ)) =
        2 / (9 * (δ n : ℝ) ^ 2) := by
      field_simp [ne_of_gt hδ_pos]; ring
    have hpos : 0 < 2 / (9 * (δ n : ℝ) ^ 2) := by positivity
    linarith
  exact lt_of_lt_of_le hprod hlearn_ge

/-- **Lemma 3.4 (weak OWPuzz construction)**: average-case hardness of proper distribution learning
for `(S, D)` with parameters `(ϵ, δ)` implies that `lemma3_4_owpuzz inst ϵ` is a correct OWPuzz
with `(1 - 1 / (9 δ²))`-security against the same efficient algorithm class. -/
theorem lemma3_4_proper_qdl_implies_weak_owpuzz (inst : ProperDLInstance)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly)
    (hhard : inst.AvgHard LearnerClass ϵ δ) :
    let P := lemma3_4_owpuzz inst ϵ
    P.Correct ∧
      P.WeakSecure (LearnerClass (lemma3_4_samplePoly ϵ))
        (PosPoly.scale 9 (by norm_num) (PosPoly.pow δ 2)) := by
  intro P
  refine ⟨lemma3_4_owpuzz_correct inst ϵ, ?_⟩
  intro B hB
  by_contra hnot
  rw [not_eventuallyAtTop_iff] at hnot
  have hhardB : EventuallyAtTop (fun n => inst.learnSuccess (lemma3_4_samplePoly ϵ) ϵ B n ≤ 1 - 1 / (δ n : ℝ)) :=
    hhard (lemma3_4_samplePoly ϵ) B hB
  have hnegl : EventuallyAtTop (fun n => (2 : ℝ) ^ (1 - (n : ℤ)) ≤ 1 / (3 * (δ n : ℝ))) := by
    have h := isNegligible_eventually_lt_inv_poly isNegligible_two_pow_one_sub
      (PosPoly.scale 3 (by norm_num) δ)
    rcases h with ⟨N, hN⟩
    refine ⟨N, fun n hn => le_of_lt ?_⟩
    have h1 := hN n hn
    dsimp only at h1
    rw [abs_of_pos (by positivity)] at h1
    simpa [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul] using h1
  have hge1 : EventuallyAtTop (fun n => 1 ≤ n) := ⟨1, fun _ hn => hn⟩
  have hev := eventuallyAtTop_and hhardB (eventuallyAtTop_and hnegl hge1)
  have hio := infinitelyOften_and_eventuallyAtTop hnot hev
  obtain ⟨n, _, hgt, hle, hle_negl, hn1⟩ := hio 0
  have hbreak : 1 - 1 / (9 * (δ n : ℝ) ^ 2) ≤ P.advSuccess B n := by
    have hgt' := le_of_lt (lt_of_not_ge hgt)
    simpa [PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.pow, Nat.cast_mul, Nat.cast_pow] using hgt'
  have hstrict := lemma3_4_security_step inst ϵ δ B n hn1 hle_negl hbreak
  linarith

/-- **Remark 3.2 (infinitely-often variant of Lemma 3.4)**: infinitely-often average-case hardness
of proper distribution learning yields an infinitely-often `(1 - 1 / (9 δ²))`-secure OWPuzz. -/
theorem remark3_2_io_proper_qdl_implies_io_weak_owpuzz (inst : ProperDLInstance)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly)
    (hhard : inst.IOAvgHard LearnerClass ϵ δ) :
    let P := lemma3_4_owpuzz inst ϵ
    P.Correct ∧
      P.IOWeakSecure (LearnerClass (lemma3_4_samplePoly ϵ))
        (PosPoly.scale 9 (by norm_num) (PosPoly.pow δ 2)) := by
  intro P
  refine ⟨lemma3_4_owpuzz_correct inst ϵ, ?_⟩
  intro B hB
  by_contra hnot
  rw [not_infinitelyOften_iff] at hnot
  have hhardB : InfinitelyOften (fun n => inst.learnSuccess (lemma3_4_samplePoly ϵ) ϵ B n ≤ 1 - 1 / (δ n : ℝ)) :=
    hhard (lemma3_4_samplePoly ϵ) B hB
  have hnegl : EventuallyAtTop (fun n => (2 : ℝ) ^ (1 - (n : ℤ)) ≤ 1 / (3 * (δ n : ℝ))) := by
    have h := isNegligible_eventually_lt_inv_poly isNegligible_two_pow_one_sub
      (PosPoly.scale 3 (by norm_num) δ)
    rcases h with ⟨N, hN⟩
    refine ⟨N, fun n hn => le_of_lt ?_⟩
    have h1 := hN n hn
    dsimp only at h1
    rw [abs_of_pos (by positivity)] at h1
    simpa [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul] using h1
  have hge1 : EventuallyAtTop (fun n => 1 ≤ n) := ⟨1, fun _ hn => hn⟩
  have hev := eventuallyAtTop_and hnot (eventuallyAtTop_and hnegl hge1)
  have hio := infinitelyOften_and_eventuallyAtTop hhardB hev
  obtain ⟨n, _, hle, hgt, hle_negl, hn1⟩ := hio 0
  have hbreak : 1 - 1 / (9 * (δ n : ℝ) ^ 2) ≤ P.advSuccess B n := by
    have hgt' := le_of_lt (lt_of_not_ge hgt)
    simpa [PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.pow, Nat.cast_mul, Nat.cast_pow] using hgt'
  have hstrict := lemma3_4_security_step inst ϵ δ B n hn1 hle_negl hbreak
  linarith

/-! ## Lemma 3.5 & Claims 3.10–3.13: `nuQPRG` ⇒ average-case proper distribution learning hardness -/

/-- Non-uniform quantum pseudorandom generator (Definition 2.17):
`Gen(1ⁿ, μ)` takes advice `μ ∈ [n]` (modeled by `Fin (max 1 n)`, exact cardinality `n` for `n ≥ 1`)
and outputs an `n`-bit string. -/
structure NuQPRG where
  Gen : ∀ n, Fin (max 1 n) → FinDist (BitStr n)

/-- Security of a `NuQPRG` against a distinguisher class `DistClass` (Definition 2.17, Eqs. (23)–(25)):
for each `n`, there exists `μ* ∈ [n]` such that `Gen(1ⁿ, μ*)` is statistically far from `U_n`
(`≥ 1 - negl(n)`) and computationally indistinguishable from `U_n` under any `t(n)` i.i.d. samples
for every distinguisher in `DistClass`. -/
def NuQPRG.Secure (G : NuQPRG)
    (DistClass : ∀ t : PosPoly, ((∀ n, (Fin (t n) → BitStr n) → FinDist Bool) → Prop)) : Prop :=
  ∃ (μStar : ∀ n, Fin (max 1 n)) (ν : ℕ → ℝ),
    IsNegligible ν ∧
    EventuallyAtTop (fun n => 1 - ν n ≤ tvDist (G.Gen n (μStar n)) (uniformDist (BitStr n))) ∧
    ∀ (t : PosPoly) (B : ∀ n, (Fin (t n) → BitStr n) → FinDist Bool),
      DistClass t B →
      ∃ η : ℕ → ℝ, IsNegligible η ∧
        EventuallyAtTop (fun n =>
          |(iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (B n xs).prob true) -
            (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (B n xs).prob true)| ≤ η n)

/-- Elementary bound `2 * n ≤ 2 ^ n` for all `n ≥ 1`. -/
private lemma two_mul_le_two_pow {n : ℕ} (hn : 1 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ihm =>
      have h2 : 2 ≤ 2 ^ m := by
        calc
          2 = 2 * 1 := by ring
          _ ≤ 2 * m := Nat.mul_le_mul_left 2 hm
          _ ≤ 2 ^ m := ihm
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

/-- Elementary bound `n ≤ 2 ^ n` for all `n`. -/
theorem le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ihm =>
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

/-- Canonical equivalence `BitStr n ≃ Fin (2 ^ n)`. -/
noncomputable def bitStrEquivFin (n : ℕ) : BitStr n ≃ Fin (2 ^ n) :=
  (Fintype.equivFin (BitStr n)).trans (finCongr (card_bitStr n))

/-- Injective encoding of `(μ, b) ∈ Fin n × Bool` into `BitStr n` for `n ≥ 1` (using `2n ≤ 2ⁿ`). -/
noncomputable def encodeNuKey {n : ℕ} (hn : 1 ≤ n) (μ : Fin n) (b : Bool) : BitStr n :=
  (bitStrEquivFin n).symm ⟨2 * μ.val + if b then 1 else 0, by
    have h1 := two_mul_le_two_pow hn
    have h2 := μ.isLt
    split_ifs <;> omega⟩

/-- Partial inverse decoding `BitStr n → Option (Fin n × Bool)` for `n ≥ 1`. -/
noncomputable def decodeNuKey {n : ℕ} (_hn : 1 ≤ n) (z : BitStr n) : Option (Fin n × Bool) :=
  let idx := (bitStrEquivFin n z).val
  if h : idx < 2 * n then
    some (⟨idx / 2, by omega⟩, decide (idx % 2 = 1))
  else
    none

theorem decodeNuKey_encodeNuKey {n : ℕ} (hn : 1 ≤ n) (μ : Fin n) (b : Bool) :
    decodeNuKey hn (encodeNuKey hn μ b) = some (μ, b) := by
  unfold decodeNuKey encodeNuKey
  simp only [Equiv.apply_symm_apply]
  have hlt : 2 * μ.val + (if b then 1 else 0) < 2 * n := by
    have := μ.isLt
    cases b
    · simp
    · simp; omega
  simp only [hlt, ↓reduceDIte]
  congr 1
  cases b
  · exact Prod.ext (Fin.ext (by simp)) (by simp)
  · exact Prod.ext (Fin.ext (by simp only [↓reduceIte]; omega)) (by simp)

theorem encodeNuKey_injective {n : ℕ} (hn : 1 ≤ n) {μ₁ μ₂ : Fin n} {b₁ b₂ : Bool}
    (h : encodeNuKey hn μ₁ b₁ = encodeNuKey hn μ₂ b₂) : μ₁ = μ₂ ∧ b₁ = b₂ := by
  have hdec := congrArg (decodeNuKey hn) h
  rw [decodeNuKey_encodeNuKey, decodeNuKey_encodeNuKey] at hdec
  have heq := Option.some.inj hdec
  exact Prod.mk.inj heq

/-- Output length polynomial `n ↦ 2 * n + 1` for the Lemma 3.5 construction `(S, D)`. -/
def nuQPRGOutLen : PosPoly :=
  PosPoly.add (PosPoly.scale 2 (by norm_num) PosPoly.idMaxOne) (PosPoly.const 1 le_rfl)

/-- Pack `(ξ : BitStr n, μ : Fin n, valid : Bool)` into `BitStr (nuQPRGOutLen n)` for `n ≥ 1`. -/
noncomputable def packNuOut {n : ℕ} (_hn : 1 ≤ n) (ξ : BitStr n) (μ : Fin n) (valid : Bool) :
    BitStr (nuQPRGOutLen n) :=
  fun i =>
    if h1 : i.val < n then
      ξ ⟨i.val, h1⟩
    else if h2 : i.val < 2 * n then
      ((bitStrEquivFin n).symm ⟨μ.val, lt_of_lt_of_le μ.isLt (le_two_pow n)⟩) ⟨i.val - n, by omega⟩
    else
      valid

theorem packNuOut_injective {n : ℕ} (hn : 1 ≤ n)
    {ξ₁ ξ₂ : BitStr n} {μ₁ μ₂ : Fin n} {v₁ v₂ : Bool}
    (h : packNuOut hn ξ₁ μ₁ v₁ = packNuOut hn ξ₂ μ₂ v₂) :
    ξ₁ = ξ₂ ∧ μ₁ = μ₂ ∧ v₁ = v₂ := by
  have hlen : nuQPRGOutLen n = 2 * n + 1 := by
    simp [nuQPRGOutLen, PosPoly.add, PosPoly.scale, PosPoly.const, PosPoly.mul,
      PosPoly.idMaxOne, max_eq_right hn]
  have hξ : ξ₁ = ξ₂ := by
    funext j
    have hi : j.val < nuQPRGOutLen n := by omega
    have hfun := congrFun h ⟨j.val, hi⟩
    simpa [packNuOut, j.isLt] using hfun
  have hμ : μ₁ = μ₂ := by
    have hbits : (bitStrEquivFin n).symm ⟨μ₁.val, lt_of_lt_of_le μ₁.isLt (le_two_pow n)⟩ =
        (bitStrEquivFin n).symm ⟨μ₂.val, lt_of_lt_of_le μ₂.isLt (le_two_pow n)⟩ := by
      funext j
      have hi : n + j.val < nuQPRGOutLen n := by omega
      have hfun := congrFun h ⟨n + j.val, hi⟩
      have h1 : ¬ (n + j.val < n) := by omega
      have h2 : n + j.val < 2 * n := by omega
      have hsub : n + j.val - n = j.val := by omega
      simpa [packNuOut, h1, h2, hsub] using hfun
    have hinj := (bitStrEquivFin n).symm.injective hbits
    exact Fin.ext (by simpa using congrArg Fin.val hinj)
  have hv : v₁ = v₂ := by
    have hi : 2 * n < nuQPRGOutLen n := by omega
    have hfun := congrFun h ⟨2 * n, hi⟩
    have h1 : ¬ (2 * n < n) := by omega
    have h2 : ¬ (2 * n < 2 * n) := by omega
    simpa [packNuOut, h1, h2] using hfun
  exact ⟨hξ, hμ, hv⟩

/-- TV distance is preserved by injective pushforward `mapDist f`. -/
theorem tvDist_mapDist_injective {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (p q : FinDist X) :
    tvDist (mapDist f p) (mapDist f q) = tvDist p q := by
  classical
  unfold tvDist
  congr 1
  have hprob : ∀ (r : FinDist X) (y : Y),
      (mapDist f r).prob y = if h : ∃ x, f x = y then r.prob h.choose else 0 := by
    intro r y
    rw [prob_mapDist]
    by_cases h : ∃ x, f x = y
    · simp only [h, ↓reduceDIte]
      rw [Finset.sum_eq_single h.choose]
      · simp [h.choose_spec]
      · intro x _ hne
        have hfx : f x ≠ y := fun heq => hne (hf (heq.trans h.choose_spec.symm))
        simp [hfx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceDIte]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hfx : f x ≠ y := fun heq => h ⟨x, heq⟩
      simp [hfx]
  have hsplit :
      (∑ y : Y, |(mapDist f p).prob y - (mapDist f q).prob y|) =
      ∑ y ∈ Finset.univ.image f, |(mapDist f p).prob y - (mapDist f q).prob y| := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hno : ¬ ∃ x, f x = y := by
      intro ⟨x, hx⟩
      exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩)
    rw [hprob p y, hprob q y]
    simp [hno]
  rw [hsplit, Finset.sum_image (fun x₁ _ x₂ _ h => hf h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hprob p (f x), hprob q (f x)]
  have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = x := hf hex.choose_spec
  rw [hch]

/-- TV distance equals `1` for distributions with disjoint supports. -/
theorem tvDist_eq_one_of_disjoint_support {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (hdisj : ∀ x, p.prob x = 0 ∨ q.prob x = 0) :
    tvDist p q = 1 := by
  unfold tvDist
  have hsum : (∑ x : X, |p.prob x - q.prob x|) = 2 := by
    have hpoint : ∀ x : X, |p.prob x - q.prob x| = p.prob x + q.prob x := by
      intro x
      rcases hdisj x with hp | hq
      · rw [hp, zero_sub, abs_neg, abs_of_nonneg (q.nonneg x), zero_add]
      · rw [hq, sub_zero, abs_of_nonneg (p.nonneg x), add_zero]
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, p.sum_one, q.sum_one]
    norm_num
  rw [hsum]; norm_num

/-- Explicit `(S, D)` proper distribution learning instance constructed from `Gen : NuQPRG` in
Lemma 3.5 (lines 1189–1196):
for `n ≥ 1`, `S(1ⁿ)` samples `(μ, b)` uniformly from `[n] × {0, 1}` (encoded into `BitStr n`);
`D(1ⁿ, z)` outputs `packNuOut (ξ, μ, true)` with `ξ ← Gen(1ⁿ, μ)` if `b = false`,
`ξ ← U_n` if `b = true`, and `packNuOut (0ⁿ, 0, false)` for out-of-range keys `z`. -/
@[reducible] noncomputable def nuQPRG_instance (G : NuQPRG) : ProperDLInstance where
  outLen := nuQPRGOutLen
  S n :=
    if hn : 1 ≤ n then
      mapDist (fun μb : Fin n × Bool => encodeNuKey hn μb.1 μb.2)
        (@uniformDist (Fin n × Bool) _ ⟨(⟨0, hn⟩, false)⟩)
    else
      uniformDist (BitStr n)
  D n z :=
    if hn : 1 ≤ n then
      match decodeNuKey hn z with
      | some (μ, false) =>
          mapDist (fun ξ => packNuOut hn ξ μ true) (G.Gen n ⟨μ.val, by omega⟩)
      | some (μ, true) =>
          mapDist (fun ξ => packNuOut hn ξ μ true) (uniformDist (BitStr n))
      | none =>
          pointDist (packNuOut hn (fun _ => false) ⟨0, hn⟩ false)
    else
      uniformDist (BitStr (nuQPRGOutLen n))

/-- Separation of `nuQPRG_instance G` distributions: for `n ≥ 1`, if `SD(Gen(1ⁿ, μ), U_n) > 1 / n`
and `SD(D(1ⁿ, encode(μ, b)), D(1ⁿ, h)) ≤ 1 / n`, then `h = encode(μ, b)` (Eqs. (119)–(122)). -/
theorem nuQPRG_D_close_implies_eq (G : NuQPRG) {n : ℕ} (hn : 2 ≤ n) (μ : Fin n) (b : Bool)
    (h : BitStr n)
    (hfar : 1 / (n : ℝ) < tvDist (G.Gen n ⟨μ.val, by omega⟩) (uniformDist (BitStr n)))
    (hclose : tvDist ((nuQPRG_instance G).D n (encodeNuKey (by omega : 1 ≤ n) μ b))
      ((nuQPRG_instance G).D n h) ≤ 1 / (n : ℝ)) :
    h = encodeNuKey (by omega : 1 ≤ n) μ b := by
  have hn1 : 1 ≤ n := by omega
  have hinv_lt_one : 1 / (n : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ))]
    exact_mod_cast (show 1 < n by omega)
  have hD_valid : ∀ (μ' : Fin n) (b' : Bool),
      (nuQPRG_instance G).D n (encodeNuKey hn1 μ' b') =
        mapDist (fun ξ => packNuOut hn1 ξ μ' true)
          (if b' then uniformDist (BitStr n) else G.Gen n ⟨μ'.val, by omega⟩) := by
    intro μ' b'
    unfold nuQPRG_instance
    simp only [hn1, ↓reduceDIte, decodeNuKey_encodeNuKey]
    cases b' <;> rfl
  have hD_any : (nuQPRG_instance G).D n h =
      match decodeNuKey hn1 h with
      | some (μ', false) =>
          mapDist (fun ξ => packNuOut hn1 ξ μ' true) (G.Gen n ⟨μ'.val, by omega⟩)
      | some (μ', true) =>
          mapDist (fun ξ => packNuOut hn1 ξ μ' true) (uniformDist (BitStr n))
      | none =>
          pointDist (packNuOut hn1 (fun _ => false) ⟨0, hn1⟩ false) := by
    unfold nuQPRG_instance
    simp only [hn1, ↓reduceDIte]
  rw [hD_valid μ b, hD_any] at hclose
  cases hdec : decodeNuKey hn1 h with
  | none =>
      rw [hdec] at hclose
      dsimp only at hclose
      have htv1 : tvDist
          (mapDist (fun ξ => packNuOut hn1 ξ μ true)
            (if b then uniformDist (BitStr n) else G.Gen n ⟨μ.val, by omega⟩))
          (pointDist (packNuOut hn1 (fun _ => false) ⟨0, hn1⟩ false)) = 1 := by
        apply tvDist_eq_one_of_disjoint_support
        intro y
        by_cases hy : y = packNuOut hn1 (fun _ => false) ⟨0, hn1⟩ false
        · left
          rw [prob_mapDist]
          refine Finset.sum_eq_zero fun ξ _ => ?_
          have hne : packNuOut hn1 ξ μ true ≠ y := by
            intro heq
            rw [hy] at heq
            have h3 := (packNuOut_injective hn1 heq).2.2
            simp at h3
          simp [hne]
        · right
          simp [pointDist, hy]
      rw [htv1] at hclose
      linarith
  | some p =>
      rcases p with ⟨μ', b'⟩
      rw [hdec] at hclose
      have hreconstruct : h = encodeNuKey hn1 μ' b' := by
        unfold decodeNuKey at hdec
        dsimp only at hdec
        split_ifs at hdec with hlt
        · have hpair := Option.some.inj hdec
          have hμ' : μ'.val = (bitStrEquivFin n h).val / 2 := by
            have := congrArg (fun q => q.1.val) hpair
            simpa using this.symm
          have hb' : b' = decide ((bitStrEquivFin n h).val % 2 = 1) := by
            have := congrArg Prod.snd hpair
            simpa using this.symm
          unfold encodeNuKey
          apply (bitStrEquivFin n).injective
          simp only [Equiv.apply_symm_apply]
          ext
          simp only
          rw [hμ', hb']
          have hmod : (bitStrEquivFin n h).val % 2 = 0 ∨ (bitStrEquivFin n h).val % 2 = 1 := by omega
          rcases hmod with hm | hm <;> simp [hm] <;> omega
      by_cases hμeq : μ' = μ
      · rcases hμeq with rfl
        by_cases hbeq : b' = b
        · rcases hbeq with rfl; exact hreconstruct
        · have hinj : Function.Injective (fun ξ => packNuOut hn1 ξ μ' true) :=
            fun ξ₁ ξ₂ heq => (packNuOut_injective hn1 heq).1
          cases b <;> cases b'
          · exact (hbeq rfl).elim
          · have htv := tvDist_mapDist_injective _ hinj (G.Gen n ⟨μ'.val, by omega⟩) (uniformDist (BitStr n))
            simp only [Bool.false_eq_true, ↓reduceIte] at hclose
            linarith
          · have htv := tvDist_mapDist_injective _ hinj (uniformDist (BitStr n)) (G.Gen n ⟨μ'.val, by omega⟩)
            rw [tvDist_comm (uniformDist (BitStr n))] at htv
            simp only [↓reduceIte] at hclose
            linarith
          · exact (hbeq rfl).elim
      · have htv1 :
            tvDist
              (mapDist (fun ξ => packNuOut hn1 ξ μ true)
                (if b then uniformDist (BitStr n) else G.Gen n ⟨μ.val, by omega⟩))
              (match b' with
                | false => mapDist (fun ξ => packNuOut hn1 ξ μ' true) (G.Gen n ⟨μ'.val, by omega⟩)
                | true => mapDist (fun ξ => packNuOut hn1 ξ μ' true) (uniformDist (BitStr n))) = 1 := by
          apply tvDist_eq_one_of_disjoint_support
          intro y
          by_cases hy : ∃ ξ, packNuOut hn1 ξ μ true = y
          · right
            rcases hy with ⟨ξ₀, rfl⟩
            cases b' <;> (
              dsimp only
              rw [prob_mapDist]
              refine Finset.sum_eq_zero fun ξ _ => ?_
              have hne : packNuOut hn1 ξ μ' true ≠ packNuOut hn1 ξ₀ μ true := fun heq =>
                hμeq (packNuOut_injective hn1 heq).2.1
              simp [hne])
          · left
            rw [prob_mapDist]
            refine Finset.sum_eq_zero fun ξ _ => ?_
            have hne : packNuOut hn1 ξ μ true ≠ y := fun heq => hy ⟨ξ, heq⟩
            simp [hne]
        cases b' <;> dsimp only at htv1 hclose <;> linarith

/-- Extract the guessed bit `b'` from a learner's key output `h : BitStr n` (for `n ≥ 1`):
returns `b'` when `decodeNuKey hn h = some (_, b')`, and `true` otherwise. -/
noncomputable def extractGuessBit {n : ℕ} (hn : 1 ≤ n) (h : BitStr n) : Bool :=
  match decodeNuKey hn h with
  | some (_, b') => b'
  | none => true

/-- Probability that `A(1ⁿ, {(ξᵢ, μ)})` outputs a key with guessed bit `b' = targetBit` on a given
sample batch `xs : Fin (t n) → BitStr n` (for `n ≥ 1`). -/
noncomputable def learnerBitProb {t : PosPoly}
    (A : ∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n))
    {n : ℕ} (hn : 1 ≤ n) (μ : Fin n) (targetBit : Bool) (xs : Fin (t n) → BitStr n) : ℝ :=
  eventProb (A n (fun i => packNuOut hn (xs i) μ true))
    (Finset.univ.filter fun h => extractGuessBit hn h = targetBit)

/-- Exact acceptance probability `Pr[⊤ ← Check(1ⁿ, μ)]` of Algorithm `Check` (lines 1225–1231):
runs `A` independently `n^25` times on `U_n^{⊗ t(n)}` tagged with `μ` and outputs `⊤` iff every
run outputs `b* = true`. -/
noncomputable def checkAcceptProb {t : PosPoly}
    (A : ∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n))
    {n : ℕ} (hn : 1 ≤ n) (μ : Fin n) : ℝ :=
  ((iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn μ true)) ^ (n ^ 25)

/-- Explicit distinguisher `B(1ⁿ, {ξᵢ})` from Lemma 3.5 (lines 1234–1240):
outputs `false` (`0`) iff for some `μ ∈ [n]`, `Check(1ⁿ, μ)` outputs `⊤` and `A(1ⁿ, {(ξᵢ, μ)})`
outputs `b_μ = false`; otherwise outputs `true` (`1`). Since the `n` checks and `n` learner runs
use fresh independent randomness given `xs`, the exact probability of outputting `true` is
`∏ μ, (1 - Pr[⊤ ← Check(1ⁿ, μ)] · Pr[b_μ = 0 | xs])`. -/
noncomputable def distinguisherB {t : PosPoly}
    (A : ∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n))
    (n : ℕ) (xs : Fin (t n) → BitStr n) : FinDist Bool :=
  if hn : 1 ≤ n then
    bernoulliDist
      (∏ μ : Fin n, (1 - checkAcceptProb A hn μ * learnerBitProb A hn μ false xs))
      (Finset.prod_nonneg fun μ _ => by
        have h1 : checkAcceptProb A hn μ ≤ 1 := by
          unfold checkAcceptProb
          refine pow_le_one₀ ?_ ?_
          · exact Finset.sum_nonneg fun ys _ =>
              mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)
          · calc
              (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn μ true)
                ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (fun _ => (1 : ℝ)) :=
                    Finset.sum_le_sum fun ys _ =>
                      mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg ys)
              _ = 1 := by
                    unfold expect; simp [(iidDist (uniformDist (BitStr n)) (t n)).sum_one]
        have h2 : learnerBitProb A hn μ false xs ≤ 1 := eventProb_le_one _ _
        have h1nn : 0 ≤ checkAcceptProb A hn μ := by
          unfold checkAcceptProb
          exact pow_nonneg (Finset.sum_nonneg fun ys _ =>
            mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
        have h2nn : 0 ≤ learnerBitProb A hn μ false xs := eventProb_nonneg _ _
        nlinarith)
      (Finset.prod_le_one₀ (fun μ _ => by
        have h1 : checkAcceptProb A hn μ ≤ 1 := by
          unfold checkAcceptProb
          refine pow_le_one₀
            (Finset.sum_nonneg fun ys _ => mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) ?_
          calc
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn μ true)
              ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (fun _ => (1 : ℝ)) :=
                  Finset.sum_le_sum fun ys _ =>
                    mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg ys)
            _ = 1 := by unfold expect; simp [(iidDist (uniformDist (BitStr n)) (t n)).sum_one]
        have h2 : learnerBitProb A hn μ false xs ≤ 1 := eventProb_le_one _ _
        have h1nn : 0 ≤ checkAcceptProb A hn μ := by
          unfold checkAcceptProb
          exact pow_nonneg (Finset.sum_nonneg fun ys _ =>
            mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
        have h2nn : 0 ≤ learnerBitProb A hn μ false xs := eventProb_nonneg _ _
        nlinarith)
        (fun μ _ => by
          have h1nn : 0 ≤ checkAcceptProb A hn μ := by
            unfold checkAcceptProb
            exact pow_nonneg (Finset.sum_nonneg fun ys _ =>
              mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
          have h2nn : 0 ≤ learnerBitProb A hn μ false xs := eventProb_nonneg _ _
          nlinarith))
  else
    bernoulliDist 1 (by norm_num) le_rfl

/-- Elementary Bernoulli union-bound inequality for products in `[0, 1]`:
`1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i` whenever `0 ≤ a i ≤ 1`. -/
private lemma one_sub_prod_one_sub_le_sum {I : Type*} (s : Finset I) (a : I → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∏ i ∈ s, (1 - a i) ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx]
      have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
      have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
      have hprod_le : ∏ i ∈ s, (1 - a i) ≤ 1 :=
        Finset.prod_le_one₀ (fun i hi => by linarith [ha1 i (Finset.mem_insert_of_mem hi)])
          (fun i hi => by linarith [ha0 i (Finset.mem_insert_of_mem hi)])
      have hih := ih (fun i hi => ha0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => ha1 i (Finset.mem_insert_of_mem hi))
      nlinarith

/-- Elementary lower bound `(1 - x) ^ k ≥ 1 - k * x` for `0 ≤ x ≤ 1`. -/
private lemma one_sub_mul_le_one_sub_pow {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ]
      push_cast
      have h1 : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      nlinarith

/-- **Claim 3.12 (Eqs. (84)–(85), (115)–(117))**: if `Pr_{U_n^{⊗t}}[b* = 1] ≤ 1 - 1 / n⁵`
(for `n ≥ 1`), then `Pr[⊤ ← Check(1ⁿ, μ)] ≤ 1 / n¹⁰`. -/
theorem claim3_12_bad_mu_check_le {t : PosPoly}
    (A : ∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n))
    {n : ℕ} (hn : 1 ≤ n) (μ : Fin n)
    (hbad : (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn μ true) ≤
      1 - 1 / (n : ℝ) ^ 5) :
    checkAcceptProb A hn μ ≤ 1 / (n : ℝ) ^ 10 := by
  unfold checkAcceptProb
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have h1 : 0 ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn μ true) :=
    Finset.sum_nonneg fun ys _ => mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)
  have hpow :
      ((iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn μ true)) ^ (n ^ 25) ≤
      (1 - 1 / (n : ℝ) ^ 5) ^ (n ^ 25) :=
    pow_le_pow_left₀ h1 hbad (n ^ 25)
  have hexp1 : 1 - 1 / (n : ℝ) ^ 5 ≤ Real.exp (-(1 / (n : ℝ) ^ 5)) := by
    linarith [Real.add_one_le_exp (-(1 / (n : ℝ) ^ 5))]
  have h1sub_nn : 0 ≤ 1 - 1 / (n : ℝ) ^ 5 := by
    have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
    have hle1 : 1 / (n : ℝ) ^ 5 ≤ 1 := by rw [div_le_one (by positivity)]; exact hge1
    linarith
  have hexp2 : (1 - 1 / (n : ℝ) ^ 5) ^ (n ^ 25) ≤ Real.exp (-((n : ℝ) ^ 20)) := by
    calc
      (1 - 1 / (n : ℝ) ^ 5) ^ (n ^ 25)
        ≤ (Real.exp (-(1 / (n : ℝ) ^ 5))) ^ (n ^ 25) := pow_le_pow_left₀ h1sub_nn hexp1 (n ^ 25)
      _ = Real.exp (((n ^ 25 : ℕ) : ℝ) * -(1 / (n : ℝ) ^ 5)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((n : ℝ) ^ 20)) := by
            congr 1
            rw [Nat.cast_pow]
            field_simp [ne_of_gt hn_pos]
  have hexp3 : Real.exp (-((n : ℝ) ^ 20)) ≤ 1 / (n : ℝ) ^ 10 := by
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (by positivity)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hpow20 : (n : ℝ) ^ 10 ≤ (n : ℝ) ^ 20 := pow_le_pow_right₀ hn1 (by norm_num)
    have hexp_ge : (n : ℝ) ^ 20 + 1 ≤ Real.exp ((n : ℝ) ^ 20) := Real.add_one_le_exp _
    linarith
  exact le_trans hpow (le_trans hexp2 hexp3)

/-- Expectation under `iidDist (mapDist f p) t` equals expectation under `iidDist p t` composed
with coordinatewise application of `f`. -/
theorem expect_iidDist_mapDist {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p : FinDist X) (t : ℕ) (g : (Fin t → Y) → ℝ) :
    (iidDist (mapDist f p) t).expect g =
      (iidDist p t).expect (fun xs => g (fun i => f (xs i))) := by
  unfold expect iidDist
  simp only
  simp_rw [prob_mapDist]
  have hprod : ∀ ys : Fin t → Y,
      (∏ i : Fin t, ∑ x : X, if f x = ys i then p.prob x else 0) =
      ∑ xs : Fin t → X, ∏ i : Fin t, if f (xs i) = ys i then p.prob (xs i) else 0 := fun ys =>
    Fintype.prod_sum (fun i x => if f x = ys i then p.prob x else 0)
  simp_rw [hprod, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xs _ => ?_
  rw [Finset.sum_eq_single (fun i => f (xs i))]
  · simp
  · intro ys _ hne
    have hex : ∃ i : Fin t, f (xs i) ≠ ys i := by
      by_contra hall
      push Not at hall
      exact hne (funext fun i => (hall i).symm)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : (∏ i : Fin t, if f (xs i) = ys i then p.prob (xs i) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    rw [hzero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Claim 3.13 (Eqs. (86)–(88), (118)–(130))**: for `n ≥ 2`, if a `t`-sample learner `A` learns
`nuQPRG_instance G` within TV error `1 / n` with average probability `≥ 1 - 1 / n¹⁰⁰`, then for
every `μ ∈ [n]` satisfying `SD(Gen(1ⁿ, μ), U_n) > 1 / n`, both
`Pr[b' = 0 | Gen(1ⁿ, μ)^{⊗t}] ≥ 1 - 1 / n⁸⁰` and `Pr[b' = 1 | U_n^{⊗t}] ≥ 1 - 1 / n⁸⁰`. -/
theorem claim3_13_all_pairs_good (G : NuQPRG) {t : PosPoly}
    (A : ∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n))
    {n : ℕ} (hn : 2 ≤ n)
    (hlearn : 1 - 1 / (n : ℝ) ^ 100 ≤
      (nuQPRG_instance G).learnSuccess t PosPoly.idMaxOne A n)
    (μ : Fin n)
    (hfar : 1 / (n : ℝ) < tvDist (G.Gen n ⟨μ.val, by omega⟩) (uniformDist (BitStr n))) :
    1 - 1 / (n : ℝ) ^ 80 ≤
      (iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).expect (learnerBitProb A (by omega) μ false) ∧
    1 - 1 / (n : ℝ) ^ 80 ≤
      (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A (by omega) μ true) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hmax : max 1 n = n := max_eq_right hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let pairSuccess : Fin n × Bool → ℝ := fun μb =>
    (iidDist ((nuQPRG_instance G).D n (encodeNuKey hn1 μb.1 μb.2)) (t n)).expect fun xs =>
      eventProb (A n xs)
        (Finset.univ.filter fun h =>
          tvDist ((nuQPRG_instance G).D n (encodeNuKey hn1 μb.1 μb.2)) ((nuQPRG_instance G).D n h) ≤ 1 / (n : ℝ))
  -- Rewrite `(nuQPRG_instance G).learnSuccess` as the uniform average of `pairSuccess` over `Fin n × Bool`
  have havg_eq :
      (nuQPRG_instance G).learnSuccess t PosPoly.idMaxOne A n =
        (∑ μb : Fin n × Bool, pairSuccess μb) / (2 * (n : ℝ)) := by
    have hrew :
        (nuQPRG_instance G).learnSuccess t PosPoly.idMaxOne A n =
        (mapDist (fun μb : Fin n × Bool => encodeNuKey hn1 μb.1 μb.2)
          (@uniformDist (Fin n × Bool) _ ⟨(⟨0, hn1⟩, false)⟩)).expect
          (fun z => (iidDist ((nuQPRG_instance G).D n z) (t n)).expect fun xs =>
            eventProb (A n xs)
              (Finset.univ.filter fun h => tvDist ((nuQPRG_instance G).D n z) ((nuQPRG_instance G).D n h) ≤ 1 / (n : ℝ))) := by
      unfold ProperDLInstance.learnSuccess expect jointDist
      simp only [PosPoly.idMaxOne, hmax]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xs _ => ?_
      have hSz : (if hn : 1 ≤ n then
          mapDist (fun μb : Fin n × Bool => encodeNuKey hn μb.1 μb.2)
            (@uniformDist (Fin n × Bool) _ ⟨(⟨0, hn⟩, false)⟩)
          else uniformDist (BitStr n)).prob z =
          (mapDist (fun μb : Fin n × Bool => encodeNuKey hn1 μb.1 μb.2)
            (@uniformDist (Fin n × Bool) _ ⟨(⟨0, hn1⟩, false)⟩)).prob z := by
        simp only [hn1, ↓reduceDIte]
      dsimp only
      rw [hSz]
      ring
    rw [hrew]
    unfold mapDist
    rw [expect_bindDist]
    unfold expect uniformDist pointDist
    dsimp only
    have hcard : (Fintype.card (Fin n × Bool) : ℝ) = 2 * (n : ℝ) := by
      simp [Fintype.card_prod]; ring
    rw [hcard, Finset.sum_div]
    refine Finset.sum_congr rfl fun μb _ => ?_
    rw [Finset.sum_eq_single (encodeNuKey hn1 μb.1 μb.2)]
    · simp only [↓reduceIte, one_mul]
      dsimp [pairSuccess, expect]
      ring
    · intro z _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [havg_eq] at hlearn
  -- Counting argument Eqs. (125)–(130): every `(μ', b')` is in `Good_n`
  let Good : Finset (Fin n × Bool) :=
    Finset.univ.filter fun μb => 1 - 1 / (n : ℝ) ^ 80 ≤ pairSuccess μb
  have hall_good : ∀ μb : Fin n × Bool, 1 - 1 / (n : ℝ) ^ 80 ≤ pairSuccess μb := by
    by_contra hnot
    push Not at hnot
    obtain ⟨μb₀, hμb₀⟩ := hnot
    have hcard_lt : Good.card + 1 ≤ 2 * n := by
      have hss : Good ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : μb₀ ∈ Good := by rw [heq]; exact Finset.mem_univ _
        have hge := (Finset.mem_filter.mp hmem).2
        linarith
      have hlt := Finset.card_lt_card hss
      have huniv : (Finset.univ : Finset (Fin n × Bool)).card = 2 * n := by
        simp [Fintype.card_prod]; ring
      omega
    have hsum_le :
        (∑ μb : Fin n × Bool, pairSuccess μb) ≤
          (Good.card : ℝ) * 1 + ((2 * n - Good.card : ℕ) : ℝ) * (1 - 1 / (n : ℝ) ^ 80) := by
      rw [← Finset.sum_add_sum_compl Good]
      have h1 : ∑ μb ∈ Good, pairSuccess μb ≤ (Good.card : ℝ) * 1 := by
        calc
          ∑ μb ∈ Good, pairSuccess μb ≤ ∑ _ ∈ Good, (1 : ℝ) := by
            refine Finset.sum_le_sum fun μb _ => ?_
            dsimp [pairSuccess]
            calc
              (iidDist ((nuQPRG_instance G).D n (encodeNuKey hn1 μb.1 μb.2)) (t n)).expect _
                ≤ (iidDist ((nuQPRG_instance G).D n (encodeNuKey hn1 μb.1 μb.2)) (t n)).expect (fun _ => (1 : ℝ)) :=
                    Finset.sum_le_sum fun xs _ =>
                      mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg xs)
              _ = 1 := by unfold expect; simp [(iidDist _ _).sum_one]
          _ = (Good.card : ℝ) * 1 := by simp [Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ μb ∈ Goodᶜ, pairSuccess μb ≤
          ((2 * n - Good.card : ℕ) : ℝ) * (1 - 1 / (n : ℝ) ^ 80) := by
        have hcompl_card : Goodᶜ.card = 2 * n - Good.card := by
          rw [Finset.card_compl]
          have huniv : Fintype.card (Fin n × Bool) = 2 * n := by
            simp [Fintype.card_prod]; ring
          rw [huniv]
        calc
          ∑ μb ∈ Goodᶜ, pairSuccess μb
            ≤ ∑ _ ∈ Goodᶜ, (1 - 1 / (n : ℝ) ^ 80) := by
                refine Finset.sum_le_sum fun μb hμb => ?_
                have hnm : μb ∉ Good := Finset.mem_compl.mp hμb
                have hlt : pairSuccess μb < 1 - 1 / (n : ℝ) ^ 80 := by
                  by_contra hge
                  push Not at hge
                  exact hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
                exact le_of_lt hlt
          _ = (Goodᶜ.card : ℝ) * (1 - 1 / (n : ℝ) ^ 80) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((2 * n - Good.card : ℕ) : ℝ) * (1 - 1 / (n : ℝ) ^ 80) := by rw [hcompl_card]
      linarith
    have hcard_le : Good.card ≤ 2 * n := by omega
    have hcast : ((2 * n - Good.card : ℕ) : ℝ) = 2 * (n : ℝ) - (Good.card : ℝ) := by
      rw [Nat.cast_sub hcard_le]; push_cast; ring
    rw [hcast] at hsum_le
    have hbound :
        1 - 1 / (n : ℝ) ^ 100 ≤
          ((Good.card : ℝ) + (2 * (n : ℝ) - (Good.card : ℝ)) * (1 - 1 / (n : ℝ) ^ 80)) / (2 * (n : ℝ)) := by
      refine le_trans hlearn (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith
    have hmul :
        (2 * (n : ℝ)) * (1 - 1 / (n : ℝ) ^ 100) ≤
          (Good.card : ℝ) + (2 * (n : ℝ) - (Good.card : ℝ)) * (1 - 1 / (n : ℝ) ^ 80) := by
      rwa [le_div_iff₀' (by positivity)] at hbound
    have halg1 : (2 * (n : ℝ)) * (1 - 1 / (n : ℝ) ^ 100) = 2 * (n : ℝ) - 2 * (n : ℝ) / (n : ℝ) ^ 100 := by ring
    have halg2 : (Good.card : ℝ) + (2 * (n : ℝ) - (Good.card : ℝ)) * (1 - 1 / (n : ℝ) ^ 80) =
        2 * (n : ℝ) - (2 * (n : ℝ) - (Good.card : ℝ)) / (n : ℝ) ^ 80 := by ring
    have hstep : (2 * (n : ℝ) - (Good.card : ℝ)) / (n : ℝ) ^ 80 ≤ 2 * (n : ℝ) / (n : ℝ) ^ 100 := by
      linarith
    have hdiff_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) - (Good.card : ℝ) := by
      have : (Good.card : ℝ) + 1 ≤ 2 * (n : ℝ) := by exact_mod_cast hcard_lt
      linarith
    have hcontra : 1 / (n : ℝ) ^ 80 ≤ 2 / (n : ℝ) ^ 99 := by
      have h1 : 1 / (n : ℝ) ^ 80 ≤ (2 * (n : ℝ) - (Good.card : ℝ)) / (n : ℝ) ^ 80 :=
        div_le_div_of_nonneg_right hdiff_ge1 (by positivity)
      have h2 : 2 * (n : ℝ) / (n : ℝ) ^ 100 = 2 / (n : ℝ) ^ 99 := by
        field_simp [ne_of_gt hn_pos]
      linarith
    have hpow_gt : (2 : ℝ) * (n : ℝ) ^ 80 < (n : ℝ) ^ 99 := by
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : (n : ℝ) ^ 19 ≥ (2 : ℝ) ^ 19 := pow_le_pow_left₀ (by norm_num) hn2 19
      have h2 : (2 : ℝ) < (n : ℝ) ^ 19 := by linarith [show (2 : ℝ) < (2 : ℝ) ^ 19 by norm_num]
      have hmul' := mul_lt_mul_of_pos_right h2 (show (0 : ℝ) < (n : ℝ) ^ 80 by positivity)
      have hpow_eq : (n : ℝ) ^ 19 * (n : ℝ) ^ 80 = (n : ℝ) ^ 99 := by ring
      linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcontra
    linarith
  -- Transfer `pairSuccess (μ, b)` to `learnerBitProb` via `nuQPRG_D_close_implies_eq`
  have htransfer : ∀ (b : Bool),
      pairSuccess (μ, b) ≤
        (iidDist (if b then uniformDist (BitStr n) else G.Gen n ⟨μ.val, by omega⟩) (t n)).expect
          (learnerBitProb A hn1 μ b) := by
    intro b
    dsimp [pairSuccess]
    set src : FinDist (BitStr n) := if b then uniformDist (BitStr n) else G.Gen n ⟨μ.val, by omega⟩
    have hD_eq : (nuQPRG_instance G).D n (encodeNuKey hn1 μ b) =
        mapDist (fun ξ => packNuOut hn1 ξ μ true) src := by
      unfold nuQPRG_instance
      simp only [hn1, ↓reduceDIte, decodeNuKey_encodeNuKey]
      cases b <;> rfl
    change (iidDist ((nuQPRG_instance G).D n (encodeNuKey hn1 μ b)) (t n)).expect (fun xs =>
        eventProb (A n xs)
          (Finset.univ.filter fun h =>
            tvDist ((nuQPRG_instance G).D n (encodeNuKey hn1 μ b)) ((nuQPRG_instance G).D n h) ≤ 1 / (n : ℝ))) ≤ _
    rw [hD_eq]
    have hmap := expect_iidDist_mapDist (fun ξ => packNuOut hn1 ξ μ true) src (t n) (fun xs =>
        eventProb (A n xs)
          (Finset.univ.filter fun h =>
            tvDist (mapDist (fun ξ => packNuOut hn1 ξ μ true) src) ((nuQPRG_instance G).D n h) ≤ 1 / (n : ℝ)))
    rw [hmap]
    unfold expect
    refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ((iidDist src (t n)).nonneg xs)
    unfold learnerBitProb
    refine eventProb_filter_mono (A n (fun i => packNuOut hn1 (xs i) μ true)) fun h hh => ?_
    rw [← hD_eq] at hh
    have heq := nuQPRG_D_close_implies_eq G hn μ b h hfar hh
    rw [heq]
    unfold extractGuessBit
    rw [decodeNuKey_encodeNuKey]
  exact ⟨le_trans (hall_good (μ, false)) (by simpa using htransfer false),
    le_trans (hall_good (μ, true)) (by simpa using htransfer true)⟩

/-- **Claim 3.10 (Eqs. (78)–(79), (89)–(99))**: for `n ≥ 2`, if `A` achieves
`Pr[b' = 0 | Gen(1ⁿ, μ)^{⊗t}] ≥ 1 - 1 / n⁸⁰` and `Pr[b' = 1 | U_n^{⊗t}] ≥ 1 - 1 / n⁸⁰`, then
`Pr[0 ← B(1ⁿ, xs) : xs ← Gen(1ⁿ, μ)^{⊗t}] ≥ 1 - 1 / n`. -/
theorem claim3_10_distinguisher_on_gen (G : NuQPRG) {t : PosPoly}
    (A : ∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n))
    {n : ℕ} (hn : 2 ≤ n) (μ : Fin n)
    (hgen : 1 - 1 / (n : ℝ) ^ 80 ≤
      (iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).expect (learnerBitProb A (by omega) μ false))
    (hunif : 1 - 1 / (n : ℝ) ^ 80 ≤
      (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A (by omega) μ true)) :
    1 - 1 / (n : ℝ) ≤
      (iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).expect (fun xs => (distinguisherB A n xs).prob false) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpoint : ∀ xs : Fin (t n) → BitStr n,
      checkAcceptProb A hn1 μ * learnerBitProb A hn1 μ false xs ≤
        (distinguisherB A n xs).prob false := by
    intro xs
    unfold distinguisherB
    simp only [hn1, ↓reduceDIte, bernoulliDist, Bool.false_eq_true, ↓reduceIte]
    have hfac_le :
        (∏ μ' : Fin n, (1 - checkAcceptProb A hn1 μ' * learnerBitProb A hn1 μ' false xs)) ≤
          1 - checkAcceptProb A hn1 μ * learnerBitProb A hn1 μ false xs := by
      have hsplit := Finset.mul_prod_erase Finset.univ
        (fun μ' : Fin n => 1 - checkAcceptProb A hn1 μ' * learnerBitProb A hn1 μ' false xs)
        (Finset.mem_univ μ)
      rw [← hsplit]
      have hrest :
          (∏ μ' ∈ Finset.univ.erase μ,
            (1 - checkAcceptProb A hn1 μ' * learnerBitProb A hn1 μ' false xs)) ≤ 1 := by
        refine Finset.prod_le_one₀ (fun μ' _ => ?_) (fun μ' _ => ?_)
        · have h1 : checkAcceptProb A hn1 μ' ≤ 1 := by
            unfold checkAcceptProb
            refine pow_le_one₀
              (Finset.sum_nonneg fun ys _ => mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) ?_
            calc
              (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ' true)
                ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (fun _ => (1 : ℝ)) :=
                    Finset.sum_le_sum fun ys _ =>
                      mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg ys)
              _ = 1 := by unfold expect; simp [(iidDist _ _).sum_one]
          have h2 : learnerBitProb A hn1 μ' false xs ≤ 1 := eventProb_le_one _ _
          have h1nn : 0 ≤ checkAcceptProb A hn1 μ' :=
            pow_nonneg (Finset.sum_nonneg fun ys _ =>
              mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
          have h2nn : 0 ≤ learnerBitProb A hn1 μ' false xs := eventProb_nonneg _ _
          nlinarith
        · have h1nn : 0 ≤ checkAcceptProb A hn1 μ' :=
            pow_nonneg (Finset.sum_nonneg fun ys _ =>
              mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
          have h2nn : 0 ≤ learnerBitProb A hn1 μ' false xs := eventProb_nonneg _ _
          nlinarith
      have hμ_nn : 0 ≤ 1 - checkAcceptProb A hn1 μ * learnerBitProb A hn1 μ false xs := by
        have h1 : checkAcceptProb A hn1 μ ≤ 1 := by
          unfold checkAcceptProb
          refine pow_le_one₀
            (Finset.sum_nonneg fun ys _ => mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) ?_
          calc
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ true)
              ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (fun _ => (1 : ℝ)) :=
                  Finset.sum_le_sum fun ys _ =>
                    mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg ys)
            _ = 1 := by unfold expect; simp [(iidDist _ _).sum_one]
        have h2 : learnerBitProb A hn1 μ false xs ≤ 1 := eventProb_le_one _ _
        have h1nn : 0 ≤ checkAcceptProb A hn1 μ :=
          pow_nonneg (Finset.sum_nonneg fun ys _ =>
            mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
        have h2nn : 0 ≤ learnerBitProb A hn1 μ false xs := eventProb_nonneg _ _
        nlinarith
      nlinarith
    linarith
  have hcheck_ge : (1 - 1 / (n : ℝ) ^ 80) ^ (n ^ 25) ≤ checkAcceptProb A hn1 μ := by
    unfold checkAcceptProb
    have hnn : 0 ≤ 1 - 1 / (n : ℝ) ^ 80 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 80 := one_le_pow₀ (Nat.one_le_cast.mpr hn1)
      have h2 : 1 / (n : ℝ) ^ 80 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
      linarith
    exact pow_le_pow_left₀ hnn hunif (n ^ 25)
  have hexp_ge :
      checkAcceptProb A hn1 μ *
        (iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).expect (learnerBitProb A hn1 μ false) ≤
      (iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).expect (fun xs => (distinguisherB A n xs).prob false) := by
    unfold expect
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun xs _ => ?_
    have hrew : checkAcceptProb A hn1 μ * ((iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).prob xs *
        learnerBitProb A hn1 μ false xs) =
        (iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).prob xs *
          (checkAcceptProb A hn1 μ * learnerBitProb A hn1 μ false xs) := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (hpoint xs) ((iidDist _ _).nonneg xs)
  have h1sub_nn : 0 ≤ 1 - 1 / (n : ℝ) ^ 80 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 80 := one_le_pow₀ (Nat.one_le_cast.mpr hn1)
    have h2 : 1 / (n : ℝ) ^ 80 ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
    linarith
  have hprod_ge :
      (1 - 1 / (n : ℝ) ^ 80) ^ (n ^ 25 + 1) ≤
        checkAcceptProb A hn1 μ *
          (iidDist (G.Gen n ⟨μ.val, by omega⟩) (t n)).expect (learnerBitProb A hn1 μ false) := by
    rw [pow_succ]
    exact mul_le_mul hcheck_ge hgen h1sub_nn (le_trans (pow_nonneg h1sub_nn _) hcheck_ge)
  have hbern := one_sub_mul_le_one_sub_pow (x := 1 / (n : ℝ) ^ 80) (by positivity)
    (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (Nat.one_le_cast.mpr hn1)) (n ^ 25 + 1)
  have htail : ((n ^ 25 + 1 : ℕ) : ℝ) * (1 / (n : ℝ) ^ 80) ≤ 1 / (n : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnum : ((n ^ 25 + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 25 := by
      push_cast
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 25 := one_le_pow₀ (by linarith)
      linarith
    have hpow54 : (2 : ℝ) ≤ (n : ℝ) ^ 54 := by
      calc
        (2 : ℝ) ≤ (n : ℝ) := hn2
        _ = (n : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (n : ℝ) ^ 54 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hmul : 2 * (n : ℝ) ^ 25 * (n : ℝ) ≤ (n : ℝ) ^ 80 := by
      have h26 : (n : ℝ) ^ 25 * (n : ℝ) = (n : ℝ) ^ 26 := by ring
      have h80 : (n : ℝ) ^ 54 * (n : ℝ) ^ 26 = (n : ℝ) ^ 80 := by ring
      nlinarith [show (0 : ℝ) < (n : ℝ) ^ 26 by positivity]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith
  linarith

/-- **Claim 3.11 (Eqs. (80), (100)–(114))**: for every `n ≥ 2`, the distinguisher `B` outputs `1`
on `U_n^{⊗t}` with probability at least `1 - 1 / n`. -/
theorem claim3_11_distinguisher_on_unif {t : PosPoly}
    (A : ∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n))
    {n : ℕ} (hn : 2 ≤ n) :
    1 - 1 / (n : ℝ) ≤
      (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Show `Pr[0 ← B(U_n^{⊗t})] ≤ 1 / n` via union bound over `μ ∈ Fin n`
  have hzero_le :
      (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob false) ≤
        1 / (n : ℝ) := by
    have hpoint : ∀ xs : Fin (t n) → BitStr n,
        (distinguisherB A n xs).prob false ≤
          ∑ μ : Fin n, checkAcceptProb A hn1 μ * learnerBitProb A hn1 μ false xs := by
      intro xs
      unfold distinguisherB
      simp only [hn1, ↓reduceDIte, bernoulliDist, Bool.false_eq_true, ↓reduceIte]
      refine one_sub_prod_one_sub_le_sum Finset.univ
        (fun μ => checkAcceptProb A hn1 μ * learnerBitProb A hn1 μ false xs) ?_ ?_
      · intro μ _
        have h1nn : 0 ≤ checkAcceptProb A hn1 μ :=
          pow_nonneg (Finset.sum_nonneg fun ys _ =>
            mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
        exact mul_nonneg h1nn (eventProb_nonneg _ _)
      · intro μ _
        have h1 : checkAcceptProb A hn1 μ ≤ 1 := by
          unfold checkAcceptProb
          refine pow_le_one₀
            (Finset.sum_nonneg fun ys _ => mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) ?_
          calc
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ true)
              ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (fun _ => (1 : ℝ)) :=
                  Finset.sum_le_sum fun ys _ =>
                    mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg ys)
            _ = 1 := by unfold expect; simp [(iidDist _ _).sum_one]
        have h2 : learnerBitProb A hn1 μ false xs ≤ 1 := eventProb_le_one _ _
        have h1nn : 0 ≤ checkAcceptProb A hn1 μ :=
          pow_nonneg (Finset.sum_nonneg fun ys _ =>
            mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
        have h2nn : 0 ≤ learnerBitProb A hn1 μ false xs := eventProb_nonneg _ _
        nlinarith
    have hsum_exp :
        (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob false) ≤
        ∑ μ : Fin n,
          checkAcceptProb A hn1 μ *
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) := by
      calc
        (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob false)
          ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect
              (fun xs => ∑ μ : Fin n, checkAcceptProb A hn1 μ * learnerBitProb A hn1 μ false xs) := by
              unfold expect
              exact Finset.sum_le_sum fun xs _ =>
                mul_le_mul_of_nonneg_left (hpoint xs) ((iidDist _ _).nonneg xs)
        _ = ∑ μ : Fin n,
              checkAcceptProb A hn1 μ *
                (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) := by
              unfold expect
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun μ _ => ?_
              exact Finset.sum_congr rfl fun xs _ => by ring
    have hterm : ∀ μ : Fin n,
        checkAcceptProb A hn1 μ *
          (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) ≤
        1 / (n : ℝ) ^ 5 := by
      intro μ
      have hcompl_sum :
          (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) +
          (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ true) = 1 := by
        unfold expect learnerBitProb
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ xs : Fin (t n) → BitStr n,
            (iidDist (uniformDist (BitStr n)) (t n)).prob xs *
              eventProb (A n (fun i => packNuOut hn1 (xs i) μ true))
                (Finset.univ.filter fun h => extractGuessBit hn1 h = false) +
            (iidDist (uniformDist (BitStr n)) (t n)).prob xs *
              eventProb (A n (fun i => packNuOut hn1 (xs i) μ true))
                (Finset.univ.filter fun h => extractGuessBit hn1 h = true) =
            (iidDist (uniformDist (BitStr n)) (t n)).prob xs := by
          intro xs
          rw [← mul_add]
          have hdisj :
              eventProb (A n (fun i => packNuOut hn1 (xs i) μ true))
                (Finset.univ.filter fun h => extractGuessBit hn1 h = false) +
              eventProb (A n (fun i => packNuOut hn1 (xs i) μ true))
                (Finset.univ.filter fun h => extractGuessBit hn1 h = true) = 1 := by
            have heq : (Finset.univ.filter fun h => extractGuessBit hn1 h = false) =
                (Finset.univ.filter fun h => extractGuessBit hn1 h = true)ᶜ := by
              ext h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
              cases extractGuessBit hn1 h <;> simp
            rw [heq, add_comm]
            exact eventProb_add_compl _ _
          rw [hdisj, mul_one]
        simp_rw [h1]
        exact (iidDist (uniformDist (BitStr n)) (t n)).sum_one
      by_cases hbad :
          (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ true) ≤
            1 - 1 / (n : ℝ) ^ 5
      · have hchk := claim3_12_bad_mu_check_le A hn1 μ hbad
        have hfalse_le1 :
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) ≤ 1 := by
          calc
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false)
              ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (fun _ => (1 : ℝ)) :=
                  Finset.sum_le_sum fun xs _ =>
                    mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg xs)
            _ = 1 := by unfold expect; simp [(iidDist _ _).sum_one]
        have hchk_nn : 0 ≤ checkAcceptProb A hn1 μ :=
          pow_nonneg (Finset.sum_nonneg fun ys _ =>
            mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
        have hfalse_nn :
            0 ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) :=
          Finset.sum_nonneg fun xs _ => mul_nonneg ((iidDist _ _).nonneg xs) (eventProb_nonneg _ _)
        have hpow_le : 1 / (n : ℝ) ^ 10 ≤ 1 / (n : ℝ) ^ 5 := by
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_right₀ (Nat.one_le_cast.mpr hn1) (by norm_num)
        nlinarith
      · push Not at hbad
        have hfalse_lt :
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) <
              1 / (n : ℝ) ^ 5 := by linarith
        have hchk_le1 : checkAcceptProb A hn1 μ ≤ 1 := by
          unfold checkAcceptProb
          refine pow_le_one₀
            (Finset.sum_nonneg fun ys _ => mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) ?_
          calc
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ true)
              ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (fun _ => (1 : ℝ)) :=
                  Finset.sum_le_sum fun ys _ =>
                    mul_le_mul_of_nonneg_left (eventProb_le_one _ _) ((iidDist _ _).nonneg ys)
            _ = 1 := by unfold expect; simp [(iidDist _ _).sum_one]
        have hchk_nn : 0 ≤ checkAcceptProb A hn1 μ :=
          pow_nonneg (Finset.sum_nonneg fun ys _ =>
            mul_nonneg ((iidDist _ _).nonneg ys) (eventProb_nonneg _ _)) _
        have hfalse_nn :
            0 ≤ (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false) :=
          Finset.sum_nonneg fun xs _ => mul_nonneg ((iidDist _ _).nonneg xs) (eventProb_nonneg _ _)
        nlinarith
    have htotal :
        (∑ μ : Fin n,
          checkAcceptProb A hn1 μ *
            (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false)) ≤
        1 / (n : ℝ) := by
      calc
        ∑ μ : Fin n,
            checkAcceptProb A hn1 μ *
              (iidDist (uniformDist (BitStr n)) (t n)).expect (learnerBitProb A hn1 μ false)
          ≤ ∑ _ : Fin n, (1 / (n : ℝ) ^ 5) := Finset.sum_le_sum fun μ _ => hterm μ
        _ = (n : ℝ) * (1 / (n : ℝ) ^ 5) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / (n : ℝ) := by
            have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have h1 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hn_pos]
            nlinarith
    exact le_trans hsum_exp htotal
  have hsum1 :
      (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) +
      (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob false) = 1 := by
    unfold expect
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ xs : Fin (t n) → BitStr n,
        (iidDist (uniformDist (BitStr n)) (t n)).prob xs * (distinguisherB A n xs).prob true +
        (iidDist (uniformDist (BitStr n)) (t n)).prob xs * (distinguisherB A n xs).prob false =
        (iidDist (uniformDist (BitStr n)) (t n)).prob xs := by
      intro xs
      rw [← mul_add]
      have htot := (distinguisherB A n xs).sum_one
      rw [Fintype.sum_bool] at htot
      rw [htot, mul_one]
    simp_rw [h1]
    exact (iidDist (uniformDist (BitStr n)) (t n)).sum_one
  linarith

/-- **Lemma 3.5 (parametric in algorithm class)**: if `G : NuQPRG` is secure against a class of
distinguishers `DistClass`, and for every learner `A ∈ LearnerClass t` the explicitly constructed
distinguisher `distinguisherB A` belongs to `DistClass t`, then `nuQPRG_instance G` satisfies
average-case hardness of proper distribution learning against `LearnerClass` with parameters
`ϵ(n) = max 1 n` and `δ(n) = (max 1 n) ^ 100`. -/
theorem lemma3_5_nuQPRG_implies_proper_qdl (G : NuQPRG)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (nuQPRGOutLen n)) → FinDist (BitStr n)) → Prop))
    (DistClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr n) → FinDist Bool) → Prop))
    (hclosure : ∀ (t : PosPoly) A, LearnerClass t A → DistClass t (distinguisherB A))
    (hsec : G.Secure DistClass) :
    (nuQPRG_instance G).AvgHard LearnerClass PosPoly.idMaxOne (PosPoly.pow PosPoly.idMaxOne 100) := by
  rcases hsec with ⟨μStar, ν, hν_negl, hfar_ev, hind_all⟩
  intro t A hA
  by_contra hnot
  rw [not_eventuallyAtTop_iff] at hnot
  obtain ⟨η, hη_negl, hη_ev⟩ := hind_all t (distinguisherB A) (hclosure t A hA)
  -- Gather all eventual conditions: `n ≥ 4`, `SD(Gen(μ*), U_n) ≥ 1 - ν(n) > 1/n`, `|adv B| ≤ η(n) < 1 - 2/n`
  have hν_lt : EventuallyAtTop (fun n => |ν n| < 1 / (2 : ℝ)) := by
    have h := isNegligible_eventually_lt_inv_poly hν_negl (PosPoly.const 2 (by norm_num))
    rcases h with ⟨N, hN⟩
    exact ⟨N, fun n hn => by simpa [PosPoly.const] using hN n hn⟩
  have hη_lt : EventuallyAtTop (fun n => |η n| < 1 / (4 : ℝ)) := by
    have h := isNegligible_eventually_lt_inv_poly hη_negl (PosPoly.const 4 (by norm_num))
    rcases h with ⟨N, hN⟩
    exact ⟨N, fun n hn => by simpa [PosPoly.const] using hN n hn⟩
  have hge4 : EventuallyAtTop (fun n => 4 ≤ n) := ⟨4, fun _ hn => hn⟩
  have hev := eventuallyAtTop_and hfar_ev
    (eventuallyAtTop_and hη_ev (eventuallyAtTop_and hν_lt (eventuallyAtTop_and hη_lt hge4)))
  have hio := infinitelyOften_and_eventuallyAtTop hnot hev
  obtain ⟨n, _, hbreak, hfar_n, hη_n, hν_small, hη_small, hn4⟩ := hio 0
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hmax : max 1 n = n := max_eq_right hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlearn : 1 - 1 / (n : ℝ) ^ 100 ≤
      (nuQPRG_instance G).learnSuccess t PosPoly.idMaxOne A n := by
    have hgt := le_of_lt (lt_of_not_ge hbreak)
    simpa [PosPoly.pow, PosPoly.idMaxOne, hmax, Nat.cast_pow] using hgt
  let μ : Fin n := ⟨(μStar n).val, by have := (μStar n).isLt; omega⟩
  have hfar_strict : 1 / (n : ℝ) < tvDist (G.Gen n ⟨μ.val, by omega⟩) (uniformDist (BitStr n)) := by
    have hμ_eq : (⟨μ.val, by omega⟩ : Fin (max 1 n)) = μStar n := Fin.ext rfl
    rw [hμ_eq]
    have hν_le : ν n ≤ |ν n| := le_abs_self _
    have h14 : 1 / (n : ℝ) ≤ 1 / (4 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn4)
    linarith
  obtain ⟨hgen, hunif⟩ := claim3_13_all_pairs_good G A hn2 hlearn μ hfar_strict
  have hBgen := claim3_10_distinguisher_on_gen G A hn2 μ hgen hunif
  have hBunif := claim3_11_distinguisher_on_unif A hn2
  -- Convert `Pr[0 ← B(Gen)] ≥ 1 - 1/n` to `Pr[1 ← B(Gen)] ≤ 1/n`
  have hBgen_true :
      (iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) ≤
        1 / (n : ℝ) := by
    have hμ_eq : (⟨μ.val, by omega⟩ : Fin (max 1 n)) = μStar n := Fin.ext rfl
    rw [hμ_eq] at hBgen
    have hsum1 :
        (iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) +
        (iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob false) = 1 := by
      unfold expect
      rw [← Finset.sum_add_distrib]
      have h1 : ∀ xs : Fin (t n) → BitStr n,
          (iidDist (G.Gen n (μStar n)) (t n)).prob xs * (distinguisherB A n xs).prob true +
          (iidDist (G.Gen n (μStar n)) (t n)).prob xs * (distinguisherB A n xs).prob false =
          (iidDist (G.Gen n (μStar n)) (t n)).prob xs := by
        intro xs
        rw [← mul_add]
        have htot := (distinguisherB A n xs).sum_one
        rw [Fintype.sum_bool] at htot
        rw [htot, mul_one]
      simp_rw [h1]
      exact (iidDist (G.Gen n (μStar n)) (t n)).sum_one
    linarith
  have hadv_ge :
      1 - 2 / (n : ℝ) ≤
        |(iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) -
          (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true)| := by
    have hsub : 1 - 2 / (n : ℝ) ≤
        (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) -
        (iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) := by
      have h2n : 2 / (n : ℝ) = 1 / (n : ℝ) + 1 / (n : ℝ) := by ring
      linarith
    have habs :
        (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) -
        (iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) ≤
        |(iidDist (G.Gen n (μStar n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true) -
          (iidDist (uniformDist (BitStr n)) (t n)).expect (fun xs => (distinguisherB A n xs).prob true)| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact le_trans hsub habs
  have h24 : 2 / (n : ℝ) ≤ 1 / (2 : ℝ) := by
    rw [div_le_div_iff₀ hn_pos (by norm_num)]
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  have hη_le : η n ≤ |η n| := le_abs_self _
  linarith

/-! ## Theorem 3.3 (Quantum) and Theorem 3.16 (Classical four-way equivalence) -/

/-- Abstract uniform computational model for Section 3 (instantiated with QPT for Theorem 3.3,
PPT for Theorem 3.16, or `QPT^{Σ^P_3}` for Theorem 5.9). -/
structure Section3Model where
  /-- Predicate selecting efficient proper distribution-learning instances `(S, D)`. -/
  IsEffInstance : ProperDLInstance → Prop
  /-- Predicate selecting efficient `t`-sample proper learners for an instance. -/
  IsEffLearner : ∀ (inst : ProperDLInstance) (t : PosPoly),
    ((∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)) → Prop)
  /-- Predicate selecting efficient `t`-sample binary distinguishers on `BitStr n`. -/
  IsEffDistinguisher : ∀ (t : PosPoly),
    ((∀ n, (Fin (t n) → BitStr n) → FinDist Bool) → Prop)
  /-- Predicate selecting efficient `NuQPRG` generators `Gen`. -/
  IsEffNuQPRG : NuQPRG → Prop
  /-- Predicate selecting efficient OWPuzzs `(Samp, Vrfy)` together with their efficient adversaries. -/
  IsEffOWPuzz : OWPuzz → Prop
  IsEffOWPuzzAdv : ∀ P : OWPuzz, ((∀ n, P.Puzz n → FinDist (P.Ans n)) → Prop)
  /-- Closure of Lemma 3.4: `(S, D)` efficient ⇒ `lemma3_4_owpuzz inst ϵ` efficient, and every
  efficient OWPuzz adversary against it is an efficient learner. -/
  lemma3_4_eff : ∀ inst ϵ, IsEffInstance inst → IsEffOWPuzz (lemma3_4_owpuzz inst ϵ)
  lemma3_4_adv_to_learner : ∀ inst ϵ B,
    IsEffOWPuzzAdv (lemma3_4_owpuzz inst ϵ) B →
    IsEffLearner inst (lemma3_4_samplePoly ϵ) B
  /-- Closure of Lemma 3.5: `Gen` efficient ⇒ `nuQPRG_instance Gen` efficient, and every efficient
  learner induces an efficient distinguisher `distinguisherB A`. -/
  lemma3_5_eff : ∀ G, IsEffNuQPRG G → IsEffInstance (nuQPRG_instance G)
  lemma3_5_learner_to_dist : ∀ G t A,
    IsEffLearner (nuQPRG_instance G) t A →
    IsEffDistinguisher t (distinguisherB A)

/-- Existence of a `(1 - 1 / p(n))`-secure OWPuzz in model `M`. -/
def Section3Model.WeakOWPuzzExists (M : Section3Model) : Prop :=
  ∃ (P : OWPuzz) (p : PosPoly), M.IsEffOWPuzz P ∧ P.Correct ∧ P.WeakSecure (M.IsEffOWPuzzAdv P) p

/-- Existence of a `NuQPRG` in model `M`. -/
def Section3Model.NuQPRGExists (M : Section3Model) : Prop :=
  ∃ G : NuQPRG, M.IsEffNuQPRG G ∧ G.Secure M.IsEffDistinguisher

/-- Average-case hardness of proper distribution learning in model `M` (Definitions 3.1 & 3.14). -/
def Section3Model.ProperDLHard (M : Section3Model) : Prop :=
  ∃ (inst : ProperDLInstance) (ϵ δ : PosPoly),
    M.IsEffInstance inst ∧ inst.AvgHard (M.IsEffLearner inst) ϵ δ

/-- **Theorem 3.3 (Eqs. (26)–(130))**: in any computational model `M` satisfying the external
amplification and `OWPuzz ↔ nuQPRG` theorems (Theorem 2.16 `[CGG24]` and Theorem 2.18
`[KT24, CGG24]`), the existence of OWPuzzs is equivalent to average-case hardness of proper
quantum distribution learning. -/
theorem theorem3_3_owpuzz_iff_average_proper_qdl (M : Section3Model)
    {OWPuzzExists : Prop}
    (hthm2_16 : M.WeakOWPuzzExists → OWPuzzExists)
    (hthm2_18 : OWPuzzExists → M.NuQPRGExists) :
    OWPuzzExists ↔ M.ProperDLHard := by
  constructor
  · intro howp
    obtain ⟨G, hGeff, hGsec⟩ := hthm2_18 howp
    refine ⟨nuQPRG_instance G, PosPoly.idMaxOne, PosPoly.pow PosPoly.idMaxOne 100,
      M.lemma3_5_eff G hGeff, ?_⟩
    exact lemma3_5_nuQPRG_implies_proper_qdl G
      (M.IsEffLearner (nuQPRG_instance G)) M.IsEffDistinguisher
      (fun t A hA => M.lemma3_5_learner_to_dist G t A hA) hGsec
  · intro hhard
    rcases hhard with ⟨inst, ϵ, δ, heff, havg⟩
    have hweak := lemma3_4_proper_qdl_implies_weak_owpuzz inst (M.IsEffLearner inst) ϵ δ havg
    apply hthm2_16
    refine ⟨lemma3_4_owpuzz inst ϵ, PosPoly.scale 9 (by norm_num) (PosPoly.pow δ 2),
      M.lemma3_4_eff inst ϵ heff, hweak.1, ?_⟩
    intro B hB
    exact hweak.2 B (M.lemma3_4_adv_to_learner inst ϵ B hB)

/-- Improper distribution learning success probability of a `t`-sample improper learner `A_imp`
outputting a finite distribution over `BitStr (inst.outLen n)` (Definition 3.15, Eq. (132)). -/
noncomputable def ProperDLInstance.improperLearnSuccess (inst : ProperDLInstance)
    (t ϵ : PosPoly)
    {H : ℕ → Type} [∀ n, Fintype (H n)]
    (evalHyp : ∀ n, H n → FinDist (BitStr (inst.outLen n)))
    (A_imp : ∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (H n)) (n : ℕ) : ℝ :=
  by
    classical
    exact (jointDist (inst.S n) (fun z => iidDist (inst.D n z) (t n))).expect fun zxs =>
      eventProb (A_imp n zxs.2)
        (Finset.univ.filter fun h => tvDist (inst.D n zxs.1) (evalHyp n h) ≤ 1 / (ϵ n : ℝ))

/-- Every proper learner `A` induces an improper learner with identical learning success by taking
hypothesis class `H n = BitStr n` and evaluator `evalHyp n h = inst.D n h`; hence average-case
hardness of improper learning directly implies average-case hardness of proper learning
(`(4) ⇒ (3)` in Theorem 3.16). -/
theorem improper_hardness_implies_proper_hardness (M : Section3Model)
    (ImproperDLHard : Prop)
    (himp_def : ImproperDLHard →
      ∃ (inst : ProperDLInstance) (ϵ δ : PosPoly),
        M.IsEffInstance inst ∧
        ∀ (t : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)),
          M.IsEffLearner inst t A →
          EventuallyAtTop (fun n => inst.improperLearnSuccess t ϵ (fun n h => inst.D n h) A n ≤ 1 - 1 / (δ n : ℝ))) :
    ImproperDLHard → M.ProperDLHard := by
  intro himp
  obtain ⟨inst, ϵ, δ, heff, hhard⟩ := himp_def himp
  exact ⟨inst, ϵ, δ, heff, fun t A hA => hhard t A hA⟩

/-- **Theorem 3.16 (Classical four-way equivalence)**:
`(1) OWFs exist ↔ (2) Classical OWPuzzs exist ↔ (3) Average-case hardness of proper classical
distribution learning ↔ (4) Average-case hardness of improper classical distribution learning`,
combining our Lemma 3.4 instantiated on PPT (`(3) ⇒ weak classical OWPuzzs`), `(4) ⇒ (3)`
(`improper_hardness_implies_proper_hardness`), and the cited classical theorems Theorem 2.13
`[CGG24]`, Theorem 2.14 `[KT24]`, and `[HN23]` (`(1) ⇒ (4)`). -/
theorem theorem3_16_classical_four_way_equiv (M : Section3Model)
    {OWFExists ClassicalOWPuzzExists ImproperDLHard : Prop}
    (hthm2_13 : M.WeakOWPuzzExists → ClassicalOWPuzzExists)
    (hthm2_14 : ClassicalOWPuzzExists → OWFExists)
    (hHN23 : OWFExists → ImproperDLHard)
    (himp_to_prop : ImproperDLHard → M.ProperDLHard) :
    (OWFExists ↔ ClassicalOWPuzzExists) ∧
    (ClassicalOWPuzzExists ↔ M.ProperDLHard) ∧
    (M.ProperDLHard ↔ ImproperDLHard) := by
  have h3to2 : M.ProperDLHard → ClassicalOWPuzzExists := by
    rintro ⟨inst, ϵ, δ, heff, havg⟩
    have hweak := lemma3_4_proper_qdl_implies_weak_owpuzz inst (M.IsEffLearner inst) ϵ δ havg
    apply hthm2_13
    refine ⟨lemma3_4_owpuzz inst ϵ, PosPoly.scale 9 (by norm_num) (PosPoly.pow δ 2),
      M.lemma3_4_eff inst ϵ heff, hweak.1, ?_⟩
    intro B hB
    exact hweak.2 B (M.lemma3_4_adv_to_learner inst ϵ B hB)
  have h1to4 := hHN23
  have h4to3 := himp_to_prop
  have h2to1 := hthm2_14
  refine ⟨⟨fun h1 => h3to2 (h4to3 (h1to4 h1)), h2to1⟩,
    ⟨fun h2 => h4to3 (h1to4 (h2to1 h2)), h3to2⟩,
    ⟨fun h3 => h1to4 (h2to1 (h3to2 h3)), h4to3⟩⟩

end QatlibQuantumMachineLearning.Papers.QDistHard25

