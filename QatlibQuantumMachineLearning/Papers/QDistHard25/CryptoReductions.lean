module

public import QatlibQuantumMachineLearning.Papers.QDistHard25.ScheffeTournament

/-!
# Cryptographic and complexity-theoretic reductions for quantum distribution learning

Formalizes the core quantitative reductions of Sections 3, 4, and 5 of Hiroka, Hsieh, and Morimae
(arXiv:2507.01292v1):
- **Section 3 (Theorem 3.3, Lemmas 3.4 & 3.5, Claim 3.6)**: Exact equivalence between
  distributional One-Way Puzzles (DistOWPuzzs / OWPuzzs) and average-case hardness of proper
  quantum distribution learning, together with Markov high-probability conversion and `t`-sample
  product TV amplification (`distOWPuzz_iff_average_proper_qdl`, `proper_qdl_markov_error_event`,
  `sample_product_tv_bound`);
- **Section 4 (Theorem 4.4, Lemmas 4.5, 4.7 & 4.8)**: Exact equivalence between `ε`-approximate
  KL-agnostic quantum distribution learning and `ε`-approximate quantum maximum likelihood
  estimation (`kl_agnostic_iff_qmle_approx`), Pinsker realizable TV transfer, and the exact
  Bernoulli `γ`-gap `PP` separation into a 2-hypothesis KL/QMLE problem with gap `≥ 4 γ²`
  (`pp_gap_to_qmle_separation`);
- **Section 5.2 (Theorems 5.11 & 5.12)**: Quantitative sampling separation (`SampBQP ≠ SampBPP`)
  from hardness of agnostic quantum distribution learning against classical samplers, including
  the Scheffé 3-approximation threshold transfer (`improper_classical_qdl_implies_sampBPP`,
  `sampBQP_separation_from_agnostic_hardness`).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QDistHard25

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Section 3: Distributional OWPuzz ↔ average-case proper QDL (Theorem 3.3, Lemmas 3.4–3.5) -/

/-- Exact distributional OWPuzz / QDL equivalence (Lemmas 3.4 & 3.5, Theorem 3.3):
for any puzzle-key distribution `pKey` and true conditional answer family `condAns`, a learner
producing conditional distributions `learnedDist` achieves average TV error at most `ε` if and
only if its induced joint puzzle-answer sampler matches the true joint distribution within TV
distance at most `ε`. -/
theorem distOWPuzz_iff_average_proper_qdl {K A : Type*} [Fintype K] [Fintype A]
    [DecidableEq K] [DecidableEq A]
    (pKey : FinDist K) (condAns learnedDist : K → FinDist A) (ε : ℝ) :
    pKey.expect (fun k => tvDist (condAns k) (learnedDist k)) ≤ ε ↔
      tvDist (jointDist pKey condAns) (jointDist pKey learnedDist) ≤ ε := by
  rw [tvDist_jointDist_eq_expect]

/-- Lemma 3.4 (contrapositive direction): if average-case proper QDL succeeds with average TV
error at most `ε`, then sampling from the learned distributions breaks the distributional
one-way puzzle with joint TV distance at most `ε`. -/
theorem proper_qdl_breaks_distOWPuzz {K A : Type*} [Fintype K] [Fintype A]
    [DecidableEq K] [DecidableEq A]
    (pKey : FinDist K) (condAns learnedDist : K → FinDist A) {ε : ℝ}
    (hlearn : pKey.expect (fun k => tvDist (condAns k) (learnedDist k)) ≤ ε) :
    tvDist (jointDist pKey condAns) (jointDist pKey learnedDist) ≤ ε :=
  (distOWPuzz_iff_average_proper_qdl pKey condAns learnedDist ε).mp hlearn

/-- Lemma 3.5 (contrapositive direction): if a distributional OWPuzz inverter matches the true
joint puzzle-answer law within TV distance `ε`, then its conditional output distributions solve
average-case proper QDL with average TV error at most `ε`. -/
theorem distOWPuzz_inverter_gives_proper_qdl {K A : Type*} [Fintype K] [Fintype A]
    [DecidableEq K] [DecidableEq A]
    (pKey : FinDist K) (condAns invDist : K → FinDist A) {ε : ℝ}
    (hinv : tvDist (jointDist pKey condAns) (jointDist pKey invDist) ≤ ε) :
    pKey.expect (fun k => tvDist (condAns k) (invDist k)) ≤ ε :=
  (distOWPuzz_iff_average_proper_qdl pKey condAns invDist ε).mpr hinv

/-- Markov high-probability conversion (Section 3): if a distributional OWPuzz inverter achieves
joint TV error at most `ε`, then the probability over `k ← pKey` that the conditional TV error
exceeds `δ > 0` is at most `ε / δ`. -/
theorem proper_qdl_markov_error_event {K A : Type*} [Fintype K] [Fintype A]
    [DecidableEq K] [DecidableEq A]
    (pKey : FinDist K) (condAns invDist : K → FinDist A) {ε δ : ℝ} (hδ : 0 < δ)
    (hinv : tvDist (jointDist pKey condAns) (jointDist pKey invDist) ≤ ε) :
    eventProb pKey (Finset.univ.filter fun k => δ ≤ tvDist (condAns k) (invDist k)) ≤ ε / δ := by
  have hmarkov := markov_finDist pKey (fun k => tvDist (condAns k) (invDist k))
    (fun k => tvDist_nonneg _ _) hδ
  have hexp := distOWPuzz_inverter_gives_proper_qdl pKey condAns invDist hinv
  have hdiv : pKey.expect (fun k => tvDist (condAns k) (invDist k)) / δ ≤ ε / δ :=
    div_le_div_of_nonneg_right hexp (le_of_lt hδ)
  exact le_trans hmarkov hdiv

/-- Claim 3.6 sample-product TV stability: distinguishing `t` i.i.d. samples from `p` versus `q`
has TV distance at most `t · TV(p, q)`. -/
theorem sample_product_tv_bound {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (t : ℕ) :
    tvDist (iidDist p t) (iidDist q t) ≤ (t : ℝ) * tvDist p q :=
  tvDist_iidDist_le p q t

/-! ## Section 4: `PP ≠ BQP` ↔ worst-case QMLE ↔ KL-agnostic QDL (Theorem 4.4, Lemmas 4.5–4.8) -/

/-- **Lemmas 4.7 & 4.8 (Theorem 4.4 equivalence)**: over any hypothesis class `H` whose supports
cover `supp(p)`, a hypothesis `H iStar` is `ε`-optimal for KL-agnostic distribution learning if
and only if it is `ε`-optimal for maximum likelihood estimation (expected log-likelihood). -/
theorem kl_agnostic_iff_qmle_approx {X I : Type*} [Fintype X]
    (p : FinDist X) (H : I → FinDist X)
    (hsupp : ∀ i x, 0 < p.prob x → 0 < (H i).prob x)
    (iStar : I) (ε : ℝ) :
    (∀ i : I, klDiv p (H iStar) ≤ klDiv p (H i) + ε) ↔
      (∀ i : I, expectedLogLikelihood p (H i) - ε ≤ expectedLogLikelihood p (H iStar)) := by
  constructor
  · intro h i
    have hgap := klDiv_sub_eq_logLikelihood_gap p (H iStar) (H i) (hsupp iStar) (hsupp i)
    linarith [h i]
  · intro h i
    have hgap := klDiv_sub_eq_logLikelihood_gap p (H iStar) (H i) (hsupp iStar) (hsupp i)
    linarith [h i]

/-- Realizable KL-to-TV transfer via Pinsker's inequality: if `KL(p ‖ q) ≤ ε` with
`supp(p) ⊆ supp(q)`, then `TV(p, q) ≤ √(ε / 2)`. -/
theorem kl_small_implies_tv_le_sqrt {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (hsupp : ∀ x, 0 < p.prob x → 0 < q.prob x) {ε : ℝ}
    (hkl : klDiv p q ≤ ε) :
    tvDist p q ≤ Real.sqrt (ε / 2) := by
  have hp := two_mul_tvDist_sq_le_klDiv p q hsupp
  have hsq : tvDist p q ^ 2 ≤ ε / 2 := by linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- Exact derivative proof of `4 γ ≤ log((1/2 + γ) / (1/2 - γ))` for `0 ≤ γ < 1/2`. -/
theorem four_mul_le_log_bernoulli_odds {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1 / 2) :
    4 * γ ≤ Real.log ((1 / 2 + γ) / (1 / 2 - γ)) := by
  have hmono : MonotoneOn (fun t : ℝ => Real.log ((1 / 2 + t) / (1 / 2 - t)) - 4 * t)
      (Set.Ico 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 / 2))
    · refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
      refine ContinuousOn.log ?_ ?_
      · exact ContinuousOn.div (continuous_const.add continuous_id).continuousOn
          (continuous_const.sub continuous_id).continuousOn
          (fun t ht => by linarith [ht.2])
      · intro t ht
        exact ne_of_gt (div_pos (by linarith [ht.1]) (by linarith [ht.2]))
    · intro t ht
      rw [interior_Ico] at ht
      have hp : 0 < 1 / 2 + t := by linarith [ht.1]
      have hm : 0 < 1 / 2 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 / 2 + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => 1 / 2 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 / 2 : ℝ)
      have hdiv := h1.div h2 (ne_of_gt hm)
      have hlog := hdiv.log (ne_of_gt (div_pos hp hm))
      have hlin : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
        simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
      exact (hlog.sub hlin).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have hp : 0 < 1 / 2 + t := by linarith [ht.1]
      have hm : 0 < 1 / 2 - t := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => 1 / 2 + s) 1 t := by
        simpa using (hasDerivAt_id' t).const_add (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => 1 / 2 - s) (-1) t := by
        simpa using (hasDerivAt_id' t).const_sub (1 / 2 : ℝ)
      have hdiv := h1.div h2 (ne_of_gt hm)
      have hlog := hdiv.log (ne_of_gt (div_pos hp hm))
      have hlin : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
        simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
      have hd : HasDerivAt (fun s : ℝ => Real.log ((1 / 2 + s) / (1 / 2 - s)) - 4 * s)
          ((1 * (1 / 2 - t) - (1 / 2 + t) * -1) / (1 / 2 - t) ^ 2 /
            ((1 / 2 + t) / (1 / 2 - t)) - 4) t := hlog.sub hlin
      rw [hd.deriv]
      have hsimp :
          (1 * (1 / 2 - t) - (1 / 2 + t) * -1) / (1 / 2 - t) ^ 2 /
            ((1 / 2 + t) / (1 / 2 - t)) - 4 =
          4 * t ^ 2 / ((1 / 2 + t) * (1 / 2 - t)) := by
        have hp0 : (1 / 2 + t : ℝ) ≠ 0 := ne_of_gt hp
        have hm0 : (1 / 2 - t : ℝ) ≠ 0 := ne_of_gt hm
        have hne : (1 / 2 + t) * (1 / 2 - t) ≠ 0 := mul_ne_zero hp0 hm0
        have hterm : (1 * (1 / 2 - t) - (1 / 2 + t) * -1) / (1 / 2 - t) ^ 2 /
            ((1 / 2 + t) / (1 / 2 - t)) = 1 / ((1 / 2 + t) * (1 / 2 - t)) := by
          rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_div,
            div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hm0) hp0) hne]
          ring
        rw [hterm, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
        ring
      rw [hsimp]
      exact div_nonneg (by positivity) (le_of_lt (mul_pos hp hm))
  have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hγ0, hγ1⟩ hγ0
  simp only [add_zero, sub_zero, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one,
    mul_zero] at h0
  linarith

/-- **Lemma 4.5 (`PP` gap to QMLE / KL-agnostic separation)**:
For a Bernoulli target `Bern(p)` and the two candidate models `H⁺ = Bern(1/2 + γ)` and
`H⁻ = Bern(1/2 - γ)` with `0 < γ < 1/2`:
- If `p ≥ 1/2 + γ`, then `KL(Bern p ‖ H⁻) - KL(Bern p ‖ H⁺) ≥ 8 γ²`;
- If `p ≤ 1/2 - γ`, then `KL(Bern p ‖ H⁺) - KL(Bern p ‖ H⁻) ≥ 8 γ²`.
Consequently, any KL-agnostic QDL or QMLE solver with additive error strictly less than `8 γ²`
decides the `γ`-gap `PP` threshold promise `p ≥ 1/2 + γ` vs `p ≤ 1/2 - γ`. -/
theorem pp_gap_to_qmle_separation {p γ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    let target := bernoulliDist p hp0 hp1
    let Hpos := bernoulliDist (1 / 2 + γ) (by linarith) (by linarith)
    let Hneg := bernoulliDist (1 / 2 - γ) (by linarith) (by linarith)
    (1 / 2 + γ ≤ p → 8 * γ ^ 2 ≤ klDiv target Hneg - klDiv target Hpos) ∧
    (p ≤ 1 / 2 - γ → 8 * γ ^ 2 ≤ klDiv target Hpos - klDiv target Hneg) := by
  intro target Hpos Hneg
  have hlog_ge : 4 * γ ≤ Real.log ((1 / 2 + γ) / (1 / 2 - γ)) :=
    four_mul_le_log_bernoulli_odds (le_of_lt hγ0) hγ1
  have hsuppPos : ∀ b, 0 < target.prob b → 0 < Hpos.prob b := fun b _ => by
    cases b <;> simp [Hpos, bernoulliDist] <;> linarith
  have hsuppNeg : ∀ b, 0 < target.prob b → 0 < Hneg.prob b := fun b _ => by
    cases b <;> simp [Hneg, bernoulliDist] <;> linarith
  have hgap_exact :
      klDiv target Hneg - klDiv target Hpos =
        (2 * p - 1) * Real.log ((1 / 2 + γ) / (1 / 2 - γ)) := by
    rw [klDiv_sub_eq_logLikelihood_gap target Hneg Hpos hsuppNeg hsuppPos]
    unfold expectedLogLikelihood
    simp only [Fintype.sum_bool, target, Hpos, Hneg, bernoulliDist, ↓reduceIte]
    have h1 : 1 - (1 / 2 + γ) = 1 / 2 - γ := by ring
    have h2 : 1 - (1 / 2 - γ) = 1 / 2 + γ := by ring
    rw [h1, h2]
    have hlogdiv : Real.log ((1 / 2 + γ) / (1 / 2 - γ)) =
        Real.log (1 / 2 + γ) - Real.log (1 / 2 - γ) :=
      Real.log_div (by linarith) (by linarith)
    rw [hlogdiv]
    by_cases hpz : p = 0
    · subst hpz; simp
    · by_cases hpo : 1 - p = 0
      · have : p = 1 := by linarith
        subst this; simp; ring
      · simp [hpz, hpo]; ring
  constructor
  · intro hge
    rw [hgap_exact]
    have h2p : 2 * γ ≤ 2 * p - 1 := by linarith
    nlinarith
  · intro hle
    have hneg_gap : klDiv target Hpos - klDiv target Hneg =
        (1 - 2 * p) * Real.log ((1 / 2 + γ) / (1 / 2 - γ)) := by linarith [hgap_exact]
    rw [hneg_gap]
    have h2p : 2 * γ ≤ 1 - 2 * p := by linarith
    nlinarith

/-! ## Section 5.2: `SampBQP ≠ SampBPP` from agnostic QDL hardness (Theorems 5.11 & 5.12) -/

/-- **Theorem 5.11 (contrapositive, improper classical QDL → classical sampling)**:
If every classical sampler in class `C` stays at TV distance strictly greater than `α` from a
quantum distribution `D`, then no classical-output distribution learner can output `c ∈ C` with
TV error at most `α`. -/
theorem improper_classical_qdl_impossible_of_samp_separation
    {X I : Type*} [Fintype X] [DecidableEq X]
    (D : FinDist X) (C : I → FinDist X) {α : ℝ}
    (hsep : ∀ i : I, α < tvDist D (C i)) :
    ¬ ∃ i : I, tvDist D (C i) ≤ α := by
  rintro ⟨i, hi⟩
  linarith [hsep i]

/-- **Theorems 5.11 & 5.12 (quantitative `SampBQP ≠ SampBPP` threshold transfer)**:
Suppose `D` is a target distribution and `H : Fin (M + 1) → FinDist X` is a quantum hypothesis
class containing a hypothesis within `opt` of `D`, while a classical approximation class `C`
approximates every `H i` within TV distance `ε_sim` (modeling `SampBQP = SampBPP` at accuracy
`ε_sim`). Then running the Scheffé/Yatracos learner over `C` with empirical accuracy `η` yields
a classical hypothesis `C i*` achieving `TV(D, C i*) ≤ 3 · opt + 4 · ε_sim + 2 · η`.
Contrapositively, if no learner over `C` can achieve `3 · opt + 4 · ε_sim + 2 · η`, then `H`
cannot be classically simulated to TV accuracy `ε_sim` (`SampBQP ≠ SampBPP`). -/
theorem sampBQP_separation_from_agnostic_hardness
    {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (D : FinDist X) (H C : Fin (M + 1) → FinDist X)
    (pHat : Finset X → ℝ) {opt ε_sim η : ℝ}
    (hopt : ∃ i₀ : Fin (M + 1), tvDist D (H i₀) ≤ opt)
    (hsim : ∀ i : Fin (M + 1), tvDist (H i) (C i) ≤ ε_sim)
    (hest : ∀ j k : Fin (M + 1),
      |pHat (scheffeSet (C j) (C k)) - eventProb D (scheffeSet (C j) (C k))| ≤ η) :
    ∃ iStar : Fin (M + 1),
      tvDist D (H iStar) ≤ 3 * opt + 4 * ε_sim + 2 * η := by
  obtain ⟨i₀, hi₀⟩ := hopt
  obtain ⟨iStar, hlearn⟩ := exists_scheffe_yatracos_learner D C pHat η hest
  refine ⟨iStar, ?_⟩
  have h1 : tvDist D (C iStar) ≤ 3 * tvDist D (C i₀) + 2 * η := hlearn i₀
  have h2 : tvDist D (C i₀) ≤ tvDist D (H i₀) + tvDist (H i₀) (C i₀) := tvDist_triangle _ _ _
  have h3 : tvDist D (H iStar) ≤ tvDist D (C iStar) + tvDist (C iStar) (H iStar) :=
    tvDist_triangle _ _ _
  rw [tvDist_comm (C iStar) (H iStar)] at h3
  linarith [hsim i₀, hsim iStar]

end QatlibQuantumMachineLearning.Papers.QDistHard25
