module

public import QatlibQuantumMachineLearning.Papers.QDistHard25.ScheffeTournament
public import QatlibQuantumMachineLearning.Papers.QDistHard25.ProperOWPuzz
public import QatlibQuantumMachineLearning.Papers.QDistHard25.KLAgnosticQMLE

/-!
# Section 5 & Appendices A–B: Agnostic distribution learning with respect to statistical distance

Formalizes Section 5 and Appendices A–B of Hiroka, Hsieh, and Morimae (arXiv:2507.01292v1):
- **Theorem 5.13 & Claims 5.16–5.18** (`MultEstimator`, `estDisDet`, `estDistinguisher`,
  `claim5_16_ratio_set_accept`, `claim5_17_reverse_set_reject`,
  `theorem5_13_approx_scheffe_distinguisher`): approximate Scheffé distinguisher `Dis^{NP}_ϵ`
  built from a tape-realized Stockmeyer multiplicative estimator (Theorem 2.3), proving
  `SD(D ℓ, D m) ≤ (1 + 1/(4ϵ)) (E_{D ℓ}[Dis] - E_{D m}[Dis]) + 1/(4ϵ)`;
- **Binary-search prefix learner, Claims 5.14–5.15, and Theorem 5.3**
  (`binarySearchBit`, `sigma3PrefixDet`, `sigma3LearnerDist`, `thm5_3_samplePoly`,
  `claim5_15_uniform_concentration`, `claim5_14_prefix_learner_discrepancy`,
  `theorem5_3_sigma3_agnostic_classical_dl`): end-to-end `PPT^{Σ^P_3}` agnostic classical
  distribution learner achieving `SD(D(out), T) ≤ (3 + 1/ϵ) Opt_n + 1/ϵ` with probability
  `≥ 1 - 1/δ` (using the verified sample polynomial `t(n) = 256 (max 1 n)² ϵ(n)² (n + 1 + δ(n))`,
  which supplies the range-width factor `4` missing from the proof-internal constant `100` in
  Eq. (240));
- **Theorem 5.4 (Appendix A)** (`theorem5_4_sigma2PP_agnostic_quantum_dl`) and **Corollaries 5.5
  & 5.6** (`corollary5_5_np_sub_bpp`, `corollary5_6_pp_sub_bqp`): `PPT^{Σ^{PP}_2}` agnostic
  quantum distribution learner from exact `Dis^{PP}` (Theorem A.1) and exact `B^{PP}`
  (Theorem A.2) via the same binary-search prefix learner (without assuming `Opt_n` is known to
  the oracle), together with the `NP ⊆ BPP` and `PP ⊆ BQP` collapses under realistic `1/(2δ)`
  oracle simulation error;
- **Section 5.2 & Appendix B** (`KeyedSampler.AgnosticSDHard`, `SampBQPEqSampBPP`,
  `BlackBoxPPHardSD`, `AvgHardQPE`, `theorem5_11_assumption5_7_implies_samp_sep`,
  `theorem5_12_pp_blackbox_implies_samp_sep`, `avg_proper_qdl_hard_implies_agnostic_sd_hard`,
  `theorem5_9_qaa_implies_assumption5_7`).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QDistHard25

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Helpers for product distributions and zero TV distance -/

/-- Two finite distributions at total variation distance `0` are identical. -/
theorem finDist_eq_of_tvDist_eq_zero {X : Type*} [Fintype X] [DecidableEq X]
    {p q : FinDist X} (h : tvDist p q = 0) : p = q := by
  cases p with
  | mk pp hpn hps =>
    cases q with
    | mk qp hqn hqs =>
      simp only [FinDist.mk.injEq]
      funext x
      have hsum : (∑ y : X, |pp y - qp y|) = 0 := by
        unfold tvDist at h
        linarith
      have h0 : |pp x - qp x| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg _).mp hsum x (Finset.mem_univ x)
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- First-marginal event probability under `prodDist p q`. -/
theorem eventProb_prodDist_fst {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (E : X → Prop) [DecidablePred E] :
    eventProb (prodDist p q) (Finset.univ.filter fun xy : X × Y => E xy.1) =
      eventProb p (Finset.univ.filter E) := by
  unfold eventProb prodDist jointDist
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : E x
  · simp only [hx, ↓reduceIte, ← Finset.mul_sum, q.sum_one, mul_one]
  · simp [hx]

/-- Second-marginal event probability under `prodDist p q`. -/
theorem eventProb_prodDist_snd {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) (E : Y → Prop) [DecidablePred E] :
    eventProb (prodDist p q) (Finset.univ.filter fun xy : X × Y => E xy.2) =
      eventProb q (Finset.univ.filter E) := by
  unfold eventProb prodDist jointDist
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : E y
  · simp only [hy, ↓reduceIte, ← Finset.sum_mul, p.sum_one, one_mul]
  · simp [hy]

/-- Zip equivalence `(Fin t → X) × (Fin t → R) ≃ (Fin t → X × R)`. -/
def zipSampleEquiv (X R : Type*) (t : ℕ) :
    ((Fin t → X) × (Fin t → R)) ≃ (Fin t → X × R) where
  toFun xrs i := (xrs.1 i, xrs.2 i)
  invFun ωs := (fun i => (ωs i).1, fun i => (ωs i).2)
  left_inv xrs := by cases xrs; rfl
  right_inv ωs := by funext i; exact Prod.eta (ωs i)

/-- Reordering `t` independent samples of `X` and `R` matches `t` i.i.d. draws from `prodDist p q`. -/
theorem expect_iidDist_eventProb_map_eq_iidDist_prod {X R Y : Type*}
    [Fintype X] [Fintype R] [Fintype Y] [DecidableEq Y]
    (p : FinDist X) (q : FinDist R) (t : ℕ)
    (g : (Fin t → X × R) → Y) (E : Y → Prop) [DecidablePred E] :
    (iidDist p t).expect (fun xs =>
      eventProb (mapDist (fun rs => g (fun i => (xs i, rs i))) (iidDist q t))
        (Finset.univ.filter E)) =
    eventProb (iidDist (prodDist p q) t) (Finset.univ.filter fun ωs => E (g ωs)) := by
  classical
  have h1 :
      (iidDist p t).expect (fun xs =>
        eventProb (mapDist (fun rs => g (fun i => (xs i, rs i))) (iidDist q t))
          (Finset.univ.filter E)) =
      eventProb (prodDist (iidDist p t) (iidDist q t))
        (Finset.univ.filter fun xrs => E (g (zipSampleEquiv X R t xrs))) := by
    have hmap : ∀ xs : Fin t → X,
        eventProb (mapDist (fun rs => g (fun i => (xs i, rs i))) (iidDist q t))
          (Finset.univ.filter E) =
        eventProb (iidDist q t) (Finset.univ.filter fun rs => E (g (fun i => (xs i, rs i)))) := by
      intro xs
      rw [eventProb_mapDist]
      congr 1
      ext rs
      simp
    simp_rw [hmap]
    exact (eventProb_jointDist_eq_expect (iidDist p t) (fun _ => iidDist q t)
      (fun xs rs => E (g (fun i => (xs i, rs i))))).symm
  rw [h1]
  unfold eventProb
  simp only [Finset.sum_filter]
  refine Fintype.sum_equiv (zipSampleEquiv X R t) _ _ fun xrs => ?_
  by_cases hE : E (g (zipSampleEquiv X R t xrs))
  · simp only [hE, ↓reduceIte]
    change (∏ i : Fin t, p.prob (xrs.1 i)) * (∏ i : Fin t, q.prob (xrs.2 i)) =
      ∏ i : Fin t, (p.prob (xrs.1 i) * q.prob (xrs.2 i))
    rw [Finset.prod_mul_distrib]
  · simp [hE]

/-! ## Theorem 5.13 & Claims 5.16–5.18: Stockmeyer approximate Scheffé distinguisher -/

/-- Tape-realized randomized multiplicative probability estimator `Estimate_η(z, x; r)`
(Theorem 2.3 / Stockmeyer `[Sto83]`): given independent random tape `r ← randDist`, outputs
`val z x r : ℝ` lying within `(1 ± η) · Pr[x ← D(z)]` with probability at least `1 - η`. -/
structure MultEstimator {X : Type*} [Fintype X] {n : ℕ} (D : BitStr n → FinDist X) (η : ℝ) where
  Rand : Type
  [fintypeRand : Fintype Rand]
  [decEqRand : DecidableEq Rand]
  randDist : FinDist Rand
  val : BitStr n → X → Rand → ℝ
  accurate : ∀ (z : BitStr n) (x : X),
    1 - η ≤ eventProb randDist
      (Finset.univ.filter fun r =>
        (1 - η) * (D z).prob x ≤ val z x r ∧ val z x r ≤ (1 + η) * (D z).prob x)

attribute [instance] MultEstimator.fintypeRand MultEstimator.decEqRand

/-- Deterministic tape function for `Dis^{NP}_ϵ(ℓ, m, x; (r₁, r₂))` (Theorem 5.13, lines
2719–2726): evaluates `E_ℓ = est.val ℓ x r₁` and `E_m = est.val m x r₂` and outputs `true` (`1`)
iff `E_ℓ ≥ (1 + 1 / (16 ϵ)) E_m`. -/
noncomputable def estDisDet {X : Type*} [Fintype X] {n : ℕ}
    {D : BitStr n → FinDist X} {ϵ : ℝ}
    (est : MultEstimator D (1 / (500 * ϵ)))
    (ℓ m : BitStr n) (x : X) (rr : est.Rand × est.Rand) : Bool :=
  by
    classical
    exact decide ((1 + 1 / (16 * ϵ)) * est.val m x rr.2 ≤ est.val ℓ x rr.1)

/-- Induced randomized distinguisher `Dis^{NP}_ϵ(ℓ, m, x)` using two independent estimator tapes. -/
noncomputable def estDistinguisher {X : Type*} [Fintype X] {n : ℕ}
    {D : BitStr n → FinDist X} {ϵ : ℝ}
    (est : MultEstimator D (1 / (500 * ϵ)))
    (ℓ m : BitStr n) (x : X) : FinDist Bool :=
  mapDist (estDisDet est ℓ m x) (prodDist est.randDist est.randDist)

/-- **Claim 5.16 (Eqs. (254), (270)–(273))**: for `ϵ ≥ 1` and every `x ∈ S_n`
(`(1 + 1 / (8 ϵ)) D(m)(x) ≤ D(ℓ)(x)`), `estDistinguisher est ℓ m x` outputs `true` with
probability at least `1 - 1 / (250 ϵ)`. -/
theorem claim5_16_ratio_set_accept {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {D : BitStr n → FinDist X} {ϵ : ℝ} (hϵ : 1 ≤ ϵ)
    (est : MultEstimator D (1 / (500 * ϵ)))
    (ℓ m : BitStr n) (x : X)
    (hx : x ∈ ratioSeparatedSet (D ℓ) (D m) (1 / (8 * ϵ))) :
    1 - 1 / (250 * ϵ) ≤ (estDistinguisher est ℓ m x).prob true := by
  classical
  have hϵ_pos : 0 < ϵ := by linarith
  have hx_ratio : (1 + 1 / (8 * ϵ)) * (D m).prob x ≤ (D ℓ).prob x :=
    (Finset.mem_filter.mp hx).2
  set J := prodDist est.randDist est.randDist
  have hprob_true :
      (estDistinguisher est ℓ m x).prob true =
        eventProb J (Finset.univ.filter fun rr : est.Rand × est.Rand =>
          (1 + 1 / (16 * ϵ)) * est.val m x rr.2 ≤ est.val ℓ x rr.1) := by
    unfold estDistinguisher estDisDet eventProb
    rw [prob_mapDist, Finset.sum_filter]
    refine Finset.sum_congr rfl fun rr _ => ?_
    simp [J, decide_eq_true_eq]
  rw [hprob_true]
  let G₁ : est.Rand × est.Rand → Prop := fun rr =>
    (1 - 1 / (500 * ϵ)) * (D ℓ).prob x ≤ est.val ℓ x rr.1 ∧
    est.val ℓ x rr.1 ≤ (1 + 1 / (500 * ϵ)) * (D ℓ).prob x
  let G₂ : est.Rand × est.Rand → Prop := fun rr =>
    (1 - 1 / (500 * ϵ)) * (D m).prob x ≤ est.val m x rr.2 ∧
    est.val m x rr.2 ≤ (1 + 1 / (500 * ϵ)) * (D m).prob x
  have hG₁ : 1 - 1 / (500 * ϵ) ≤ eventProb J (Finset.univ.filter G₁) := by
    change 1 - 1 / (500 * ϵ) ≤
      eventProb (prodDist est.randDist est.randDist)
        (Finset.univ.filter fun rr : est.Rand × est.Rand =>
          (1 - 1 / (500 * ϵ)) * (D ℓ).prob x ≤ est.val ℓ x rr.1 ∧
          est.val ℓ x rr.1 ≤ (1 + 1 / (500 * ϵ)) * (D ℓ).prob x)
    rw [eventProb_prodDist_fst (E := fun r =>
      (1 - 1 / (500 * ϵ)) * (D ℓ).prob x ≤ est.val ℓ x r ∧
      est.val ℓ x r ≤ (1 + 1 / (500 * ϵ)) * (D ℓ).prob x)]
    exact est.accurate ℓ x
  have hG₂ : 1 - 1 / (500 * ϵ) ≤ eventProb J (Finset.univ.filter G₂) := by
    change 1 - 1 / (500 * ϵ) ≤
      eventProb (prodDist est.randDist est.randDist)
        (Finset.univ.filter fun rr : est.Rand × est.Rand =>
          (1 - 1 / (500 * ϵ)) * (D m).prob x ≤ est.val m x rr.2 ∧
          est.val m x rr.2 ≤ (1 + 1 / (500 * ϵ)) * (D m).prob x)
    rw [eventProb_prodDist_snd (E := fun r =>
      (1 - 1 / (500 * ϵ)) * (D m).prob x ≤ est.val m x r ∧
      est.val m x r ≤ (1 + 1 / (500 * ϵ)) * (D m).prob x)]
    exact est.accurate m x
  have hG12 : 1 - 1 / (250 * ϵ) ≤ eventProb J (Finset.univ.filter fun rr => G₁ rr ∧ G₂ rr) := by
    have hinter := eventProb_inter_ge J G₁ G₂
    have h250 : 1 / (500 * ϵ) + 1 / (500 * ϵ) = 1 / (250 * ϵ) := by ring
    linarith
  refine le_trans hG12 (eventProb_filter_mono J fun rr ⟨h1, h2⟩ => ?_)
  have hq : 0 ≤ (D m).prob x := (D m).nonneg x
  have h1sub_nn : 0 ≤ 1 - 1 / (500 * ϵ) := by
    have hle : 1 / (500 * ϵ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hcoeff :
      (1 + 1 / (16 * ϵ)) * (1 + 1 / (500 * ϵ)) ≤ (1 - 1 / (500 * ϵ)) * (1 + 1 / (8 * ϵ)) := by
    have hdiff :
        (1 - 1 / (500 * ϵ)) * (1 + 1 / (8 * ϵ)) - (1 + 1 / (16 * ϵ)) * (1 + 1 / (500 * ϵ)) =
          (468 * ϵ - 3) / (8000 * ϵ ^ 2) := by
      field_simp [ne_of_gt hϵ_pos]; ring
    have hpos : 0 ≤ (468 * ϵ - 3) / (8000 * ϵ ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  calc
    (1 + 1 / (16 * ϵ)) * est.val m x rr.2
      ≤ (1 + 1 / (16 * ϵ)) * ((1 + 1 / (500 * ϵ)) * (D m).prob x) :=
          mul_le_mul_of_nonneg_left h2.2 (by positivity)
    _ = ((1 + 1 / (16 * ϵ)) * (1 + 1 / (500 * ϵ))) * (D m).prob x := by ring
    _ ≤ ((1 - 1 / (500 * ϵ)) * (1 + 1 / (8 * ϵ))) * (D m).prob x :=
          mul_le_mul_of_nonneg_right hcoeff hq
    _ = (1 - 1 / (500 * ϵ)) * ((1 + 1 / (8 * ϵ)) * (D m).prob x) := by ring
    _ ≤ (1 - 1 / (500 * ϵ)) * (D ℓ).prob x := mul_le_mul_of_nonneg_left hx_ratio h1sub_nn
    _ ≤ est.val ℓ x rr.1 := h1.1

/-- **Claim 5.17 (Eqs. (255), (274)–(279))**: for `ϵ ≥ 1` and every `x ∈ U_n`
(`D(ℓ)(x) < D(m)(x)`), `estDistinguisher est ℓ m x` outputs `true` with probability at most
`1 / (250 ϵ)`. -/
theorem claim5_17_reverse_set_reject {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {D : BitStr n → FinDist X} {ϵ : ℝ} (hϵ : 1 ≤ ϵ)
    (est : MultEstimator D (1 / (500 * ϵ)))
    (ℓ m : BitStr n) (x : X)
    (hx : x ∈ reverseSet (D ℓ) (D m)) :
    (estDistinguisher est ℓ m x).prob true ≤ 1 / (250 * ϵ) := by
  classical
  have hϵ_pos : 0 < ϵ := by linarith
  have hx_lt : (D ℓ).prob x < (D m).prob x := (Finset.mem_filter.mp hx).2
  set J := prodDist est.randDist est.randDist
  have hprob_true :
      (estDistinguisher est ℓ m x).prob true =
        eventProb J (Finset.univ.filter fun rr : est.Rand × est.Rand =>
          (1 + 1 / (16 * ϵ)) * est.val m x rr.2 ≤ est.val ℓ x rr.1) := by
    unfold estDistinguisher estDisDet eventProb
    rw [prob_mapDist, Finset.sum_filter]
    refine Finset.sum_congr rfl fun rr _ => ?_
    simp [J, decide_eq_true_eq]
  rw [hprob_true]
  let G₁ : est.Rand × est.Rand → Prop := fun rr =>
    (1 - 1 / (500 * ϵ)) * (D ℓ).prob x ≤ est.val ℓ x rr.1 ∧
    est.val ℓ x rr.1 ≤ (1 + 1 / (500 * ϵ)) * (D ℓ).prob x
  let G₂ : est.Rand × est.Rand → Prop := fun rr =>
    (1 - 1 / (500 * ϵ)) * (D m).prob x ≤ est.val m x rr.2 ∧
    est.val m x rr.2 ≤ (1 + 1 / (500 * ϵ)) * (D m).prob x
  have hG₁ : 1 - 1 / (500 * ϵ) ≤ eventProb J (Finset.univ.filter G₁) := by
    change 1 - 1 / (500 * ϵ) ≤
      eventProb (prodDist est.randDist est.randDist)
        (Finset.univ.filter fun rr : est.Rand × est.Rand =>
          (1 - 1 / (500 * ϵ)) * (D ℓ).prob x ≤ est.val ℓ x rr.1 ∧
          est.val ℓ x rr.1 ≤ (1 + 1 / (500 * ϵ)) * (D ℓ).prob x)
    rw [eventProb_prodDist_fst (E := fun r =>
      (1 - 1 / (500 * ϵ)) * (D ℓ).prob x ≤ est.val ℓ x r ∧
      est.val ℓ x r ≤ (1 + 1 / (500 * ϵ)) * (D ℓ).prob x)]
    exact est.accurate ℓ x
  have hG₂ : 1 - 1 / (500 * ϵ) ≤ eventProb J (Finset.univ.filter G₂) := by
    change 1 - 1 / (500 * ϵ) ≤
      eventProb (prodDist est.randDist est.randDist)
        (Finset.univ.filter fun rr : est.Rand × est.Rand =>
          (1 - 1 / (500 * ϵ)) * (D m).prob x ≤ est.val m x rr.2 ∧
          est.val m x rr.2 ≤ (1 + 1 / (500 * ϵ)) * (D m).prob x)
    rw [eventProb_prodDist_snd (E := fun r =>
      (1 - 1 / (500 * ϵ)) * (D m).prob x ≤ est.val m x r ∧
      est.val m x r ≤ (1 + 1 / (500 * ϵ)) * (D m).prob x)]
    exact est.accurate m x
  have hG12 : 1 - 1 / (250 * ϵ) ≤ eventProb J (Finset.univ.filter fun rr => G₁ rr ∧ G₂ rr) := by
    have hinter := eventProb_inter_ge J G₁ G₂
    have h250 : 1 / (500 * ϵ) + 1 / (500 * ϵ) = 1 / (250 * ϵ) := by ring
    linarith
  have hreject :
      eventProb J (Finset.univ.filter fun rr => G₁ rr ∧ G₂ rr) ≤
        eventProb J (Finset.univ.filter fun rr =>
          ¬ ((1 + 1 / (16 * ϵ)) * est.val m x rr.2 ≤ est.val ℓ x rr.1)) := by
    refine eventProb_filter_mono J fun rr ⟨h1, h2⟩ => ?_
    rw [not_le]
    have hq_pos : 0 < (D m).prob x := lt_of_le_of_lt ((D ℓ).nonneg x) hx_lt
    have hcoeff : 1 + 1 / (500 * ϵ) ≤ (1 + 1 / (16 * ϵ)) * (1 - 1 / (500 * ϵ)) := by
      have hdiff :
          (1 + 1 / (16 * ϵ)) * (1 - 1 / (500 * ϵ)) - (1 + 1 / (500 * ϵ)) =
            (468 * ϵ - 1) / (8000 * ϵ ^ 2) := by
        field_simp [ne_of_gt hϵ_pos]; ring
      have hpos : 0 ≤ (468 * ϵ - 1) / (8000 * ϵ ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    have hstrict : (1 + 1 / (500 * ϵ)) * (D ℓ).prob x < (1 + 1 / (500 * ϵ)) * (D m).prob x :=
      mul_lt_mul_of_pos_left hx_lt (by positivity)
    have hstep1 : (1 + 1 / (500 * ϵ)) * (D m).prob x ≤
        (1 + 1 / (16 * ϵ)) * ((1 - 1 / (500 * ϵ)) * (D m).prob x) := by
      calc
        (1 + 1 / (500 * ϵ)) * (D m).prob x
          ≤ ((1 + 1 / (16 * ϵ)) * (1 - 1 / (500 * ϵ))) * (D m).prob x :=
              mul_le_mul_of_nonneg_right hcoeff (le_of_lt hq_pos)
        _ = (1 + 1 / (16 * ϵ)) * ((1 - 1 / (500 * ϵ)) * (D m).prob x) := by ring
    have hstep2 : (1 + 1 / (16 * ϵ)) * ((1 - 1 / (500 * ϵ)) * (D m).prob x) ≤
        (1 + 1 / (16 * ϵ)) * est.val m x rr.2 :=
      mul_le_mul_of_nonneg_left h2.1 (by positivity)
    linarith [h1.2]
  rw [eventProb_filter_compl] at hreject
  linarith

/-- **Theorem 5.13 (Eqs. (194)–(196), (257)–(269))**:
for `ϵ ≥ 1` and any Stockmeyer multiplicative estimator `est : MultEstimator D (1 / (500 * ϵ))`,
the induced distinguisher `estDistinguisher est` satisfies
`SD(D ℓ, D m) ≤ (1 + 1/(4ϵ)) · (E_{D ℓ}[Dis] - E_{D m}[Dis]) + 1/(4ϵ)` for all `(ℓ, m)`
(in particular whenever `SD(D ℓ, D m) ≥ 1 / ϵ`). -/
theorem theorem5_13_approx_scheffe_distinguisher {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    {D : BitStr n → FinDist X} {ϵ : ℝ} (hϵ : 1 ≤ ϵ)
    (est : MultEstimator D (1 / (500 * ϵ))) (ℓ m : BitStr n) :
    tvDist (D ℓ) (D m) ≤
      (1 + 1 / (4 * ϵ)) *
        ((D ℓ).expect (fun x => (estDistinguisher est ℓ m x).prob true) -
         (D m).expect (fun x => (estDistinguisher est ℓ m x).prob true)) +
      1 / (4 * ϵ) := by
  have hϵ_pos : 0 < ϵ := by linarith
  have hδ1 : 1 / (250 * ϵ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hadv := approx_scheffe_distinguisher_advantage (D ℓ) (D m)
    (fun x => (estDistinguisher est ℓ m x).prob true)
    (γ := 1 / (8 * ϵ)) (δ := 1 / (250 * ϵ))
    (by positivity) (by positivity) hδ1
    (fun x => (estDistinguisher est ℓ m x).nonneg true)
    (fun x hx => claim5_16_ratio_set_accept hϵ est ℓ m x hx)
    (fun x hx => claim5_17_reverse_set_reject hϵ est ℓ m x hx)
  set S : ℝ := tvDist (D ℓ) (D m)
  have hS0 : 0 ≤ S := tvDist_nonneg (D ℓ) (D m)
  have hmul := mul_le_mul_of_nonneg_left hadv (show 0 ≤ 1 + 1 / (4 * ϵ) by positivity)
  have hcoef_S : 1 ≤ (1 + 1 / (4 * ϵ)) * (1 - 1 / (250 * ϵ)) := by
    have hdiff : (1 + 1 / (4 * ϵ)) * (1 - 1 / (250 * ϵ)) - 1 = (246 * ϵ - 1) / (1000 * ϵ ^ 2) := by
      field_simp [ne_of_gt hϵ_pos]; ring
    have hpos : 0 ≤ (246 * ϵ - 1) / (1000 * ϵ ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hconst_nn :
      0 ≤ 1 / (4 * ϵ) - (1 + 1 / (4 * ϵ)) * ((1 - 1 / (250 * ϵ)) * (1 / (8 * ϵ)) + 1 / (250 * ϵ)) := by
    have hident :
        1 / (4 * ϵ) - (1 + 1 / (4 * ϵ)) * ((1 - 1 / (250 * ϵ)) * (1 / (8 * ϵ)) + 1 / (250 * ϵ)) =
          (968 * ϵ ^ 2 - 254 * ϵ + 1) / (8000 * ϵ ^ 3) := by
      field_simp [ne_of_gt hϵ_pos]; ring
    rw [hident]
    apply div_nonneg _ (by positivity)
    nlinarith
  have hexpand :
      (1 + 1 / (4 * ϵ)) * ((1 - 1 / (250 * ϵ)) * (S - 1 / (8 * ϵ)) - 1 / (250 * ϵ)) + 1 / (4 * ϵ) =
        ((1 + 1 / (4 * ϵ)) * (1 - 1 / (250 * ϵ))) * S +
        (1 / (4 * ϵ) - (1 + 1 / (4 * ϵ)) * ((1 - 1 / (250 * ϵ)) * (1 / (8 * ϵ)) + 1 / (250 * ϵ))) := by
    ring
  nlinarith

/-! ## Binary-search prefix learner, Claims 5.14–5.15, and Theorems 5.3–5.4 -/

/-- Optimal statistical distance `Opt_n = min_{a ∈ {0,1}ⁿ} SD(T, D(a))` (Definition 5.1). -/
noncomputable def sdOpt {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : BitStr n → FinDist X) (T : FinDist X) : ℝ :=
  Finset.univ.inf' ⟨fun _ => false, Finset.mem_univ _⟩ (fun a : BitStr n => tvDist T (D a))

theorem sdOpt_le {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : BitStr n → FinDist X) (T : FinDist X) (a : BitStr n) :
    sdOpt D T ≤ tvDist T (D a) :=
  Finset.inf'_le (fun b => tvDist T (D b)) (Finset.mem_univ a)

theorem sdOpt_nonneg {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (D : BitStr n → FinDist X) (T : FinDist X) :
    0 ≤ sdOpt D T :=
  Finset.le_inf' _ _ fun a _ => tvDist_nonneg T (D a)

/-- Success probability of a `t`-sample agnostic SD learner `A` against target `T` (Eq. (183)). -/
noncomputable def agnosticSDSuccess (S : KeyedSampler) (t ϵ : PosPoly)
    (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n))
    (T : ∀ n, FinDist (BitStr (S.outLen n))) (n : ℕ) : ℝ :=
  by
    classical
    exact (iidDist (T n) (t n)).expect fun xs =>
      eventProb (A n xs)
        (Finset.univ.filter fun h =>
          tvDist (S.D n h) (T n) ≤
            (3 + 1 / (ϵ n : ℝ)) * sdOpt (S.D n) (T n) + 1 / (ϵ n : ℝ))

/-- Recursive `k`-step midpoint binary search comparing `f₀, f₁ ∈ [lo, hi]` via threshold queries
`f_β ≤ mid` (matching Algorithm `A^{Σ^P_3}` Step 2(a)–(b), lines 2344–2359). -/
noncomputable def binarySearchLoop (f₀ f₁ : ℝ) : ℕ → ℝ → ℝ → Bool
  | 0, _, _ => true
  | k + 1, lo, hi =>
    by
      classical
      let mid := (lo + hi) / 2
      exact if f₀ ≤ mid then
        if f₁ ≤ mid then binarySearchLoop f₀ f₁ k lo mid else false
      else
        if f₁ ≤ mid then true else binarySearchLoop f₀ f₁ k mid hi

/-- `n`-step binary search over `[0, 1]` selecting `out_I ∈ {0, 1}` (lines 2344–2359). -/
noncomputable def binarySearchBit (f₀ f₁ : ℝ) (n : ℕ) : Bool :=
  binarySearchLoop f₀ f₁ n 0 1

/-- Invariant of `binarySearchLoop`: for `f₀, f₁ ∈ [lo, hi]`, the chosen branch has value at most
`min f₀ f₁ + (hi - lo) / 2 ^ k`. -/
theorem binarySearchLoop_spec (f₀ f₁ : ℝ) :
    ∀ (k : ℕ) (lo hi : ℝ), lo ≤ f₀ → f₀ ≤ hi → lo ≤ f₁ → f₁ ≤ hi →
      (if binarySearchLoop f₀ f₁ k lo hi then f₁ else f₀) ≤
        min f₀ f₁ + (hi - lo) / (2 : ℝ) ^ k := by
  intro k
  induction k with
  | zero =>
      intro lo hi hlo0 _ hlo1 hhi1
      simp only [binarySearchLoop, ↓reduceIte, pow_zero, div_one]
      have hmin : lo ≤ min f₀ f₁ := le_min hlo0 hlo1
      linarith
  | succ k ih =>
      intro lo hi hlo0 hhi0 hlo1 hhi1
      unfold binarySearchLoop
      set mid : ℝ := (lo + hi) / 2
      have hhalf_lo : (mid - lo) / (2 : ℝ) ^ k = (hi - lo) / (2 : ℝ) ^ (k + 1) := by
        dsimp [mid]; rw [pow_succ]; ring
      have hhalf_hi : (hi - mid) / (2 : ℝ) ^ k = (hi - lo) / (2 : ℝ) ^ (k + 1) := by
        dsimp [mid]; rw [pow_succ]; ring
      have hwidth_nn : 0 ≤ (hi - lo) / (2 : ℝ) ^ (k + 1) :=
        div_nonneg (by linarith) (by positivity)
      by_cases h0 : f₀ ≤ mid
      · by_cases h1 : f₁ ≤ mid
        · simp only [h0, h1, ↓reduceIte]
          have hrec := ih lo mid hlo0 h0 hlo1 h1
          rwa [hhalf_lo] at hrec
        · simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
          have hmin : min f₀ f₁ = f₀ := min_eq_left (le_of_lt (lt_of_le_of_lt h0 (lt_of_not_ge h1)))
          rw [hmin]
          linarith
      · by_cases h1 : f₁ ≤ mid
        · simp only [h0, h1, ↓reduceIte]
          have hmin : min f₀ f₁ = f₁ := min_eq_right (le_of_lt (lt_of_le_of_lt h1 (lt_of_not_ge h0)))
          rw [hmin]
          linarith
        · simp only [h0, h1, ↓reduceIte]
          have hrec := ih mid hi (le_of_lt (lt_of_not_ge h0)) hhi0
            (le_of_lt (lt_of_not_ge h1)) hhi1
          rwa [hhalf_hi] at hrec

/-- Binary search accuracy over `[0, 1]`: for `f₀, f₁ ∈ [0, 1]`,
`f(binarySearchBit f₀ f₁ n) ≤ min f₀ f₁ + 1 / 2^n`. -/
theorem binarySearchBit_spec {f₀ f₁ : ℝ} (h0a : 0 ≤ f₀) (h0b : f₀ ≤ 1)
    (h1a : 0 ≤ f₁) (h1b : f₁ ≤ 1) (n : ℕ) :
    (if binarySearchBit f₀ f₁ n then f₁ else f₀) ≤ min f₀ f₁ + 1 / (2 : ℝ) ^ n := by
  have h := binarySearchLoop_spec f₀ f₁ n 0 1 h0a h0b h1a h1b
  rw [sub_zero] at h
  exact h

/-- Finset of all `n`-bit strings matching a prefix `pref : Fin k → Bool` (`k ≤ n`). -/
def prefixExtSet {n k : ℕ} (hk : k ≤ n) (pref : Fin k → Bool) : Finset (BitStr n) :=
  Finset.univ.filter fun a => ∀ i : Fin k, a ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ = pref i

theorem prefixExtSet_nonempty {n k : ℕ} (hk : k ≤ n) (pref : Fin k → Bool) :
    (prefixExtSet hk pref).Nonempty := by
  refine ⟨fun j => if hj : j.val < k then pref ⟨j.val, hj⟩ else false, ?_⟩
  simp only [prefixExtSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  simp [i.isLt]

/-- Minimum of `score : BitStr n → ℝ` over all keys extending prefix `pref : Fin k → Bool`.
The threshold predicate `prefixMin score hk pref ≤ ω` is identically the `Σ_2` language membership
`∃ suffix, ∀ b, |empDiff(pref ‖ suffix, b)| ≤ ω` (Eqs. (199)–(201)). -/
noncomputable def prefixMin {n : ℕ} (score : BitStr n → ℝ) {k : ℕ} (hk : k ≤ n)
    (pref : Fin k → Bool) : ℝ :=
  (prefixExtSet hk pref).inf' (prefixExtSet_nonempty hk pref) score

theorem prefixMin_le_of_mem {n k : ℕ} (score : BitStr n → ℝ) (hk : k ≤ n)
    (pref : Fin k → Bool) {a : BitStr n} (ha : a ∈ prefixExtSet hk pref) :
    prefixMin score hk pref ≤ score a :=
  Finset.inf'_le score ha

theorem exists_attains_prefixMin {n k : ℕ} (score : BitStr n → ℝ) (hk : k ≤ n)
    (pref : Fin k → Bool) :
    ∃ a ∈ prefixExtSet hk pref, score a = prefixMin score hk pref := by
  obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image (prefixExtSet hk pref) score
    (prefixExtSet_nonempty hk pref)
  refine ⟨a, ha, le_antisymm ?_ (prefixMin_le_of_mem score hk pref ha)⟩
  exact Finset.le_inf' _ _ fun b hb => hmin b hb

theorem min_prefixMin_snoc_le {n k : ℕ} (score : BitStr n → ℝ) (hk : k + 1 ≤ n)
    (pref : Fin k → Bool) :
    min (prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref false))
        (prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref true)) ≤
      prefixMin score (Nat.le_of_succ_le hk) pref := by
  obtain ⟨a, ha, hscore⟩ := exists_attains_prefixMin score (Nat.le_of_succ_le hk) pref
  have ha_pref : ∀ i : Fin k, a ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ = pref i :=
    (Finset.mem_filter.mp ha).2
  have ha_snoc : a ∈ prefixExtSet hk (Fin.snoc (α := fun _ => Bool) pref (a ⟨k, hk⟩)) := by
    simp only [prefixExtSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    refine Fin.lastCases ?_ ?_ i
    · simp [Fin.snoc_last]
    · intro j
      simpa [Fin.snoc_castSucc] using ha_pref j
  have hle : prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref (a ⟨k, hk⟩)) ≤ score a :=
    prefixMin_le_of_mem score hk _ ha_snoc
  rw [hscore] at hle
  cases hb : a ⟨k, hk⟩
  · rw [hb] at hle; exact le_trans (min_le_left _ _) hle
  · rw [hb] at hle; exact le_trans (min_le_right _ _) hle

/-- Iterative prefix builder implementing Algorithm `A^{Σ^P_3}` Step 2 (lines 2343–2362):
chooses bits `out_1, ..., out_k` one by one using `n`-step binary search on `prefixMin score`. -/
noncomputable def buildPrefix {n : ℕ} (score : BitStr n → ℝ) :
    ∀ (k : ℕ), k ≤ n → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, hk =>
    let pref := buildPrefix score k (Nat.le_of_succ_le hk)
    let f₀ := prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref false)
    let f₁ := prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref true)
    Fin.snoc (α := fun _ => Bool) pref (binarySearchBit f₀ f₁ n)

/-- Induction invariant of `buildPrefix`: after `k` steps, `prefixMin score hk (buildPrefix score k hk)`
is at most `(min_a score a) + k / 2^n` whenever `score` takes values in `[0, 1]`. -/
theorem buildPrefix_spec {n : ℕ} (score : BitStr n → ℝ)
    (h0 : ∀ a, 0 ≤ score a) (h1 : ∀ a, score a ≤ 1) :
    ∀ (k : ℕ) (hk : k ≤ n) (aOpt : BitStr n),
      prefixMin score hk (buildPrefix score k hk) ≤
        score aOpt + (k : ℝ) / (2 : ℝ) ^ n := by
  intro k
  induction k with
  | zero =>
      intro hk aOpt
      simp only [Nat.cast_zero, zero_div, add_zero]
      refine prefixMin_le_of_mem score hk (buildPrefix score 0 hk) ?_
      simp [prefixExtSet]
  | succ k ih =>
      intro hk aOpt
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      set pref := buildPrefix score k hk'
      set f₀ := prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref false)
      set f₁ := prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref true)
      have hf₀0 : 0 ≤ f₀ := Finset.le_inf' _ _ fun a _ => h0 a
      have hf₀1 : f₀ ≤ 1 := by
        obtain ⟨a, ha⟩ := prefixExtSet_nonempty hk (Fin.snoc (α := fun _ => Bool) pref false)
        exact le_trans (prefixMin_le_of_mem score hk _ ha) (h1 a)
      have hf₁0 : 0 ≤ f₁ := Finset.le_inf' _ _ fun a _ => h0 a
      have hf₁1 : f₁ ≤ 1 := by
        obtain ⟨a, ha⟩ := prefixExtSet_nonempty hk (Fin.snoc (α := fun _ => Bool) pref true)
        exact le_trans (prefixMin_le_of_mem score hk _ ha) (h1 a)
      have hbs := binarySearchBit_spec hf₀0 hf₀1 hf₁0 hf₁1 n
      have hmin := min_prefixMin_snoc_le score hk pref
      have hrec := ih hk' aOpt
      have hstep :
          prefixMin score hk (buildPrefix score (k + 1) hk) =
            if binarySearchBit f₀ f₁ n then f₁ else f₀ := by
        change prefixMin score hk (Fin.snoc (α := fun _ => Bool) pref (binarySearchBit f₀ f₁ n)) = _
        cases hbit : binarySearchBit f₀ f₁ n <;> simp [f₀, f₁]
      rw [hstep]
      have hcast : ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n = (k : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by
        push_cast; ring
      linarith

/-- Full `n`-bit deterministic hypothesis selector from an empirical discrepancy matrix `empDiff`. -/
noncomputable def sigma3PrefixDet {n : ℕ} (empDiff : BitStr n → BitStr n → ℝ) : BitStr n :=
  buildPrefix
    (fun a => Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun b : BitStr n => |empDiff a b|))
    n le_rfl

/-- Exact guarantee of `sigma3PrefixDet`: if `|empDiff a b| ≤ 1` for all `a, b`, then the output
`out` satisfies `∀ b, |empDiff out b| ≤ (max_b |empDiff aOpt b|) + n / 2^n` for every `aOpt`. -/
theorem sigma3PrefixDet_spec {n : ℕ} (empDiff : BitStr n → BitStr n → ℝ)
    (hbnd : ∀ a b, |empDiff a b| ≤ 1) (aOpt : BitStr n) :
    ∀ b : BitStr n,
      |empDiff (sigma3PrefixDet empDiff) b| ≤
        Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun c : BitStr n => |empDiff aOpt c|) +
          (n : ℝ) / (2 : ℝ) ^ n := by
  set score : BitStr n → ℝ := fun a =>
    Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun c : BitStr n => |empDiff a c|)
  have h0 : ∀ a, 0 ≤ score a := fun a =>
    le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun c : BitStr n => |empDiff a c|) (Finset.mem_univ (fun _ => false)))
  have h1 : ∀ a, score a ≤ 1 := fun a => Finset.sup'_le _ _ fun c _ => hbnd a c
  have hpref := buildPrefix_spec score h0 h1 n le_rfl aOpt
  set out : BitStr n := buildPrefix score n le_rfl
  have hfull : score out = prefixMin score le_rfl out := by
    obtain ⟨a, ha, hscore⟩ := exists_attains_prefixMin score le_rfl out
    have heq : a = out := by
      funext i
      exact (Finset.mem_filter.mp ha).2 i
    rw [heq] at hscore
    exact hscore
  intro b
  have hle_score : |empDiff out b| ≤ score out :=
    Finset.le_sup' (f := fun c : BitStr n => |empDiff out c|) (Finset.mem_univ b)
  change |empDiff out b| ≤ score aOpt + (n : ℝ) / (2 : ℝ) ^ n
  linarith

/-- Explicit sample-complexity polynomial `t(n) = 256 · (max 1 n)² · ϵ(n)² · (n + 1 + δ(n))`
for Theorems 5.3 and 5.4 (repairing the proof-internal constant `100` of line 2302 so that the
two-sided Hoeffding bound for `[-1, 1]`-valued discrepancies with range width `2` covers the
`2^{2n}` union bound unconditionally for all `n ≥ 1`). -/
def thm5_3_samplePoly (ϵ δ : PosPoly) : PosPoly :=
  PosPoly.scale 256 (by norm_num)
    (PosPoly.mul (PosPoly.pow PosPoly.idMaxOne 2)
      (PosPoly.mul (PosPoly.pow ϵ 2)
        (PosPoly.add PosPoly.idSucc δ)))

/-- Single-trial discrepancy random variable `F(a, b)(x, r₁, r₂, r₃) = Dis(a, b, x; r₁) -
Dis(a, b, D(a; r₂); r₃) ∈ [-1, 1]` (Eq. (198) / Eq. (240)). -/
def trialDiscrepancy {X R1 R2 : Type*} {n : ℕ}
    (sampleDet : BitStr n → R2 → X)
    (disDet : BitStr n → BitStr n → X → R1 → Bool)
    (ab : BitStr n × BitStr n) (ω : X × R1 × R2 × R1) : ℝ :=
  (if disDet ab.1 ab.2 ω.1 ω.2.1 then (1 : ℝ) else 0) -
  (if disDet ab.1 ab.2 (sampleDet ab.1 ω.2.2.1) ω.2.2.2 then (1 : ℝ) else 0)

theorem trialDiscrepancy_mem_Icc {X R1 R2 : Type*} {n : ℕ}
    (sampleDet : BitStr n → R2 → X)
    (disDet : BitStr n → BitStr n → X → R1 → Bool)
    (ab : BitStr n × BitStr n) (ω : X × R1 × R2 × R1) :
    trialDiscrepancy sampleDet disDet ab ω ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold trialDiscrepancy
  split_ifs <;> constructor <;> norm_num

/-- Exact expectation of `trialDiscrepancy` under `T ⊗ ρ₁ ⊗ ρ₂ ⊗ ρ₁`: equals
`Pr[1 ← Dis(a, b, T)] - Pr[1 ← Dis(a, b, D(a))]`. -/
theorem expect_trialDiscrepancy {X R1 R2 : Type*}
    [Fintype X] [DecidableEq X] [Fintype R1] [Fintype R2] {n : ℕ}
    (T : FinDist X) (D : BitStr n → FinDist X)
    (Dis : BitStr n → BitStr n → X → FinDist Bool)
    (ρ1 : FinDist R1) (ρ2 : FinDist R2)
    (sampleDet : BitStr n → R2 → X)
    (disDet : BitStr n → BitStr n → X → R1 → Bool)
    (hSample : ∀ a, mapDist (sampleDet a) ρ2 = D a)
    (hDis : ∀ a b x, mapDist (disDet a b x) ρ1 = Dis a b x)
    (a b : BitStr n) :
    (prodDist T (prodDist ρ1 (prodDist ρ2 ρ1))).expect
        (trialDiscrepancy sampleDet disDet (a, b)) =
      T.expect (fun x => (Dis a b x).prob true) -
      (D a).expect (fun y => (Dis a b y).prob true) := by
  have hbool : ∀ (x : X),
      ρ1.expect (fun r => if disDet a b x r then (1 : ℝ) else 0) = (Dis a b x).prob true := by
    intro x
    rw [← hDis a b x, prob_mapDist]
    unfold expect
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases h : disDet a b x r = true <;> simp [h]
  have hDexp :
      ρ2.expect (fun r2 => (Dis a b (sampleDet a r2)).prob true) =
        (D a).expect (fun y => (Dis a b y).prob true) := by
    rw [← hSample a]
    unfold mapDist
    rw [expect_bindDist]
    unfold expect
    refine Finset.sum_congr rfl fun r2 _ => ?_
    congr 1
    unfold pointDist
    dsimp only
    rw [Finset.sum_eq_single (sampleDet a r2)]
    · simp
    · intro y _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  unfold expect prodDist jointDist trialDiscrepancy
  simp only [Fintype.sum_prod_type]
  have hsplit : ∀ (x : X),
      (∑ r1 : R1, ∑ r2 : R2, ∑ r3 : R1,
        T.prob x * (ρ1.prob r1 * (ρ2.prob r2 * ρ1.prob r3)) *
          ((if disDet a b x r1 then (1 : ℝ) else 0) -
           (if disDet a b (sampleDet a r2) r3 then (1 : ℝ) else 0))) =
      T.prob x * (Dis a b x).prob true -
      T.prob x * (D a).expect (fun y => (Dis a b y).prob true) := by
    intro x
    have hrew : ∀ r1 r2 r3,
        T.prob x * (ρ1.prob r1 * (ρ2.prob r2 * ρ1.prob r3)) *
          ((if disDet a b x r1 then (1 : ℝ) else 0) -
           (if disDet a b (sampleDet a r2) r3 then (1 : ℝ) else 0)) =
        T.prob x * (((ρ1.prob r1 * (if disDet a b x r1 then (1 : ℝ) else 0)) * ρ2.prob r2) * ρ1.prob r3) -
        T.prob x * (ρ1.prob r1 * (ρ2.prob r2 *
          (ρ1.prob r3 * (if disDet a b (sampleDet a r2) r3 then (1 : ℝ) else 0)))) := by
      intro r1 r2 r3; ring
    simp_rw [hrew, Finset.sum_sub_distrib]
    congr 1
    · calc
        ∑ r1 : R1, ∑ r2 : R2, ∑ r3 : R1,
            T.prob x * (((ρ1.prob r1 * (if disDet a b x r1 then (1 : ℝ) else 0)) * ρ2.prob r2) * ρ1.prob r3)
          = T.prob x * ∑ r1 : R1, ∑ r2 : R2, ∑ r3 : R1,
              (((ρ1.prob r1 * (if disDet a b x r1 then (1 : ℝ) else 0)) * ρ2.prob r2) * ρ1.prob r3) := by
                simp_rw [← Finset.mul_sum]
        _ = T.prob x * (Dis a b x).prob true := by
              congr 1
              have h1 : ∀ r1 : R1,
                  (∑ r2 : R2, ∑ r3 : R1,
                    ((ρ1.prob r1 * (if disDet a b x r1 then (1 : ℝ) else 0)) * ρ2.prob r2) * ρ1.prob r3) =
                  ρ1.prob r1 * (if disDet a b x r1 then (1 : ℝ) else 0) := by
                intro r1
                have hinner1 : ∀ r2 : R2,
                    (∑ r3 : R1,
                      ((ρ1.prob r1 * (if disDet a b x r1 then (1 : ℝ) else 0)) * ρ2.prob r2) * ρ1.prob r3) =
                    (ρ1.prob r1 * (if disDet a b x r1 then (1 : ℝ) else 0)) * ρ2.prob r2 := by
                  intro r2
                  rw [← Finset.mul_sum, ρ1.sum_one, mul_one]
                simp_rw [hinner1]
                rw [← Finset.mul_sum, ρ2.sum_one, mul_one]
              simp_rw [h1]
              exact hbool x
    · calc
        ∑ r1 : R1, ∑ r2 : R2, ∑ r3 : R1,
            T.prob x * (ρ1.prob r1 * (ρ2.prob r2 *
              (ρ1.prob r3 * (if disDet a b (sampleDet a r2) r3 then (1 : ℝ) else 0))))
          = T.prob x * ∑ r1 : R1, ∑ r2 : R2, ∑ r3 : R1,
              (ρ1.prob r1 * (ρ2.prob r2 *
                (ρ1.prob r3 * (if disDet a b (sampleDet a r2) r3 then (1 : ℝ) else 0)))) := by
                simp_rw [← Finset.mul_sum]
        _ = T.prob x * (D a).expect (fun y => (Dis a b y).prob true) := by
              congr 1
              have h2 : ∀ r1 : R1,
                  (∑ r2 : R2, ∑ r3 : R1,
                    ρ1.prob r1 * (ρ2.prob r2 * (ρ1.prob r3 * (if disDet a b (sampleDet a r2) r3 then (1 : ℝ) else 0)))) =
                  ρ1.prob r1 * (D a).expect (fun y => (Dis a b y).prob true) := by
                intro r1
                have hinner : ∀ r2 : R2,
                    (∑ r3 : R1, ρ1.prob r1 * (ρ2.prob r2 * (ρ1.prob r3 * (if disDet a b (sampleDet a r2) r3 then (1 : ℝ) else 0)))) =
                      ρ1.prob r1 * (ρ2.prob r2 * (Dis a b (sampleDet a r2)).prob true) := by
                  intro r2
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
                  congr 2
                  exact hbool (sampleDet a r2)
                simp_rw [hinner]
                rw [← Finset.mul_sum]
                exact congrArg (ρ1.prob r1 * ·) hDexp
              simp_rw [h2]
              rw [← Finset.sum_mul, ρ1.sum_one, one_mul]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, T.sum_one, one_mul]
  rfl

/-- Explicit randomized learner `A^{Σ^P_3}` / `A^{Σ^{PP}_2}` (lines 2340–2362):
samples fresh internal randomness `rs ← (ρ₁ ⊗ ρ₂ ⊗ ρ₁)^{⊗ t}` and executes `sigma3PrefixDet`
using `Σ_2` threshold queries to the empirical discrepancy matrix. -/
noncomputable def sigma3LearnerDist {X R1 R2 : Type} [Fintype X] [DecidableEq X]
    [Fintype R1] [DecidableEq R1] [Fintype R2] [DecidableEq R2]
    {n : ℕ} (t : ℕ) (ρ1 : FinDist R1) (ρ2 : FinDist R2)
    (sampleDet : BitStr n → R2 → X)
    (disDet : BitStr n → BitStr n → X → R1 → Bool)
    (xs : Fin t → X) : FinDist (BitStr n) :=
  mapDist
    (fun rs : Fin t → R1 × R2 × R1 =>
      sigma3PrefixDet (fun a b =>
        FinDist.avg (trialDiscrepancy sampleDet disDet (a, b)) (fun i => (xs i, rs i))))
    (iidDist (prodDist ρ1 (prodDist ρ2 ρ1)) t)

/-- **Claim 5.15 (Eqs. (216)–(222), (240)–(247))**:
For `n ≥ 1`, `ϵ ≥ 1`, `δ ≥ 1`, and `t = 256 · n² · ϵ² · (n + 1 + δ)`, with probability at least
`1 - 1 / δ` over `ωs ← (T ⊗ ρ₁ ⊗ ρ₂ ⊗ ρ₁)^{⊗ t}`, the empirical discrepancy concentrates
simultaneously within `1 / (8 n ϵ)` of the true discrepancy for ALL `(a, b) ∈ {0,1}ⁿ × {0,1}ⁿ`. -/
theorem claim5_15_uniform_concentration {X R1 R2 : Type}
    [Fintype X] [DecidableEq X] [Fintype R1] [DecidableEq R1] [Fintype R2] [DecidableEq R2]
    {n ϵ δ : ℕ} (hn : 1 ≤ n) (hϵ : 1 ≤ ϵ) (hδ : 1 ≤ δ)
    (T : FinDist X) (D : BitStr n → FinDist X)
    (Dis : BitStr n → BitStr n → X → FinDist Bool)
    (ρ1 : FinDist R1) (ρ2 : FinDist R2)
    (sampleDet : BitStr n → R2 → X)
    (disDet : BitStr n → BitStr n → X → R1 → Bool)
    (hSample : ∀ a, mapDist (sampleDet a) ρ2 = D a)
    (hDis : ∀ a b x, mapDist (disDet a b x) ρ1 = Dis a b x) :
    let t : ℕ := 256 * n ^ 2 * ϵ ^ 2 * (n + 1 + δ)
    1 - 1 / (δ : ℝ) ≤
      eventProb (iidDist (prodDist T (prodDist ρ1 (prodDist ρ2 ρ1))) t)
        (Finset.univ.filter fun ωs =>
          ∀ (a b : BitStr n),
            |FinDist.avg (trialDiscrepancy sampleDet disDet (a, b)) ωs -
              (T.expect (fun x => (Dis a b x).prob true) -
               (D a).expect (fun y => (Dis a b y).prob true))| ≤
            1 / (8 * (n : ℝ) * (ϵ : ℝ))) := by
  classical
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hϵ_pos : (0 : ℝ) < (ϵ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hϵ)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hδ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  set P := prodDist T (prodDist ρ1 (prodDist ρ2 ρ1))
  have hmean : ∀ ab : BitStr n × BitStr n,
      P.expect (trialDiscrepancy sampleDet disDet ab) =
        T.expect (fun x => (Dis ab.1 ab.2 x).prob true) -
        (D ab.1).expect (fun y => (Dis ab.1 ab.2 y).prob true) := fun ab =>
    expect_trialDiscrepancy T D Dis ρ1 ρ2 sampleDet disDet hSample hDis ab.1 ab.2
  have hhoeff := lemma2_1_uniform_hoeffding_interval P (trialDiscrepancy sampleDet disDet) t
    (a := -1) (b := 1) (ε := 1 / (8 * (n : ℝ) * (ϵ : ℝ))) (δ := 1 / (δ : ℝ))
    ht_pos (by norm_num) (by positivity)
    (fun ab ω => trialDiscrepancy_mem_Icc sampleDet disDet ab ω) ?_
  · refine le_trans hhoeff (eventProb_filter_mono _ fun ωs hωs a b => ?_)
    have h1 := hωs (a, b)
    rwa [hmean (a, b)] at h1
  · have hcard : (Fintype.card (BitStr n × BitStr n) : ℝ) = (2 : ℝ) ^ (2 * n) := by
      rw [Fintype.card_prod, card_bitStr]
      push_cast
      rw [← pow_add, two_mul]
    rw [hcard]
    have hlog_le : Real.log (2 * (2 : ℝ) ^ (2 * n) * (δ : ℝ)) ≤ 2 * ((n : ℝ) + 1 + (δ : ℝ)) := by
      rw [Real.log_mul (by positivity) (ne_of_gt hδ_pos),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlog2 : Real.log 2 ≤ 1 := by
        have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        exact le_of_lt (by have h := Real.log_lt_log (by norm_num) h2lt; rwa [Real.log_exp] at h)
      have hlogδ : Real.log (δ : ℝ) ≤ (δ : ℝ) := by linarith [Real.log_le_sub_one_of_pos hδ_pos]
      push_cast
      nlinarith
    have hexp_arg :
        -2 * (t : ℝ) * (1 / (8 * (n : ℝ) * (ϵ : ℝ))) ^ 2 / ((1 : ℝ) - -1) ^ 2 =
          -(2 * ((n : ℝ) + 1 + (δ : ℝ))) := by
      dsimp [t]
      push_cast
      field_simp [ne_of_gt hn_pos, ne_of_gt hϵ_pos]
      ring
    rw [hexp_arg]
    have hexp_le : Real.exp (-(2 * ((n : ℝ) + 1 + (δ : ℝ)))) ≤ 1 / (2 * (2 : ℝ) ^ (2 * n) * (δ : ℝ)) := by
      calc
        Real.exp (-(2 * ((n : ℝ) + 1 + (δ : ℝ))))
          ≤ Real.exp (-Real.log (2 * (2 : ℝ) ^ (2 * n) * (δ : ℝ))) :=
              Real.exp_le_exp.mpr (by linarith)
        _ = (2 * (2 : ℝ) ^ (2 * n) * (δ : ℝ))⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = 1 / (2 * (2 : ℝ) ^ (2 * n) * (δ : ℝ)) := by rw [one_div]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (show 0 ≤ (2 : ℝ) ^ (2 * n) * 2 by positivity)
    have hrhs : (2 : ℝ) ^ (2 * n) * 2 * (1 / (2 * (2 : ℝ) ^ (2 * n) * (δ : ℝ))) = 1 / (δ : ℝ) := by
      field_simp [ne_of_gt hδ_pos]
    have hlhs : (2 : ℝ) ^ (2 * n) * (2 * Real.exp (-(2 * ((n : ℝ) + 1 + (δ : ℝ))))) =
        (2 : ℝ) ^ (2 * n) * 2 * Real.exp (-(2 * ((n : ℝ) + 1 + (δ : ℝ)))) := by ring
    linarith

/-- **Claim 5.14 (Eq. (203), (223)–(239))**:
for `n ≥ 1`, `ϵ ≥ 1`, `δ ≥ 1`, `t = 256 · n² · ϵ² · (n + 1 + δ)` with `4 · n · ϵ ≤ 2^n`,
running `sigma3LearnerDist` on `xs ← T^{⊗ t}` outputs `out` satisfying
`∀ b, |E_T[Dis(out, b)] - E_{D(out)}[Dis(out, b)]| ≤ Opt_n + 1 / (2 ϵ)` with probability
at least `1 - 1 / δ`. -/
theorem claim5_14_prefix_learner_discrepancy {X R1 R2 : Type}
    [Fintype X] [DecidableEq X] [Fintype R1] [DecidableEq R1] [Fintype R2] [DecidableEq R2]
    {n ϵ δ : ℕ} (hn : 1 ≤ n) (hϵ : 1 ≤ ϵ) (hδ : 1 ≤ δ)
    (hpow : (4 : ℝ) * (n : ℝ) * (ϵ : ℝ) ≤ (2 : ℝ) ^ n)
    (T : FinDist X) (D : BitStr n → FinDist X)
    (Dis : BitStr n → BitStr n → X → FinDist Bool)
    (ρ1 : FinDist R1) (ρ2 : FinDist R2)
    (sampleDet : BitStr n → R2 → X)
    (disDet : BitStr n → BitStr n → X → R1 → Bool)
    (hSample : ∀ a, mapDist (sampleDet a) ρ2 = D a)
    (hDis : ∀ a b x, mapDist (disDet a b x) ρ1 = Dis a b x) :
    let t : ℕ := 256 * n ^ 2 * ϵ ^ 2 * (n + 1 + δ)
    1 - 1 / (δ : ℝ) ≤
      (iidDist T t).expect fun xs =>
        eventProb (sigma3LearnerDist t ρ1 ρ2 sampleDet disDet xs)
          (Finset.univ.filter fun out =>
            ∀ b : BitStr n,
              |T.expect (fun x => (Dis out b x).prob true) -
               (D out).expect (fun y => (Dis out b y).prob true)| ≤
              sdOpt D T + 1 / (2 * (ϵ : ℝ))) := by
  classical
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
  have hϵ_pos : (0 : ℝ) < (ϵ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hϵ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  rw [show ((iidDist T t).expect fun xs =>
        eventProb (sigma3LearnerDist t ρ1 ρ2 sampleDet disDet xs)
          (Finset.univ.filter fun out =>
            ∀ b : BitStr n,
              |T.expect (fun x => (Dis out b x).prob true) -
               (D out).expect (fun y => (Dis out b y).prob true)| ≤
              sdOpt D T + 1 / (2 * (ϵ : ℝ)))) =
      eventProb (iidDist (prodDist T (prodDist ρ1 (prodDist ρ2 ρ1))) t)
        (Finset.univ.filter fun ωs =>
          ∀ b : BitStr n,
            |T.expect (fun x => (Dis (sigma3PrefixDet (fun a c => FinDist.avg (trialDiscrepancy sampleDet disDet (a, c)) ωs)) b x).prob true) -
             (D (sigma3PrefixDet (fun a c => FinDist.avg (trialDiscrepancy sampleDet disDet (a, c)) ωs))).expect
               (fun y => (Dis (sigma3PrefixDet (fun a c => FinDist.avg (trialDiscrepancy sampleDet disDet (a, c)) ωs)) b y).prob true)| ≤
            sdOpt D T + 1 / (2 * (ϵ : ℝ))) from
    expect_iidDist_eventProb_map_eq_iidDist_prod T (prodDist ρ1 (prodDist ρ2 ρ1)) t
      (fun ωs => sigma3PrefixDet (fun a c => FinDist.avg (trialDiscrepancy sampleDet disDet (a, c)) ωs)) _]
  have hconc := claim5_15_uniform_concentration hn hϵ hδ T D Dis ρ1 ρ2 sampleDet disDet hSample hDis
  refine le_trans hconc (eventProb_filter_mono _ fun ωs hωs => ?_)
  set empDiff : BitStr n → BitStr n → ℝ := fun a c =>
    FinDist.avg (trialDiscrepancy sampleDet disDet (a, c)) ωs
  set trueDiff : BitStr n → BitStr n → ℝ := fun a c =>
    T.expect (fun x => (Dis a c x).prob true) - (D a).expect (fun y => (Dis a c y).prob true)
  have hbnd : ∀ a c, |empDiff a c| ≤ 1 := by
    intro a c
    unfold empDiff FinDist.avg
    have htabs : |(t : ℝ)| = (t : ℝ) := abs_of_pos (Nat.cast_pos.mpr ht_pos)
    rw [abs_div, htabs, div_le_one (Nat.cast_pos.mpr ht_pos)]
    calc
      |∑ i : Fin t, trialDiscrepancy sampleDet disDet (a, c) (ωs i)|
        ≤ ∑ i : Fin t, |trialDiscrepancy sampleDet disDet (a, c) (ωs i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin t, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
            abs_le.mpr (trialDiscrepancy_mem_Icc sampleDet disDet (a, c) (ωs i))
      _ = (t : ℝ) := by simp
  obtain ⟨aOpt, _, haOpt⟩ := Finset.exists_min_image (Finset.univ : Finset (BitStr n))
    (fun a => tvDist T (D a)) ⟨fun _ => false, Finset.mem_univ _⟩
  have hopt_eq : sdOpt D T = tvDist T (D aOpt) := by
    apply le_antisymm (sdOpt_le D T aOpt)
    exact Finset.le_inf' _ _ fun a _ => haOpt a (Finset.mem_univ a)
  have haOpt_true : ∀ c : BitStr n, |trueDiff aOpt c| ≤ sdOpt D T := by
    intro c
    rw [hopt_eq]
    exact abs_expect_sub_le_tvDist T (D aOpt) (fun x => (Dis aOpt c x).prob true)
      (fun x => (Dis aOpt c x).nonneg true)
      (fun x => by
        have hsum := (Dis aOpt c x).sum_one
        rw [Fintype.sum_bool] at hsum
        linarith [(Dis aOpt c x).nonneg false])
  have haOpt_emp :
      Finset.univ.sup' ⟨fun _ => false, Finset.mem_univ _⟩ (fun c : BitStr n => |empDiff aOpt c|) ≤
        sdOpt D T + 1 / (8 * (n : ℝ) * (ϵ : ℝ)) := by
    refine Finset.sup'_le _ _ fun c _ => ?_
    have ht' := haOpt_true c
    have htri : |empDiff aOpt c| ≤ |empDiff aOpt c - trueDiff aOpt c| + |trueDiff aOpt c| := by
      have hsub := abs_add_le (empDiff aOpt c - trueDiff aOpt c) (trueDiff aOpt c)
      simpa using hsub
    linarith [hωs aOpt c]
  have hdet := sigma3PrefixDet_spec empDiff hbnd aOpt
  intro b
  set out := sigma3PrefixDet empDiff
  have hdet_b := hdet b
  have hconc_b := hωs out b
  have htri : |trueDiff out b| ≤ |empDiff out b| + |empDiff out b - trueDiff out b| := by
    have hsub := abs_add_le (empDiff out b) (trueDiff out b - empDiff out b)
    rw [abs_sub_comm] at hsub
    simpa using hsub
  have hn_div : (n : ℝ) / (2 : ℝ) ^ n ≤ 1 / (4 * (ϵ : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have h14n : 1 / (4 * (n : ℝ) * (ϵ : ℝ)) ≤ 1 / (4 * (ϵ : ℝ)) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h8to4 : 1 / (8 * (n : ℝ) * (ϵ : ℝ)) + 1 / (8 * (n : ℝ) * (ϵ : ℝ)) =
      1 / (4 * (n : ℝ) * (ϵ : ℝ)) := by ring
  have h4to2 : 1 / (4 * (ϵ : ℝ)) + 1 / (4 * (ϵ : ℝ)) = 1 / (2 * (ϵ : ℝ)) := by ring
  linarith

/-- Core algebraic transfer from Claim 5.14 + Theorem 5.13 to Eq. (204) (Eqs. (205)–(215)):
if `Dis` satisfies the Theorem 5.13 bound on `(out, ℓ)` (whenever `SD(D out, D ℓ) ≥ 1 / ϵ`) and
`out` satisfies the Claim 5.14 discrepancy bound `≤ Opt_n + 1 / (2 ϵ)` for all `b`, then
`SD(D out, T) ≤ (3 + 1 / ϵ) · Opt_n + 1 / ϵ`. -/
theorem scheffe_discrepancy_to_agnostic_sd_bound {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (T : FinDist X) (D : BitStr n → FinDist X)
    (Dis : BitStr n → BitStr n → X → FinDist Bool)
    {ϵ : ℝ} (hϵ : 1 ≤ ϵ) (out : BitStr n)
    (hdis_thm513 : ∀ ℓ m : BitStr n, 1 / ϵ ≤ tvDist (D ℓ) (D m) →
      tvDist (D ℓ) (D m) ≤
        (1 + 1 / (4 * ϵ)) *
          ((D ℓ).expect (fun x => (Dis ℓ m x).prob true) -
           (D m).expect (fun x => (Dis ℓ m x).prob true)) +
        1 / (4 * ϵ))
    (hclaim514 : ∀ b : BitStr n,
      |T.expect (fun x => (Dis out b x).prob true) -
       (D out).expect (fun y => (Dis out b y).prob true)| ≤
      sdOpt D T + 1 / (2 * ϵ)) :
    tvDist (D out) T ≤ (3 + 1 / ϵ) * sdOpt D T + 1 / ϵ := by
  have hϵ_pos : 0 < ϵ := by linarith
  have hopt_nn : 0 ≤ sdOpt D T := sdOpt_nonneg D T
  obtain ⟨ℓ, _, hℓMin⟩ := Finset.exists_min_image (Finset.univ : Finset (BitStr n))
    (fun a => tvDist T (D a)) ⟨fun _ => false, Finset.mem_univ _⟩
  have hopt_eq : sdOpt D T = tvDist T (D ℓ) := by
    apply le_antisymm (sdOpt_le D T ℓ)
    exact Finset.le_inf' _ _ fun a _ => hℓMin a (Finset.mem_univ a)
  rw [tvDist_comm (D out) T]
  have htri := tvDist_triangle T (D ℓ) (D out)
  rw [tvDist_comm (D ℓ) (D out)] at htri
  by_cases hclose : tvDist (D out) (D ℓ) < 1 / ϵ
  · have hinv_pos : 0 < 1 / ϵ := by positivity
    nlinarith
  · have hfar : 1 / ϵ ≤ tvDist (D out) (D ℓ) := le_of_not_gt hclose
    have h513 := hdis_thm513 out ℓ hfar
    have hsplit :
        (D out).expect (fun x => (Dis out ℓ x).prob true) -
        (D ℓ).expect (fun x => (Dis out ℓ x).prob true) =
        ((D out).expect (fun x => (Dis out ℓ x).prob true) -
         T.expect (fun x => (Dis out ℓ x).prob true)) +
        (T.expect (fun x => (Dis out ℓ x).prob true) -
         (D ℓ).expect (fun x => (Dis out ℓ x).prob true)) := by ring
    have hpart1 :
        (D out).expect (fun x => (Dis out ℓ x).prob true) -
        T.expect (fun x => (Dis out ℓ x).prob true) ≤ sdOpt D T + 1 / (2 * ϵ) := by
      have h := hclaim514 ℓ
      rw [abs_sub_comm] at h
      exact le_trans (le_abs_self _) h
    have hpart2 :
        T.expect (fun x => (Dis out ℓ x).prob true) -
        (D ℓ).expect (fun x => (Dis out ℓ x).prob true) ≤ sdOpt D T := by
      rw [hopt_eq]
      exact le_trans (le_abs_self _) (abs_expect_sub_le_tvDist T (D ℓ)
        (fun x => (Dis out ℓ x).prob true)
        (fun x => (Dis out ℓ x).nonneg true)
        (fun x => by
          have hsum := (Dis out ℓ x).sum_one
          rw [Fintype.sum_bool] at hsum
          linarith [(Dis out ℓ x).nonneg false]))
    have hcomb :
        tvDist T (D out) ≤
          sdOpt D T + 1 / (4 * ϵ) + (1 + 1 / (4 * ϵ)) * (sdOpt D T + 1 / (2 * ϵ) + sdOpt D T) := by
      have hsum_le :
          (D out).expect (fun x => (Dis out ℓ x).prob true) -
          (D ℓ).expect (fun x => (Dis out ℓ x).prob true) ≤
            sdOpt D T + 1 / (2 * ϵ) + sdOpt D T := by
        linarith [hsplit, hpart1, hpart2]
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ 1 + 1 / (4 * ϵ) by positivity)
      linarith
    have hcoeff_opt : 1 + (1 + 1 / (4 * ϵ)) * 2 ≤ 3 + 1 / ϵ := by
      have hdiff : (3 + 1 / ϵ) - (1 + (1 + 1 / (4 * ϵ)) * 2) = 1 / (2 * ϵ) := by
        field_simp [ne_of_gt hϵ_pos]; ring
      have hpos : 0 ≤ 1 / (2 * ϵ) := by positivity
      linarith
    have hconst : 1 / (4 * ϵ) + (1 + 1 / (4 * ϵ)) * (1 / (2 * ϵ)) ≤ 1 / ϵ := by
      have hdiff : 1 / ϵ - (1 / (4 * ϵ) + (1 + 1 / (4 * ϵ)) * (1 / (2 * ϵ))) =
          (2 * ϵ - 1) / (8 * ϵ ^ 2) := by
        field_simp [ne_of_gt hϵ_pos]; ring
      have hpos : 0 ≤ (2 * ϵ - 1) / (8 * ϵ ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    have hrew :
        sdOpt D T + 1 / (4 * ϵ) + (1 + 1 / (4 * ϵ)) * (sdOpt D T + 1 / (2 * ϵ) + sdOpt D T) =
          (1 + (1 + 1 / (4 * ϵ)) * 2) * sdOpt D T +
          (1 / (4 * ϵ) + (1 + 1 / (4 * ϵ)) * (1 / (2 * ϵ))) := by ring
    nlinarith

/-- Deterministic-tape realization of a keyed sampler `S` (modeling a PPT sampler `D(1ⁿ, z; r)`
or an exact `B^{PP}(1ⁿ, z; r)` sampler with `SD(D, B^{PP}) = 0` from Theorem A.2). -/
structure SampleRealization (S : KeyedSampler) where
  Rand : ℕ → Type
  [fintypeRand : ∀ n, Fintype (Rand n)]
  [decEqRand : ∀ n, DecidableEq (Rand n)]
  randDist : ∀ n, FinDist (Rand n)
  eval : ∀ n, BitStr n → Rand n → BitStr (S.outLen n)
  exact : EventuallyAtTop (fun n => ∀ a : BitStr n, tvDist (mapDist (eval n a) (randDist n)) (S.D n a) = 0)

attribute [instance] SampleRealization.fintypeRand SampleRealization.decEqRand

/-- Deterministic-tape realization of an approximate Scheffé distinguisher family
`Dis_ϵ(1ⁿ, ℓ, m, x; r₁)` satisfying Theorem 5.13 for all sufficiently large `n`. -/
structure ApproxScheffeRealization (S : KeyedSampler) (ϵ : PosPoly) where
  Rand : ℕ → Type
  [fintypeRand : ∀ n, Fintype (Rand n)]
  [decEqRand : ∀ n, DecidableEq (Rand n)]
  randDist : ∀ n, FinDist (Rand n)
  dis : ∀ n, BitStr n → BitStr n → BitStr (S.outLen n) → Rand n → Bool
  thm513 : EventuallyAtTop (fun n =>
    ∀ (ℓ m : BitStr n), 1 / (ϵ n : ℝ) ≤ tvDist (S.D n ℓ) (S.D n m) →
      tvDist (S.D n ℓ) (S.D n m) ≤
        (1 + 1 / (4 * (ϵ n : ℝ))) *
          ((S.D n ℓ).expect (fun x => (mapDist (dis n ℓ m x) (randDist n)).prob true) -
           (S.D n m).expect (fun x => (mapDist (dis n ℓ m x) (randDist n)).prob true)) +
        1 / (4 * (ϵ n : ℝ)))

attribute [instance] ApproxScheffeRealization.fintypeRand ApproxScheffeRealization.decEqRand

/-- Convert a family of Stockmeyer multiplicative estimators `est` (Theorem 2.3) into an
`ApproxScheffeRealization` via Theorem 5.13 (`theorem5_13_approx_scheffe_distinguisher`). -/
noncomputable def multEstimator_to_approxScheffe (S : KeyedSampler) (ϵ : PosPoly)
    (est : ∀ n, MultEstimator (S.D n) (1 / (500 * (ϵ n : ℝ)))) :
    ApproxScheffeRealization S ϵ where
  Rand n := (est n).Rand × (est n).Rand
  randDist n := prodDist (est n).randDist (est n).randDist
  dis n ℓ m x rr := estDisDet (est n) ℓ m x rr
  thm513 := ⟨0, fun n _ ℓ m _ =>
    theorem5_13_approx_scheffe_distinguisher (Nat.one_le_cast.mpr (ϵ.pos n)) (est n) ℓ m⟩

/-- Exact deterministic `PP`-oracle Scheffé distinguisher `Dis^{PP}` (Theorem A.1, Eqs. (285)–(286)). -/
structure ExactPPDistinguisher (S : KeyedSampler) where
  dis : ∀ n, BitStr n → BitStr n → BitStr (S.outLen n) → Bool
  exact : EventuallyAtTop (fun n =>
    ∀ ℓ m : BitStr n,
      tvDist (S.D n ℓ) (S.D n m) =
        (S.D n ℓ).expect (fun x => if dis n ℓ m x then (1 : ℝ) else 0) -
        (S.D n m).expect (fun x => if dis n ℓ m x then (1 : ℝ) else 0))

/-- Convert an exact deterministic `PP`-oracle Scheffé distinguisher (Theorem A.1) into an
`ApproxScheffeRealization` for any `ϵ : PosPoly` (using trivial tape `Unit`). -/
noncomputable def exactPPDis_to_approxScheffe (S : KeyedSampler) (ϵ : PosPoly)
    (Dpp : ExactPPDistinguisher S) : ApproxScheffeRealization S ϵ where
  Rand _ := Unit
  randDist _ := pointDist ()
  dis n ℓ m x _ := Dpp.dis n ℓ m x
  thm513 := by
    rcases Dpp.exact with ⟨N, hN⟩
    refine ⟨N, fun n hn ℓ m _ => ?_⟩
    have hprob : ∀ x : BitStr (S.outLen n),
        (mapDist (fun _ : Unit => Dpp.dis n ℓ m x) (pointDist ())).prob true =
          if Dpp.dis n ℓ m x then (1 : ℝ) else 0 := by
      intro x
      rw [prob_mapDist]
      simp [pointDist]
    simp_rw [hprob]
    rw [← hN n hn ℓ m]
    have htv_nn : 0 ≤ tvDist (S.D n ℓ) (S.D n m) := tvDist_nonneg _ _
    have hϵ_pos : (0 : ℝ) < (ϵ n : ℝ) := ϵ.cast_pos n
    nlinarith [show 0 < 1 / (4 * (ϵ n : ℝ)) by positivity]

/-- Unified agnostic SD learner constructed from `(SR : SampleRealization S)` and
`(DR : ApproxScheffeRealization S ϵ)` at sample count `thm5_3_samplePoly ϵ δ`. -/
noncomputable def sigma3AgnosticLearner (S : KeyedSampler) (ϵ δ : PosPoly)
    (SR : SampleRealization S) (DR : ApproxScheffeRealization S ϵ)
    (n : ℕ) (xs : Fin (thm5_3_samplePoly ϵ δ n) → BitStr (S.outLen n)) : FinDist (BitStr n) :=
  sigma3LearnerDist (thm5_3_samplePoly ϵ δ n) (DR.randDist n) (SR.randDist n)
    (SR.eval n) (DR.dis n) xs

/-- Unified master correctness theorem behind Theorems 5.3 and 5.4:
for every keyed sampler `S`, polynomials `ϵ, δ`, tape realization `SR`, approximate Scheffé
distinguisher realization `DR`, and EVERY target distribution sequence `T`, `sigma3AgnosticLearner`
achieves `(3 + 1/ϵ) · Opt_n + 1/ϵ` with probability at least `1 - 1/δ` for all sufficiently large `n`. -/
theorem sigma3AgnosticLearner_correct (S : KeyedSampler) (ϵ δ : PosPoly)
    (SR : SampleRealization S) (DR : ApproxScheffeRealization S ϵ)
    (T : ∀ n, FinDist (BitStr (S.outLen n))) :
    EventuallyAtTop (fun n =>
      1 - 1 / (δ n : ℝ) ≤
        agnosticSDSuccess S (thm5_3_samplePoly ϵ δ) ϵ (sigma3AgnosticLearner S ϵ δ SR DR) T n) := by
  classical
  have hpow_ev : EventuallyAtTop (fun n =>
      ((PosPoly.scale 4 (by norm_num) (PosPoly.mul PosPoly.idMaxOne ϵ) n : ℕ) : ℝ) ≤ (2 : ℝ) ^ n) :=
    exists_posPoly_le_two_pow _
  have hge1 : EventuallyAtTop (fun n => 1 ≤ n) := ⟨1, fun _ hn => hn⟩
  have hev := eventuallyAtTop_and SR.exact
    (eventuallyAtTop_and DR.thm513 (eventuallyAtTop_and hpow_ev hge1))
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hSR_n, hDR_n, hpow_n, hn1⟩ := hN n hn
  have hmax : max 1 n = n := max_eq_right hn1
  have ht_eq : thm5_3_samplePoly ϵ δ n = 256 * n ^ 2 * (ϵ n) ^ 2 * (n + 1 + δ n) := by
    simp [thm5_3_samplePoly, PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.pow,
      PosPoly.idMaxOne, PosPoly.add, PosPoly.idSucc, hmax, mul_assoc]
  have hSample_n : ∀ a : BitStr n, mapDist (SR.eval n a) (SR.randDist n) = S.D n a :=
    fun a => finDist_eq_of_tvDist_eq_zero (hSR_n a)
  have hpow_real : (4 : ℝ) * (n : ℝ) * (ϵ n : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa [PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.idMaxOne, hmax, Nat.cast_mul,
      mul_assoc] using hpow_n
  set Dis_n : BitStr n → BitStr n → BitStr (S.outLen n) → FinDist Bool :=
    fun a b x => mapDist (DR.dis n a b x) (DR.randDist n)
  have hclaim :
      1 - 1 / (δ n : ℝ) ≤
        (iidDist (T n) (thm5_3_samplePoly ϵ δ n)).expect fun xs =>
          eventProb (sigma3AgnosticLearner S ϵ δ SR DR n xs)
            (Finset.univ.filter fun out =>
              ∀ b : BitStr n,
                |(T n).expect (fun x => (Dis_n out b x).prob true) -
                 (S.D n out).expect (fun y => (Dis_n out b y).prob true)| ≤
                sdOpt (S.D n) (T n) + 1 / (2 * (ϵ n : ℝ))) := by
    have hcast : ∀ (k : ℕ), k = 256 * n ^ 2 * (ϵ n) ^ 2 * (n + 1 + δ n) →
        1 - 1 / (δ n : ℝ) ≤
          (iidDist (T n) k).expect fun xs =>
            eventProb (sigma3LearnerDist k (DR.randDist n) (SR.randDist n) (SR.eval n) (DR.dis n) xs)
              (Finset.univ.filter fun out =>
                ∀ b : BitStr n,
                  |(T n).expect (fun x => (Dis_n out b x).prob true) -
                   (S.D n out).expect (fun y => (Dis_n out b y).prob true)| ≤
                  sdOpt (S.D n) (T n) + 1 / (2 * (ϵ n : ℝ))) := by
      rintro _ rfl
      exact claim5_14_prefix_learner_discrepancy hn1 (ϵ.pos n) (δ.pos n) hpow_real
        (T n) (S.D n) Dis_n (DR.randDist n) (SR.randDist n) (SR.eval n) (DR.dis n)
        hSample_n (fun _ _ _ => rfl)
    exact hcast (thm5_3_samplePoly ϵ δ n) ht_eq
  refine le_trans hclaim ?_
  unfold agnosticSDSuccess expect
  refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ((iidDist (T n) _).nonneg xs)
  refine eventProb_filter_mono _ fun out hout => ?_
  exact scheffe_discrepancy_to_agnostic_sd_bound (T n) (S.D n) Dis_n
    (Nat.one_le_cast.mpr (ϵ.pos n)) out hDR_n hout

/-- **Theorem 5.3 (Section 5.1 & 5.3)**: given any PPT keyed sampler `S` (witnessed by its
deterministic-tape realization `SR`) and Stockmeyer multiplicative estimator `est` (Theorem 2.3),
the explicit `PPT^{Σ^P_3}` prefix learner `sigma3AgnosticLearner` achieves agnostic classical
distribution learning with respect to statistical distance (Definition 5.1) for all polynomials
`ϵ, δ` and all targets `T`. -/
theorem theorem5_3_sigma3_agnostic_classical_dl (S : KeyedSampler) (ϵ δ : PosPoly)
    (SR : SampleRealization S)
    (est : ∀ n, MultEstimator (S.D n) (1 / (500 * (ϵ n : ℝ))))
    (T : ∀ n, FinDist (BitStr (S.outLen n))) :
    EventuallyAtTop (fun n =>
      1 - 1 / (δ n : ℝ) ≤
        agnosticSDSuccess S (thm5_3_samplePoly ϵ δ) ϵ
          (sigma3AgnosticLearner S ϵ δ SR (multEstimator_to_approxScheffe S ϵ est)) T n) :=
  sigma3AgnosticLearner_correct S ϵ δ SR (multEstimator_to_approxScheffe S ϵ est) T

/-- **Theorem 5.4 (Section 5.1 & Appendix A)**: given any QPT keyed sampler `S`, exact `B^{PP}`
sampler realization `SR` (Theorem A.2, `SD(D, B^{PP}) = 0`), and exact deterministic `Dis^{PP}`
distinguisher `Dpp` (Theorem A.1), the explicit `PPT^{Σ^{PP}_2}` binary-search prefix learner
`sigma3AgnosticLearner` achieves agnostic quantum distribution learning with respect to statistical
distance (Definition 5.1) for all polynomials `ϵ, δ` and all targets `T`. -/
theorem theorem5_4_sigma2PP_agnostic_quantum_dl (S : KeyedSampler) (ϵ δ : PosPoly)
    (SR : SampleRealization S)
    (Dpp : ExactPPDistinguisher S)
    (T : ∀ n, FinDist (BitStr (S.outLen n))) :
    EventuallyAtTop (fun n =>
      1 - 1 / (δ n : ℝ) ≤
        agnosticSDSuccess S (thm5_3_samplePoly ϵ δ) ϵ
          (sigma3AgnosticLearner S ϵ δ SR (exactPPDis_to_approxScheffe S ϵ Dpp)) T n) :=
  sigma3AgnosticLearner_correct S ϵ δ SR (exactPPDis_to_approxScheffe S ϵ Dpp) T

/-! ## Definition 5.1 and Corollaries 5.5 & 5.6 -/

/-- **Definition 5.1**: `LearnerClass` achieves agnostic distribution learning with respect to
statistical distance for all samplers in `SamplerClass`. -/
def AgnosticSDLearnable
    (SamplerClass : KeyedSampler → Prop)
    (LearnerClass : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)) : Prop :=
  ∀ (ϵ δ : PosPoly) (S : KeyedSampler), SamplerClass S →
    ∃ (t : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
      LearnerClass S t A ∧
      ∀ T : ∀ n, FinDist (BitStr (S.outLen n)),
        EventuallyAtTop (fun n => 1 - 1 / (δ n : ℝ) ≤ agnosticSDSuccess S t ϵ A T n)

/-- Oracle-simulation transfer lemma: if `OracleLearnerClass` achieves agnostic SD learning for
`SamplerClass` and every oracle learner can be simulated by `TargetLearnerClass` within TV error
`1 / (2 η(n))` for any polynomial `η`, then `TargetLearnerClass` also achieves agnostic SD learning. -/
theorem agnosticSDLearnable_of_oracle_sim
    {SamplerClass : KeyedSampler → Prop}
    {OracleLearnerClass TargetLearnerClass : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)}
    (hlearn : AgnosticSDLearnable SamplerClass OracleLearnerClass)
    (hsim : ∀ (S : KeyedSampler) (t η : PosPoly)
      (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
      OracleLearnerClass S t A →
      ∃ B, TargetLearnerClass S t B ∧
        EventuallyAtTop (fun n => ∀ xs, tvDist (A n xs) (B n xs) ≤ 1 / (2 * (η n : ℝ)))) :
    AgnosticSDLearnable SamplerClass TargetLearnerClass := by
  intro ϵ δ S hS
  obtain ⟨t, A, hA_cls, hA_ok⟩ := hlearn ϵ (PosPoly.scale 2 (by norm_num) δ) S hS
  obtain ⟨B, hB_cls, hAB_ev⟩ := hsim S t δ A hA_cls
  refine ⟨t, B, hB_cls, fun T => ?_⟩
  have hev := eventuallyAtTop_and (hA_ok T) hAB_ev
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hA_n, htv_n⟩ := hN n hn
  have h2δ : 1 - 1 / (((PosPoly.scale 2 (by norm_num) δ) n : ℕ) : ℝ) =
      1 - 1 / (2 * (δ n : ℝ)) := by
    simp [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
  rw [h2δ] at hA_n
  have hdiff :
      agnosticSDSuccess S t ϵ A T n - agnosticSDSuccess S t ϵ B T n ≤ 1 / (2 * (δ n : ℝ)) := by
    classical
    set E : Finset (BitStr n) :=
      Finset.univ.filter fun h =>
        tvDist (S.D n h) (T n) ≤ (3 + 1 / (ϵ n : ℝ)) * sdOpt (S.D n) (T n) + 1 / (ϵ n : ℝ)
    unfold agnosticSDSuccess expect
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ xs : Fin (t n) → BitStr (S.outLen n),
          ((iidDist (T n) (t n)).prob xs * eventProb (A n xs) E -
           (iidDist (T n) (t n)).prob xs * eventProb (B n xs) E)
        ≤ ∑ xs : Fin (t n) → BitStr (S.outLen n),
            (iidDist (T n) (t n)).prob xs * (1 / (2 * (δ n : ℝ))) := by
            refine Finset.sum_le_sum fun xs _ => ?_
            have hsub :
                (iidDist (T n) (t n)).prob xs * eventProb (A n xs) E -
                (iidDist (T n) (t n)).prob xs * eventProb (B n xs) E =
                (iidDist (T n) (t n)).prob xs * (eventProb (A n xs) E - eventProb (B n xs) E) := by ring
            rw [hsub]
            refine mul_le_mul_of_nonneg_left ?_ ((iidDist _ _).nonneg xs)
            have habs := abs_eventProb_sub_le_tvDist (A n xs) (B n xs) E
            exact le_trans (le_abs_self _) (le_trans habs (htv_n xs))
      _ = 1 / (2 * (δ n : ℝ)) := by
            rw [← Finset.sum_mul, (iidDist (T n) (t n)).sum_one, one_mul]
  have hhalf : 1 / (2 * (δ n : ℝ)) + 1 / (2 * (δ n : ℝ)) = 1 / (δ n : ℝ) := by ring
  linarith

/-- **Corollary 5.5**: assuming `NP ⊆ BPP` (which implies `Σ^P_3 ⊆ BPP`, hence every `PPT^{Σ^P_3}`
learner is simulable by a `PPT` learner within `1 / (2 η)` TV error), Theorem 5.3 yields a `PPT`
agnostic classical distribution learner with respect to statistical distance. -/
theorem corollary5_5_np_sub_bpp
    {IsPPTSampler : KeyedSampler → Prop}
    {IsPPTSigma3Learner IsPPTLearner : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)}
    (hthm5_3 : AgnosticSDLearnable IsPPTSampler IsPPTSigma3Learner)
    (hNP_sub_BPP_sim : ∀ (S : KeyedSampler) (t η : PosPoly)
      (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
      IsPPTSigma3Learner S t A →
      ∃ B, IsPPTLearner S t B ∧
        EventuallyAtTop (fun n => ∀ xs, tvDist (A n xs) (B n xs) ≤ 1 / (2 * (η n : ℝ)))) :
    AgnosticSDLearnable IsPPTSampler IsPPTLearner :=
  agnosticSDLearnable_of_oracle_sim hthm5_3 hNP_sub_BPP_sim

/-- **Corollary 5.6**: assuming `PP ⊆ BQP` (which implies `Σ^{PP}_2 ⊆ BQP`, hence every
`PPT^{Σ^{PP}_2}` learner is simulable by a `QPT` learner within `1 / (2 η)` TV error), Theorem 5.4
yields a `QPT` agnostic quantum distribution learner with respect to statistical distance. -/
theorem corollary5_6_pp_sub_bqp
    {IsQPTSampler : KeyedSampler → Prop}
    {IsPPTSigma2PPLearner IsQPTLearner : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)}
    (hthm5_4 : AgnosticSDLearnable IsQPTSampler IsPPTSigma2PPLearner)
    (hPP_sub_BQP_sim : ∀ (S : KeyedSampler) (t η : PosPoly)
      (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
      IsPPTSigma2PPLearner S t A →
      ∃ B, IsQPTLearner S t B ∧
        EventuallyAtTop (fun n => ∀ xs, tvDist (A n xs) (B n xs) ≤ 1 / (2 * (η n : ℝ)))) :
    AgnosticSDLearnable IsQPTSampler IsQPTLearner :=
  agnosticSDLearnable_of_oracle_sim hthm5_4 hPP_sub_BQP_sim

/-! ## Section 5.2 & Appendix B: Quantum advantage, black-box PP-hardness, and Theorem 5.9 -/

/-- **Assumption 5.7 (Eq. (184))**: hardness of agnostic distribution learning with respect to
statistical distance for keyed sampler `S` against `LearnerClass`. -/
def KeyedSampler.AgnosticSDHard (S : KeyedSampler)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly) : Prop :=
  ∀ (t : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
    LearnerClass t A →
      ∃ T : ∀ n, FinDist (BitStr (S.outLen n)),
        InfinitelyOften (fun n => agnosticSDSuccess S t ϵ A T n ≤ 1 - 1 / (δ n : ℝ))

/-- Existence of a hard QPT sampler witnessing Assumption 5.7 against `LearnerClass`. -/
def ExistsAgnosticSDHard
    (IsQPTSampler : KeyedSampler → Prop)
    (LearnerClass : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)) : Prop :=
  ∃ (S : KeyedSampler) (ϵ δ : PosPoly), IsQPTSampler S ∧ S.AgnosticSDHard (LearnerClass S) ϵ δ

/-- `SampBQP = SampBPP` (Eq. (186)): every QPT keyed sampler `S` can be simulated to arbitrary
inverse-polynomial TV accuracy `1 / η(n)` by a PPT keyed sampler `⟨S.outLen, DC⟩` on the same
output space. -/
def SampBQPEqSampBPP (IsQPTSampler IsPPTSampler : KeyedSampler → Prop) : Prop :=
  ∀ (S : KeyedSampler) (η : PosPoly), IsQPTSampler S →
    ∃ DC : ∀ n, BitStr n → FinDist (BitStr (S.outLen n)),
      IsPPTSampler ⟨S.outLen, DC⟩ ∧
      ∀ n (z : BitStr n), tvDist (S.D n z) (DC n z) ≤ 1 / (η n : ℝ)

/-- **Theorem 5.11 (Eqs. (186)–(191))**:
Assumption 5.7 (existence of a QPT sampler hard for `PPT^{Σ^P_3}` agnostic SD learning) implies
`SampBQP ≠ SampBPP`, using Theorem 5.3 (`AgnosticSDLearnable IsPPTSampler IsPPTSigma3Learner`). -/
theorem theorem5_11_assumption5_7_implies_samp_sep
    {IsQPTSampler IsPPTSampler : KeyedSampler → Prop}
    {IsPPTSigma3Learner : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)}
    (hthm5_3 : AgnosticSDLearnable IsPPTSampler IsPPTSigma3Learner)
    (hcongr : ∀ {p : PosPoly} {D₁ D₂ : ∀ n, BitStr n → FinDist (BitStr (p n))} (t : PosPoly)
      (A : ∀ n, (Fin (t n) → BitStr (p n)) → FinDist (BitStr n)),
      IsPPTSigma3Learner ⟨p, D₁⟩ t A → IsPPTSigma3Learner ⟨p, D₂⟩ t A)
    (hA57 : ExistsAgnosticSDHard IsQPTSampler IsPPTSigma3Learner) :
    ¬ SampBQPEqSampBPP IsQPTSampler IsPPTSampler := by
  intro hsamp
  rcases hA57 with ⟨S, ϵ, δ, hSQPT, hShard⟩
  set ϵ100 : PosPoly := PosPoly.scale 100 (by norm_num) ϵ
  set δ2 : PosPoly := PosPoly.scale 2 (by norm_num) δ
  obtain ⟨DC, hCPPT, hsim⟩ := hsamp S ϵ100 hSQPT
  rcases S with ⟨pC, DS⟩
  obtain ⟨t, A, hA_cls, hA_ok⟩ := hthm5_3 ϵ100 δ2 ⟨pC, DC⟩ hCPPT
  have hA_on_S : IsPPTSigma3Learner ⟨pC, DS⟩ t A := hcongr t A hA_cls
  obtain ⟨T, hT_io⟩ := hShard t A hA_on_S
  have hT_ev := hA_ok T
  have hio := infinitelyOften_and_eventuallyAtTop hT_io hT_ev
  obtain ⟨n, _, hfail, hsuc⟩ := hio 0
  -- Show `agnosticSDSuccess ⟨pC, DC⟩ t ϵ100 A T n ≤ agnosticSDSuccess ⟨pC, DS⟩ t ϵ A T n` (Eqs. (188)–(191))
  have htransfer :
      agnosticSDSuccess ⟨pC, DC⟩ t ϵ100 A T n ≤ agnosticSDSuccess ⟨pC, DS⟩ t ϵ A T n := by
    unfold agnosticSDSuccess expect
    refine Finset.sum_le_sum fun xs _ => mul_le_mul_of_nonneg_left ?_ ((iidDist (T n) (t n)).nonneg xs)
    refine eventProb_filter_mono (A n xs) fun h hh => ?_
    have hϵ_pos : (0 : ℝ) < (ϵ n : ℝ) := ϵ.cast_pos n
    have hϵ1 : (1 : ℝ) ≤ (ϵ n : ℝ) := Nat.one_le_cast.mpr (ϵ.pos n)
    have h100 : (ϵ100 n : ℝ) = 100 * (ϵ n : ℝ) := by
      simp [ϵ100, PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
    rw [h100] at hh
    have hsim_z : ∀ z : BitStr n, tvDist (DS n z) (DC n z) ≤ 1 / (100 * (ϵ n : ℝ)) := by
      intro z
      have h := hsim n z
      simpa [h100] using h
    -- `Opt*_n ≤ Opt_n + 1 / (100 ϵ(n))`
    have hopt_le : sdOpt (DC n) (T n) ≤ sdOpt (DS n) (T n) + 1 / (100 * (ϵ n : ℝ)) := by
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_min_image (Finset.univ : Finset (BitStr n))
        (fun a => tvDist (T n) (DS n a)) ⟨fun _ => false, Finset.mem_univ _⟩
      have hopt_eq : sdOpt (DS n) (T n) = tvDist (T n) (DS n a₀) := by
        apply le_antisymm (sdOpt_le (DS n) (T n) a₀)
        exact Finset.le_inf' _ _ fun a _ => ha₀ a (Finset.mem_univ a)
      have htri := tvDist_triangle (T n) (DS n a₀) (DC n a₀)
      have hle := sdOpt_le (DC n) (T n) a₀
      linarith [hsim_z a₀]
    have htri_h := tvDist_triangle (DS n h) (DC n h) (T n)
    have hopt_nn : 0 ≤ sdOpt (DS n) (T n) := sdOpt_nonneg (DS n) (T n)
    have hmul_opt :
        (3 + 1 / (100 * (ϵ n : ℝ))) * sdOpt (DC n) (T n) ≤
          (3 + 1 / (100 * (ϵ n : ℝ))) * (sdOpt (DS n) (T n) + 1 / (100 * (ϵ n : ℝ))) :=
      mul_le_mul_of_nonneg_left hopt_le (by positivity)
    have hbound_coeff : 3 + 1 / (100 * (ϵ n : ℝ)) ≤ 3 + 1 / (ϵ n : ℝ) := by
      have h1 : 1 / (100 * (ϵ n : ℝ)) ≤ 1 / (ϵ n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hϵ_pos]; linarith
      linarith
    have hbound_const :
        (3 + 1 / (100 * (ϵ n : ℝ))) * (1 / (100 * (ϵ n : ℝ))) + 1 / (100 * (ϵ n : ℝ)) +
          1 / (100 * (ϵ n : ℝ)) ≤ 1 / (ϵ n : ℝ) := by
      have hident :
          1 / (ϵ n : ℝ) -
            ((3 + 1 / (100 * (ϵ n : ℝ))) * (1 / (100 * (ϵ n : ℝ))) + 1 / (100 * (ϵ n : ℝ)) +
              1 / (100 * (ϵ n : ℝ))) =
          (9500 * (ϵ n : ℝ) - 1) / (10000 * (ϵ n : ℝ) ^ 2) := by
        field_simp [ne_of_gt hϵ_pos]; ring
      have hpos : 0 ≤ (9500 * (ϵ n : ℝ) - 1) / (10000 * (ϵ n : ℝ) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hsim_h := hsim_z h
    nlinarith
  have h2δ_eq : 1 - 1 / ((δ2 n : ℕ) : ℝ) = 1 - 1 / (2 * (δ n : ℝ)) := by
    simp [δ2, PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
  rw [h2δ_eq] at hsuc
  have hδ_pos : (0 : ℝ) < (δ n : ℝ) := δ.cast_pos n
  have hstrict : 1 - 1 / (δ n : ℝ) < 1 - 1 / (2 * (δ n : ℝ)) := by
    have : 1 / (2 * (δ n : ℝ)) < 1 / (δ n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hδ_pos]; linarith
    linarith
  linarith

/-- **Assumption 5.8 (Eq. (185))**: agnostic quantum distribution learning with respect to
statistical distance is `PP`-hard under a PPT black-box reduction: there exist `S, ϵ, δ` such that
every oracle `O = (t, A)` achieving Eq. (185) for all sufficiently large `n` and all `T` places
`PP ⊆ BPP^O`. -/
def BlackBoxPPHardSD
    (IsQPTSampler : KeyedSampler → Prop)
    (InPP : BitLang → Prop)
    (InBPPO : ∀ (S : KeyedSampler) (t : PosPoly),
      (∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → BitLang → Prop) : Prop :=
  ∃ (S : KeyedSampler) (ϵ δ : PosPoly), IsQPTSampler S ∧
    ∀ (t : PosPoly) (O : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
      (∀ T : ∀ n, FinDist (BitStr (S.outLen n)),
        EventuallyAtTop (fun n => 1 - 1 / (δ n : ℝ) ≤ agnosticSDSuccess S t ϵ O T n)) →
      ∀ L : BitLang, InPP L → InBPPO S t O L

/-- **Theorem 5.12 (Eqs. (192)–(193))**:
if agnostic QDL w.r.t. statistical distance is `PP`-hard in a PPT black-box reduction
(Assumption 5.8), then `PP ⊈ BPP^{Σ^P_3}` implies `SampBQP ≠ SampBPP`. -/
theorem theorem5_12_pp_blackbox_implies_samp_sep
    {IsQPTSampler IsPPTSampler : KeyedSampler → Prop}
    {IsPPTSigma3Learner : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)}
    {InPP InBPPSigma3 : BitLang → Prop}
    {InBPPO : ∀ (S : KeyedSampler) (t : PosPoly),
      (∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → BitLang → Prop}
    (hthm5_3 : AgnosticSDLearnable IsPPTSampler IsPPTSigma3Learner)
    (hcongr : ∀ {p : PosPoly} {D₁ D₂ : ∀ n, BitStr n → FinDist (BitStr (p n))} (t : PosPoly)
      (A : ∀ n, (Fin (t n) → BitStr (p n)) → FinDist (BitStr n)),
      IsPPTSigma3Learner ⟨p, D₁⟩ t A → IsPPTSigma3Learner ⟨p, D₂⟩ t A)
    (hsim_oracle : ∀ S t A L, IsPPTSigma3Learner S t A → InBPPO S t A L → InBPPSigma3 L)
    (hA58 : BlackBoxPPHardSD IsQPTSampler InPP InBPPO)
    (hPP_not_sub : ∃ L, InPP L ∧ ¬ InBPPSigma3 L) :
    ¬ SampBQPEqSampBPP IsQPTSampler IsPPTSampler := by
  -- First derive Assumption 5.7 from Assumption 5.8 + `PP ⊈ BPP^{Σ^P_3}`
  have hA57 : ExistsAgnosticSDHard IsQPTSampler IsPPTSigma3Learner := by
    rcases hA58 with ⟨S, ϵ, δ, hSQPT, hred⟩
    refine ⟨S, ϵ, δ, hSQPT, ?_⟩
    by_contra hnot
    unfold KeyedSampler.AgnosticSDHard at hnot
    push Not at hnot
    rcases hnot with ⟨t, A, hA_cls, hA_good⟩
    have hO_ok : ∀ T : ∀ n, FinDist (BitStr (S.outLen n)),
        EventuallyAtTop (fun n => 1 - 1 / (δ n : ℝ) ≤ agnosticSDSuccess S t ϵ A T n) := by
      intro T
      have hev := (not_infinitelyOften_iff _).mp (hA_good T)
      rcases hev with ⟨N, hN⟩
      exact ⟨N, fun n hn => le_of_lt (lt_of_not_ge (hN n hn))⟩
    obtain ⟨L, hLPP, hLnot⟩ := hPP_not_sub
    exact hLnot (hsim_oracle S t A L hA_cls (hred t A hO_ok L hLPP))
  exact theorem5_11_assumption5_7_implies_samp_sep hthm5_3 hcongr hA57

/-- **Definition B.1 (Eq. (298))**: average-case hardness of quantum probability estimation secure
against `QPT^{Σ^P_3}` algorithms. -/
def AvgHardQPE
    (IsQPTSampler1 : (∀ n, FinDist (BitStr n)) → Prop)
    (IsQPTSigma3Est : (∀ n, BitStr n → ℝ) → Prop) : Prop :=
  ∃ S : ∀ n, FinDist (BitStr n), IsQPTSampler1 S ∧
    ∀ (A : ∀ n, BitStr n → ℝ), IsQPTSigma3Est A → ∀ c : ℕ, 1 ≤ c →
      InfinitelyOften (fun n =>
        eventProb (S n)
          (Finset.univ.filter fun x =>
            |A n x - (S n).prob x| ≤ (S n).prob x / ((max 1 n : ℝ) ^ c)) ≤
          1 - 1 / ((max 1 n : ℝ) ^ c))

/-- **Appendix B bridge (line 3395–3396)**: average-case hardness of proper distribution learning
for `(S, D) : ProperDLInstance` directly implies agnostic SD hardness for the underlying keyed
sampler `⟨inst.outLen, inst.D⟩` against the same learner class (by setting `T(1ⁿ) := D(1ⁿ, z_n)`
for a key `z_n` whose conditional learning probability is at most the average over `S(1ⁿ)`, so
`Opt_n = 0`). -/
theorem avg_proper_qdl_hard_implies_agnostic_sd_hard (inst : ProperDLInstance)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (inst.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly)
    (hhard : inst.AvgHard LearnerClass ϵ δ) :
    (KeyedSampler.mk inst.outLen inst.D).AgnosticSDHard LearnerClass ϵ δ := by
  classical
  intro t A hA
  have hev := hhard t A hA
  -- For each `n`, pick a key `z_n` minimizing conditional proper-learning success
  let condSucc : ∀ n, BitStr n → ℝ := fun n z =>
    (iidDist (inst.D n z) (t n)).expect fun xs =>
      eventProb (A n xs)
        (Finset.univ.filter fun h => tvDist (inst.D n z) (inst.D n h) ≤ 1 / (ϵ n : ℝ))
  let zMin : ∀ n, BitStr n := fun n =>
    (Finset.exists_min_image (Finset.univ : Finset (BitStr n)) (condSucc n)
      ⟨fun _ => false, Finset.mem_univ _⟩).choose
  have hzMin_le : ∀ n, condSucc n (zMin n) ≤ inst.learnSuccess t ϵ A n := by
    intro n
    have hspec := (Finset.exists_min_image (Finset.univ : Finset (BitStr n)) (condSucc n)
      ⟨fun _ => false, Finset.mem_univ _⟩).choose_spec
    have havg : inst.learnSuccess t ϵ A n = (inst.S n).expect (condSucc n) := by
      unfold ProperDLInstance.learnSuccess condSucc expect jointDist
      simp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xs _ => by ring
    rw [havg]
    unfold expect
    calc
      condSucc n (zMin n)
        = ∑ z : BitStr n, (inst.S n).prob z * condSucc n (zMin n) := by
            rw [← Finset.sum_mul, (inst.S n).sum_one, one_mul]
      _ ≤ ∑ z : BitStr n, (inst.S n).prob z * condSucc n z :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (hspec.2 z (Finset.mem_univ z)) ((inst.S n).nonneg z)
  refine ⟨fun n => inst.D n (zMin n), eventuallyAtTop_implies_infinitelyOften ?_⟩
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hopt0 : sdOpt (inst.D n) (inst.D n (zMin n)) = 0 := by
    apply le_antisymm _ (sdOpt_nonneg _ _)
    have h := sdOpt_le (inst.D n) (inst.D n (zMin n)) (zMin n)
    rwa [tvDist_self] at h
  have heq : agnosticSDSuccess (KeyedSampler.mk inst.outLen inst.D) t ϵ A (fun n => inst.D n (zMin n)) n =
      condSucc n (zMin n) := by
    unfold agnosticSDSuccess condSucc expect
    dsimp only
    rw [hopt0, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun xs _ => ?_
    congr 2
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, tvDist_comm]
  dsimp only
  rw [heq]
  exact le_trans (hzMin_le n) (hN n hn)

/-- **Theorem 5.9 & Remark 5.10 (Appendix B)**:
combining the cited `[KT25, Thms. 5.1–5.2]` and `[CGG24, Thm. 29]` bridge (from the Quantum
Advantage Assumption and `PP ⊈ BQP^{Σ^P_3}` through Definition B.1 to a `NuQPRG` secure against
`QPT^{Σ^P_3}`) with our proved parametric `lemma3_5_nuQPRG_implies_proper_qdl` and
`avg_proper_qdl_hard_implies_agnostic_sd_hard` yields agnostic QDL hardness against `QPT^{Σ^P_3}`
(Remark 5.10) and hence Assumption 5.7 against `PPT^{Σ^P_3}`. -/
theorem theorem5_9_qaa_implies_assumption5_7
    {QAA PP_not_sub_BQPSigma3 : Prop}
    {IsQPTSampler1 : (∀ n, FinDist (BitStr n)) → Prop}
    {IsQPTSigma3Est : (∀ n, BitStr n → ℝ) → Prop}
    {IsQPTSampler : KeyedSampler → Prop}
    {IsQPTNuQPRG : NuQPRG → Prop}
    {IsQPTSigma3Dist : ∀ t : PosPoly, ((∀ n, (Fin (t n) → BitStr n) → FinDist Bool) → Prop)}
    {IsQPTSigma3Learner IsPPTSigma3Learner : ∀ (S : KeyedSampler) (t : PosPoly),
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)}
    (hKT25_5_1 : QAA → PP_not_sub_BQPSigma3 → AvgHardQPE IsQPTSampler1 IsQPTSigma3Est)
    (hKT25_CGG24 : AvgHardQPE IsQPTSampler1 IsQPTSigma3Est →
      ∃ G : NuQPRG, IsQPTNuQPRG G ∧ G.Secure IsQPTSigma3Dist)
    (hgen_to_qpt : ∀ G, IsQPTNuQPRG G →
      IsQPTSampler (KeyedSampler.mk (nuQPRG_instance G).outLen (nuQPRG_instance G).D))
    (hdist_closure : ∀ G t A,
      IsQPTSigma3Learner (KeyedSampler.mk (nuQPRG_instance G).outLen (nuQPRG_instance G).D) t A →
      IsQPTSigma3Dist t (distinguisherB A))
    (hPPT_sub_QPT : ∀ S t A, IsPPTSigma3Learner S t A → IsQPTSigma3Learner S t A)
    (hQAA : QAA) (hPP : PP_not_sub_BQPSigma3) :
    ExistsAgnosticSDHard IsQPTSampler IsQPTSigma3Learner ∧
    ExistsAgnosticSDHard IsQPTSampler IsPPTSigma3Learner := by
  obtain ⟨G, hGeff, hGsec⟩ := hKT25_CGG24 (hKT25_5_1 hQAA hPP)
  set inst := nuQPRG_instance G
  set KS : KeyedSampler := KeyedSampler.mk inst.outLen inst.D
  have hprop : inst.AvgHard (IsQPTSigma3Learner KS) PosPoly.idMaxOne (PosPoly.pow PosPoly.idMaxOne 100) :=
    lemma3_5_nuQPRG_implies_proper_qdl G (IsQPTSigma3Learner KS) IsQPTSigma3Dist
      (fun t A hA => hdist_closure G t A hA) hGsec
  have hQPT_hard : KS.AgnosticSDHard (IsQPTSigma3Learner KS)
      PosPoly.idMaxOne (PosPoly.pow PosPoly.idMaxOne 100) :=
    avg_proper_qdl_hard_implies_agnostic_sd_hard inst (IsQPTSigma3Learner KS)
      PosPoly.idMaxOne (PosPoly.pow PosPoly.idMaxOne 100) hprop
  have hKS_qpt : IsQPTSampler KS := hgen_to_qpt G hGeff
  refine ⟨⟨KS, PosPoly.idMaxOne, PosPoly.pow PosPoly.idMaxOne 100, hKS_qpt, hQPT_hard⟩,
    ⟨KS, PosPoly.idMaxOne, PosPoly.pow PosPoly.idMaxOne 100, hKS_qpt, ?_⟩⟩
  intro t A hA
  exact hQPT_hard t A (hPPT_sub_QPT KS t A hA)

end QatlibQuantumMachineLearning.Papers.QDistHard25
