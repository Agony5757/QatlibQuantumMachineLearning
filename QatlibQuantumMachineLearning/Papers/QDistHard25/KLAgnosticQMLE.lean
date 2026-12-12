module

public import QatlibQuantumMachineLearning.Papers.QDistHard25.ComplexityModels

/-!
# Section 4: Agnostic distribution learning with respect to KL divergence and worst-case QMLE

Formalizes Section 4 of Hiroka, Hsieh, and Morimae (arXiv:2507.01292v1):
- **Definitions 2.4, 4.1, 4.2, 4.10, 4.11 & Remark 4.3**: `PostBQP`, `BQP`, `ioBQP`, hardness of
  agnostic quantum/classical distribution learning with respect to base-2 KL divergence, and
  worst-case hardness of quantum/classical maximum likelihood estimation (both the infinitely-often
  convention of Theorem 4.4 and the all-sufficiently-large / `ioBQP` convention of Remark 4.3);
- **Lemma 4.5** (`postBQPToSampler`, `lemma4_5_qmle_decides_postBQP`,
  `lemma4_5_pp_ne_bqp_implies_qmle_hardness`, `remark4_3_pp_ne_iobqp_implies_ae_qmle_hardness`):
  explicit construction of `B*(1^{n+1}, x, c)` reducing `PostBQP` (= `PP`) to worst-case QMLE
  with exact ratio separation `3` vs `1/3` and decision probabilities `≥ 5/6` vs `≤ 1/6`;
- **Lemma 4.7** (`lemma4_7_smoothedSampler`, `lemma4_7_point_kl_to_mle_ratio`,
  `lemma4_7_qmle_to_kl_agnostic`): explicit uniform-mixture smoothing `D* = (1 - C_n) D + C_n U`
  guaranteeing strict positivity and reducing worst-case QMLE to KL-agnostic distribution learning;
- **Claim 4.9 & Lemma 4.8** (`lemma4_8_productSampler`, `claim4_9_uniform_log_likelihood_transfer`,
  `lemma4_8_kl_agnostic_to_qmle`): `t(n)`-fold product amplification with uniform Hoeffding
  concentration (Lemma 2.1) reducing KL-agnostic distribution learning to worst-case QMLE;
- **Theorem 4.4** (`theorem4_4_pp_ne_bqp_iff_kl_agnostic_iff_qmle`), **Remark 4.3**
  (`remark4_3_ioBQP_three_way_equiv`), and **Theorem 4.12** (`theorem4_12_classical_three_way_equiv`).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QDistHard25

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Keyed samplers, KL optimality, and worst-case QMLE / KL-agnostic hardness definitions -/

/-- A keyed distribution sampler `D(1ⁿ, z)` outputting `outLen(n)`-bit strings. -/
structure KeyedSampler where
  outLen : PosPoly
  D : ∀ n, BitStr n → FinDist (BitStr (outLen n))

/-- Strict positivity condition (1) of Definitions 4.1 and 4.10 (`Pr[x ← D(1ⁿ, z)] ≠ 0`). -/
def KeyedSampler.StrictlyPositive (S : KeyedSampler) : Prop :=
  ∀ n (z : BitStr n) (x : BitStr (S.outLen n)), 0 < (S.D n z).prob x

/-- Polynomial lower bound on nonzero output probabilities `Pr[x ← D(1ⁿ, z)] ≥ 2^{-m(n)}`
(Eq. (150) & Lemma 4.8). -/
def KeyedSampler.HasMinNonzeroBound (S : KeyedSampler) (m : PosPoly) : Prop :=
  (∀ n, S.outLen n ≤ m n) ∧
  ∀ n (z : BitStr n) (x : BitStr (S.outLen n)),
    0 < (S.D n z).prob x → (2 : ℝ) ^ (-(m n : ℝ)) ≤ (S.D n z).prob x

/-- Optimal base-2 KL divergence `Opt_n = min_{a ∈ {0,1}ⁿ} D_KL(T ‖ D(a))`. -/
noncomputable def klOpt {X : Type*} [Fintype X] {n : ℕ}
    (D : BitStr n → FinDist X) (T : FinDist X) : ℝ :=
  Finset.univ.inf' ⟨fun _ => false, Finset.mem_univ _⟩ (fun a : BitStr n => klDiv₂ T (D a))

theorem klOpt_le {X : Type*} [Fintype X] {n : ℕ}
    (D : BitStr n → FinDist X) (T : FinDist X) (a : BitStr n) :
    klOpt D T ≤ klDiv₂ T (D a) :=
  Finset.inf'_le (fun b => klDiv₂ T (D b)) (Finset.mem_univ a)

theorem le_klOpt_iff {X : Type*} [Fintype X] {n : ℕ}
    (D : BitStr n → FinDist X) (T : FinDist X) (r : ℝ) :
    r ≤ klOpt D T ↔ ∀ a : BitStr n, r ≤ klDiv₂ T (D a) := by
  unfold klOpt
  exact ⟨fun h a => le_trans h (Finset.inf'_le (fun b => klDiv₂ T (D b)) (Finset.mem_univ a)),
    fun h => Finset.le_inf' _ _ fun a _ => h a⟩

/-- Success probability of a `t`-sample KL-agnostic learner `A` against target `T` at accuracy
`1 / ϵ(n)` (Eq. (134)). -/
noncomputable def klAgnosticSuccess (S : KeyedSampler) (t ϵ : PosPoly)
    (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n))
    (T : ∀ n, FinDist (BitStr (S.outLen n))) (n : ℕ) : ℝ :=
  by
    classical
    exact (iidDist (T n) (t n)).expect fun xs =>
      eventProb (A n xs)
        (Finset.univ.filter fun h =>
          klDiv₂ (T n) (S.D n h) ≤ klOpt (S.D n) (T n) + 1 / (ϵ n : ℝ))

/-- Success probability of a worst-case QMLE solver `A` on input `x` with multiplicative tolerance
`2^{1 / ϵ(n)}` (Eq. (135), written multiplicatively as `∀ a, D(a)(x) ≤ 2^{1 / ϵ} · D(h)(x)`). -/
noncomputable def qmleSuccess (S : KeyedSampler) (ϵ : PosPoly)
    (A : ∀ n, BitStr (S.outLen n) → FinDist (BitStr n))
    (n : ℕ) (x : BitStr (S.outLen n)) : ℝ :=
  by
    classical
    exact eventProb (A n x)
      (Finset.univ.filter fun h =>
        ∀ a : BitStr n, (S.D n a).prob x ≤ (2 : ℝ) ^ (1 / (ϵ n : ℝ)) * (S.D n h).prob x)

/-- Worst-case QMLE solver success with general multiplicative factor `R` (used in Lemma 4.8 for
`R = 2^{t(n) / (2 ϵ(n))}` and in Lemma 4.5 for `R = 2`). -/
noncomputable def qmleSuccessFactor {X : Type*} [Fintype X] {n : ℕ}
    (D : BitStr n → FinDist X) (A : X → FinDist (BitStr n)) (R : ℝ) (x : X) : ℝ :=
  by
    classical
    exact eventProb (A x)
      (Finset.univ.filter fun h => ∀ a : BitStr n, (D a).prob x ≤ R * (D h).prob x)

/-- Definition 4.1 / 4.10 (infinitely-often convention): hardness of agnostic distribution learning
with respect to KL divergence for `S` against `LearnerClass`. -/
def KeyedSampler.KLAgnosticHard (S : KeyedSampler)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly) : Prop :=
  S.StrictlyPositive ∧
  ∀ (t : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
    LearnerClass t A →
      ∃ T : ∀ n, FinDist (BitStr (S.outLen n)),
        InfinitelyOften (fun n => klAgnosticSuccess S t ϵ A T n ≤ 1 - 1 / (δ n : ℝ))

/-- Remark 4.3 variant: all-sufficiently-large hardness of KL-agnostic distribution learning. -/
def KeyedSampler.KLAgnosticHardAE (S : KeyedSampler)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop))
    (ϵ δ : PosPoly) : Prop :=
  S.StrictlyPositive ∧
  ∀ (t : PosPoly) (A : ∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)),
    LearnerClass t A →
      ∃ T : ∀ n, FinDist (BitStr (S.outLen n)),
        EventuallyAtTop (fun n => klAgnosticSuccess S t ϵ A T n ≤ 1 - 1 / (δ n : ℝ))

/-- Definition 4.2 (infinitely-often convention): worst-case hardness of QMLE for `S` against
`SolverClass`. -/
def KeyedSampler.QMLEHard (S : KeyedSampler)
    (SolverClass : (∀ n, BitStr (S.outLen n) → FinDist (BitStr n)) → Prop)
    (ϵ δ : PosPoly) : Prop :=
  ∀ A, SolverClass A →
    InfinitelyOften (fun n =>
      ∃ x : BitStr (S.outLen n),
        (∃ a : BitStr n, 0 < (S.D n a).prob x) ∧
        qmleSuccess S ϵ A n x ≤ 1 - 1 / (δ n : ℝ))

/-- Remark 4.3 variant: all-sufficiently-large worst-case hardness of QMLE. -/
def KeyedSampler.QMLEHardAE (S : KeyedSampler)
    (SolverClass : (∀ n, BitStr (S.outLen n) → FinDist (BitStr n)) → Prop)
    (ϵ δ : PosPoly) : Prop :=
  ∀ A, SolverClass A →
    EventuallyAtTop (fun n =>
      ∃ x : BitStr (S.outLen n),
        (∃ a : BitStr n, 0 < (S.D n a).prob x) ∧
        qmleSuccess S ϵ A n x ≤ 1 - 1 / (δ n : ℝ))

/-! ## Lemma 4.5 & Remark 4.3: `PostBQP` (= `PP`) reduction to worst-case QMLE -/

/-- A language over bitstrings `{0, 1}*` stratified by input length `n`. -/
abbrev BitLang : Type := ∀ n : ℕ, BitStr n → Prop

/-- A `PostBQP` algorithm outputting `(b, b*) ∈ {0, 1} × {0, 1}` (Definition 2.4). -/
abbrev PostBQPAlg : Type := ∀ n : ℕ, BitStr n → FinDist (Bool × Bool)

/-- Amplified `PostBQP` acceptance predicate (Eqs. (137)–(138)):
`Pr[b* = 1] > 0`, `Pr[b = 1 | b* = 1] ≥ 3/4` for `x ∈ L`, and `Pr[b = 1 | b* = 1] ≤ 1/4` for
`x ∉ L`. -/
def PostBQPDecides (B : PostBQPAlg) (L : BitLang) : Prop :=
  ∀ n (x : BitStr n),
    let pPos := eventProb (B n x) (Finset.univ.filter fun bb => bb.2 = true)
    let p11 := (B n x).prob (true, true)
    0 < pPos ∧
    (L n x → (3 / 4 : ℝ) * pPos ≤ p11) ∧
    (¬ L n x → p11 ≤ (1 / 4 : ℝ) * pPos)

/-- Decision of a language `L` by a randomized decider `A` with completeness `≥ 5/6` and
soundness `≤ 1/6` for all sufficiently large `n` (Eqs. (146)–(147), placing `L ∈ BQP`). -/
def DecidesEventually (A : ∀ n, BitStr n → FinDist Bool) (L : BitLang) : Prop :=
  EventuallyAtTop (fun n =>
    ∀ x : BitStr n,
      (L n x → (5 / 6 : ℝ) ≤ (A n x).prob true) ∧
      (¬ L n x → (A n x).prob true ≤ (1 / 6 : ℝ)))

/-- Infinitely-often decision of `L` (`L ∈ ioBQP`, Remark 4.3). -/
def DecidesInfinitelyOften (A : ∀ n, BitStr n → FinDist Bool) (L : BitLang) : Prop :=
  InfinitelyOften (fun n =>
    ∀ x : BitStr n,
      (L n x → (5 / 6 : ℝ) ≤ (A n x).prob true) ∧
      (¬ L n x → (A n x).prob true ≤ (1 / 6 : ℝ)))

/-- Explicit `B*(1^{n+1}, (x, c))` keyed sampler constructed from `B : PostBQPAlg` in Lemma 4.5
(lines 1716–1720): on key `z = Fin.snoc x c : BitStr (n + 1)`, runs `(b, b*) ← B(x)` and outputs
`Fin.snoc x true` if `b = c ∧ b* = true`, else `0^{n+1}` (`⊥`). For `m = 0`, outputs `0`. -/
@[reducible] noncomputable def postBQPToSampler (B : PostBQPAlg) : KeyedSampler where
  outLen := PosPoly.idMaxOne
  D m :=
    match m with
    | 0 => fun _ => pointDist (fun _ => false)
    | n + 1 => fun z =>
        let x : BitStr n := fun i => z i.castSucc
        let c : Bool := z (Fin.last n)
        mapDist (fun bb : Bool × Bool =>
          if bb.1 = c ∧ bb.2 = true then Fin.snoc (α := fun _ => Bool) x true
          else fun _ => false) (B n x)

/-- Exact likelihood identity Eq. (139) for `postBQPToSampler B` on `y = (x, 1)`. -/
theorem postBQPToSampler_prob_eq (B : PostBQPAlg) (n : ℕ) (x x' : BitStr n) (c : Bool) :
    ((postBQPToSampler B).D (n + 1) (Fin.snoc (α := fun _ => Bool) x' c)).prob
        (Fin.snoc (α := fun _ => Bool) x true) =
      if x' = x then (B n x).prob (c, true) else 0 := by
  have hmax : max 1 (n + 1) = n + 1 := max_eq_right (Nat.succ_pos n)
  have hcast_eq : (postBQPToSampler B).D (n + 1) (Fin.snoc (α := fun _ => Bool) x' c) =
      mapDist (fun bb : Bool × Bool =>
        if bb.1 = c ∧ bb.2 = true then Fin.snoc (α := fun _ => Bool) x' true
        else fun _ => false) (B n x') := by
    dsimp [postBQPToSampler]
    have hx' : (fun i : Fin n => Fin.snoc (α := fun _ => Bool) x' c i.castSucc) = x' := by
      funext i; simp [Fin.snoc_castSucc]
    have hc' : Fin.snoc (α := fun _ => Bool) x' c (Fin.last n) = c := by simp [Fin.snoc_last]
    rw [hx', hc']
    rfl
  rw [hcast_eq, prob_mapDist]
  by_cases hxx' : x' = x
  · subst hxx'
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (c, true)]
    · simp
    · intro bb _ hne
      have hcond : ¬ (bb.1 = c ∧ bb.2 = true) := by
        intro ⟨h1, h2⟩
        apply hne
        exact Prod.ext h1 h2
      have hne0 : (fun _ : Fin (n + 1) => false) ≠ Fin.snoc (α := fun _ => Bool) x' true := by
        intro heq
        have hlast := congrFun heq (Fin.last n)
        simp [Fin.snoc_last] at hlast
      simp [hcond, hne0]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [hxx', ↓reduceIte]
    refine Finset.sum_eq_zero fun bb _ => ?_
    have hne1 : Fin.snoc (α := fun _ => Bool) x' true ≠ Fin.snoc (α := fun _ => Bool) x true := by
      intro heq
      apply hxx'
      funext i
      have hi := congrFun heq i.castSucc
      simpa [Fin.snoc_castSucc] using hi
    have hne0 : (fun _ : Fin (n + 1) => false) ≠ Fin.snoc (α := fun _ => Bool) x true := by
      intro heq
      have hlast := congrFun heq (Fin.last n)
      simp [Fin.snoc_last] at hlast
    by_cases hcond : bb.1 = c ∧ bb.2 = true <;> simp [hcond, hne1, hne0]

/-- Induced `BQP` decider built from a QMLE solver `A` on `postBQPToSampler B` (Eqs. (145)–(147)):
on input `x : BitStr n`, feeds `y = (x, 1)` to `A (n + 1)` and returns the last bit `b*` of the
returned key `h : BitStr (n + 1)`. -/
def qmleToDecider (A : ∀ m, BitStr (PosPoly.idMaxOne m) → FinDist (BitStr m))
    (n : ℕ) (x : BitStr n) : FinDist Bool :=
  mapDist (fun h : BitStr (n + 1) => h (Fin.last n))
    (A (n + 1) (Fin.snoc (α := fun _ => Bool) x true))

/-- **Lemma 4.5 (single-length transfer, Eqs. (140)–(147))**:
if `B` decides `L` in `PostBQP` and `A` solves worst-case QMLE on `postBQPToSampler B` at security
parameter `n + 1` with multiplicative tolerance `2` (`ϵ = 1`) and success probability `≥ 5/6`
(`δ = 6`), then `qmleToDecider A` decides `L` on all `n`-bit inputs with completeness `≥ 5/6` and
soundness `≤ 1/6`. -/
theorem lemma4_5_qmle_decides_postBQP (B : PostBQPAlg) (L : BitLang)
    (hB : PostBQPDecides B L)
    (A : ∀ m, BitStr (PosPoly.idMaxOne m) → FinDist (BitStr m))
    (n : ℕ)
    (hsolve : ∀ y : BitStr (n + 1),
      (∃ a : BitStr (n + 1), 0 < ((postBQPToSampler B).D (n + 1) a).prob y) →
      (5 / 6 : ℝ) ≤ qmleSuccess (postBQPToSampler B) (PosPoly.const 1 le_rfl) A (n + 1) y) :
    ∀ x : BitStr n,
      (L n x → (5 / 6 : ℝ) ≤ (qmleToDecider A n x).prob true) ∧
      (¬ L n x → (qmleToDecider A n x).prob true ≤ (1 / 6 : ℝ)) := by
  classical
  intro x
  obtain ⟨hpos, hyes, hno⟩ := hB n x
  set y : BitStr (n + 1) := Fin.snoc (α := fun _ => Bool) x true
  have hpPos_eq : eventProb (B n x) (Finset.univ.filter fun bb => bb.2 = true) =
      (B n x).prob (true, true) + (B n x).prob (false, true) := by
    unfold eventProb
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp
  have h11_nn : 0 ≤ (B n x).prob (true, true) := (B n x).nonneg _
  have h01_nn : 0 ≤ (B n x).prob (false, true) := (B n x).nonneg _
  have hmax_pos : ∃ a : BitStr (n + 1), 0 < ((postBQPToSampler B).D (n + 1) a).prob y := by
    by_cases h0 : 0 < (B n x).prob (true, true)
    · refine ⟨Fin.snoc (α := fun _ => Bool) x true, ?_⟩
      dsimp only [y]
      rw [postBQPToSampler_prob_eq]
      simpa using h0
    · refine ⟨Fin.snoc (α := fun _ => Bool) x false, ?_⟩
      have h01 : 0 < (B n x).prob (false, true) := by linarith
      dsimp only [y]
      rw [postBQPToSampler_prob_eq]
      simpa using h01
  have hA := hsolve y hmax_pos
  unfold qmleSuccess at hA
  have hpow2 : (2 : ℝ) ^ (1 / ((PosPoly.const 1 le_rfl (n + 1) : ℕ) : ℝ)) = 2 := by
    simp [PosPoly.const]
  rw [hpow2] at hA
  have hprob_true :
      (qmleToDecider A n x).prob true =
        eventProb (A (n + 1) y) (Finset.univ.filter fun h : BitStr (n + 1) => h (Fin.last n) = true) := by
    unfold qmleToDecider eventProb
    rw [prob_mapDist, Finset.sum_filter]
  have hprob_false :
      (qmleToDecider A n x).prob false =
        eventProb (A (n + 1) y) (Finset.univ.filter fun h : BitStr (n + 1) => h (Fin.last n) = false) := by
    unfold qmleToDecider eventProb
    rw [prob_mapDist, Finset.sum_filter]
  have hsum_tf : (qmleToDecider A n x).prob true + (qmleToDecider A n x).prob false = 1 := by
    have h := (qmleToDecider A n x).sum_one
    rwa [Fintype.sum_bool] at h
  constructor
  · intro hxL
    have hge3 : 3 * (B n x).prob (false, true) ≤ (B n x).prob (true, true) := by
      have hy := hyes hxL; linarith
    have h11_pos : 0 < (B n x).prob (true, true) := by
      have hy := hyes hxL; linarith
    rw [hprob_true]
    refine le_trans hA (eventProb_filter_mono (A (n + 1) y) fun h hh => ?_)
    have hcomp := hh (Fin.snoc (α := fun _ => Bool) x true)
    have hsnoc_h : h = Fin.snoc (α := fun _ => Bool) (fun i : Fin n => h i.castSucc) (h (Fin.last n)) := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last]
      · intro j; simp [Fin.snoc_castSucc]
    rw [hsnoc_h] at hcomp
    rw [postBQPToSampler_prob_eq, postBQPToSampler_prob_eq] at hcomp
    simp only [↓reduceIte] at hcomp
    by_cases hx' : (fun i : Fin n => h i.castSucc) = x
    · simp only [hx', ↓reduceIte] at hcomp
      cases hb : h (Fin.last n)
      · rw [hb] at hcomp; linarith
      · rfl
    · simp only [hx', ↓reduceIte, mul_zero] at hcomp
      linarith
  · intro hxnotL
    have hge3 : 3 * (B n x).prob (true, true) ≤ (B n x).prob (false, true) := by
      have hn' := hno hxnotL; linarith
    have h01_pos : 0 < (B n x).prob (false, true) := by
      have hn' := hno hxnotL; linarith
    have hfalse_ge : (5 / 6 : ℝ) ≤ (qmleToDecider A n x).prob false := by
      rw [hprob_false]
      refine le_trans hA (eventProb_filter_mono (A (n + 1) y) fun h hh => ?_)
      have hcomp := hh (Fin.snoc (α := fun _ => Bool) x false)
      have hsnoc_h : h = Fin.snoc (α := fun _ => Bool) (fun i : Fin n => h i.castSucc) (h (Fin.last n)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      rw [hsnoc_h] at hcomp
      rw [postBQPToSampler_prob_eq, postBQPToSampler_prob_eq] at hcomp
      simp only [↓reduceIte] at hcomp
      by_cases hx' : (fun i : Fin n => h i.castSucc) = x
      · simp only [hx', ↓reduceIte] at hcomp
        cases hb : h (Fin.last n)
        · rfl
        · rw [hb] at hcomp; linarith
      · simp only [hx', ↓reduceIte, mul_zero] at hcomp
        linarith
    linarith

/-- **Lemma 4.5 (infinitely-often convention, Theorem 4.4)**:
if `L` is decided in `PostBQP` by `B` (`PostBQP = PP`) yet `L` is not decided eventually by any
induced decider `qmleToDecider A` for `A ∈ SolverClass`, then `postBQPToSampler B` satisfies
worst-case QMLE hardness (Definition 4.2) with `ϵ = 1`, `δ = 6`. -/
theorem lemma4_5_pp_ne_bqp_implies_qmle_hardness (B : PostBQPAlg) (L : BitLang)
    (hB : PostBQPDecides B L)
    (SolverClass : (∀ m, BitStr (PosPoly.idMaxOne m) → FinDist (BitStr m)) → Prop)
    (hnotBQP : ∀ A, SolverClass A → ¬ DecidesEventually (qmleToDecider A) L) :
    (postBQPToSampler B).QMLEHard SolverClass (PosPoly.const 1 le_rfl) (PosPoly.const 6 (by norm_num)) := by
  intro A hA
  by_contra hnot
  rw [not_infinitelyOften_iff] at hnot
  apply hnotBQP A hA
  rcases hnot with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN (n + 1) (by omega)
  push Not at h1
  refine lemma4_5_qmle_decides_postBQP B L hB A n fun y hy => ?_
  have hlt := h1 y hy
  have h56 : (5 / 6 : ℝ) = 1 - 1 / ((PosPoly.const 6 (by norm_num) (n + 1) : ℕ) : ℝ) := by
    simp [PosPoly.const]; norm_num
  linarith

/-- **Remark 4.3 (`ioBQP` variant of Lemma 4.5)**:
if `L ∈ PostBQP` is not in `ioBQP` (not decided infinitely often by any induced decider), then
`postBQPToSampler B` satisfies all-sufficiently-large worst-case QMLE hardness (`QMLEHardAE`). -/
theorem remark4_3_pp_ne_iobqp_implies_ae_qmle_hardness (B : PostBQPAlg) (L : BitLang)
    (hB : PostBQPDecides B L)
    (SolverClass : (∀ m, BitStr (PosPoly.idMaxOne m) → FinDist (BitStr m)) → Prop)
    (hnotIO : ∀ A, SolverClass A → ¬ DecidesInfinitelyOften (qmleToDecider A) L) :
    (postBQPToSampler B).QMLEHardAE SolverClass (PosPoly.const 1 le_rfl) (PosPoly.const 6 (by norm_num)) := by
  intro A hA
  by_contra hnot
  rw [not_eventuallyAtTop_iff] at hnot
  apply hnotIO A hA
  intro N
  obtain ⟨m, hm, hfail⟩ := hnot (N + 1)
  have hm1 : 1 ≤ m := by omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨n, rfl⟩
  push Not at hfail
  refine ⟨n, by omega, lemma4_5_qmle_decides_postBQP B L hB A n fun y hy => ?_⟩
  have hlt := hfail y hy
  have h56 : (5 / 6 : ℝ) = 1 - 1 / ((PosPoly.const 6 (by norm_num) (n + 1) : ℕ) : ℝ) := by
    simp [PosPoly.const]; norm_num
  linarith

/-! ## Lemma 4.7: Worst-case QMLE hardness ⇒ KL-agnostic distribution learning hardness -/

/-- Explicit mixture weight `C_n = (2^{-1/(2ϵ)} - 2^{-1/ϵ}) · 2^{-(m + 1 - p)}` (Eq. (151)). -/
noncomputable def lemma4_7_mixWeight (ϵ m p : ℕ) : ℝ :=
  ((2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ : ℝ))) - (2 : ℝ) ^ (-(1 : ℝ) / (ϵ : ℝ))) *
    (2 : ℝ) ^ (-((m + 1 - p : ℕ) : ℝ))

theorem lemma4_7_mixWeight_bounds {ϵ m p : ℕ} (hϵ : 1 ≤ ϵ) (hpm : p ≤ m) :
    0 < lemma4_7_mixWeight ϵ m p ∧ lemma4_7_mixWeight ϵ m p ≤ 1 / 2 := by
  have hϵ_pos : (0 : ℝ) < (ϵ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hϵ)
  have hexp_lt : -(1 : ℝ) / (ϵ : ℝ) < -(1 : ℝ) / (2 * (ϵ : ℝ)) := by
    rw [div_lt_div_iff₀ hϵ_pos (by positivity)]
    linarith
  have hpow_lt : (2 : ℝ) ^ (-(1 : ℝ) / (ϵ : ℝ)) < (2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ : ℝ))) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
  have hpow_le1 : (2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ : ℝ))) ≤ 1 := by
    calc
      (2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ : ℝ))) ≤ (2 : ℝ) ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [neg_div]; linarith [show (0 : ℝ) ≤ 1 / (2 * (ϵ : ℝ)) by positivity])
      _ = 1 := Real.rpow_zero _
  have hdiff_pos : 0 < (2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ : ℝ))) - (2 : ℝ) ^ (-(1 : ℝ) / (ϵ : ℝ)) := by
    linarith
  have hdiff_le1 : (2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ : ℝ))) - (2 : ℝ) ^ (-(1 : ℝ) / (ϵ : ℝ)) ≤ 1 := by
    have hpos2 : 0 < (2 : ℝ) ^ (-(1 : ℝ) / (ϵ : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hpow2_pos : 0 < (2 : ℝ) ^ (-((m + 1 - p : ℕ) : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow2_le : (2 : ℝ) ^ (-((m + 1 - p : ℕ) : ℝ)) ≤ 1 / 2 := by
    have hge1 : (1 : ℝ) ≤ ((m + 1 - p : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ m + 1 - p by omega)
    calc
      (2 : ℝ) ^ (-((m + 1 - p : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  unfold lemma4_7_mixWeight
  exact ⟨mul_pos hdiff_pos hpow2_pos, by nlinarith⟩

/-- Smoothed sampler `D*(1ⁿ, z) = (1 - C_n) D(1ⁿ, z) + C_n U_{p(n)}` (Lemma 4.7, lines 1821–1825). -/
@[reducible] noncomputable def lemma4_7_smoothedSampler (S : KeyedSampler) (ϵ m : PosPoly)
    (hpm : ∀ n, S.outLen n ≤ m n) : KeyedSampler where
  outLen := S.outLen
  D n z :=
    let C := lemma4_7_mixWeight (ϵ n) (m n) (S.outLen n)
    have hC := lemma4_7_mixWeight_bounds (ϵ.pos n) (hpm n)
    mixDist C (le_of_lt hC.1) (le_trans hC.2 (by norm_num)) (S.D n z) (uniformDist (BitStr (S.outLen n)))

theorem lemma4_7_smoothedSampler_pos (S : KeyedSampler) (ϵ m : PosPoly)
    (hpm : ∀ n, S.outLen n ≤ m n) :
    (lemma4_7_smoothedSampler S ϵ m hpm).StrictlyPositive := by
  intro n z x
  have hC := lemma4_7_mixWeight_bounds (ϵ.pos n) (hpm n)
  dsimp [lemma4_7_smoothedSampler, mixDist, uniformDist]
  have h1 : 0 ≤ (1 - lemma4_7_mixWeight (ϵ n) (m n) (S.outLen n)) * (S.D n z).prob x :=
    mul_nonneg (by linarith) ((S.D n z).nonneg x)
  have h2 : 0 < lemma4_7_mixWeight (ϵ n) (m n) (S.outLen n) *
      (1 / (Fintype.card (BitStr (S.outLen n)) : ℝ)) :=
    mul_pos hC.1 (by positivity)
  linarith

/-- **Lemma 4.7 algebraic core (Eqs. (154)–(164))**:
if `D* = (1 - C_n) D + C_n U_{p}` and `klDiv₂ (pointDist x) (D* h) ≤ klOpt D* (pointDist x) + 1 / (2 ϵ)`,
then `max_a D(a)(x) ≤ 2^{1 / ϵ} · D(h)(x)` whenever `max_a D(a)(x) ≥ 2^{-m}`. -/
theorem lemma4_7_point_kl_to_mle_ratio (S : KeyedSampler) (ϵ m : PosPoly)
    (hbound : S.HasMinNonzeroBound m) (n : ℕ) (x : BitStr (S.outLen n)) (h : BitStr n)
    (hex : ∃ a : BitStr n, 0 < (S.D n a).prob x)
    (hkl : klDiv₂ (pointDist x) ((lemma4_7_smoothedSampler S ϵ m hbound.1).D n h) ≤
      klOpt ((lemma4_7_smoothedSampler S ϵ m hbound.1).D n) (pointDist x) + 1 / (2 * (ϵ n : ℝ))) :
    ∀ a : BitStr n, (S.D n a).prob x ≤ (2 : ℝ) ^ (1 / (ϵ n : ℝ)) * (S.D n h).prob x := by
  set Dstar := (lemma4_7_smoothedSampler S ϵ m hbound.1).D n
  set C := lemma4_7_mixWeight (ϵ n) (m n) (S.outLen n)
  have hC := lemma4_7_mixWeight_bounds (ϵ.pos n) (hbound.1 n)
  have hpos_star : ∀ a : BitStr n, 0 < (Dstar a).prob x :=
    fun a => lemma4_7_smoothedSampler_pos S ϵ m hbound.1 n a x
  -- Let `aMax` maximize `(S.D n a).prob x`
  obtain ⟨aMax, _, haMax⟩ := Finset.exists_max_image (Finset.univ : Finset (BitStr n))
    (fun a => (S.D n a).prob x) ⟨fun _ => false, Finset.mem_univ _⟩
  have hM_pos : 0 < (S.D n aMax).prob x := by
    obtain ⟨a₀, ha₀⟩ := hex
    exact lt_of_lt_of_le ha₀ (haMax a₀ (Finset.mem_univ _))
  have hM_ge : (2 : ℝ) ^ (-(m n : ℝ)) ≤ (S.D n aMax).prob x := hbound.2 n aMax x hM_pos
  have hkl_aMax : klDiv₂ (pointDist x) (Dstar h) - klDiv₂ (pointDist x) (Dstar aMax) ≤
      1 / (2 * (ϵ n : ℝ)) := by
    have hopt := klOpt_le Dstar (pointDist x) aMax
    linarith
  rw [klDiv₂_pointDist, klDiv₂_pointDist] at hkl_aMax
  rw [log2_one_div (ne_of_gt (hpos_star h)), log2_one_div (ne_of_gt (hpos_star aMax))] at hkl_aMax
  have hlog_ratio : log2 ((Dstar aMax).prob x / (Dstar h).prob x) ≤ 1 / (2 * (ϵ n : ℝ)) := by
    rw [log2_div (ne_of_gt (hpos_star aMax)) (ne_of_gt (hpos_star h))]
    linarith
  have hratio_le : (Dstar aMax).prob x / (Dstar h).prob x ≤ (2 : ℝ) ^ (1 / (2 * (ϵ n : ℝ))) :=
    (le_two_rpow_iff_log2_le (div_pos (hpos_star aMax) (hpos_star h))).mpr hlog_ratio
  have hmul_star : (Dstar aMax).prob x ≤ (2 : ℝ) ^ (1 / (2 * (ϵ n : ℝ))) * (Dstar h).prob x := by
    rwa [div_le_iff₀ (hpos_star h)] at hratio_le
  -- Unfold `Dstar` and multiply by `2^{-1/(2ϵ)}` (Eqs. (158)–(164))
  have hunif_eq : (uniformDist (BitStr (S.outLen n))).prob x = (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
    unfold uniformDist
    dsimp only
    rw [card_bitStr, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Real.rpow_neg (by norm_num),
      one_div]
  have hDstar_eq : ∀ a : BitStr n,
      (Dstar a).prob x = (1 - C) * (S.D n a).prob x + C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
    intro a
    change (1 - C) * (S.D n a).prob x + C * (uniformDist (BitStr (S.outLen n))).prob x = _
    rw [hunif_eq]
  rw [hDstar_eq aMax, hDstar_eq h] at hmul_star
  set rHalf : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ n : ℝ)))
  set rFull : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / (ϵ n : ℝ))
  have hrHalf_pos : 0 < rHalf := Real.rpow_pos_of_pos (by norm_num) _
  have hrFull_pos : 0 < rFull := Real.rpow_pos_of_pos (by norm_num) _
  have hrHalf_inv : rHalf * (2 : ℝ) ^ (1 / (2 * (ϵ n : ℝ))) = 1 := by
    dsimp [rHalf]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have : -(1 : ℝ) / (2 * (ϵ n : ℝ)) + 1 / (2 * (ϵ n : ℝ)) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hscaled : rHalf * ((1 - C) * (S.D n aMax).prob x + C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ))) ≤
      (1 - C) * (S.D n h).prob x + C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hmul_star (le_of_lt hrHalf_pos)
    have h2 : rHalf * ((2 : ℝ) ^ (1 / (2 * (ϵ n : ℝ))) * ((1 - C) * (S.D n h).prob x +
        C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)))) =
        (1 - C) * (S.D n h).prob x + C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
      rw [← mul_assoc, hrHalf_inv, one_mul]
    linarith
  have h1C_pos : 0 < 1 - C := by linarith [hC.2]
  have h2C_ident : 2 * C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) =
      (rHalf - rFull) * (2 : ℝ) ^ (-(m n : ℝ)) := by
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (-((m n + 1 - S.outLen n : ℕ) : ℝ)) *
        (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) = (2 : ℝ) ^ (-(m n : ℝ)) := by
      have h1 : (2 : ℝ) * (2 : ℝ) ^ (-((m n + 1 - S.outLen n : ℕ) : ℝ)) =
          (2 : ℝ) ^ (1 + -((m n + 1 - S.outLen n : ℕ) : ℝ)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      have hle := hbound.1 n
      have hsub : ((m n + 1 - S.outLen n : ℕ) : ℝ) = (m n : ℝ) + 1 - (S.outLen n : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsub]; ring
    calc
      2 * C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ))
        = (rHalf - rFull) * ((2 : ℝ) * (2 : ℝ) ^ (-((m n + 1 - S.outLen n : ℕ) : ℝ)) *
            (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ))) := by
            dsimp [C, lemma4_7_mixWeight, rHalf, rFull]; ring
      _ = (rHalf - rFull) * (2 : ℝ) ^ (-(m n : ℝ)) := by rw [hpow]
  have hDh_ge : rFull * (S.D n aMax).prob x ≤ (S.D n h).prob x := by
    have hstep1 : (1 - C) * (rHalf * (S.D n aMax).prob x - (S.D n h).prob x) ≤
        (1 - rHalf) * C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by linarith
    have hrHalf_le1 : rHalf ≤ 1 := by
      dsimp [rHalf]
      calc
        (2 : ℝ) ^ (-(1 : ℝ) / (2 * (ϵ n : ℝ))) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
            rw [neg_div]; linarith [show (0 : ℝ) ≤ 1 / (2 * (ϵ n : ℝ)) by positivity])
        _ = 1 := Real.rpow_zero _
    have hstep2 : (1 - rHalf) * C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) ≤
        C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
      have hnn : 0 ≤ C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
        exact mul_nonneg (le_of_lt hC.1) (Real.rpow_pos_of_pos (by norm_num) _).le
      nlinarith
    have hstep3 : rHalf * (S.D n aMax).prob x - (S.D n h).prob x ≤
        2 * C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
      have hhalf : (1 / 2 : ℝ) ≤ 1 - C := by linarith [hC.2]
      have hdiv : rHalf * (S.D n aMax).prob x - (S.D n h).prob x ≤
          C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) / (1 - C) := by
        rw [le_div_iff₀ h1C_pos]; linarith
      have hdiv2 : C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) / (1 - C) ≤
          2 * C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) := by
        rw [div_le_iff₀ h1C_pos]
        have hnn : 0 ≤ C * (2 : ℝ) ^ (-((S.outLen n : ℕ) : ℝ)) :=
          mul_nonneg (le_of_lt hC.1) (Real.rpow_pos_of_pos (by norm_num) _).le
        nlinarith
      linarith
    have hrDiff_nn : 0 ≤ rHalf - rFull := by
      have hϵ_pos : (0 : ℝ) < (ϵ n : ℝ) := ϵ.cast_pos n
      have hexp : -(1 : ℝ) / (ϵ n : ℝ) ≤ -(1 : ℝ) / (2 * (ϵ n : ℝ)) := by
        rw [div_le_div_iff₀ hϵ_pos (by positivity)]; linarith
      have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      dsimp [rHalf, rFull]; linarith
    have hstep4 : (rHalf - rFull) * (2 : ℝ) ^ (-(m n : ℝ)) ≤ (rHalf - rFull) * (S.D n aMax).prob x :=
      mul_le_mul_of_nonneg_left hM_ge hrDiff_nn
    linarith
  intro a
  have ha_le : (S.D n a).prob x ≤ (S.D n aMax).prob x := haMax a (Finset.mem_univ a)
  have hrFull_inv : (2 : ℝ) ^ (1 / (ϵ n : ℝ)) * rFull = 1 := by
    dsimp [rFull]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have : 1 / (ϵ n : ℝ) + -(1 : ℝ) / (ϵ n : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  have hmul := mul_le_mul_of_nonneg_left hDh_ge (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 / (ϵ n : ℝ))).le
  have hcancel : (2 : ℝ) ^ (1 / (ϵ n : ℝ)) * (rFull * (S.D n aMax).prob x) = (S.D n aMax).prob x := by
    rw [← mul_assoc, hrFull_inv, one_mul]
  linarith

/-- Induced QMLE solver built from a `t`-sample KL-agnostic learner `A` by feeding `t(n)` identical
copies of `x` (i.e. sampling `t(n)` times from `T_x = pointDist x`). -/
def repeatSampleSolver {outLen : PosPoly} (t : PosPoly)
    (A : ∀ n, (Fin (t n) → BitStr (outLen n)) → FinDist (BitStr n))
    (n : ℕ) (x : BitStr (outLen n)) : FinDist (BitStr n) :=
  A n (fun _ => x)

/-- Expectation under `iidDist (pointDist x) t` evaluates directly at `fun _ => x`. -/
theorem expect_iidDist_pointDist {X : Type*} [Fintype X] [DecidableEq X]
    (x : X) (t : ℕ) (f : (Fin t → X) → ℝ) :
    (iidDist (pointDist x) t).expect f = f (fun _ => x) := by
  unfold expect iidDist pointDist
  rw [Finset.sum_eq_single (fun _ => x)]
  · simp
  · intro xs _ hne
    have hex : ∃ i : Fin t, xs i ≠ x := by
      by_contra hall
      push Not at hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero : (∏ i : Fin t, if xs i = x then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    dsimp only
    rw [hzero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- **Lemma 4.7 (infinitely-often convention, Theorem 4.4)**:
worst-case QMLE hardness of `S` (with parameters `ϵ, δ` and minimum-nonzero bound `m`) implies
KL-agnostic distribution learning hardness of `lemma4_7_smoothedSampler S ϵ m` with parameters
`2 ϵ` and `δ`. -/
theorem lemma4_7_qmle_to_kl_agnostic (S : KeyedSampler) (ϵ δ m : PosPoly)
    (hbound : S.HasMinNonzeroBound m)
    (SolverClass : (∀ n, BitStr (S.outLen n) → FinDist (BitStr n)) → Prop)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop))
    (hclosure : ∀ t A, LearnerClass t A → SolverClass (repeatSampleSolver t A))
    (hhard : S.QMLEHard SolverClass ϵ δ) :
    (lemma4_7_smoothedSampler S ϵ m hbound.1).KLAgnosticHard LearnerClass
      (PosPoly.scale 2 (by norm_num) ϵ) δ := by
  refine ⟨lemma4_7_smoothedSampler_pos S ϵ m hbound.1, ?_⟩
  intro t A hA
  have hio := hhard (repeatSampleSolver t A) (hclosure t A hA)
  -- Define target `T n := pointDist (x_n)` where `x_n` is the worst-case hard string when one exists
  classical
  let xChoice : ∀ n, BitStr (S.outLen n) := fun n =>
    if h : ∃ x : BitStr (S.outLen n),
        (∃ a : BitStr n, 0 < (S.D n a).prob x) ∧
        qmleSuccess S ϵ (repeatSampleSolver t A) n x ≤ 1 - 1 / (δ n : ℝ)
    then h.choose else (fun _ => false)
  refine ⟨fun n => pointDist (xChoice n), ?_⟩
  intro N
  obtain ⟨n, hn, hex_hard⟩ := hio N
  refine ⟨n, hn, ?_⟩
  have hx_eq : xChoice n = hex_hard.choose := by
    simp only [xChoice, hex_hard, ↓reduceDIte]
  have hspec := hex_hard.choose_spec
  rw [← hx_eq] at hspec
  dsimp only
  unfold klAgnosticSuccess
  dsimp only
  rw [expect_iidDist_pointDist]
  have hmono :
      eventProb (A n (fun _ => xChoice n))
        (Finset.univ.filter fun h =>
          klDiv₂ (pointDist (xChoice n)) ((lemma4_7_smoothedSampler S ϵ m hbound.1).D n h) ≤
            klOpt ((lemma4_7_smoothedSampler S ϵ m hbound.1).D n) (pointDist (xChoice n)) +
              1 / ((PosPoly.scale 2 (by norm_num) ϵ n : ℕ) : ℝ)) ≤
      qmleSuccess S ϵ (repeatSampleSolver t A) n (xChoice n) := by
    unfold qmleSuccess repeatSampleSolver
    refine eventProb_filter_mono (A n (fun _ => xChoice n)) fun h hh => ?_
    have h2ϵ : ((PosPoly.scale 2 (by norm_num) ϵ n : ℕ) : ℝ) = 2 * (ϵ n : ℝ) := by
      simp [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
    rw [h2ϵ] at hh
    exact lemma4_7_point_kl_to_mle_ratio S ϵ m hbound n (xChoice n) h hspec.1 hh
  exact le_trans hmono hspec.2

/-- **Remark 4.3 (`ioBQP` / eventually variant of Lemma 4.7)**. -/
theorem remark4_3_ae_qmle_to_kl_agnostic (S : KeyedSampler) (ϵ δ m : PosPoly)
    (hbound : S.HasMinNonzeroBound m)
    (SolverClass : (∀ n, BitStr (S.outLen n) → FinDist (BitStr n)) → Prop)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop))
    (hclosure : ∀ t A, LearnerClass t A → SolverClass (repeatSampleSolver t A))
    (hhard : S.QMLEHardAE SolverClass ϵ δ) :
    (lemma4_7_smoothedSampler S ϵ m hbound.1).KLAgnosticHardAE LearnerClass
      (PosPoly.scale 2 (by norm_num) ϵ) δ := by
  refine ⟨lemma4_7_smoothedSampler_pos S ϵ m hbound.1, ?_⟩
  intro t A hA
  have hev := hhard (repeatSampleSolver t A) (hclosure t A hA)
  classical
  let xChoice : ∀ n, BitStr (S.outLen n) := fun n =>
    if h : ∃ x : BitStr (S.outLen n),
        (∃ a : BitStr n, 0 < (S.D n a).prob x) ∧
        qmleSuccess S ϵ (repeatSampleSolver t A) n x ≤ 1 - 1 / (δ n : ℝ)
    then h.choose else (fun _ => false)
  refine ⟨fun n => pointDist (xChoice n), ?_⟩
  rcases hev with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hex_hard := hN n hn
  have hx_eq : xChoice n = hex_hard.choose := by
    simp only [xChoice, hex_hard, ↓reduceDIte]
  have hspec := hex_hard.choose_spec
  rw [← hx_eq] at hspec
  dsimp only
  unfold klAgnosticSuccess
  dsimp only
  rw [expect_iidDist_pointDist]
  have hmono :
      eventProb (A n (fun _ => xChoice n))
        (Finset.univ.filter fun h =>
          klDiv₂ (pointDist (xChoice n)) ((lemma4_7_smoothedSampler S ϵ m hbound.1).D n h) ≤
            klOpt ((lemma4_7_smoothedSampler S ϵ m hbound.1).D n) (pointDist (xChoice n)) +
              1 / ((PosPoly.scale 2 (by norm_num) ϵ n : ℕ) : ℝ)) ≤
      qmleSuccess S ϵ (repeatSampleSolver t A) n (xChoice n) := by
    unfold qmleSuccess repeatSampleSolver
    refine eventProb_filter_mono (A n (fun _ => xChoice n)) fun h hh => ?_
    have h2ϵ : ((PosPoly.scale 2 (by norm_num) ϵ n : ℕ) : ℝ) = 2 * (ϵ n : ℝ) := by
      simp [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
    rw [h2ϵ] at hh
    exact lemma4_7_point_kl_to_mle_ratio S ϵ m hbound n (xChoice n) h hspec.1 hh
  exact le_trans hmono hspec.2

/-! ## Claim 4.9 & Lemma 4.8: KL-agnostic distribution learning hardness ⇒ Worst-case QMLE hardness -/

/-- Explicit sample-count polynomial `t(n) = 1000 m(n)² ϵ(n)² (n + 2 δ(n) + 2)` for Lemma 4.8
(dominating `⌈1000 m(n)² ϵ(n)² (n + log₂(2 δ(n)))⌉`). -/
def lemma4_8_samplePoly (m ϵ δ : PosPoly) : PosPoly :=
  PosPoly.scale 1000 (by norm_num)
    (PosPoly.mul (PosPoly.pow m 2)
      (PosPoly.mul (PosPoly.pow ϵ 2)
        (PosPoly.add PosPoly.idSucc
          (PosPoly.add (PosPoly.scale 2 (by norm_num) δ) (PosPoly.const 1 le_rfl)))))

/-- Canonical bijection flattening `Fin t → BitStr p` into `BitStr (t * p)`. -/
def flattenBitSamples (t p : ℕ) : (Fin t → BitStr p) ≃ BitStr (t * p) :=
  (Equiv.curry (Fin t) (Fin p) Bool).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool))

/-- Product sampler `D*(1ⁿ, z) = D(1ⁿ, z)^{⊗ t(n)}` flattened to `BitStr (t(n) · p(n))`
(Lemma 4.8, lines 1913–1916). -/
@[reducible] noncomputable def lemma4_8_productSampler (S : KeyedSampler) (t : PosPoly) : KeyedSampler where
  outLen := PosPoly.mul t S.outLen
  D n z := mapDist (flattenBitSamples (t n) (S.outLen n)) (iidDist (S.D n z) (t n))

/-- Unflatten a QMLE solver on `lemma4_8_productSampler S t` into a `t`-sample learner on `S`. -/
def unflattenSolver (S : KeyedSampler) (t : PosPoly)
    (A : ∀ n, BitStr (t n * S.outLen n) → FinDist (BitStr n))
    (n : ℕ) (xs : Fin (t n) → BitStr (S.outLen n)) : FinDist (BitStr n) :=
  A n (flattenBitSamples (t n) (S.outLen n) xs)

/-- **Claim 4.9 (Eqs. (168)–(179))**:
Suppose `D(z)(x) ≥ 2^{-m}` for all `z, x` and `t = 1000 m² ϵ² (n + 2 δ + 2)`. If a solver `A`
succeeds on every `xs : Fin t → X` with probability `≥ 1 - 1 / (2 δ)` in producing `h` satisfying
`∀ a, D(a)^{⊗t}(xs) ≤ 2^{t / (2 ϵ)} · D(h)^{⊗t}(xs)`, then for EVERY target distribution `T`,
with probability `≥ 1 - 1 / δ` over `xs ← T^{⊗t}` and `h ← A(xs)`, we have
`klDiv₂ T (D h) ≤ klOpt D T + 1 / ϵ`. -/
theorem claim4_9_uniform_log_likelihood_transfer {X : Type} [Fintype X] [DecidableEq X]
    {n : ℕ} (D : BitStr n → FinDist X) (T : FinDist X)
    {m ϵ δ : ℕ} (hm : 1 ≤ m) (hϵ : 1 ≤ ϵ) (hδ : 1 ≤ δ)
    (hlower : ∀ (z : BitStr n) (x : X), (2 : ℝ) ^ (-(m : ℝ)) ≤ (D z).prob x)
    (A : (Fin (1000 * m ^ 2 * ϵ ^ 2 * (n + 1 + (2 * δ + 1))) → X) → FinDist (BitStr n))
    (hsolve : ∀ xs,
      1 - 1 / (2 * (δ : ℝ)) ≤
        qmleSuccessFactor (fun a => iidDist (D a) (1000 * m ^ 2 * ϵ ^ 2 * (n + 1 + (2 * δ + 1))))
          A ((2 : ℝ) ^ ((1000 * m ^ 2 * ϵ ^ 2 * (n + 1 + (2 * δ + 1)) : ℕ) / (2 * (ϵ : ℝ)))) xs) :
    1 - 1 / (δ : ℝ) <
      (iidDist T (1000 * m ^ 2 * ϵ ^ 2 * (n + 1 + (2 * δ + 1)))).expect fun xs =>
        eventProb (A xs)
          (Finset.univ.filter fun h =>
            klDiv₂ T (D h) ≤ klOpt D T + 1 / (ϵ : ℝ)) := by
  classical
  let t : ℕ := 1000 * m ^ 2 * ϵ ^ 2 * (n + 1 + (2 * δ + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hϵ_pos : (0 : ℝ) < (ϵ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hϵ)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hδ)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have htR_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos
  have hD_pos : ∀ (z : BitStr n) (x : X), 0 < (D z).prob x := fun z x =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (hlower z x)
  have hD_le1 : ∀ (z : BitStr n) (x : X), (D z).prob x ≤ 1 := fun z x => by
    have h1 := Finset.single_le_sum (f := fun y => (D z).prob y)
      (fun y _ => (D z).nonneg y) (Finset.mem_univ x)
    linarith [(D z).sum_one]
  -- Define bounded negative log-likelihoods `f_z(x) = log2 (1 / D(z)(x)) ∈ [0, m]` (Eq. (177))
  let F : BitStr n → X → ℝ := fun z x => log2 (1 / (D z).prob x)
  have hF_mem : ∀ (z : BitStr n) (x : X), F z x ∈ Set.Icc (0 : ℝ) (m : ℝ) := by
    intro z x
    dsimp [F]
    constructor
    · rw [log2_one_div (ne_of_gt (hD_pos z x))]
      have hle0 : log2 ((D z).prob x) ≤ 0 := by
        unfold log2
        exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (le_of_lt (hD_pos z x)) (hD_le1 z x))
          (le_of_lt (Real.log_pos (by norm_num)))
      linarith
    · rw [← le_two_rpow_iff_log2_le (div_pos one_pos (hD_pos z x))]
      rw [div_le_iff₀ (hD_pos z x)]
      have h1 := mul_le_mul_of_nonneg_left (hlower z x) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (m : ℝ)).le
      have hcancel : (2 : ℝ) ^ (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero]
      linarith
  -- Uniform Hoeffding via Lemma 2.1 (Eq. (176)): probability `≥ 1 - 1 / (2 δ)`
  have hhoeff :
      1 - 1 / (2 * (δ : ℝ)) ≤
        eventProb (iidDist T t)
          (Finset.univ.filter fun xs : Fin t → X =>
            ∀ z : BitStr n, |FinDist.avg (F z) xs - T.expect (F z)| ≤ 1 / (4 * (ϵ : ℝ))) := by
    refine lemma2_1_uniform_hoeffding T F t ht_pos hm_pos (by positivity) (by positivity) hF_mem ?_
    rw [card_bitStr]
    have hlog_le : Real.log (2 * ((2 ^ n : ℕ) : ℝ) / (1 / (2 * (δ : ℝ)))) ≤
        (n : ℝ) + 1 + (2 * (δ : ℝ) + 1) := by
      have harg : 2 * ((2 ^ n : ℕ) : ℝ) / (1 / (2 * (δ : ℝ))) = 4 * (2 : ℝ) ^ n * (δ : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat]; field_simp [ne_of_gt hδ_pos]; ring
      rw [harg]
      rw [Real.log_mul (by positivity) (ne_of_gt hδ_pos),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        have h2lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
        exact le_of_lt (by have h := Real.log_lt_log (by norm_num) h2lt; rwa [Real.log_exp] at h)
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]; ring
      have hlogδ : Real.log (δ : ℝ) ≤ (δ : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos hδ_pos]
      rw [hlog4]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hfac : (m : ℝ) ^ 2 / (2 * (1 / (4 * (ϵ : ℝ))) ^ 2) = 8 * (m : ℝ) ^ 2 * (ϵ : ℝ) ^ 2 := by
      field_simp [ne_of_gt hϵ_pos]; ring
    rw [hfac]
    have ht_cast : (t : ℝ) = 1000 * (m : ℝ) ^ 2 * (ϵ : ℝ) ^ 2 * ((n : ℝ) + 1 + (2 * (δ : ℝ) + 1)) := by
      dsimp [t]; push_cast; ring
    rw [ht_cast]
    have hcoeff : 8 * (m : ℝ) ^ 2 * (ϵ : ℝ) ^ 2 ≤ 1000 * (m : ℝ) ^ 2 * (ϵ : ℝ) ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ 2 * (ϵ : ℝ) ^ 2 by positivity]
    have hsum_nn : 0 ≤ (n : ℝ) + 1 + (2 * (δ : ℝ) + 1) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hlog_le (show 0 ≤ 8 * (m : ℝ) ^ 2 * (ϵ : ℝ) ^ 2 by positivity)
    nlinarith
  -- On the Hoeffding-good samples `xs`, any QMLE-good `h` satisfies `klDiv₂ T (D h) ≤ klOpt D T + 1 / ϵ`
  let GoodX : (Fin t → X) → Prop := fun xs =>
    ∀ z : BitStr n, |FinDist.avg (F z) xs - T.expect (F z)| ≤ 1 / (4 * (ϵ : ℝ))
  have hpoint : ∀ xs : Fin t → X, GoodX xs →
      1 - 1 / (2 * (δ : ℝ)) ≤
        eventProb (A xs) (Finset.univ.filter fun h => klDiv₂ T (D h) ≤ klOpt D T + 1 / (ϵ : ℝ)) := by
    intro xs hxs
    have hsolve_xs := hsolve xs
    unfold qmleSuccessFactor at hsolve_xs
    refine le_trans hsolve_xs (eventProb_filter_mono (A xs) fun h hh => ?_)
    have hforall : ∀ z : BitStr n, klDiv₂ T (D h) - klDiv₂ T (D z) ≤ 1 / (ϵ : ℝ) := by
      intro z
      -- From `hh z`: `D(z)^{⊗t}(xs) ≤ 2^{t / (2 ϵ)} · D(h)^{⊗t}(xs)` ⇒ `avg (F h) xs - avg (F z) xs ≤ 1 / (2 ϵ)`
      have hhz := hh z
      have hDh_prod_pos : 0 < (iidDist (D h) t).prob xs :=
        show 0 < ∏ i : Fin t, (D h).prob (xs i) from Finset.prod_pos fun i _ => hD_pos h (xs i)
      have hDz_prod_pos : 0 < (iidDist (D z) t).prob xs :=
        show 0 < ∏ i : Fin t, (D z).prob (xs i) from Finset.prod_pos fun i _ => hD_pos z (xs i)
      have hratio_le : (iidDist (D z) t).prob xs / (iidDist (D h) t).prob xs ≤
          (2 : ℝ) ^ ((t : ℝ) / (2 * (ϵ : ℝ))) := by
        rw [div_le_iff₀ hDh_prod_pos]; exact hhz
      have hlog_prod := (le_two_rpow_iff_log2_le (div_pos hDz_prod_pos hDh_prod_pos)).mp hratio_le
      have hlog_avg :
          FinDist.avg (F h) xs - FinDist.avg (F z) xs =
            log2 ((iidDist (D z) t).prob xs / (iidDist (D h) t).prob xs) / (t : ℝ) := by
        unfold FinDist.avg F log2
        rw [Real.log_div (ne_of_gt hDz_prod_pos) (ne_of_gt hDh_prod_pos)]
        change (∑ k : Fin t, Real.log (1 / (D h).prob (xs k)) / Real.log 2) / (t : ℝ) -
            (∑ k : Fin t, Real.log (1 / (D z).prob (xs k)) / Real.log 2) / (t : ℝ) =
          (Real.log (∏ i : Fin t, (D z).prob (xs i)) - Real.log (∏ i : Fin t, (D h).prob (xs i))) /
            Real.log 2 / (t : ℝ)
        rw [Real.log_prod (fun i _ => ne_of_gt (hD_pos z (xs i))),
          Real.log_prod (fun i _ => ne_of_gt (hD_pos h (xs i)))]
        have hrew : ∀ (w : BitStr n),
            (∑ i : Fin t, Real.log (1 / (D w).prob (xs i)) / Real.log 2) =
              -(∑ i : Fin t, Real.log ((D w).prob (xs i))) / Real.log 2 := by
          intro w
          rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [one_div, Real.log_inv]
        rw [hrew h, hrew z]
        have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
        field_simp [ne_of_gt htR_pos, hlog2_ne]
        ring
      have hemp_gap : FinDist.avg (F h) xs - FinDist.avg (F z) xs ≤ 1 / (2 * (ϵ : ℝ)) := by
        rw [hlog_avg, div_le_iff₀ htR_pos]
        have hrhs : 1 / (2 * (ϵ : ℝ)) * (t : ℝ) = (t : ℝ) / (2 * (ϵ : ℝ)) := by ring
        linarith
      have hch := abs_le.mp (hxs h)
      have hcz := abs_le.mp (hxs z)
      have hexp_gap : T.expect (F h) - T.expect (F z) ≤ 1 / (ϵ : ℝ) := by
        have h12 : 1 / (2 * (ϵ : ℝ)) + 1 / (4 * (ϵ : ℝ)) + 1 / (4 * (ϵ : ℝ)) = 1 / (ϵ : ℝ) := by ring
        linarith
      have hkl_eq : klDiv₂ T (D h) - klDiv₂ T (D z) = T.expect (F h) - T.expect (F z) := by
        rw [klDiv₂_sub_eq_expect_log2_ratio T (D h) (D z) (fun x _ => hD_pos h x) (fun x _ => hD_pos z x)]
        unfold expect F
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hTx : T.prob x = 0
        · simp [hTx]
        · simp only [hTx, ↓reduceIte]
          rw [log2_div (ne_of_gt (hD_pos z x)) (ne_of_gt (hD_pos h x)),
            log2_one_div (ne_of_gt (hD_pos h x)), log2_one_div (ne_of_gt (hD_pos z x))]
          ring
      linarith
    obtain ⟨zOpt, _, hzOpt⟩ := Finset.exists_min_image (Finset.univ : Finset (BitStr n))
      (fun z => klDiv₂ T (D z)) ⟨fun _ => false, Finset.mem_univ _⟩
    have hopt_eq : klOpt D T = klDiv₂ T (D zOpt) := by
      apply le_antisymm (klOpt_le D T zOpt)
      exact (le_klOpt_iff D T _).mpr fun a => hzOpt a (Finset.mem_univ a)
    rw [hopt_eq]
    linarith [hforall zOpt]
  -- Combine `hhoeff` and `hpoint`: `(1 - 1/(2δ)) * (1 - 1/(2δ)) ≥ 1 - 1/δ`
  have h12_nn : 0 ≤ 1 - 1 / (2 * (δ : ℝ)) := by
    have h1 : (1 : ℝ) ≤ (δ : ℝ) := Nat.one_le_cast.mpr hδ
    have h2 : 1 / (2 * (δ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hsq : 1 - 1 / (δ : ℝ) < (1 - 1 / (2 * (δ : ℝ))) * (1 - 1 / (2 * (δ : ℝ))) := by
    have hident :
        (1 - 1 / (2 * (δ : ℝ))) * (1 - 1 / (2 * (δ : ℝ))) - (1 - 1 / (δ : ℝ)) =
        1 / (4 * (δ : ℝ) ^ 2) := by field_simp [ne_of_gt hδ_pos]; ring
    have hpos : 0 < 1 / (4 * (δ : ℝ) ^ 2) := by positivity
    linarith
  refine lt_of_lt_of_le hsq ?_
  calc
    (1 - 1 / (2 * (δ : ℝ))) * (1 - 1 / (2 * (δ : ℝ)))
      ≤ eventProb (iidDist T t) (Finset.univ.filter GoodX) * (1 - 1 / (2 * (δ : ℝ))) :=
          mul_le_mul_of_nonneg_right hhoeff h12_nn
    _ = ∑ xs ∈ Finset.univ.filter GoodX, (iidDist T t).prob xs * (1 - 1 / (2 * (δ : ℝ))) := by
          unfold eventProb; rw [Finset.sum_mul]
    _ ≤ ∑ xs ∈ Finset.univ.filter GoodX,
          (iidDist T t).prob xs * eventProb (A xs)
            (Finset.univ.filter fun h => klDiv₂ T (D h) ≤ klOpt D T + 1 / (ϵ : ℝ)) :=
          Finset.sum_le_sum fun xs hxs =>
            mul_le_mul_of_nonneg_left (hpoint xs (Finset.mem_filter.mp hxs).2) ((iidDist T t).nonneg xs)
    _ ≤ (iidDist T t).expect fun xs =>
          eventProb (A xs) (Finset.univ.filter fun h => klDiv₂ T (D h) ≤ klOpt D T + 1 / (ϵ : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun xs =>
            mul_nonneg ((iidDist T t).nonneg xs) (eventProb_nonneg _ _)

/-- **Lemma 4.8 (infinitely-often convention, Theorem 4.4)**:
KL-agnostic distribution learning hardness of `S` (with parameters `ϵ, δ` and minimum-nonzero
bound `m`) implies worst-case QMLE hardness of `lemma4_8_productSampler S t` (where
`t = lemma4_8_samplePoly m ϵ δ`) with multiplicative threshold `2^{t / (2 ϵ)}` and failure bound
`1 - 1 / (2 δ)`. Notice that since `t(n) ≥ 1`, `2^{1 / (2 ϵ)} ≤ 2^{t / (2 ϵ)}`, so hardness at
factor `2^{t / (2 ϵ)}` immediately implies hardness in the sense of Definition 4.2 at parameter
`2 ϵ` (`2^{1 / (2 ϵ)}`). -/
theorem lemma4_8_kl_agnostic_to_qmle (S : KeyedSampler) (ϵ δ m : PosPoly)
    (hbound : S.HasMinNonzeroBound m)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop))
    (SolverClass :
      (∀ n, BitStr ((lemma4_8_productSampler S (lemma4_8_samplePoly m ϵ δ)).outLen n) → FinDist (BitStr n)) → Prop)
    (hclosure : ∀ A, SolverClass A → LearnerClass (lemma4_8_samplePoly m ϵ δ) (unflattenSolver S (lemma4_8_samplePoly m ϵ δ) A))
    (hhard : S.KLAgnosticHard LearnerClass ϵ δ) :
    (lemma4_8_productSampler S (lemma4_8_samplePoly m ϵ δ)).QMLEHard SolverClass
      (PosPoly.scale 2 (by norm_num) ϵ) (PosPoly.scale 2 (by norm_num) δ) := by
  classical
  set t := lemma4_8_samplePoly m ϵ δ
  intro A hA
  by_contra hnot
  rw [not_infinitelyOften_iff] at hnot
  rcases hnot with ⟨N, hN⟩
  obtain ⟨T, hT_io⟩ := hhard.2 t (unflattenSolver S t A) (hclosure A hA)
  obtain ⟨n, hnN, hT_fail⟩ := hT_io N
  have hsolve_n := hN n hnN
  push Not at hsolve_n
  have hlower_n : ∀ (z : BitStr n) (x : BitStr (S.outLen n)),
      (2 : ℝ) ^ (-(m n : ℝ)) ≤ (S.D n z).prob x := fun z x =>
    hbound.2 n z x (hhard.1 n z x)
  have ht_val : t n = 1000 * (m n) ^ 2 * (ϵ n) ^ 2 * (n + 1 + (2 * δ n + 1)) := by
    simp [t, lemma4_8_samplePoly, PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.pow,
      PosPoly.add, PosPoly.idSucc, mul_assoc]
  -- Apply Claim 4.9 to `unflattenSolver S t A n`
  have hclaim : 1 - 1 / (δ n : ℝ) < klAgnosticSuccess S t ϵ (unflattenSolver S t A) T n := by
    have hcast : ∀ (k : ℕ) (hk : k = 1000 * (m n) ^ 2 * (ϵ n) ^ 2 * (n + 1 + (2 * δ n + 1))),
        ∀ (A' : (Fin k → BitStr (S.outLen n)) → FinDist (BitStr n)),
        (∀ xs, 1 - 1 / (2 * (δ n : ℝ)) ≤
          qmleSuccessFactor (fun a => iidDist (S.D n a) k) A'
            ((2 : ℝ) ^ ((k : ℝ) / (2 * (ϵ n : ℝ)))) xs) →
        1 - 1 / (δ n : ℝ) <
          (iidDist (T n) k).expect fun xs =>
            eventProb (A' xs)
              (Finset.univ.filter fun h => klDiv₂ (T n) (S.D n h) ≤ klOpt (S.D n) (T n) + 1 / (ϵ n : ℝ)) := by
      rintro _ rfl A' hA'
      exact claim4_9_uniform_log_likelihood_transfer (S.D n) (T n) (m.pos n) (ϵ.pos n) (δ.pos n)
        hlower_n A' hA'
    refine hcast (t n) ht_val (unflattenSolver S t A n) fun xs => ?_
    set y : BitStr (t n * S.outLen n) := flattenBitSamples (t n) (S.outLen n) xs
    have hprob_eq : ∀ a : BitStr n,
        ((lemma4_8_productSampler S t).D n a).prob y = (iidDist (S.D n a) (t n)).prob xs := by
      intro a
      change (mapDist (flattenBitSamples (t n) (S.outLen n)) (iidDist (S.D n a) (t n))).prob y =
        (iidDist (S.D n a) (t n)).prob xs
      rw [prob_mapDist]
      rw [Finset.sum_eq_single xs]
      · simp [y]
      · intro xs' _ hne
        have : flattenBitSamples (t n) (S.outLen n) xs' ≠ y := fun heq =>
          hne ((flattenBitSamples (t n) (S.outLen n)).injective heq)
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hy_pos : ∃ a : BitStr n, 0 < ((lemma4_8_productSampler S t).D n a).prob y := by
      refine ⟨fun _ => false, ?_⟩
      rw [hprob_eq]
      exact show 0 < ∏ i : Fin (t n), (S.D n (fun _ => false)).prob (xs i) from
        Finset.prod_pos fun i _ => hhard.1 n (fun _ => false) (xs i)
    have hlt := hsolve_n y hy_pos
    have h2δ : 1 - 1 / (((PosPoly.scale 2 (by norm_num) δ) n : ℕ) : ℝ) = 1 - 1 / (2 * (δ n : ℝ)) := by
      simp [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
    rw [h2δ] at hlt
    have hmono :
        qmleSuccess (lemma4_8_productSampler S t) (PosPoly.scale 2 (by norm_num) ϵ) A n y ≤
          qmleSuccessFactor (fun a => iidDist (S.D n a) (t n)) (unflattenSolver S t A n)
            ((2 : ℝ) ^ ((t n : ℝ) / (2 * (ϵ n : ℝ)))) xs := by
      unfold qmleSuccess qmleSuccessFactor unflattenSolver
      refine eventProb_filter_mono (A n y) fun h hh => ?_
      intro a
      have hha := hh a
      rw [hprob_eq a, hprob_eq h] at hha
      have h2ϵ : 1 / (((PosPoly.scale 2 (by norm_num) ϵ) n : ℕ) : ℝ) ≤ (t n : ℝ) / (2 * (ϵ n : ℝ)) := by
        have hcast2 : (((PosPoly.scale 2 (by norm_num) ϵ) n : ℕ) : ℝ) = 2 * (ϵ n : ℝ) := by
          simp [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
        rw [hcast2]
        exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (t.pos n)) (by positivity)
      have hpow_le : (2 : ℝ) ^ (1 / (((PosPoly.scale 2 (by norm_num) ϵ) n : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ ((t n : ℝ) / (2 * (ϵ n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2ϵ
      have hnn : 0 ≤ (iidDist (S.D n h) (t n)).prob xs := (iidDist _ _).nonneg xs
      exact le_trans hha (mul_le_mul_of_nonneg_right hpow_le hnn)
    exact le_trans (le_of_lt hlt) hmono
  linarith

/-- **Remark 4.3 (`ioBQP` / eventually variant of Lemma 4.8)**. -/
theorem remark4_3_ae_kl_agnostic_to_qmle (S : KeyedSampler) (ϵ δ m : PosPoly)
    (hbound : S.HasMinNonzeroBound m)
    (LearnerClass : ∀ t : PosPoly,
      ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop))
    (SolverClass :
      (∀ n, BitStr ((lemma4_8_productSampler S (lemma4_8_samplePoly m ϵ δ)).outLen n) → FinDist (BitStr n)) → Prop)
    (hclosure : ∀ A, SolverClass A → LearnerClass (lemma4_8_samplePoly m ϵ δ) (unflattenSolver S (lemma4_8_samplePoly m ϵ δ) A))
    (hhard : S.KLAgnosticHardAE LearnerClass ϵ δ) :
    (lemma4_8_productSampler S (lemma4_8_samplePoly m ϵ δ)).QMLEHardAE SolverClass
      (PosPoly.scale 2 (by norm_num) ϵ) (PosPoly.scale 2 (by norm_num) δ) := by
  classical
  set t := lemma4_8_samplePoly m ϵ δ
  intro A hA
  by_contra hnot
  rw [not_eventuallyAtTop_iff] at hnot
  obtain ⟨T, hT_ev⟩ := hhard.2 t (unflattenSolver S t A) (hclosure A hA)
  have hio := infinitelyOften_and_eventuallyAtTop hnot hT_ev
  obtain ⟨n, _, hsolve_n, hT_fail⟩ := hio 0
  push Not at hsolve_n
  have hlower_n : ∀ (z : BitStr n) (x : BitStr (S.outLen n)),
      (2 : ℝ) ^ (-(m n : ℝ)) ≤ (S.D n z).prob x := fun z x =>
    hbound.2 n z x (hhard.1 n z x)
  have ht_val : t n = 1000 * (m n) ^ 2 * (ϵ n) ^ 2 * (n + 1 + (2 * δ n + 1)) := by
    simp [t, lemma4_8_samplePoly, PosPoly.scale, PosPoly.const, PosPoly.mul, PosPoly.pow,
      PosPoly.add, PosPoly.idSucc, mul_assoc]
  have hclaim : 1 - 1 / (δ n : ℝ) < klAgnosticSuccess S t ϵ (unflattenSolver S t A) T n := by
    have hcast : ∀ (k : ℕ) (hk : k = 1000 * (m n) ^ 2 * (ϵ n) ^ 2 * (n + 1 + (2 * δ n + 1))),
        ∀ (A' : (Fin k → BitStr (S.outLen n)) → FinDist (BitStr n)),
        (∀ xs, 1 - 1 / (2 * (δ n : ℝ)) ≤
          qmleSuccessFactor (fun a => iidDist (S.D n a) k) A'
            ((2 : ℝ) ^ ((k : ℝ) / (2 * (ϵ n : ℝ)))) xs) →
        1 - 1 / (δ n : ℝ) <
          (iidDist (T n) k).expect fun xs =>
            eventProb (A' xs)
              (Finset.univ.filter fun h => klDiv₂ (T n) (S.D n h) ≤ klOpt (S.D n) (T n) + 1 / (ϵ n : ℝ)) := by
      rintro _ rfl A' hA'
      exact claim4_9_uniform_log_likelihood_transfer (S.D n) (T n) (m.pos n) (ϵ.pos n) (δ.pos n)
        hlower_n A' hA'
    refine hcast (t n) ht_val (unflattenSolver S t A n) fun xs => ?_
    set y : BitStr (t n * S.outLen n) := flattenBitSamples (t n) (S.outLen n) xs
    have hprob_eq : ∀ a : BitStr n,
        ((lemma4_8_productSampler S t).D n a).prob y = (iidDist (S.D n a) (t n)).prob xs := by
      intro a
      change (mapDist (flattenBitSamples (t n) (S.outLen n)) (iidDist (S.D n a) (t n))).prob y =
        (iidDist (S.D n a) (t n)).prob xs
      rw [prob_mapDist]
      rw [Finset.sum_eq_single xs]
      · simp [y]
      · intro xs' _ hne
        have : flattenBitSamples (t n) (S.outLen n) xs' ≠ y := fun heq =>
          hne ((flattenBitSamples (t n) (S.outLen n)).injective heq)
        simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hy_pos : ∃ a : BitStr n, 0 < ((lemma4_8_productSampler S t).D n a).prob y := by
      refine ⟨fun _ => false, ?_⟩
      rw [hprob_eq]
      exact show 0 < ∏ i : Fin (t n), (S.D n (fun _ => false)).prob (xs i) from
        Finset.prod_pos fun i _ => hhard.1 n (fun _ => false) (xs i)
    have hlt := hsolve_n y hy_pos
    have h2δ : 1 - 1 / (((PosPoly.scale 2 (by norm_num) δ) n : ℕ) : ℝ) = 1 - 1 / (2 * (δ n : ℝ)) := by
      simp [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
    rw [h2δ] at hlt
    have hmono :
        qmleSuccess (lemma4_8_productSampler S t) (PosPoly.scale 2 (by norm_num) ϵ) A n y ≤
          qmleSuccessFactor (fun a => iidDist (S.D n a) (t n)) (unflattenSolver S t A n)
            ((2 : ℝ) ^ ((t n : ℝ) / (2 * (ϵ n : ℝ)))) xs := by
      unfold qmleSuccess qmleSuccessFactor unflattenSolver
      refine eventProb_filter_mono (A n y) fun h hh => ?_
      intro a
      have hha := hh a
      rw [hprob_eq a, hprob_eq h] at hha
      have h2ϵ : 1 / (((PosPoly.scale 2 (by norm_num) ϵ) n : ℕ) : ℝ) ≤ (t n : ℝ) / (2 * (ϵ n : ℝ)) := by
        have hcast2 : (((PosPoly.scale 2 (by norm_num) ϵ) n : ℕ) : ℝ) = 2 * (ϵ n : ℝ) := by
          simp [PosPoly.scale, PosPoly.const, PosPoly.mul, Nat.cast_mul]
        rw [hcast2]
        exact div_le_div_of_nonneg_right (Nat.one_le_cast.mpr (t.pos n)) (by positivity)
      have hpow_le : (2 : ℝ) ^ (1 / (((PosPoly.scale 2 (by norm_num) ϵ) n : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ ((t n : ℝ) / (2 * (ϵ n : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h2ϵ
      have hnn : 0 ≤ (iidDist (S.D n h) (t n)).prob xs := (iidDist _ _).nonneg xs
      exact le_trans hha (mul_le_mul_of_nonneg_right hpow_le hnn)
    exact le_trans (le_of_lt hlt) hmono
  linarith

/-! ## Theorem 4.4, Remark 4.3 (`ioBQP`), and Theorem 4.12 (Classical three-way equivalence) -/

/-- Abstract uniform computational model for Section 4 (instantiated with QPT / `PostBQP = PP` /
`BQP` for Theorem 4.4 and Remark 4.3, and with PPT / `BPP_path ⊇ NP` / `BPP` for Theorem 4.12). -/
structure Section4Model where
  IsEffSampler : KeyedSampler → Prop
  IsEffLearner : ∀ (S : KeyedSampler) (t : PosPoly),
    ((∀ n, (Fin (t n) → BitStr (S.outLen n)) → FinDist (BitStr n)) → Prop)
  IsEffSolver : ∀ (S : KeyedSampler),
    ((∀ n, BitStr (S.outLen n) → FinDist (BitStr n)) → Prop)
  IsEffPostBQP : PostBQPAlg → Prop
  IsEffDecider : (∀ n, BitStr n → FinDist Bool) → Prop
  /-- Every efficient sampler has a polynomial lower bound `2^{-m(n)}` on nonzero probabilities
  (Section 4, Eq. (150)). -/
  sampler_min_nonzero : ∀ S, IsEffSampler S → ∃ m : PosPoly, S.HasMinNonzeroBound m
  /-- Lemma 4.5 closure: `B` efficient ⇒ `postBQPToSampler B` efficient, and `qmleToDecider A`
  is an efficient decider for every efficient QMLE solver `A`. -/
  lemma4_5_eff : ∀ B, IsEffPostBQP B → IsEffSampler (postBQPToSampler B)
  lemma4_5_decider : ∀ B A,
    IsEffSolver (postBQPToSampler B) A → IsEffDecider (qmleToDecider A)
  /-- Lemma 4.7 closure: smoothing preserves sampler efficiency, and `repeatSampleSolver` maps
  efficient learners to efficient QMLE solvers. -/
  lemma4_7_eff : ∀ S ϵ m (hpm : ∀ n, S.outLen n ≤ m n),
    IsEffSampler S → IsEffSampler (lemma4_7_smoothedSampler S ϵ m hpm)
  lemma4_7_solver : ∀ S ϵ m (hpm : ∀ n, S.outLen n ≤ m n) t A,
    IsEffLearner (lemma4_7_smoothedSampler S ϵ m hpm) t A →
    IsEffSolver S (repeatSampleSolver t A)
  /-- Lemma 4.8 closure: `t`-fold product preserves sampler efficiency, and `unflattenSolver` maps
  efficient product QMLE solvers to efficient `t`-sample learners. -/
  lemma4_8_eff : ∀ S t, IsEffSampler S → IsEffSampler (lemma4_8_productSampler S t)
  lemma4_8_learner : ∀ S t A,
    IsEffSolver (lemma4_8_productSampler S t) A →
    IsEffLearner S t (unflattenSolver S t A)

/-- Language class decided by efficient `PostBQP` algorithms (`PP = PostBQP` in Theorem 4.4;
`BPP_path ⊇ NP` in Theorem 4.12). -/
def Section4Model.InPostClass (M : Section4Model) (L : BitLang) : Prop :=
  ∃ B : PostBQPAlg, M.IsEffPostBQP B ∧ PostBQPDecides B L

/-- Language class decided eventually by efficient deciders (`BQP` in Theorem 4.4; `BPP` in
Theorem 4.12). -/
def Section4Model.InBaseClass (M : Section4Model) (L : BitLang) : Prop :=
  ∃ A, M.IsEffDecider A ∧ DecidesEventually A L

/-- Infinitely-often language class (`ioBQP` in Remark 4.3). -/
def Section4Model.InIOBaseClass (M : Section4Model) (L : BitLang) : Prop :=
  ∃ A, M.IsEffDecider A ∧ DecidesInfinitelyOften A L

/-- Existence of KL-agnostic distribution learning hardness in model `M` (Definitions 4.1 & 4.10). -/
def Section4Model.ExistsKLAgnosticHard (M : Section4Model) : Prop :=
  ∃ (S : KeyedSampler) (ϵ δ : PosPoly), M.IsEffSampler S ∧ S.KLAgnosticHard (M.IsEffLearner S) ϵ δ

/-- Existence of worst-case QMLE hardness in model `M` (Definitions 4.2 & 4.11). -/
def Section4Model.ExistsQMLEHard (M : Section4Model) : Prop :=
  ∃ (S : KeyedSampler) (ϵ δ : PosPoly), M.IsEffSampler S ∧ S.QMLEHard (M.IsEffSolver S) ϵ δ

/-- Remark 4.3 all-sufficiently-large variants. -/
def Section4Model.ExistsKLAgnosticHardAE (M : Section4Model) : Prop :=
  ∃ (S : KeyedSampler) (ϵ δ : PosPoly), M.IsEffSampler S ∧ S.KLAgnosticHardAE (M.IsEffLearner S) ϵ δ

def Section4Model.ExistsQMLEHardAE (M : Section4Model) : Prop :=
  ∃ (S : KeyedSampler) (ϵ δ : PosPoly), M.IsEffSampler S ∧ S.QMLEHardAE (M.IsEffSolver S) ϵ δ

/-- **Theorem 4.4 (Three-way equivalence with the infinitely-often convention of Remark 4.3)**:
Combining our proved Lemmas 4.5, 4.7, and 4.8 with Lemma 4.6 (`[HH24]`: `PostClass ⊆ BaseClass →
¬ ExistsQMLEHard`), the following three conditions are equivalent:
1. `∃ L, M.InPostClass L ∧ ¬ M.InBaseClass L` (`PP ≠ BQP`),
2. `M.ExistsKLAgnosticHard` (hardness of agnostic QDL w.r.t. KL divergence),
3. `M.ExistsQMLEHard` (worst-case hardness of QMLE). -/
theorem theorem4_4_pp_ne_bqp_iff_kl_agnostic_iff_qmle (M : Section4Model)
    (hlemma4_6 : (∀ L, M.InPostClass L → M.InBaseClass L) → ¬ M.ExistsQMLEHard) :
    ((∃ L, M.InPostClass L ∧ ¬ M.InBaseClass L) ↔ M.ExistsKLAgnosticHard) ∧
    (M.ExistsKLAgnosticHard ↔ M.ExistsQMLEHard) := by
  have h1to3 : (∃ L, M.InPostClass L ∧ ¬ M.InBaseClass L) → M.ExistsQMLEHard := by
    rintro ⟨L, ⟨B, hBeff, hBdec⟩, hnotBase⟩
    refine ⟨postBQPToSampler B, PosPoly.const 1 le_rfl, PosPoly.const 6 (by norm_num),
      M.lemma4_5_eff B hBeff, ?_⟩
    exact lemma4_5_pp_ne_bqp_implies_qmle_hardness B L hBdec (M.IsEffSolver (postBQPToSampler B))
      (fun A hA hdec => hnotBase ⟨qmleToDecider A, M.lemma4_5_decider B A hA, hdec⟩)
  have h3to1 : M.ExistsQMLEHard → ∃ L, M.InPostClass L ∧ ¬ M.InBaseClass L := by
    intro hqmle
    by_contra hall
    push Not at hall
    exact hlemma4_6 hall hqmle
  have h3to2 : M.ExistsQMLEHard → M.ExistsKLAgnosticHard := by
    rintro ⟨S, ϵ, δ, hSeff, hhard⟩
    obtain ⟨m, hm⟩ := M.sampler_min_nonzero S hSeff
    refine ⟨lemma4_7_smoothedSampler S ϵ m hm.1, PosPoly.scale 2 (by norm_num) ϵ, δ,
      M.lemma4_7_eff S ϵ m hm.1 hSeff, ?_⟩
    exact lemma4_7_qmle_to_kl_agnostic S ϵ δ m hm (M.IsEffSolver S)
      (M.IsEffLearner (lemma4_7_smoothedSampler S ϵ m hm.1))
      (fun t A hA => M.lemma4_7_solver S ϵ m hm.1 t A hA) hhard
  have h2to3 : M.ExistsKLAgnosticHard → M.ExistsQMLEHard := by
    rintro ⟨S, ϵ, δ, hSeff, hhard⟩
    obtain ⟨m, hm⟩ := M.sampler_min_nonzero S hSeff
    set t := lemma4_8_samplePoly m ϵ δ
    refine ⟨lemma4_8_productSampler S t, PosPoly.scale 2 (by norm_num) ϵ,
      PosPoly.scale 2 (by norm_num) δ, M.lemma4_8_eff S t hSeff, ?_⟩
    exact lemma4_8_kl_agnostic_to_qmle S ϵ δ m hm (M.IsEffLearner S)
      (M.IsEffSolver (lemma4_8_productSampler S t))
      (fun A hA => M.lemma4_8_learner S t A hA) hhard
  exact ⟨⟨fun h1 => h3to2 (h1to3 h1), fun h2 => h3to1 (h2to3 h2)⟩, ⟨h2to3, h3to2⟩⟩

/-- **Remark 4.3 (`ioBQP` three-way equivalence)**: replacing "infinitely many `n`" by "all
sufficiently large `n`" yields the exact equivalence between `PP ⊈ ioBQP`, all-sufficiently-large
KL-agnostic hardness, and all-sufficiently-large worst-case QMLE hardness. -/
theorem remark4_3_ioBQP_three_way_equiv (M : Section4Model)
    (hlemma4_6_io : (∀ L, M.InPostClass L → M.InIOBaseClass L) → ¬ M.ExistsQMLEHardAE) :
    ((∃ L, M.InPostClass L ∧ ¬ M.InIOBaseClass L) ↔ M.ExistsKLAgnosticHardAE) ∧
    (M.ExistsKLAgnosticHardAE ↔ M.ExistsQMLEHardAE) := by
  have h1to3 : (∃ L, M.InPostClass L ∧ ¬ M.InIOBaseClass L) → M.ExistsQMLEHardAE := by
    rintro ⟨L, ⟨B, hBeff, hBdec⟩, hnotIO⟩
    refine ⟨postBQPToSampler B, PosPoly.const 1 le_rfl, PosPoly.const 6 (by norm_num),
      M.lemma4_5_eff B hBeff, ?_⟩
    exact remark4_3_pp_ne_iobqp_implies_ae_qmle_hardness B L hBdec (M.IsEffSolver (postBQPToSampler B))
      (fun A hA hdec => hnotIO ⟨qmleToDecider A, M.lemma4_5_decider B A hA, hdec⟩)
  have h3to1 : M.ExistsQMLEHardAE → ∃ L, M.InPostClass L ∧ ¬ M.InIOBaseClass L := by
    intro hqmle
    by_contra hall
    push Not at hall
    exact hlemma4_6_io hall hqmle
  have h3to2 : M.ExistsQMLEHardAE → M.ExistsKLAgnosticHardAE := by
    rintro ⟨S, ϵ, δ, hSeff, hhard⟩
    obtain ⟨m, hm⟩ := M.sampler_min_nonzero S hSeff
    refine ⟨lemma4_7_smoothedSampler S ϵ m hm.1, PosPoly.scale 2 (by norm_num) ϵ, δ,
      M.lemma4_7_eff S ϵ m hm.1 hSeff, ?_⟩
    exact remark4_3_ae_qmle_to_kl_agnostic S ϵ δ m hm (M.IsEffSolver S)
      (M.IsEffLearner (lemma4_7_smoothedSampler S ϵ m hm.1))
      (fun t A hA => M.lemma4_7_solver S ϵ m hm.1 t A hA) hhard
  have h2to3 : M.ExistsKLAgnosticHardAE → M.ExistsQMLEHardAE := by
    rintro ⟨S, ϵ, δ, hSeff, hhard⟩
    obtain ⟨m, hm⟩ := M.sampler_min_nonzero S hSeff
    set t := lemma4_8_samplePoly m ϵ δ
    refine ⟨lemma4_8_productSampler S t, PosPoly.scale 2 (by norm_num) ϵ,
      PosPoly.scale 2 (by norm_num) δ, M.lemma4_8_eff S t hSeff, ?_⟩
    exact remark4_3_ae_kl_agnostic_to_qmle S ϵ δ m hm (M.IsEffLearner S)
      (M.IsEffSolver (lemma4_8_productSampler S t))
      (fun A hA => M.lemma4_8_learner S t A hA) hhard
  exact ⟨⟨fun h1 => h3to2 (h1to3 h1), fun h2 => h3to1 (h2to3 h2)⟩, ⟨h2to3, h3to2⟩⟩

/-- **Theorem 4.12 (Classical three-way equivalence)**: instantiating `Section4Model` on PPT
algorithms (`InPostClass = BPP_path`, `InBaseClass = BPP`), combining `NP ⊆ BPP_path` and
Stockmeyer's approximate counting (`NP ⊆ BPP → ¬ ExistsClassicalMLEHard`) gives the three-way
equivalence `NP ⊈ BPP ↔ Agnostic Classical KL DL Hardness ↔ Worst-Case Classical MLE Hardness`. -/
theorem theorem4_12_classical_three_way_equiv (M : Section4Model)
    (InNP : BitLang → Prop)
    (hNP_sub_BPPpath : ∀ L, InNP L → M.InPostClass L)
    (hStockmeyer : (∀ L, InNP L → M.InBaseClass L) → ¬ M.ExistsQMLEHard) :
    ((∃ L, InNP L ∧ ¬ M.InBaseClass L) ↔ M.ExistsKLAgnosticHard) ∧
    (M.ExistsKLAgnosticHard ↔ M.ExistsQMLEHard) := by
  have h44 := theorem4_4_pp_ne_bqp_iff_kl_agnostic_iff_qmle M
    (fun hpost => hStockmeyer (fun L hL => hpost L (hNP_sub_BPPpath L hL)))
  refine ⟨⟨?_, ?_⟩, h44.2⟩
  · rintro ⟨L, hLNP, hLnot⟩
    exact h44.1.mp ⟨L, hNP_sub_BPPpath L hLNP, hLnot⟩
  · intro hkl
    have hqmle := h44.2.mp hkl
    by_contra hall
    push Not at hall
    exact hStockmeyer hall hqmle

end QatlibQuantumMachineLearning.Papers.QDistHard25

