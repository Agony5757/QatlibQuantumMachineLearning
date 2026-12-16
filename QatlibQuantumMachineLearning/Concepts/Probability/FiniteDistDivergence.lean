module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FinDistTV
public import QatlibQuantumMachineLearning.Concepts.Probability.PositiveDeficit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Finite-distribution divergences, Scheffé sets, and Pinsker's inequality

Extends `Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist` and `tvDist` with reusable
information-theoretic primitives for quantum machine learning and distribution learning:
- Event probabilities `eventProb`, sharp 1-Lipschitz total variation bounds, metric axioms
  (`tvDist_nonneg`, `tvDist_self`, `tvDist_comm`, `tvDist_triangle`, `tvDist_le_one`), and
  exact Scheffé set attainment (`eventProb_scheffeSet_sub_eq_tvDist`);
- Joint (`FinDist.joint`), product (`FinDist.prod`), and Bernoulli (`FinDist.bernoulli`)
  finite distributions, with exact conditional expectation decomposition of joint TV distance
  (`tvDist_joint_eq_expect`) and subadditivity on products (`tvDist_prod_le`);
- Kullback–Leibler divergence `klDiv`, cross-entropy `crossEntropy`, log-likelihood gap
  identity (`klDiv_sub_eq_logLikelihood_gap`), Gibbs' inequality (`klDiv_nonneg`), binary
  data-processing inequality, and **Pinsker's inequality** (`two_mul_tvDist_sq_le_klDiv`).
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Concepts.Probability

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open scoped BigOperators

/-! ## Event probabilities, metric axioms, and Scheffé sets -/

/-- Event probability `p(S) = ∑ x ∈ S, p.prob x` for a finite distribution `p`. -/
def eventProb {X : Type*} [Fintype X] (p : FinDist X) (S : Finset X) : ℝ :=
  ∑ x ∈ S, p.prob x

/-- Event probabilities lie in `[0, 1]`. -/
theorem eventProb_nonneg {X : Type*} [Fintype X] (p : FinDist X) (S : Finset X) :
    0 ≤ eventProb p S :=
  Finset.sum_nonneg fun x _ => p.nonneg x

/-- Event probabilities are at most `1`. -/
theorem eventProb_le_one {X : Type*} [Fintype X] (p : FinDist X) (S : Finset X) :
    eventProb p S ≤ 1 := by
  unfold eventProb
  calc
    ∑ x ∈ S, p.prob x ≤ ∑ x : X, p.prob x :=
      Finset.sum_le_univ_sum_of_nonneg (fun x => p.nonneg x)
    _ = 1 := p.sum_one

/-- Complementary event probability identity `p(S) + p(Sᶜ) = 1`. -/
theorem eventProb_add_compl {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (S : Finset X) :
    eventProb p S + eventProb p Sᶜ = 1 := by
  unfold eventProb
  rw [Finset.sum_add_sum_compl, p.sum_one]

/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {X : Type*} [Fintype X] [DecidableEq X] (p q : FinDist X) :
    0 ≤ tvDist p q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Total variation distance to itself vanishes. -/
theorem tvDist_self {X : Type*} [Fintype X] [DecidableEq X] (p : FinDist X) :
    tvDist p p = 0 := by
  unfold tvDist
  simp

/-- Symmetry of total variation distance. -/
theorem tvDist_comm {X : Type*} [Fintype X] [DecidableEq X] (p q : FinDist X) :
    tvDist p q = tvDist q p := by
  unfold tvDist
  congr 1
  exact Finset.sum_congr rfl fun x _ => abs_sub_comm (p.prob x) (q.prob x)

/-- Triangle inequality for total variation distance. -/
theorem tvDist_triangle {X : Type*} [Fintype X] [DecidableEq X] (p q r : FinDist X) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  unfold tvDist
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun x _ => abs_sub_le (p.prob x) (q.prob x) (r.prob x)

/-- Total variation distance is at most `1`. -/
theorem tvDist_le_one {X : Type*} [Fintype X] [DecidableEq X] (p q : FinDist X) :
    tvDist p q ≤ 1 := by
  unfold tvDist
  have hsum : ∑ x : X, |p.prob x - q.prob x| ≤ 2 := by
    calc
      ∑ x : X, |p.prob x - q.prob x|
        ≤ ∑ x : X, (p.prob x + q.prob x) := by
            refine Finset.sum_le_sum fun x _ => ?_
            have h := abs_sub (p.prob x) (q.prob x)
            rwa [abs_of_nonneg (p.nonneg x), abs_of_nonneg (q.nonneg x)] at h
      _ = (∑ x : X, p.prob x) + (∑ x : X, q.prob x) := Finset.sum_add_distrib
      _ = 2 := by rw [p.sum_one, q.sum_one]; norm_num
  linarith

/-- Total variation equals the sum of positive mass deficits `∑ x, max 0 (p x - q x)`. -/
theorem tvDist_eq_sum_pos_deficit {X : Type*} [Fintype X] [DecidableEq X] (p q : FinDist X) :
    tvDist p q = ∑ x : X, max 0 (p.prob x - q.prob x) := by
  have h := half_abs_mass_sub_eq_positive_deficit p q
  unfold tvDist
  linarith

/-- Sharp event-difference bound: `|p(S) - q(S)| ≤ tvDist p q` for every event `S`. -/
theorem abs_eventProb_sub_le_tvDist {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (S : Finset X) :
    |eventProb p S - eventProb q S| ≤ tvDist p q := by
  have hone : ∀ (a b : FinDist X), eventProb a S - eventProb b S ≤ tvDist a b := by
    intro a b
    rw [tvDist_eq_sum_pos_deficit]
    unfold eventProb
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ x ∈ S, (a.prob x - b.prob x)
        ≤ ∑ x ∈ S, max 0 (a.prob x - b.prob x) :=
            Finset.sum_le_sum fun x _ => le_max_right _ _
      _ ≤ ∑ x : X, max 0 (a.prob x - b.prob x) :=
            Finset.sum_le_univ_sum_of_nonneg fun x => le_max_left _ _
  rw [abs_le]
  constructor
  · have h := hone q p
    rw [tvDist_comm] at h
    linarith
  · exact hone p q

/-- Scheffé set `S(p, q) = {x | q(x) ≤ p(x)}` witnessing the total variation distance. -/
noncomputable def scheffeSet {X : Type*} [Fintype X] (p q : FinDist X) : Finset X :=
  by classical exact Finset.univ.filter fun x => q.prob x ≤ p.prob x

/-- Exact Scheffé attainment identity: `p(S(p, q)) - q(S(p, q)) = tvDist p q`. -/
theorem eventProb_scheffeSet_sub_eq_tvDist {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) :
    eventProb p (scheffeSet p q) - eventProb q (scheffeSet p q) = tvDist p q := by
  classical
  rw [tvDist_eq_sum_pos_deficit]
  unfold eventProb scheffeSet
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : q.prob x ≤ p.prob x
  · simp [h]
  · simp [h, max_eq_left (by linarith : p.prob x - q.prob x ≤ 0)]

/-- Sharp `[0, 1]`-test expectation bound: `|E_p[f] - E_q[f]| ≤ tvDist p q`. -/
theorem abs_expect_sub_le_tvDist {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    |p.expect f - q.expect f| ≤ tvDist p q := by
  have hone : ∀ (a b : FinDist X), a.expect f - b.expect f ≤ tvDist a b := by
    intro a b
    rw [tvDist_eq_sum_pos_deficit]
    unfold expect
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hsub : a.prob x * f x - b.prob x * f x = (a.prob x - b.prob x) * f x := by ring
    rw [hsub]
    by_cases h : 0 ≤ a.prob x - b.prob x
    · rw [max_eq_right h]
      exact mul_le_of_le_one_right h (hf1 x)
    · rw [max_eq_left (le_of_not_ge h)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hf0 x)
  rw [abs_le]
  constructor
  · have h := hone q p
    rw [tvDist_comm] at h
    linarith
  · exact hone p q

/-- Markov's inequality for nonnegative observables on a finite distribution. -/
theorem markov_finDist {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) {δ : ℝ} (hδ : 0 < δ) :
    eventProb p (Finset.univ.filter fun x => δ ≤ f x) ≤ p.expect f / δ := by
  rw [le_div_iff₀ hδ]
  unfold eventProb expect
  rw [Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h : δ ≤ f x
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left h (p.nonneg x)
  · simp only [h, ↓reduceIte]
    exact mul_nonneg (p.nonneg x) (hf x)

/-! ## Joint, product, and Bernoulli finite distributions -/

/-- Joint distribution `(x, y) ↦ p(x) · cond(x)(y)` on `X × Y`. -/
def jointDist {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (cond : X → FinDist Y) : FinDist (X × Y) where
  prob xy := p.prob xy.1 * (cond xy.1).prob xy.2
  nonneg xy := mul_nonneg (p.nonneg xy.1) ((cond xy.1).nonneg xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (cond _).sum_one, mul_one]
    exact p.sum_one

/-- Product distribution `(x, y) ↦ p(x) · q(y)` on `X × Y`. -/
def prodDist {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (q : FinDist Y) : FinDist (X × Y) :=
  jointDist p (fun _ => q)

/-- Exact conditional expectation identity for the TV distance between two joint distributions
with a shared marginal `p`. -/
theorem tvDist_jointDist_eq_expect {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (p : FinDist X) (c₁ c₂ : X → FinDist Y) :
    tvDist (jointDist p c₁) (jointDist p c₂) = p.expect (fun x => tvDist (c₁ x) (c₂ x)) := by
  unfold tvDist jointDist expect
  simp only
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfac : ∀ y : Y, |p.prob x * (c₁ x).prob y - p.prob x * (c₂ x).prob y| =
      p.prob x * |(c₁ x).prob y - (c₂ x).prob y| := by
    intro y
    rw [← mul_sub, abs_mul, abs_of_nonneg (p.nonneg x)]
  simp_rw [hfac, ← Finset.mul_sum]
  ring

/-- Subadditivity of total variation distance on product distributions:
`TV(p₁ ⊗ q₁, p₂ ⊗ q₂) ≤ TV(p₁, p₂) + TV(q₁, q₂)`. -/
theorem tvDist_prodDist_le {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (p₁ p₂ : FinDist X) (q₁ q₂ : FinDist Y) :
    tvDist (prodDist p₁ q₁) (prodDist p₂ q₂) ≤ tvDist p₁ p₂ + tvDist q₁ q₂ := by
  have h1 : tvDist (prodDist p₁ q₁) (prodDist p₁ q₂) = tvDist q₁ q₂ := by
    unfold prodDist
    rw [tvDist_jointDist_eq_expect]
    unfold expect
    rw [← Finset.sum_mul, p₁.sum_one, one_mul]
  have h2 : tvDist (prodDist p₁ q₂) (prodDist p₂ q₂) = tvDist p₁ p₂ := by
    unfold tvDist prodDist jointDist
    simp only
    rw [Fintype.sum_prod_type]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfac : ∀ y : Y, |p₁.prob x * q₂.prob y - p₂.prob x * q₂.prob y| =
        |p₁.prob x - p₂.prob x| * q₂.prob y := by
      intro y
      rw [← sub_mul, abs_mul, abs_of_nonneg (q₂.nonneg y)]
    simp_rw [hfac, ← Finset.mul_sum, q₂.sum_one, mul_one]
  calc
    tvDist (prodDist p₁ q₁) (prodDist p₂ q₂)
      ≤ tvDist (prodDist p₁ q₁) (prodDist p₁ q₂) +
        tvDist (prodDist p₁ q₂) (prodDist p₂ q₂) := tvDist_triangle _ _ _
    _ = tvDist p₁ p₂ + tvDist q₁ q₂ := by rw [h1, h2]; ring

/-- `t`-fold i.i.d. product distribution `p^{⊗ t}` on `Fin t → X`. -/
def iidDist {X : Type*} [Fintype X] (p : FinDist X) (t : ℕ) : FinDist (Fin t → X) where
  prob xs := ∏ i : Fin t, p.prob (xs i)
  nonneg xs := Finset.prod_nonneg fun i _ => p.nonneg (xs i)
  sum_one := by
    have h := Fintype.prod_sum (fun (_ : Fin t) (x : X) => p.prob x)
    simp only [p.sum_one, Finset.prod_const_one] at h
    exact h.symm

/-- Subadditivity of total variation for `t` i.i.d. samples: `TV(p^{⊗t}, q^{⊗t}) ≤ t · TV(p, q)`. -/
theorem tvDist_iidDist_le {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (t : ℕ) :
    tvDist (iidDist p t) (iidDist q t) ≤ (t : ℝ) * tvDist p q := by
  induction t with
  | zero =>
      unfold tvDist iidDist
      simp
  | succ t ih =>
      let e : (Fin (t + 1) → X) ≃ X × (Fin t → X) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun xy => Fin.cons xy.1 xy.2
          left_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp
          right_inv := fun ⟨a, b⟩ => by ext <;> simp }
      have htv_eq : tvDist (iidDist p (t + 1)) (iidDist q (t + 1)) =
          tvDist (prodDist p (iidDist p t)) (prodDist q (iidDist q t)) := by
        unfold tvDist prodDist jointDist iidDist
        simp only
        congr 1
        refine Fintype.sum_equiv e _ _ fun f => ?_
        simp [e, Fin.prod_univ_succ]
      rw [htv_eq]
      calc
        tvDist (prodDist p (iidDist p t)) (prodDist q (iidDist q t))
          ≤ tvDist p q + tvDist (iidDist p t) (iidDist q t) := tvDist_prodDist_le _ _ _ _
        _ ≤ tvDist p q + (t : ℝ) * tvDist p q := add_le_add le_rfl ih
        _ = ((t + 1 : ℕ) : ℝ) * tvDist p q := by push_cast; ring

/-- Bernoulli distribution on `Bool` with `Pr[true] = r` and `Pr[false] = 1 - r`. -/
def bernoulliDist (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : FinDist Bool where
  prob b := if b then r else 1 - r
  nonneg b := by cases b <;> simp <;> linarith
  sum_one := by simp

/-! ## Kullback–Leibler divergence, Gibbs' inequality, and Pinsker's inequality -/

/-- Kullback–Leibler divergence `KL(p ‖ q) = ∑_{p(x) > 0} p(x) log(p(x) / q(x))` (natural log). -/
noncomputable def klDiv {X : Type*} [Fintype X] (p q : FinDist X) : ℝ :=
  ∑ x : X, if p.prob x = 0 then 0 else p.prob x * Real.log (p.prob x / q.prob x)

/-- Expected log-likelihood `L(p, q) = ∑_{p(x) > 0} p(x) log(q(x))`. -/
noncomputable def expectedLogLikelihood {X : Type*} [Fintype X] (p q : FinDist X) : ℝ :=
  ∑ x : X, if p.prob x = 0 then 0 else p.prob x * Real.log (q.prob x)

/-- Shannon entropy `H(p) = - ∑_{p(x) > 0} p(x) log(p(x))`. -/
noncomputable def shannonEntropy {X : Type*} [Fintype X] (p : FinDist X) : ℝ :=
  -expectedLogLikelihood p p

/-- `KL(p ‖ p) = 0`. -/
theorem klDiv_self {X : Type*} [Fintype X] (p : FinDist X) : klDiv p p = 0 := by
  unfold klDiv
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h : p.prob x = 0
  · simp [h]
  · simp [h]

/-- Exact relation `KL(p ‖ q) = -H(p) - L(p, q)` when `supp(p) ⊆ supp(q)`. -/
theorem klDiv_eq_neg_entropy_sub_logLikelihood {X : Type*} [Fintype X]
    (p q : FinDist X) (hsupp : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    klDiv p q = -shannonEntropy p - expectedLogLikelihood p q := by
  unfold klDiv shannonEntropy expectedLogLikelihood
  rw [neg_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : p.prob x = 0
  · simp [h]
  · have hp : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm h)
    have hq : 0 < q.prob x := hsupp x hp
    simp only [h, ↓reduceIte]
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq)]
    ring

/-- Exact KL–MLE gap identity:
`KL(p ‖ q₁) - KL(p ‖ q₂) = L(p, q₂) - L(p, q₁)` when `supp(p) ⊆ supp(q₁) ∩ supp(q₂)`. -/
theorem klDiv_sub_eq_logLikelihood_gap {X : Type*} [Fintype X]
    (p q₁ q₂ : FinDist X)
    (h1 : ∀ x, 0 < p.prob x → 0 < q₁.prob x)
    (h2 : ∀ x, 0 < p.prob x → 0 < q₂.prob x) :
    klDiv p q₁ - klDiv p q₂ = expectedLogLikelihood p q₂ - expectedLogLikelihood p q₁ := by
  rw [klDiv_eq_neg_entropy_sub_logLikelihood p q₁ h1,
    klDiv_eq_neg_entropy_sub_logLikelihood p q₂ h2]
  ring

/-- **Gibbs' inequality**: `0 ≤ KL(p ‖ q)` whenever `supp(p) ⊆ supp(q)`. -/
theorem klDiv_nonneg {X : Type*} [Fintype X] (p q : FinDist X)
    (hsupp : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    0 ≤ klDiv p q := by
  have hterm : ∀ x : X,
      p.prob x - q.prob x ≤
        if p.prob x = 0 then 0 else p.prob x * Real.log (p.prob x / q.prob x) := by
    intro x
    by_cases h : p.prob x = 0
    · simp only [h, ↓reduceIte, zero_sub]
      linarith [q.nonneg x]
    · have hp : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm h)
      have hq : 0 < q.prob x := hsupp x hp
      simp only [h, ↓reduceIte]
      have hlog : Real.log (q.prob x / p.prob x) ≤ q.prob x / p.prob x - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hq hp)
      have hmul : p.prob x * Real.log (q.prob x / p.prob x) ≤ p.prob x * (q.prob x / p.prob x - 1) :=
        mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
      have hinv : Real.log (q.prob x / p.prob x) = -Real.log (p.prob x / q.prob x) := by
        rw [← Real.log_inv, inv_div]
      have hcancel : p.prob x * (q.prob x / p.prob x - 1) = q.prob x - p.prob x := by
        field_simp [ne_of_gt hp]
      rw [hinv, hcancel] at hmul
      linarith
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self] at hsum
  exact hsum

/-- Exact conditional KL decomposition on joint distributions with a shared marginal `p`. -/
theorem klDiv_jointDist_eq_expect {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (c₁ c₂ : X → FinDist Y)
    (hsupp : ∀ x y, 0 < p.prob x → 0 < (c₁ x).prob y → 0 < (c₂ x).prob y) :
    klDiv (jointDist p c₁) (jointDist p c₂) = p.expect (fun x => klDiv (c₁ x) (c₂ x)) := by
  unfold klDiv jointDist expect
  simp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hpx : p.prob x = 0
  · simp [hpx]
  · have hpx_pos : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hpx)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hcy : (c₁ x).prob y = 0
    · simp [hcy]
    · have hcy_pos : 0 < (c₁ x).prob y := lt_of_le_of_ne ((c₁ x).nonneg y) (Ne.symm hcy)
      have h2_pos : 0 < (c₂ x).prob y := hsupp x y hpx_pos hcy_pos
      have hprod_ne : p.prob x * (c₁ x).prob y ≠ 0 := mul_ne_zero hpx hcy
      simp only [hprod_ne, hcy, ↓reduceIte]
      have hdiv : (p.prob x * (c₁ x).prob y) / (p.prob x * (c₂ x).prob y) =
          (c₁ x).prob y / (c₂ x).prob y := by
        field_simp [hpx, ne_of_gt h2_pos]
      rw [hdiv]; ring

private lemma log_sum_subset_ineq {X : Type*} [Fintype X]
    (p q : FinDist X) (S : Finset X)
    (hsupp : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    (if eventProb p S = 0 then 0
      else eventProb p S * Real.log (eventProb p S / eventProb q S)) ≤
    ∑ x ∈ S, if p.prob x = 0 then 0 else p.prob x * Real.log (p.prob x / q.prob x) := by
  by_cases ha : eventProb p S = 0
  · simp only [ha, ↓reduceIte]
    have hzero : ∀ x ∈ S, p.prob x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ => p.nonneg x).mp ha
    have hsum0 : (∑ x ∈ S, if p.prob x = 0 then 0 else p.prob x * Real.log (p.prob x / q.prob x)) = 0 :=
      Finset.sum_eq_zero fun x hx => by simp [hzero x hx]
    rw [hsum0]
  · simp only [ha, ↓reduceIte]
    have ha_pos : 0 < eventProb p S := lt_of_le_of_ne (eventProb_nonneg p S) (Ne.symm ha)
    have hnex : ∃ x ∈ S, 0 < p.prob x := by
      by_contra hall
      push Not at hall
      have h0 : eventProb p S = 0 := Finset.sum_eq_zero fun x hx =>
        le_antisymm (hall x hx) (p.nonneg x)
      exact ha h0
    obtain ⟨x₀, hx₀S, hx₀p⟩ := hnex
    have hb_pos : 0 < eventProb q S := by
      have hq0 : 0 < q.prob x₀ := hsupp x₀ hx₀p
      have hle : q.prob x₀ ≤ eventProb q S :=
        Finset.single_le_sum (f := fun x => q.prob x) (fun x _ => q.nonneg x) hx₀S
      linarith
    have hterm : ∀ x ∈ S,
        (if p.prob x = 0 then 0 else p.prob x * Real.log (eventProb p S / eventProb q S)) +
          (p.prob x - (eventProb p S / eventProb q S) * q.prob x) ≤
        (if p.prob x = 0 then 0 else p.prob x * Real.log (p.prob x / q.prob x)) := by
      intro x _
      by_cases hpx : p.prob x = 0
      · simp only [hpx, ↓reduceIte, zero_add, zero_sub]
        have : 0 ≤ (eventProb p S / eventProb q S) * q.prob x :=
          mul_nonneg (div_nonneg (le_of_lt ha_pos) (le_of_lt hb_pos)) (q.nonneg x)
        linarith
      · have hp : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hpx)
        have hq : 0 < q.prob x := hsupp x hp
        simp only [hpx, ↓reduceIte]
        have hratio_pos : 0 < (eventProb p S * q.prob x) / (eventProb q S * p.prob x) := by
          positivity
        have hlog := Real.log_le_sub_one_of_pos hratio_pos
        have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
        have hlog_eq :
            Real.log ((eventProb p S * q.prob x) / (eventProb q S * p.prob x)) =
              Real.log (eventProb p S / eventProb q S) - Real.log (p.prob x / q.prob x) := by
          have h1 : (eventProb p S * q.prob x) / (eventProb q S * p.prob x) =
              (eventProb p S / eventProb q S) / (p.prob x / q.prob x) := by
            field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hp, ne_of_gt hq]
          rw [h1, Real.log_div (ne_of_gt (div_pos ha_pos hb_pos)) (ne_of_gt (div_pos hp hq))]
        have hrhs :
            p.prob x * ((eventProb p S * q.prob x) / (eventProb q S * p.prob x) - 1) =
              (eventProb p S / eventProb q S) * q.prob x - p.prob x := by
          field_simp [ne_of_gt hp, ne_of_gt hb_pos]
        rw [hlog_eq, hrhs] at hmul
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hcancel : eventProb p S - (eventProb p S / eventProb q S) * eventProb q S = 0 := by
      field_simp [ne_of_gt hb_pos]; ring
    have hleft :
        (∑ x ∈ S, if p.prob x = 0 then 0 else p.prob x * Real.log (eventProb p S / eventProb q S)) =
          eventProb p S * Real.log (eventProb p S / eventProb q S) := by
      have hstep :
          (∑ x ∈ S, if p.prob x = 0 then 0 else p.prob x * Real.log (eventProb p S / eventProb q S)) =
            ∑ x ∈ S, p.prob x * Real.log (eventProb p S / eventProb q S) :=
        Finset.sum_congr rfl fun x _ => by by_cases hx : p.prob x = 0 <;> simp [hx]
      rw [hstep, ← Finset.sum_mul]; rfl
    rw [hleft] at hsum
    change eventProb p S * Real.log (eventProb p S / eventProb q S) +
        (eventProb p S - eventProb p S / eventProb q S * eventProb q S) ≤ _ at hsum
    rw [hcancel, add_zero] at hsum
    exact hsum

private lemma binary_pinsker {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : 0 < a → 0 < b) (hab' : a < 1 → b < 1) :
    2 * (a - b) ^ 2 ≤
      (if a = 0 then 0 else a * Real.log (a / b)) +
      (if 1 - a = 0 then 0 else (1 - a) * Real.log ((1 - a) / (1 - b))) := by
  have hconstSub : ∀ (c t : ℝ), HasDerivAt (fun s : ℝ => c - s) (-1) t := fun c t => by
    simpa using (hasDerivAt_id' t).const_sub c
  by_cases ha_zero : a = 0
  · subst ha_zero
    simp only [↓reduceIte, zero_add, sub_zero, one_ne_zero, one_mul, one_div, Real.log_inv]
    have hb_lt1 : b < 1 := hab' (by norm_num)
    have hmono : MonotoneOn (fun t : ℝ => -Real.log (1 - t) - 2 * t ^ 2) (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · refine ContinuousOn.sub ?_ ((continuous_const.mul (continuous_pow 2)).continuousOn)
        refine ContinuousOn.neg (ContinuousOn.log ?_ ?_)
        · exact (continuous_const.sub continuous_id).continuousOn
        · intro t ht; linarith [ht.2]
      · refine DifferentiableOn.sub ?_ ?_
        · intro t ht
          rw [interior_Ico] at ht
          have h1 := hconstSub 1 t
          have hne : 1 - t ≠ 0 := by linarith [ht.2]
          exact (h1.log hne).neg.differentiableAt.differentiableWithinAt
        · intro t _
          have hm := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (2 : ℝ)
          have hfun : (fun s : ℝ => 2 * s ^ 2) = (fun s : ℝ => 2 * (s * s)) := by funext s; ring
          rw [hfun]
          exact hm.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have h1 := hconstSub 1 t
        have hne : 1 - t ≠ 0 := by linarith [ht.2]
        have hlog : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (1 / (1 - t)) t := by
          convert (h1.log hne).neg using 1; ring
        have hsq : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t := by
          have hm := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (2 : ℝ)
          have hfun : (fun s : ℝ => 2 * s ^ 2) = (fun s : ℝ => 2 * (s * s)) := by funext s; ring
          rw [hfun]; convert hm using 1; ring
        have hd : HasDerivAt (fun s : ℝ => -Real.log (1 - s) - 2 * s ^ 2) (1 / (1 - t) - 4 * t) t :=
          hlog.sub hsq
        rw [hd.deriv]
        have hpos : 0 < 1 - t := by linarith [ht.2]
        rw [sub_nonneg, le_div_iff₀ hpos]
        nlinarith [sq_nonneg (1 - 2 * t)]
    have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hb0, hb_lt1⟩ hb0
    simp only [sub_zero, Real.log_one, neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at h0
    linarith
  · by_cases ha_one : a = 1
    · subst ha_one
      simp only [one_ne_zero, ↓reduceIte, sub_self, add_zero, one_mul, one_div, Real.log_inv]
      have hb_pos : 0 < b := hab (by norm_num)
      have hmono : AntitoneOn (fun t : ℝ => -Real.log t - 2 * (1 - t) ^ 2) (Set.Ioc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        · refine ContinuousOn.sub ?_ ?_
          · refine ContinuousOn.neg (ContinuousOn.log continuousOn_id ?_)
            intro t ht; exact ne_of_gt ht.1
          · exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).continuousOn
        · refine DifferentiableOn.sub ?_ ?_
          · intro t ht
            rw [interior_Ioc] at ht
            exact ((Real.hasDerivAt_log (ne_of_gt ht.1)).neg).differentiableAt.differentiableWithinAt
          · intro t _
            have h1 := hconstSub 1 t
            have hm := (h1.mul h1).const_mul (2 : ℝ)
            have hfun : (fun s : ℝ => 2 * (1 - s) ^ 2) = (fun s : ℝ => 2 * ((1 - s) * (1 - s))) := by
              funext s; ring
            rw [hfun]
            exact hm.differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          have hlog : HasDerivAt (fun s : ℝ => -Real.log s) (-t⁻¹) t :=
            (Real.hasDerivAt_log (ne_of_gt ht.1)).neg
          have h1 := hconstSub 1 t
          have hsq : HasDerivAt (fun s : ℝ => 2 * (1 - s) ^ 2) (-4 * (1 - t)) t := by
            have hm := (h1.mul h1).const_mul (2 : ℝ)
            have hfun : (fun s : ℝ => 2 * (1 - s) ^ 2) = (fun s : ℝ => 2 * ((1 - s) * (1 - s))) := by
              funext s; ring
            rw [hfun]; convert hm using 1; ring
          have hd : HasDerivAt (fun s : ℝ => -Real.log s - 2 * (1 - s) ^ 2)
              (-t⁻¹ - (-4 * (1 - t))) t := hlog.sub hsq
          rw [hd.deriv]
          have htpos : 0 < t := ht.1
          have hineq : 4 * (1 - t) ≤ t⁻¹ := by
            rw [← one_div, le_div_iff₀ htpos]
            nlinarith [sq_nonneg (1 - 2 * t)]
          linarith
      have h1 := hmono ⟨hb_pos, hb1⟩ ⟨by norm_num, le_rfl⟩ hb1
      simp only [Real.log_one, neg_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero] at h1
      linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha_zero)
      have ha_lt1 : a < 1 := lt_of_le_of_ne ha1 ha_one
      have hb_pos : 0 < b := hab ha_pos
      have hb_lt1 : b < 1 := hab' ha_lt1
      have h1a_ne : 1 - a ≠ 0 := by linarith
      simp only [ha_zero, h1a_ne, ↓reduceIte]
      let g : ℝ → ℝ := fun t =>
        a * Real.log (a / t) + (1 - a) * Real.log ((1 - a) / (1 - t)) - 2 * (a - t) ^ 2
      have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt g ((t - a) * ((1 - 2 * t) ^ 2 / (t * (1 - t)))) t := by
        intro t ht
        have ht0 : t ≠ 0 := ne_of_gt ht.1
        have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
        have hpart1 : HasDerivAt (fun s : ℝ => a * Real.log (a / s)) (-a / t) t := by
          have hdiv : HasDerivAt (fun s : ℝ => a / s) (-a / t ^ 2) t := by
            simpa [div_eq_mul_inv] using (hasDerivAt_inv ht0).const_mul a
          have hlog := hdiv.log (div_ne_zero (ne_of_gt ha_pos) ht0)
          convert hlog.const_mul a using 1
          field_simp [ht0, ne_of_gt ha_pos]
        have hpart2 : HasDerivAt (fun s : ℝ => (1 - a) * Real.log ((1 - a) / (1 - s)))
            ((1 - a) / (1 - t)) t := by
          have h1s := hconstSub 1 t
          have hdiv : HasDerivAt (fun s : ℝ => (1 - a) / (1 - s)) ((1 - a) / (1 - t) ^ 2) t := by
            have hinv : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) (1 / (1 - t) ^ 2) t := by
              convert h1s.inv ht1 using 1; ring
            have hfun : (fun s : ℝ => (1 - a) / (1 - s)) = (fun s : ℝ => (1 - a) * (1 - s)⁻¹) := by
              funext s; rw [div_eq_mul_inv]
            rw [hfun]
            convert hinv.const_mul (1 - a) using 1
            ring
          have hlog := hdiv.log (div_ne_zero h1a_ne ht1)
          convert hlog.const_mul (1 - a) using 1
          field_simp [ht1, h1a_ne]
        have hpart3 : HasDerivAt (fun s : ℝ => 2 * (a - s) ^ 2) (-4 * (a - t)) t := by
          have h1 := hconstSub a t
          have hm := (h1.mul h1).const_mul (2 : ℝ)
          have hfun : (fun s : ℝ => 2 * (a - s) ^ 2) = (fun s : ℝ => 2 * ((a - s) * (a - s))) := by
            funext s; ring
          rw [hfun]; convert hm using 1; ring
        have hfull : HasDerivAt g (-a / t + (1 - a) / (1 - t) - (-4 * (a - t))) t :=
          (hpart1.add hpart2).sub hpart3
        convert hfull using 1
        field_simp [ht0, ht1]
        ring
      have hga : g a = 0 := by
        simp [g, div_self (ne_of_gt ha_pos), div_self h1a_ne]
      rcases le_total a b with hab_le | hba_le
      · have hmono : MonotoneOn g (Set.Icc a b) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
          · intro t ht
            exact (hderiv t ⟨lt_of_lt_of_le ha_pos ht.1, lt_of_le_of_lt ht.2 hb_lt1⟩).continuousAt.continuousWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            exact (hderiv t ⟨lt_trans ha_pos ht.1, lt_trans ht.2 hb_lt1⟩).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hd := hderiv t ⟨lt_trans ha_pos ht.1, lt_trans ht.2 hb_lt1⟩
            rw [hd.deriv]
            have hdenom : 0 < t * (1 - t) := mul_pos (lt_trans ha_pos ht.1) (by linarith [ht.2])
            exact mul_nonneg (by linarith [ht.1]) (div_nonneg (sq_nonneg _) (le_of_lt hdenom))
        have hgb : g a ≤ g b := hmono ⟨le_rfl, hab_le⟩ ⟨hab_le, le_rfl⟩ hab_le
        rw [hga] at hgb
        simp only [g] at hgb
        linarith
      · have hanti : AntitoneOn g (Set.Icc b a) := by
          apply antitoneOn_of_deriv_nonpos (convex_Icc b a)
          · intro t ht
            exact (hderiv t ⟨lt_of_lt_of_le hb_pos ht.1, lt_of_le_of_lt ht.2 ha_lt1⟩).continuousAt.continuousWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            exact (hderiv t ⟨lt_trans hb_pos ht.1, lt_trans ht.2 ha_lt1⟩).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [interior_Icc] at ht
            have hd := hderiv t ⟨lt_trans hb_pos ht.1, lt_trans ht.2 ha_lt1⟩
            rw [hd.deriv]
            have hdenom : 0 < t * (1 - t) := mul_pos (lt_trans hb_pos ht.1) (by linarith [ht.2])
            exact mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2])
              (div_nonneg (sq_nonneg _) (le_of_lt hdenom))
        have hgb : g a ≤ g b := hanti ⟨le_rfl, hba_le⟩ ⟨hba_le, le_rfl⟩ hba_le
        rw [hga] at hgb
        simp only [g] at hgb
        linarith

/-- **Pinsker's inequality**: `2 · TV(p, q)² ≤ KL(p ‖ q)` for all finite distributions with
`supp(p) ⊆ supp(q)`. -/
theorem two_mul_tvDist_sq_le_klDiv {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (hsupp : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    2 * tvDist p q ^ 2 ≤ klDiv p q := by
  let S := scheffeSet p q
  let a := eventProb p S
  let b := eventProb q S
  have ha0 : 0 ≤ a := eventProb_nonneg p S
  have ha1 : a ≤ 1 := eventProb_le_one p S
  have hb0 : 0 ≤ b := eventProb_nonneg q S
  have hb1 : b ≤ 1 := eventProb_le_one q S
  have htv : a - b = tvDist p q := eventProb_scheffeSet_sub_eq_tvDist p q
  have hab : 0 < a → 0 < b := by
    intro hpos
    have hnex : ∃ x ∈ S, 0 < p.prob x := by
      by_contra hall
      push Not at hall
      have h0 : a = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (hall x hx) (p.nonneg x)
      linarith
    obtain ⟨x, hxS, hxp⟩ := hnex
    exact lt_of_lt_of_le (hsupp x hxp)
      (Finset.single_le_sum (f := fun y => q.prob y) (fun y _ => q.nonneg y) hxS)
  have hab' : a < 1 → b < 1 := by
    intro hlt
    have hc_pos : 0 < eventProb p Sᶜ := by linarith [eventProb_add_compl p S]
    have hnex : ∃ x ∈ Sᶜ, 0 < p.prob x := by
      by_contra hall
      push Not at hall
      have h0 : eventProb p Sᶜ = 0 :=
        Finset.sum_eq_zero fun x hx => le_antisymm (hall x hx) (p.nonneg x)
      linarith
    obtain ⟨x, hxS, hxp⟩ := hnex
    have hqc : 0 < eventProb q Sᶜ := lt_of_lt_of_le (hsupp x hxp)
      (Finset.single_le_sum (f := fun y => q.prob y) (fun y _ => q.nonneg y) hxS)
    linarith [eventProb_add_compl q S]
  have hbin := binary_pinsker ha0 ha1 hb0 hb1 hab hab'
  have hS := log_sum_subset_ineq p q S hsupp
  have hSc := log_sum_subset_ineq p q Sᶜ hsupp
  have ha_compl : eventProb p Sᶜ = 1 - a := by linarith [eventProb_add_compl p S]
  have hb_compl : eventProb q Sᶜ = 1 - b := by linarith [eventProb_add_compl q S]
  rw [ha_compl, hb_compl] at hSc
  have hsplit : klDiv p q =
      (∑ x ∈ S, if p.prob x = 0 then 0 else p.prob x * Real.log (p.prob x / q.prob x)) +
      (∑ x ∈ Sᶜ, if p.prob x = 0 then 0 else p.prob x * Real.log (p.prob x / q.prob x)) := by
    unfold klDiv
    rw [Finset.sum_add_sum_compl]
  rw [← htv, hsplit]
  linarith

end QatlibQuantumMachineLearning.Concepts.Probability
