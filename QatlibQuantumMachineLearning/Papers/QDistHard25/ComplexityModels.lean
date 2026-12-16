module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence
public import Qatlib.Concepts.Linear.Sketches.SketchArith.SketchBuild.FiniteBoundedDifferences
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic complexity primitives, finite distribution combinators, and Lemma 2.1

Provides the security-parameter framework and finite-probability infrastructure shared across
Sections 3–5 and Appendices A–B of Hiroka, Hsieh, and Morimae (arXiv:2507.01292v1):
- Polynomial bounds (`IsPoly`, `PosPoly`), negligible functions (`IsNegligible`), and the
  `EventuallyAtTop` / `InfinitelyOften` quantifier duality (Remarks 3.2 and 4.3);
- Finite distribution combinators (`BitStr`, `pointDist`, `uniformDist`, `bindDist`, `mapDist`,
  `mixDist`), base-2 logarithm and KL divergence (`log2`, `klDiv₂`), union bounds, and the
  standard averaging argument (Markov conversion on `[0, 1]`-valued acceptance probabilities);
- **Lemma 2.1** (`lemma2_1_uniform_hoeffding`, `lemma2_1_uniform_hoeffding_interval`): uniform
  Hoeffding concentration over arbitrary finite families of bounded functions on i.i.d. samples,
  proved from Qatlib's `finite_product_bounded_differences_tail`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QDistHard25

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open Qatlib.Concepts.SketchArith.SketchBuild
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Polynomials, negligible functions, and asymptotic quantifiers -/

/-- A function `f : ℕ → ℕ` is polynomially bounded. -/
def IsPoly (f : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, f n ≤ c * (n + 1) ^ d

/-- A positive polynomially bounded function `f : ℕ → ℕ` (`f n ≥ 1` for all `n`). -/
structure PosPoly where
  fn : ℕ → ℕ
  poly : IsPoly fn
  pos : ∀ n : ℕ, 1 ≤ fn n

instance : CoeFun PosPoly (fun _ => ℕ → ℕ) := ⟨PosPoly.fn⟩

/-- Real cast positivity for a `PosPoly`. -/
theorem PosPoly.cast_pos (p : PosPoly) (n : ℕ) : (0 : ℝ) < (p n : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (p.pos n))

/-- Constant positive polynomial `n ↦ c` (for `c ≥ 1`). -/
def PosPoly.const (c : ℕ) (hc : 1 ≤ c) : PosPoly where
  fn _ := c
  poly := ⟨c, 0, fun _ => by simp⟩
  pos _ := hc

/-- Linear positive polynomial `n ↦ n + 1`. -/
def PosPoly.idSucc : PosPoly where
  fn n := n + 1
  poly := ⟨1, 1, fun n => by simp⟩
  pos n := Nat.succ_le_succ (Nat.zero_le n)

/-- Identity shifted at zero (`n ↦ max 1 n`), matching `n` for all `n ≥ 1`. -/
def PosPoly.idMaxOne : PosPoly where
  fn n := max 1 n
  poly := ⟨1, 1, fun n => by simp⟩
  pos n := le_max_left 1 n

/-- Sum of two positive polynomials. -/
def PosPoly.add (p q : PosPoly) : PosPoly where
  fn n := p n + q n
  poly := by
    rcases p.poly with ⟨c₁, d₁, h₁⟩
    rcases q.poly with ⟨c₂, d₂, h₂⟩
    refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
    have h1 : p n ≤ c₁ * (n + 1) ^ max d₁ d₂ :=
      le_trans (h₁ n) (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)))
    have h2 : q n ≤ c₂ * (n + 1) ^ max d₁ d₂ :=
      le_trans (h₂ n) (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)))
    calc
      p n + q n ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ := Nat.add_le_add h1 h2
      _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := (Nat.add_mul c₁ c₂ _).symm
  pos n := le_trans (p.pos n) (Nat.le_add_right _ _)

/-- Product of two positive polynomials. -/
def PosPoly.mul (p q : PosPoly) : PosPoly where
  fn n := p n * q n
  poly := by
    rcases p.poly with ⟨c₁, d₁, h₁⟩
    rcases q.poly with ⟨c₂, d₂, h₂⟩
    refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
    calc
      p n * q n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
      _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring
  pos n := Nat.mul_pos (p.pos n) (q.pos n)

/-- Constant power of a positive polynomial. -/
def PosPoly.pow (p : PosPoly) (k : ℕ) : PosPoly where
  fn n := (p n) ^ k
  poly := by
    rcases p.poly with ⟨c, d, h⟩
    refine ⟨c ^ k, d * k, fun n => ?_⟩
    calc
      (p n) ^ k ≤ (c * (n + 1) ^ d) ^ k := Nat.pow_le_pow_left (h n) k
      _ = c ^ k * (n + 1) ^ (d * k) := by rw [mul_pow, pow_mul]
  pos n := Nat.one_le_pow k (p n) (p.pos n)

/-- Constant positive scaling of a `PosPoly`. -/
def PosPoly.scale (c : ℕ) (hc : 1 ≤ c) (p : PosPoly) : PosPoly :=
  PosPoly.mul (PosPoly.const c hc) p

/-- A function `μ : ℕ → ℝ` is negligible (`negl(n)`). -/
def IsNegligible (μ : ℕ → ℝ) : Prop :=
  ∀ c : ℕ, ∃ N : ℕ, ∀ n ≥ N, |μ n| ≤ 1 / ((n + 1 : ℝ) ^ c)

/-- "For all sufficiently large `n ∈ ℕ`". -/
def EventuallyAtTop (P : ℕ → Prop) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, P n

/-- "For infinitely many `n ∈ ℕ`". -/
def InfinitelyOften (P : ℕ → Prop) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, P n

theorem not_eventuallyAtTop_iff (P : ℕ → Prop) :
    ¬ EventuallyAtTop P ↔ InfinitelyOften (fun n => ¬ P n) := by
  unfold EventuallyAtTop InfinitelyOften
  push Not
  rfl

theorem not_infinitelyOften_iff (P : ℕ → Prop) :
    ¬ InfinitelyOften P ↔ EventuallyAtTop (fun n => ¬ P n) := by
  unfold EventuallyAtTop InfinitelyOften
  push Not
  rfl

theorem eventuallyAtTop_and {P Q : ℕ → Prop}
    (hP : EventuallyAtTop P) (hQ : EventuallyAtTop Q) :
    EventuallyAtTop (fun n => P n ∧ Q n) := by
  rcases hP with ⟨N₁, h₁⟩
  rcases hQ with ⟨N₂, h₂⟩
  exact ⟨max N₁ N₂, fun n hn => ⟨h₁ n (le_trans (le_max_left _ _) hn),
    h₂ n (le_trans (le_max_right _ _) hn)⟩⟩

theorem infinitelyOften_and_eventuallyAtTop {P Q : ℕ → Prop}
    (hP : InfinitelyOften P) (hQ : EventuallyAtTop Q) :
    InfinitelyOften (fun n => P n ∧ Q n) := by
  rcases hQ with ⟨N₀, h₀⟩
  intro N
  obtain ⟨n, hn, hPn⟩ := hP (max N N₀)
  exact ⟨n, le_trans (le_max_left _ _) hn, hPn, h₀ n (le_trans (le_max_right _ _) hn)⟩

theorem eventuallyAtTop_implies_infinitelyOften {P : ℕ → Prop}
    (hP : EventuallyAtTop P) : InfinitelyOften P := by
  rcases hP with ⟨N₀, h₀⟩
  intro N
  exact ⟨max N N₀, le_max_left _ _, h₀ (max N N₀) (le_max_right _ _)⟩

/-- For every `k : ℕ`, `(n + 1) ^ k ≤ 2 ^ n` holds for all sufficiently large `n`. -/
theorem exists_nat_pow_le_two_pow (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (n + 1) ^ k ≤ 2 ^ n := by
  set α : ℝ := Real.log 2 / (2 * (k + 1 : ℝ))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα : 0 < α := div_pos hlog2 (by positivity)
  have hC_pos : 0 < (1 / α) ^ k * Real.exp (k * α) := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log ((1 / α) ^ k * Real.exp (k * α)) / (Real.log 2 / 2))
  refine ⟨M, fun n hn => ?_⟩
  have h1 : α * (n + 1 : ℝ) ≤ Real.exp (α * (n + 1 : ℝ)) := by
    linarith [Real.add_one_le_exp (α * (n + 1 : ℝ))]
  have h2 : (n + 1 : ℝ) ≤ (1 / α) * Real.exp (α * (n + 1 : ℝ)) := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα]
    linarith
  have h3 : (n + 1 : ℝ) ^ k ≤ ((1 / α) * Real.exp (α * (n + 1 : ℝ))) ^ k :=
    pow_le_pow_left₀ (by positivity) h2 k
  have h4 : ((1 / α) * Real.exp (α * (n + 1 : ℝ))) ^ k =
      ((1 / α) ^ k * Real.exp (k * α)) * Real.exp ((k : ℝ) * α * (n : ℝ)) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have h5 : (k : ℝ) * α * (n : ℝ) ≤ (Real.log 2 / 2) * (n : ℝ) := by
    have hda : (k : ℝ) * α ≤ Real.log 2 / 2 := by
      dsimp [α]
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact mul_le_mul_of_nonneg_right hda (Nat.cast_nonneg n)
  have h6 : (1 / α) ^ k * Real.exp (k * α) ≤ Real.exp ((Real.log 2 / 2) * (n : ℝ)) := by
    rw [← Real.log_le_iff_le_exp hC_pos]
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hlt := lt_of_lt_of_le hM hMn
    rw [div_lt_iff₀ (by positivity)] at hlt
    linarith
  have hreal : ((n + 1 : ℝ) ^ k) ≤ (2 : ℝ) ^ n := by
    calc
      (n + 1 : ℝ) ^ k
        ≤ ((1 / α) ^ k * Real.exp (k * α)) * Real.exp ((k : ℝ) * α * (n : ℝ)) := by
            rwa [← h4]
      _ ≤ Real.exp ((Real.log 2 / 2) * (n : ℝ)) * Real.exp ((Real.log 2 / 2) * (n : ℝ)) :=
            mul_le_mul h6 (Real.exp_le_exp.mpr h5) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp ((n : ℝ) * Real.log 2) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = (2 : ℝ) ^ n := by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact_mod_cast hreal

/-- Every positive polynomial is eventually bounded above by `2 ^ n`. -/
theorem exists_posPoly_le_two_pow (p : PosPoly) :
    EventuallyAtTop (fun n => (p n : ℝ) ≤ (2 : ℝ) ^ n) := by
  rcases p.poly with ⟨c, d, hcd⟩
  obtain ⟨N, hN⟩ := exists_nat_pow_le_two_pow (d + 1)
  refine ⟨max N c, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnc : c ≤ n + 1 := by omega
  have hnat : p n ≤ 2 ^ n := by
    calc
      p n ≤ c * (n + 1) ^ d := hcd n
      _ ≤ (n + 1) * (n + 1) ^ d := Nat.mul_le_mul_right _ hnc
      _ = (n + 1) ^ (d + 1) := by rw [pow_succ']
      _ ≤ 2 ^ n := hN n hnN
  exact_mod_cast hnat

/-- `2 ^ (1 - n)` (i.e. `2^{-n + 1}` in Claim 3.6) is negligible. -/
theorem isNegligible_two_pow_one_sub :
    IsNegligible (fun n => (2 : ℝ) ^ (1 - (n : ℤ))) := by
  intro c
  obtain ⟨N, hN⟩ := exists_nat_pow_le_two_pow (c + 1)
  refine ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hpow : 2 * (n + 1) ^ c ≤ 2 ^ n := by
    calc
      2 * (n + 1) ^ c ≤ (n + 1) * (n + 1) ^ c := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ (c + 1) := by rw [pow_succ']
      _ ≤ 2 ^ n := hN n hnN
  have hpowR : (2 : ℝ) * ((n + 1 : ℝ) ^ c) ≤ (2 : ℝ) ^ n := by exact_mod_cast hpow
  have hz : (2 : ℝ) ^ (1 - (n : ℤ)) = 2 / (2 : ℝ) ^ n := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
  dsimp only
  rw [hz, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- Any negligible function is eventually strictly smaller than `1 / p(n)` for every `PosPoly` `p`. -/
theorem isNegligible_eventually_lt_inv_poly {μ : ℕ → ℝ} (hμ : IsNegligible μ) (p : PosPoly) :
    EventuallyAtTop (fun n => |μ n| < 1 / (p n : ℝ)) := by
  rcases p.poly with ⟨c, d, hcd⟩
  obtain ⟨N, hN⟩ := hμ (d + 1)
  refine ⟨max N (c + 1), fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnc : c < n + 1 := by omega
  have hp_lt : (p n : ℝ) < ((n + 1 : ℝ) ^ (d + 1)) := by
    have hnat : p n < (n + 1) ^ (d + 1) := by
      calc
        p n ≤ c * (n + 1) ^ d := hcd n
        _ < (n + 1) * (n + 1) ^ d :=
            Nat.mul_lt_mul_of_pos_right hnc (Nat.pow_pos (Nat.succ_pos n))
        _ = (n + 1) ^ (d + 1) := by rw [pow_succ']
    exact_mod_cast hnat
  have hinv : 1 / ((n + 1 : ℝ) ^ (d + 1)) < 1 / (p n : ℝ) :=
    one_div_lt_one_div_of_lt (p.cast_pos n) hp_lt
  exact lt_of_le_of_lt (hN n hnN) hinv

/-- Comparison lemma: if `0 ≤ f n ≤ g n` eventually and `g` is negligible, then `f` is negligible. -/
theorem isNegligible_of_le_eventually {f g : ℕ → ℝ}
    (hfg : EventuallyAtTop (fun n => |f n| ≤ |g n|)) (hg : IsNegligible g) :
    IsNegligible f := by
  rcases hfg with ⟨N₀, h₀⟩
  intro c
  obtain ⟨N₁, h₁⟩ := hg c
  exact ⟨max N₀ N₁, fun n hn =>
    le_trans (h₀ n (le_trans (le_max_left _ _) hn)) (h₁ n (le_trans (le_max_right _ _) hn))⟩

/-! ## Finite bitstrings and distribution combinators -/

/-- `n`-bit strings `{0, 1} ^ n`. -/
abbrev BitStr (n : ℕ) : Type := Fin n → Bool

theorem card_bitStr (n : ℕ) : Fintype.card (BitStr n) = 2 ^ n := by
  simp [BitStr]

/-- Point-mass (Dirac delta) distribution concentrated on `x₀`. -/
def pointDist {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) : FinDist X where
  prob x := if x = x₀ then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_one := by simp

/-- Uniform distribution over a nonempty finite type. -/
noncomputable def uniformDist (X : Type*) [Fintype X] [Nonempty X] : FinDist X where
  prob _ := 1 / (Fintype.card X : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have hne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, hne]

/-- Monadic bind (`a ← p; b ← f a`) for finite distributions. -/
def bindDist {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (f : X → FinDist Y) : FinDist Y where
  prob y := ∑ x : X, p.prob x * (f x).prob y
  nonneg y := Finset.sum_nonneg fun x _ => mul_nonneg (p.nonneg x) ((f x).nonneg y)
  sum_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (f _).sum_one, mul_one]
    exact p.sum_one

/-- Pushforward distribution `f <$> p`. -/
def mapDist {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p : FinDist X) : FinDist Y :=
  bindDist p (fun x => pointDist (f x))

/-- Convex mixture `(1 - c) · p + c · q` for `0 ≤ c ≤ 1`. -/
def mixDist {X : Type*} [Fintype X] (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (p q : FinDist X) : FinDist X where
  prob x := (1 - c) * p.prob x + c * q.prob x
  nonneg x := add_nonneg (mul_nonneg (by linarith) (p.nonneg x)) (mul_nonneg hc0 (q.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_one, q.sum_one]
    ring

theorem expect_bindDist {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (f : X → FinDist Y) (g : Y → ℝ) :
    (bindDist p f).expect g = p.expect (fun x => (f x).expect g) := by
  unfold expect bindDist
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem eventProb_bindDist {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (f : X → FinDist Y) (S : Finset Y) :
    eventProb (bindDist p f) S = p.expect (fun x => eventProb (f x) S) := by
  unfold eventProb expect bindDist
  simp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]

theorem prob_mapDist {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p : FinDist X) (y : Y) :
    (mapDist f p).prob y = ∑ x : X, if f x = y then p.prob x else 0 := by
  unfold mapDist bindDist pointDist
  simp only
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x = y
  · simp [h]
  · have h' : y ≠ f x := Ne.symm h
    simp [h, h']

theorem eventProb_mapDist {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X → Y) (p : FinDist X) (S : Finset Y) :
    eventProb (mapDist f p) S = eventProb p (Finset.univ.filter fun x => f x ∈ S) := by
  unfold eventProb
  simp_rw [prob_mapDist]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x ∈ S
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (f x)]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · intro hx; exact (hx h).elim
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hne : f x ≠ y := fun heq => h (heq ▸ hy)
    simp [hne]

theorem eventProb_jointDist_eq_expect {X Y : Type*} [Fintype X] [Fintype Y]
    (p : FinDist X) (f : X → FinDist Y) (E : X → Y → Prop)
    [DecidablePred (fun xy : X × Y => E xy.1 xy.2)] [∀ x, DecidablePred (E x)] :
    eventProb (jointDist p f) (Finset.univ.filter fun xy : X × Y => E xy.1 xy.2) =
      p.expect (fun x => eventProb (f x) (Finset.univ.filter (E x))) := by
  unfold eventProb expect jointDist
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

theorem eventProb_mono {X : Type*} [Fintype X] (p : FinDist X) {S T : Finset X} (hST : S ⊆ T) :
    eventProb p S ≤ eventProb p T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun x _ _ => p.nonneg x)

theorem eventProb_filter_mono {X : Type*} [Fintype X] (p : FinDist X)
    {E F : X → Prop} [DecidablePred E] [DecidablePred F] (hEF : ∀ x, E x → F x) :
    eventProb p (Finset.univ.filter E) ≤ eventProb p (Finset.univ.filter F) :=
  eventProb_mono p fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hEF x (Finset.mem_filter.mp hx).2⟩

theorem eventProb_filter_compl {X : Type*} [Fintype X] [DecidableEq X] (p : FinDist X)
    (E : X → Prop) [DecidablePred E] :
    eventProb p (Finset.univ.filter fun x => ¬ E x) = 1 - eventProb p (Finset.univ.filter E) := by
  have hcompl : (Finset.univ.filter fun x => ¬ E x) = (Finset.univ.filter E)ᶜ := by
    ext x; simp
  rw [hcompl]
  linarith [eventProb_add_compl p (Finset.univ.filter E)]

theorem eventProb_union_bound {X I : Type*} [Fintype X] [Fintype I]
    (p : FinDist X) (E : I → X → Prop)
    [DecidablePred (fun x => ∃ i : I, E i x)] [∀ i, DecidablePred (E i)] :
    eventProb p (Finset.univ.filter fun x => ∃ i : I, E i x) ≤
      ∑ i : I, eventProb p (Finset.univ.filter (E i)) := by
  unfold eventProb
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : ∃ i : I, E i x
  · obtain ⟨i₀, hi₀⟩ := hx
    simp only [show ∃ i, E i x from ⟨i₀, hi₀⟩, ↓reduceIte]
    have hsingle : (if E i₀ x then p.prob x else 0) ≤
        ∑ i : I, if E i x then p.prob x else 0 :=
      Finset.single_le_sum (f := fun i => if E i x then p.prob x else 0)
        (fun i _ => by split_ifs; exact p.nonneg x; exact le_rfl) (Finset.mem_univ i₀)
    simpa [hi₀] using hsingle
  · simp only [hx, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ => by split_ifs; exact p.nonneg x; exact le_rfl

theorem eventProb_union_two {X : Type*} [Fintype X] (p : FinDist X)
    (E F : X → Prop) [DecidablePred E] [DecidablePred F] :
    eventProb p (Finset.univ.filter fun x => E x ∨ F x) ≤
      eventProb p (Finset.univ.filter E) + eventProb p (Finset.univ.filter F) := by
  unfold eventProb
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hp := p.nonneg x
  by_cases hE : E x <;> by_cases hF : F x <;> simp [hE, hF]
  linarith

theorem eventProb_inter_ge {X : Type*} [Fintype X] [DecidableEq X] (p : FinDist X)
    (E F : X → Prop) [DecidablePred E] [DecidablePred F] :
    eventProb p (Finset.univ.filter E) + eventProb p (Finset.univ.filter F) - 1 ≤
      eventProb p (Finset.univ.filter fun x => E x ∧ F x) := by
  have hc : eventProb p (Finset.univ.filter fun x => ¬ (E x ∧ F x)) ≤
      eventProb p (Finset.univ.filter fun x => ¬ E x) +
      eventProb p (Finset.univ.filter fun x => ¬ F x) := by
    have hsub : (Finset.univ.filter fun x => ¬ (E x ∧ F x)) =
        (Finset.univ.filter fun x => ¬ E x ∨ ¬ F x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [hsub]
    exact eventProb_union_two p (fun x => ¬ E x) (fun x => ¬ F x)
  rw [eventProb_filter_compl, eventProb_filter_compl, eventProb_filter_compl] at hc
  linarith

/-- Standard averaging argument (used in Lemma 3.4, Eq. (33) → (34)): if `E_p[f] ≥ 1 - a · b`
with `f ≤ 1`, `a > 0`, and `b > 0`, then `Pr_p[f ≥ 1 - b] ≥ 1 - a`. -/
theorem standard_averaging_argument {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) {a b : ℝ}
    (hb : 0 < b) (hf1 : ∀ x, f x ≤ 1)
    (hmean : 1 - a * b ≤ p.expect f) :
    1 - a ≤ eventProb p (Finset.univ.filter fun x => 1 - b ≤ f x) := by
  have hnonneg : ∀ x, 0 ≤ 1 - f x := fun x => by linarith [hf1 x]
  have hexp : p.expect (fun x => 1 - f x) ≤ a * b := by
    unfold expect
    have hrew : (∑ x : X, p.prob x * (1 - f x)) = 1 - ∑ x : X, p.prob x * f x := by
      have h1 : ∀ x : X, p.prob x * (1 - f x) = p.prob x - p.prob x * f x := fun x => by ring
      simp_rw [h1, Finset.sum_sub_distrib, p.sum_one]
    rw [hrew]
    unfold expect at hmean
    linarith
  have hmarkov := markov_finDist p (fun x => 1 - f x) hnonneg hb
  have hbad : eventProb p (Finset.univ.filter fun x => ¬ (1 - b ≤ f x)) ≤
      eventProb p (Finset.univ.filter fun x => b ≤ 1 - f x) :=
    eventProb_filter_mono p fun x hx => by linarith
  have hdiv : p.expect (fun x => 1 - f x) / b ≤ a := by
    rw [div_le_iff₀ hb]
    exact hexp
  have hcompl := eventProb_filter_compl p (fun x => 1 - b ≤ f x)
  linarith

/-- Bridge between `iidDist` and Qatlib's `FinDist.probEvent`. -/
theorem eventProb_iidDist_eq_probEvent {X : Type*} [Fintype X] [DecidableEq X]
    (p : FinDist X) (t : ℕ) (E : (Fin t → X) → Prop) [DecidablePred E] :
    eventProb (iidDist p t) (Finset.univ.filter E) = p.probEvent E := rfl

/-! ## Base-2 logarithm and KL divergence -/

/-- Base-2 logarithm `log₂ x = ln x / ln 2`. -/
noncomputable def log2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

theorem log2_two_rpow (y : ℝ) : log2 ((2 : ℝ) ^ y) = y := by
  unfold log2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp [hne]

theorem log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx hy, add_div]

theorem log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2
  rw [Real.log_div hx hy, sub_div]

theorem log2_one_div {x : ℝ} (hx : x ≠ 0) :
    log2 (1 / x) = -log2 x := by
  rw [log2_div one_ne_zero hx]
  unfold log2
  simp

theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt (Real.log_pos (by norm_num)))

theorem le_two_rpow_iff_log2_le {x y : ℝ} (hx : 0 < x) :
    x ≤ (2 : ℝ) ^ y ↔ log2 x ≤ y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · intro h
    have h1 := log2_le_log2 hx h
    rwa [log2_two_rpow] at h1
  · intro h
    unfold log2 at h
    rw [div_le_iff₀ hlog2] at h
    have h2 : Real.exp (Real.log x) ≤ Real.exp (y * Real.log 2) := Real.exp_le_exp.mpr h
    rw [Real.exp_log hx] at h2
    have h3 : (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) :=
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) y
    rw [h3, mul_comm (Real.log 2) y]
    exact h2

/-- Base-2 Kullback–Leibler divergence `D_KL(p ‖ q) = ∑ p(x) log₂(p(x) / q(x))` matching
Section 2.1 and Section 4 of arXiv:2507.01292v1. -/
noncomputable def klDiv₂ {X : Type*} [Fintype X] (p q : FinDist X) : ℝ :=
  klDiv p q / Real.log 2

theorem klDiv₂_nonneg {X : Type*} [Fintype X] (p q : FinDist X)
    (hsupp : ∀ x, 0 < p.prob x → 0 < q.prob x) :
    0 ≤ klDiv₂ p q :=
  div_nonneg (klDiv_nonneg p q hsupp) (le_of_lt (Real.log_pos (by norm_num)))

theorem klDiv₂_pointDist {X : Type*} [Fintype X] [DecidableEq X]
    (x₀ : X) (q : FinDist X) :
    klDiv₂ (pointDist x₀) q = log2 (1 / q.prob x₀) := by
  unfold klDiv₂ klDiv log2 pointDist
  simp only
  have hsum :
      (∑ x : X,
        if (if x = x₀ then (1 : ℝ) else 0) = 0 then 0
        else (if x = x₀ then (1 : ℝ) else 0) *
          Real.log ((if x = x₀ then (1 : ℝ) else 0) / q.prob x)) =
      Real.log (1 / q.prob x₀) := by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ x₀)).elim
  rw [hsum]

theorem klDiv₂_sub_eq_expect_log2_ratio {X : Type*} [Fintype X]
    (p q₁ q₂ : FinDist X)
    (h1 : ∀ x, 0 < p.prob x → 0 < q₁.prob x)
    (h2 : ∀ x, 0 < p.prob x → 0 < q₂.prob x) :
    klDiv₂ p q₁ - klDiv₂ p q₂ =
      p.expect (fun x => if p.prob x = 0 then 0 else log2 (q₂.prob x / q₁.prob x)) := by
  unfold klDiv₂
  rw [← sub_div, klDiv_sub_eq_logLikelihood_gap p q₁ q₂ h1 h2]
  unfold expectedLogLikelihood expect log2
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hpx : p.prob x = 0
  · simp [hpx]
  · have hp : 0 < p.prob x := lt_of_le_of_ne (p.nonneg x) (Ne.symm hpx)
    have hq1 : 0 < q₁.prob x := h1 x hp
    have hq2 : 0 < q₂.prob x := h2 x hp
    simp only [hpx, ↓reduceIte]
    rw [Real.log_div (ne_of_gt hq2) (ne_of_gt hq1)]
    ring

/-! ## Lemma 2.1: Uniform Hoeffding concentration over finite function families -/

/-- One-sided upper Hoeffding tail on `iidDist p T` for `[a, b]`-valued functions. -/
theorem hoeffding_iid_upper_interval {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (T : ℕ) {a b ε : ℝ}
    (hT : 0 < T) (hab : a < b) (hε : 0 < ε) (hf : ∀ x, f x ∈ Set.Icc a b) :
    eventProb (iidDist p T)
        (Finset.univ.filter fun xs : Fin T → X => p.expect f + ε ≤ FinDist.avg f xs) ≤
      Real.exp (-2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum : (∑ _ : Fin T, ((b - a) / (T : ℝ)) ^ 2) = (b - a) ^ 2 / (T : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hTR]
  have hdiff : ∀ i (ω τ : Fin T → X), (∀ j, j ≠ i → ω j = τ j) →
      |FinDist.avg f ω - FinDist.avg f τ| ≤ (b - a) / (T : ℝ) := by
    intro i ω τ h
    rw [finite_avg_coordinate_difference T f ω τ i h, abs_div, abs_of_pos hTR]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hTR)
    rw [abs_le]
    constructor <;> linarith [(hf (ω i)).1, (hf (ω i)).2, (hf (τ i)).1, (hf (τ i)).2]
  have ht := (finite_product_bounded_differences_tail X T (fun _ => p) (FinDist.avg f)
    (fun _ => (b - a) / (T : ℝ)) ε (fun _ => by positivity) (by rw [hsum]; positivity) hε hdiff).1
  have hm : (independentSampleLaw (fun _ : Fin T => p)).expect (FinDist.avg f) = p.expect f :=
    p.expect_avg f hT
  rw [hm, hsum] at ht
  have hexp : -2 * ε ^ 2 / ((b - a) ^ 2 / (T : ℝ)) = -2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    field_simp [ne_of_gt hTR]
  rw [hexp] at ht
  exact ht

/-- One-sided lower Hoeffding tail on `iidDist p T` for `[a, b]`-valued functions. -/
theorem hoeffding_iid_lower_interval {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (T : ℕ) {a b ε : ℝ}
    (hT : 0 < T) (hab : a < b) (hε : 0 < ε) (hf : ∀ x, f x ∈ Set.Icc a b) :
    eventProb (iidDist p T)
        (Finset.univ.filter fun xs : Fin T → X => FinDist.avg f xs ≤ p.expect f - ε) ≤
      Real.exp (-2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hneg_mem : ∀ x, -f x ∈ Set.Icc (-b) (-a) := fun x =>
    ⟨by linarith [(hf x).2], by linarith [(hf x).1]⟩
  have hup := hoeffding_iid_upper_interval p (fun x => -f x) T hT (by linarith) hε hneg_mem
  have hmean : p.expect (fun x => -f x) = -p.expect f := by
    unfold expect
    simp only [mul_neg, Finset.sum_neg_distrib]
  have havg : ∀ xs : Fin T → X, FinDist.avg (fun x => -f x) xs = -FinDist.avg f xs := by
    intro xs
    unfold FinDist.avg
    simp only [Finset.sum_neg_distrib, neg_div]
  have heq : (-a - -b) ^ 2 = (b - a) ^ 2 := by ring
  rw [heq] at hup
  refine le_trans (eventProb_filter_mono _ fun xs hxs => ?_) hup
  rw [hmean, havg]
  linarith

/-- Two-sided Hoeffding tail on `iidDist p T` for `[a, b]`-valued functions. -/
theorem hoeffding_iid_two_sided_interval {X : Type} [Fintype X] [DecidableEq X]
    (p : FinDist X) (f : X → ℝ) (T : ℕ) {a b ε : ℝ}
    (hT : 0 < T) (hab : a < b) (hε : 0 < ε) (hf : ∀ x, f x ∈ Set.Icc a b) :
    eventProb (iidDist p T)
        (Finset.univ.filter fun xs : Fin T → X => ε ≤ |FinDist.avg f xs - p.expect f|) ≤
      2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2) := by
  have hTR : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum : (∑ _ : Fin T, ((b - a) / (T : ℝ)) ^ 2) = (b - a) ^ 2 / (T : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt hTR]
  have hdiff : ∀ i (ω τ : Fin T → X), (∀ j, j ≠ i → ω j = τ j) →
      |FinDist.avg f ω - FinDist.avg f τ| ≤ (b - a) / (T : ℝ) := by
    intro i ω τ h
    rw [finite_avg_coordinate_difference T f ω τ i h, abs_div, abs_of_pos hTR]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hTR)
    rw [abs_le]
    constructor <;> linarith [(hf (ω i)).1, (hf (ω i)).2, (hf (τ i)).1, (hf (τ i)).2]
  have ht := (finite_product_bounded_differences_tail X T (fun _ => p) (FinDist.avg f)
    (fun _ => (b - a) / (T : ℝ)) ε (fun _ => by positivity) (by rw [hsum]; positivity) hε hdiff).2
  have hm : (independentSampleLaw (fun _ : Fin T => p)).expect (FinDist.avg f) = p.expect f :=
    p.expect_avg f hT
  rw [hm, hsum] at ht
  have hexp : -2 * ε ^ 2 / ((b - a) ^ 2 / (T : ℝ)) = -2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2 := by
    field_simp [ne_of_gt hTR]
  rw [hexp] at ht
  exact ht

/-- **Lemma 2.1 (general interval form)**: uniform Hoeffding concentration over any finite family
`F : I → X → ℝ` taking values in `[a, b]` (`a < b`). -/
theorem lemma2_1_uniform_hoeffding_interval {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    (p : FinDist X) (F : I → X → ℝ) (T : ℕ) {a b ε δ : ℝ}
    (hT : 0 < T) (hab : a < b) (hε : 0 < ε)
    (hF : ∀ i x, F i x ∈ Set.Icc a b)
    (htail : (Fintype.card I : ℝ) * (2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2)) ≤ δ) :
    1 - δ ≤
      eventProb (iidDist p T)
        (Finset.univ.filter fun xs : Fin T → X =>
          ∀ i : I, |FinDist.avg (F i) xs - p.expect (F i)| ≤ ε) := by
  classical
  have hbad :
      eventProb (iidDist p T)
        (Finset.univ.filter fun xs : Fin T → X =>
          ¬ ∀ i : I, |FinDist.avg (F i) xs - p.expect (F i)| ≤ ε) ≤ δ := by
    have hsub :
        eventProb (iidDist p T)
          (Finset.univ.filter fun xs : Fin T → X =>
            ¬ ∀ i : I, |FinDist.avg (F i) xs - p.expect (F i)| ≤ ε) ≤
        eventProb (iidDist p T)
          (Finset.univ.filter fun xs : Fin T → X =>
            ∃ i : I, ε ≤ |FinDist.avg (F i) xs - p.expect (F i)|) := by
      refine eventProb_filter_mono _ fun xs hxs => ?_
      push Not at hxs
      obtain ⟨i, hi⟩ := hxs
      exact ⟨i, le_of_lt hi⟩
    refine le_trans hsub ?_
    refine le_trans (eventProb_union_bound (iidDist p T)
      (fun i (xs : Fin T → X) => ε ≤ |FinDist.avg (F i) xs - p.expect (F i)|)) ?_
    calc
      ∑ i : I, eventProb (iidDist p T)
          (Finset.univ.filter fun xs : Fin T → X => ε ≤ |FinDist.avg (F i) xs - p.expect (F i)|)
        ≤ ∑ _ : I, (2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2)) :=
            Finset.sum_le_sum fun i _ => hoeffding_iid_two_sided_interval p (F i) T hT hab hε (hF i)
      _ = (Fintype.card I : ℝ) * (2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (b - a) ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ δ := htail
  rw [eventProb_filter_compl] at hbad
  linarith

/-- **Lemma 2.1 (Eqs. (12)–(13))**: for any finite nonempty family `F : I → X → [0, M]` (`M > 0`),
accuracy `ε > 0`, failure probability `δ > 0`, and sample size
`T ≥ (M² / (2 ε²)) · ln(2 |I| / δ)`, the sample averages concentrate simultaneously within `ε`
with probability at least `1 - δ`. -/
theorem lemma2_1_uniform_hoeffding {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
    [Nonempty I]
    (p : FinDist X) (F : I → X → ℝ) (T : ℕ) {M ε δ : ℝ}
    (hT : 0 < T) (hM : 0 < M) (hε : 0 < ε) (hδ : 0 < δ)
    (hF : ∀ i x, F i x ∈ Set.Icc 0 M)
    (hTbound : M ^ 2 / (2 * ε ^ 2) * Real.log (2 * (Fintype.card I : ℝ) / δ) ≤ (T : ℝ)) :
    1 - δ ≤
      eventProb (iidDist p T)
        (Finset.univ.filter fun xs : Fin T → X =>
          ∀ i : I, |FinDist.avg (F i) xs - p.expect (F i)| ≤ ε) := by
  refine lemma2_1_uniform_hoeffding_interval p F T hT hM hε hF ?_
  have hcard : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_le : Real.log (2 * (Fintype.card I : ℝ) / δ) ≤ 2 * (T : ℝ) * ε ^ 2 / M ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hTbound (show 0 ≤ 2 * ε ^ 2 / M ^ 2 by positivity)
    have hcancel : (2 * ε ^ 2 / M ^ 2) * (M ^ 2 / (2 * ε ^ 2) *
        Real.log (2 * (Fintype.card I : ℝ) / δ)) = Real.log (2 * (Fintype.card I : ℝ) / δ) := by
      field_simp [ne_of_gt hM, ne_of_gt hε]
    rw [hcancel] at hmul
    calc
      Real.log (2 * (Fintype.card I : ℝ) / δ) ≤ 2 * ε ^ 2 / M ^ 2 * (T : ℝ) := hmul
      _ = 2 * (T : ℝ) * ε ^ 2 / M ^ 2 := by ring
  have hexp : Real.exp (-2 * (T : ℝ) * ε ^ 2 / (M - 0) ^ 2) ≤ δ / (2 * (Fintype.card I : ℝ)) := by
    rw [sub_zero]
    have hneg : -2 * (T : ℝ) * ε ^ 2 / M ^ 2 ≤ -Real.log (2 * (Fintype.card I : ℝ) / δ) := by
      have : -2 * (T : ℝ) * ε ^ 2 / M ^ 2 = -(2 * (T : ℝ) * ε ^ 2 / M ^ 2) := by ring
      linarith
    calc
      Real.exp (-2 * (T : ℝ) * ε ^ 2 / M ^ 2)
        ≤ Real.exp (-Real.log (2 * (Fintype.card I : ℝ) / δ)) := Real.exp_le_exp.mpr hneg
      _ = (2 * (Fintype.card I : ℝ) / δ)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
      _ = δ / (2 * (Fintype.card I : ℝ)) := by rw [inv_div]
  calc
    (Fintype.card I : ℝ) * (2 * Real.exp (-2 * (T : ℝ) * ε ^ 2 / (M - 0) ^ 2))
      ≤ (Fintype.card I : ℝ) * (2 * (δ / (2 * (Fintype.card I : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num)) (le_of_lt hcard)
    _ = δ := by field_simp [ne_of_gt hcard]

end QatlibQuantumMachineLearning.Papers.QDistHard25
