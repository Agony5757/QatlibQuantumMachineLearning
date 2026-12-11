module

public import QatlibQuantumMachineLearning.Concepts.Probability.FiniteDistDivergence

/-!
# Scheffé tournament and approximate-oracle hypothesis selection

Formalizes Section 5 and Appendix A (Theorem 5.3, Claims 5.16–5.18, Eqs. 6–10 and 252–262) of
Hiroka, Hsieh, and Morimae (arXiv:2507.01292v1):
- Exact Yatracos/Scheffé minimum-distance estimator over any finite hypothesis class `H` achieving
  the sharp 3-approximation guarantee `TV(p, H i*) ≤ 3 · min_i TV(p, H i) + 2 · η` under uniform
  empirical accuracy `η` on all pairwise Scheffé sets (`scheffe_yatracos_three_approx`);
- Pairwise Scheffé comparison lemma (`scheffe_pairwise_winner_bound`);
- Appendix A approximate-oracle Scheffé distinguisher analysis (Claims 5.16–5.18, Eqs. 252–262):
  partitioning outcomes into the ratio-separated set `S_n`, thin band `T_n`, and reverse set `U_n`,
  proving `∑_{x ∈ S_n} (p x - q x) ≥ TV(p, q) - γ` and the exact randomized distinguisher
  advantage lower bound `(1 - δ)(TV(p, q) - γ) - δ`.
-/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.QDistHard25

open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FinDist
open QatlibQuantumMachineLearning.Concepts.Probability
open scoped BigOperators

/-! ## Pairwise Scheffé comparison and Yatracos 3-approximation -/

/-- Pairwise Scheffé test: given empirical probability `pHat` on `S = scheffeSet q₁ q₂`,
if `|pHat - p(S)| ≤ η` and `q₁` is closer to `pHat` on `S` than `q₂`, then
`TV(p, q₁) ≤ 3 · min(TV(p, q₁), TV(p, q₂)) + 2 · η`. -/
theorem scheffe_pairwise_winner_bound {X : Type*} [Fintype X] [DecidableEq X]
    (p q₁ q₂ : FinDist X) (pHat η : ℝ)
    (hest : |pHat - eventProb p (scheffeSet q₁ q₂)| ≤ η)
    (hwin : |eventProb q₁ (scheffeSet q₁ q₂) - pHat| ≤ |eventProb q₂ (scheffeSet q₁ q₂) - pHat|) :
    tvDist p q₁ ≤ 3 * min (tvDist p q₁) (tvDist p q₂) + 2 * η := by
  have hnn : 0 ≤ η := le_trans (abs_nonneg _) hest
  rcases le_total (tvDist p q₁) (tvDist p q₂) with h12 | h21
  · rw [min_eq_left h12]
    linarith [tvDist_nonneg p q₁]
  · rw [min_eq_right h21]
    set S := scheffeSet q₁ q₂
    have htv12 : tvDist q₁ q₂ = eventProb q₁ S - eventProb q₂ S :=
      (eventProb_scheffeSet_sub_eq_tvDist q₁ q₂).symm
    have hq12 : tvDist q₁ q₂ ≤
        |eventProb q₁ S - pHat| + |eventProb q₂ S - pHat| := by
      rw [htv12]
      have h1 : eventProb q₁ S - eventProb q₂ S =
          (eventProb q₁ S - pHat) - (eventProb q₂ S - pHat) := by ring
      rw [h1]
      exact le_trans (le_abs_self _) (abs_sub _ _)
    have hq2p : |eventProb q₂ S - pHat| ≤ tvDist p q₂ + η := by
      have h2 : eventProb q₂ S - pHat =
          (eventProb q₂ S - eventProb p S) - (pHat - eventProb p S) := by ring
      rw [h2]
      have ha : |eventProb q₂ S - eventProb p S| ≤ tvDist p q₂ := by
        rw [abs_sub_comm]; exact abs_eventProb_sub_le_tvDist p q₂ S
      exact le_trans (abs_sub _ _) (add_le_add ha hest)
    have htri := tvDist_triangle p q₂ q₁
    rw [tvDist_comm q₂ q₁] at htri
    linarith

/-- Yatracos/Scheffé score of hypothesis `i` relative to an empirical estimator `pHat` on all
pairwise Scheffé sets `scheffeSet (H j) (H k)`. -/
noncomputable def yatracosScore {X : Type*} [Fintype X] {M : ℕ}
    (H : Fin (M + 1) → FinDist X) (pHat : Finset X → ℝ) (i : Fin (M + 1)) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩ fun jk : Fin (M + 1) × Fin (M + 1) =>
    |pHat (scheffeSet (H jk.1) (H jk.2)) - eventProb (H i) (scheffeSet (H jk.1) (H jk.2))|

/-- Upper bound on the Yatracos score of any hypothesis `i` in terms of `TV(p, H i) + η`. -/
theorem yatracosScore_le {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (p : FinDist X) (H : Fin (M + 1) → FinDist X) (pHat : Finset X → ℝ) (η : ℝ)
    (hest : ∀ j k : Fin (M + 1),
      |pHat (scheffeSet (H j) (H k)) - eventProb p (scheffeSet (H j) (H k))| ≤ η)
    (i : Fin (M + 1)) :
    yatracosScore H pHat i ≤ tvDist p (H i) + η := by
  unfold yatracosScore
  refine Finset.sup'_le _ _ fun ⟨j, k⟩ _ => ?_
  set S := scheffeSet (H j) (H k)
  have hsplit : pHat S - eventProb (H i) S =
      (pHat S - eventProb p S) + (eventProb p S - eventProb (H i) S) := by ring
  rw [hsplit]
  have h1 := hest j k
  have h2 := abs_eventProb_sub_le_tvDist p (H i) S
  exact le_trans (abs_add_le _ _) (by linarith)

/-- **Scheffé / Yatracos 3-Approximation Theorem (Section 5, Eqs. 6–10)**:
Any hypothesis `i*` minimizing `yatracosScore H pHat` over a finite hypothesis class `H` achieves
`TV(p, H i*) ≤ 3 · TV(p, H i₀) + 2 · η` simultaneously for every `i₀` in the class. -/
theorem scheffe_yatracos_three_approx {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (p : FinDist X) (H : Fin (M + 1) → FinDist X) (pHat : Finset X → ℝ) (η : ℝ)
    (hest : ∀ j k : Fin (M + 1),
      |pHat (scheffeSet (H j) (H k)) - eventProb p (scheffeSet (H j) (H k))| ≤ η)
    (iStar : Fin (M + 1))
    (hmin : ∀ i : Fin (M + 1), yatracosScore H pHat iStar ≤ yatracosScore H pHat i)
    (i₀ : Fin (M + 1)) :
    tvDist p (H iStar) ≤ 3 * tvDist p (H i₀) + 2 * η := by
  set S := scheffeSet (H iStar) (H i₀)
  have htv : tvDist (H iStar) (H i₀) = eventProb (H iStar) S - eventProb (H i₀) S :=
    (eventProb_scheffeSet_sub_eq_tvDist (H iStar) (H i₀)).symm
  have h1 : |pHat S - eventProb (H iStar) S| ≤ yatracosScore H pHat iStar :=
    Finset.le_sup'
      (f := fun jk : Fin (M + 1) × Fin (M + 1) =>
        |pHat (scheffeSet (H jk.1) (H jk.2)) - eventProb (H iStar) (scheffeSet (H jk.1) (H jk.2))|)
      (Finset.mem_univ (iStar, i₀))
  have h2 : |pHat S - eventProb (H i₀) S| ≤ yatracosScore H pHat i₀ :=
    Finset.le_sup'
      (f := fun jk : Fin (M + 1) × Fin (M + 1) =>
        |pHat (scheffeSet (H jk.1) (H jk.2)) - eventProb (H i₀) (scheffeSet (H jk.1) (H jk.2))|)
      (Finset.mem_univ (iStar, i₀))
  have hdiff : tvDist (H iStar) (H i₀) ≤
      |pHat S - eventProb (H iStar) S| + |pHat S - eventProb (H i₀) S| := by
    rw [htv]
    have h : eventProb (H iStar) S - eventProb (H i₀) S =
        (pHat S - eventProb (H i₀) S) - (pHat S - eventProb (H iStar) S) := by ring
    rw [h]
    have habs := abs_sub (pHat S - eventProb (H i₀) S) (pHat S - eventProb (H iStar) S)
    linarith [le_abs_self ((pHat S - eventProb (H i₀) S) - (pHat S - eventProb (H iStar) S))]
  have hscore₀ := yatracosScore_le p H pHat η hest i₀
  have hmin₀ := hmin i₀
  have htri := tvDist_triangle p (H i₀) (H iStar)
  rw [tvDist_comm (H i₀) (H iStar)] at htri
  linarith

/-- Existence of a Yatracos minimizer achieving the 3-approximation guarantee over any nonempty
finite hypothesis class `H : Fin (M + 1) → FinDist X`. -/
theorem exists_scheffe_yatracos_learner {X : Type*} [Fintype X] [DecidableEq X] {M : ℕ}
    (p : FinDist X) (H : Fin (M + 1) → FinDist X) (pHat : Finset X → ℝ) (η : ℝ)
    (hest : ∀ j k : Fin (M + 1),
      |pHat (scheffeSet (H j) (H k)) - eventProb p (scheffeSet (H j) (H k))| ≤ η) :
    ∃ iStar : Fin (M + 1), ∀ i₀ : Fin (M + 1),
      tvDist p (H iStar) ≤ 3 * tvDist p (H i₀) + 2 * η := by
  obtain ⟨iStar, _, hiMin⟩ := Finset.exists_min_image Finset.univ (yatracosScore H pHat)
    ⟨0, Finset.mem_univ 0⟩
  exact ⟨iStar, fun i₀ =>
    scheffe_yatracos_three_approx p H pHat η hest iStar (fun i => hiMin i (Finset.mem_univ i)) i₀⟩

/-! ## Appendix A (Claims 5.16–5.18, Eqs. 252–262): Approximate-oracle Scheffé distinguisher -/

/-- Ratio-separated set `S_γ(p, q) = {x | (1 + γ) q(x) ≤ p(x)}` (Appendix A Eq. 252). -/
noncomputable def ratioSeparatedSet {X : Type*} [Fintype X]
    (p q : FinDist X) (γ : ℝ) : Finset X :=
  by classical exact Finset.univ.filter fun x => (1 + γ) * q.prob x ≤ p.prob x

/-- Thin-band set `T_γ(p, q) = {x | q(x) ≤ p(x) < (1 + γ) q(x)}` (Appendix A Eq. 252). -/
noncomputable def thinBandSet {X : Type*} [Fintype X]
    (p q : FinDist X) (γ : ℝ) : Finset X :=
  by classical exact Finset.univ.filter fun x => q.prob x ≤ p.prob x ∧ p.prob x < (1 + γ) * q.prob x

/-- Reverse set `U(p, q) = {x | p(x) < q(x)}` (Appendix A Eq. 253). -/
noncomputable def reverseSet {X : Type*} [Fintype X]
    (p q : FinDist X) : Finset X :=
  by classical exact Finset.univ.filter fun x => p.prob x < q.prob x

/-- **Appendix A Claim 5.18 (Eq. 256)**: restricting the Scheffé mass gap from `S(p, q)` to the
ratio-separated subset `S_γ(p, q) = {x | p(x) ≥ (1 + γ) q(x)}` loses at most `γ`:
`∑_{x ∈ S_γ} (p(x) - q(x)) ≥ TV(p, q) - γ`. -/
theorem claim518_ratioSeparated_mass_gap {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) {γ : ℝ} (hγ : 0 ≤ γ) :
    tvDist p q - γ ≤
      eventProb p (ratioSeparatedSet p q γ) - eventProb q (ratioSeparatedSet p q γ) := by
  classical
  have htv := eventProb_scheffeSet_sub_eq_tvDist p q
  have hband : eventProb p (thinBandSet p q γ) - eventProb q (thinBandSet p q γ) ≤ γ := by
    unfold eventProb thinBandSet
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ x ∈ Finset.univ.filter (fun x => q.prob x ≤ p.prob x ∧ p.prob x < (1 + γ) * q.prob x),
          (p.prob x - q.prob x)
        ≤ ∑ x ∈ Finset.univ.filter (fun x => q.prob x ≤ p.prob x ∧ p.prob x < (1 + γ) * q.prob x),
            γ * q.prob x := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx' := (Finset.mem_filter.mp hx).2
            linarith
      _ = γ * ∑ x ∈ Finset.univ.filter (fun x => q.prob x ≤ p.prob x ∧ p.prob x < (1 + γ) * q.prob x),
            q.prob x := (Finset.mul_sum _ _ _).symm
      _ ≤ γ * ∑ x : X, q.prob x :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun x => q.nonneg x) hγ
      _ = γ := by rw [q.sum_one, mul_one]
  have hpart :
      eventProb p (scheffeSet p q) - eventProb q (scheffeSet p q) =
        (eventProb p (ratioSeparatedSet p q γ) - eventProb q (ratioSeparatedSet p q γ)) +
        (eventProb p (thinBandSet p q γ) - eventProb q (thinBandSet p q γ)) := by
    unfold eventProb scheffeSet ratioSeparatedSet thinBandSet
    simp only [← Finset.sum_sub_distrib, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hq : 0 ≤ q.prob x := q.nonneg x
    by_cases h1 : (1 + γ) * q.prob x ≤ p.prob x
    · have h2 : q.prob x ≤ p.prob x := by nlinarith
      have h3 : ¬ (p.prob x < (1 + γ) * q.prob x) := not_lt.mpr h1
      simp [h1, h2, h3]
    · by_cases h2 : q.prob x ≤ p.prob x
      · have h3 : p.prob x < (1 + γ) * q.prob x := lt_of_not_ge h1
        simp [h1, h2, h3]
      · simp [h1, h2]
  linarith

/-- **Appendix A Eqs. (257)–(262) (Theorem 5.3 / Claims 5.16–5.18)**:
Any randomized `[0, 1]`-valued distinguisher `d` accepting every `x ∈ S_γ(p, q)` with probability
at least `1 - δ` (Claim 5.16) and accepting every `x ∈ U(p, q)` with probability at most `δ`
(Claim 5.17) achieves distinguishing advantage
`E_p[d] - E_q[d] ≥ (1 - δ) · (TV(p, q) - γ) - δ`. -/
theorem approx_scheffe_distinguisher_advantage {X : Type*} [Fintype X] [DecidableEq X]
    (p q : FinDist X) (d : X → ℝ) {γ δ : ℝ}
    (hγ : 0 ≤ γ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hd0 : ∀ x, 0 ≤ d x)
    (hS : ∀ x ∈ ratioSeparatedSet p q γ, 1 - δ ≤ d x)
    (hU : ∀ x ∈ reverseSet p q, d x ≤ δ) :
    (1 - δ) * (tvDist p q - γ) - δ ≤ p.expect d - q.expect d := by
  classical
  have hpoint : ∀ x : X,
      (if (1 + γ) * q.prob x ≤ p.prob x then (1 - δ) * (p.prob x - q.prob x)
       else if p.prob x < q.prob x then δ * (p.prob x - q.prob x)
       else 0) ≤ (p.prob x - q.prob x) * d x := by
    intro x
    have hq : 0 ≤ q.prob x := q.nonneg x
    by_cases h1 : (1 + γ) * q.prob x ≤ p.prob x
    · simp only [h1, ↓reduceIte]
      have hxS : x ∈ ratioSeparatedSet p q γ := by
        unfold ratioSeparatedSet; simp [h1]
      have hdS := hS x hxS
      have hpos : 0 ≤ p.prob x - q.prob x := by nlinarith
      nlinarith
    · simp only [h1, ↓reduceIte]
      by_cases h2 : p.prob x < q.prob x
      · simp only [h2, ↓reduceIte]
        have hxU : x ∈ reverseSet p q := by
          unfold reverseSet; simp [h2]
        have hdU := hU x hxU
        have hneg : p.prob x - q.prob x ≤ 0 := by linarith
        nlinarith
      · simp only [h2, ↓reduceIte]
        exact mul_nonneg (by linarith) (hd0 x)
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpoint x
  have hexp : p.expect d - q.expect d = ∑ x : X, (p.prob x - q.prob x) * d x := by
    unfold expect
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [← hexp] at hsum
  have hsplit :
      (∑ x : X,
        if (1 + γ) * q.prob x ≤ p.prob x then (1 - δ) * (p.prob x - q.prob x)
        else if p.prob x < q.prob x then δ * (p.prob x - q.prob x)
        else 0) =
      (1 - δ) * (eventProb p (ratioSeparatedSet p q γ) - eventProb q (ratioSeparatedSet p q γ)) +
      δ * (eventProb p (reverseSet p q) - eventProb q (reverseSet p q)) := by
    unfold eventProb ratioSeparatedSet reverseSet
    simp only [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hq : 0 ≤ q.prob x := q.nonneg x
    by_cases h1 : (1 + γ) * q.prob x ≤ p.prob x
    · have hnot : ¬ p.prob x < q.prob x := by nlinarith
      simp [h1, hnot]
    · by_cases h2 : p.prob x < q.prob x
      · simp [h1, h2]
      · simp [h1, h2]
  rw [hsplit] at hsum
  have hSgap := claim518_ratioSeparated_mass_gap p q hγ
  have hSscaled :
      (1 - δ) * (tvDist p q - γ) ≤
        (1 - δ) * (eventProb p (ratioSeparatedSet p q γ) - eventProb q (ratioSeparatedSet p q γ)) :=
    mul_le_mul_of_nonneg_left hSgap (by linarith)
  have hUbound : -δ ≤ δ * (eventProb p (reverseSet p q) - eventProb q (reverseSet p q)) := by
    have habs := abs_eventProb_sub_le_tvDist p q (reverseSet p q)
    have hle1 : tvDist p q ≤ 1 := tvDist_le_one p q
    have hge : -1 ≤ eventProb p (reverseSet p q) - eventProb q (reverseSet p q) := by
      linarith [(abs_le.mp habs).1]
    nlinarith
  linarith

end QatlibQuantumMachineLearning.Papers.QDistHard25
