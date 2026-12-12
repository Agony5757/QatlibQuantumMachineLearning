module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.UpdateInvariant
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Exact coupon-collector expectation, tail bounds, and sample-only Algorithm 1

Complements `CouponBoundary.lean` for Theorem 3.1 (Eqs. (25)–(26)) and
Section 3.2.1 / Algorithm 1 of arXiv:2309.00561v1:

1. Exact finite coupon-collector expectation `N · H_N = N · ∑_{j=1}^N 1/j`
   via the Markov absorption recurrence `couponExpected N r`, together with
   exact harmonic comparison bounds `N ln N < N H_N ≤ N (ln N + 1)` for `N ≥ 1`.
2. Finite uniform coupon-coverage tail bound `Pr[uncovered after s draws] ≤ N exp(-s / N)`.
3. Exact layer-by-layer termination of monomial toggling (`≤ n + 1` updates whenever
   every phase observes all minimal-Hamming-weight errors, and `≤ n` when `h 0 = c 0`).
4. End-to-end sample-only exact learning guarantee for Algorithm 1 using ONLY fresh
   unamplified copies of `|ψ(c)⟩` (no coherent reflection required): with
   `s = ⌈2^n (n ln 2 + ln (20 (n + 1)))⌉₊` shots per phase and `n + 1` phases,
   failure probability is at most `1 / 20` and total uniform quantum example count is
   `(n + 1) * s = O(n² · 2^n)`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

/-! ## Exact finite harmonic coupon-collector expectation (repaired Theorem 3.1) -/

/-- Exact harmonic number `H_N = ∑_{j=0}^{N-1} 1 / (j + 1)`. -/
noncomputable def harmonicNum (N : ℕ) : ℝ :=
  ∑ j ∈ range N, (1 : ℝ) / ((j : ℝ) + 1)

/-- Expected remaining uniform draws from `N` coupons when `r` coupons remain unseen,
characterized by the exact one-step absorption recurrence:
`E(0) = 0`, `E(r + 1) = 1 + (1 - (r + 1)/N) E(r + 1) + ((r + 1)/N) E(r)`
(solved to `E(r + 1) = N / (r + 1) + E(r)`). -/
noncomputable def couponExpected (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => (N : ℝ) / ((r : ℝ) + 1) + couponExpected N r

/-- The harmonic absorption recurrence satisfies the exact Markov step equation
for every `1 ≤ r ≤ N`. -/
theorem couponExpected_markov_eq (N r : ℕ) (hN : 0 < N) :
    couponExpected N (r + 1) =
      1 + (1 - ((r : ℝ) + 1) / (N : ℝ)) * couponExpected N (r + 1) +
        (((r : ℝ) + 1) / (N : ℝ)) * couponExpected N r := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hrpos : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [couponExpected]
  field_simp [hNpos, hrpos]
  ring

/-- Closed form of the exact finite coupon-collector expectation:
starting from `N` unseen coupons, the expected covering time is `N · H_N`. -/
theorem couponExpected_full_eq (N : ℕ) :
    couponExpected N N = (N : ℝ) * harmonicNum N := by
  have hgen : ∀ r, couponExpected N r = (N : ℝ) * harmonicNum r := by
    intro r
    induction r with
    | zero => simp [couponExpected, harmonicNum]
    | succ r ih =>
      rw [couponExpected, ih, harmonicNum, harmonicNum, sum_range_succ, mul_add]
      ring
  exact hgen N

/-- Strict upper bound `log (k + 2) - log (k + 1) < 1 / (k + 1)` and lower bound
`1 / (k + 2) < log (k + 2) - log (k + 1)` for natural numbers `k`. -/
private theorem log_succ_sub_bounds (k : ℕ) :
    (1 : ℝ) / ((k : ℝ) + 2) < Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ∧
      Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) < (1 : ℝ) / ((k : ℝ) + 1) := by
  have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hdiv : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) =
      Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := (Real.log_div h2.ne' h1.ne').symm
  rw [hdiv]
  constructor
  · have hpos : (0 : ℝ) < ((k : ℝ) + 1) / ((k : ℝ) + 2) := by positivity
    have hne : ((k : ℝ) + 1) / ((k : ℝ) + 2) ≠ 1 := by
      intro heq
      have := (div_eq_one_iff_eq h2.ne').mp heq
      linarith
    have hlt := Real.log_lt_sub_one_of_pos hpos hne
    have hneg : Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) =
        -Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1)) := by
      rw [← Real.log_inv, inv_div]
    rw [hneg] at hlt
    have hsub : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(1 / ((k : ℝ) + 2)) := by
      field_simp [h2.ne']; ring
    linarith
  · have hpos : (0 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1) := by positivity
    have hne : ((k : ℝ) + 2) / ((k : ℝ) + 1) ≠ 1 := by
      intro heq
      have := (div_eq_one_iff_eq h1.ne').mp heq
      linarith
    have hlt := Real.log_lt_sub_one_of_pos hpos hne
    have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
      field_simp [h1.ne']; ring
    linarith

/-- Exact harmonic comparison bounds for every `N ≥ 1`:
`log (N + 1) < H_N` (hence `log N < H_N`) and `H_N ≤ log N + 1` (explaining why Eq. (26)
`N ln N` strictly underestimates the true finite expectation `N H_N` for every `N ≥ 1`, while
remaining asymptotically equivalent). -/
theorem harmonicNum_bounds {N : ℕ} (hN : 1 ≤ N) :
    Real.log (N : ℝ) < harmonicNum N ∧ harmonicNum N ≤ Real.log (N : ℝ) + 1 := by
  have hstrong : ∀ m : ℕ,
      Real.log ((m : ℝ) + 2) < harmonicNum (m + 1) ∧
        harmonicNum (m + 1) ≤ Real.log ((m : ℝ) + 1) + 1 := by
    intro m
    induction m with
    | zero =>
      have hlog2 : Real.log 2 < 1 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
        linarith
      simp [harmonicNum]
      exact hlog2
    | succ m ih =>
      have hstep1 := log_succ_sub_bounds (m + 1)
      have hstep0 := log_succ_sub_bounds m
      have hharm : harmonicNum (m + 2) = harmonicNum (m + 1) + 1 / ((m : ℝ) + 2) := by
        unfold harmonicNum
        rw [sum_range_succ]
        push_cast
        ring
      have hcast1 : ((m + 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 3 := by push_cast; ring
      have hcast2 : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
      rw [hharm, hcast1, hcast2]
      have hstep1' : Real.log ((m : ℝ) + 3) - Real.log ((m : ℝ) + 2) < 1 / ((m : ℝ) + 2) := by
        have h := hstep1.2
        rw [hcast1, hcast2] at h
        exact h
      constructor
      · linarith [ih.1, hstep1']
      · linarith [ih.2, hstep0.1]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hs := hstrong m
  have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  have hlt : Real.log ((m : ℝ) + 1) < Real.log ((m : ℝ) + 2) :=
    Real.log_lt_log (by positivity) (by linarith)
  exact ⟨lt_trans hlt hs.1, hs.2⟩

/-- Exact finite-`N` bounds on the coupon-collector expected covering time:
`N ln N < E[T_N] ≤ N (ln N + 1)` for every `N ≥ 1`. -/
theorem couponExpected_log_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) < couponExpected N N ∧
      couponExpected N N ≤ (N : ℝ) * (Real.log (N : ℝ) + 1) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hlo, hhi⟩ := harmonicNum_bounds hN
  rw [couponExpected_full_eq]
  exact ⟨mul_lt_mul_of_pos_left hlo hNpos, mul_le_mul_of_nonneg_left hhi hNpos.le⟩

/-! ## Finite uniform coupon-collector tail bound -/

/-- Exact uniform probability law on a nonempty finite type `I`. -/
noncomputable def uniformFinDist (I : Type) [Fintype I] [Nonempty I] : FinDist I where
  prob _ := (Fintype.card I : ℝ)⁻¹
  nonneg _ := by positivity
  sum_one := by
    simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_ne_zero]

/-- Probability that `s` i.i.d. uniform draws from `I` miss a fixed element `x` equals
`(1 - 1 / |I|)^s`. -/
theorem uniform_miss_single_eq (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
    (s : ℕ) (x : I) :
    (uniformFinDist I).probEvent (L := s) (fun r => ∀ j, r j ≠ x) =
      (1 - (Fintype.card I : ℝ)⁻¹) ^ s := by
  let bad : Finset I := univ.filter (fun y => y ≠ x)
  have hset : (univ : Finset (Fin s → I)).filter (fun r => ∀ j, r j ≠ x) =
      Fintype.piFinset (fun _ : Fin s => bad) := by
    ext r
    simp [bad, Fintype.mem_piFinset]
  have hbad : (∑ y ∈ bad, (uniformFinDist I).prob y) = 1 - (Fintype.card I : ℝ)⁻¹ := by
    have hcard : bad.card = Fintype.card I - 1 := by
      have : bad = univ.erase x := by
        ext y; simp [bad, mem_erase]
      rw [this, card_erase_of_mem (mem_univ x), card_univ]
    have hpos : 1 ≤ Fintype.card I := Fintype.card_pos
    simp only [uniformFinDist, sum_const, hcard, nsmul_eq_mul]
    have hN : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Nat.cast_sub hpos, Nat.cast_one]
    field_simp [hN]
  rw [FinDist.probEvent, hset]
  change (∑ r ∈ Fintype.piFinset (fun _ : Fin s => bad), ∏ j, (uniformFinDist I).prob (r j)) = _
  rw [← Finset.prod_univ_sum (t := fun _ : Fin s => bad) (f := fun _ y => (uniformFinDist I).prob y),
    hbad]
  simp

/-- Finite coupon-collector union bound: `s` i.i.d. uniform draws from `I` fail to cover
all of `I` with probability at most `|I| · (1 - 1/|I|)^s ≤ |I| · exp(-s / |I|)`. -/
theorem coupon_uncovered_prob_le (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (s : ℕ) :
    (uniformFinDist I).probEvent (L := s) (fun r => ∃ x : I, ∀ j, r j ≠ x) ≤
      (Fintype.card I : ℝ) * (1 - (Fintype.card I : ℝ)⁻¹) ^ s ∧
    (Fintype.card I : ℝ) * (1 - (Fintype.card I : ℝ)⁻¹) ^ s ≤
      (Fintype.card I : ℝ) * Real.exp (-(s : ℝ) / (Fintype.card I : ℝ)) := by
  have hNpos : (0 : ℝ) < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h1le : (1 : ℝ) ≤ (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hbase_nonneg : 0 ≤ 1 - (Fintype.card I : ℝ)⁻¹ := by
    have : (Fintype.card I : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1le
    linarith
  constructor
  · unfold FinDist.probEvent
    rw [sum_filter]
    have hterm (x : I) :
        ∑ r ∈ (univ : Finset (Fin s → I)).filter (fun r => ∀ j, r j ≠ x),
          (uniformFinDist I).probOf r = (1 - (Fintype.card I : ℝ)⁻¹) ^ s :=
      uniform_miss_single_eq I s x
    have hpt (r : Fin s → I) :
        (if ∃ x : I, ∀ j, r j ≠ x then (uniformFinDist I).probOf r else 0) ≤
          ∑ x : I, if ∀ j, r j ≠ x then (uniformFinDist I).probOf r else 0 := by
      have hpr : 0 ≤ (uniformFinDist I).probOf r :=
        Finset.prod_nonneg fun j _ => (uniformFinDist I).nonneg (r j)
      by_cases hex : ∃ x : I, ∀ j, r j ≠ x
      · rw [ite_eq_left hex]
        rcases hex with ⟨x₀, hx₀⟩
        have hle := single_le_sum (f := fun x : I =>
            if ∀ j, r j ≠ x then (uniformFinDist I).probOf r else 0)
          (fun x _ => by split_ifs <;> linarith) (mem_univ x₀)
        rwa [ite_eq_left hx₀] at hle
      · rw [ite_eq_right hex]
        exact Finset.sum_nonneg fun x _ => by split_ifs <;> linarith
    calc
      ∑ r : Fin s → I, (if ∃ x : I, ∀ j, r j ≠ x then (uniformFinDist I).probOf r else 0)
        ≤ ∑ r : Fin s → I, ∑ x : I, (if ∀ j, r j ≠ x then (uniformFinDist I).probOf r else 0) :=
            Finset.sum_le_sum fun r _ => hpt r
      _ = ∑ x : I, ∑ r : Fin s → I, (if ∀ j, r j ≠ x then (uniformFinDist I).probOf r else 0) :=
            Finset.sum_comm
      _ = ∑ x : I, (1 - (Fintype.card I : ℝ)⁻¹) ^ s := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← sum_filter, hterm x]
      _ = (Fintype.card I : ℝ) * (1 - (Fintype.card I : ℝ)⁻¹) ^ s := by
            simp [Finset.sum_const, nsmul_eq_mul]
  · refine mul_le_mul_of_nonneg_left ?_ hNpos.le
    have hexp1 : 1 - (Fintype.card I : ℝ)⁻¹ ≤ Real.exp (-(Fintype.card I : ℝ)⁻¹) := by
      have h := Real.add_one_le_exp (-(Fintype.card I : ℝ)⁻¹)
      linarith
    calc
      (1 - (Fintype.card I : ℝ)⁻¹) ^ s
        ≤ (Real.exp (-(Fintype.card I : ℝ)⁻¹)) ^ s :=
            pow_le_pow_left₀ hbase_nonneg hexp1 s
      _ = Real.exp ((s : ℝ) * (-(Fintype.card I : ℝ)⁻¹)) := by
            rw [← Real.exp_nat_mul]
      _ = Real.exp (-(s : ℝ) / (Fintype.card I : ℝ)) := by
            congr 1; ring

/-! ## Layer-by-layer `≤ n + 1` termination and sample-only Algorithm 1 -/

/-- If `E ⊆ tnnErrors c h` contains every error of Hamming weight at most `w` (and `h` has no
errors of weight strictly less than `w`), then after `toggleErrors h E` there are no errors of
weight at most `w`. -/
theorem toggleErrors_clears_layer {n : ℕ} (c h : Reg n → Bool) (E : Finset (Reg n)) (w : ℕ)
    (hbelow : ∀ x : Reg n, controlWeight x < w → h x = c x)
    (hsound : E ⊆ tnnErrors c h)
    (hlayer : ∀ x : Reg n, controlWeight x = w → h x ≠ c x → x ∈ E) :
    ∀ x : Reg n, controlWeight x ≤ w → toggleErrors h E x = c x := by
  intro x hxw
  have hmin : ∀ u ∈ E, controlWeight x ≤ controlWeight u := by
    intro u hu
    have herr : h u ≠ c u := (mem_filter.mp (hsound hu)).2
    have hwu : w ≤ controlWeight u := by
      by_contra hlt
      exact herr (hbelow u (Nat.lt_of_not_ge hlt))
    exact le_trans hxw hwu
  rw [toggleErrors_minimal h E x hmin]
  by_cases hxe : x ∈ E
  · have herr : h x ≠ c x := (mem_filter.mp (hsound hxe)).2
    rw [ite_eq_left hxe]
    cases hx : h x <;> cases hc : c x <;> simp_all
  · rw [ite_eq_right hxe]
    by_cases hlt : controlWeight x < w
    · exact hbelow x hlt
    · have heq : controlWeight x = w := by omega
      by_contra herr
      exact hxe (hlayer x heq herr)

/-- In particular, if `E = tnnErrors c h` (every error is observed in the phase) and `h` has
no errors of Hamming weight `< w`, then `toggleErrors h E` has no errors of weight `< w + 1`. -/
theorem toggleErrors_all_advances_layer {n : ℕ} (c h : Reg n → Bool) (w : ℕ)
    (hbelow : ∀ x : Reg n, controlWeight x < w → h x = c x) :
    ∀ x : Reg n, controlWeight x < w + 1 → toggleErrors h (tnnErrors c h) x = c x := by
  intro x hx
  exact toggleErrors_clears_layer c h (tnnErrors c h) w hbelow Subset.rfl
    (fun y _ hy => mem_filter.mpr ⟨mem_univ y, hy⟩) x (by omega)

/-- Exact deterministic layer bound: iterating full-error toggling at most `n + 1` times from
any initial hypothesis `h` reaches `c` (and at most `n` times if `h (ZeroStr n) = c (ZeroStr n)`). -/
theorem full_error_toggle_reaches_target {n : ℕ} (c h : Reg n → Bool) :
    Nat.iterate (fun g => toggleErrors g (tnnErrors c g)) (n + 1) h = c := by
  have hinv : ∀ k : ℕ, ∀ x : Reg n, controlWeight x < k →
      Nat.iterate (fun g => toggleErrors g (tnnErrors c g)) k h x = c x := by
    intro k
    induction k with
    | zero => intro x hx; omega
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact toggleErrors_all_advances_layer c _ k ih
  funext x
  have hw : controlWeight x < n + 1 := by
    have : controlWeight x ≤ n := by simpa [controlWeight] using card_le_univ (controlSet x)
    omega
  exact hinv (n + 1) x hw

/-- The unamplified sample-only readout law of Algorithm 1 on `s` fresh copies of `T(h)|ψ(c)⟩`. -/
noncomputable def naiveReadoutLaw {n : ℕ} (c h : Reg n → Bool) : FinDist (Reg n × Bool) :=
  basisReadout (ApplyGate (tnnGate h) (uniformExample c))
    (normalized_applyGate (tnnGate_unitary h) (uniformExample_normalized c))

/-- Distinct misclassified inputs collected from `s` fresh measurements in Algorithm 1. -/
def naiveErrors {n s : ℕ} (r : Fin s → Reg n × Bool) : Finset (Reg n) :=
  univ.filter fun x => ∃ j : Fin s, r j = (x, true)

/-- Every positive-probability measurement record of Algorithm 1 contains only genuine errors. -/
theorem naiveErrors_sound {n s : ℕ} (c h : Reg n → Bool) (r : Fin s → Reg n × Bool)
    (hr : (naiveReadoutLaw c h).probOf r ≠ 0) : naiveErrors r ⊆ tnnErrors c h := by
  intro x hx
  obtain ⟨j, hj⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ x, ?_⟩
  intro heq
  apply hr
  unfold FinDist.probOf
  apply prod_eq_zero (mem_univ j)
  change BornProb (ApplyGate (tnnGate h) (uniformExample c)) (r j) = 0
  rw [hj, tnn_readout_graph, uniformExample_born]
  simp [heq]

/-- Probability that `s` fresh copies of `T(h)|ψ(c)⟩` miss at least one input in `Reg n`
(and hence might fail to observe all errors `tnnErrors c h`) is at most
`2^n · exp(-s / 2^n)`. -/
theorem naive_phase_miss_all_errors_le {n s : ℕ} (c h : Reg n → Bool) :
    (naiveReadoutLaw c h).probEvent (L := s) (fun r => naiveErrors r ≠ tnnErrors c h) ≤
      (2 : ℝ) ^ n * Real.exp (-(s : ℝ) / (2 : ℝ) ^ n) := by
  -- Compare with covering all inputs under `uniformFinDist (Reg n)` via the bijection `x ↦ (x, c x XOR h x)`
  let embed : Reg n → Reg n × Bool := fun x => (x, Bool.xor (c x) (h x))
  have hembed_inj : Function.Injective embed := fun _ _ he => congrArg Prod.fst he
  have hprob_embed (x : Reg n) :
      (naiveReadoutLaw c h).prob (embed x) = (uniformFinDist (Reg n)).prob x := by
    change BornProb (ApplyGate (tnnGate h) (uniformExample c)) (x, Bool.xor (c x) (h x)) =
      (Fintype.card (Reg n) : ℝ)⁻¹
    rw [tnn_readout_graph, uniformExample_born]
    simp
  have hprob_off (z : Reg n × Bool) (hz : z ≠ embed z.1) : (naiveReadoutLaw c h).prob z = 0 := by
    change BornProb (ApplyGate (tnnGate h) (uniformExample c)) z = 0
    rcases z with ⟨x, b⟩
    rw [tnn_readout_graph, uniformExample_born]
    have hne : Bool.xor (c x) (h x) ≠ b := fun he => hz (Prod.ext rfl he.symm)
    simp [hne]
  -- Pull back the `s`-sample sum over `Fin s → Reg n × Bool` onto `Fin s → Reg n`
  let lift : (Fin s → Reg n) → (Fin s → Reg n × Bool) := fun f j => embed (f j)
  have hlift_inj : Function.Injective lift := by
    intro f g hfg
    funext j
    exact hembed_inj (congrFun hfg j)
  have hlift_prob (f : Fin s → Reg n) :
      (naiveReadoutLaw c h).probOf (lift f) = (uniformFinDist (Reg n)).probOf f := by
    unfold FinDist.probOf
    refine Finset.prod_congr rfl fun j _ => hprob_embed (f j)
  have hmiss_sub :
      (naiveReadoutLaw c h).probEvent (L := s) (fun r => naiveErrors r ≠ tnnErrors c h) ≤
        (uniformFinDist (Reg n)).probEvent (L := s) (fun f => ∃ x : Reg n, ∀ j, f j ≠ x) := by
    unfold FinDist.probEvent
    let S₁ := (univ : Finset (Fin s → Reg n × Bool)).filter (fun r => naiveErrors r ≠ tnnErrors c h)
    let S₂ := (univ : Finset (Fin s → Reg n)).filter (fun f => ∃ x : Reg n, ∀ j, f j ≠ x)
    -- Every nonzero-probability `r ∈ S₁` is of the form `lift f` with `f ∈ S₂`
    calc
      ∑ r ∈ S₁, (naiveReadoutLaw c h).probOf r
        = ∑ r ∈ S₁.filter (fun r => r ∈ univ.image lift), (naiveReadoutLaw c h).probOf r := by
            symm
            refine sum_subset (filter_subset _ _) fun r hr hnot => ?_
            rw [mem_filter] at hnot
            have hnotimg : r ∉ univ.image lift := fun himg => hnot ⟨hr, himg⟩
            have hex : ∃ j, r j ≠ embed (r j).1 := by
              by_contra hall
              push Not at hall
              apply hnotimg
              exact mem_image.mpr ⟨fun j => (r j).1, mem_univ _, funext fun j => (hall j).symm⟩
            rcases hex with ⟨j, hj⟩
            exact prod_eq_zero (mem_univ j) (hprob_off (r j) hj)
      _ ≤ ∑ r ∈ S₂.image lift, (naiveReadoutLaw c h).probOf r := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ =>
              Finset.prod_nonneg fun j _ => (naiveReadoutLaw c h).nonneg (r j)
            intro r hr
            obtain ⟨hr1, hrimg⟩ := mem_filter.mp hr
            obtain ⟨f, _, rfl⟩ := mem_image.mp hrimg
            refine mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ f, ?_⟩, rfl⟩
            have hne := (mem_filter.mp hr1).2
            by_contra hcov
            push Not at hcov
            apply hne
            ext x
            simp only [naiveErrors, tnnErrors, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨j, hj⟩
              have hfx : f j = x := congrArg Prod.fst hj
              have hbit : Bool.xor (c (f j)) (h (f j)) = true := congrArg Prod.snd hj
              rw [hfx] at hbit
              cases hc : c x <;> cases hh : h x <;> simp_all
            · intro herr
              obtain ⟨j, hj⟩ := hcov x
              refine ⟨j, Prod.ext hj ?_⟩
              dsimp [lift, embed]
              rw [hj]
              cases hc : c x <;> cases hh : h x <;> simp_all
      _ = ∑ f ∈ S₂, (uniformFinDist (Reg n)).probOf f := by
            rw [sum_image (fun a _ b _ hab => hlift_inj hab)]
            refine sum_congr rfl fun f _ => hlift_prob f
  have hcup := coupon_uncovered_prob_le (Reg n) s
  have hcard : (Fintype.card (Reg n) : ℝ) = (2 : ℝ) ^ n := by
    rw [card_reg]; push_cast; rfl
  rw [hcard] at hcup
  exact le_trans hmiss_sub (le_trans hcup.1 hcup.2)

/-- Recursive failure probability of sample-only Algorithm 1 over `t` adaptive phases, each
taking `s` fresh unamplified copies of `T(h)|ψ(c)⟩` and stopping on empty `naiveErrors`. -/
noncomputable def naiveRisk {n : ℕ} (c : Reg n → Bool) (s : ℕ) : ℕ → (Reg n → Bool) → ℝ
  | 0, h => if h = c then 0 else 1
  | t + 1, h =>
      ∑ r : Fin s → Reg n × Bool, (naiveReadoutLaw c h).probOf r *
        (if naiveErrors r = ∅ then (if h = c then 0 else 1)
         else naiveRisk c s t (toggleErrors h (naiveErrors r)))

/-- Layer-by-layer adaptive risk bound for sample-only Algorithm 1: if `h` already agrees with
`c` on all inputs of Hamming weight `< w` and `n + 1 - w ≤ t`, then `naiveRisk c s t h` is at
most `(n + 1 - w) · 2^n · exp(-s / 2^n)`. -/
theorem naiveRisk_layer_le {n : ℕ} (c : Reg n → Bool) (s : ℕ) :
    ∀ (k : ℕ) (h : Reg n → Bool),
      (∀ x : Reg n, controlWeight x < n + 1 - k → h x = c x) →
      naiveRisk c s k h ≤ (k : ℝ) * ((2 : ℝ) ^ n * Real.exp (-(s : ℝ) / (2 : ℝ) ^ n)) := by
  intro k
  induction k with
  | zero =>
    intro h hagree
    have heq : h = c := by
      funext x
      have hw : controlWeight x < n + 1 - 0 := by
        have : controlWeight x ≤ n := by simpa [controlWeight] using card_le_univ (controlSet x)
        omega
      exact hagree x hw
    simp [naiveRisk, heq]
  | succ k ih =>
    intro h hagree
    have hprob_sum : ∑ r : Fin s → Reg n × Bool, (naiveReadoutLaw c h).probOf r = 1 := by
      unfold FinDist.probOf
      rw [← Fintype.prod_sum]
      simp [(naiveReadoutLaw c h).sum_one]
    have hrisk_le_one : ∀ t g, naiveRisk c s t g ≤ 1 := by
      intro t
      induction t with
      | zero => intro g; unfold naiveRisk; split_ifs <;> norm_num
      | succ t iht =>
        intro g
        unfold naiveRisk
        calc
          ∑ r, (naiveReadoutLaw c g).probOf r * _
            ≤ ∑ r, (naiveReadoutLaw c g).probOf r * 1 := by
                refine sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_
                  (Finset.prod_nonneg fun j _ => (naiveReadoutLaw c g).nonneg (r j))
                split_ifs
                · norm_num
                · norm_num
                · exact iht _
          _ = 1 := by
                simp only [mul_one]
                unfold FinDist.probOf
                rw [← Fintype.prod_sum]
                simp [(naiveReadoutLaw c g).sum_one]
    by_cases heq : h = c
    · -- Already exact: `naiveErrors r = ∅` for every positive-probability record, so risk is 0
      subst heq
      have hzero : naiveRisk h s (k + 1) h = 0 := by
        unfold naiveRisk
        refine sum_eq_zero fun r _ => ?_
        by_cases hr : (naiveReadoutLaw h h).probOf r = 0
        · rw [hr, zero_mul]
        · have hsnd := naiveErrors_sound h h r hr
          have hempty : naiveErrors r = ∅ := by
            have : tnnErrors h h = ∅ := by simp [tnnErrors]
            rw [this] at hsnd
            exact subset_empty.mp hsnd
          simp [hempty]
      rw [hzero]
      positivity
    · -- `h ≠ c`: split each record `r` on whether `naiveErrors r = tnnErrors c h`
      have hne_err : tnnErrors c h ≠ ∅ := by
        intro hemp
        apply heq
        funext x
        by_contra hne
        have : x ∈ tnnErrors c h := mem_filter.mpr ⟨mem_univ x, hne⟩
        rw [hemp] at this
        simp at this
      let p : ℝ := (2 : ℝ) ^ n * Real.exp (-(s : ℝ) / (2 : ℝ) ^ n)
      have hnext : naiveRisk c s k (toggleErrors h (tnnErrors c h)) ≤ (k : ℝ) * p := by
        apply ih
        intro x hx
        by_cases hkn : k ≤ n
        · have hstep := toggleErrors_all_advances_layer c h (n - k) (by
            intro y hy; exact hagree y (by omega))
          exact hstep x (by omega)
        · -- `k ≥ n + 1`: `n + 1 - k = 0`, vacuously true
          omega
      unfold naiveRisk
      calc
        ∑ r : Fin s → Reg n × Bool, (naiveReadoutLaw c h).probOf r *
            (if naiveErrors r = ∅ then (if h = c then 0 else 1)
             else naiveRisk c s k (toggleErrors h (naiveErrors r)))
          ≤ ∑ r : Fin s → Reg n × Bool,
              ((if naiveErrors r ≠ tnnErrors c h then (naiveReadoutLaw c h).probOf r else 0) +
                (naiveReadoutLaw c h).probOf r * ((k : ℝ) * p)) := by
              refine sum_le_sum fun r _ => ?_
              have hpr : 0 ≤ (naiveReadoutLaw c h).probOf r :=
                Finset.prod_nonneg fun j _ => (naiveReadoutLaw c h).nonneg (r j)
              by_cases hall : naiveErrors r = tnnErrors c h
              · rw [ite_eq_right (not_not.mpr hall), zero_add, ite_eq_right (by rwa [hall]), hall]
                exact mul_le_mul_of_nonneg_left hnext hpr
              · rw [ite_eq_left hall]
                have hbody : (if naiveErrors r = ∅ then (if h = c then (0 : ℝ) else 1)
                    else naiveRisk c s k (toggleErrors h (naiveErrors r))) ≤ 1 := by
                  by_cases hemp : naiveErrors r = ∅
                  · rw [ite_eq_left hemp, ite_eq_right heq]
                  · rw [ite_eq_right hemp]
                    exact hrisk_le_one k _
                have h1 := mul_le_mul_of_nonneg_left hbody hpr
                have hkp : 0 ≤ (naiveReadoutLaw c h).probOf r * ((k : ℝ) * p) := by
                  have : 0 ≤ p := by positivity
                  positivity
                linarith
        _ = (naiveReadoutLaw c h).probEvent (L := s) (fun r => naiveErrors r ≠ tnnErrors c h) +
              (k : ℝ) * p := by
              rw [sum_add_distrib, ← sum_filter, ← sum_mul, hprob_sum, one_mul]
              rfl
        _ ≤ p + (k : ℝ) * p := add_le_add (naive_phase_miss_all_errors_le c h) le_rfl
        _ = ((k + 1 : ℕ) : ℝ) * p := by push_cast; ring

/-- Shot count per phase for 95%-confidence sample-only Algorithm 1:
`s(n) = ⌈2^n · log (20 · (n + 1) · 2^n)⌉₊ = Θ(n · 2^n)`. -/
noncomputable def naivePhaseShots (n : ℕ) : ℕ :=
  ⌈(2 : ℝ) ^ n * Real.log (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n)⌉₊

/-- **Algorithm 1 end-to-end sample-only exact learning theorem (c008)**:
Using ONLY fresh unamplified uniform quantum examples (zero coherent reflections),
`n + 1` adaptive phases of `naivePhaseShots n` measurements each achieve exact learning
with failure probability at most `1 / 20` and total uniform quantum example count
`(n + 1) * naivePhaseShots n = O(n² · 2^n)`. -/
theorem naive_algorithm1_95_exact_learning (n : ℕ) (c h : Reg n → Bool) :
    naiveRisk c (naivePhaseShots n) (n + 1) h ≤ 1 / 20 ∧
      ((n + 1) * naivePhaseShots n : ℝ) ≤
        ((n : ℝ) + 1) * ((2 : ℝ) ^ n * Real.log (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n) + 1) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hn1pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have harg_gt1 : (1 : ℝ) < 20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n := by
    have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  have hlog_nonneg : 0 ≤ Real.log (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n) :=
    Real.log_nonneg harg_gt1.le
  have hs_ge : (2 : ℝ) ^ n * Real.log (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n) ≤
      (naivePhaseShots n : ℝ) := Nat.le_ceil _
  have hs_le : (naivePhaseShots n : ℝ) ≤
      (2 : ℝ) ^ n * Real.log (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg h2pos.le hlog_nonneg)).le
  constructor
  · have hlayer := naiveRisk_layer_le c (naivePhaseShots n) (n + 1) h (by intro x hx; omega)
    refine le_trans hlayer ?_
    have hexp_arg : -(naivePhaseShots n : ℝ) / (2 : ℝ) ^ n ≤
        -Real.log (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n) := by
      rw [div_le_iff₀ h2pos]
      linarith
    have hexp_le : Real.exp (-(naivePhaseShots n : ℝ) / (2 : ℝ) ^ n) ≤
        (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n)⁻¹ := by
      calc
        Real.exp (-(naivePhaseShots n : ℝ) / (2 : ℝ) ^ n)
          ≤ Real.exp (-Real.log (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n)) :=
              Real.exp_le_exp.mpr hexp_arg
        _ = (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n)⁻¹ := by
              rw [Real.exp_neg, Real.exp_log (by linarith)]
    calc
      ((n + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ n * Real.exp (-(naivePhaseShots n : ℝ) / (2 : ℝ) ^ n))
        ≤ ((n : ℝ) + 1) * ((2 : ℝ) ^ n * (20 * ((n : ℝ) + 1) * (2 : ℝ) ^ n)⁻¹) := by
            push_cast
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le h2pos.le) hn1pos.le
      _ = 1 / 20 := by
            field_simp [h2pos.ne', hn1pos.ne']
  · exact mul_le_mul_of_nonneg_left hs_le hn1pos.le

end QatlibQuantumMachineLearning.Papers.ExactTNN23
