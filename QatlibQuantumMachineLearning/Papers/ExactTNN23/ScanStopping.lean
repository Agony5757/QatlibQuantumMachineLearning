module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.CoherentSweep
public import QatlibQuantumMachineLearning.Papers.ExactTNN23.HalfWindow
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Readout confidence and access cost for one TNN scan

Propositions 3.2 and 3.3 of arXiv:2309.00561v1 concern one fixed hypothesis.
The law below samples a fresh circuit independently for every shot of each round.
The access ledger separates those shots from all coherent preparations and inverses.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

variable {n M s : ℕ}

/-- The minimum positive error angle on the n-bit domain in Eq. (11). -/
noncomputable def minAngle (n : ℕ) : ℝ := Real.arcsin (Real.sqrt (((2 : ℝ) ^ n)⁻¹))

/-- An explicit legal endpoint of the sweep of Definition 3.2. -/
theorem tnn_cap_minimizes (n : ℕ) : IsAngleCap (minAngle n) (angleCap (minAngle n)) :=
  angleCap_minimizes (Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by positivity)))

/-- Proposition 3.2 for every minimizer, including tie cases and the all-wrong hypothesis. -/
theorem tnn_sweep_half (c h : Reg n → Bool) (he : (tnnErrors c h).Nonempty)
    (hM : IsAngleCap (minAngle n) M) :
    ∃ m ≤ M, 1 / 2 ≤ MeasureProb (tnnRound c h m) (labelOne (Reg n)) := by
  let p := ((tnnErrors c h).card : ℝ) / (2 : ℝ) ^ n
  have hfloor : ((2 : ℝ) ^ n)⁻¹ ≤ p := by
    have hf := tnn_bitstring_error_floor c h he
    rw [tnn_bitstring_error_probability] at hf
    exact hf
  by_cases hhalf : 1 / 2 ≤ p
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [tnnRound, pow_zero, applyGate_one, tnn_bitstring_error_probability]
    exact hhalf
  have hp : 0 < p := lt_of_lt_of_le (by positivity) hfloor
  have hroot : Real.sqrt p < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hp.le (by linarith)
  let θ := Real.arcsin (Real.sqrt p)
  have hθ : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hp)
  have hu : θ < Real.pi / 2 := Real.arcsin_lt_pi_div_two.mpr hroot
  have h₀ : 0 < minAngle n := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hl : minAngle n ≤ θ := Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hfloor)
  obtain ⟨m, hm, h1, h2⟩ := angleCap_crossing h₀ hl hu.le hM
  have hsin : p = Real.sin θ ^ 2 := by
    rw [show θ = Real.arcsin (Real.sqrt p) from rfl,
      Real.sin_arcsin (by linarith [Real.sqrt_nonneg p]) hroot.le, Real.sq_sqrt hp.le]
  refine ⟨m, hm, ?_⟩
  rw [tnn_round_born c h θ m hθ hu hsin]
  exact half_le_sin_sq h1 h2

/-- The law of an individual readout at the selected iteration count. -/
noncomputable def roundLaw (c h : Reg n → Bool) (m : ℕ) : FinDist (Reg n × Bool) :=
  basisReadout (tnnRound c h m) (tnn_round_normalized c h m)

/-- Outcomes of all s readouts at every iteration count from zero to M. -/
abbrev SweepRecord (n M s : ℕ) := Fin (M + 1) → Fin s → Reg n × Bool

/-- Independent amplitude-amplified circuit shots at every scheduled iteration count. -/
noncomputable def sweepLaw (c h : Reg n → Bool) (M s : ℕ) : FinDist (SweepRecord n M s) where
  prob r := ∏ i, (roundLaw c h i.val).probOf (r i)
  nonneg r := by
    apply prod_nonneg
    intro i _
    unfold FinDist.probOf
    apply prod_nonneg
    exact fun j _ => (roundLaw c h i.val).nonneg (r i j)
  sum_one := by
    change (∑ r ∈ Fintype.piFinset (fun _ : Fin (M + 1) =>
        (univ : Finset (Fin s → Reg n × Bool))), ∏ i, (roundLaw c h i.val).probOf (r i)) = 1
    rw [← Finset.prod_univ_sum (t := fun _ : Fin (M + 1) => (univ : Finset (Fin s → Reg n × Bool)))
      (f := fun i r => (roundLaw c h i.val).probOf r)]
    simp [FinDist.sum_probOf]

/-- The probability of the empty error record in Eq. (20). -/
noncomputable def sweepMiss (c h : Reg n → Bool) (M s : ℕ) : ℝ :=
  ∑ r ∈ (univ : Finset (SweepRecord n M s)).filter (fun r => ∀ i j, ¬ (r i j).2 = true),
    (sweepLaw c h M s).prob r

/-- Expand the probability of the actual joint event into its per-round miss masses. -/
theorem sweepMiss_eq_product (c h : Reg n → Bool) (M s : ℕ) :
    sweepMiss c h M s =
      ∏ i : Fin (M + 1), (1 - MeasureProb (tnnRound c h i.val) (labelOne (Reg n))) ^ s := by
  let misses := (univ : Finset (Fin s → Reg n × Bool)).filter (fun r => ∀ j, ¬ (r j).2 = true)
  have hr : (univ : Finset (SweepRecord n M s)).filter (fun r => ∀ i j, ¬ (r i j).2 = true) =
      Fintype.piFinset (fun _ : Fin (M + 1) => misses) := by
    ext r
    simp [misses, Fintype.mem_piFinset]
  rw [sweepMiss, hr]
  change (∑ r ∈ Fintype.piFinset (fun _ : Fin (M + 1) => misses),
      ∏ i, (roundLaw c h i.val).probOf (r i)) = _
  rw [← Finset.prod_univ_sum (t := fun _ : Fin (M + 1) => misses)
    (f := fun i r => (roundLaw c h i.val).probOf r)]
  exact prod_congr rfl fun i _ => tnn_independent_miss_eq _ (tnn_round_normalized c h i.val) s

/-- Eq. (22), with the other batches removed from the joint event. -/
theorem sweepMiss_le_round (c h : Reg n → Bool) (s : ℕ) (i : Fin (M + 1)) :
    sweepMiss c h M s ≤ (1 - MeasureProb (tnnRound c h i.val) (labelOne (Reg n))) ^ s := by
  let q (j : Fin (M + 1)) := 1 - MeasureProb (tnnRound c h j.val) (labelOne (Reg n))
  have hq0 (j : Fin (M + 1)) : 0 ≤ q j := by
    apply sub_nonneg.mpr
    rw [← bornProb_sum_eq_one (tnn_round_normalized c h j.val)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => bornProb_nonneg _ x)
  have hq1 (j : Fin (M + 1)) : q j ≤ 1 := sub_le_self _
    (sum_nonneg fun x _ => bornProb_nonneg _ x)
  rw [sweepMiss_eq_product, ← mul_prod_erase _ _ (mem_univ i)]
  exact mul_le_of_le_one_right (pow_nonneg (hq0 i) s)
    (prod_le_one₀ (fun j _ => pow_nonneg (hq0 j) s)
      (fun j _ => pow_le_one₀ (hq0 j) (hq1 j)))

/-- Proposition 3.3 with its full exponential dependence on the number of shots.
The nonempty mismatch assumption is discharged directly from unequal functions. -/
theorem tnn_false_stop (c h : Reg n → Bool) (hne : h ≠ c)
    (hM : IsAngleCap (minAngle n) M) (s : ℕ) :
    sweepMiss c h M s ≤ (1 / 2 : ℝ) ^ s := by
  have he : (tnnErrors c h).Nonempty := by
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  obtain ⟨m, hm, hhalf⟩ := tnn_sweep_half c h he hM
  refine (sweepMiss_le_round c h s (M := M) ⟨m, by omega⟩).trans ?_
  have hle : MeasureProb (tnnRound c h m) (labelOne (Reg n)) ≤ 1 := by
    rw [← bornProb_sum_eq_one (tnn_round_normalized c h m)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => bornProb_nonneg _ x)
  exact pow_le_pow_left₀ (sub_nonneg.mpr hle) (by linarith) s

/-- Five or more samples per round give the stated single-scan error guarantee. -/
theorem tnn_false_stop_95 (c h : Reg n → Bool) (hne : h ≠ c)
    (hM : IsAngleCap (minAngle n) M) (hs : 5 ≤ s) : sweepMiss c h M s ≤ 1 / 20 := by
  refine (tnn_false_stop c h hne hM s).trans ?_
  calc
    _ ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
    _ ≤ _ := by norm_num

/-- For the correct hypothesis the entire sweep stops with certainty. -/
theorem tnn_true_stop (c : Reg n → Bool) (M s : ℕ) : sweepMiss c c M s = 1 := by
  rw [sweepMiss_eq_product]
  simp [tnn_round_correct, tnn_bitstring_error_probability, tnnErrors]

/-- Count all preparations and inverse preparations in the actual words of the sweep.
There are only s(M+1) measurements, while the access count is s(M+1)². -/
theorem tnn_sweep_preparations (n M s : ℕ) :
    (∑ m ∈ range (M + 1), s * preparedInputQueries (preparedAAWord (graphSeed n) m)) =
      s * (M + 1) ^ 2 := by
  have count (m : ℕ) : preparedInputQueries (preparedAAWord (graphSeed n) m) = 2 * m + 1 :=
    (tnn_round_access (fun _ => false) (fun _ => false) (n := n) m).2.2.1
  have total (k : ℕ) : (∑ m ∈ range k, s * (2 * m + 1)) = s * k ^ 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  simp_rw [count]
  exact total (M + 1)

end QatlibQuantumMachineLearning.Papers.ExactTNN23
