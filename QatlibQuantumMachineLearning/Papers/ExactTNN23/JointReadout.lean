module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.JointSchedule
public import Mathlib.Data.Fintype.BigOperators

/-!
# Born records for the repaired dyadic scan

For the sparse schedule of Algorithm 3 in arXiv:2309.00561v1, a fresh
coherent circuit is measured for each shot. The number of shots may depend
on depth. The update reads the original error bit, including the outcome in
which it is high and the new ancilla is low.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Matrix Finset Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.MatrixGeometry.BranchUnitary (controlled_apply)
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)
open Qatlib.Concepts.LchsSimulation.StaticLchs

variable {n : ℕ}

/-- The original error bit, irrespective of the added ancilla. -/
def originalFlags (n : ℕ) : Finset (RefinedBasis n) := univ.filter fun z => z.2.2 = true

/-- A marked pair always contributes to the originally measured error bit. -/
theorem jointFlags_subset (n : ℕ) : jointFlags n ⊆ originalFlags n := by
  intro z hz
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_product.mp hz).2).2⟩

/-- The original readout is at least as likely to flag as the joint test. -/
theorem original_readout_ge (ψ : QState (RefinedBasis n)) :
    MeasureProb ψ (jointFlags n) ≤ MeasureProb ψ (originalFlags n) :=
  sum_le_sum_of_subset_of_nonneg (jointFlags_subset n) fun x _ _ => bornProb_nonneg ψ x

/-- The corrected circuit cannot flag any correctly predicted input, at any depth. -/
theorem jointRound_flag_sound (c h : Reg n → Bool) (θ : ℝ) (m : ℕ) (b : Bool) (x : Reg n)
    (hx : h x = c x) : jointRound c h θ m (b,x,true) = 0 := by
  apply jointRound_zero
  rw [jointPrep_input, refinePrep, applyGate_mul, applyGate_tensorGate, applyGate_one,
    tnn_readout_graph, ApplyGate, controlled_apply]
  simp [TensorState, uniformExample, MarkedVector, hx, Matrix.mulVec, dotProduct]

/-- The original readout consequently vanishes at an exact hypothesis. -/
theorem jointRound_true_zero (c : Reg n → Bool) (θ : ℝ) (m : ℕ) :
    MeasureProb (jointRound c c θ m) (originalFlags n) = 0 := by
  refine sum_eq_zero fun z hz => ?_
  rcases z with ⟨b,x,d⟩
  have hd : d = true := (mem_filter.mp hz).2
  rw [hd, BornProb, jointRound_flag_sound _ _ _ _ _ _ rfl]
  simp

/-- One location for every physical shot of the dyadic schedule. -/
abbrev JointShot (n : ℕ) (shots : ℕ → ℕ) :=
  Σ i : ↥(dyadicRounds (refineCap n)), Fin (shots i.val)

/-- A full record of input and both ancilla outcomes, one per independent shot. -/
abbrev JointRecord (n : ℕ) (shots : ℕ → ℕ) := JointShot n shots → RefinedBasis n

/-- The actual joint distribution of all outcomes at all scheduled depths. -/
noncomputable def jointScanLaw (c h : Reg n → Bool) (shots : ℕ → ℕ) :
    FinDist (JointRecord n shots) where
  prob r := ∏ i, BornProb (jointRound c h (π / 10) i.1.val) (r i)
  nonneg r := prod_nonneg fun _ _ => bornProb_nonneg _ _
  sum_one := by
    rw [← Fintype.prod_sum (fun i : JointShot n shots => BornProb (jointRound c h (π / 10) i.1.val))]
    simp [bornProb_sum_eq_one (jointRound_normalized _ _ _ _)]

/-- The all-clear event uses just the original error readout at every location. -/
noncomputable def jointScanMiss (c h : Reg n → Bool) (shots : ℕ → ℕ) : ℝ :=
  ∑ r ∈ (univ : Finset (JointRecord n shots)).filter (fun r => ∀ i, ¬ (r i).2.2 = true),
    (jointScanLaw c h shots).prob r

/-- The joint all-clear event is a product of the old-bit miss probabilities,
with the actual integer repetition count at each scheduled depth. -/
theorem jointScanMiss_product (c h : Reg n → Bool) (shots : ℕ → ℕ) :
    jointScanMiss c h shots = ∏ i : ↥(dyadicRounds (refineCap n)),
      (1 - MeasureProb (jointRound c h (π / 10) i.val) (originalFlags n)) ^ (shots i.val) := by
  let miss := (univ : Finset (RefinedBasis n)).filter fun z => ¬ z.2.2 = true
  have hm (m : ℕ) : (∑ z ∈ miss, BornProb (jointRound c h (π / 10) m) z) =
      1 - MeasureProb (jointRound c h (π / 10) m) (originalFlags n) := by
    have he := sum_filter_add_sum_filter_not univ (fun z : RefinedBasis n => z.2.2 = true)
      (BornProb (jointRound c h (π / 10) m))
    rw [bornProb_sum_eq_one (jointRound_normalized _ _ _ _)] at he
    exact eq_sub_of_add_eq' he
  have hr : (univ : Finset (JointRecord n shots)).filter (fun r => ∀ i, ¬ (r i).2.2 = true) =
      Fintype.piFinset (fun _ : JointShot n shots => miss) := by
    ext r
    simp [Fintype.mem_piFinset, miss]
  rw [jointScanMiss, hr]
  change (∑ r ∈ Fintype.piFinset (fun _ : JointShot n shots => miss),
    ∏ i, BornProb (jointRound c h (π / 10) i.1.val) (r i)) = _
  rw [← Finset.prod_univ_sum (t := fun _ : JointShot n shots => miss)
    (f := fun i z => BornProb (jointRound c h (π / 10) i.1.val) z)]
  simp_rw [hm]
  rw [Fintype.prod_sigma]
  simp

/-- The original readout stops with certainty when the hypothesis is exact. -/
theorem jointScan_true_stop (c : Reg n → Bool) (shots : ℕ → ℕ) :
    jointScanMiss c c shots = 1 := by
  rw [jointScanMiss_product]
  simp [jointRound_true_zero]

/-- For the corrected dyadic sweep the probability of an incorrect stop is at most
2⁻ˢ when each scheduled depth receives at least s fresh shots. -/
theorem jointScan_false_stop (c h : Reg n → Bool) (hne : h ≠ c) (shots : ℕ → ℕ) (s : ℕ)
    (hs : ∀ m ∈ dyadicRounds (refineCap n), s ≤ shots m) :
    jointScanMiss c h shots ≤ (1 / 2 : ℝ) ^ s := by
  obtain ⟨m,hm,hhalf⟩ := joint_dyadic_half c h hne
  let i : ↥(dyadicRounds (refineCap n)) := ⟨m,hm⟩
  let q (j : ↥(dyadicRounds (refineCap n))) :=
    1 - MeasureProb (jointRound c h (π / 10) j.val) (originalFlags n)
  have hq0 (j) : 0 ≤ q j := by
    apply sub_nonneg.mpr
    rw [← bornProb_sum_eq_one (jointRound_normalized c h (π / 10) j.val)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => bornProb_nonneg _ x)
  have hq1 (j) : q j ≤ 1 := sub_le_self _ (sum_nonneg fun x _ => bornProb_nonneg _ x)
  have hi : q i ≤ 1 / 2 := by
    have hh := hhalf.trans (original_readout_ge _)
    change 1 - MeasureProb (jointRound c h (π / 10) m) (originalFlags n) ≤ _
    linarith
  rw [jointScanMiss_product, ← mul_prod_erase _ _ (mem_univ i)]
  refine le_trans (mul_le_of_le_one_right (pow_nonneg (hq0 i) (shots i.val))
    (prod_le_one₀ (fun j _ => pow_nonneg (hq0 j) _)
      (fun j _ => pow_le_one₀ (hq0 j) (hq1 j)))) ?_
  exact (pow_le_pow_left₀ (hq0 i) hi (shots i.val)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hs m hm))

/-- The failure bound of 0.05 holds on the sparse corrected scan with at least
five shots at each depth, including nonconstant integer shot schedules. -/
theorem jointScan_false_stop_95 (c h : Reg n → Bool) (hne : h ≠ c) (shots : ℕ → ℕ)
    (hs : ∀ m ∈ dyadicRounds (refineCap n), 5 ≤ shots m) :
    jointScanMiss c h shots ≤ 1 / 20 :=
  (jointScan_false_stop c h hne shots 5 hs).trans (by norm_num)

/-- Count coherent preparation or inverse accesses across the same record space.
Each location is charged the access count from its executed word. -/
theorem jointScan_access (n : ℕ) (shots : ℕ → ℕ) :
    (∑ j : JointShot n shots, preparedInputQueries (preparedAAWord (jointSeed n) j.1.val)) =
      ∑ m ∈ dyadicRounds (refineCap n), shots m * (2 * m + 1) := by
  have hcount (m : ℕ) : preparedInputQueries (preparedAAWord (jointSeed n) m) = 2 * m + 1 :=
    (jointRound_access (n := n) (fun _ => false) (fun _ => false) (π / 10) m).2.2.1
  simp_rw [hcount]
  rw [Fintype.sum_sigma]
  simp [smul_eq_mul]
  exact Finset.sum_attach _ (fun m => shots m * (2 * m + 1))

end QatlibQuantumMachineLearning.Papers.ExactTNN23
