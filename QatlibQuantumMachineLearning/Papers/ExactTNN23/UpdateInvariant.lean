module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.ScanStopping

/-!
# Progress of the set-based generic TNN update

For the full scan in Section 3.1 of arXiv:2309.00561v1, collect each observed
error once, then toggle its monomial gate. At minimum changed Hamming weight
all changed predictions are corrected. Heavier inputs may become wrong.
A base larger than the input cardinality gives a strict finite potential.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.MonteCarloMean.FinDistBounds (FinDist)

variable {n M s : ℕ}

/-- Amplitude amplification cannot create an outcome outside the residual label graph. -/
theorem tnn_round_support (c h : Reg n → Bool) (m : ℕ) (z : Reg n × Bool)
    (hz : Bool.xor (c z.1) (h z.1) ≠ z.2) : tnnRound c h m z = 0 := by
  let ψ := ApplyGate (tnnGate h) (uniformExample c)
  have hψ : ψ z = 0 := by
    dsimp [ψ]
    rw [tnn_readout_graph]
    simp [uniformExample, MarkedVector, hz]
  have hQ : tnnIterate c h =
      ReflectionAbout (outerProduct ψ) * preparedMark (labelOne (Reg n)) := by
    rw [tnn_iterate_prepared, preparedAAIterate,
      (prepared_aa_reflection_and_access _ _ (labelOne (Reg n)) (residualPrep_unitary c h)).2.2.1,
      residualPrep_state]
  induction m with
  | zero => rw [tnnRound, pow_zero, applyGate_one]; exact hψ
  | succ m ih =>
    have hstep : tnnRound c h (m + 1) = ApplyGate (tnnIterate c h) (tnnRound c h m) := by
      rw [tnnRound, pow_succ', applyGate_mul]; rfl
    rw [hstep, hQ, applyGate_mul, applyGate_reflectionAbout]
    simp only [ApplyGate, outerProduct_mulVec, Pi.sub_apply, Pi.smul_apply, hψ, smul_zero,
      preparedMark, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Projector,
      Matrix.mulVec_diagonal, ih, mul_zero, sub_zero]

/-- The algorithm collects a set, counting repeated sightings of the same error only once. -/
def scannedErrors (r : SweepRecord n M s) : Finset (Reg n) :=
  univ.filter fun x => ∃ i j, r i j = (x, true)

/-- The stop event in Eq. (20) is exactly an empty collection of errors. -/
theorem scannedErrors_empty_iff (r : SweepRecord n M s) :
    scannedErrors r = ∅ ↔ ∀ i j, ¬ (r i j).2 = true := by
  constructor
  · intro h i j hj
    have hm : (r i j).1 ∈ scannedErrors r :=
      mem_filter.mpr ⟨mem_univ _, i, j, Prod.ext rfl hj⟩
    simp [h] at hm
  · intro h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨i,j,hij⟩ := (mem_filter.mp hx).2
    exact h i j (congrArg Prod.snd hij)

/-- Every positive-mass measurement record contains only genuine errors as flagged inputs. -/
theorem scannedErrors_sound (c h : Reg n → Bool) (r : SweepRecord n M s)
    (hr : (sweepLaw c h M s).prob r ≠ 0) : scannedErrors r ⊆ tnnErrors c h := by
  intro x hx
  obtain ⟨i,j,hij⟩ := (mem_filter.mp hx).2
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  intro heq
  apply hr
  change (∏ l, (roundLaw c h l.val).probOf (r l)) = 0
  apply prod_eq_zero (mem_univ i)
  unfold FinDist.probOf
  apply prod_eq_zero (mem_univ j)
  change BornProb (tnnRound c h i.val) (r i j) = 0
  rw [hij, BornProb, tnn_round_support c h i.val (x, true) (by simp [heq])]
  simp

/-- Positions used as positive controls in the monomial indexed by x. -/
def controlSet (x : Reg n) : Finset (Fin n) := univ.filter fun i => x i = true

/-- Hamming weight of a monomial index. -/
def controlWeight (x : Reg n) : ℕ := (controlSet x).card

/-- Simultaneous XOR update by all monomial gates with indices in E, as in Section 3.
Each gate flips the output on its upward filter, by Eqs. (86)–(88). -/
def toggleErrors (h : Reg n → Bool) (E : Finset (Reg n)) (x : Reg n) : Bool :=
  Bool.xor (h x) (decide ((E.filter fun u => controlSet u ⊆ controlSet x).card % 2 = 1))

/-- Every selected gate of minimal Hamming weight toggles its own output. All
unselected inputs at that weight or lower are left unchanged. -/
theorem toggleErrors_minimal (h : Reg n → Bool) (E : Finset (Reg n)) (x : Reg n)
    (hx : ∀ u ∈ E, controlWeight x ≤ controlWeight u) :
    toggleErrors h E x = if x ∈ E then !(h x) else h x := by
  have he : (E.filter fun u => controlSet u ⊆ controlSet x) = if x ∈ E then {x} else ∅ := by
    ext u
    rw [mem_filter]
    constructor
    · rintro ⟨hu,hs⟩
      have eq := Finset.eq_of_subset_of_card_le hs (hx u hu)
      have heq : u = x := by
        funext i
        have hiff : u i = true ↔ x i = true := by
          simpa [controlSet] using (show i ∈ controlSet u ↔ i ∈ controlSet x by rw [eq])
        simpa using hiff
      subst u
      simp [hu]
    · split
      · intro he
        rw [mem_singleton] at he
        subst u
        exact ⟨by assumption, Subset.rfl⟩
      · simp
  rw [toggleErrors, he]
  split <;> simp

/-- The weight base is strictly larger than the entire input domain. -/
def errorBase (n : ℕ) : ℕ := 2 ^ n + 1

/-- More significant errors have smaller Hamming weight. -/
def errorDigit (c h : Reg n → Bool) (x : Reg n) : ℕ :=
  if h x ≠ c x then errorBase n ^ (n - controlWeight x) else 0

/-- Integer potential used to prove termination for arbitrary observed error subsets. -/
def errorRank (c h : Reg n → Bool) : ℕ := ∑ x, errorDigit c h x

/-- All hypotheses start below a uniform finite training budget. -/
theorem errorRank_le (c h : Reg n → Bool) : errorRank c h ≤ 2 ^ n * errorBase n ^ n := by
  have hpoint (x : Reg n) : errorDigit c h x ≤ errorBase n ^ n := by
    unfold errorDigit
    split
    · exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le _ _)
    · omega
  refine (sum_le_sum (s := univ) fun x _ => hpoint x).trans ?_
  simp

/-- A nonempty update using genuine errors strictly decreases the potential.
No uniformity or independence premise on the chosen error subset is needed. -/
theorem errorRank_toggle_lt (c h : Reg n → Bool) (E : Finset (Reg n))
    (hne : E.Nonempty) (hsound : E ⊆ tnnErrors c h) :
    errorRank c (toggleErrors h E) < errorRank c h := by
  obtain ⟨u,hu,hmin⟩ := exists_min_image E controlWeight hne
  let B := errorBase n
  let d := B ^ (n - controlWeight u)
  have hB : 0 < B := Nat.succ_pos _
  have hd : 0 < d := pow_pos hB _
  have hpoint (x : Reg n) : B * (errorDigit c (toggleErrors h E) x + (if x = u then d else 0)) ≤
      B * errorDigit c h x + d := by
    by_cases hx : controlWeight x ≤ controlWeight u
    · have htoggle := toggleErrors_minimal h E x (fun v hv => hx.trans (hmin v hv))
      by_cases hxe : x ∈ E
      · have herr := (mem_filter.mp (hsound hxe)).2
        have hflip : (!(h x)) = c x := by
          revert herr; cases h x <;> cases c x <;> decide
        have hzero : errorDigit c (toggleErrors h E) x = 0 := by
          simp [errorDigit, htoggle, hxe, hflip]
        rw [hzero, zero_add]
        split
        · subst x
          rw [errorDigit, ite_eq_left herr]
          exact Nat.le_add_right _ _
        · simp
      · have hxu : x ≠ u := fun eq => hxe (eq.symm ▸ hu)
        simp [errorDigit, htoggle, hxe, hxu]
    · have hw : controlWeight x ≤ n := by
        simpa [controlWeight] using (card_le_univ (controlSet x))
      have hxu : x ≠ u := by rintro rfl; exact hx le_rfl
      rw [ite_eq_right hxu, add_zero]
      refine le_trans ?_ (Nat.le_add_left d _)
      unfold errorDigit
      split
      · unfold d
        rw [show errorBase n = B from rfl, ← pow_succ']
        exact Nat.pow_le_pow_right hB (by omega)
      · simp
  have hsum := sum_le_sum (s := univ) fun x _ => hpoint x
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left (mem_univ u),
    sum_const, card_univ, card_reg, smul_eq_mul] at hsum
  change B * (errorRank c (toggleErrors h E) + d) ≤ B * errorRank c h + 2 ^ n * d at hsum
  have hlt : 2 ^ n * d < B * d := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hd
  by_contra! h
  have hmul := Nat.mul_le_mul_left B h
  rw [mul_add] at hsum
  omega

end QatlibQuantumMachineLearning.Papers.ExactTNN23
