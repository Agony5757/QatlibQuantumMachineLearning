module

public import QatlibQuantumMachineLearning.Papers.ExactTNN23.JointReflection
public import QatlibQuantumMachineLearning.Papers.ExactTNN23.UpdateInvariant
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# General low-weight preamplification for positive k-juntas (Definitions 4.3–4.6)

Section 4.1, Definitions 4.3–4.6, and Eqs. (91)–(99) of arXiv:2309.00561v1 for arbitrary
register size `n ≥ 1` and locality `k < n`:

1. Exact cardinality `N_{≤k} = ∑_{j=0}^k C(n, j)` of Hamming-weight-`≤ k` inputs (`Eq. (94)`).
2. Unitary low-weight phase oracle `X_{≤k}` (`Eq. (91)`), diffusion `X_ψ (X_{≤k} ⊗ I)`
   (`Eqs. (92)–(93)`), minimizing iteration count `p_{≤k}` (`Eq. (95)`), and unitary
   preamplification operator `A_{≤k}` (`Eq. (96)`).
3. Exact preamplified state `|ψ_{≤k}(c)⟩ = A_{≤k} |ψ(c)⟩` (`Eq. (97)`), proved normalized,
   supported on `labelGraph c`, with exact Born weight `sin²((2 p_{≤k} + 1) θ_{≤k}) ≥ 1/2`
   on Hamming weight `≤ k` for every `n ≥ 1` and `k < n`, and coherent access count `2 p_{≤k} + 1`.
4. Definition 4.6 (`Eqs. (98)–(99)`) and its repaired rank-one joint-state amplification
   circuit `juntaJointRound`, preserving exact BHMT sine dynamics and error soundness.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ExactTNN23

open Finset Matrix Real
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Foundations.MatrixGeometry.BranchUnitary (controlled_apply)
open Qatlib.Concepts.LchsSimulation.StaticLchs
open Qatlib.Concepts.QueryComplexity.PrepQueries (rotation)

/-! ## Low-weight inputs and exact binomial count (Eq. (94)) -/

/-- Set of `n`-bit inputs of Hamming weight at most `k`. -/
def lowWeightInputs (n k : ℕ) : Finset (Reg n) :=
  univ.filter fun x => controlWeight x ≤ k

/-- Graph outcomes whose input has Hamming weight at most `k`. -/
def lowWeightGraph (n k : ℕ) : Finset (Reg n × Bool) :=
  univ.filter fun z => controlWeight z.1 ≤ k

/-- Bijection between `Reg n` and subsets of `Fin n` via `controlSet`. -/
def regEquivFinset (n : ℕ) : Reg n ≃ Finset (Fin n) where
  toFun := controlSet
  invFun s i := decide (i ∈ s)
  left_inv x := by
    funext i
    simp [controlSet]
  right_inv s := by
    ext i
    simp [controlSet]

/-- Exact binomial sum formula of Definition 4.4 / Eq. (94):
`N_{≤k} = |{x ∈ {0,1}^n : w_H(x) ≤ k}| = ∑_{j=0}^k C(n, j)`. -/
theorem lowWeightInputs_card (n k : ℕ) :
    (lowWeightInputs n k).card = ∑ j ∈ range (k + 1), n.choose j := by
  have hpart : lowWeightInputs n k =
      (range (k + 1)).biUnion (fun j => univ.filter (fun x : Reg n => controlWeight x = j)) := by
    ext x
    simp only [lowWeightInputs, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
    exact ⟨fun h => ⟨controlWeight x, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨j, hj, heq⟩ => heq ▸ Nat.lt_succ_iff.mp hj⟩
  rw [hpart, card_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    have hbij : (univ.filter fun x : Reg n => controlWeight x = j).card =
        (powersetCard j (univ : Finset (Fin n))).card := by
      refine card_bij (fun x _ => controlSet x) ?_ ?_ ?_
      · intro x hx
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
      · intro x _ y _ hxy
        exact (regEquivFinset n).injective hxy
      · intro s hs
        refine ⟨(regEquivFinset n).symm s, ?_, (regEquivFinset n).apply_symm_apply s⟩
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        change ((regEquivFinset n) ((regEquivFinset n).symm s)).card = j
        rw [(regEquivFinset n).apply_symm_apply]
        exact (mem_powersetCard.mp hs).2
    rw [hbij, card_powersetCard, card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij ((mem_filter.mp hxi).2.symm.trans (mem_filter.mp hxj).2)

/-- For every `k < n`, `1 ≤ N_{≤k} < 2^n`. -/
theorem lowWeightInputs_card_bounds {n k : ℕ} (hkn : k < n) :
    0 < (lowWeightInputs n k).card ∧ (lowWeightInputs n k).card < 2 ^ n := by
  constructor
  · refine card_pos.mpr ⟨ZeroStr n, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    have hz : controlSet (ZeroStr n) = ∅ := by
      ext i; simp [controlSet, ZeroStr]
    simp [controlWeight, hz]
  · have hstrict : lowWeightInputs n k ⊂ (univ : Finset (Reg n)) := by
      rw [ssubset_iff_subset_ne]
      refine ⟨subset_univ _, fun heq => ?_⟩
      have hall : (fun _ : Fin n => true) ∈ lowWeightInputs n k := by
        rw [heq]; exact mem_univ _
      have hw : controlWeight (fun _ : Fin n => true) ≤ k := (mem_filter.mp hall).2
      have hfull : controlWeight (fun _ : Fin n => true) = n := by
        unfold controlWeight controlSet
        simp
      omega
    have hlt := card_lt_card hstrict
    simpa [card_univ, card_reg] using hlt

/-- Exact initial Born probability of measuring a Hamming-weight-`≤ k` input in `|ψ(c)⟩`. -/
theorem uniformExample_lowWeight_prob {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    MeasureProb (uniformExample c) (lowWeightGraph n k) =
      ((lowWeightInputs n k).card : ℝ) / (2 : ℝ) ^ n := by
  unfold MeasureProb lowWeightGraph
  rw [sum_filter, Fintype.sum_prod_type]
  have hinner (x : Reg n) :
      (∑ b : Bool, if controlWeight x ≤ k then BornProb (uniformExample c) (x, b) else 0) =
        if controlWeight x ≤ k then ((2 : ℝ) ^ n)⁻¹ else 0 := by
    by_cases hxk : controlWeight x ≤ k
    · rw [ite_eq_left hxk]
      simp only [ite_eq_left hxk, uniformExample_born, card_reg, Nat.cast_pow, Nat.cast_ofNat]
      cases hc : c x <;> simp
    · simp [hxk]
  simp_rw [hinner]
  rw [← sum_filter]
  simp only [lowWeightInputs, sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-! ## Unitary low-weight oracle `X_{≤k}` and preamplification `A_{≤k}` (Defs. 4.3–4.5) -/

/-- Definition 4.3, Eq. (91): phase oracle `X_{≤k}` negating inputs of Hamming weight `≤ k`. -/
def lowWeightMark (n k : ℕ) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal fun x => if controlWeight x ≤ k then (-1 : ℂ) else 1

/-- `X_{≤k}` is unitary on the `n`-qubit input register. -/
theorem lowWeightMark_unitary (n k : ℕ) :
    lowWeightMark n k ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (Matrix.diagonal (fun x : Reg n => if controlWeight x ≤ k then (-1 : ℂ) else 1))ᴴ *
      Matrix.diagonal (fun x : Reg n => if controlWeight x ≤ k then (-1 : ℂ) else 1) = 1
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  have hfun : (fun i : Reg n =>
      star (fun x : Reg n => if controlWeight x ≤ k then (-1 : ℂ) else 1) i *
        (if controlWeight i ≤ k then (-1 : ℂ) else 1)) = fun _ => (1 : ℂ) := by
    funext x
    by_cases hxk : controlWeight x ≤ k <;> simp [hxk]
  rw [hfun, Matrix.diagonal_one]

/-- `X_{≤k} ⊗ I` (Eq. (93)) equals `preparedMark (lowWeightGraph n k)`. -/
theorem lowWeightMark_tensor_eq_preparedMark (n k : ℕ) :
    TensorGate (lowWeightMark n k) (1 : Matrix Bool Bool ℂ) = preparedMark (lowWeightGraph n k) := by
  ext ⟨x, b⟩ ⟨y, d⟩
  by_cases hxy : x = y <;> by_cases hbd : b = d
  · subst y; subst d
    by_cases hxk : controlWeight x ≤ k
    · simp [tensorGate_apply, lowWeightMark, preparedMark, Projector, lowWeightGraph, hxk]
      norm_num
    · simp [tensorGate_apply, lowWeightMark, preparedMark, Projector, lowWeightGraph, hxk]
  · simp [tensorGate_apply, lowWeightMark, preparedMark, Projector, lowWeightGraph, hxy, hbd]
  · simp [tensorGate_apply, lowWeightMark, preparedMark, Projector, lowWeightGraph, hxy, hbd]
  · simp [tensorGate_apply, lowWeightMark, preparedMark, Projector, lowWeightGraph, hxy, hbd]

/-- Initial low-weight angle `θ_{≤k} = arcsin(√(N_{≤k} / 2^n))` in Definition 4.4 / Eq. (95). -/
noncomputable def juntaPreampAngle (n k : ℕ) : ℝ :=
  Real.arcsin (Real.sqrt (((lowWeightInputs n k).card : ℝ) / (2 : ℝ) ^ n))

/-- Minimizing iteration count `p_{≤k}` in Definition 4.4 / Eq. (95). -/
noncomputable def juntaPreampCap (n k : ℕ) : ℕ :=
  angleCap (juntaPreampAngle n k)

/-- For every `k < n`, the initial low-weight angle lies strictly in `(0, π/2)`, with
`sin² θ_{≤k} = N_{≤k} / 2^n`. -/
theorem juntaPreampAngle_spec {n k : ℕ} (hkn : k < n) :
    0 < juntaPreampAngle n k ∧ juntaPreampAngle n k < π / 2 ∧
      Real.sin (juntaPreampAngle n k) ^ 2 = ((lowWeightInputs n k).card : ℝ) / (2 : ℝ) ^ n := by
  obtain ⟨hpos, hlt⟩ := lowWeightInputs_card_bounds hkn
  have hratio_pos : 0 < ((lowWeightInputs n k).card : ℝ) / (2 : ℝ) ^ n := by
    have : (0 : ℝ) < (lowWeightInputs n k).card := Nat.cast_pos.mpr hpos
    positivity
  have hratio_lt : ((lowWeightInputs n k).card : ℝ) / (2 : ℝ) ^ n < 1 := by
    rw [div_lt_one (by positivity)]
    exact_mod_cast hlt
  have hsqrt_pos : 0 < Real.sqrt (((lowWeightInputs n k).card : ℝ) / (2 : ℝ) ^ n) :=
    Real.sqrt_pos.mpr hratio_pos
  have hsqrt_lt : Real.sqrt (((lowWeightInputs n k).card : ℝ) / (2 : ℝ) ^ n) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  refine ⟨Real.arcsin_pos.mpr hsqrt_pos, ?_, ?_⟩
  · have hle := Real.arcsin_lt_pi_div_two.mpr hsqrt_lt
    exact hle
  · rw [juntaPreampAngle, Real.sin_arcsin (by linarith) hsqrt_lt.le,
      Real.sq_sqrt hratio_pos.le]

/-- `juntaPreampCap n k` is a genuine Eq. (95) minimizer for every `k < n`. -/
theorem juntaPreampCap_minimizes {n k : ℕ} (hkn : k < n) :
    IsAngleCap (juntaPreampAngle n k) (juntaPreampCap n k) :=
  angleCap_minimizes (juntaPreampAngle_spec hkn).1

/-- For any `θ ∈ (0, π/2)`, the minimizing multiple `(2 · angleCap θ + 1) · θ` always lands in
`[π/4, 3π/4]`, so `sin²((2 · angleCap θ + 1) · θ) ≥ 1/2`. -/
theorem angleCap_window_and_half {θ : ℝ} (h0 : 0 < θ) (hpi : θ < π / 2) :
    π / 4 ≤ (2 * (angleCap θ : ℝ) + 1) * θ ∧
      (2 * (angleCap θ : ℝ) + 1) * θ ≤ 3 * π / 4 ∧
      1 / 2 ≤ Real.sin ((2 * (angleCap θ : ℝ) + 1) * θ) ^ 2 := by
  have hmin := angleCap_minimizes h0
  have hlo : π / 4 ≤ (2 * (angleCap θ : ℝ) + 1) * θ := angleCap_reaches_quarter h0 hmin
  have hhi : (2 * (angleCap θ : ℝ) + 1) * θ ≤ 3 * π / 4 := by
    by_cases hsmall : θ ≤ π / 4
    · have hfl : (angleCap θ : ℝ) * (4 * θ) ≤ π :=
        (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity : 0 ≤ π / (4 * θ)))
      linarith
    · have hzero : angleCap θ = 0 := by
        rw [angleCap, Nat.floor_eq_zero]
        exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
      rw [hzero]
      simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]
      linarith
  exact ⟨hlo, hhi, half_le_sin_sq hlo hhi⟩

/-- Definition 4.3, Eq. (93): low-weight diffusion iterate `X_ψ (X_{≤k} ⊗ I)`. -/
noncomputable def juntaPreampIterate {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  ReflectionAbout (outerProduct (uniformExample c)) * TensorGate (lowWeightMark n k) 1

/-- The low-weight diffusion iterate equals Qatlib's prepared amplitude-amplification iterate
for `graphPrep c` marking `lowWeightGraph n k`. -/
theorem juntaPreampIterate_eq_prepared {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    juntaPreampIterate c k = preparedAAIterate (graphPrep c) (graphSeed n) (lowWeightGraph n k) := by
  have hr := (prepared_aa_reflection_and_access (graphPrep c) (graphSeed n)
    (lowWeightGraph n k) (graphPrep_unitary c)).2.2.1
  rw [graphPrep_state] at hr
  rw [juntaPreampIterate, preparedAAIterate, ← hr, lowWeightMark_tensor_eq_preparedMark]

/-- Definition 4.5, Eq. (96): unitary preamplification operator `A_{≤k} = [X_ψ (X_{≤k} ⊗ I)]^{p_{≤k}}`. -/
noncomputable def juntaPreampOp {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  juntaPreampIterate c k ^ juntaPreampCap n k

/-- `A_{≤k}` is unitary for every `c`, `n`, `k`. -/
theorem juntaPreampOp_unitary {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    juntaPreampOp c k ∈ Matrix.unitaryGroup (Reg n × Bool) ℂ := by
  have hu := (prepared_aa_reflection_and_access (graphPrep c) (graphSeed n)
    (lowWeightGraph n k) (graphPrep_unitary c)).2.2.2
  rw [juntaPreampOp, juntaPreampIterate_eq_prepared]
  exact (Matrix.unitaryGroup _ ℂ).pow_mem hu _

/-- Definition 4.6, Eq. (97): preamplified quantum example state `|ψ_{≤k}(c)⟩ = A_{≤k} |ψ(c)⟩`. -/
noncomputable def juntaPreampState {n : ℕ} (c : Reg n → Bool) (k : ℕ) : QState (Reg n × Bool) :=
  ApplyGate (juntaPreampOp c k) (uniformExample c)

/-- `|ψ_{≤k}(c)⟩` is normalized for every `n`, `k`, `c`. -/
theorem juntaPreampState_normalized {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    Normalized (juntaPreampState c k) :=
  normalized_applyGate (juntaPreampOp_unitary c k) (uniformExample_normalized c)

/-- `|ψ_{≤k}(c)⟩` equals the explicit prepared amplitude-amplification circuit output. -/
theorem juntaPreampState_circuit_eq {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    Run (preparedMark (lowWeightGraph n k))
      (preparedAACircuit (graphPrep c) (graphSeed n) (juntaPreampCap n k)) (Ket (graphSeed n)) =
      juntaPreampState c k := by
  rw [(prepared_aa_actual_circuit _ _ _ _ (graphPrep_unitary c)).2.2.2,
    juntaPreampState, juntaPreampOp, juntaPreampIterate_eq_prepared, graphPrep_state]

/-- Coherent preparation access count of `|ψ_{≤k}(c)⟩`: `2 p_{≤k} + 1` forward/inverse calls to
`graphPrep c` and `p_{≤k}` low-weight phase oracle calls `X_{≤k} ⊗ I`. -/
theorem juntaPreampState_access {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    let w := preparedAAWord (graphSeed n) (juntaPreampCap n k)
    PreparedCircuitValid w ∧ preparedDataQueries w = juntaPreampCap n k ∧
      preparedInputQueries w = 2 * juntaPreampCap n k + 1 ∧
      preparedFixedGates w = juntaPreampCap n k ∧
      ApplyGate (evaluatePrepared (preparedMark (lowWeightGraph n k)) (graphPrep c) w)
        (Ket (graphSeed n)) = juntaPreampState c k := by
  obtain ⟨hv, hd, hi, hf, _, hw⟩ := prepared_aa_separate_access_word (graphPrep c) (graphSeed n)
    (lowWeightGraph n k) (juntaPreampCap n k) (graphPrep_unitary c)
  exact ⟨hv, hd, hi, hf, hw.trans (juntaPreampState_circuit_eq c k)⟩

/-- Preamplification preserves support on `labelGraph c`: every mislabeled coordinate `(x, !c x)`
has zero amplitude in `|ψ_{≤k}(c)⟩`. -/
theorem juntaPreampState_support {n : ℕ} (c : Reg n → Bool) (k : ℕ) (z : Reg n × Bool)
    (hz : c z.1 ≠ z.2) : juntaPreampState c k z = 0 := by
  have hQ : juntaPreampIterate c k =
      ReflectionAbout (outerProduct (uniformExample c)) * preparedMark (lowWeightGraph n k) := by
    rw [juntaPreampIterate, lowWeightMark_tensor_eq_preparedMark]
  have hstep : ∀ m : ℕ,
      ApplyGate (juntaPreampIterate c k ^ m) (uniformExample c) z = 0 := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, applyGate_one]
      simp [uniformExample, MarkedVector, hz]
    | succ m ih =>
      set prev := ApplyGate (juntaPreampIterate c k ^ m) (uniformExample c) with hprev_def
      have hrec : ApplyGate (juntaPreampIterate c k ^ (m + 1)) (uniformExample c) =
          ApplyGate (juntaPreampIterate c k) prev := by
        rw [hprev_def, pow_succ', applyGate_mul]
      rw [hrec, hQ, applyGate_mul, applyGate_reflectionAbout]
      have hψz : uniformExample c z = 0 := by simp [uniformExample, MarkedVector, hz]
      simp only [ApplyGate, outerProduct_mulVec, Pi.sub_apply, Pi.smul_apply, hψz, smul_zero,
        preparedMark, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Projector,
        Matrix.mulVec_diagonal, ih, mul_zero, sub_zero]
  exact hstep (juntaPreampCap n k)

/-- **General preamplification Born law (Definitions 4.3–4.6, Eqs. (91)–(97))**:
For EVERY `n ≥ 1` and `k < n`, `|ψ_{≤k}(c)⟩` has exact low-weight Born probability
`sin²((2 p_{≤k} + 1) θ_{≤k}) ≥ 1/2`. -/
theorem juntaPreamp_born_and_half {n k : ℕ} (hkn : k < n) (c : Reg n → Bool) :
    MeasureProb (juntaPreampState c k) (lowWeightGraph n k) =
      Real.sin ((2 * (juntaPreampCap n k : ℝ) + 1) * juntaPreampAngle n k) ^ 2 ∧
    1 / 2 ≤ MeasureProb (juntaPreampState c k) (lowWeightGraph n k) := by
  obtain ⟨h0, hpi, hsin⟩ := juntaPreampAngle_spec hkn
  have hborn : MeasureProb (juntaPreampState c k) (lowWeightGraph n k) =
      Real.sin ((2 * (juntaPreampCap n k : ℝ) + 1) * juntaPreampAngle n k) ^ 2 := by
    rw [← juntaPreampState_circuit_eq]
    have h := prepared_aa_born_success (graphPrep c) (graphSeed n) (lowWeightGraph n k)
      (juntaPreampAngle n k) (juntaPreampCap n k) (graphPrep_unitary c) h0 hpi
      (by rw [graphPrep_state, uniformExample_lowWeight_prob, hsin])
    exact h
  exact ⟨hborn, hborn ▸ (angleCap_window_and_half h0 hpi).2.2⟩

/-! ## Definition 4.6 preamplified joint-state amplification circuit (Eqs. (98)–(99)) -/

/-- Unitary coherent preparation of `|ψ_{≤k}(c)⟩` from the all-zero seed. -/
noncomputable def juntaPreampPrep {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    Matrix (Reg n × Bool) (Reg n × Bool) ℂ :=
  juntaPreampOp c k * graphPrep c

/-- `juntaPreampPrep c k` is unitary and prepares `|ψ_{≤k}(c)⟩`. -/
theorem juntaPreampPrep_spec {n : ℕ} (c : Reg n → Bool) (k : ℕ) :
    juntaPreampPrep c k ∈ Matrix.unitaryGroup (Reg n × Bool) ℂ ∧
      preparedAAState (juntaPreampPrep c k) (graphSeed n) = juntaPreampState c k := by
  refine ⟨(Matrix.unitaryGroup _ ℂ).mul_mem (juntaPreampOp_unitary c k) (graphPrep_unitary c), ?_⟩
  rw [preparedAAState, juntaPreampPrep, applyGate_mul, ← preparedAAState, graphPrep_state,
    juntaPreampState]

/-- Joint-state preparation for the preamplified junta circuit:
`CR(θ) T(h) (|0⟩ ⊗ |ψ_{≤k}(c)⟩)`. -/
noncomputable def juntaJointPrep {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) :
    Matrix (RefinedBasis n) (RefinedBasis n) ℂ :=
  refinePrep h θ * TensorGate 1 (juntaPreampPrep c k)

/-- `juntaJointPrep c h k θ` is unitary. -/
theorem juntaJointPrep_unitary {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) :
    juntaJointPrep c h k θ ∈ Matrix.unitaryGroup (RefinedBasis n) ℂ :=
  (Matrix.unitaryGroup _ ℂ).mul_mem (refinePrep_unitary h θ)
    (tensorGate_unitary (Submonoid.one_mem _) (juntaPreampPrep_spec c k).1)

/-- Prepared input state of `juntaJointPrep` equals `refinePrep h θ (|0⟩ ⊗ |ψ_{≤k}(c)⟩)`. -/
theorem juntaJointPrep_input {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) :
    preparedAAState (juntaJointPrep c h k θ) (jointSeed n) =
      ApplyGate (refinePrep h θ) (TensorState (Ket false) (juntaPreampState c k)) := by
  rw [preparedAAState, juntaJointPrep, jointSeed, applyGate_mul, ← tensorState_ket_ket,
    applyGate_tensorGate, applyGate_one]
  exact congrArg (fun ψ => ApplyGate (refinePrep h θ) (TensorState (Ket false) ψ))
    (juntaPreampPrep_spec c k).2

/-- Flagged amplitude of `juntaJointPrep` on `(true, z)`. -/
theorem juntaJointPrep_flag_amplitude {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ)
    (z : Reg n × Bool) :
    preparedAAState (juntaJointPrep c h k θ) (jointSeed n) (true, z) =
      if z.2 then (Real.sin θ : ℂ) * ApplyGate (tnnGate h) (juntaPreampState c k) z else 0 := by
  rw [juntaJointPrep_input, refinePrep, applyGate_mul, applyGate_tensorGate, applyGate_one,
    ApplyGate, controlled_apply]
  cases hz : z.2 <;> simp [refineRot, rotation, Matrix.mulVec, dotProduct, TensorState, Ket, ApplyGate]

/-- Initial two-flag Born probability of the preamplified junta circuit equals
`sin² θ · Pr[T(h)|ψ_{≤k}(c)⟩ flags 1]`. -/
theorem juntaJointPrep_initial_mass {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) :
    MeasureProb (preparedAAState (juntaJointPrep c h k θ) (jointSeed n)) (jointFlags n) =
      Real.sin θ ^ 2 * MeasureProb (ApplyGate (tnnGate h) (juntaPreampState c k)) (labelOne (Reg n)) := by
  rw [MeasureProb, jointFlags, sum_product, sum_singleton, MeasureProb, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have hb := (mem_filter.mp hz).2
  rw [BornProb, juntaJointPrep_flag_amplitude, ite_eq_left hb, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, BornProb]

/-- Repaired rank-one joint-state amplification output after `m` iterations on the preamplified
junta state `|ψ_{≤k}(c)⟩` (repairing Eq. (98)–(99) analogously to `jointRound`). -/
noncomputable def juntaJointRound {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) (m : ℕ) :
    QState (RefinedBasis n) :=
  Run (preparedMark (extraFlags n))
    (preparedAACircuit (juntaJointPrep c h k θ) (jointSeed n) m) (Ket (jointSeed n))

/-- `juntaJointRound` is normalized at every depth `m`. -/
theorem juntaJointRound_normalized {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) (m : ℕ) :
    Normalized (juntaJointRound c h k θ m) := by
  obtain ⟨_, hn, _, hu⟩ := prepared_aa_reflection_and_access (juntaJointPrep c h k θ)
    (jointSeed n) (extraFlags n) (juntaJointPrep_unitary c h k θ)
  rw [juntaJointRound, (prepared_aa_actual_circuit _ _ _ _ (juntaJointPrep_unitary c h k θ)).2.2.2]
  exact normalized_applyGate ((Matrix.unitaryGroup _ ℂ).pow_mem hu m) hn

/-- Zero-amplitude coordinates of `juntaJointPrep` remain zero at every amplification depth `m`. -/
theorem juntaJointRound_zero {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) (m : ℕ)
    (z : RefinedBasis n)
    (hz : preparedAAState (juntaJointPrep c h k θ) (jointSeed n) z = 0) :
    juntaJointRound c h k θ m z = 0 := by
  have hQ : preparedAAIterate (juntaJointPrep c h k θ) (jointSeed n) (extraFlags n) =
      ReflectionAbout (outerProduct (preparedAAState (juntaJointPrep c h k θ) (jointSeed n))) *
        preparedMark (extraFlags n) := by
    rw [preparedAAIterate,
      (prepared_aa_reflection_and_access _ _ (extraFlags n) (juntaJointPrep_unitary c h k θ)).2.2.1]
  have hround (r : ℕ) :
      juntaJointRound c h k θ r =
        ApplyGate (preparedAAIterate (juntaJointPrep c h k θ) (jointSeed n) (extraFlags n) ^ r)
          (preparedAAState (juntaJointPrep c h k θ) (jointSeed n)) := by
    rw [juntaJointRound, (prepared_aa_actual_circuit _ _ _ _ (juntaJointPrep_unitary c h k θ)).2.2.2]
  induction m with
  | zero => rw [hround 0, pow_zero, applyGate_one]; exact hz
  | succ m ih =>
    rw [hround (m + 1), pow_succ', applyGate_mul, ← hround m, hQ, applyGate_mul,
      applyGate_reflectionAbout]
    simp only [ApplyGate, outerProduct_mulVec, Pi.sub_apply, Pi.smul_apply, hz, smul_zero,
      preparedMark, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Projector,
      Matrix.mulVec_diagonal, ih, mul_zero, sub_zero]

/-- Soundness of the preamplified junta circuit: every flagged coordinate `(b, x, true)` with
nonzero amplitude in `juntaJointRound c h k θ m` is a genuine error `h x ≠ c x`. -/
theorem juntaJointRound_flag_sound {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ : ℝ) (m : ℕ)
    (b : Bool) (x : Reg n) (heq : h x = c x) :
    juntaJointRound c h k θ m (b, x, true) = 0 := by
  apply juntaJointRound_zero
  rw [juntaJointPrep_input, refinePrep, applyGate_mul, applyGate_tensorGate, applyGate_one,
    ApplyGate, controlled_apply]
  have htnn : (tnnGate h *ᵥ juntaPreampState c k) (x, true) = 0 := by
    change ApplyGate (tnnGate h) (juntaPreampState c k) (x, true) = 0
    rw [tnnGate, applyGate_permMatrix (xorLabel_involutive h)]
    apply juntaPreampState_support c k
    simp [xorLabel, heq]
  cases b <;>
    simp [refineRot, rotation, Matrix.mulVec, dotProduct, TensorState, Ket, ApplyGate] <;>
    exact Or.inr htnn

/-- Exact BHMT sine law for the repaired preamplified junta circuit at every interior angle `α`. -/
theorem juntaJointRound_born {n : ℕ} (c h : Reg n → Bool) (k : ℕ) (θ α : ℝ) (m : ℕ)
    (ha : 0 < α) (hu : α < π / 2)
    (hp : Real.sin θ ^ 2 *
        MeasureProb (ApplyGate (tnnGate h) (juntaPreampState c k)) (labelOne (Reg n)) =
        Real.sin α ^ 2) :
    MeasureProb (juntaJointRound c h k θ m) (jointFlags n) = Real.sin ((2 * m + 1) * α) ^ 2 := by
  have hmass_eq : ∀ r : ℕ,
      MeasureProb (juntaJointRound c h k θ r) (jointFlags n) =
        MeasureProb (juntaJointRound c h k θ r) (extraFlags n) := by
    intro r
    apply sum_subset
    · exact product_subset_product (Subset.refl _) (subset_univ _)
    intro z hz hn
    rcases z with ⟨b, x, d⟩
    have hb : b = true := mem_singleton.mp (mem_product.mp hz).1
    subst b
    have hd : d = false := by cases d <;> simp_all [jointFlags, labelOne]
    subst d
    rw [BornProb, juntaJointRound_zero _ _ _ _ _ _ (by rw [juntaJointPrep_flag_amplitude]; rfl)]
    simp
  rw [hmass_eq m, juntaJointRound]
  apply prepared_aa_born_success _ _ _ α m (juntaJointPrep_unitary c h k θ) ha hu
  have h0 := hmass_eq 0
  rw [juntaJointRound, (prepared_aa_actual_circuit _ _ _ _ (juntaJointPrep_unitary c h k θ)).2.2.2,
    pow_zero, applyGate_one] at h0
  rw [← h0, juntaJointPrep_initial_mass, hp]

end QatlibQuantumMachineLearning.Papers.ExactTNN23
