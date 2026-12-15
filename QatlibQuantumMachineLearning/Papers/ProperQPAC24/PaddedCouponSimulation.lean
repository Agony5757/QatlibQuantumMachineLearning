module

public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponCounting
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedCouponCompare
public import QatlibQuantumMachineLearning.Papers.ProperQPAC24.PaddedFourierEnsemble
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.ChannelHelpers.FinitePOVMTraceDistance
public import Qatlib.Concepts.Information.States.MixedFidelity.FidelityMetric.PhyslibBridge
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Approximation by a signature-only mixture

Resampling the padding frequencies classically and preparing a state determined by their modular
signature gives an approximation to the Fourier-transformed padded coupon ensemble. The bound
uses the probability of a zero total on any observed coupon. A fixed fallback handles signatures
whose canonical sector is empty, so these signatures do not require division by zero.

The construction follows Nayak and Sinha, arXiv:2403.03295v1, Section 4.2 and Appendix A.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Matrix Finset
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection
open Qatlib.Concepts.MbqcFlow.FlowDecision.MeasurementStatisticsExt
open Qatlib.Concepts.MixedFidelity.FidelityMetric
open Qatlib.Concepts.MixedFidelity.FidelityMetric.FinitePOVMTraceDistance
open Qatlib.Concepts.MonteCarloMean.FinDistBounds.FiniteOutputDistinguishability

/-- The coupons with nonzero entries in a modular signature. -/
def signatureCoupons {n p : ℕ} (s : Fin n → ZMod p) : Finset (Fin n) :=
  univ.filter fun q => s q ≠ 0

/-- The allowed coupon and padding register pairs with exactly the given modular signature. -/
def paddedSector {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (s : Fin n → ZMod p) : Finset (PadBasis n p t) :=
  (couponWords S t ×ˢ univ).filter fun a => modularSignature a = s

/-- The target sector whose allowed coupon set is determined by the signature alone. -/
def canonicalSector {n p t : ℕ} [NeZero p] (s : Fin n → ZMod p) : Finset (PadBasis n p t) :=
  paddedSector (signatureCoupons s) s

@[simp] private theorem mem_paddedSector {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (s : Fin n → ZMod p) (a : PadBasis n p t) :
    a ∈ paddedSector S s ↔ (∀ r, a.1 r ∈ S) ∧ modularSignature a = s := by
  simp [paddedSector, couponWords, Fintype.mem_piFinset]

/-- The original zero-signature sector is nonempty whenever the coupon set is nonempty. -/
theorem paddedSector_zero_nonempty {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (hS : S.Nonempty) : (paddedSector (p := p) (t := t) S 0).Nonempty := by
  obtain ⟨q, hq⟩ := hS
  refine ⟨(fun _ => q, fun _ => 0), (mem_paddedSector _ _ _).2 ⟨fun _ => hq, ?_⟩⟩
  funext q'
  simp [modularSignature]

/-- The canonical replacement for signature zero has no register pairs at positive length,
so its unnormalized projector cannot be divided by its squared norm. -/
theorem canonicalSector_zero_eq_empty {n p t : ℕ} [NeZero p] (ht : t ≠ 0) :
    canonicalSector (n := n) (p := p) (t := t) 0 = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  let r : Fin t := ⟨0, Nat.pos_of_ne_zero ht⟩
  have h := ((mem_paddedSector _ _ _).1 ha).1 r
  simp [signatureCoupons] at h

private theorem markedVector_sector_eq {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (s : Fin n → ZMod p) :
    MarkedVector (paddedSector (t := t) S s) 1 0 = signatureBlock S s := by
  funext a
  simp [MarkedVector, signatureBlock]

private theorem canonical_subset_paddedSector {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (s : Fin n → ZMod p) (hS : (paddedSector (t := t) S s).Nonempty) :
    canonicalSector (t := t) s ⊆ paddedSector (t := t) S s := by
  obtain ⟨a, ha⟩ := hS
  obtain ⟨hword, hs⟩ := (mem_paddedSector S s a).1 ha
  have hsub : signatureCoupons s ⊆ S := by
    intro q hq
    have hne : s q ≠ 0 := (mem_filter.mp hq).2
    by_contra hqS
    apply hne
    rw [← hs]
    exact modularSignature_eq_zero a q fun r hr => hqS (hr ▸ hword r)
  intro a' ha'
  obtain ⟨hword', hs'⟩ := (mem_paddedSector (signatureCoupons s) s a').1 ha'
  exact (mem_paddedSector S s a').2 ⟨fun r => hsub (hword' r), hs'⟩

private theorem mem_cancelledPadding_iff {n p t : ℕ} [NeZero p] (a : PadBasis n p t) :
    a.2 ∈ cancelledPadding a.1 ↔ ∃ r, modularSignature a (a.1 r) = 0 := by
  simp [cancelledPadding, modularSignature, Finset.sum_filter]

private theorem paddedSector_sdiff_canonical {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (s : Fin n → ZMod p) : paddedSector (t := t) S s \ canonicalSector s =
      (((couponWords S t ×ˢ univ).filter fun a : PadBasis n p t =>
        a.2 ∈ cancelledPadding a.1).filter fun a => modularSignature a = s) := by
  ext a
  by_cases hs : modularSignature a = s
  · simp [canonicalSector, couponWords, Fintype.mem_piFinset, signatureCoupons,
      mem_cancelledPadding_iff, hs, not_forall]
  · simp [canonicalSector, hs]

private theorem paddedSector_card_sum {n p t : ℕ} [NeZero p] (S : Finset (Fin n)) :
    (∑ s : Fin n → ZMod p, (paddedSector (t := t) S s).card) = S.card ^ t * p ^ t := by
  classical
  simp only [paddedSector]
  rw [sum_card_fiberwise_eq_card_filter]
  simp [ZMod.card]

private theorem paddedSector_total_real {n p t : ℕ} [NeZero p] (S : Finset (Fin n)) :
    (∑ s : Fin n → ZMod p, ((paddedSector (t := t) S s).card : ℝ)) =
      (S.card : ℝ) ^ t * (p : ℝ) ^ t := by
  exact_mod_cast paddedSector_card_sum (t := t) (p := p) S

private theorem paddedSector_total_pos {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (hS : S.Nonempty) :
    (0 : ℝ) < ∑ s : Fin n → ZMod p, ((paddedSector (t := t) S s).card : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hk : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [paddedSector_total_real]
  positivity

private theorem cancelled_sector_sum_mul_le {n p t : ℕ} [NeZero p] (S : Finset (Fin n)) :
    p * (∑ s : Fin n → ZMod p, (paddedSector (t := t) S s \ canonicalSector s).card) ≤
      S.card ^ t * (S.card * p ^ t) := by
  classical
  simp_rw [paddedSector_sdiff_canonical]
  rw [sum_card_fiberwise_eq_card_filter]
  simpa using (cancelledPadding_coupon_pairs_card_mul_le (t := t) (p := p) S)

/-- The repaired comparison ensemble, with weights from the source sectors and output states
determined solely by each modular signature. -/
noncomputable def paddedApprox {n p t : ℕ} [NeZero p] (fallback : PadBasis n p t)
    (S : Finset (Fin n)) : Matrix (PadBasis n p t) (PadBasis n p t) ℂ :=
  supportMixture fallback (paddedSector S) canonicalSector

/-- The genuine Fourier-transformed sample ensemble is the mixture on the original sectors. -/
theorem paddedFourier_eq_supportMixture {n p t : ℕ} [NeZero p]
    (fallback : PadBasis n p t) (S : Finset (Fin n)) :
    paddingFourier * paddedEnsemble S * paddingFourierᴴ =
      supportMixture fallback (paddedSector S) (paddedSector S) := by
  rw [padded_fourier_blocks, supportMixture_self, paddedSector_total_real]
  simp only [markedVector_sector_eq, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast]
  rw [← mul_inv, mul_comm ((p : ℂ) ^ t) ((S.card : ℂ) ^ t)]

/-- A classical sampler can implement the comparison mixture by drawing an independent uniform
padding word for its coupon word, then preparing the state indexed by the resulting signature. -/
theorem paddedApprox_eq_classical_draw {n p t : ℕ} [NeZero p] (fallback : PadBasis n p t)
    (S : Finset (Fin n)) : paddedApprox fallback S =
      ((S.card : ℂ) ^ t * (p : ℂ) ^ t)⁻¹ •
        ∑ a ∈ couponWords S t ×ˢ univ,
          outerProduct (supportState fallback (canonicalSector (modularSignature a))) := by
  classical
  let W := couponWords S t ×ˢ (univ : Finset (Fin t → ZMod p))
  let O (s : Fin n → ZMod p) := outerProduct (supportState fallback (canonicalSector s))
  have hfiber : (W : Set (PadBasis n p t)).MapsTo modularSignature (univ : Finset (Fin n → ZMod p)) :=
    fun _ _ => mem_univ _
  have hcard (s : Fin n → ZMod p) :
      (∑ a ∈ W.filter (fun a => modularSignature a = s), O (modularSignature a)) =
        ((paddedSector (t := t) S s).card : ℂ) • O s := by
    calc
      _ = ∑ _a ∈ W.filter (fun a => modularSignature a = s), O s := by
        exact sum_congr rfl fun a ha => congrArg O (mem_filter.mp ha).2
      _ = _ := by simp [W, paddedSector, Nat.cast_smul_eq_nsmul]
  change supportMixture fallback (paddedSector S) canonicalSector =
    ((S.card : ℂ) ^ t * (p : ℂ) ^ t)⁻¹ • ∑ a ∈ W, O (modularSignature a)
  rw [← sum_fiberwise_of_maps_to hfiber (fun a => O (modularSignature a))]
  simp only [supportMixture, Finset.smul_sum, hcard, paddedSector_total_real, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_inv_mul, mul_smul, O]

/-- The rotated padded coupon sample density and the signature-only density have trace
distance at most `sqrt(|S|/p)`. The comparison includes the zero signature. -/
theorem paddedApprox_trace_distance {n p t : ℕ} [NeZero p] (fallback : PadBasis n p t)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (paddingFourier * paddedEnsemble S * paddingFourierᴴ - paddedApprox fallback S).traceNorm / 2 ≤
      Real.sqrt ((S.card : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hpos := paddedSector_total_pos (t := t) (p := p) S hS
  rw [paddedFourier_eq_supportMixture fallback S, paddedApprox]
  refine (supportMixture_trace_distance fallback _ _ (canonical_subset_paddedSector S) hpos).trans ?_
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ hpos hp).2
  rw [paddedSector_total_real]
  have hbound : (p : ℝ) * ∑ s : Fin n → ZMod p,
      ((paddedSector (t := t) S s \ canonicalSector s).card : ℝ) ≤
      (S.card : ℝ) ^ t * ((S.card : ℝ) * (p : ℝ) ^ t) := by
    exact_mod_cast cancelled_sector_sum_mul_le (t := t) (p := p) S
  rw [mul_comm _ (p : ℝ)]
  exact hbound.trans_eq (by ring)

/-- At zero samples, the coupon-set restriction on each sector is vacuous. -/
theorem paddedApprox_eq_rotated_zero_samples {n p : ℕ} [NeZero p]
    (fallback : PadBasis n p 0) (S : Finset (Fin n)) :
    paddedApprox fallback S = paddingFourier * paddedEnsemble S * paddingFourierᴴ := by
  have hsector : canonicalSector (n := n) (p := p) (t := 0) = paddedSector S := by
    funext s
    ext a
    change a ∈ paddedSector (signatureCoupons s) s ↔ a ∈ paddedSector S s
    simp only [mem_paddedSector]
    constructor <;> intro h <;> exact ⟨fun r => Fin.elim0 r, h.2⟩
  rw [paddedFourier_eq_supportMixture fallback S, paddedApprox, hsector]

/-- The comparison in the trace-distance scale of Eq. (4.8), where the numerator is `|S|^t`. -/
theorem paddedApprox_trace_distance_source_bound {n p t : ℕ} [NeZero p]
    (fallback : PadBasis n p t) (S : Finset (Fin n)) (hS : S.Nonempty) :
    (paddingFourier * paddedEnsemble S * paddingFourierᴴ - paddedApprox fallback S).traceNorm / 2 ≤
      Real.sqrt ((S.card : ℝ) ^ t / p) := by
  by_cases ht : t = 0
  · subst t
    rw [paddedApprox_eq_rotated_zero_samples fallback S, sub_self]
    simp
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hk : 1 ≤ (S.card : ℝ) := by exact_mod_cast hS.card_pos
  exact (paddedApprox_trace_distance fallback S hS).trans <|
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (le_self_pow₀ hk ht) hp)

/-- The Fourier-rotated genuine ensemble is a density operator in finite coordinates. -/
theorem paddedFourier_density_on_fin {n p t d : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (S : Finset (Fin n))
    (hS : S.Nonempty) :
    IsDensityOperator (Matrix.submatrix (paddingFourier * paddedEnsemble S * paddingFourierᴴ) e e) := by
  rw [paddedFourier_eq_supportMixture fallback S]
  have h := supportMixture_density fallback (paddedSector S) (paddedSector S)
    (paddedSector_total_pos S hS)
  exact ⟨h.1.submatrix e, by rw [Matrix.trace_submatrix]; exact h.2⟩

/-- The classical comparison ensemble is a density operator in finite coordinates. -/
theorem paddedApprox_density_on_fin {n p t d : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (S : Finset (Fin n))
    (hS : S.Nonempty) : IsDensityOperator ((paddedApprox fallback S).submatrix e e) := by
  have h := supportMixture_density fallback (paddedSector S) canonicalSector
    (paddedSector_total_pos S hS)
  exact ⟨h.1.submatrix e, by rw [Matrix.trace_submatrix]; exact h.2⟩

/-- The pure state associated with a signature is a normalized density operator on the
measurement register for all signatures. -/
theorem paddedSignature_density_on_fin {n p t d : ℕ} [NeZero p]
    (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t) (s : Fin n → ZMod p) :
    IsDensityOperator ((outerProduct (supportState fallback (canonicalSector s))).submatrix e e) := by
  have h := Qatlib.Foundations.PureStateMath.BornBridge.outerProduct_density
    (supportState_normalized fallback (canonicalSector s))
  exact ⟨h.1.submatrix e, by rw [Matrix.trace_submatrix]; exact h.2⟩

/-- The probability of each outcome in the comparison experiment is its conditional Born
probability averaged over classical coupon words and independent uniform padding words.
The conditional outcome law depends on the words only through their modular signature. -/
theorem paddedApprox_outcome_prob_eq_classical_draw {n p t d : ℕ} [NeZero p] {O : Type}
    [Fintype O] (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (S : Finset (Fin n)) (hS : S.Nonempty) (E : FinitePOVM O d) (o : O) :
    (povmRecordLaw E _ (paddedApprox_density_on_fin e fallback S hS)).prob o =
      (∑ a ∈ couponWords S t ×ˢ univ,
        (povmRecordLaw E _ (paddedSignature_density_on_fin e fallback (modularSignature a))).prob o) /
        ((S.card : ℝ) ^ t * (p : ℝ) ^ t) := by
  let W := couponWords S t ×ˢ (univ : Finset (Fin t → ZMod p))
  let Z (a : PadBasis n p t) : Matrix (Fin d) (Fin d) ℂ :=
    (outerProduct (supportState fallback (canonicalSector (modularSignature a)))).submatrix e e
  let scale : ℂ := ((S.card : ℂ) ^ t * (p : ℂ) ^ t)⁻¹
  have hsub : (paddedApprox fallback S).submatrix e e = scale • ∑ a ∈ W, Z a := by
    rw [paddedApprox_eq_classical_draw]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply, scale, W, Z]
  apply Complex.ofReal_injective
  rw [povmRecordLaw_prob_complex, hsub, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sum]
  simp only [povmRecordLaw_prob_complex, W, Z, scale, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_natCast, div_eq_inv_mul]

/-- Every Boolean success test on a finite POVM differs between the rotated genuine ensemble
and the classical draw-and-prepare ensemble by at most the error in Eq. (4.8). -/
theorem paddedApprox_test_gap_le {n p t d : ℕ} [NeZero p] {O : Type}
    [Fintype O] [DecidableEq O] (e : Fin d ≃ PadBasis n p t) (fallback : PadBasis n p t)
    (S : Finset (Fin n)) (hS : S.Nonempty) (E : FinitePOVM O d)
    (test : O → Bool) :
    testGap
      (povmRecordLaw E _ (paddedFourier_density_on_fin e fallback S hS))
      (povmRecordLaw E _ (paddedApprox_density_on_fin e fallback S hS)) test ≤
      Real.sqrt ((S.card : ℝ) ^ t / p) := by
  refine (testGap_le _ _ _).trans ((measured_tv_le E _ _ _ _).trans ?_)
  have hrelabel (A B : Matrix (PadBasis n p t) (PadBasis n p t) ℂ) :
      (A.submatrix e e - B.submatrix e e).traceNorm = (A - B).traceNorm := by
    have h : A.submatrix e e - B.submatrix e e = (A - B).submatrix e e := by
      ext i j
      rfl
    rw [h, traceNorm_submatrix_equiv]
  rw [hrelabel]
  exact paddedApprox_trace_distance_source_bound fallback S hS

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
