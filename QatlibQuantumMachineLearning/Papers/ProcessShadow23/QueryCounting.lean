module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.PauliPreparation
public import QuantumInfo.ForMathlib.HermitianMat.CFC
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union
import QatlibQuantumMachineLearning.Concepts.PauliOverlap.Parseval

/-! Counting the Pauli alternatives distinguishable at a given query tolerance. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Matrix
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliWord)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-- The exact answer to a process query on the maximally mixed output channel. -/
noncomputable def nullReply {n : ℕ} (q : ProcessQuery (Reg n)) : ℝ :=
  inner ℝ q.observable (depolarizingOutput n).M

private theorem observable_hilbert_schmidt_sq_le {n : ℕ} (q : ProcessQuery (Reg n)) :
    ‖q.observable‖^2 ≤ (2 : ℝ)^n := by
  rw [HermitianMat.norm_eq_sum_eigenvalues_sq]
  calc
    _ ≤ ∑ _i : Reg n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      have h := spectrum.norm_le_norm_of_mem (q.observable.H.eigenvalues_mem_spectrum_real i)
      rw [Real.norm_eq_abs] at h
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
        (h.trans q.norm_le) 2
    _ = _ := by simp [Reg]

/-- A Pauli preparation changes a general observable's response by its
normalized Pauli trace overlap times the alternative's amplitude. -/
theorem pauli_reply_shift {n : ℕ} (q : ProcessQuery (Reg n)) (a : NonidentityPauli n)
    (ε : ℝ) (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1) :
    inner ℝ q.observable ((CPTPMap.replacement (pauliPreparation a ε hε)) q.input).M -
        nullReply q =
      ((2 : ℝ)^n)⁻¹ * (3*ε) * (Matrix.trace (pauliWord a.val * q.observable.mat)).re := by
  rw [CPTPMap.replacement_apply, nullReply, HermitianMat.inner_eq_re_trace,
    HermitianMat.inner_eq_re_trace]
  let O := q.observable.mat
  change (Matrix.trace (O * pauliAlternativeState a (3*ε))).re
    - (Matrix.trace (O * pauliNullState n)).re = _
  let k := ((2 : ℝ)^n)⁻¹
  have hk : ((2 : ℂ)^n)⁻¹ = (k : ℂ) := by push_cast [k]; rfl
  simp only [pauliAlternativeState, pauliNullState, hk, Matrix.mul_smul, Matrix.mul_add,
    Matrix.mul_one, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Complex.re_ofReal_mul,
    Complex.add_re, Matrix.trace_mul_comm O (pauliWord a.val)]
  change k * (O.trace.re + (3*ε) * (Matrix.trace (pauliWord a.val * O)).re) - k * O.trace.re =
    k * (3*ε) * (Matrix.trace (pauliWord a.val * O)).re
  ring

/-- The squared response shifts across all nonidentity Pauli alternatives
sum to at most 9ε² for a norm-one observable. -/
theorem sum_pauli_reply_shift_sq_le {n : ℕ} (q : ProcessQuery (Reg n)) (ε : ℝ)
    (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1) :
    (∑ a : NonidentityPauli n,
      (inner ℝ q.observable ((CPTPMap.replacement (pauliPreparation a ε hε)) q.input).M -
          nullReply q)^2) ≤ (3*ε)^2 := by
  let d := (2 : ℝ)^n
  let overlap (a : Fin n → Fin 4) := (Matrix.trace (pauliWord a * q.observable.mat)).re
  have hd : 0 < d := by dsimp [d]; positivity
  have hAll : ∑ a, (overlap a)^2 ≤ d^2 := by
    rw [show (∑ a, overlap a ^ 2) = d * (Matrix.trace (q.observable.mat*q.observable.mat)).re by
      exact QatlibQuantumMachineLearning.Concepts.PauliOverlap.sum_sq_pauli_overlaps _ q.observable.H]
    have hTrace : (Matrix.trace (q.observable.mat * q.observable.mat)).re = ‖q.observable‖^2 := by
      change RCLike.re (Matrix.trace (q.observable.mat * q.observable.mat)) = ‖q.observable‖^2
      rw [← HermitianMat.inner_eq_re_trace]
      exact real_inner_self_eq_norm_sq q.observable
    rw [hTrace, show d^2 = d*d by ring]
    exact mul_le_mul_of_nonneg_left (observable_hilbert_schmidt_sq_le q) hd.le
  have hSubset : (∑ a : NonidentityPauli n, (overlap a.val)^2) ≤ d^2 := by
    calc
      _ = ∑ a ∈ Finset.univ.erase (identityPauliLabel n), overlap a^2 := by
        exact (Finset.sum_subtype _ (p := fun a => a ≠ identityPauliLabel n)
          (F := inferInstance) (fun a => by simp) (fun a => overlap a^2)).symm
      _ ≤ ∑ a, overlap a^2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun a _ _ => sq_nonneg (overlap a))
      _ ≤ _ := hAll
  have hFactor : (d⁻¹*(3*ε))^2 * d^2 = (3*ε)^2 := by
    rw [← mul_pow]
    congr 1
    field_simp
  calc
    _ = (d⁻¹*(3*ε))^2 * ∑ a : NonidentityPauli n, overlap a.val ^ 2 := by
      simp_rw [pauli_reply_shift q _ ε hε, d, overlap, Finset.mul_sum, mul_pow]
    _ ≤ (d⁻¹*(3*ε))^2 * d^2 := mul_le_mul_of_nonneg_left hSubset (sq_nonneg _)
    _ = _ := hFactor

/-- A query with positive tolerance τ can rule out at most 9ε²/τ² Pauli
alternatives when its reply is the exact null response. -/
theorem pauli_alternatives_rejected_bound {n : ℕ} (q : ProcessQuery (Reg n)) (ε : ℝ)
    (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1) (C : Finset (NonidentityPauli n)) :
    ((C.filter fun a =>
      ¬ q.accepts (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply q)).card : ℝ) *
      q.tolerance^2 ≤ (3*ε)^2 := by
  classical
  let rejected := C.filter fun a =>
    ¬ q.accepts (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply q)
  let shift := fun a : NonidentityPauli n =>
    inner ℝ q.observable ((CPTPMap.replacement (pauliPreparation a ε hε)) q.input).M -
      nullReply q
  calc
    _ = ∑ _a ∈ rejected, q.tolerance^2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, rejected]
    _ ≤ ∑ a ∈ rejected, shift a^2 := by
      apply Finset.sum_le_sum
      intro a ha
      have h := (Finset.mem_filter.mp ha).2
      change ¬ |nullReply q - inner ℝ q.observable
          ((CPTPMap.replacement (pauliPreparation a ε hε)) q.input).M| ≤ q.tolerance at h
      have h' : q.tolerance ≤ |shift a| := by
        rw [abs_sub_comm] at h
        exact (lt_of_not_ge h).le
      simpa only [sq_abs] using (sq_le_sq₀ q.tolerance_nonneg (abs_nonneg _)).2 h'
    _ ≤ ∑ a, shift a^2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun a _ _ => sq_nonneg (shift a))
    _ ≤ _ := sum_pauli_reply_shift_sq_le q ε hε


/-- A sequence of tolerance-τ queries that rejects the null transcript
for every Pauli alternative has length at least |C|τ²/(9ε²), in
multiplicative form. Queries may be fixed along a single adaptive path. -/
theorem pauli_separating_queries_lower_bound {n t : ℕ} (C : Finset (NonidentityPauli n))
    (ε τ : ℝ) (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1)
    (queries : Fin t → ProcessQuery (Reg n)) (hTolerance : ∀ i, (queries i).tolerance = τ)
    (hSeparates : ∀ a ∈ C, ∃ i, ¬ (queries i).accepts
      (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply (queries i))) :
    (C.card : ℝ)*τ^2 ≤ (t : ℝ)*(3*ε)^2 := by
  classical
  let rejected := fun i : Fin t => C.filter fun a => ¬ (queries i).accepts
    (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply (queries i))
  have hSub : C ⊆ Finset.univ.biUnion rejected := by
    intro a ha
    obtain ⟨i, hi⟩ := hSeparates a ha
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hi⟩⟩
  have hCard : (C.card : ℝ) ≤ ∑ i, ((rejected i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_biUnion_le
  calc
    _ ≤ (∑ i, ((rejected i).card : ℝ)) * τ^2 := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
    _ = ∑ i, ((rejected i).card : ℝ) * τ^2 := Finset.sum_mul ..
    _ ≤ ∑ _i : Fin t, (3*ε)^2 := Finset.sum_le_sum fun i _ => by
      simpa only [rejected, hTolerance i] using pauli_alternatives_rejected_bound (queries i) ε hε C
    _ = _ := by simp [nsmul_eq_mul]


/-- The verdict of a deterministic adaptive tester cannot change on a common
admissible transcript. Correctly distinguishing every alternative therefore
requires the stated query budget on the exact null transcript. -/
theorem deterministic_pauli_query_lower_bound {n t : ℕ} (C : Finset (NonidentityPauli n))
    (ε τ : ℝ) (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1)
    (policy : (i : Fin t) → (Fin i.val → ℝ) → ProcessQuery (Reg n))
    (verdict : (Fin t → ℝ) → Bool) (nullTranscript : Fin t → ℝ)
    (hTolerance : ∀ i history, (policy i history).tolerance = τ)
    (hExact : ∀ i : Fin t, nullTranscript i =
      nullReply (policy i (fun j => nullTranscript ⟨j.val, j.isLt.trans i.isLt⟩)))
    (hNull : verdict nullTranscript = false)
    (hAccept : ∀ a ∈ C, ∀ transcript : Fin t → ℝ,
      (∀ i, (policy i (fun j => transcript ⟨j.val, j.isLt.trans i.isLt⟩)).accepts
        (CPTPMap.replacement (pauliPreparation a ε hε)) (transcript i)) →
      verdict transcript = true) :
    (C.card : ℝ)*τ^2 ≤ (t : ℝ)*(3*ε)^2 := by
  classical
  let queries := fun i : Fin t =>
    policy i (fun j => nullTranscript ⟨j.val, j.isLt.trans i.isLt⟩)
  apply pauli_separating_queries_lower_bound C ε τ hε queries (fun i => hTolerance i _)
  intro a ha
  by_contra! hCommon
  have hSame := hAccept a ha nullTranscript (fun i => by rw [hExact i]; exact hCommon i)
  rw [hNull] at hSame
  contradiction


/-- A replacement channel oracle can use the exact null reply whenever that
reply is permitted. At other queries it may use its own exact expectation. -/
noncomputable def compatibleReply {n : ℕ} (out : MState (Reg n)) (q : ProcessQuery (Reg n)) : ℝ :=
  if q.accepts (CPTPMap.replacement out) (nullReply q) then nullReply q
  else inner ℝ q.observable out.M

/-- The oracle that mimics the null answer where possible always returns
an admissible reply for the specified preparation channel. -/
theorem compatible_reply_admissible {n : ℕ} (out : MState (Reg n)) (q : ProcessQuery (Reg n)) :
    q.accepts (CPTPMap.replacement out) (compatibleReply out q) := by
  unfold compatibleReply
  split_ifs with h
  · exact h
  · rw [replacement_query_iff, sub_self, abs_zero]
    exact q.tolerance_nonneg

/-- Finite randomized null-transcript bound. The failure evidence for an
alternative counts seeds on which its admissible oracle can follow the entire
null transcript and the verdict is still negative. -/
theorem randomized_pauli_query_lower_bound {n t : ℕ} {S : Type*} [Fintype S]
    (C : Finset (NonidentityPauli n)) (ε τ δ : ℝ) (hε : 3*ε ∈ Set.Icc (-1 : ℝ) 1)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (hMass : ∑ s, p s = 1)
    (queries : S → Fin t → ProcessQuery (Reg n))
    (hTolerance : ∀ s i, (queries s i).tolerance = τ)
    (verdict : S → Bool) (hNull : (∑ s, if verdict s then p s else 0) ≤ δ)
    (hAlternative : ∀ a ∈ C, (∑ s, if verdict s = false ∧
      (∀ i, (queries s i).accepts (CPTPMap.replacement (pauliPreparation a ε hε))
        (nullReply (queries s i))) then p s else 0) ≤ δ) :
    (C.card : ℝ)*(1-2*δ)*τ^2 ≤ (t : ℝ)*(3*ε)^2 := by
  classical
  let detected (s : S) (a : NonidentityPauli n) := ∃ i, ¬ (queries s i).accepts
    (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply (queries s i))
  have hDetect (a : NonidentityPauli n) (ha : a ∈ C) :
      1-2*δ ≤ ∑ s, if detected s a then p s else 0 := by
    have hAlt := hAlternative a ha
    have hPoint (s : S) : p s ≤
        (if detected s a then p s else 0) + (if verdict s then p s else 0) +
        (if verdict s = false ∧ (∀ i, (queries s i).accepts
          (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply (queries s i)))
          then p s else 0) := by
      by_cases h : detected s a
      · rw [ite_eq_left h]
        have h₁ : 0 ≤ if verdict s then p s else 0 := by split <;> first | exact hp s | rfl
        have h₂ : 0 ≤ if verdict s = false ∧ (∀ i, (queries s i).accepts
            (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply (queries s i)))
            then p s else 0 := by split <;> first | exact hp s | rfl
        linarith only [h₁, h₂]
      · have hAll (i : Fin t) : (queries s i).accepts
          (CPTPMap.replacement (pauliPreparation a ε hε)) (nullReply (queries s i)) := by
          by_contra hReject
          exact h ⟨i,hReject⟩
        cases verdict s <;> simp [h, hAll]
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hPoint s)
    simp only [hMass, Finset.sum_add_distrib] at hs
    linarith only [hs,hAlt,hNull]
  let distinguished (s : S) := C.filter (detected s)
  have hCard (s : S) : ((distinguished s).card : ℝ)*τ^2 ≤ (t : ℝ)*(3*ε)^2 := by
    apply pauli_separating_queries_lower_bound _ ε τ hε (queries s) (hTolerance s)
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  have hRate : (C.card : ℝ)*(1-2*δ) ≤ ∑ s, p s*((distinguished s).card : ℝ) := by
    calc
      _ = ∑ _a ∈ C, (1-2*δ) := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ C, ∑ s, if detected s a then p s else 0 :=
        Finset.sum_le_sum hDetect
      _ = ∑ s, ∑ a ∈ C, if detected s a then p s else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s _
        rw [← Finset.sum_filter]
        simp only [distinguished, Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    _ ≤ (∑ s, p s*((distinguished s).card : ℝ))*τ^2 :=
      mul_le_mul_of_nonneg_right hRate (sq_nonneg _)
    _ = ∑ s, p s*(((distinguished s).card : ℝ)*τ^2) := by simp [Finset.sum_mul,mul_assoc]
    _ ≤ ∑ s, p s*((t : ℝ)*(3*ε)^2) := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (hCard s) (hp s)
    _ = _ := by rw [← Finset.sum_mul, hMass, one_mul]

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
