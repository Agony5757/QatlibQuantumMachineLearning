module

public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.SparsePauliRepresentation
public import QatlibQuantumMachineLearning.Papers.ProcessShadow23.UniformResourceRates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! End-to-end counted Algorithm 1 training, counted target-state feature-read
prediction (Lemma 3), approximate feature-read sensitivity, and the unified
Theorem 1 resource bound for Wadhwa & Doosti (arXiv:2310.02075v4). -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ProcessShadow23

open Qatlib.Foundations.PureStateMath (Reg)
open MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-- Iteratively construct the degree-dependent constant table
`j ↦ (3^j, (3^j)⁻¹, √(3^j))` for `j = 0, ..., k`, charging `O(k)` arithmetic
operations (eliminating pre-prepared constant assumptions). Under the unit-cost
RAM model, each `Fin.snoc` table extension and each table lookup is `O(1)`. -/
noncomputable def buildDegreeTable : (k : ℕ) → (Fin (k + 1) → ℝ × ℝ × ℝ) × ℕ
  | 0 => (fun _ => (1, 1, 1), 2)
  | k + 1 =>
    let prev := buildDegreeTable k
    let last := prev.1 (Fin.last k)
    let next : ℝ × ℝ × ℝ := (3 * last.1, last.2.1 / 3, Real.sqrt 3 * last.2.2)
    (Fin.snoc prev.1 next, prev.2 + 4)

/-- `buildDegreeTable k` produces exact `(3^j, (3^j)⁻¹, √(3^j))` for every
`j ≤ k` in `4 * k + 2` operations. -/
theorem build_degree_table_spec (k : ℕ) :
    (∀ j : Fin (k + 1),
      (buildDegreeTable k).1 j = ((3 : ℝ) ^ j.val, ((3 : ℝ) ^ j.val)⁻¹, Real.sqrt ((3 : ℝ) ^ j.val))) ∧
      (buildDegreeTable k).2 = 4 * k + 2 := by
  induction k with
  | zero =>
    refine ⟨?_, rfl⟩
    intro j
    simp [buildDegreeTable]
  | succ k ih =>
    obtain ⟨hTable, hCost⟩ := ih
    refine ⟨?_, by simp [buildDegreeTable, hCost]; omega⟩
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp only [buildDegreeTable, Fin.snoc_last, Fin.val_last]
      have hLast := hTable (Fin.last k)
      simp only [Fin.val_last] at hLast
      rw [hLast]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [pow_succ']
      · rw [div_eq_mul_inv, ← mul_inv, pow_succ]
      · rw [← Real.sqrt_mul (by norm_num), pow_succ']
    · intro j'
      simp only [buildDegreeTable, Fin.snoc_castSucc, Fin.val_castSucc]
      exact hTable j'

private def evalSparseEmpiricalSum {n : ℕ} (w : SparsePauliWord n) :
    List (StabilizerDraw n × ℝ) → ℝ × ℕ
  | [] => (0, 0)
  | s :: rest =>
    let feat := evalSparseStabilizerFeature w s.1
    let tail := evalSparseEmpiricalSum w rest
    (feat.1 * s.2 + tail.1, feat.2 + tail.2 + 3)

private theorem evalSparseEmpiricalSum_spec {n : ℕ} {w : SparsePauliWord n}
    (hCan : IsCanonicalSparseWord w) (samples : List (StabilizerDraw n × ℝ)) :
    (evalSparseEmpiricalSum w samples).1 =
        (samples.map fun s => stabilizerWordFeature (sparseWordToDense w) s.1 * s.2).sum ∧
      (evalSparseEmpiricalSum w samples).2 = samples.length * (3 * w.length + 4) := by
  induction samples with
  | nil => simp [evalSparseEmpiricalSum]
  | cons s rest ih =>
    obtain ⟨hFeatVal, hFeatCost⟩ := eval_sparse_stabilizer_feature_spec hCan s.1
    obtain ⟨hRestVal, hRestCost⟩ := ih
    refine ⟨?_, ?_⟩
    · simp [evalSparseEmpiricalSum, hFeatVal, hRestVal]
    · simp only [evalSparseEmpiricalSum, hFeatCost, hRestCost, List.length_cons]
      ring

private noncomputable def trainSparseWordList {n : ℕ} (k : ℕ) (accuracy scale : ℝ)
    (table : Fin (k + 1) → ℝ × ℝ × ℝ) (samples : List (StabilizerDraw n × ℝ)) :
    List (SparsePauliWord n) → List (SparsePauliWord n × ℝ) × ℕ
  | [] => ([], 0)
  | w :: ws =>
    let empSum := evalSparseEmpiricalSum w samples
    let est : ℝ := empSum.1 / (samples.length : ℝ)
    let rest := trainSparseWordList k accuracy scale table samples ws
    if hw : w.length ≤ k then
      let entry := table ⟨w.length, Nat.lt_succ_of_le hw⟩
      if 2 * accuracy < entry.2.1 ∧ 2 * entry.2.2 * accuracy * scale < |est| then
        ((w, entry.1 * est) :: rest.1, empSum.2 + rest.2 + samples.length + 9)
      else
        (rest.1, empSum.2 + rest.2 + samples.length + 9)
    else
      (rest.1, empSum.2 + rest.2 + samples.length + 2)

private theorem trainSparseWordList_spec {n : ℕ} (k : ℕ) (accuracy scale : ℝ)
    (samples : List (StabilizerDraw n × ℝ))
    (words : List (SparsePauliWord n))
    (hWords : ∀ w ∈ words, IsCanonicalSparseWord w ∧ w.length ≤ k) :
    let table := (buildDegreeTable k).1
    let res := trainSparseWordList k accuracy scale table samples words
    (∀ pair ∈ res.1, IsCanonicalSparseWord pair.1 ∧ pair.1.length ≤ k) ∧
      res.1.length ≤ words.length ∧
      (∀ f : (Fin n → Fin 4) → ℝ,
        (res.1.map fun pair => pair.2 * f (sparseWordToDense pair.1)).sum =
          (words.map fun w =>
            thresholdedPauliEstimate (pauliWeight (sparseWordToDense w)) accuracy scale
              ((samples.map fun s =>
                stabilizerWordFeature (sparseWordToDense w) s.1 * s.2).sum / (samples.length : ℝ)) *
              f (sparseWordToDense w)).sum) ∧
      res.2 ≤ words.length * (samples.length * (3 * k + 5) + 9) := by
  classical
  induction words with
  | nil =>
    simp [trainSparseWordList]
  | cons w ws ih =>
    have hwSpec := hWords w List.mem_cons_self
    have hwsSpec : ∀ u ∈ ws, IsCanonicalSparseWord u ∧ u.length ≤ k :=
      fun u hu => hWords u (List.mem_cons_of_mem w hu)
    obtain ⟨hCan, hLen⟩ := hwSpec
    obtain ⟨hRestProp, hRestLen, hRestSum, hRestCost⟩ := ih hwsSpec
    obtain ⟨hEmpVal, hEmpCost⟩ := evalSparseEmpiricalSum_spec hCan samples
    have hTable := (build_degree_table_spec k).1 ⟨w.length, Nat.lt_succ_of_le hLen⟩
    have hWeight : pauliWeight (sparseWordToDense w) = w.length := pauli_weight_sparse_word hCan
    let est := (samples.map fun s =>
      stabilizerWordFeature (sparseWordToDense w) s.1 * s.2).sum / (samples.length : ℝ)
    have hEstEq : (evalSparseEmpiricalSum w samples).1 / (samples.length : ℝ) = est := by
      rw [hEmpVal]
    have hEmpLe : (evalSparseEmpiricalSum w samples).2 ≤ samples.length * (3 * k + 4) := by
      rw [hEmpCost]
      exact Nat.mul_le_mul_left _ (by omega)
    have hPerWord : (evalSparseEmpiricalSum w samples).2 + samples.length + 9 ≤
        samples.length * (3 * k + 5) + 9 := by
      rw [hEmpCost]
      have hLe : 3 * List.length w + 4 + 1 ≤ 3 * k + 5 := by omega
      calc
        samples.length * (3 * List.length w + 4) + samples.length + 9 =
            samples.length * (3 * List.length w + 4 + 1) + 9 := by ring
        _ ≤ samples.length * (3 * k + 5) + 9 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hLe) _
    have hCostStep : (evalSparseEmpiricalSum w samples).2 +
        (trainSparseWordList k accuracy scale (buildDegreeTable k).1 samples ws).2 + samples.length + 9 ≤
        (ws.length + 1) * (samples.length * (3 * k + 5) + 9) := by
      calc
        _ = ((evalSparseEmpiricalSum w samples).2 + samples.length + 9) +
            (trainSparseWordList k accuracy scale (buildDegreeTable k).1 samples ws).2 := by ring
        _ ≤ (samples.length * (3 * k + 5) + 9) +
            ws.length * (samples.length * (3 * k + 5) + 9) :=
              Nat.add_le_add hPerWord hRestCost
        _ = (ws.length + 1) * (samples.length * (3 * k + 5) + 9) := by ring
    unfold trainSparseWordList
    dsimp only
    rw [dite_eq_left hLen]
    rw [hTable, hEstEq]
    by_cases hCond : 2 * accuracy < ((3 : ℝ) ^ w.length)⁻¹ ∧
        2 * Real.sqrt ((3 : ℝ) ^ w.length) * accuracy * scale < |est|
    · rw [ite_eq_left hCond]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro pair hPair
        rcases List.mem_cons.mp hPair with rfl | hTl
        · exact ⟨hCan, hLen⟩
        · exact hRestProp pair hTl
      · simp only [List.length_cons]
        omega
      · intro f
        simp only [List.map_cons, List.sum_cons, hRestSum f, hWeight]
        congr 1
        unfold thresholdedPauliEstimate
        rw [ite_eq_left hCond]
      · rw [List.length_cons]
        exact hCostStep
    · rw [ite_eq_right hCond]
      refine ⟨hRestProp, by simp only [List.length_cons]; omega, ?_, ?_⟩
      · intro f
        simp only [List.map_cons, List.sum_cons, hRestSum f, hWeight]
        have hZero : thresholdedPauliEstimate w.length accuracy scale est = 0 := by
          unfold thresholdedPauliEstimate
          rw [ite_eq_right hCond]
        rw [hZero, zero_mul, zero_add]
      · rw [List.length_cons]
        omega

/-- End-to-end counted training phase of Algorithm 1 for a single few-body
Hermitian observable given its local decomposition `(terms, sites, A)` and a
list of `(draw, reply)` samples returned by `QPStat_E`.
Under the unit-cost RAM and real arithmetic cost model (`Fin.snoc` table
extensions and lookups charged as `O(1)`), explicitly counts:
1. Input list materialization overhead (`terms.length + 2 * samples.length`,
   covering `terms.toList` and `(List.finRange S).map ...`);
2. Few-body `‖O‖_{Pauli,1}` preprocessing (`countedFewBodyPauliOneNorm`);
3. Direct shift-free sparse low-weight Pauli enumeration (`enumerateSparsePauliWords`);
4. Iterative construction of the degree-constant table (`buildDegreeTable`);
5. Sparse stabilizer feature scanning, per-word `samples.length` traversal,
   empirical averaging, and double-threshold filtering over all enumerated
   low-weight sparse words.
External `QPStat_E` oracle evaluation and random stabilizer-state generation
are treated as black-box oracle boundaries whose internal work is excluded.
Returns the retained compact sparse model and total classical operation count. -/
@[no_expose] noncomputable def runSparsePauliTraining {n : ℕ} {I : Type*}
    (terms : List I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
    (k : ℕ) (accuracy : ℝ)
    (samples : List (StabilizerDraw n × ℝ)) : List (SparsePauliWord n × ℝ) × ℕ :=
  let scaleRes := countedFewBodyPauliOneNorm terms sites A
  let wordsRes := enumerateSparsePauliWords n k
  let tableRes := buildDegreeTable k
  let trained := trainSparseWordList k accuracy scaleRes.1 tableRes.1 samples wordsRes.1
  (trained.1, terms.length + 2 * samples.length + scaleRes.2 + wordsRes.2 + tableRes.2 + trained.2)

/-- Result and separated access/operation counters for predicting `tr(O E(ρ))`
on one target state from a compact sparse model. -/
structure SparsePredictionResult where
  /-- Predicted expectation value `∑_{(w, α) ∈ model} α · readFeature w`. -/
  value : ℝ
  /-- Number of external target-state Pauli feature reads `readFeature w`. -/
  featureReads : ℕ
  /-- Number of sparse `(site, axis)` entries scanned across retained words. -/
  siteReads : ℕ
  /-- Number of real multiplications and additions. -/
  arithOps : ℕ
  /-- Total classical operations (site traversal + arithmetic + feature dispatch). -/
  totalOps : ℕ

/-- Counted prediction phase of Algorithm 1 on a compact sparse model,
separating external target-state Pauli feature reads `readFeature w` from
sparse-word site traversal and real arithmetic. -/
def predictSparsePauli {n : ℕ} :
    List (SparsePauliWord n × ℝ) → (SparsePauliWord n → ℝ) → SparsePredictionResult
  | [], _ => ⟨0, 0, 0, 0, 0⟩
  | (w, coeff) :: rest, readFeature =>
    let tail := predictSparsePauli rest readFeature
    let feat := readFeature w
    ⟨coeff * feat + tail.value,
      tail.featureReads + 1,
      tail.siteReads + w.length + 1,
      tail.arithOps + 2,
      tail.totalOps + w.length + 4⟩

/-- Exact value and operation counts for `predictSparsePauli` on any sparse
model whose words have weight at most `k`. -/
theorem predict_sparse_pauli_spec {n k : ℕ}
    (model : List (SparsePauliWord n × ℝ))
    (hLen : ∀ pair ∈ model, pair.1.length ≤ k)
    (readFeature : SparsePauliWord n → ℝ) :
    let res := predictSparsePauli model readFeature
    res.value = (model.map fun pair => pair.2 * readFeature pair.1).sum ∧
      res.featureReads = model.length ∧
      res.siteReads ≤ (k + 1) * model.length ∧
      res.arithOps = 2 * model.length ∧
      res.totalOps ≤ (k + 4) * model.length := by
  induction model with
  | nil => simp [predictSparsePauli]
  | cons hd rest ih =>
    rcases hd with ⟨w, coeff⟩
    have hw : w.length ≤ k := hLen (w, coeff) List.mem_cons_self
    have hRest : ∀ pair ∈ rest, pair.1.length ≤ k :=
      fun pair hp => hLen pair (List.mem_cons_of_mem (w, coeff) hp)
    obtain ⟨hVal, hReads, hSites, hArith, hTotal⟩ := ih hRest
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [predictSparsePauli, hVal]
    · simp [predictSparsePauli, hReads]
    · simp only [predictSparsePauli, List.length_cons]
      nlinarith
    · simp only [predictSparsePauli, hArith, List.length_cons]
      ring
    · simp only [predictSparsePauli, List.length_cons]
      nlinarith

/-- Approximate target-state feature-read sensitivity (corresponding to p. 13,
lines 780–783 of arXiv:2310.02075v4, where `tr(P ρ)` may be supplied by
classical shadows or `QStat_ρ` queries): if every retained sparse Pauli feature
is read within additive error `η`, the prediction changes by at most `η` times
the `ℓ₁` norm of the retained model coefficients. -/
theorem predict_sparse_pauli_approx_error_le {n : ℕ}
    (model : List (SparsePauliWord n × ℝ))
    (readFeature exactFeature : SparsePauliWord n → ℝ)
    {η : ℝ}
    (hApprox : ∀ pair ∈ model, |readFeature pair.1 - exactFeature pair.1| ≤ η) :
    |(predictSparsePauli model readFeature).value -
        (predictSparsePauli model exactFeature).value| ≤
      η * (model.map fun pair => |pair.2|).sum := by
  induction model with
  | nil => simp [predictSparsePauli]
  | cons hd rest ih =>
    rcases hd with ⟨w, coeff⟩
    have hHd : |readFeature w - exactFeature w| ≤ η := hApprox (w, coeff) List.mem_cons_self
    have hTl := ih (fun pair hp => hApprox pair (List.mem_cons_of_mem (w, coeff) hp))
    simp only [predictSparsePauli, List.map_cons, List.sum_cons, mul_add]
    have hDiff :
        coeff * readFeature w + (predictSparsePauli rest readFeature).value -
            (coeff * exactFeature w + (predictSparsePauli rest exactFeature).value) =
          coeff * (readFeature w - exactFeature w) +
            ((predictSparsePauli rest readFeature).value -
              (predictSparsePauli rest exactFeature).value) := by ring
    rw [hDiff]
    calc
      _ ≤ |coeff * (readFeature w - exactFeature w)| +
            |(predictSparsePauli rest readFeature).value -
              (predictSparsePauli rest exactFeature).value| := abs_add_le _ _
      _ = |coeff| * |readFeature w - exactFeature w| +
            |(predictSparsePauli rest readFeature).value -
              (predictSparsePauli rest exactFeature).value| := by rw [abs_mul]
      _ ≤ |coeff| * η + η * (rest.map fun pair => |pair.2|).sum :=
            add_le_add (mul_le_mul_of_nonneg_left hHd (abs_nonneg _)) hTl
      _ = η * |coeff| + η * (rest.map fun pair => |pair.2|).sum := by ring

private theorem finRange_map_sum {S : ℕ} (f : Fin S → ℝ) :
    ((List.finRange S).map f).sum = ∑ s : Fin S, f s := by
  have hFin : (List.finRange S).toFinset = Finset.univ := by
    ext s
    simp
  rw [← hFin, ← Finset.sum_map_toList]
  exact ((List.toFinset_toList (List.nodup_finRange S)).map f).sum_eq.symm

/-- End-to-end correctness and operation-count specification of
`runSparsePauliTraining` paired with `predictSparsePauli` for one few-body
Hermitian observable:
1. Exact prediction on any target state `ρ` equals `pauliPrediction (learnedPauliCoefficient ...) ρ`.
2. Training operations are explicitly bounded by input-list materialization +
   preprocessing + sparse enumeration + degree-table generation + sparse sample
   accumulation/filtering (including per-word `samples.length` traversal).
3. Each prediction performs at most `|W_k|` external feature reads and at most
   `(k + 4) * (k + 1) * (3 * max n 1)^k` classical operations (Lemma 3's `O(k (3n)^k)`). -/
theorem run_sparse_pauli_training_spec {n κ S : ℕ} {I : Type*} [DecidableEq I]
    (terms : Finset I) (sites : I → Finset (Fin n))
    (A : ∀ i, HermitianMat (Reg (sites i).card) ℂ)
    (hSites : ∀ i ∈ terms, (sites i).card ≤ κ)
    (k : ℕ) (accuracy : ℝ)
    (draw : Fin S → StabilizerDraw n) (reply : Fin S → ℝ) :
    let O := ∑ i ∈ terms, embedFewBody (sites i) (A i)
    let samples := (List.finRange S).map fun s => (draw s, reply s)
    let trained := runSparsePauliTraining terms.toList sites A k accuracy samples
    let L := terms.card * 4 ^ κ
    let Wk := (k + 1) * (3 * max n 1) ^ k
    (∀ pair ∈ trained.1, IsCanonicalSparseWord pair.1 ∧ pair.1.length ≤ k) ∧
      trained.1.length ≤ Wk ∧
      (∀ ρ : MState (Reg n),
        (predictSparsePauli trained.1 (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value =
          pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm O) draw reply) ρ) ∧
      (∀ readFeature : SparsePauliWord n → ℝ,
        (predictSparsePauli trained.1 readFeature).featureReads ≤ Wk ∧
        (predictSparsePauli trained.1 readFeature).totalOps ≤ (k + 4) * Wk) ∧
      trained.2 ≤
        terms.card + 2 * S +
        (terms.card * localTermExpansionCap κ + L * (L + 1) * (κ + 3) + 2 * L) +
        3 * (n + 1) * Wk + (4 * k + 2) + Wk * (S * (3 * k + 5) + 9) := by
  dsimp only
  let O := ∑ i ∈ terms, embedFewBody (sites i) (A i)
  let samples := (List.finRange S).map fun s => (draw s, reply s)
  have hSamplesLen : samples.length = S := by simp [samples]
  obtain ⟨hScaleEq, hScaleOps⟩ := counted_few_body_pauli_one_norm_spec terms sites A hSites
  obtain ⟨hEnumMem, _, _, _, hEnumLen, hEnumOps⟩ := enumerate_sparse_pauli_words_spec n k
  have hTableOps : (buildDegreeTable k).2 = 4 * k + 2 := (build_degree_table_spec k).2
  have hWordsProp : ∀ w ∈ (enumerateSparsePauliWords n k).1,
      IsCanonicalSparseWord w ∧ w.length ≤ k := fun w hw => (hEnumMem w).mp hw
  obtain ⟨hModProp, hModLen, hModSum, hTrainOps⟩ :=
    trainSparseWordList_spec k accuracy (countedFewBodyPauliOneNorm terms.toList sites A).1
      samples (enumerateSparsePauliWords n k).1 hWordsProp
  have hWkLe : (enumerateSparsePauliWords n k).1.length ≤ (k + 1) * (3 * max n 1) ^ k := by
    rw [hEnumLen]
    exact card_low_degree_pauli_le n k
  have hModLenWk : (runSparsePauliTraining terms.toList sites A k accuracy samples).1.length ≤
      (k + 1) * (3 * max n 1) ^ k :=
    hModLen.trans hWkLe
  refine ⟨hModProp, hModLenWk, ?_, ?_, ?_⟩
  · intro ρ
    have hPred := (predict_sparse_pauli_spec
      (runSparsePauliTraining terms.toList sites A k accuracy samples).1
      (fun pair hp => (hModProp pair hp).2)
      (fun w => pauliStateFeature (sparseWordToDense w) ρ)).1
    rw [hPred]
    change ((trainSparseWordList k accuracy (countedFewBodyPauliOneNorm terms.toList sites A).1
      (buildDegreeTable k).1 samples (enumerateSparsePauliWords n k).1).1.map
        fun pair => pair.2 * pauliStateFeature (sparseWordToDense pair.1) ρ).sum = _
    rw [hModSum (fun p => pauliStateFeature p ρ), hScaleEq]
    have hEmpMatch : ∀ p : Fin n → Fin 4,
        (samples.map fun s => stabilizerWordFeature p s.1 * s.2).sum / (samples.length : ℝ) =
          empiricalReply (fun s => stabilizerWordFeature p (draw s)) reply := by
      intro p
      unfold empiricalReply
      rw [hSamplesLen, Fintype.card_fin]
      congr 1
      change (((List.finRange S).map fun s => (draw s, reply s)).map
        fun s => stabilizerWordFeature p s.1 * s.2).sum = _
      rw [List.map_map, Function.comp_def]
      exact finRange_map_sum _
    simp_rw [hEmpMatch]
    rw [sum_enumerate_sparse_pauli_words (f := fun p =>
      thresholdedPauliEstimate (pauliWeight p) accuracy (observablePauliOneNorm O)
        (empiricalReply (fun s => stabilizerWordFeature p (draw s)) reply) *
        pauliStateFeature p ρ)]
    rw [learned_pauli_prediction_eq_low_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have hpw : pauliWeight p ≤ k := (Finset.mem_filter.mp hp).2
    simp [learnedPauliCoefficient, hpw, O]
  · intro readFeature
    obtain ⟨_, hReads, _, _, hTot⟩ := predict_sparse_pauli_spec
      (runSparsePauliTraining terms.toList sites A k accuracy samples).1
      (fun pair hp => (hModProp pair hp).2) readFeature
    exact ⟨hReads ▸ hModLenWk, hTot.trans (Nat.mul_le_mul_left _ hModLenWk)⟩
  · unfold runSparsePauliTraining
    dsimp only
    rw [hTableOps, Finset.length_toList, hSamplesLen]
    have hTrainOps' :
        (trainSparseWordList k accuracy (countedFewBodyPauliOneNorm terms.toList sites A).1
            (buildDegreeTable k).1 samples (enumerateSparsePauliWords n k).1).2 ≤
          ((k + 1) * (3 * max n 1) ^ k) * (S * (3 * k + 5) + 9) := by
      rw [hSamplesLen] at hTrainOps
      exact hTrainOps.trans (Nat.mul_le_mul_right _ hWkLe)
    change terms.card + 2 * S +
      (countedFewBodyPauliOneNorm terms.toList sites A).2 + (enumerateSparsePauliWords n k).2 +
      (4 * k + 2) +
      (trainSparseWordList k accuracy (countedFewBodyPauliOneNorm terms.toList sites A).1
        (buildDegreeTable k).1 samples (enumerateSparsePauliWords n k).1).2 ≤ _
    exact Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add le_rfl hScaleOps) hEnumOps) le_rfl) hTrainOps'

private theorem calibrated_end_to_end_exp_factor (κ c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ε : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 / 2 →
      let k := calibratedPauliDegree ε
      let Wk := (k + 1) * (3 * max n 1) ^ k
      let tMax := c * n + c
      let LMax := tMax * 4 ^ κ
      let preMax := tMax * localTermExpansionCap κ + LMax * (LMax + 1) * (κ + 3) + 2 * LMax
      ((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ) ≤
        Real.exp (C * Real.log (n : ℝ) * Real.log (1 / ε)) ∧
      (((k + 4) * Wk : ℕ) : ℝ) ≤ Real.exp (C * Real.log (n : ℝ) * Real.log (1 / ε)) := by
  let l : ℝ := Real.log 2
  let d : ℝ := Real.log (3 / 2)
  have hl : 0 < l := Real.log_pos (by norm_num)
  have hd : 0 < d := Real.log_pos (by norm_num)
  let K : ℝ := 3 / d + 1 / l
  have hK : 0 < K := by dsimp [K]; positivity
  -- Constant factor capturing all (κ, c)-dependent coefficients cleanly
  let A : ℕ :=
    (2 * c) * localTermExpansionCap κ +
    (2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3) +
    2 * (2 * c * 4 ^ κ) + 2 * c + 40
  have hA : 1 ≤ (A : ℝ) := by
    have : 1 ≤ A := by dsimp [A]; omega
    exact_mod_cast this
  let Cconst : ℝ := Real.log (A : ℝ) / (l * l)
  let Cpow : ℝ := 4 * (2 * K + 2 / l)
  let C : ℝ := Cconst + Cpow + 1
  have hCconst : 0 ≤ Cconst := div_nonneg (Real.log_nonneg hA) (by positivity)
  have hCpow : 0 < Cpow := by dsimp [Cpow]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro n ε hn hε hεUpper k Wk tMax LMax preMax
  let L := Real.log (1 / ε)
  let N := Real.log (n : ℝ)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnPos : 0 < (n : ℝ) := (by norm_num : (0 : ℝ) < 2).trans_le hnR
  have hnLog : l ≤ N := Real.log_le_log (by norm_num) hnR
  have hN : 0 < N := hl.trans_le hnLog
  have hL : l ≤ L := Real.log_le_log (by norm_num) ((le_div_iff₀ hε).2 (by linarith))
  have hL0 : 0 < L := hl.trans_le hL
  have hNL : l * l ≤ N * L := mul_le_mul hnLog hL hl.le hN.le
  have hKBound : (k : ℝ) ≤ K * L := by
    have hLog := (calibrated_pauli_degree_lt_log ε hε (by linarith)).le
    have hNum : (l + 2 * L) / d ≤ (3 * L) / d :=
      div_le_div_of_nonneg_right (by linarith) hd.le
    have hNorm : 1 ≤ L / l := (le_div_iff₀ hl).2 (by simpa using hL)
    calc
      (k : ℝ) ≤ (l + 2 * L) / d + 1 := hLog
      _ ≤ (3 * L) / d + L / l := add_le_add hNum hNorm
      _ = K * L := by dsimp [K]; ring
  have hBase : Real.log (6 * (n : ℝ)) ≤ 4 * N := by
    have h := Real.log_le_log (by positivity : 0 < 6 * (n : ℝ))
      (show 6 * (n : ℝ) ≤ 8 * (n : ℝ) by linarith)
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_mul (show (2 : ℝ) ^ 3 ≠ 0 by norm_num) hnPos.ne',
      Real.log_pow, Nat.cast_ofNat] at h
    change Real.log (6 * (n : ℝ)) ≤ 3 * l + N at h
    linarith
  let r : ℝ := 6 * (n : ℝ)
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  have hr3 : 3 ≤ r := by dsimp [r]; linarith
  have hPowExp : r ^ (2 * k + 2) ≤ Real.exp (Cpow * N * L) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_pow, Real.log_exp]
    have h2 : (2 : ℝ) ≤ (2 / l) * L := by
      have hOne : 1 ≤ L / l := (le_div_iff₀ hl).2 (by simpa using hL)
      calc
        (2 : ℝ) = 2 * 1 := (mul_one _).symm
        _ ≤ 2 * (L / l) := mul_le_mul_of_nonneg_left hOne (by norm_num)
        _ = (2 / l) * L := by ring
    have hExp : (2 * (k : ℝ) + 2) ≤ (2 * K + 2 / l) * L := by
      linarith [mul_le_mul_of_nonneg_left hKBound (by norm_num : (0 : ℝ) ≤ 2)]
    have hCast : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    rw [hCast]
    calc
      (2 * (k : ℝ) + 2) * Real.log r
          ≤ ((2 * K + 2 / l) * L) * (4 * N) :=
            mul_le_mul hExp hBase (Real.log_nonneg hr1) (by positivity)
      _ = Cpow * N * L := by dsimp [Cpow]; ring
  have hAExp : (A : ℝ) ≤ Real.exp (Cconst * N * L) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_exp]
    have h1 : Real.log (A : ℝ) = Cconst * (l * l) := by
      dsimp [Cconst]
      field_simp
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left hNL hCconst
  have hFullExp : (A : ℝ) * r ^ (2 * k + 2) ≤ Real.exp (C * N * L) := by
    calc
      (A : ℝ) * r ^ (2 * k + 2)
          ≤ Real.exp (Cconst * N * L) * Real.exp (Cpow * N * L) :=
            mul_le_mul hAExp hPowExp (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((Cconst + Cpow) * N * L) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (C * N * L) := by
            apply Real.exp_le_exp.mpr
            have hPosNL : 0 < N * L := mul_pos hN hL0
            dsimp [C]
            nlinarith
  -- Bound the polynomial/power terms by A * r^(2k+2)
  have hn1 : 1 ≤ n := by omega
  have hWkPow : (Wk : ℝ) ≤ r ^ k := by
    have hCap := pauli_feature_cap_le_pow n k
    have hCapR : (pauliFeatureCap n k : ℝ) ≤ ((6 * max n 1) ^ k : ℕ) := by exact_mod_cast hCap
    have hEq : Wk = pauliFeatureCap n k := rfl
    rw [hEq]
    simpa [r, max_eq_left hn1] using hCapR
  have hkPow : (k : ℝ) + 1 ≤ r ^ k := by
    have hk2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have hk2R : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hk2
    exact hk2R.trans (pow_le_pow_left₀ (by norm_num) (by linarith) k)
  have hRk1 : 1 ≤ r ^ k := one_le_pow₀ hr1
  have hRn2 : (n : ℝ) ^ 2 ≤ r ^ 2 := by
    have : (n : ℝ) ≤ r := by dsimp [r]; linarith
    exact pow_le_pow_left₀ hnPos.le this 2
  have hR2k : r ^ k * r ^ k = r ^ (2 * k) := by rw [← pow_add, two_mul]
  have hR2k2 : r ^ (2 * k) * r ^ 2 = r ^ (2 * k + 2) := by rw [← pow_add]
  have hPreNat : preMax + tMax ≤ (A - 40) * n ^ 2 := by
    have htLe : tMax ≤ 2 * c * n := by dsimp [tMax]; nlinarith
    have htLe2 : tMax ≤ (2 * c) * n ^ 2 := by
      calc
        tMax ≤ 2 * c * n := htLe
        _ ≤ 2 * c * n * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (2 * c) * n ^ 2 := by ring
    have hLLe : LMax ≤ (2 * c * 4 ^ κ) * n := by
      dsimp [LMax]
      calc
        tMax * 4 ^ κ ≤ (2 * c * n) * 4 ^ κ := Nat.mul_le_mul_right _ htLe
        _ = (2 * c * 4 ^ κ) * n := by ring
    have hL1 : LMax + 1 ≤ (2 * c * 4 ^ κ + 1) * n := by nlinarith
    have hTerm1 : tMax * localTermExpansionCap κ ≤ (2 * c * localTermExpansionCap κ) * n ^ 2 := by
      calc
        tMax * localTermExpansionCap κ ≤ (2 * c * n) * localTermExpansionCap κ :=
          Nat.mul_le_mul_right _ htLe
        _ ≤ (2 * c * n) * localTermExpansionCap κ * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (2 * c * localTermExpansionCap κ) * n ^ 2 := by ring
    have hTerm2 : LMax * (LMax + 1) * (κ + 3) ≤
        ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3)) * n ^ 2 := by
      have hProd : LMax * (LMax + 1) ≤ ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1)) * n ^ 2 := by
        calc
          LMax * (LMax + 1) ≤ ((2 * c * 4 ^ κ) * n) * ((2 * c * 4 ^ κ + 1) * n) :=
            Nat.mul_le_mul hLLe hL1
          _ = ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1)) * n ^ 2 := by ring
      calc
        LMax * (LMax + 1) * (κ + 3)
            ≤ ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1)) * n ^ 2 * (κ + 3) :=
              Nat.mul_le_mul_right _ hProd
        _ = ((2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3)) * n ^ 2 := by ring
    have hTerm3 : 2 * LMax ≤ (2 * (2 * c * 4 ^ κ)) * n ^ 2 := by
      calc
        2 * LMax ≤ 2 * ((2 * c * 4 ^ κ) * n) := Nat.mul_le_mul_left 2 hLLe
        _ ≤ 2 * ((2 * c * 4 ^ κ) * n) * n := Nat.le_mul_of_pos_right _ (by omega)
        _ = (2 * (2 * c * 4 ^ κ)) * n ^ 2 := by ring
    have hASub : A - 40 = (2 * c) * localTermExpansionCap κ +
        (2 * c * 4 ^ κ) * (2 * c * 4 ^ κ + 1) * (κ + 3) + 2 * (2 * c * 4 ^ κ) + 2 * c := by
      dsimp [A]; omega
    rw [hASub]
    dsimp [preMax]
    linarith
  have hPreReal : ((preMax + tMax : ℕ) : ℝ) ≤ ((A - 40 : ℕ) : ℝ) * r ^ (2 * k + 2) := by
    have h1 : ((preMax + tMax : ℕ) : ℝ) ≤ ((A - 40 : ℕ) : ℝ) * (n : ℝ) ^ 2 := by
      exact_mod_cast hPreNat
    have h2 : (n : ℝ) ^ 2 ≤ r ^ (2 * k + 2) := by
      calc
        (n : ℝ) ^ 2 ≤ r ^ 2 := hRn2
        _ = 1 * r ^ 2 := (one_mul _).symm
        _ ≤ r ^ (2 * k) * r ^ 2 := mul_le_mul_of_nonneg_right (one_le_pow₀ hr1) (by positivity)
        _ = r ^ (2 * k + 2) := hR2k2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have hTwoReal : (2 : ℝ) ≤ 2 * r ^ (2 * k + 2) := by
    have h1 : (1 : ℝ) ≤ r ^ (2 * k + 2) := one_le_pow₀ hr1
    linarith
  have hEnumReal : (3 * (n + 1) * Wk : ℝ) ≤ 6 * r ^ (2 * k + 2) := by
    have hnPlus : (n : ℝ) + 1 ≤ r := by dsimp [r]; linarith
    have h1 : (n : ℝ) + 1 ≤ r ^ 2 := by
      calc
        (n : ℝ) + 1 ≤ r := hnPlus
        _ = r * 1 := (mul_one _).symm
        _ ≤ r * r := mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = r ^ 2 := (sq r).symm
    have h2 : (Wk : ℝ) ≤ r ^ (2 * k) :=
      hWkPow.trans (pow_le_pow_right₀ hr1 (by omega))
    calc
      (3 * ((n : ℝ) + 1) * (Wk : ℝ)) ≤ 3 * r ^ 2 * r ^ (2 * k) := by
        have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
        linarith
      _ = 3 * r ^ (2 * k + 2) := by rw [mul_assoc, mul_comm (r ^ 2), hR2k2]
      _ ≤ 6 * r ^ (2 * k + 2) := by nlinarith [pow_pos (show 0 < r by linarith) (2 * k + 2)]
  have hTableReal : (4 * (k : ℝ) + 2) ≤ 4 * r ^ (2 * k + 2) := by
    have h1 : 4 * (k : ℝ) + 2 ≤ 4 * ((k : ℝ) + 1) := by linarith
    have h2 : (k : ℝ) + 1 ≤ r ^ (2 * k + 2) :=
      hkPow.trans (pow_le_pow_right₀ hr1 (by omega))
    linarith
  have hLoopReal : (Wk : ℝ) * (3 * (k : ℝ) + 14) ≤ 14 * r ^ (2 * k + 2) := by
    have h1 : 3 * (k : ℝ) + 14 ≤ 14 * ((k : ℝ) + 1) := by linarith
    have h2 : (Wk : ℝ) * (3 * (k : ℝ) + 14) ≤ r ^ k * (14 * r ^ k) :=
      mul_le_mul hWkPow (h1.trans (mul_le_mul_of_nonneg_left hkPow (by norm_num)))
        (by positivity) (by positivity)
    have h3 : r ^ k * (14 * r ^ k) = 14 * r ^ (2 * k) := by rw [← hR2k]; ring
    have h4 : r ^ (2 * k) ≤ r ^ (2 * k + 2) := pow_le_pow_right₀ hr1 (by omega)
    linarith
  have hPredReal : ((k : ℝ) + 4) * (Wk : ℝ) ≤ 4 * r ^ (2 * k + 2) := by
    have h1 : (k : ℝ) + 4 ≤ 4 * ((k : ℝ) + 1) := by linarith
    have h2 : ((k : ℝ) + 4) * (Wk : ℝ) ≤ (4 * r ^ k) * r ^ k :=
      mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hkPow (by norm_num))) hWkPow
        (Nat.cast_nonneg _) (by positivity)
    have h3 : (4 * r ^ k) * r ^ k = 4 * r ^ (2 * k) := by rw [mul_assoc, hR2k]
    have h4 : r ^ (2 * k) ≤ r ^ (2 * k + 2) := pow_le_pow_right₀ hr1 (by omega)
    linarith
  have hASplit : ((A - 40 : ℕ) : ℝ) + 40 = (A : ℝ) := by
    have h40 : 40 ≤ A := by dsimp [A]; omega
    exact_mod_cast Nat.sub_add_cancel h40
  have hRPos : 0 ≤ r ^ (2 * k + 2) := by positivity
  refine ⟨?_, ?_⟩
  · have hSum :
        ((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ) ≤
          (A : ℝ) * r ^ (2 * k + 2) := by
      have hCast :
          ((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ) =
            ((preMax + tMax : ℕ) : ℝ) + 2 + (3 * ((n : ℝ) + 1) * (Wk : ℝ)) + (4 * (k : ℝ) + 2) +
              ((Wk : ℝ) * (3 * (k : ℝ) + 14)) := by push_cast; ring
      rw [hCast]
      have hEnum' : 3 * ((n : ℝ) + 1) * (Wk : ℝ) ≤ 6 * r ^ (2 * k + 2) := by
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hEnumReal
      have hAdd :
          ((preMax + tMax : ℕ) : ℝ) + 2 + 3 * ((n : ℝ) + 1) * (Wk : ℝ) + (4 * (k : ℝ) + 2) +
              (Wk : ℝ) * (3 * (k : ℝ) + 14) ≤
            ((A - 40 : ℕ) : ℝ) * r ^ (2 * k + 2) + 2 * r ^ (2 * k + 2) + 6 * r ^ (2 * k + 2) +
              4 * r ^ (2 * k + 2) + 14 * r ^ (2 * k + 2) :=
        add_le_add (add_le_add (add_le_add (add_le_add hPreReal hTwoReal) hEnum') hTableReal) hLoopReal
      have hCoeff : ((A - 40 : ℕ) : ℝ) + 2 + 6 + 4 + 14 ≤ (A : ℝ) := by linarith only [hASplit]
      calc
        _ ≤ (((A - 40 : ℕ) : ℝ) + 2 + 6 + 4 + 14) * r ^ (2 * k + 2) := by
              linarith only [hAdd]
        _ ≤ (A : ℝ) * r ^ (2 * k + 2) := mul_le_mul_of_nonneg_right hCoeff hRPos
    exact hSum.trans hFullExp
  · have hPredLe : (((k + 4) * Wk : ℕ) : ℝ) ≤ (A : ℝ) * r ^ (2 * k + 2) := by
      have hA4 : (4 : ℝ) ≤ (A : ℝ) := by
        have : 4 ≤ A := by dsimp [A]; omega
        exact_mod_cast this
      have hCast : (((k + 4) * Wk : ℕ) : ℝ) = ((k : ℝ) + 4) * (Wk : ℝ) := by push_cast; ring
      rw [hCast]
      exact hPredReal.trans (mul_le_mul_of_nonneg_right hA4 hRPos)
    exact hPredLe.trans hFullExp

/-- Unified end-to-end Theorem 1 & Lemma 3 theorem for Algorithm 1 on sums of
few-body Hermitian observables with bounded locality `κ` and bounded qubit
degree `c` (allowing at most `c` empty-support constant terms per observable,
and enforcing `S ≥ 1` samples per observable):
a single uniform constant `C(κ, c) > 0` simultaneously bounds
1. Eq. (30) average-case squared prediction error of the actual end-to-end
   sparse pipeline `predictSparsePauli (runSparsePauliTraining ...).1` when
   supplied with exact target-state Pauli features `tr(P ρ)` (for approximate
   target-state features with additive error `η`, an additional error of at most
   `η · ∑|coeff|` applies by `predict_sparse_pauli_approx_error_le`);
2. Eq. (31) total `QPStat_E` query count `N = M * S`;
3. Eq. (31) inverse squared query tolerance `1 / τ²`;
4. Total end-to-end classical training operations across all `M` observables
   under the unit-cost RAM / real arithmetic model (including input-list
   materialization, few-body `‖O_j‖_{Pauli,1}` local coefficient expansion,
   canonical sparse grouping, direct sparse enumeration, degree-table
   generation, sparse stabilizer feature evaluation, per-word `samples.length`
   traversal, and double-threshold filtering) by `N · R`;
5. Per-prediction external target-state feature reads (`≤ R`) and classical
   prediction operations (explicitly bounded both by Lemma 3's
   `(k + 4)(k + 1)(3n)^k` and by `R`), where `R = exp(C · log n · log(1 / ε))`.
Internal work of the `QPStat_E` oracle, random stabilizer-state generation, and
the external target-state feature provider (`readFeature`) are treated as
black-box boundaries and excluded from the classical operation counter. -/
theorem calibrated_few_body_end_to_end_theorem1 (κ c : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
        [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]
        [MeasurableSpace (MState (Reg n))]
        (ν : Measure (MState (Reg n))) [IsProbabilityMeasure ν]
        (_hPauli : ∀ site axis,
          MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
        (_hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
        (_hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
        (E : CPTPMap (Reg n) (Reg n)) (O : J → HermitianMat (Reg n) ℂ)
        (hO : ∀ j, ‖(O j).mat‖ ≤ 1)
        {I : J → Type*} [∀ j, DecidableEq (I j)]
        (terms : ∀ j, Finset (I j))
        (sites : ∀ j, I j → Finset (Fin n))
        (localObs : ∀ j i, HermitianMat (Reg (sites j i).card) ℂ)
        (_hSites : ∀ j i, i ∈ terms j → (sites j i).card ≤ κ)
        (_hDeg : ∀ j (q : Fin n), ((terms j).filter fun i => q ∈ sites j i).card ≤ c)
        (_hEmpty : ∀ j, ((terms j).filter fun i => sites j i = ∅).card ≤ c)
        (_hExpansion : ∀ j, O j = ∑ i ∈ terms j, embedFewBody (sites j i) (localObs j i))
        (ε δ : ℝ) (_hn : 2 ≤ n) (_hε : 0 < ε) (_hεUpper : ε ≤ 1 / 2)
        (_hδ : 0 < δ) (_hδ1 : δ ≤ 1),
        let k := calibratedPauliDegree ε
        let accuracy := calibratedPauliAccuracy n k (pauliFeatureCap n κ) ε
        let τ := accuracy / 2
        let S := stabilizerQuerySamples n k (Fintype.card J) accuracy δ
        let N := Fintype.card J * S
        let R := Real.exp (C * Real.log (n : ℝ) * Real.log (1 / ε))
        let μ := Measure.pi (fun _ : J => Measure.pi (fun _ : Fin S => stabilizerDrawLaw n))
        ∀ reply : J → (Fin S → StabilizerDraw n) → Fin S → ℝ,
          (∀ (hτ : 0 ≤ τ) j draw s,
            (stabilizerProcessQuery (O j) (hO j) τ hτ (draw s)).accepts E (reply j draw s)) →
          let trained := fun j (draw : J → Fin S → StabilizerDraw n) =>
            runSparsePauliTraining (terms j).toList (sites j) (localObs j) k accuracy
              ((List.finRange S).map fun s => (draw j s, reply j (draw j) s))
          μ.real {draw | ∃ j, ε ^ 2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
            (predictSparsePauli (trained j draw).1
              (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 ∂ν} ≤ δ ∧
          N ≤ Fintype.card J * max 1 ⌈256 * Real.log (2 * (n : ℝ) * Fintype.card J / δ) * R⌉₊ ∧
          1 / τ ^ 2 ≤ 128 * R ∧
          (∀ draw, (∑ j : J, (trained j draw).2 : ℝ) ≤ (N : ℝ) * R) ∧
          (∀ draw j (readFeature : SparsePauliWord n → ℝ),
            ((predictSparsePauli (trained j draw).1 readFeature).featureReads : ℝ) ≤ R ∧
            (predictSparsePauli (trained j draw).1 readFeature).totalOps ≤
              (k + 4) * ((k + 1) * (3 * n) ^ k) ∧
            ((predictSparsePauli (trained j draw).1 readFeature).totalOps : ℝ) ≤ R) := by
  obtain ⟨C₀, hC₀, hRates⟩ := calibrated_local_uniform_resource_rates κ
  obtain ⟨C₁, hC₁, hEndExp⟩ := calibrated_end_to_end_exp_factor κ c
  let C := max C₀ C₁
  have hC : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n J _ _ _ _ _ ν _ hPauli hCycle hMeas E O hO I _ terms sites localObs
    hSites hDeg hEmpty hExpansion ε δ hn hε hεUpper hδ hδ1
    k accuracy τ S N R μ reply hReply trained
  have hM : 0 < Fintype.card J := Fintype.card_pos
  have hn1 : 1 ≤ n := by omega
  have hNLog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hLLog : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((le_div_iff₀ hε).2 (by linarith))
  have hR0Le : Real.exp (C₀ * Real.log (n : ℝ) * Real.log (1 / ε)) ≤ R := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) hNLog) hLLog
  have hR1Le : Real.exp (C₁ * Real.log (n : ℝ) * Real.log (1 / ε)) ≤ R := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) hNLog) hLLog
  obtain ⟨hQ, hTol, _⟩ := hRates n (Fintype.card J) ε δ hn hM hε hεUpper hδ hδ1
  obtain ⟨hOpsExp, hPredExp⟩ := hEndExp n ε hn hε hεUpper
  have hConf : 0 ≤ Real.log (2 * (n : ℝ) * Fintype.card J / δ) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ hδ).2
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hMR : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast (show 1 ≤ Fintype.card J by omega)
    have hProd : 1 ≤ (n : ℝ) * Fintype.card J :=
      one_le_mul_of_one_le_of_one_le (by linarith) hMR
    nlinarith
  have hSPos : 1 ≤ S := le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. End-to-end Eq. (30) prediction accuracy
    have hBatch := calibrated_few_body_pauli_batch_prediction ν hPauli hCycle hMeas E O hO
      terms sites localObs hSites hExpansion ε δ hε hδ reply hReply
    have hEqSet :
        {draw : J → Fin S → StabilizerDraw n | ∃ j, ε ^ 2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
          (predictSparsePauli (trained j draw).1
            (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 ∂ν} =
        {draw : J → Fin S → StabilizerDraw n | ∃ j, ε ^ 2 < ∫ ρ, (inner ℝ (O j) (E ρ).M -
          pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
            (draw j) (reply j (draw j))) ρ) ^ 2 ∂ν} := by
      ext draw
      simp only [Set.mem_ofPred_eq]
      apply exists_congr
      intro j
      have hSpec := (run_sparse_pauli_training_spec (terms j) (sites j) (localObs j)
        (hSites j) k accuracy (draw j) (reply j (draw j))).2.2.1
      have hFun : (fun ρ => (inner ℝ (O j) (E ρ).M -
          (predictSparsePauli (trained j draw).1
            (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2) =
          (fun ρ => (inner ℝ (O j) (E ρ).M -
            pauliPrediction (learnedPauliCoefficient k accuracy (observablePauliOneNorm (O j))
              (draw j) (reply j (draw j))) ρ) ^ 2) := by
        funext ρ
        have hVal := hSpec ρ
        rw [← hExpansion j] at hVal
        change (inner ℝ (O j) (E ρ).M -
          (predictSparsePauli (trained j draw).1
            (fun w => pauliStateFeature (sparseWordToDense w) ρ)).value) ^ 2 = _
        rw [hVal]
      rw [hFun]
    rw [hEqSet]
    exact hBatch
  · -- 2. Eq. (31) query count
    refine hQ.trans ?_
    apply Nat.mul_le_mul_left
    apply max_le_max le_rfl
    apply Nat.ceil_le_ceil
    exact mul_le_mul_of_nonneg_left hR0Le (by positivity)
  · -- 3. Eq. (31) inverse squared tolerance
    exact hTol.trans (mul_le_mul_of_nonneg_left hR0Le (by norm_num))
  · -- 4. Total end-to-end classical training operations <= N * R
    intro draw
    have hEach : ∀ j : J, ((trained j draw).2 : ℝ) ≤ (S : ℝ) * R := by
      intro j
      have hTermsLe : (terms j).card ≤ c * n + c :=
        (few_body_term_count_le_of_qubit_degree (terms j) (sites j) (hDeg j)).trans
          (Nat.add_le_add_left (hEmpty j) _)
      have hTrainSpec := (run_sparse_pauli_training_spec (terms j) (sites j) (localObs j)
        (hSites j) k accuracy (draw j) (reply j (draw j))).2.2.2.2
      let Wk := (k + 1) * (3 * max n 1) ^ k
      let tMax := c * n + c
      let LMax := tMax * 4 ^ κ
      let preMax := tMax * localTermExpansionCap κ + LMax * (LMax + 1) * (κ + 3) + 2 * LMax
      have hLMono : (terms j).card * 4 ^ κ ≤ LMax := Nat.mul_le_mul_right _ hTermsLe
      have hPreMono :
          (terms j).card * localTermExpansionCap κ +
              (terms j).card * 4 ^ κ * ((terms j).card * 4 ^ κ + 1) * (κ + 3) +
              2 * ((terms j).card * 4 ^ κ) ≤ preMax := by
        have h1 : (terms j).card * localTermExpansionCap κ ≤ tMax * localTermExpansionCap κ :=
          Nat.mul_le_mul_right (localTermExpansionCap κ) hTermsLe
        have h2 : (terms j).card * 4 ^ κ * ((terms j).card * 4 ^ κ + 1) * (κ + 3) ≤
            LMax * (LMax + 1) * (κ + 3) :=
          Nat.mul_le_mul_right (κ + 3)
            (Nat.mul_le_mul hLMono (Nat.add_le_add_right hLMono 1))
        have h3 : 2 * ((terms j).card * 4 ^ κ) ≤ 2 * LMax :=
          Nat.mul_le_mul_left 2 hLMono
        exact Nat.add_le_add (Nat.add_le_add h1 h2) h3
      have hOpsNat : (trained j draw).2 ≤
          S * (tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14)) := by
        have h1 : (trained j draw).2 ≤
            tMax + 2 * S + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (S * (3 * k + 5) + 9) := by
          exact hTrainSpec.trans
            (Nat.add_le_add_right
              (Nat.add_le_add_right
                (Nat.add_le_add_right
                  (Nat.add_le_add (Nat.add_le_add_right hTermsLe _) hPreMono) _) _) _)
        have hWkS : Wk * (S * (3 * k + 5) + 9) ≤ S * (Wk * (3 * k + 14)) := by
          have h9 : 9 ≤ S * 9 := by nlinarith
          calc
            Wk * (S * (3 * k + 5) + 9) ≤ Wk * (S * (3 * k + 5) + S * 9) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_left h9 _)
            _ = S * (Wk * (3 * k + 14)) := by ring
        have hRest : tMax + preMax + 3 * (n + 1) * Wk + (4 * k + 2) ≤
            S * (tMax + preMax + 3 * (n + 1) * Wk + (4 * k + 2)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        calc
          (trained j draw).2
              ≤ tMax + 2 * S + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (S * (3 * k + 5) + 9) := h1
          _ = (tMax + preMax + 3 * (n + 1) * Wk + (4 * k + 2)) + S * 2 + Wk * (S * (3 * k + 5) + 9) := by ring
          _ ≤ S * (tMax + preMax + 3 * (n + 1) * Wk + (4 * k + 2)) + S * 2 + S * (Wk * (3 * k + 14)) :=
                Nat.add_le_add (Nat.add_le_add_right hRest _) hWkS
          _ = S * (tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14)) := by ring
      have hOpsReal : ((trained j draw).2 : ℝ) ≤
          (S : ℝ) * (((tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14) : ℕ) : ℝ)) := by
        have hCast : ((trained j draw).2 : ℝ) ≤
            ((S * (tMax + 2 + preMax + 3 * (n + 1) * Wk + (4 * k + 2) + Wk * (3 * k + 14)) : ℕ) : ℝ) := by
          exact_mod_cast hOpsNat
        simpa only [Nat.cast_mul] using hCast
      exact hOpsReal.trans (mul_le_mul_of_nonneg_left (hOpsExp.trans hR1Le) (Nat.cast_nonneg _))
    calc
      (∑ j : J, ((trained j draw).2 : ℝ))
          ≤ ∑ _j : J, (S : ℝ) * R := Finset.sum_le_sum fun j _ => hEach j
      _ = (Fintype.card J : ℝ) * ((S : ℝ) * R) := by simp
      _ = (N : ℝ) * R := by dsimp [N]; push_cast; ring
  · -- 5. Per-prediction feature reads & Lemma 3 O(k (3n)^k) + R bounds
    intro draw j readFeature
    obtain ⟨hReads, hTot⟩ := (run_sparse_pauli_training_spec (terms j) (sites j) (localObs j)
      (hSites j) k accuracy (draw j) (reply j (draw j))).2.2.2.1 readFeature
    have hTotN : (predictSparsePauli (trained j draw).1 readFeature).totalOps ≤
        (k + 4) * ((k + 1) * (3 * n) ^ k) := by
      simpa [max_eq_left hn1] using hTot
    have hReadsLeTot : (predictSparsePauli (trained j draw).1 readFeature).featureReads ≤
        (k + 4) * ((k + 1) * (3 * max n 1) ^ k) :=
      hReads.trans (Nat.le_mul_of_pos_left _ (by omega))
    have hTotReal : ((predictSparsePauli (trained j draw).1 readFeature).totalOps : ℝ) ≤ R := by
      have hCast : ((predictSparsePauli (trained j draw).1 readFeature).totalOps : ℝ) ≤
          (((k + 4) * ((k + 1) * (3 * max n 1) ^ k) : ℕ) : ℝ) := by exact_mod_cast hTot
      exact hCast.trans (hPredExp.trans hR1Le)
    have hReadsReal : ((predictSparsePauli (trained j draw).1 readFeature).featureReads : ℝ) ≤ R := by
      have hCast : ((predictSparsePauli (trained j draw).1 readFeature).featureReads : ℝ) ≤
          (((k + 4) * ((k + 1) * (3 * max n 1) ^ k) : ℕ) : ℝ) := by exact_mod_cast hReadsLeTot
      exact hCast.trans (hPredExp.trans hR1Le)
    exact ⟨hReadsReal, hTotN, hTotReal⟩

end QatlibQuantumMachineLearning.Papers.ProcessShadow23
