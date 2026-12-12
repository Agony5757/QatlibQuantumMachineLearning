module

import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.BellCircuit
import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.HardnessAndUnitarity
import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.JuntaAndShallow
import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.LocalTest
import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.OracleAndTomography
import QatlibQuantumMachineLearning.Papers.UnitaryQSQ23.SignedReconstruction

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
open Qatlib.Foundations.PureStateMath (Reg)
open Qatlib.Concepts.PauliClifford.PauliBasis (pauliCoefficient pauliWord)
open QatlibQuantumMachineLearning.Papers.ExpLearnHuang21 (identityPauliLabel)
open QatlibQuantumMachineLearning.Papers.UnitaryQSQ23

/-- Querying the entire Pauli basis at zero tolerance forces the answer one. -/
example {n : ℕ} (U : Matrix.unitaryGroup (Reg n) ℂ) (x : ℝ)
    (h : accepts (choiState U) (pauliTest Finset.univ) 0 x) : x = 1 := by
  have hx := (one_query_iff U _ _ _ le_rfl).mp h
  rw [pauli_mass_one, abs_nonpos_iff] at hx
  exact sub_eq_zero.mp hx

/-- The one-site complement returns an influence estimate without an extra query. -/
example (U : Matrix.unitaryGroup (Reg 2) ℂ) (x : ℝ)
    (h : accepts (choiState U) (pauliTest (Finset.univ.filter fun p => p 0 = 0)) (1 / 16) x) :
    |1 - x - ∑ p ∈ Finset.univ.filter (fun p => p 0 ≠ 0), ‖pauliCoefficient U.val p‖ ^ 2| ≤
      1 / 16 :=
  influence_query U 0 _ _ (by norm_num) h

/-- Threshold one half gives at most 64 queries per site and no output
whose magnitude is below one quarter. -/
example {n : ℕ} (U : Matrix.unitaryGroup (Reg n) ℂ) (a : List (Fin 4) → ℝ)
    (ha : ValidReplies U (1 / 2) a) :
    ((search a (1 / 2) n).2 : ℝ) ≤ 64 * n ∧
      ∀ p, List.ofFn p ∈ (search a (1 / 2) n).1 → 1 / 4 ≤ ‖pauliCoefficient U.val p‖ := by
  obtain ⟨hcount, _, hsound⟩ := goldreich_levin_qsq ha (by norm_num) (by norm_num)
  refine ⟨hcount.trans_eq (by ring), fun p hp => ?_⟩
  exact le_trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2 / 2) (hsound p hp)

/-! Depth-2 Bell circuit (Remark 3.1, Eq. (13)) and Section 3 oracle relations,
unitarity bounds, and QSQ tomography. -/

/-- The prefix Bell circuit uses exactly `2 * s.length` elementary gates. -/
example (s : List (Fin 4)) : prefixBellGateCount s.length = 2 * s.length := rfl

/-- A nontrivial prefix circuit has parallel depth 2 and the empty one depth 0. -/
example (s : List (Fin 4)) (hs : 0 < s.length) :
    prefixBellDepth s.length = 2 ∧ prefixBellDepth 0 = 0 := by
  simp [prefixBellDepth, Nat.pos_iff_ne_zero.mp hs]

/-- Conjugating the empty-prefix observable by the depth-0 circuit returns it. -/
example (n : ℕ) :
    prefixBellCircuit (n := n) 0 * pauliTest (cylinder n []) * (prefixBellCircuit 0)ᴴ =
      prefixCompProj [] :=
  prefixBellCircuit_conj_pauliTest (n := n) [] (by simp)

/-- The Choi preparation circuit is unitary. -/
example (n : ℕ) : choiPrepCircuit (n := n) (⟨1, by simp⟩ : Matrix.unitaryGroup (Reg n) ℂ) ∈
    Matrix.unitaryGroup (Reg n × Reg n) ℂ :=
  (choiPrepCircuit_spec _).1

/-- Lemma 3.1 (56): the corrected bit-flip observable simulates `QStat_f` exactly
with no larger norm. -/
example (A : Matrix (Reg 3 × Bool) (Reg 3 × Bool) ℂ) (hA : A.IsHermitian)
    (f : Reg 3 → Bool) :
    (bitFlipSimObs A * (choiStateGeneral (bitFlipOracle f)).M.mat).trace =
      (A * (exampleState f).M.mat).trace :=
  (lemma31_part1_bitFlip_simulates A hA).2.2 f

/-- The paper's witness formula `I_n ⊗ |0⟩⟨0| ⊗ A` for `A = I` yields `1 / 2`, refuting
the printed normalization. -/
example (f : Reg 2 → Bool) :
    let paperWitness : Matrix ((Reg 2 × Bool) × (Reg 2 × Bool))
        ((Reg 2 × Bool) × (Reg 2 × Bool)) ℂ :=
      Matrix.of fun p q =>
        if p.1.1 = q.1.1 ∧ p.1.2 = false ∧ q.1.2 = false ∧ p.2 = q.2 then 1 else 0
    (paperWitness * (choiStateGeneral (bitFlipOracle f)).M.mat).trace.re = 1 / 2 :=
  (lemma31_part1_paper_witness_fails 2 f).1

/-- Corrected phase-oracle simulation: `phaseSimObs B` is a contraction reproducing
half the Choi expectation of any Hermitian `B`. -/
example (B : Matrix (Reg 2 × Reg 2) (Reg 2 × Reg 2) ℂ) (hB : B.IsHermitian)
    (f : Reg 2 → Bool) :
    (phaseSimObs B * (exampleState f).M.mat).trace =
      (1 / 2 : ℂ) * (B * (choiState (phaseOracle f)).M.mat).trace :=
  (lemma31_part2_corrected_half B hB).2.2 f

/-- Erratum `e001`: for `n ≥ 1` no `f`-independent contraction simulates
`QStat_{V_f}` exactly. -/
example : ¬ ∀ (n : ℕ), 0 < n → ∀ B : Matrix (Reg n × Reg n) (Reg n × Reg n) ℂ,
    B.IsHermitian → ‖B‖ ≤ 1 → ∃ B' : Matrix (Reg n × Bool) (Reg n × Bool) ℂ,
      B'.IsHermitian ∧ ‖B'‖ ≤ 1 ∧ ∀ f : Reg n → Bool,
        (B' * (exampleState f).M.mat).trace.re =
          (B * (choiState (phaseOracle f)).M.mat).trace.re := by
  intro h
  obtain ⟨B, hBH, hBN, hno⟩ := lemma31_part2_counterexample 1 (by decide)
  obtain ⟨B', hB'H, hB'N, hEq⟩ := h 1 (by decide) B hBH hBN
  exact hno ⟨B', hB'H, hB'N, hEq⟩

/-- Tolerance `τ / 2` on `QStat_f` yields tolerance `τ` on `QStat_{V_f}`. -/
example (B : Matrix (Reg 2 × Reg 2) (Reg 2 × Reg 2) ℂ) (hB : B.IsHermitian)
    (hBnorm : ‖B‖ ≤ 1) (f : Reg 2 → Bool) (τ reply : ℝ)
    (hsim : acceptsState (exampleState f) (phaseSimObs B) (τ / 2) reply) :
    accepts (choiState (phaseOracle f)) B τ (2 * reply) :=
  lemma31_part2_qstat_sim B hB hBnorm f τ reply hsim

/-- Eq. (71): swap-trace of a channel equals `4^n Tr[J(N)²]`. -/
example (N : CPTPMap (Reg 2) (Reg 2)) :
    (∑ i : Reg 2, ∑ j : Reg 2,
      (N.map (Matrix.single i j 1) * N.map (Matrix.single j i 1)).trace).re =
      (4 : ℝ) ^ 2 * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re :=
  swap_channel_trace_eq_choi_purity N

/-- Lemma 3.2 (64): unitarity is sandwiched by normalized Choi purity. -/
example (N : CPTPMap (Reg 3) (Reg 3)) :
    ((4 : ℝ) ^ 3 / ((4 : ℝ) ^ 3 - 1)) * ((channelChoi N).M.mat * (channelChoi N).M.mat).trace.re -
        1 / ((4 : ℝ) ^ 3 - 1) ≤ channelUnitarity N :=
  (lemma32_unitarity_choi_purity_bounds (by norm_num) N).1

/-- Dominant-eigenstate trace distance and purity bound (Eqs. (73)–(75)). -/
example (ρ : MState (Reg 2)) :
    traceDist ρ.M.mat (dominantEigenstate ρ).M.mat =
      1 - ρ.M.H.eigenvalues (dominantEigenIndex ρ) :=
  (dominant_eigenstate_traceDist ρ).1

/-- Proposition 3.1 for effect observables: tolerance inflates by
`1 - ((4^n - 1) / 4^n) u(N)`. -/
example (N : CPTPMap (Reg 2) (Reg 2))
    (M : Matrix (Reg 2 × Reg 2) (Reg 2 × Reg 2) ℂ) (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (τ reply : ℝ) (hacc : accepts (channelChoi N) M τ reply) :
    accepts (dominantEigenstate (channelChoi N)) M
      (τ + (1 - (((4 : ℝ) ^ 2 - 1) / (4 : ℝ) ^ 2) * channelUnitarity N)) reply :=
  proposition31_effect_robustness (by norm_num) N M hM0 hM1 τ reply hacc

/-- Proposition 3.1 for general contractions: tolerance inflates by twice that gap. -/
example (N : CPTPMap (Reg 2) (Reg 2))
    (M : Matrix (Reg 2 × Reg 2) (Reg 2 × Reg 2) ℂ)
    (τ reply : ℝ) (hacc : accepts (channelChoi N) M τ reply) :
    accepts (dominantEigenstate (channelChoi N)) M
      (τ + 2 * (1 - (((4 : ℝ) ^ 2 - 1) / (4 : ℝ) ^ 2) * channelUnitarity N)) reply :=
  proposition31_contraction_robustness (by norm_num) N M τ reply hacc

/-- Lemma 2.1: for a pure state, squared trace distance is at most squared
Hilbert–Schmidt distance. -/
example (ψ : Reg 2 → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (σ : MState (Reg 2)) :
    traceDist (pureStateOfVec ψ hψ).M.mat σ.M.mat ^ 2 ≤
      hsDistSq (pureStateOfVec ψ hψ).M.mat σ.M.mat :=
  pure_traceDist_sq_le_hs_sq ψ hψ σ

/-- Lemma A.2: the dominant eigenstate is the trace-distance closest pure state. -/
example (σ : MState (Reg 2)) (ψ : Reg 2 → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) :
    traceDist (dominantEigenstate σ).M.mat σ.M.mat ≤
      traceDist (pureStateOfVec ψ hψ).M.mat σ.M.mat :=
  dominant_eigenstate_closest_pure σ ψ hψ

/-- Lemma 3.4 (82): `4^n - 1` Pauli QSQ queries give a density matrix within
Hilbert–Schmidt squared error `ε`. -/
example (ρ : MState (Reg 2)) (x : (Fin 2 → Fin 4) → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hacc : ∀ p : Fin 2 → Fin 4, p ≠ identityPauliLabel 2 →
      acceptsState ρ (pauliWord p) τ (x p)) :
    ∃ ρhat : MState (Reg 2), hsDistSq ρ.M.mat ρhat.M.mat ≤ 16 * τ ^ 2 :=
  state_tomography_qsq ρ x (16 * τ ^ 2) τ (by positivity) hτ (by nlinarith) hacc

/-- Lemma 3.4 (83): for a pure state the dominant eigenstate gives a pure output with
squared trace distance at most `ε`. -/
example (ψ : Reg 2 → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1) (x : (Fin 2 → Fin 4) → ℝ) (τ : ℝ)
    (hτ : 0 ≤ τ)
    (hacc : ∀ p : Fin 2 → Fin 4, p ≠ identityPauliLabel 2 →
      acceptsState (pureStateOfVec ψ hψ) (pauliWord p) τ (x p)) :
    ∃ ψhat : MState (Reg 2),
      (∃ v : Reg 2 → ℂ, ∃ hv : ∑ i, ‖v i‖ ^ 2 = 1, ψhat = pureStateOfVec v hv) ∧
      traceDist (pureStateOfVec ψ hψ).M.mat ψhat.M.mat ^ 2 ≤ 64 * τ ^ 2 :=
  pure_state_tomography_qsq ψ hψ x (64 * τ ^ 2) τ (by positivity) hτ (by nlinarith) hacc

open Qatlib.Concepts.PauliClifford.PauliBasis in
/-- Lemma 3.4 (87): Hilbert–Schmidt error of the Pauli estimate is at most `2^n τ²`. -/
example (ρ : MState (Reg 2)) (x : (Fin 2 → Fin 4) → ℝ) (τ : ℝ) (hτ : 0 ≤ τ)
    (hacc : ∀ p : Fin 2 → Fin 4, p ≠ identityPauliLabel 2 →
      acceptsState ρ (pauliWord p) τ (x p)) :
    hsDistSq ρ.M.mat (pauliTomographyMatrix x) ≤ 4 * τ ^ 2 := by
  have := pauliTomographyMatrix_hsDistSq_le ρ x τ hτ hacc
  norm_num at this ⊢
  exact this

/-! Section 4 signed Pauli reconstruction, Erratum `e002`, sparse/low-degree/low-influence
learning (`SignedReconstruction`), Section 5–6 juntas and constant-depth circuits
(`JuntaAndShallow`), and Section 7 QSQ lower bounds & unitarity testing (`HardnessAndUnitarity`). -/

/-- Lemma 4.2: signed Pauli reconstruction of a quantum Boolean function up to global sign. -/
example (A : Matrix (Reg 2) (Reg 2) ℂ) (hA : IsQuantumBoolean A)
    (L : Finset (Fin 2 → Fin 4)) (pStar : Fin 2 → Fin 4) (hpStar : pStar ∈ L)
    (τ : ℝ) (hτ : 0 < τ) (hheavy : ∀ p ∈ L, τ / 2 < |realPauliCoeff A p|)
    (magSq diff : (Fin 2 → Fin 4) → ℝ)
    (hmag : ∀ p ∈ L, accepts (choiState (qbfUnitary A hA)) (pauliTest {p}) (τ ^ 2) (magSq p))
    (hdiff : ∀ p ∈ L, p ≠ pStar →
      accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p) (τ ^ 2 / 2) (diff p)) :
    ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ 2 *
        hsDistSq (∑ p ∈ L, pauliCoefficient A p • pauliWord p)
                 ((ξ : ℂ) • ∑ p ∈ L, (lemma42Estimate pStar magSq diff p : ℂ) • pauliWord p) ≤
        (L.card : ℝ) * τ ^ 2 :=
  (lemma42_signed_coeffs_up_to_global_sign A hA L pStar hpStar τ hτ hheavy magSq diff hmag hdiff).2.2

/-- Erratum `e002`: Eq. (128) evaluates to `(√3 + 1)² / 8`, refuting `(√3 + 1)² / 4`. -/
example :
    let pZ : Fin 1 → Fin 4 := fun _ => 3
    let OZ : Matrix (Reg 1) (Reg 1) ℂ := pauliWord pZ
    (heisenbergSignObs pZ * choi (phaseShiftMat OZ)).trace.re = (Real.sqrt 3 + 1) ^ 2 / 8 ∧
    (heisenbergSignObs pZ * choi (phaseShiftMat OZ)).trace.re ≠ (Real.sqrt 3 + 1) ^ 2 / 4 :=
  ⟨lemma43_eq128_counterexample.2.1, lemma43_eq128_counterexample.2.2⟩

/-- Corrected Lemma 4.3: signed Heisenberg-observable reconstruction without global sign ambiguity. -/
example (O : Matrix (Reg 2) (Reg 2) ℂ) (hO : IsQuantumBoolean O) (htr : O.trace = 0)
    (L : Finset (Fin 2 → Fin 4)) (hnoId : identityPauliLabel 2 ∉ L)
    (τ : ℝ) (hτ : 0 < τ) (x : (Fin 2 → Fin 4) → ℝ)
    (hacc : ∀ p ∈ L, accepts (choiState (phaseShiftUnitary O hO))
      (heisenbergSignObs p) (τ / 12) (x p)) :
    ∀ p ∈ L, |lemma43CorrectedEstimate x p - realPauliCoeff O p| ≤ τ :=
  (lemma43_signed_heisenberg_coeffs_corrected O hO htr L hnoId τ hτ x hacc).1

/-- Corollary 4.1 (Part 1): sparse quantum Boolean function learning up to global sign. -/
example (A : Matrix (Reg 2) (Reg 2) ℂ) (hA : IsQuantumBoolean A)
    (S : Finset (Fin 2 → Fin 4)) (hS : S.Nonempty)
    (hsupp : ∀ p, p ∉ S → pauliCoefficient A p = 0)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 2 * Real.sqrt (S.card : ℝ))
    (a : List (Fin 4) → ℝ) (magSq diff : (Fin 2 → Fin 4) → ℝ)
    (hGL : ValidReplies (qbfUnitary A hA) (ε / (2 * Real.sqrt (S.card : ℝ))) a)
    (hmag : ∀ p ∈ searchWords 2 a (ε / (2 * Real.sqrt (S.card : ℝ))),
      accepts (choiState (qbfUnitary A hA)) (pauliTest {p})
        ((ε / (2 * Real.sqrt (S.card : ℝ)) / 2) ^ 2) (magSq p))
    (hdiff : ∀ pStar ∈ searchWords 2 a (ε / (2 * Real.sqrt (S.card : ℝ))),
      ∀ p ∈ searchWords 2 a (ε / (2 * Real.sqrt (S.card : ℝ))), p ≠ pStar →
        accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p)
          ((ε / (2 * Real.sqrt (S.card : ℝ)) / 2) ^ 2 / 2) (diff p)) :
    ∃ B : Matrix (Reg 2) (Reg 2) ℂ, ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ 2 * hsDistSq A ((ξ : ℂ) • B) ≤ ε ^ 2 :=
  (corollary41_sparse_qbf_up_to_sign A hA S hS hsupp ε hε hε_le a magSq diff hGL hmag hdiff).2.2

/-- Corollary 4.1 (Part 2): sparse Heisenberg-observable learning with fixed sign. -/
example (O : Matrix (Reg 2) (Reg 2) ℂ) (hO : IsQuantumBoolean O) (htr : O.trace = 0)
    (S : Finset (Fin 2 → Fin 4)) (hS : S.Nonempty)
    (hsupp : ∀ p, p ∉ S → pauliCoefficient O p = 0)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ 4 * Real.sqrt (S.card : ℝ))
    (a : List (Fin 4) → ℝ) (x : (Fin 2 → Fin 4) → ℝ)
    (hGL : ValidReplies (phaseShiftUnitary O hO) (ε / (4 * Real.sqrt (S.card : ℝ))) a)
    (hsign : ∀ p ∈ (searchWords 2 a (ε / (4 * Real.sqrt (S.card : ℝ)))).erase (identityPauliLabel 2),
      accepts (choiState (phaseShiftUnitary O hO)) (heisenbergSignObs p)
        (ε / (2 * Real.sqrt (S.card : ℝ)) / 12) (x p)) :
    ∃ B : Matrix (Reg 2) (Reg 2) ℂ, (1 / 2 : ℝ) ^ 2 * hsDistSq O B ≤ ε ^ 2 :=
  (corollary41_sparse_heisenberg O hO htr S hS hsupp ε hε hε_le a x hGL hsign).2.2

/-- Theorem 4.2 (Part 1): low-degree quantum Boolean function learning via noncommutative BH. -/
example (A : Matrix (Reg 2) (Reg 2) ℂ) (hA : IsQuantumBoolean A)
    {C_BH ε γ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 2) (hγ_pos : 0 < γ) (hγ_le1 : γ ≤ 1)
    (hBH : ∑ p : Fin 2 → Fin 4, ‖pauliCoefficient A p‖ ^ ((2 * ((1 : ℕ) : ℝ)) / (((1 : ℕ) : ℝ) + 1)) ≤ C_BH)
    (hγ_tail : C_BH * γ ^ ((2 : ℝ) / (((1 : ℕ) : ℝ) + 1)) ≤ ε ^ 2 / 4)
    (a : List (Fin 4) → ℝ) (magSq diff : (Fin 2 → Fin 4) → ℝ)
    (hGL : ValidReplies (qbfUnitary A hA) γ a)
    (hmag : ∀ p ∈ searchWords 2 a γ,
      accepts (choiState (qbfUnitary A hA)) (pauliTest {p}) ((γ * ε / 4) ^ 2) (magSq p))
    (hdiff : ∀ pStar ∈ searchWords 2 a γ, ∀ p ∈ searchWords 2 a γ, p ≠ pStar →
      accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p) ((γ * ε / 4) ^ 2 / 2) (diff p)) :
    ∃ B : Matrix (Reg 2) (Reg 2) ℂ, ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ 2 * hsDistSq A ((ξ : ℂ) • B) ≤ ε ^ 2 :=
  (theorem42_low_degree_qbf A hA (k := 1) le_rfl hε hε_le hγ_pos hγ_le1
    hBH hγ_tail a magSq diff hGL hmag hdiff).2.2

/-- Theorem 4.3 (Part 1): low-influence quantum Boolean function learning via Friedgut. -/
example (A : Matrix (Reg 2) (Reg 2) ℂ) (hA : IsQuantumBoolean A)
    (T : Finset (Fin 2)) (hk : Tᶜ.card ≤ 1) {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (hFriedgut : ∑ p ∈ Finset.univ \ pauliSupportedOutside T, ‖pauliCoefficient A p‖ ^ 2 ≤
      ε ^ 2 / 9)
    (a : List (Fin 4) → ℝ) (magSq diff : (Fin 2 → Fin 4) → ℝ)
    (hGL : ValidReplies (qbfUnitary A hA) (ε / (3 * (2 : ℝ) ^ 1)) a)
    (hmag : ∀ p ∈ searchWords 2 a (ε / (3 * (2 : ℝ) ^ 1)),
      accepts (choiState (qbfUnitary A hA)) (pauliTest {p})
        ((ε / (3 * (2 : ℝ) ^ 1) * ε / 6) ^ 2) (magSq p))
    (hdiff : ∀ pStar ∈ searchWords 2 a (ε / (3 * (2 : ℝ) ^ 1)),
      ∀ p ∈ searchWords 2 a (ε / (3 * (2 : ℝ) ^ 1)), p ≠ pStar →
        accepts (choiState (qbfUnitary A hA)) (signDiffObs pStar p)
          ((ε / (3 * (2 : ℝ) ^ 1) * ε / 6) ^ 2 / 2) (diff p)) :
    ∃ B : Matrix (Reg 2) (Reg 2) ℂ, ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧
      (1 / 2 : ℝ) ^ 2 * hsDistSq A ((ξ : ℂ) • B) ≤ ε ^ 2 :=
  (theorem43_low_influence_qbf A hA T hk hε hε_le hFriedgut a magSq diff hGL hmag hdiff).2.2

/-- Theorem 5.1: learning a quantum `k`-junta unitary in Choi distance with `≤ n + 4^(2k)`
QSQ queries. -/
example (U : Matrix.unitaryGroup (Reg 3) ℂ) (Q : Finset (Fin 3)) (hQ : Q.card ≤ 1)
    (hJ : IsQuantumJunta U Q) {ε : ℝ} (hε : 0 < ε)
    (r : Fin 3 → ℝ)
    (hinf : ∀ j : Fin 3,
      accepts (choiState U) (pauliTest (Finset.univ.filter fun p => p j = 0))
        (ε ^ 2 / (160 * (1 : ℕ))) (r j))
    (diag : (Fin 3 → Fin 4) → ℝ) (rePQ imPQ : (Fin 3 → Fin 4) → (Fin 3 → Fin 4) → ℝ)
    (hdiag : ∀ p ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin 3 => ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j)ᶜ,
      accepts (choiState U) (pauliTest {p})
        (ε / (8 * (4 : ℝ) ^ (Finset.univ.filter fun j : Fin 3 =>
          ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j).card))
        (diag p))
    (hre : ∀ p ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin 3 => ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j)ᶜ,
      ∀ q ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin 3 => ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j)ᶜ, p ≠ q →
      accepts (choiState U) (signDiffObs p q)
        (ε / (8 * (4 : ℝ) ^ (Finset.univ.filter fun j : Fin 3 =>
          ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j).card))
        (rePQ p q))
    (him : ∀ p ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin 3 => ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j)ᶜ,
      ∀ q ∈ pauliSupportedOutside
        (Finset.univ.filter fun j : Fin 3 => ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j)ᶜ, p ≠ q →
      accepts (choiState U) (signDiffImagObs p q)
        (ε / (8 * (4 : ℝ) ^ (Finset.univ.filter fun j : Fin 3 =>
          ε ^ 2 / (128 * (1 : ℕ)) ≤ 1 - r j).card))
        (imPQ p q)) :
    ∃ W : Matrix.unitaryGroup (Reg 3) ℂ, choiDist U W ≤ ε := by
  obtain ⟨_, _, _, W, _, hW⟩ :=
    theorem51_learn_quantum_junta U Q le_rfl hQ hJ hε r hinf diag rePQ imPQ hdiag hre him
  exact ⟨W, hW⟩

/-- Theorem 6.2: constant-depth circuit learning from `choose (2n) k` `k`-marginals. -/
example (U : Matrix.unitaryGroup (Reg 2) ℂ) {ε : ℝ} (hε : 0 < ε)
    (eS : ∀ S : Finset (Fin (2 * 2)), S.card = 2 → Fin 2 ≃ S)
    (hThm61 : ∀ σ : MState (Reg (2 * 2)),
      (∀ (S : Finset (Fin (2 * 2))) (hS : S.card = 2),
        traceDist (reducedState σ S (eS S hS)).M.mat
          (reducedState (choiStateReg U) S (eS S hS)).M.mat ≤ ε ^ 2 / (2 * 2)) →
      traceDist σ.M.mat (choiStateReg U).M.mat ≤ ε)
    (x : ∀ (S : Finset (Fin (2 * 2))), S.card = 2 → (Fin 2 → Fin 4) → ℝ)
    (hacc : ∀ (S : Finset (Fin (2 * 2))) (hS : S.card = 2) (q : Fin 2 → Fin 4),
      q ≠ identityPauliLabel 2 →
      acceptsState (choiStateReg U) (pauliWord (embedPauli S (eS S hS) q))
        (ε ^ 2 / (4 * 2 * (2 : ℝ) ^ 2)) (x S hS q)) :
    (Finset.univ.filter fun S : Finset (Fin (2 * 2)) => S.card = 2).card = Nat.choose 4 2 :=
  (theorem62_learn_constant_depth_circuit (by decide) U 2 hε eS hThm61 x hacc).1

/-- Lemma 7.4: multilinear Schwartz–Zippel bound over `𝔽_2^m`. -/
example (c : Finset (Fin 3) → ZMod 2)
    (hdeg : ∀ S : Finset (Fin 3), 2 < S.card → c S = 0)
    (hne : ∃ S : Finset (Fin 3), c S ≠ 0) :
    2 ^ 3 ≤ 2 ^ 2 * (Finset.univ.filter fun x : Reg 3 => evalPoly c x ≠ 0).card :=
  lemma74_schwartz_zippel_f2 c hdeg hne

/-- Corollary 7.1: distinct upper-triangular quadratic Boolean functions disagree on
between `1 / 4` and `3 / 4` of inputs. -/
example {A B : UpperTri 3} (hAB : A ≠ B) :
    2 ^ 3 ≤ 4 * (Finset.univ.filter fun x : Reg 3 => quadForm A x ≠ quadForm B x).card ∧
    4 * (Finset.univ.filter fun x : Reg 3 => quadForm A x ≠ quadForm B x).card ≤ 3 * 2 ^ 3 :=
  corollary71_upperTri_distance hAB

/-- Theorem 7.1: unconditional exponential QSQ query lower bound for quadratic phase oracles. -/
example {q : ℕ} (alg : AdaptiveQSQAlg (Reg 4 × Reg 4) q)
    {τ ε δ : ℝ} (hτ : 0 < τ) (hsep : 2 * (τ + ε) < 5 / 8)
    (S : Finset (UpperTri 4))
    (hS_mass : 1 - δ ≤ (S.card : ℝ) / (Fintype.card (UpperTri 4) : ℝ))
    (hS_ok : ∀ A ∈ S, ∀ oracle : Matrix (Reg 4 × Reg 4) (Reg 4 × Reg 4) ℂ → ℝ,
      ValidQSQOracle (choiState (phaseOracle (quadForm A))) τ oracle →
      traceDist (choiState (phaseOracle (quadForm A))).M.mat (runAlg alg oracle).2.M.mat ≤ ε) :
    (1 - δ) * τ ^ 2 * (2 : ℝ) ^ (4 - 1) ≤ (q : ℝ) + 1 :=
  (theorem71_phase_oracle_qsq_lower_bound (by decide) alg hτ hsep S hS_mass hS_ok).1

/-- Erratum `e003` and corrected Corollary 7.2: Choi map is not surjective onto all `2n`-qubit
states, while on valid Choi states unitarity estimation reduces to Choi purity estimation. -/
example :
    (∃ ρ : MState (Reg 2 × Reg 2), ∀ N : CPTPMap (Reg 2) (Reg 2), channelChoi N ≠ ρ) ∧
    (∀ ρ : MState (Reg 2 × Reg 2),
      ρ.M.mat.traceRight = ((1 / 2 : ℂ) ^ 2) • (1 : Matrix (Reg 2) (Reg 2) ℂ) →
      ∃ N : CPTPMap (Reg 2) (Reg 2), channelChoi N = ρ ∧
        ∀ (uhat ε : ℝ), 0 ≤ ε → |uhat - channelUnitarity N| ≤ ε →
          |(((4 : ℝ) ^ 2 - 1) / (4 : ℝ) ^ 2) * uhat - (ρ.M.mat * ρ.M.mat).trace.re| ≤
            ε + 1 / (4 : ℝ) ^ 2) :=
  ⟨choi_not_surjective_counterexample (by decide),
    fun ρ hρ => unitarity_testing_reduces_choi_purity (by decide) ρ hρ⟩
