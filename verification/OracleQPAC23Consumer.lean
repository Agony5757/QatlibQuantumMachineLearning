module

import QatlibQuantumMachineLearning.Papers.OracleQPAC23.GroverSubroutine
import QatlibQuantumMachineLearning.Papers.OracleQPAC23.ImperfectEQ
import QatlibQuantumMachineLearning.Papers.OracleQPAC23.LowerBoundCircuit

set_option autoImplicit false

open Matrix
open QatlibQuantumMachineLearning.Papers.OracleQPAC23

namespace QatlibQuantumMachineLearning.Verification.OracleQPAC23

/-- Consumer check of Lemma 3.1 (bidirectional oracle reflection conjugation) and Theorem 3.2(ii). -/
theorem grover_subroutine_consumer {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) (ψ_in : Qatlib.Foundations.PureStateMath.QState I)
    (M : ℕ) (hM : 0 < M) (θ : ℝ) (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (hMge : 2 / Real.sin θ ≤ (M : ℝ)) :
    reflectPerp (Qatlib.Foundations.PureStateMath.Reflection.outerProduct
        (Qatlib.Foundations.PureStateMath.ApplyGate Q ψ_in)) =
      Q * reflectPerp (Qatlib.Foundations.PureStateMath.Reflection.outerProduct ψ_in) * Qᴴ ∧
    (9 : ℝ) / 100 <
      (∑ N ∈ Finset.range M, Real.sin ((2 * (N : ℝ) + 1) * θ) ^ 2) / (M : ℝ) :=
  ⟨lemma3_1_reflection_conjugation Q hQ ψ_in,
   theorem3_2_success_prob_lower_bound M hM θ hθ0 hθpi hMge⟩

/-- Consumer check of Lemmas 4.5–4.6 (feasible budget Hoeffding bound and WMV 4ε error bound). -/
theorem imperfect_eq_consumer {X ι : Type*} [Fintype X] [Fintype ι]
    {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (c : X → Bool) (H : ι → X → Bool)
    {ρ : ι → ℝ} (hρ0 : ∀ i, 0 ≤ ρ i) (hρ1 : ∑ i : ι, ρ i = 1)
    {ε : ℝ} (I : Finset ι) (hI_mass : (2 : ℝ) / 3 ≤ ∑ i ∈ I, ρ i)
    (hI_err : ∀ i ∈ I, disagreeDist D (H i) c < ε)
    {m : ℕ} (hm : 0 < m) {p T_E δ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hTE : 0 ≤ T_E) (hδ0 : 0 < δ)
    (hm_ge : 2 * T_E / p + (1 / (2 * p ^ 2)) * Real.log (1 / δ) ≤ (m : ℝ)) :
    disagreeDist D (weightedMajorityVote H ρ) c < 4 * ε ∧
    ∑ k ∈ (Finset.range (m + 1)).filter (fun (k : ℕ) => (k : ℝ) ≤ T_E), binomPMF m p k ≤ δ :=
  ⟨lemma4_6_wmv_error_lt hD0 c H hρ0 hρ1 I hI_mass hI_err,
   lemma4_5_feasible_query_budget hm hp0 hp1 hTE hδ0 hm_ge⟩

/-- Consumer check of Lemma 6.2 circuit unitarity, exact output state, and Theorem 6.3 Ω(d/√ε) scaling. -/
theorem lower_bound_consumer {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε0 : 0 < ε) (hε4 : 4 * ε ≤ 1)
    (u : Fin d → Bool) :
    let η := Real.arcsin (Real.sqrt (4 * ε))
    lemma6_2_circuit d η u ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ ∧
    Qatlib.Foundations.PureStateMath.ApplyGate (lemma6_2_circuit d η u) (lemma6_2_initState d) =
      lemma6_2_targetState d η u ∧
    (d : ℝ) / (Real.pi * Real.sqrt ε) ≤ (d : ℝ) / η :=
  ⟨lemma6_2_circuit_unitary hd _ u, lemma6_2_circuit_eq hd _ u,
   (theorem6_3_arcsin_scaling hε0 hε4).2.2.2⟩

/-- Consumer check of Theorem 3.2(i) oracle call budget and Theorem 1.1 upper-bound assembly. -/
theorem upper_bound_query_consumer {ε δ T_E : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hTE : 0 ≤ T_E) :
    let E := 2 * Nat.ceil (2 / Real.sqrt (ε / 4)) - 1
    let p : ℝ := 9 / 100
    let R : ℝ := 6 * T_E / p + (3 / (2 * p ^ 2)) * Real.log (2 / δ)
    (E : ℝ) * R ≤ (8 / Real.sqrt ε + 1) * R := by
  intro E p R
  have hE1 := (theorem3_2_part1_oracle_calls (ε := ε / 4) (by linarith) _ rfl).2.2
  have hsq : Real.sqrt (ε / 4) = Real.sqrt ε / 2 := by
    rw [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hE : (E : ℝ) ≤ 8 / Real.sqrt ε + 1 := by
    dsimp [E]
    have h4 : 4 / (Real.sqrt ε / 2) = 8 / Real.sqrt ε := by
      have hpos : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      field_simp [hpos]; ring
    exact hE1.trans_eq (by rw [hsq, h4])
  exact (theorem1_1_upper_bound_assembly hδ hTE hE).1 hδ1

end QatlibQuantumMachineLearning.Verification.OracleQPAC23
