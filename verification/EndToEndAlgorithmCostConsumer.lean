module

import QatlibQuantumMachineLearning.Papers.ProcessShadow23.EndToEndAlgorithmCost

open QatlibQuantumMachineLearning.Papers.ProcessShadow23
open MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

-- Ordinary consumer check: degree-table construction, sparse prediction with
-- separated feature-read counters, approximate feature-read sensitivity,
-- single-observable end-to-end pipeline, and unified Theorem 1 resource theorem.

example :
    (buildDegreeTable 3).1 ⟨3, by decide⟩ = ((3 : ℝ) ^ 3, ((3 : ℝ) ^ 3)⁻¹, Real.sqrt ((3 : ℝ) ^ 3)) ∧
      (buildDegreeTable 3).2 = 14 :=
  ⟨(build_degree_table_spec 3).1 ⟨3, by decide⟩, (build_degree_table_spec 3).2⟩

example (readFeature exactFeature : SparsePauliWord 4 → ℝ) (η : ℝ)
    (hApprox : ∀ pair ∈ ([([(0, 0), (2, 2)], (1 / 2 : ℝ)), ([(1, 1)], -1 / 4)] :
        List (SparsePauliWord 4 × ℝ)),
      |readFeature pair.1 - exactFeature pair.1| ≤ η) :
    |(predictSparsePauli [([(0, 0), (2, 2)], (1 / 2 : ℝ)), ([(1, 1)], -1 / 4)] readFeature).value -
        (predictSparsePauli [([(0, 0), (2, 2)], (1 / 2 : ℝ)), ([(1, 1)], -1 / 4)] exactFeature).value| ≤
      η * (3 / 4 : ℝ) := by
  have h := predict_sparse_pauli_approx_error_le
    ([([(0, 0), (2, 2)], (1 / 2 : ℝ)), ([(1, 1)], -1 / 4)] : List (SparsePauliWord 4 × ℝ))
    readFeature exactFeature hApprox
  simpa [abs_of_pos, abs_of_neg] using h.trans_eq (by norm_num)

example (κ c : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
        [MeasurableSpace (StabilizerDraw n)] [MeasurableSingletonClass (StabilizerDraw n)]
        [MeasurableSpace (MState (Qatlib.Foundations.PureStateMath.Reg n))]
        (ν : Measure (MState (Qatlib.Foundations.PureStateMath.Reg n))) [IsProbabilityMeasure ν]
        (_hPauli : ∀ site axis,
          MeasurePreserving (fun ρ => ρ.uConj (singleSitePauliUnitary site axis)) ν ν)
        (_hCycle : ∀ site, MeasurePreserving (fun ρ => ρ.uConj (singleSiteAxisCycle site)) ν ν)
        (_hMeas : ∀ p : Fin n → Fin 4, AEMeasurable (pauliStateFeature p) ν)
        (E : CPTPMap (Qatlib.Foundations.PureStateMath.Reg n) (Qatlib.Foundations.PureStateMath.Reg n))
        (O : J → HermitianMat (Qatlib.Foundations.PureStateMath.Reg n) ℂ)
        (hO : ∀ j, ‖(O j).mat‖ ≤ 1)
        {I : J → Type*} [∀ j, DecidableEq (I j)]
        (terms : ∀ j, Finset (I j))
        (sites : ∀ j, I j → Finset (Fin n))
        (localObs : ∀ j i, HermitianMat (Qatlib.Foundations.PureStateMath.Reg (sites j i).card) ℂ)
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
            ((predictSparsePauli (trained j draw).1 readFeature).totalOps : ℝ) ≤ R) :=
  calibrated_few_body_end_to_end_theorem1 κ c
