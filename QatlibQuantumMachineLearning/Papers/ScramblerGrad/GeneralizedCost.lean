module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarFirstMoment
public import QuantumInfo.Channels.CPTP

/-! The two channel orders used in Appendix C of arXiv:2009.14808v3. -/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Kronecker MatrixMap

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

variable {S R J : Type*}
variable [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R] [Fintype J]

private def referenceBlock (X : Matrix (S × R) (S × R) ℂ) (r t : R) : Matrix S S ℂ :=
  fun a b => X (a, r) (b, t)

private theorem referenceBlock_kron_id (F : MatrixMap S S ℂ)
    (X : Matrix (S × R) (S × R) ℂ) (r t : R) :
    referenceBlock ((F ⊗ₖₘ MatrixMap.id R ℂ) X) r t = F (referenceBlock X r t) := by
  ext a b
  change ((F ⊗ₖₘ MatrixMap.id R ℂ) X) (a,r) (b,t) = _
  rw [MatrixMap.kron_def]
  have h := congrFun (congrFun (congrArg
    (fun G : MatrixMap S S ℂ => G (referenceBlock X r t))
    (MatrixMap.choi_map_inv F)) a) b
  rw [← h]
  simp [MatrixMap.id, MatrixMap.of_choi_matrix, MatrixMap.choi_matrix, Matrix.single_apply,
    ite_and, mul_ite, ite_mul, Finset.sum_ite_irrel, mul_comm]
  rfl

private theorem reference_partial_trace_prod_id (E : CPTPMap S S)
    (X : Matrix (S × R) (S × R) ℂ) :
    (((E ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map X).traceLeft) = X.traceLeft := by
  ext r t
  have e := congrArg Matrix.trace (referenceBlock_kron_id E.map X r t)
  rw [E.TP] at e
  exact e

private theorem target_twirl_with_reference (weight : J → ℝ)
    (V : J → Matrix.unitaryGroup S ℂ) (hm : MatchesFirstMoment weight V)
    (A : Matrix (S × R) (S × R) ℂ) :
    (∑ j, (weight j : ℂ) •
      (((CPTPMap.ofUnitary (V j)) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map A)) =
      (((Fintype.card S : ℂ)⁻¹) • (1 : Matrix S S ℂ)) ⊗ₖ A.traceLeft := by
  ext ⟨a,r⟩ ⟨b,t⟩
  have e (j : J) :
      (((CPTPMap.ofUnitary (V j)) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map A) (a,r) (b,t) =
        ((V j : Matrix S S ℂ) * referenceBlock A r t * (V j : Matrix S S ℂ).conjTranspose) a b :=
    congrFun (congrFun (referenceBlock_kron_id (CPTPMap.ofUnitary (V j)).map A r t) a) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
  simp_rw [e]
  have h := congrFun (congrFun (hm (referenceBlock A r t)) a) b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  change (∑ j, (weight j : ℂ) * ((V j : Matrix S S ℂ) * referenceBlock A r t *
      (V j : Matrix S S ℂ).conjTranspose) a b) = _
  rw [h]
  change (∑ s : S, A (s,r) (s,t)) / (Fintype.card S : ℂ) * (1 : Matrix S S ℂ) a b =
    ((Fintype.card S : ℂ)⁻¹ * (1 : Matrix S S ℂ) a b) * (∑ s : S, A (s,r) (s,t))
  rw [div_eq_mul_inv]
  ring

omit [DecidableEq R] in
private theorem trace_ref_product (B : Matrix R R ℂ) (X : Matrix (S × R) (S × R) ℂ) :
    (((1 : Matrix S S ℂ) ⊗ₖ B) * X).trace = (B * X.traceLeft).trace := by
  rw [Matrix.trace_mul_comm, Matrix.trace_mul_one_kron_right, Matrix.trace_mul_comm]

/-- A training expectation with the ansatz preceding inverse target
conjugation, as in Eq. (C3). The reference may be entangled with S. -/
noncomputable def ansatzThenTargetExpectation
    (H : HermitianMat (S × R) ℂ) (ρ : MState (S × R))
    (E : CPTPMap S S) (V : Matrix.unitaryGroup S ℂ) : ℝ :=
  (H.mat * (((CPTPMap.ofUnitary V⁻¹) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R))
    ((E ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) ρ)).m).trace.re

private theorem trace_move_inverse_target (V : Matrix.unitaryGroup S ℂ)
    (A X : Matrix (S × R) (S × R) ℂ) :
    (A * (((CPTPMap.ofUnitary V⁻¹) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map X)).trace =
      (((CPTPMap.ofUnitary V) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map A * X).trace := by
  let W := (V : Matrix S S ℂ) ⊗ₖ (1 : Matrix R R ℂ)
  change (A * (((MatrixMap.conj ((V⁻¹ : Matrix.unitaryGroup S ℂ) : Matrix S S ℂ)) ⊗ₖₘ
    MatrixMap.id R ℂ) X)).trace =
      (((MatrixMap.conj (V : Matrix S S ℂ)) ⊗ₖₘ MatrixMap.id R ℂ) A * X).trace
  rw [← MatrixMap.congruence_one_eq_id, MatrixMap.conj_kron, MatrixMap.conj_kron]
  have hV : (((V⁻¹ : Matrix.unitaryGroup S ℂ) : Matrix S S ℂ)) =
    (V : Matrix S S ℂ).conjTranspose := rfl
  have hW : W.conjTranspose =
      (V : Matrix S S ℂ).conjTranspose ⊗ₖ (1 : Matrix R R ℂ) := by
    simp [W, Matrix.conjTranspose_kronecker]
  rw [hV, ← hW]
  change (A * (W.conjTranspose * X * W.conjTranspose.conjTranspose)).trace =
    (W * A * W.conjTranspose * X).trace
  rw [Matrix.conjTranspose_conjTranspose]
  rw [← mul_assoc A, Matrix.trace_mul_comm (A * (W.conjTranspose * X)) W]
  simp only [mul_assoc]

private theorem mean_ansatz_then_target_expectation (weight : J → ℝ)
    (V : J → Matrix.unitaryGroup S ℂ) (hm : MatchesFirstMoment weight V)
    (H : HermitianMat (S × R) ℂ) (ρ : MState (S × R)) (E : CPTPMap S S) :
    (∑ j, weight j * ansatzThenTargetExpectation H ρ E (V j)) =
      (((Fintype.card S : ℂ)⁻¹) * (H.mat.traceLeft * ρ.m.traceLeft).trace).re := by
  let X := ((E ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) ρ).m
  let B (j : J) := (((CPTPMap.ofUnitary (V j)) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map H.mat)
  have h (j : J) : ansatzThenTargetExpectation H ρ E (V j) = (B j * X).trace.re := by
    unfold ansatzThenTargetExpectation
    rw [CPTPMap.mat_coe_eq_apply_mat]
    exact congrArg Complex.re (trace_move_inverse_target (V j) H.mat X)
  simp_rw [h]
  calc
    _ = (Complex.reLm (∑ j, (weight j : ℂ) * (B j * X).trace)) := by
      rw [map_sum]
      simp [Complex.mul_re]
    _ = (((∑ j, (weight j : ℂ) • B j) * X).trace).re := by
      rw [Finset.sum_mul, Matrix.trace_sum]
      simp_rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
      rfl
    _ = _ := by
      rw [show (∑ j, (weight j : ℂ) • B j) = (((Fintype.card S : ℂ)⁻¹) •
        (1 : Matrix S S ℂ)) ⊗ₖ H.mat.traceLeft from target_twirl_with_reference weight V hm H.mat]
      rw [Matrix.smul_kronecker, smul_mul_assoc, Matrix.trace_smul, trace_ref_product]
      rw [show X.traceLeft = ρ.m.traceLeft from reference_partial_trace_prod_id E ρ.m]
      rfl

/-- For a differentiable weighted training cost in the order used
in (C3)–(C7), the mean gradient is zero. Any finite first-moment design
suffices, and the ansatz channel may be dissipative. -/
theorem mean_reference_cost_deriv_zero {I : Type*} [Fintype I]
    (weight : J → ℝ) (V : J → Matrix.unitaryGroup S ℂ) (hm : MatchesFirstMoment weight V)
    (p : I → ℝ) (H : I → HermitianMat (S × R) ℂ) (ρ : I → MState (S × R))
    (E : ℝ → CPTPMap S S) (θ : ℝ) (g : J → ℝ)
    (hgrad : ∀ j, HasDerivAt
      (fun t => ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) (E t) (V j)) (g j) θ) :
    ∑ j, weight j * g j = 0 := by
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (hgrad j).const_mul (weight j))
  let c := ∑ i, p i *
    (((Fintype.card S : ℂ)⁻¹) * ((H i).mat.traceLeft * (ρ i).m.traceLeft).trace).re
  have heq : (fun t => ∑ j,
      weight j * ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) (E t) (V j)) =
      (fun _ : ℝ => c) := by
    funext t
    calc
      _ = ∑ j, ∑ i, p i * (weight j * ansatzThenTargetExpectation (H i) (ρ i) (E t) (V j)) := by
        simp only [Finset.mul_sum, mul_left_comm]
      _ = ∑ i, ∑ j, p i * (weight j * ansatzThenTargetExpectation (H i) (ρ i) (E t) (V j)) :=
        Finset.sum_comm
      _ = c := by
        simp_rw [← Finset.mul_sum, mean_ansatz_then_target_expectation weight V hm]
        rfl
  rw [heq] at hsum
  exact hsum.unique (hasDerivAt_const θ c)

section probability

open MeasureTheory

variable [MeasurableSpace (Matrix.unitaryGroup S ℂ)]

private theorem integral_reference_response {μ : Measure (Matrix.unitaryGroup S ℂ)}
    (hm : MatchesFirstMomentMeasure μ) (A X : Matrix (S × R) (S × R) ℂ) :
    let L (V : Matrix.unitaryGroup S ℂ) :=
      (((CPTPMap.ofUnitary V) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map A)
    Integrable (fun V => (L V * X).trace.re) μ ∧
      (∫ V, (L V * X).trace.re ∂μ) =
        (((Fintype.card S : ℂ)⁻¹) * (A.traceLeft * X.traceLeft).trace).re := by
  intro L
  have hEntry (a b : S) (r t : R) :
      (fun V => L V (a,r) (b,t)) = (fun V : Matrix.unitaryGroup S ℂ =>
        ((V : Matrix S S ℂ) * referenceBlock A r t * (V : Matrix S S ℂ).conjTranspose) a b) := by
    funext V
    exact congrFun (congrFun (referenceBlock_kron_id (CPTPMap.ofUnitary V).map A r t) a) b
  have hint (i j : S × R) : Integrable (fun V => L V i j) μ := by
    rcases i with ⟨a,r⟩
    rcases j with ⟨b,t⟩
    rw [hEntry]
    exact (hm (referenceBlock A r t) a b).1
  have htrace : Integrable (fun V => (L V * X).trace) μ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (hint i j).mul_const _
  refine ⟨htrace.re, ?_⟩
  let T : Matrix (S × R) (S × R) ℂ := fun i j => ∫ V, L V i j ∂μ
  have heq : T = (((Fintype.card S : ℂ)⁻¹) • (1 : Matrix S S ℂ)) ⊗ₖ A.traceLeft := by
    ext ⟨a,r⟩ ⟨b,t⟩
    change (∫ V, L V (a,r) (b,t) ∂μ) = _
    rw [hEntry, (hm (referenceBlock A r t) a b).2]
    change (∑ s : S, A (s,r) (s,t)) / (Fintype.card S : ℂ) * (1 : Matrix S S ℂ) a b =
      ((Fintype.card S : ℂ)⁻¹ * (1 : Matrix S S ℂ) a b) * (∑ s : S, A (s,r) (s,t))
    rw [div_eq_mul_inv]
    ring
  have hcontract : (∫ V, (L V * X).trace ∂μ) = (T * X).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, T]
    have hi (i j : S × R) : Integrable (fun V => L V i j * X j i) μ :=
      (hint i j).mul_const _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_mul_const]
    rfl
  change (∫ V, Complex.reCLM ((L V * X).trace) ∂μ) = _
  rw [Complex.reCLM.integral_comp_comm htrace, hcontract, heq, Matrix.smul_kronecker,
    smul_mul_assoc, Matrix.trace_smul, trace_ref_product]
  rfl

private theorem reference_mean_cost_constant {I : Type*} [Fintype I]
    (μ : Measure (Matrix.unitaryGroup S ℂ)) (hm : MatchesFirstMomentMeasure μ)
    (p : I → ℝ) (H : I → HermitianMat (S × R) ℂ) (ρ : I → MState (S × R))
    (E : CPTPMap S S) :
    (∫ V, ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) E V ∂μ) =
      ∑ i, p i * (((Fintype.card S : ℂ)⁻¹) * ((H i).mat.traceLeft * (ρ i).m.traceLeft).trace).re := by
  let X (i : I) := ((E ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) (ρ i)).m
  let L (i : I) (V : Matrix.unitaryGroup S ℂ) :=
    (((CPTPMap.ofUnitary V) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map (H i).mat)
  have hcost (i : I) (V : Matrix.unitaryGroup S ℂ) :
      ansatzThenTargetExpectation (H i) (ρ i) E V = (L i V * X i).trace.re := by
    unfold ansatzThenTargetExpectation
    rw [CPTPMap.mat_coe_eq_apply_mat]
    exact congrArg Complex.re (trace_move_inverse_target V (H i).mat (X i))
  simp_rw [hcost]
  have hint (i : I) := (integral_reference_response hm (H i).mat (X i)).1
  rw [integral_finsetSum _ fun i _ => (hint i).const_mul (p i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_const_mul, (integral_reference_response hm (H i).mat (X i)).2]
  rw [show (X i).traceLeft = (ρ i).m.traceLeft from reference_partial_trace_prod_id E (ρ i).m]

/-- If the matrix entries of the actual output of each training state
are differentiable, the target-averaged derivative in the channel order
of Eqs. (C3)–(C7) vanishes under any first-moment target measure. -/
theorem measure_reference_cost_deriv_zero {I : Type*} [Fintype I]
    (μ : Measure (Matrix.unitaryGroup S ℂ)) (hm : MatchesFirstMomentMeasure μ)
    (p : I → ℝ) (H : I → HermitianMat (S × R) ℂ) (ρ : I → MState (S × R))
    (E : ℝ → CPTPMap S S) (θ : ℝ) (B : I → Matrix (S × R) (S × R) ℂ)
    (hderiv : ∀ i a b, HasDerivAt
      (fun t => (((E t ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) (ρ i)).m) a b) (B i a b) θ) :
    (∫ V, deriv (fun t => ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) (E t) V) θ ∂μ) = 0 := by
  let X (i : I) (t : ℝ) := ((E t ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) (ρ i)).m
  let L (i : I) (V : Matrix.unitaryGroup S ℂ) :=
    (((CPTPMap.ofUnitary V) ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)).map (H i).mat)
  have hpartial (i : I) : (B i).traceLeft = 0 := by
    ext r t
    have hd := HasDerivAt.fun_sum (u := Finset.univ)
      (fun s _ => hderiv i (s,r) (s,t))
    change HasDerivAt (fun t₁ => (X i t₁).traceLeft r t) ((B i).traceLeft r t) θ at hd
    have hc : (fun t₁ => (X i t₁).traceLeft r t) = fun _ => (ρ i).m.traceLeft r t := by
      funext t₁
      exact congrFun (congrFun (reference_partial_trace_prod_id (E t₁) (ρ i).m) r) t
    rw [hc] at hd
    exact hd.unique (hasDerivAt_const θ ((ρ i).m.traceLeft r t))
  have hresp (i : I) (V : Matrix.unitaryGroup S ℂ) :
      HasDerivAt (fun t => ansatzThenTargetExpectation (H i) (ρ i) (E t) V)
        ((L i V * B i).trace.re) θ := by
    have heq : (fun t => ansatzThenTargetExpectation (H i) (ρ i) (E t) V) =
        (fun t => (L i V * X i t).trace.re) := by
      funext t
      unfold ansatzThenTargetExpectation
      rw [CPTPMap.mat_coe_eq_apply_mat]
      exact congrArg Complex.re (trace_move_inverse_target V (H i).mat (X i t))
    rw [heq]
    have hd : HasDerivAt (fun t => (L i V * X i t).trace) ((L i V * B i).trace) θ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      apply HasDerivAt.fun_sum
      intro a _
      apply HasDerivAt.fun_sum
      intro b _
      exact (hderiv i b a).const_smul (L i V a b)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hd
  have hactual (V : Matrix.unitaryGroup S ℂ) :
      deriv (fun t => ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) (E t) V) θ =
        ∑ i, p i * (L i V * B i).trace.re := by
    exact (HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hresp i V).const_mul (p i))).deriv
  simp_rw [hactual]
  have hInt (i : I) : Integrable (fun V => (L i V * B i).trace.re) μ :=
    (integral_reference_response hm (H i).mat (B i)).1
  rw [integral_finsetSum _ fun i _ => (hInt i).const_mul (p i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_const_mul, (integral_reference_response hm (H i).mat (B i)).2, hpartial i]
  simp

/-- In the order of Eqs. (C3)–(C7), the mean derivative of the actual
cost vanishes on normalized Haar targets for a differentiable CPTP
ansatz that acts only on the training system. -/
theorem haar_mean_reference_cost_deriv_zero {I : Type*} [Fintype I]
    [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (p : I → ℝ) (H : I → HermitianMat (S × R) ℂ) (ρ : I → MState (S × R))
    (E : ℝ → CPTPMap S S) (θ : ℝ) (B : I → Matrix (S × R) (S × R) ℂ)
    (hderiv : ∀ i a b, HasDerivAt
      (fun t => (((E t ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) (ρ i)).m) a b) (B i a b) θ) :
    (∫ V, deriv (fun t => ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) (E t) V) θ
      ∂(normalizedUnitaryHaar (N := S))) = 0 :=
  measure_reference_cost_deriv_zero normalizedUnitaryHaar normalized_haar_matches_first_moment
    p H ρ E θ B hderiv

/-- The two sides of the differentiation step in Eq. (C6) agree
on normalized Haar. Averaging first gives a constant cost; taking the
actual derivative first and averaging gives the same zero separately. -/
theorem haar_reference_differentiation_commutes {I : Type*} [Fintype I]
    [BorelSpace (Matrix.unitaryGroup S ℂ)]
    (p : I → ℝ) (H : I → HermitianMat (S × R) ℂ) (ρ : I → MState (S × R))
    (E : ℝ → CPTPMap S S) (θ : ℝ) (B : I → Matrix (S × R) (S × R) ℂ)
    (hderiv : ∀ i a b, HasDerivAt
      (fun t => (((E t ⊗ᶜᵖ (CPTPMap.id : CPTPMap R R)) (ρ i)).m) a b) (B i a b) θ) :
    deriv (fun t => ∫ V, ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) (E t) V
      ∂(normalizedUnitaryHaar (N := S))) θ =
      (∫ V, deriv (fun t => ∑ i, p i * ansatzThenTargetExpectation (H i) (ρ i) (E t) V) θ
        ∂(normalizedUnitaryHaar (N := S))) := by
  rw [haar_mean_reference_cost_deriv_zero p H ρ E θ B hderiv]
  let c := ∑ i, p i *
    (((Fintype.card S : ℂ)⁻¹) * ((H i).mat.traceLeft * (ρ i).m.traceLeft).trace).re
  have hconst : (fun t => ∫ V, ∑ i, p i *
        ansatzThenTargetExpectation (H i) (ρ i) (E t) V ∂(normalizedUnitaryHaar (N := S))) =
      fun _ => c := by
    funext t
    exact reference_mean_cost_constant normalizedUnitaryHaar normalized_haar_matches_first_moment
      p H ρ (E t)
  rw [hconst]
  exact (hasDerivAt_const θ c).deriv

end probability

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
