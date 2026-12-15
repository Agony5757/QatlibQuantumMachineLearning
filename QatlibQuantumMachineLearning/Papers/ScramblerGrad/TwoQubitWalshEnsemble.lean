module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.FlatUnitaryGradient
public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.DensityTwirl
import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.PhaseUnitary

/-! The finite two-qubit Walsh ensemble used in the Appendix F counterexample. -/

public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open MeasureTheory
open scoped Matrix Kronecker ENNReal

private abbrev Index := Fin 4

private noncomputable def fourthPhase (k : Index) : ℂ := Complex.I ^ k.val

private theorem fourth_phase_norm (k : Index) : ‖fourthPhase k‖ = 1 := by
  simp [fourthPhase, norm_pow]

private noncomputable def phaseUnitary (p : Index → Index) : Matrix.unitaryGroup Index ℂ :=
  ⟨Matrix.diagonal (fourthPhase ∘ p),
    Qatlib.Foundations.MatrixAlgebra.PhaseUnitary.diagonal_unitary _
      (fun i => fourth_phase_norm (p i))⟩

private def walshSign : Matrix Index Index ℤ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

private noncomputable def walshBase : Matrix Index Index ℂ :=
  (1 / 2 : ℂ) • walshSign.map (Int.cast : ℤ → ℂ)

private theorem walsh_base_unitary : walshBase ∈ Matrix.unitaryGroup Index ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walshBase, walshSign, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.sum_univ_succ, Complex.star_def, map_ofNat]

private noncomputable def permutedWalsh (r c : Equiv.Perm Index) : Matrix.unitaryGroup Index ℂ :=
  ⟨walshBase.submatrix r c, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.submatrix_mul_equiv _ _ _ c]
    have h : walshBase * walshBase.conjTranspose = 1 := by
      simpa only [← Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp walsh_base_unitary
    rw [h, Matrix.submatrix_one_equiv]⟩

/-- Independent row and column permutations and fourth-root diagonal phases. -/
abbrev WalshSample :=
  (Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4)) × ((Fin 4 → Fin 4) × (Fin 4 → Fin 4))

/-- The unitary target associated to one sample of the finite Walsh ensemble. -/
noncomputable def walshTarget (ω : WalshSample) : Matrix.unitaryGroup (Fin 4) ℂ :=
  phaseUnitary ω.2.1 * permutedWalsh ω.1.1 ω.1.2 * phaseUnitary ω.2.2

private theorem walsh_target_entry (ω : WalshSample) (i j : Index) :
    (walshTarget ω : Matrix Index Index ℂ) i j =
      fourthPhase (ω.2.1 i) * walshBase (ω.1.1 i) (ω.1.2 j) * fourthPhase (ω.2.2 j) := by
  change (Matrix.diagonal (fourthPhase ∘ ω.2.1) * walshBase.submatrix ω.1.1 ω.1.2 *
    Matrix.diagonal (fourthPhase ∘ ω.2.2)) i j = _
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Every entry in a phase-permuted Walsh target has modulus one half. -/
theorem walsh_target_norm (ω : WalshSample) (i j : Fin 4) :
    ‖(walshTarget ω : Matrix (Fin 4) (Fin 4) ℂ) i j‖ = 1 / 2 := by
  rw [walsh_target_entry, norm_mul, norm_mul, fourth_phase_norm, fourth_phase_norm, one_mul, mul_one]
  generalize ω.1.1 i = x, ω.1.2 j = y
  fin_cases x <;> fin_cases y <;> norm_num [walshBase, walshSign, norm_mul, norm_div]

private def phaseCount (p : Index × Index) (i : Index) : ℕ :=
  (if p.1 = i then 1 else 0) + (if p.2 = i then 1 else 0)

private theorem phase_count_lt (p : Index × Index) (i : Index) : phaseCount p i < 3 := by
  simp only [phaseCount]
  split_ifs <;> decide

private theorem sum_fourth_phase (a b : Fin 3) :
    (∑ k : Index, (fourthPhase k) ^ a.val * (star (fourthPhase k)) ^ b.val) =
      if a = b then (4 : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [fourthPhase, Fin.sum_univ_succ, Complex.star_def, pow_succ, Complex.I_sq]

private theorem phase_pair_as_product (d : Index → Index) (p : Index × Index) :
    fourthPhase (d p.1) * fourthPhase (d p.2) =
      ∏ i : Index, (fourthPhase (d i)) ^ phaseCount p i := by
  simp only [phaseCount, pow_add, Finset.prod_mul_distrib]
  have choose (j : Index) :
      (∏ i : Index, fourthPhase (d i) ^ (if j = i then 1 else 0 : ℕ)) = fourthPhase (d j) := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  rw [choose, choose]

private theorem phase_count_pairs (p q : Index × Index) :
    (∀ i, phaseCount p i = phaseCount q i) ↔ p = q ∨ p = (q.2, q.1) := by
  have checked : ∀ p q : Index × Index,
      (∀ i, phaseCount p i = phaseCount q i) ↔ p = q ∨ p = (q.2, q.1) := by decide
  exact checked p q

/-- Independent fourth-root phases remove the correlations between
distinct unordered pairs, including pairs with repetitions. -/
private theorem walsh_phase_filter (p q : Fin 4 × Fin 4) :
    (∑ d : Fin 4 → Fin 4,
      fourthPhase (d p.1) * fourthPhase (d p.2) *
        star (fourthPhase (d q.1) * fourthPhase (d q.2))) =
      if p = q ∨ p = (q.2, q.1) then (256 : ℂ) else 0 := by
  simp_rw [phase_pair_as_product, star_prod, star_pow, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i k : Index) =>
    fourthPhase k ^ phaseCount p i * star (fourthPhase k) ^ phaseCount q i)]
  have h (i : Index) :
      (∑ k : Index, fourthPhase k ^ phaseCount p i * (star (fourthPhase k)) ^ phaseCount q i) =
      if phaseCount p i = phaseCount q i then (4 : ℂ) else 0 := by
    simpa only [Fin.mk.injEq] using
      sum_fourth_phase ⟨phaseCount p i, phase_count_lt p i⟩ ⟨phaseCount q i, phase_count_lt q i⟩
  simp_rw [h]
  by_cases heq : p = q ∨ p = (q.2, q.1)
  · norm_num [heq, ((phase_count_pairs p q).mpr heq)]
  · rw [ite_eq_right heq]
    obtain ⟨i, hi⟩ := not_forall.mp (mt (phase_count_pairs p q).mp heq)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private noncomputable def phasePair (d : Index → Index) (p q : Index × Index) : ℂ :=
  fourthPhase (d p.1) * fourthPhase (d p.2) *
    star (fourthPhase (d q.1) * fourthPhase (d q.2))

private noncomputable def walshPair (π : Equiv.Perm Index × Equiv.Perm Index)
    (x : (Index × Index) × (Index × Index)) : ℂ :=
  walshBase (π.1 x.1.1) (π.2 x.2.1) * walshBase (π.1 x.1.2) (π.2 x.2.2)

private def rectangleSign (a b c d : Index) : ℤ :=
  walshSign a c * walshSign b d * walshSign a d * walshSign b c

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem rectangle_sign_sum (a b c d : Index) (hab : a ≠ b) (hcd : c ≠ d) :
    (∑ r : Equiv.Perm Index, rectangleSign (r a) (r b) c d) = -8 := by
  have checked : ∀ a b c d : Index, a ≠ b → c ≠ d →
      (∑ r : Equiv.Perm Index, rectangleSign (r a) (r b) c d) = -8 := by decide
  exact checked a b c d hab hcd

private theorem rectangle_correlation (π : Equiv.Perm Index × Equiv.Perm Index)
    (a b c d : Index) :
    walshPair π ((a, b), (c, d)) * star (walshPair π ((a, b), (d, c))) =
      (rectangleSign (π.1 a) (π.1 b) (π.2 c) (π.2 d) : ℂ) / 16 := by
  simp [walshPair, walshBase, rectangleSign, Matrix.smul_apply]
  ring

private theorem rectangle_correlation_sum (a b c d : Index) (hab : a ≠ b) (hcd : c ≠ d) :
    (∑ π : Equiv.Perm Index × Equiv.Perm Index,
      walshPair π ((a, b), (c, d)) * star (walshPair π ((a, b), (d, c)))) = -12 := by
  simp_rw [rectangle_correlation]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h (p : Equiv.Perm Index) :
      (∑ r : Equiv.Perm Index, (rectangleSign (r a) (r b) (p c) (p d) : ℂ) / 16) = -1 / 2 := by
    rw [← Finset.sum_div, ← Int.cast_sum, rectangle_sign_sum _ _ _ _ hab (p.injective.ne hcd)]
    norm_num
  simp only [h, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  norm_num [Fintype.card_perm, Nat.factorial_succ]

private theorem sample_correlation_factor (π : Equiv.Perm Index × Equiv.Perm Index)
    (d e : Index → Index) (x y : (Index × Index) × (Index × Index)) :
    twoCopyVector (walshTarget (π, d, e)) x * star (twoCopyVector (walshTarget (π, d, e)) y) =
      (walshPair π x * star (walshPair π y)) * (phasePair d x.1 y.1 * phasePair e x.2 y.2) := by
  simp only [twoCopyVector, Matrix.kroneckerMap_apply, walsh_target_entry, walshPair,
    phasePair, star_mul]
  ring

private theorem sum_with_fixed_permutations (π : Equiv.Perm Index × Equiv.Perm Index)
    (x y : (Index × Index) × (Index × Index)) :
    (∑ p : (Index → Index) × (Index → Index),
      twoCopyVector (walshTarget (π, p)) x * star (twoCopyVector (walshTarget (π, p)) y)) =
      (walshPair π x * star (walshPair π y)) *
        ((if x.1 = y.1 ∨ x.1 = (y.1.2, y.1.1) then 256 else 0) *
          (if x.2 = y.2 ∨ x.2 = (y.2.2, y.2.1) then 256 else 0)) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sample_correlation_factor, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (∑ d : Index → Index, phasePair d x.1 y.1) = _ from walsh_phase_filter _ _,
    show (∑ e : Index → Index, phasePair e x.2 y.2) = _ from walsh_phase_filter _ _]

private theorem sample_correlation_sum (x y : (Index × Index) × (Index × Index))
    (h : ¬ (x.1 = y.1 ∨ x.1 = (y.1.2, y.1.1)) ∨
      ¬ (x.2 = y.2 ∨ x.2 = (y.2.2, y.2.1))) :
    (∑ ω : WalshSample, twoCopyVector (walshTarget ω) x * star (twoCopyVector (walshTarget ω) y)) = 0 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_with_fixed_permutations]
  rcases h with h | h
  · simp [h]
  · simp [h]

private theorem crossed_sample_correlation_sum (a b c d : Index)
    (hab : a ≠ b) (hcd : c ≠ d) :
    (∑ ω : WalshSample, twoCopyVector (walshTarget ω) ((a, b), (c, d)) *
      star (twoCopyVector (walshTarget ω) ((a, b), (d, c)))) = -(12 * (256 * 256) : ℂ) := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_with_fixed_permutations]
  simp only [true_or, or_true, ite_true]
  rw [← Finset.sum_mul, rectangle_correlation_sum _ _ _ _ hab hcd, neg_mul]

private theorem walsh_sample_card : Fintype.card WalshSample = 37748736 := by
  norm_num [WalshSample, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ]

/-- The normalized Kraus sum for the Walsh two-copy conjugation map. -/
noncomputable def walshTwirl : MatrixMap (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  let W := fun ω : WalshSample =>
    (walshTarget ω : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ (walshTarget ω : Matrix (Fin 4) (Fin 4) ℂ)
  (Fintype.card WalshSample : ℂ)⁻¹ • MatrixMap.of_kraus W W

private theorem scaled_kraus_entry {S X : Type*} [Fintype S] [Fintype X]
    (z : ℂ) (W : S → Matrix X X ℂ) (M : Matrix X X ℂ) (i j : X) :
    ((z • MatrixMap.of_kraus W W) M) i j = z * ∑ s, (W s * M * (W s).conjTranspose) i j := by
  simp only [MatrixMap.of_kraus, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

section Measure

private theorem uniform_diracs_probability {S X : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace X] (u : S → X) :
    IsProbabilityMeasure ((Fintype.card S : ℝ≥0∞)⁻¹ • ∑ s : S, Measure.dirac (u s)) := by
  constructor
  simp only [Measure.smul_apply, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_ne_zero (α := S)))
    (ENNReal.natCast_ne_top _)

variable [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]

/-- The uniform law on the Walsh samples, with repeated targets weighted
according to their number of samples. -/
noncomputable def walshEnsemble : Measure (Matrix.unitaryGroup (Fin 4) ℂ) :=
  (Fintype.card WalshSample : ℝ≥0∞)⁻¹ • ∑ ω : WalshSample, Measure.dirac (walshTarget ω)

/-- The finite Walsh ensemble is normalized. -/
instance walshEnsemble_probability : IsProbabilityMeasure walshEnsemble := by
  exact uniform_diracs_probability walshTarget

variable [MeasurableSingletonClass (Matrix.unitaryGroup (Fin 4) ℂ)]

/-- Integration against the Walsh law is the normalized finite sum over all samples. -/
theorem integral_walshEnsemble (f : Matrix.unitaryGroup (Fin 4) ℂ → ℂ) :
    (∫ v, f v ∂walshEnsemble) =
      (Fintype.card WalshSample : ℂ)⁻¹ * ∑ ω : WalshSample, f (walshTarget ω) := by
  rw [walshEnsemble, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast]

/-- The Kraus sum is the physical two-copy twirl integrated over the normalized Walsh law. -/
theorem walsh_twirl_measure (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    walshTwirl M = twoCopyTwirlMeasure walshEnsemble M := by
  ext i j
  unfold twoCopyTwirlMeasure
  rw [Matrix.of_apply, integral_walshEnsemble]
  exact scaled_kraus_entry _ _ _ _ _

omit [MeasurableSingletonClass (Matrix.unitaryGroup (Fin 4) ℂ)] in
private theorem walsh_choi_entry
    (T : MatrixMap (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ)
    (hT : ∀ M, T M = twoCopyTwirlMeasure walshEnsemble M)
    (x y : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :
    MatrixMap.choi_matrix T x y =
      ∫ v, twoCopyVector v x * star (twoCopyVector v y) ∂walshEnsemble := by
  change T (Matrix.single x.2 y.2 1) x.1 y.1 = _
  rw [hT]
  unfold twoCopyTwirlMeasure
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro v
  simp [twoCopyVector, Matrix.mul_apply, Matrix.single, ite_and]

/-- The Walsh second-moment Choi matrix has zero entries whenever either
the row pair or the column pair changes as an unordered pair with repetitions. -/
theorem walsh_choi_off_block
    (x y : (Fin 4 × Fin 4) × (Fin 4 × Fin 4))
    (h : ¬ (x.1 = y.1 ∨ x.1 = (y.1.2, y.1.1)) ∨
      ¬ (x.2 = y.2 ∨ x.2 = (y.2.2, y.2.1))) :
    MatrixMap.choi_matrix walshTwirl x y = 0 := by
  rw [walsh_choi_entry _ walsh_twirl_measure, integral_walshEnsemble,
    sample_correlation_sum x y h, mul_zero]

/-- Every diagonal of the Walsh second-moment Choi matrix is one sixteenth. -/
theorem walsh_choi_diagonal
    (x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :
    MatrixMap.choi_matrix walshTwirl x x = 1 / 16 := by
  have h (ω : WalshSample) : ‖twoCopyVector (walshTarget ω) x‖ = 1 / 4 := by
    norm_num [twoCopyVector, Matrix.kroneckerMap_apply, norm_mul, walsh_target_norm]
  have hValue (ω : WalshSample) :
      twoCopyVector (walshTarget ω) x * star (twoCopyVector (walshTarget ω) x) = 1 / 16 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    norm_num
  rw [walsh_choi_entry _ walsh_twirl_measure, integral_walshEnsemble]
  simp only [hValue, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero (α := WalshSample))),
    one_mul]

/-- In a block with distinct rows and columns, reversing only the column
pair gives the Choi coefficient minus one forty-eighth. -/
theorem walsh_choi_crossed (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) :
    MatrixMap.choi_matrix walshTwirl ((a, b), (c, d)) ((a, b), (d, c)) = -1 / 48 := by
  rw [walsh_choi_entry _ walsh_twirl_measure, integral_walshEnsemble,
    crossed_sample_correlation_sum _ _ _ _ hab hcd, walsh_sample_card]
  norm_num

omit [MeasurableSpace (Matrix.unitaryGroup (Fin 4) ℂ)]
  [MeasurableSingletonClass (Matrix.unitaryGroup (Fin 4) ℂ)] in
private theorem vector_swap_both (v : Matrix.unitaryGroup (Fin 4) ℂ)
    (a b c d : Index) :
    twoCopyVector v ((b, a), (d, c)) = twoCopyVector v ((a, b), (c, d)) := by
  simp only [twoCopyVector, Matrix.kroneckerMap_apply, mul_comm]

/-- Reversing both index pairs of one Choi coordinate gives the same column. -/
theorem walsh_choi_swap_both (x : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) (a b c d : Fin 4) :
    MatrixMap.choi_matrix walshTwirl x ((b, a), (d, c)) =
      MatrixMap.choi_matrix walshTwirl x ((a, b), (c, d)) := by
  simp_rw [walsh_choi_entry _ walsh_twirl_measure, vector_swap_both]

/-- With a repeated row, reversing the column pair preserves the diagonal Choi entry. -/
theorem walsh_choi_crossed_repeated_row (a c d : Fin 4) :
    MatrixMap.choi_matrix walshTwirl ((a, a), (c, d)) ((a, a), (d, c)) = 1 / 16 := by
  rw [walsh_choi_swap_both, walsh_choi_diagonal]

/-- With a repeated column, reversing the row pair preserves the diagonal Choi entry. -/
theorem walsh_choi_crossed_repeated_col (a b c : Fin 4) :
    MatrixMap.choi_matrix walshTwirl ((a, b), (c, c)) ((b, a), (c, c)) = 1 / 16 := by
  rw [walsh_choi_swap_both, walsh_choi_diagonal]

/-- The exact entries of the finite Walsh Choi matrix in ordered pair coordinates. -/
theorem walsh_choi_formula (x y : (Fin 4 × Fin 4) × (Fin 4 × Fin 4)) :
    MatrixMap.choi_matrix walshTwirl x y =
      if (x.1 = y.1 ∨ x.1 = y.1.swap) ∧ (x.2 = y.2 ∨ x.2 = y.2.swap) then
        if x.1.1 = x.1.2 ∨ x.2.1 = x.2.2 ∨ x = y ∨ (x.1 = y.1.swap ∧ x.2 = y.2.swap)
          then 1 / 16 else -1 / 48
      else 0 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨e, f⟩, ⟨g, h⟩⟩ := y
  by_cases hr : (a, b) = (e, f) ∨ (a, b) = (f, e)
  · by_cases hc : (c, d) = (g, h) ∨ (c, d) = (h, g)
    · simp only [Prod.swap_prod_mk, hr, hc, true_and, ite_true]
      rcases hr with hr | hr <;> rcases hc with hc | hc
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        simp [walsh_choi_diagonal]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        by_cases hab : a = b
        · subst b
          simp [walsh_choi_crossed_repeated_row]
        · by_cases hcd : c = d
          · subst d
            simp [walsh_choi_diagonal]
          · simp [hab, hcd, walsh_choi_crossed]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        rw [walsh_choi_swap_both _ a b d c]
        by_cases hab : a = b
        · subst b
          simp [walsh_choi_crossed_repeated_row]
        · by_cases hcd : c = d
          · subst d
            simp [walsh_choi_diagonal]
          · simp [hab, hcd, walsh_choi_crossed]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        rw [walsh_choi_swap_both]
        simp [walsh_choi_diagonal]
    · simpa only [Prod.swap_prod_mk, hc, and_false, ite_false] using
        walsh_choi_off_block ((a, b), (c, d)) ((e, f), (g, h)) (.inr hc)
  · simpa only [Prod.swap_prod_mk, hr, false_and, ite_false] using
      walsh_choi_off_block ((a, b), (c, d)) ((e, f), (g, h)) (.inl hr)

/-- The chosen two-qubit cost has zero gradient variance under the actual
finite Walsh ensemble. -/
theorem walsh_ensemble_variance_zero :
    let g := fun v => deriv (fun t => twoQubitFlatCost t v) 0
    (∫ v, (g v)^2 ∂walshEnsemble) - (∫ v, g v ∂walshEnsemble)^2 = 0 := by
  apply two_qubit_flat_variance_zero
  unfold walshEnsemble
  refine Measure.ae_smul_measure ?_ _
  rw [ae_finsetSum_measure_iff]
  intro ω _
  rw [ae_dirac_eq]
  change ‖(walshTarget ω : Matrix Index Index ℂ) 0 0‖ =
    ‖(walshTarget ω : Matrix Index Index ℂ) 1 0‖
  rw [walsh_target_norm, walsh_target_norm]

end Measure

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
