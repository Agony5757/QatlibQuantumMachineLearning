module

public import QatlibQuantumMachineLearning.Papers.ScramblerGrad.HaarTwoCopyMixing

/-! Matrix entries of operators invariant under every two-copy unitary. -/

@[expose] public section

set_option autoImplicit false

namespace QatlibQuantumMachineLearning.Papers.ScramblerGrad

open scoped Matrix Kronecker

variable {N : Type*} [DecidableEq N]

private def phaseEntry (a i : N) : ℂ :=
  if i = a then Complex.I else 1

private def phaseUnitary [Fintype N] (a : N) : Matrix.unitaryGroup N ℂ :=
  ⟨Matrix.diagonal (phaseEntry a), Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : i = a <;> simp [phaseEntry, hi, Complex.I_mul_I])⟩

private def multiplicity (a : N) (i : N × N) : ℕ :=
  (if i.1 = a then 1 else 0) + (if i.2 = a then 1 else 0)

private theorem phase_product (a : N) (i : N × N) :
    phaseEntry a i.1 * phaseEntry a i.2 = Complex.I ^ multiplicity a i := by
  by_cases h₁ : i.1 = a <;> by_cases h₂ : i.2 = a <;>
    simp [phaseEntry, multiplicity, h₁, h₂, pow_two]

private theorem multiplicity_le_two (a : N) (i : N × N) : multiplicity a i ≤ 2 := by
  unfold multiplicity
  split <;> split <;> decide

private theorem eq_of_phase_power {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    (h : Complex.I ^ a = Complex.I ^ b) : a = b := by
  have hValue := congrArg (fun z : ℂ => z.re + 2 * z.im) h
  interval_cases a <;> interval_cases b <;> try rfl
  all_goals norm_num [pow_two, Complex.I_mul_I] at hValue

private theorem pair_eq_or_swap {i j : N × N}
    (h : ∀ a, multiplicity a i = multiplicity a j) : j = i ∨ j = i.swap := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  change (c,d) = (a,b) ∨ (c,d) = (b,a)
  by_cases hca : c = a
  · subst c
    have hb := h b
    by_cases hdb : d = b
    · exact Or.inl (by rw [hdb])
    · simp only [multiplicity, hdb, ↓reduceIte] at hb
      omega
  · have ha := h a
    by_cases hda : d = a
    · subst d
      have hb := h b
      by_cases hcb : c = b
      · exact Or.inr (by rw [hcb])
      · simp only [multiplicity, hcb, ↓reduceIte] at hb
        omega
    · simp [multiplicity, hca, hda] at ha

variable [Fintype N]

private theorem invariant_entry_support (T : Matrix (N × N) (N × N) ℂ)
    (hFixed : ∀ u, twoCopyConjugate u T = T) (i j : N × N)
    (h : T i j ≠ 0) : j = i ∨ j = i.swap := by
  apply pair_eq_or_swap
  intro a
  let U := phaseUnitary a
  let W := (U : Matrix N N ℂ) ⊗ₖ (U : Matrix N N ℂ)
  have hW : W ∈ unitary (Matrix (N × N) (N × N) ℂ) :=
    Matrix.kronecker_mem_unitary U.property U.property
  have hComm : Commute W T := (commute_unitary_iff_star_right_conjugate hW).2 (hFixed U)
  have hEntry := congrArg (fun M : Matrix (N × N) (N × N) ℂ => M i j) hComm.eq
  change (W * T) i j = (T * W) i j at hEntry
  change ((Matrix.diagonal (phaseEntry a) ⊗ₖ Matrix.diagonal (phaseEntry a)) * T) i j =
    (T * (Matrix.diagonal (phaseEntry a) ⊗ₖ Matrix.diagonal (phaseEntry a))) i j at hEntry
  rw [Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm (T i j)] at hEntry
  apply eq_of_phase_power (multiplicity_le_two a i) (multiplicity_le_two a j)
  rw [← phase_product, ← phase_product]
  exact mul_right_cancel₀ h hEntry

private def twoCopyPermutationUnitary (σ : Equiv.Perm N) : Matrix.unitaryGroup N ℂ :=
  ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]
    simp)⟩

private def pairPerm (σ : Equiv.Perm N) : Equiv.Perm (N × N) := σ.prodCongr σ

omit [Fintype N] in
private theorem tensor_permutation (σ : Equiv.Perm N) :
    (σ.permMatrix ℂ) ⊗ₖ (σ.permMatrix ℂ) = (pairPerm σ).permMatrix ℂ := by
  ext i j
  change ((σ.toPEquiv.toMatrix : Matrix N N ℂ) ⊗ₖ
    (σ.toPEquiv.toMatrix : Matrix N N ℂ)) i j =
      (σ.prodCongr σ).toPEquiv.toMatrix i j
  simp only [Matrix.kroneckerMap_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some, Equiv.prodCongr_apply, Prod.ext_iff]
  split <;> split <;> simp_all

private theorem invariant_permute (T : Matrix (N × N) (N × N) ℂ)
    (hFixed : ∀ u, twoCopyConjugate u T = T) (σ : Equiv.Perm N) (i j : N × N) :
    T ((σ.prodCongr σ) i) ((σ.prodCongr σ) j) = T i j := by
  have h := congrArg (fun M : Matrix (N × N) (N × N) ℂ => M i j)
    (hFixed (twoCopyPermutationUnitary σ))
  let W := (σ.permMatrix ℂ) ⊗ₖ (σ.permMatrix ℂ)
  change (W * T * W.conjTranspose) i j = T i j at h
  dsimp only [W] at h
  rw [tensor_permutation, Matrix.conjTranspose_permMatrix] at h
  change (((pairPerm σ).toPEquiv.toMatrix : Matrix (N × N) (N × N) ℂ) * T *
    (((pairPerm σ)⁻¹).toPEquiv.toMatrix : Matrix (N × N) (N × N) ℂ)) i j =
      T i j at h
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at h
  simpa only [Matrix.submatrix_apply, id_eq, Equiv.Perm.inv_def, Equiv.symm_symm, pairPerm] using h

omit [Fintype N] in
private theorem exists_pair_permutation {a b c d : N} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm N, σ a = c ∧ σ b = d := by
  let τ := Equiv.swap a c
  have hτa : τ a = c := Equiv.swap_apply_left _ _
  have hτb : τ b ≠ c := fun h => hab (τ.injective (hτa.trans h.symm))
  refine ⟨τ.trans (Equiv.swap (τ b) d), ?_, ?_⟩
  · change Equiv.swap (τ b) d (τ a) = c
    rw [hτa, Equiv.swap_apply_of_ne_of_ne hτb.symm hcd]
  · exact Equiv.swap_apply_left _ _

/-- A matrix fixed by every two-copy unitary conjugation lies in the linear
span of the identity and the swap of the two copies. -/
theorem two_copy_invariant_decomposition (hDim : 1 < Fintype.card N)
    (T : Matrix (N × N) (N × N) ℂ) (hFixed : ∀ u, twoCopyConjugate u T = T) :
    ∃ α β : ℂ, T = α • 1 + β • (copySwap : Matrix (N × N) (N × N) ℂ) := by
  have : Nontrivial N := Fintype.one_lt_card_iff_nontrivial.mp hDim
  obtain ⟨a, b, hab⟩ := exists_pair_ne N
  let α := T (a, b) (a, b)
  let β := T (a, b) (b, a)
  have hZero {i j : N × N} (h₁ : j ≠ i) (h₂ : j ≠ i.swap) : T i j = 0 := by
    by_contra h
    exact (invariant_entry_support T hFixed i j h).elim h₁ h₂
  have hα {c d : N} (hcd : c ≠ d) : T (c, d) (c, d) = α := by
    obtain ⟨σ, hc, hd⟩ := exists_pair_permutation hab hcd
    simpa [hc, hd, α] using invariant_permute T hFixed σ (a, b) (a, b)
  have hβ {c d : N} (hcd : c ≠ d) : T (c, d) (d, c) = β := by
    obtain ⟨σ, hc, hd⟩ := exists_pair_permutation hab hcd
    simpa [hc, hd, β] using invariant_permute T hFixed σ (a, b) (b, a)
  have hRepeated : T (a, a) (a, a) = α + β := by
    rw [repeated_coefficient_eq_sum T a b hab hFixed]
    · rw [hβ hab.symm]
    · intro k hk
      exact hZero hk hk
    · intro k hk₁ hk₂
      exact hZero (Ne.symm hk₁) (by
        intro eq
        apply hk₂
        simpa using (congrArg Prod.swap eq).symm)
  refine ⟨α, β, ?_⟩
  ext i j
  have hSwap : i = j.swap ↔ j = i.swap := by
    constructor <;> intro h
    · simpa using (congrArg Prod.swap h).symm
    · simpa using (congrArg Prod.swap h).symm
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    copySwap, Matrix.of_apply, hSwap]
  rcases i with ⟨c, d⟩
  by_cases hI : j = (c,d)
  · subst j
    by_cases hcd : c = d
    · subst d
      have h := invariant_permute T hFixed (Equiv.swap a c) (a,a) (a,a)
      simpa [Equiv.swap_apply_left, hRepeated] using h
    · simpa [hcd] using hα hcd
  · by_cases hJ : j = (c,d).swap
    · subst j
      have hcd : c ≠ d := fun h => hI (by simp [h])
      have hne : (c,d) ≠ (d,c) := fun h => hcd (congrArg Prod.fst h)
      simpa [hne] using hβ hcd
    · have hne : j ≠ (d,c) := hJ
      simpa [Ne.symm hI, hne] using hZero hI hJ

end QatlibQuantumMachineLearning.Papers.ScramblerGrad
