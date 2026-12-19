/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Neural Quantum Support Vector Machines: the Hermitian quotient norm and the objectives

Formalization and theoretical audit of Simon and Radons, *On Neural Quantum Support Vector
Machines* (`arXiv:2308.08467v2`, 24 Nov 2023).

- **Feature space and `Γ` (`c001`, §2.3–2.4)**: a quantum feature map is
  `Φ(x) = U(x) |0⟩⟨0| U(x)†`, a Hermitian matrix, and `K(x, z) = Tr(Φ(x)†Φ(z)) =
  |⟨0|U(x)†U(z)|0⟩|²` is a symmetric positive semidefinite kernel with `K(x, x) = 1`. The RKHS of
  `K` is realized on the real Hermitian feature space through `Γ : M ↦ Tr(M†Φ(·))`, which is
  linear and onto with `‖Γ(M)‖ = inf{‖M'‖ : Γ M' = Γ M}`; the infimum is attained by the
  orthogonal projection of `M` onto `ker(Γ)^⊥`, so `‖Γ(M)‖ ≤ ‖M‖` with equality exactly for
  `M ⊥ ker(Γ)`.
- **Objectives (`c002`, Eqs. (2) and (3))**: for `λ ≥ 0` the infimum over `(f, θ)` of the
  regularized hinge objective in the RKHS equals the infimum over `(M, θ)` of the objective with
  the Frobenius regularizer `λ‖M‖²/2`, the hinge terms agreeing because they depend on `f` only
  through `f(F_θ(x_i))`.
- **Decision function (`c003`, §2.3, §3 Figure 1, Algorithms 1–3)**: `Φ(x) = U(x)|0⟩⟨0|U(x)†`
  is Hermitian with trace one, the quantum kernel
  `K(x, z) = Tr(Φ(x)†Φ(z)) = |⟨0|U(x)†U(z)|0⟩|²` is symmetric with unit diagonal and positive
  semidefinite, `Σ_{i,j} c_i c_j K(w_i, w_j) = Σ_{k,l} |(Σ_i c_i Φ(w_i))_{kl}|²`; the Pegasos
  decision function is the pairing of the input embedding with the normalized kernel sum of the
  stored or recomputed embeddings, which on the Hermitian feature space is the trace evaluation
  of the Hermitian matrix `Σ_s c_s Φ(w_s)`.
- **The RKHS as a span (§2.4)**: the range of `Γ` consists exactly of the finite linear
  combinations of the sections `K(z, ·) = ⟨Φ z, Φ ·⟩`, because `Γ` vanishes on the orthogonal
  complement of the span of the feature vectors.
- **Alignment denominators (`c004`, Algorithms 3–4)**: the batch denominators
  `Σ_{i,j∈A} K_{ij}²` are at least `|A|` because `K(z, z) = 1`, and with nonnegative
  coefficients the weighted sums `Σ_{i,j∈A} α_iα_j` and `Σ_{i,j∈A} α_iα_jK_{ij}²` vanish exactly
  when all `α_i` vanish; this is the only degenerate case of the alignment fractions.

The derivations of the training algorithms themselves are referred to [SR23] by the paper and are
not part of this module; SPSA gradient estimation and training convergence have no claim here.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.NeuralQSVM23

open scoped RealInnerProductSpace

/-! ## Section 1: The map `Γ`, the quotient norm and the minimum-norm representative -/

section Abstract

variable {X V Θ : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `Γ : M ↦ (x ↦ ⟨M, Φ x⟩)` realizes functions on the data as pairings with the feature map
(§2.4: `Γ(M) = Tr(M†Φ(·))` on the Hermitian feature space). -/
def gamma (Φ : X → V) : V →ₗ[ℝ] X → ℝ where
  toFun M x := ⟪M, Φ x⟫
  map_add' _ _ := funext fun _ => inner_add_left _ _ _
  map_smul' c M := funext fun _ => by
    rw [real_inner_smul_left]
    rfl

@[simp] lemma gamma_apply (Φ : X → V) (M : V) (x : X) : gamma Φ M x = ⟪M, Φ x⟫ := rfl

/-- The quotient norm of §2.4: `‖f‖ = inf{‖M‖ | Γ M = f}`. -/
noncomputable def quotNorm (Φ : X → V) (f : X → ℝ) : ℝ :=
  sInf {n : ℝ | ∃ M : V, gamma Φ M = f ∧ ‖M‖ = n}

lemma bddBelow_quotNormSet (Φ : X → V) (f : X → ℝ) :
    BddBelow {n : ℝ | ∃ M : V, gamma Φ M = f ∧ ‖M‖ = n} :=
  ⟨0, by rintro _ ⟨M, _, rfl⟩; exact norm_nonneg M⟩

/-- The norm of any representative bounds the quotient norm from above. -/
lemma quotNorm_le (Φ : X → V) (M : V) : quotNorm Φ (gamma Φ M) ≤ ‖M‖ :=
  csInf_le (bddBelow_quotNormSet Φ _) ⟨M, rfl, rfl⟩

/-- Any lower bound of the norms of all representatives bounds the quotient norm from below. -/
lemma le_quotNorm (Φ : X → V) {f : X → ℝ} (hf : f ∈ LinearMap.range (gamma Φ)) {a : ℝ}
    (h : ∀ M, gamma Φ M = f → a ≤ ‖M‖) : a ≤ quotNorm Φ f := by
  obtain ⟨M₀, hM₀⟩ := LinearMap.mem_range.1 hf
  have hne : ∃ x : ℝ, ∃ M : V, gamma Φ M = f ∧ ‖M‖ = x := ⟨‖M₀‖, M₀, hM₀, rfl⟩
  refine le_csInf hne fun _ hb => ?_
  obtain ⟨M, hM, rfl⟩ := hb
  exact h M hM

variable [FiniteDimensional ℝ V]

/-- The minimum-norm representative of `Γ M` is the orthogonal projection of `M` onto
`ker(Γ)^⊥`; it represents `Γ M`, has norm at most `‖M‖`, and its norm is the quotient norm. -/
theorem quotNorm_eq_projection (Φ : X → V) (M : V) :
    gamma Φ ((LinearMap.ker (gamma Φ))ᗮ.starProjection M) = gamma Φ M ∧
      ‖(LinearMap.ker (gamma Φ))ᗮ.starProjection M‖ ≤ ‖M‖ ∧
      quotNorm Φ (gamma Φ M) = ‖(LinearMap.ker (gamma Φ))ᗮ.starProjection M‖ := by
  set K : Submodule ℝ V := LinearMap.ker (gamma Φ) with hKdef
  have hK : Kᗮᗮ = K := K.orthogonal_orthogonal
  have hKmem : ∀ v : V, v ∈ K ↔ v ∈ Kᗮᗮ := fun v => by rw [hK]
  have hres : M - Kᗮ.starProjection M ∈ K := by
    rw [hKmem]
    exact Kᗮ.sub_starProjection_mem_orthogonal M
  have hrep : gamma Φ (Kᗮ.starProjection M) = gamma Φ M := by
    have h0 : gamma Φ (M - Kᗮ.starProjection M) = 0 := LinearMap.mem_ker.2 hres
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0 |>.symm
  refine ⟨hrep, Kᗮ.norm_starProjection_apply_le M, ?_⟩
  apply le_antisymm
  · rw [← hrep]
    exact quotNorm_le Φ (Kᗮ.starProjection M)
  · refine le_quotNorm Φ (LinearMap.mem_range.2 ⟨M, rfl⟩) fun M' hM' => ?_
    have hd : gamma Φ (M' - M) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.2 hM'
    have hdiff : M' - M ∈ K := LinearMap.mem_ker.2 hd
    have hz : Kᗮ.starProjection (M' - M) = 0 := by
      rw [K.starProjection_orthogonal_val, K.starProjection_eq_self_iff.2 hdiff, sub_self]
    have hpro : Kᗮ.starProjection M' = Kᗮ.starProjection M := by
      have h := map_sub (Kᗮ.starProjection) M' M
      rw [hz] at h
      exact sub_eq_zero.mp h.symm
    calc ‖Kᗮ.starProjection M‖ = ‖Kᗮ.starProjection M'‖ := by rw [hpro]
      _ ≤ ‖M'‖ := Kᗮ.norm_starProjection_apply_le M'

/-- Equality `‖Γ(M)‖ = ‖M‖` holds exactly for `M ⊥ ker(Γ)` (§2.4). -/
theorem quotNorm_eq_iff (Φ : X → V) (M : V) :
    quotNorm Φ (gamma Φ M) = ‖M‖ ↔ M ∈ (LinearMap.ker (gamma Φ))ᗮ := by
  obtain ⟨hrep, hle, heq⟩ := quotNorm_eq_projection Φ M
  have hP : (LinearMap.ker (gamma Φ))ᗮ.starProjection M ∈ (LinearMap.ker (gamma Φ))ᗮ :=
    (LinearMap.ker (gamma Φ))ᗮ.starProjection_apply_mem M
  constructor
  · intro h
    have hres : M - (LinearMap.ker (gamma Φ))ᗮ.starProjection M ∈ LinearMap.ker (gamma Φ) := by
      have h := (LinearMap.ker (gamma Φ))ᗮ.sub_starProjection_mem_orthogonal M
      rw [Submodule.orthogonal_orthogonal] at h
      exact h
    have hinner : ⟪(LinearMap.ker (gamma Φ))ᗮ.starProjection M,
        M - (LinearMap.ker (gamma Φ))ᗮ.starProjection M⟫ = 0 :=
      ((LinearMap.ker (gamma Φ)).mem_orthogonal' _).1 hP _ hres
    have hsum : (LinearMap.ker (gamma Φ))ᗮ.starProjection M +
        (M - (LinearMap.ker (gamma Φ))ᗮ.starProjection M) = M := by
      rw [add_comm, sub_add_cancel]
    have hsq : ‖(LinearMap.ker (gamma Φ))ᗮ.starProjection M +
        (M - (LinearMap.ker (gamma Φ))ᗮ.starProjection M)‖ ^ 2 =
        ‖(LinearMap.ker (gamma Φ))ᗮ.starProjection M‖ ^ 2 +
        ‖M - (LinearMap.ker (gamma Φ))ᗮ.starProjection M‖ ^ 2 := by
      rw [norm_add_sq_real, hinner, mul_zero, add_zero]
    rw [hsum] at hsq
    rw [heq] at h
    rw [h] at hsq
    have h0 : ‖M - (LinearMap.ker (gamma Φ))ᗮ.starProjection M‖ ^ 2 = 0 := by linarith
    have hM : M = (LinearMap.ker (gamma Φ))ᗮ.starProjection M :=
      sub_eq_zero.mp (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
    rw [hM]
    exact hP
  · intro h
    rw [heq, (LinearMap.ker (gamma Φ))ᗮ.starProjection_eq_self_iff.2 h]

/-- The quotient norm is nonnegative on the range of `Γ`. -/
lemma quotNorm_nonneg (Φ : X → V) (M : V) : 0 ≤ quotNorm Φ (gamma Φ M) := by
  rw [(quotNorm_eq_projection Φ M).2.2]
  exact norm_nonneg _

/-- Every function in the range of `Γ` has a representative of exactly the quotient norm. -/
lemma exists_quotNorm_representative (Φ : X → V) {f : X → ℝ}
    (hf : f ∈ LinearMap.range (gamma Φ)) :
    ∃ M : V, gamma Φ M = f ∧ quotNorm Φ f = ‖M‖ := by
  obtain ⟨M, rfl⟩ := LinearMap.mem_range.1 hf
  exact ⟨(LinearMap.ker (gamma Φ))ᗮ.starProjection M, (quotNorm_eq_projection Φ M).1,
    (quotNorm_eq_projection Φ M).2.2⟩

/-- **The RKHS is the span of the kernel sections (§2.4)**: a function lies in the range of `Γ`
exactly when it is a finite linear combination of the sections `K(z, ·) = ⟨Φ z, Φ ·⟩`. -/
theorem range_gamma_eq_span (Φ : X → V) {f : X → ℝ} :
    f ∈ LinearMap.range (gamma Φ) ↔
      ∃ (s : Finset X) (α : X → ℝ), f = ∑ z ∈ s, α z • gamma Φ (Φ z) := by
  have hmemS : ∀ x, Φ x ∈ Submodule.span ℝ (Set.range Φ) := fun x =>
    Submodule.subset_span ⟨x, rfl⟩
  constructor
  · intro hf
    obtain ⟨M, rfl⟩ := LinearMap.mem_range.1 hf
    have hzero : ∀ x, ⟪M - (Submodule.span ℝ (Set.range Φ)).starProjection M, Φ x⟫ = 0 :=
      fun x => (Submodule.mem_orthogonal' (Submodule.span ℝ (Set.range Φ)) _).1
        ((Submodule.span ℝ (Set.range Φ)).sub_starProjection_mem_orthogonal M) (Φ x) (hmemS x)
    have hres : gamma Φ (M - (Submodule.span ℝ (Set.range Φ)).starProjection M) = 0 := by
      funext x
      simp only [gamma_apply, Pi.zero_apply]
      exact hzero x
    have hrep : gamma Φ M = gamma Φ ((Submodule.span ℝ (Set.range Φ)).starProjection M) := by
      rw [map_sub] at hres
      exact sub_eq_zero.mp hres
    obtain ⟨l, hl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      ((Submodule.span ℝ (Set.range Φ)).starProjection_apply_mem M)
    refine ⟨l.support, l, ?_⟩
    rw [hrep, ← hl]
    show gamma Φ (∑ z ∈ l.support, l z • Φ z) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ => map_smul _ _ _
  · rintro ⟨s, α, rfl⟩
    refine Submodule.sum_mem _ fun z _ => ?_
    exact Submodule.smul_mem _ _ (LinearMap.mem_range.2 ⟨Φ z, rfl⟩)

private lemma sInf_eq_of_forall {A B : Set ℝ} (hAB : ∀ a ∈ A, ∃ b ∈ B, b ≤ a)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, a = b) : sInf A = sInf B := by
  rcases Set.eq_empty_or_nonempty A with hAempty | hAne
  · have hBempty : B = ∅ := Set.eq_empty_of_forall_notMem fun b hb => by
      obtain ⟨a, ha⟩ := hBA b hb
      exact absurd ha (by rw [hAempty]; simp)
    rw [hAempty, hBempty]
  · obtain ⟨a₀, ha₀⟩ := id hAne
    have hBne : B.Nonempty := by
      obtain ⟨b, hb, _⟩ := hAB a₀ ha₀
      exact ⟨b, hb⟩
    by_cases hA : BddBelow A
    · obtain ⟨c, hc⟩ := id hA
      have hB : BddBelow B := ⟨c, fun b hb => by
        obtain ⟨a, haA, rfl⟩ := hBA b hb
        exact hc haA⟩
      apply le_antisymm
      · refine le_csInf hBne fun b hb => ?_
        obtain ⟨a, haA, rfl⟩ := hBA b hb
        exact csInf_le hA haA
      · refine le_csInf hAne fun a ha => ?_
        obtain ⟨b, hb, hle⟩ := hAB a ha
        exact (csInf_le hB hb).trans hle
    · have hBnb : ¬ BddBelow B := by
        intro hB
        obtain ⟨c, hc⟩ := id hB
        apply hA
        refine ⟨c, fun a ha => ?_⟩
        obtain ⟨b, hb, hle⟩ := hAB a ha
        exact (hc hb).trans hle
      exact (Real.sInf_of_not_bddBelow hA).trans (Real.sInf_of_not_bddBelow hBnb).symm

/-- **Objectives coincide (`c002`, Eqs. (2) and (3))**: for `λ ≥ 0` and any loss depending on
`f` only through its values, the infimum of `λ‖f‖²/2 + J(f, θ)` over the RKHS and the shared
parameters equals the infimum of `λ‖M‖²/2 + J(Γ M, θ)` over the feature space and `θ`. -/
theorem objectives_coincide (Φ : X → V) {lam : ℝ} (hlam : 0 ≤ lam) (J : (X → ℝ) → Θ → ℝ) :
    sInf {lam / 2 * ‖M‖ ^ 2 + J (gamma Φ M) θ | (M : V) (θ : Θ)} =
      sInf {lam / 2 * quotNorm Φ f ^ 2 + J f θ | (f ∈ LinearMap.range (gamma Φ)) (θ : Θ)} := by
  apply sInf_eq_of_forall
  · rintro _ ⟨M, θ, rfl⟩
    refine ⟨_, Set.mem_ofPred.2 ⟨gamma Φ M, LinearMap.mem_range.2 ⟨M, rfl⟩, θ, rfl⟩, ?_⟩
    have h1 : quotNorm Φ (gamma Φ M) ≤ ‖M‖ := quotNorm_le Φ M
    have h2 : quotNorm Φ (gamma Φ M) ^ 2 ≤ ‖M‖ ^ 2 :=
      (sq_le_sq₀ (quotNorm_nonneg Φ M) (norm_nonneg M)).2 h1
    have h3 : lam / 2 * quotNorm Φ (gamma Φ M) ^ 2 ≤ lam / 2 * ‖M‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  · rintro _ ⟨f, hf, θ, rfl⟩
    obtain ⟨M, hM, hN⟩ := exists_quotNorm_representative Φ hf
    exact ⟨_, Set.mem_ofPred.2 ⟨M, θ, rfl⟩, by rw [hM, hN]⟩

end Abstract

/-! ## Section 2: The quantum kernel and its feature map -/

section Quantum

variable {X : Type*} {d t : ℕ} [NeZero d]

/-- The matrix unit `|0⟩⟨0|`. -/
def e00 : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => if i = 0 then if j = 0 then 1 else 0 else 0

/-- Quantum feature map `Φ(x) = U(x) |0⟩⟨0| U(x)†` (§2.3), as the rank-one matrix of the first
column of `U(x)`. -/
def qFeature (U : X → Matrix (Fin d) (Fin d) ℂ) (x : X) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i k => U x i 0 * star (U x k 0)

/-- Quantum kernel `K(x, z) = |⟨0|U(x)†U(z)|0⟩|²` (§2.3). -/
def qKernel (U : X → Matrix (Fin d) (Fin d) ℂ) (x z : X) : ℝ :=
  Complex.normSq ((Matrix.conjTranspose (U x) * U z) 0 0)

@[simp] lemma qFeature_apply (U : X → Matrix (Fin d) (Fin d) ℂ) (x : X) (i k : Fin d) :
    qFeature U x i k = U x i 0 * star (U x k 0) := rfl

/-- The overlap `⟨0|U(x)†U(z)|0⟩ = ∑_i conj(U(x)_{i0}) U(z)_{i0}`. -/
lemma overlap_apply (U : X → Matrix (Fin d) (Fin d) ℂ) (x z : X) :
    (Matrix.conjTranspose (U x) * U z) 0 0 = ∑ i, star (U x i 0) * U z i 0 := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply]

lemma qFeature_eq (U : X → Matrix (Fin d) (Fin d) ℂ) (x : X) :
    U x * e00 * Matrix.conjTranspose (U x) = qFeature U x := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, e00, Matrix.of_apply, qFeature_apply]
  simp

/-- The feature map takes values in the Hermitian matrices `M_N` (§2.3). -/
lemma qFeature_hermitian (U : X → Matrix (Fin d) (Fin d) ℂ) (x : X) :
    Matrix.conjTranspose (qFeature U x) = qFeature U x := by
  ext i k
  simp only [Matrix.conjTranspose_apply, qFeature_apply, star_mul, star_star]

/-- For unitary `U(x)` the feature map is the rank-one projection onto the first column of
`U(x)`, so it has trace one (§2.3). -/
lemma qFeature_trace (U : X → Matrix (Fin d) (Fin d) ℂ)
    (hu : ∀ x, U x ∈ Matrix.unitaryGroup (Fin d) ℂ) (x : X) :
    Matrix.trace (qFeature U x) = 1 := by
  have h : star (U x) * U x = 1 := Matrix.mem_unitaryGroup_iff'.1 (hu x)
  have h00 : (Matrix.conjTranspose (U x) * U x) 0 0 = 1 := by
    rw [show Matrix.conjTranspose (U x) = star (U x) from rfl, h]
    simp
  rw [← h00, overlap_apply]
  simp only [Matrix.trace, Matrix.diag_apply, qFeature_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma qKernel_self (U : X → Matrix (Fin d) (Fin d) ℂ)
    (hu : ∀ x, U x ∈ Matrix.unitaryGroup (Fin d) ℂ) (x : X) : qKernel U x x = 1 := by
  have h : star (U x) * U x = 1 := Matrix.mem_unitaryGroup_iff'.1 (hu x)
  have h00 : (Matrix.conjTranspose (U x) * U x) 0 0 = 1 := by
    rw [show Matrix.conjTranspose (U x) = star (U x) from rfl, h]
    simp
  simp [qKernel, h00]

lemma qKernel_symm (U : X → Matrix (Fin d) (Fin d) ℂ) (x z : X) :
    qKernel U x z = qKernel U z x := by
  have h : (Matrix.conjTranspose (U x) * U z) 0 0 = star ((Matrix.conjTranspose (U z) * U x) 0 0) := by
    rw [overlap_apply, overlap_apply, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_star, mul_comm]
  simp only [qKernel, h, Complex.star_def, Complex.normSq_conj]

lemma qKernel_nonneg (U : X → Matrix (Fin d) (Fin d) ℂ) (x z : X) : 0 ≤ qKernel U x z :=
  Complex.normSq_nonneg _

/-- Trace evaluation of the feature map equals the kernel (§2.3). -/
theorem qKernel_eq_trace (U : X → Matrix (Fin d) (Fin d) ℂ) (x z : X) :
    (Matrix.trace (Matrix.conjTranspose (qFeature U x) * qFeature U z)).re = qKernel U x z := by
  have htrace : Matrix.trace (Matrix.conjTranspose (qFeature U x) * qFeature U z) =
      (∑ k, star (U x k 0) * U z k 0) * (∑ i, U x i 0 * star (U z i 0)) := by
    show (∑ i, ∑ k, star (U x k 0 * star (U x i 0)) * (U z k 0 * star (U z i 0))) = _
    rw [Finset.sum_mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_star]
    ring
  rw [htrace]
  have h2 : (∑ i, U x i 0 * star (U z i 0)) = star (∑ i, star (U x i 0) * U z i 0) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_star, mul_comm]
  have hcc : (∑ k, star (U x k 0) * U z k 0) * (∑ i, U x i 0 * star (U z i 0)) =
      ((Complex.normSq ((Matrix.conjTranspose (U x) * U z) 0 0) : ℝ) : ℂ) := by
    rw [overlap_apply, h2, Complex.star_def, Complex.mul_conj]
  rw [hcc]
  exact Complex.ofReal_re _

private lemma sum4_comm {M : Type*} [AddCommMonoid M] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : ι → ι → κ → κ → M) :
    ∑ i, ∑ j, ∑ k, ∑ l, R i j k l = ∑ k, ∑ l, ∑ i, ∑ j, R i j k l := by
  calc ∑ i, ∑ j, ∑ k, ∑ l, R i j k l
      = ∑ i, ∑ j, ∑ p : κ × κ, R i j p.1 p.2 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact (Fintype.sum_prod_type (fun p => R i j p.1 p.2)).symm
    _ = ∑ p : ι × ι, ∑ q : κ × κ, R p.1 p.2 q.1 q.2 :=
      (Fintype.sum_prod_type (fun p : ι × ι => ∑ q : κ × κ, R p.1 p.2 q.1 q.2)).symm
    _ = ∑ q : κ × κ, ∑ p : ι × ι, R p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = ∑ k, ∑ l, ∑ p : ι × ι, R p.1 p.2 k l :=
      Fintype.sum_prod_type (fun q : κ × κ => ∑ p : ι × ι, R p.1 p.2 q.1 q.2)
    _ = ∑ k, ∑ l, ∑ i, ∑ j, R i j k l := by
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        exact Fintype.sum_prod_type (fun p : ι × ι => R p.1 p.2 k l)

/-- **The quantum kernel is positive semidefinite (§2.3)**: for real coefficients and points,
`Σ_{i,j} c_i c_j K(w_i, w_j) = Σ_{k,l} |Σ_i c_i conj(U(w_i)_{k0}) U(w_i)_{l0}|²`, the squared
Frobenius norm of the Hermitian matrix `Σ_i c_i Φ(w_i)`; in particular it is nonnegative. -/
theorem qKernel_psd (U : X → Matrix (Fin d) (Fin d) ℂ) (c : Fin t → ℝ) (w : Fin t → X) :
    ∑ i, ∑ j, c i * c j * qKernel U (w i) (w j) =
      ∑ k, ∑ l, Complex.normSq
        (∑ i, ((c i : ℝ) : ℂ) * star (U (w i) k 0) * U (w i) l 0) := by
  have hns : ∀ z : ℂ, ((Complex.normSq z : ℝ) : ℂ) = z * star z := fun z => by
    simpa using (Complex.mul_conj z).symm
  have hsreal : ∀ r : ℝ, star ((r : ℝ) : ℂ) = ((r : ℝ) : ℂ) := fun r => by simp
  have hker : ∀ i j : Fin t, ((qKernel U (w i) (w j) : ℝ) : ℂ) =
      (∑ k, star (U (w i) k 0) * U (w j) k 0) * (∑ l, U (w i) l 0 * star (U (w j) l 0)) := by
    intro i j
    rw [qKernel, overlap_apply, hns]
    have h2 : star (∑ k, star (U (w i) k 0) * U (w j) k 0) =
        ∑ l, U (w i) l 0 * star (U (w j) l 0) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_mul, star_star, mul_comm]
    rw [h2]
  have hstar : ∀ k l, star (∑ i, ((c i : ℝ) : ℂ) * star (U (w i) k 0) * U (w i) l 0) =
      ∑ i, ((c i : ℝ) : ℂ) * U (w i) k 0 * star (U (w i) l 0) := by
    intro k l
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_mul, star_star, hsreal]
    ring
  have h1 : ∀ i j, ((c i : ℝ) : ℂ) * ((c j : ℝ) : ℂ) *
        ((∑ k, star (U (w i) k 0) * U (w j) k 0) * (∑ l, U (w i) l 0 * star (U (w j) l 0))) =
      ∑ k, ∑ l, (((c i : ℝ) : ℂ) * star (U (w i) k 0) * U (w i) l 0) *
        (((c j : ℝ) : ℂ) * U (w j) k 0 * star (U (w j) l 0)) := by
    intro i j
    rw [Finset.sum_mul_sum (s := (Finset.univ : Finset (Fin d))) (t := (Finset.univ : Finset (Fin d)))]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hcast : ((∑ i, ∑ j, c i * c j * qKernel U (w i) (w j) : ℝ) : ℂ) =
      ∑ i, ∑ j, ((c i : ℝ) : ℂ) * ((c j : ℝ) : ℂ) * ((qKernel U (w i) (w j) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  have hR : ((∑ k, ∑ l, Complex.normSq (∑ i, ((c i : ℝ) : ℂ) * star (U (w i) k 0) * U (w i) l 0) :
      ℝ) : ℂ) =
      ∑ k, ∑ l, (∑ i, ((c i : ℝ) : ℂ) * star (U (w i) k 0) * U (w i) l 0) *
        (∑ i, ((c i : ℝ) : ℂ) * U (w i) k 0 * star (U (w i) l 0)) := by
    simp only [Complex.ofReal_sum, hns, hstar]
  apply Complex.ofReal_inj.1
  rw [hcast, hR]
  simp only [hker, h1]
  rw [sum4_comm (ι := Fin t) (κ := Fin d)]
  simp only [Finset.sum_mul_sum]

end Quantum

/-! ## Section 3: Decision functions, stored and recomputed embeddings -/

section Decision

variable {X V : Type*} {t : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The decision function of Algorithms 1-3 is the pairing of the normalized kernel sum of the
embeddings with the feature map of the input, which is the trace evaluation of the Hermitian
matrix `Σ_s c_s Φ(w_s)` on the Hermitian feature space (`c003`). -/
theorem decision_eq_pairing (Φ : X → V) (c : Fin t → ℝ) (w : Fin t → X) (z : X) :
    gamma Φ (∑ s, c s • Φ (w s)) z = ∑ s, c s * ⟪Φ (w s), Φ z⟫ := by
  simp only [gamma_apply, sum_inner, real_inner_smul_left]

/-- Stored embeddings `w_s = F_{θ_s}(x_{i_s})` (Algorithm 1) and recomputed embeddings
`w_j = F_{θ_t}(x_j)` (Algorithms 2 and 3) enter the decision function only through the matrix
`Σ_s c_s Φ(w_s)`; the identity above holds for every choice of embeddings. -/
lemma decision_stored_eq_recomputed (Φ : X → V) (c : Fin t → ℝ) (w w' : Fin t → X)
    (h : ∀ s, w s = w' s) (z : X) :
    gamma Φ (∑ s, c s • Φ (w s)) z = gamma Φ (∑ s, c s • Φ (w' s)) z := by
  rw [Finset.sum_congr rfl fun s _ => by rw [h s]]

end Decision

/-! ## Section 4: The alignment denominators of Algorithms 3 and 4 -/

section Alignment

variable {k : ℕ} {X : Type*}

/-- **Batch denominator of Algorithm 4 (`c004`)**: `Σ_{i,j∈A} K(w_i, w_j)² ≥ |A|` for any kernel
with unit diagonal, so `√(k Σ K²) ≥ k > 0` and the alignment is always well-defined. -/
theorem batch_kernel_sq_ge (K : X → X → ℝ) (w : Fin k → X) (hdiag : ∀ z, K z z = 1) :
    (k : ℝ) ≤ ∑ i, ∑ j, (K (w i) (w j)) ^ 2 := by
  have h1 : ∑ i, (K (w i) (w i)) ^ 2 ≤ ∑ i, ∑ j, (K (w i) (w j)) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (fun j _ => sq_nonneg (K (w i) (w j))) (Finset.mem_univ i)
  have h2 : ∑ i, (K (w i) (w i)) ^ 2 = (k : ℝ) := by simp [hdiag]
  rw [← h2]
  exact h1

/-- With nonnegative coefficients, `Σ_{i,j∈A} α_iα_j = (Σ_i α_i)²` vanishes exactly when every
`α_i` vanishes. -/
theorem sum_alpha_alpha_zero_iff (α : Fin k → ℝ) (hα : ∀ i, 0 ≤ α i) :
    ∑ i, ∑ j, α i * α j = 0 ↔ ∀ i, α i = 0 := by
  have h1 : ∑ i, ∑ j, α i * α j = (∑ i, α i) ^ 2 := by
    rw [sq, Fintype.sum_mul_sum]
  rw [h1]
  constructor
  · intro h
    have h0 : ∑ i, α i = 0 := sq_eq_zero_iff.1 h
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hα i).1 h0 i (Finset.mem_univ i)
  · intro h
    simp [h]

/-- **Weighted batch denominator of Algorithm 3 (`c004`)**: with nonnegative coefficients and a
kernel with unit diagonal, `Σ_{i,j∈A} α_iα_jK_{ij}² = 0` exactly when all `α_i = 0`; hence the
only degenerate case of the alignment fraction is the one replaced by `0` in the paper. -/
theorem weighted_kernel_sq_zero_iff (K : X → X → ℝ) (w : Fin k → X) (α : Fin k → ℝ)
    (hα : ∀ i, 0 ≤ α i) (hdiag : ∀ z, K z z = 1) :
    ∑ i, ∑ j, α i * α j * (K (w i) (w j)) ^ 2 = 0 ↔ ∀ i, α i = 0 := by
  have hnn : ∀ i j, 0 ≤ α i * α j * (K (w i) (w j)) ^ 2 := fun i j =>
    mul_nonneg (mul_nonneg (hα i) (hα j)) (sq_nonneg _)
  have hsum : ∀ i, 0 ≤ ∑ j, α i * α j * (K (w i) (w j)) ^ 2 := fun i =>
    Finset.sum_nonneg fun j _ => hnn i j
  constructor
  · intro h
    have hi : ∀ i, ∑ j, α i * α j * (K (w i) (w j)) ^ 2 = 0 := fun i =>
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => hsum i).1 h i (Finset.mem_univ i))
    intro i
    have hii : α i * α i * (K (w i) (w i)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).1 (hi i) i (Finset.mem_univ i)
    rw [hdiag, one_pow, mul_one] at hii
    exact mul_self_eq_zero.1 hii
  · intro h
    simp [h]

end Alignment

end QatlibQuantumMachineLearning.Papers.NeuralQSVM23
