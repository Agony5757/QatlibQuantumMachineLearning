module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Alternating Layered Ansatzes and Projected Quantum Kernels — 2-Design Moments

Formalizes the unitary 1-design and 2-design Haar moment calculus, exact global projected quantum
kernel mean and variance, last-layer alternating layered ansatz (ALA) variance reduction,
unified local purity twirl recursion, and linear projected quantum kernel cross-covariance
analysis for:

* Yudai Suzuki and Muyuan Li,
  *Effect of alternating layered ansatzes on trainability of projected quantum kernel*,
  arXiv:2310.00361v1 (2023).

## Main Results
* `lemma1_oneDesign_trace` (Appendix A Lemma 1, Eq. (17))
* `lemma2_twoDesign_singleTrace` (Appendix A Lemma 2, Eq. (18))
* `lemma3_twoDesign_prodTrace` (Appendix A Lemma 3, Eq. (19))
* `lemma4_localOneDesign_partialTrace` (Appendix A Lemma 4, Eqs. (20)–(21))
* `local_projKernel_mean` (Proposition 1 Eq. (9) & Theorem 1 Eq. (11), Appendix B Eqs. (25), (32))
* `local_twirl_projKernel_sq` (Appendix B Eqs. (26), (28), (36)–(37))
* `local_twirl_purity_general` & `local_twirl_purity_equal_split` (Unified `(d₁, d₂)` purity twirl
  covering Eqs. (29), (40)–(42))
* `local_twirl_purity_invariance` (Appendix B Eqs. (38)–(39))
* `proposition1_global_exact_mean_var` (Proposition 1 Eqs. (9)–(10) & Eq. (31))
* `ala_lastLayer_mean_and_var_reduction` (Theorem 1 Eq. (11) & Appendix B Eqs. (32)–(33), (43)–(44))
* `linearPQK_sameBlock_disjoint_cov_zero` & `linearPQK_diffBlock_cov_zero` (Appendix B.3 Eqs. (53), (55))
* `erratum_eq54_sameBlock_cov_ne_var` (Confirmed erratum `e001`: for disjoint qubit subsystems
  inside the same last-layer 2-design block, `Cov = 0 ≠ 3/100 = Var`, refuting Appendix B.3 Eq. (54))
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.AltLayProjK23

open scoped BigOperators Matrix

/-! ### 1. Partial Traces, Lifted Local Unitaries, and Projected Quantum Kernels -/

/-- Partial trace over the right subsystem `β` of an operator on `α × β`. -/
def partialTraceRight {α β : Type*} [Fintype β]
    (A : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun a₁ a₂ => ∑ b : β, A (a₁, b) (a₂, b)

/-- Partial trace over the left subsystem `α` of an operator on `α × β`. -/
def partialTraceLeft {α β : Type*} [Fintype α]
    (A : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun b₁ b₂ => ∑ a : α, A (a, b₁) (a, b₂)

/-- Lift a local operator `W` on `α` to `W ⊗ I_β` on `α × β`. -/
def liftLeft {α : Type*} (β : Type*) [DecidableEq β]
    (W : Matrix α α ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => if p.2 = q.2 then W p.1 q.1 else 0

/-- Lift a local operator `W` on `β` to `I_α ⊗ W` on `α × β`. -/
def liftRight (α : Type*) {β : Type*} [DecidableEq α]
    (W : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => if p.1 = q.1 then W p.2 q.2 else 0

/-- Slice of an operator `A` on `α × β` at fixed right indices `(b₁, b₂)`, yielding an operator on `α`. -/
def blockSlice {α β : Type*} (A : Matrix (α × β) (α × β) ℂ) (b₁ b₂ : β) : Matrix α α ℂ :=
  fun a₁ a₂ => A (a₁, b₁) (a₂, b₂)

/-- Single-subsystem projected quantum kernel `k_PQ^(κ)(ρ, σ) = Tr[Tr_β(ρ) Tr_β(σ)]` (Eqs. (8), (24)). -/
def projKernel {α β : Type*} [Fintype α] [Fintype β]
    (ρ σ : Matrix (α × β) (α × β) ℂ) : ℂ :=
  (partialTraceRight ρ * partialTraceRight σ).trace

/-- Purity `Tr[ρ²]` of a matrix `ρ`. -/
def purity {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) : ℂ :=
  (ρ * ρ).trace

private lemma trace_partialTraceRight {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix (α × β) (α × β) ℂ) :
    (partialTraceRight A).trace = A.trace := by
  simp [Matrix.trace, Matrix.diag, partialTraceRight, Fintype.sum_prod_type]

private lemma trace_partialTraceLeft {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix (α × β) (α × β) ℂ) :
    (partialTraceLeft A).trace = A.trace := by
  simp [Matrix.trace, Matrix.diag, partialTraceLeft, Fintype.sum_prod_type_right]

private lemma liftLeft_conj_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α α ℂ) (A : Matrix (α × β) (α × β) ℂ) (a₁ a₂ : α) (b₁ b₂ : β) :
    (liftLeft β W * A * (liftLeft β W).conjTranspose) (a₁, b₁) (a₂, b₂) =
      (W * blockSlice A b₁ b₂ * W.conjTranspose) a₁ a₂ := by
  have h1 : ∀ (a : α) (b : β), (liftLeft β W * A) (a, b₁) (a, b) = (liftLeft β W * A) (a, b₁) (a, b) :=
    fun _ _ => rfl
  simp only [Matrix.mul_apply, liftLeft, Matrix.conjTranspose_apply, blockSlice,
    Fintype.sum_prod_type]
  have hL : ∀ (x : α) (y : β),
      (∑ x₁ : α, ∑ y₁ : β, (if b₁ = y₁ then W a₁ x₁ else 0) * A (x₁, y₁) (x, y)) =
        ∑ x₁ : α, W a₁ x₁ * A (x₁, b₁) (x, y) := by
    intro x y
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    simp [ite_mul]
  simp_rw [hL]
  have hR : ∀ (x : α),
      (∑ y : β, (∑ x₁ : α, W a₁ x₁ * A (x₁, b₁) (x, y)) * star (if b₂ = y then W a₂ x else 0)) =
        (∑ x₁ : α, W a₁ x₁ * A (x₁, b₁) (x, b₂)) * star (W a₂ x) := by
    intro x
    have : ∀ y : β, star (if b₂ = y then W a₂ x else 0) = if b₂ = y then star (W a₂ x) else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [this]
    simp [mul_ite]
  simp_rw [hR]

/-- Lift a matrix `A` on `α` to `α × Unit`. -/
private def unitLift {α : Type*} (A : Matrix α α ℂ) : Matrix (α × Unit) (α × Unit) ℂ :=
  fun x y => A x.1 y.1

private lemma unitLift_mul {α : Type*} [Fintype α] (A B : Matrix α α ℂ) :
    unitLift A * unitLift B = unitLift (A * B) := by
  ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
  simp [unitLift, Matrix.mul_apply, Fintype.sum_prod_type]

private lemma unitLift_conjTranspose {α : Type*} (A : Matrix α α ℂ) :
    (unitLift A).conjTranspose = unitLift A.conjTranspose := by
  ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩; rfl

private lemma unitLift_trace {α : Type*} [Fintype α] (A : Matrix α α ℂ) :
    (unitLift A).trace = A.trace := by
  simp [unitLift, Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

private lemma sum_ofReal_eq_one {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    ∑ i, (p i : ℂ) = 1 := by
  calc
    ∑ i, (p i : ℂ) = ((∑ i, p i : ℝ) : ℂ) := (map_sum Complex.ofRealHom p Finset.univ).symm
    _ = 1 := by rw [hp]; norm_num

private lemma four_way_split (p₁ p₂ q₁ q₂ : Prop) [Decidable p₁] [Decidable p₂]
    [Decidable q₁] [Decidable q₂] (d x : ℂ) :
    (((if p₁ ∧ q₁ then (1 : ℂ) else 0) + (if p₂ ∧ q₂ then (1 : ℂ) else 0)) / (d ^ 2 - 1) -
      ((if p₁ ∧ q₂ then (1 : ℂ) else 0) + (if p₂ ∧ q₁ then (1 : ℂ) else 0)) / (d * (d ^ 2 - 1))) * x =
    (if p₁ then (1 : ℂ) else 0) / (d ^ 2 - 1) * ((if q₁ then (1 : ℂ) else 0) * x) +
      (if p₂ then (1 : ℂ) else 0) / (d ^ 2 - 1) * ((if q₂ then (1 : ℂ) else 0) * x) -
      ((if p₁ then (1 : ℂ) else 0) / (d * (d ^ 2 - 1)) * ((if q₂ then (1 : ℂ) else 0) * x) +
        (if p₂ then (1 : ℂ) else 0) / (d * (d ^ 2 - 1)) * ((if q₁ then (1 : ℂ) else 0) * x)) := by
  by_cases hp1 : p₁ <;> by_cases hp2 : p₂ <;> by_cases hq1 : q₁ <;> by_cases hq2 : q₂ <;>
    simp [hp1, hp2, hq1, hq2, div_eq_mul_inv] <;> ring

private lemma two_way_split (p₁ p₂ : Prop) [Decidable p₁] [Decidable p₂] (a b d x : ℂ) :
    (((if p₁ then a else 0) + (if p₂ then b else 0)) / (d ^ 2 - 1) -
      ((if p₁ then b else 0) + (if p₂ then a else 0)) / (d * (d ^ 2 - 1))) * x =
    (a / (d ^ 2 - 1)) * ((if p₁ then (1 : ℂ) else 0) * x) +
      (b / (d ^ 2 - 1)) * ((if p₂ then (1 : ℂ) else 0) * x) -
      ((b / (d * (d ^ 2 - 1))) * ((if p₁ then (1 : ℂ) else 0) * x) +
        (a / (d * (d ^ 2 - 1))) * ((if p₂ then (1 : ℂ) else 0) * x)) := by
  by_cases hp1 : p₁ <;> by_cases hp2 : p₂ <;>
    simp [hp1, hp2, div_eq_mul_inv] <;> ring

private lemma two_way_recombine (p₁ p₂ : Prop) [Decidable p₁] [Decidable p₂] (a b d : ℂ) :
    (if p₁ then (1 : ℂ) else 0) / (d ^ 2 - 1) * a +
      (if p₂ then (1 : ℂ) else 0) / (d ^ 2 - 1) * b -
      ((if p₁ then (1 : ℂ) else 0) / (d * (d ^ 2 - 1)) * b +
        (if p₂ then (1 : ℂ) else 0) / (d * (d ^ 2 - 1)) * a) =
    ((if p₁ then a else 0) + (if p₂ then b else 0)) / (d ^ 2 - 1) -
      ((if p₁ then b else 0) + (if p₂ then a else 0)) / (d * (d ^ 2 - 1)) := by
  by_cases hp1 : p₁ <;> by_cases hp2 : p₂ <;>
    simp [hp1, hp2, div_eq_mul_inv] <;> ring

private lemma partialTraceRight_liftLeft_conj {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (W : Matrix α α ℂ) (A : Matrix (α × β) (α × β) ℂ) :
    partialTraceRight (liftLeft β W * A * (liftLeft β W).conjTranspose) =
      W * partialTraceRight A * W.conjTranspose := by
  ext a₁ a₂
  have h1 : partialTraceRight (liftLeft β W * A * (liftLeft β W).conjTranspose) a₁ a₂ =
      ∑ b : β, ∑ k : α, ∑ j : α, W a₁ j * A (j, b) (k, b) * star (W a₂ k) := by
    unfold partialTraceRight
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [liftLeft_conj_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockSlice, Finset.sum_mul]
  have h2 : (W * partialTraceRight A * W.conjTranspose) a₁ a₂ =
      ∑ k : α, ∑ j : α, ∑ b : β, W a₁ j * A (j, b) (k, b) * star (W a₂ k) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceRight, Finset.mul_sum,
      Finset.sum_mul]
  rw [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

private lemma trace_partialTraceRight_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix (α × β) (α × β) ℂ) (B : Matrix α α ℂ) :
    (partialTraceRight A * B).trace = (A * liftLeft β B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceRight, liftLeft,
    Fintype.sum_prod_type, Finset.sum_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]

private lemma trace_liftLeft {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (B : Matrix α α ℂ) :
    (liftLeft β B).trace = (Fintype.card β : ℂ) * B.trace := by
  simp only [Matrix.trace, Matrix.diag, liftLeft, Fintype.sum_prod_type, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

private lemma liftLeft_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (B C : Matrix α α ℂ) :
    liftLeft β B * liftLeft β C = liftLeft β (B * C) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.mul_apply, liftLeft, Fintype.sum_prod_type]
  by_cases h : b₁ = b₂
  · subst h
    simp [ite_mul, mul_ite]
  · simp [h, ite_mul, mul_ite]

private lemma liftRight_conj_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (W : Matrix β β ℂ) (A : Matrix (α × β) (α × β) ℂ) (a₁ a₂ : α) (b₁ b₂ : β) :
    (liftRight α W * A * (liftRight α W).conjTranspose) (a₁, b₁) (a₂, b₂) =
      ∑ x : β, (∑ y : β, W b₁ y * A (a₁, y) (a₂, x)) * star (W b₂ x) := by
  simp only [Matrix.mul_apply, liftRight, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hL : ∀ (x : α) (y : β),
      (∑ x₁ : α, ∑ y₁ : β, (if a₁ = x₁ then W b₁ y₁ else 0) * A (x₁, y₁) (x, y)) =
        ∑ y₁ : β, W b₁ y₁ * A (a₁, y₁) (x, y) := by
    intro x y
    have : ∀ x₁ : α,
        (∑ y₁ : β, (if a₁ = x₁ then W b₁ y₁ else 0) * A (x₁, y₁) (x, y)) =
          if a₁ = x₁ then ∑ y₁ : β, W b₁ y₁ * A (x₁, y₁) (x, y) else 0 := by
      intro x₁; split_ifs <;> simp
    simp_rw [this]
    simp
  simp_rw [hL]
  have hR : ∀ (x : α),
      (∑ y : β, (∑ y₁ : β, W b₁ y₁ * A (a₁, y₁) (x, y)) * star (if a₂ = x then W b₂ y else 0)) =
        if a₂ = x then ∑ y : β, (∑ y₁ : β, W b₁ y₁ * A (a₁, y₁) (x, y)) * star (W b₂ y) else 0 := by
    intro x; split_ifs <;> simp
  simp_rw [hR]
  simp

private lemma liftRight_conj_partialTraceRight {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {W : Matrix β β ℂ} (hW : W ∈ Matrix.unitaryGroup β ℂ)
    (A : Matrix (α × β) (α × β) ℂ) :
    partialTraceRight (liftRight α W * A * (liftRight α W).conjTranspose) = partialTraceRight A := by
  have hunit : W.conjTranspose * W = 1 := (Matrix.mem_unitaryGroup_iff').1 hW
  ext a₁ a₂
  simp only [partialTraceRight, liftRight_conj_apply]
  calc
    ∑ b : β, ∑ x : β, (∑ y : β, W b y * A (a₁, y) (a₂, x)) * star (W b x)
        = ∑ y : β, ∑ x : β, (∑ b : β, star (W b x) * W b y) * A (a₁, y) (a₂, x) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext x
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ y : β, ∑ x : β, (W.conjTranspose * W) x y * A (a₁, y) (a₂, x) := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    _ = ∑ b : β, A (a₁, b) (a₂, b) := by
          simp [hunit, Matrix.one_apply]

private lemma purity_conj_unitary {α : Type*} [Fintype α] [DecidableEq α]
    {W : Matrix α α ℂ} (hW : W ∈ Matrix.unitaryGroup α ℂ) (A : Matrix α α ℂ) :
    purity (W * A * W.conjTranspose) = purity A := by
  have hunit : W.conjTranspose * W = 1 := (Matrix.mem_unitaryGroup_iff').1 hW
  unfold purity
  calc
    (W * A * W.conjTranspose * (W * A * W.conjTranspose)).trace
        = (W * A * (W.conjTranspose * W) * A * W.conjTranspose).trace := by
          simp only [Matrix.mul_assoc]
    _ = (W * (A * A) * W.conjTranspose).trace := by
          rw [hunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (W.conjTranspose * W * (A * A)).trace := by
          rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = (A * A).trace := by rw [hunit, Matrix.one_mul]

/-- Appendix B.2.2 Eqs. (38)–(39): purity of a reduced density matrix `Tr_β[A]` is invariant
under conjugation by any unitary acting purely within the kept subsystem `α` (Eq. (38)) or
purely within the traced-out subsystem `β` (Eq. (39)). -/
theorem local_twirl_purity_invariance {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {Wα : Matrix α α ℂ} {Wβ : Matrix β β ℂ}
    (hWα : Wα ∈ Matrix.unitaryGroup α ℂ) (hWβ : Wβ ∈ Matrix.unitaryGroup β ℂ)
    (A : Matrix (α × β) (α × β) ℂ) :
    purity (partialTraceRight (liftLeft β Wα * A * (liftLeft β Wα).conjTranspose)) =
        purity (partialTraceRight A) ∧
    purity (partialTraceRight (liftRight α Wβ * A * (liftRight α Wβ).conjTranspose)) =
        purity (partialTraceRight A) := by
  refine ⟨?_, ?_⟩
  · rw [partialTraceRight_liftLeft_conj, purity_conj_unitary hWα]
  · rw [liftRight_conj_partialTraceRight hWβ]

/-! ### 2. Unitary 1-Design and 2-Design Ensembles (Appendix A, Eqs. (14)–(15)) -/

/-- A finite probability ensemble `(p, W)` of unitary matrices on `α` is a unitary 1-design
(Appendix A Eq. (14)). -/
structure IsUnitary1Design {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (p : ι → ℝ) (W : ι → Matrix α α ℂ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_one : ∑ i, p i = 1
  unitary : ∀ i, W i ∈ Matrix.unitaryGroup α ℂ
  moment1 : ∀ a b c d : α,
    ∑ i, (p i : ℂ) * W i a b * star (W i c d) =
      (if a = c ∧ b = d then (1 : ℂ) else 0) / (Fintype.card α : ℂ)

/-- A finite probability ensemble `(p, W)` of unitary matrices on `α` is a unitary 2-design
(Appendix A Eqs. (14)–(15)). -/
structure IsUnitary2Design {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (p : ι → ℝ) (W : ι → Matrix α α ℂ) : Prop extends IsUnitary1Design p W where
  card_ge_two : 2 ≤ Fintype.card α
  moment2 : ∀ i₁ j₁ l₁ k₁ i₂ j₂ l₂ k₂ : α,
    ∑ i, (p i : ℂ) * W i i₁ j₁ * star (W i l₁ k₁) * W i i₂ j₂ * star (W i l₂ k₂) =
      ((if i₁ = l₁ ∧ i₂ = l₂ ∧ j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0) +
        (if i₁ = l₂ ∧ i₂ = l₁ ∧ j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0)) /
          ((Fintype.card α : ℂ) ^ 2 - 1) -
      ((if i₁ = l₁ ∧ i₂ = l₂ ∧ j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0) +
        (if i₁ = l₂ ∧ i₂ = l₁ ∧ j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0)) /
          ((Fintype.card α : ℂ) * ((Fintype.card α : ℂ) ^ 2 - 1))

private lemma card_ne_zero_of_ge_two {α : Type*} [Fintype α] (h : 2 ≤ Fintype.card α) :
    (Fintype.card α : ℂ) ≠ 0 := by
  have hpos : (0 : ℕ) < Fintype.card α := lt_of_lt_of_le (by decide) h
  exact Nat.cast_ne_zero.2 (Nat.ne_of_gt hpos)

private lemma card_sq_sub_one_ne_zero {α : Type*} [Fintype α] (h : 2 ≤ Fintype.card α) :
    (Fintype.card α : ℂ) ^ 2 - 1 ≠ 0 := by
  have h2 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast h
  intro hzero
  have hre := congrArg Complex.re hzero
  have hre' : (Fintype.card α : ℝ) ^ 2 - 1 = 0 := by
    simpa [sq] using hre
  nlinarith

private lemma card_add_one_ne_zero {α : Type*} [Fintype α] (h : 2 ≤ Fintype.card α) :
    (Fintype.card α : ℂ) + 1 ≠ 0 := by
  have h2 : (2 : ℝ) ≤ (Fintype.card α : ℝ) := by exact_mod_cast h
  intro hzero
  have hre := congrArg Complex.re hzero
  simp at hre
  linarith

/-! ### 3. Master 1-Design and 2-Design Entrywise Twirl Identities -/

private lemma oneDesign_conj_entry {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {p : ι → ℝ} {W : ι → Matrix α α ℂ} (h1 : IsUnitary1Design p W)
    (A : Matrix α α ℂ) (a c : α) :
    ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose) a c =
      (if a = c then A.trace else 0) / (Fintype.card α : ℂ) := by
  calc
    ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose) a c
        = ∑ i, ∑ b : α, ∑ d : α, (p i : ℂ) * W i a b * star (W i c d) * A b d := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ b : α, ∑ d : α, (∑ i, (p i : ℂ) * W i a b * star (W i c d)) * A b d := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_mul]
    _ = ∑ b : α, ∑ d : α,
          ((if a = c ∧ b = d then (1 : ℂ) else 0) / (Fintype.card α : ℂ)) * A b d := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => by
            rw [h1.moment1 a b c d]
    _ = (if a = c then A.trace else 0) / (Fintype.card α : ℂ) := by
          by_cases hac : a = c
          · subst hac
            have hterm : ∀ b : α,
                (∑ d : α, ((if a = a ∧ b = d then (1 : ℂ) else 0) / (Fintype.card α : ℂ)) * A b d) =
                  A b b / (Fintype.card α : ℂ) := by
              intro b
              have : ∀ d : α, ((if a = a ∧ b = d then (1 : ℂ) else 0) / (Fintype.card α : ℂ)) * A b d =
                  if b = d then A b d / (Fintype.card α : ℂ) else 0 := by
                intro d; by_cases hbd : b = d <;> simp [hbd, div_eq_mul_inv, mul_comm]
              rw [Finset.sum_congr rfl fun d _ => this d, Finset.sum_ite_eq]
              simp
            rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_div]
            simp [Matrix.trace, Matrix.diag]
          · simp [hac]

private lemma twoDesign_conj_tensor_entry {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {p : ι → ℝ} {W : ι → Matrix α α ℂ} (h2 : IsUnitary2Design p W)
    (A C : Matrix α α ℂ) (i₁ l₁ i₂ l₂ : α) :
    ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose) i₁ l₁ *
        (W i * C * (W i).conjTranspose) i₂ l₂ =
      ((if i₁ = l₁ ∧ i₂ = l₂ then A.trace * C.trace else 0) +
        (if i₁ = l₂ ∧ i₂ = l₁ then (A * C).trace else 0)) /
          ((Fintype.card α : ℂ) ^ 2 - 1) -
      ((if i₁ = l₁ ∧ i₂ = l₂ then (A * C).trace else 0) +
        (if i₁ = l₂ ∧ i₂ = l₁ then A.trace * C.trace else 0)) /
          ((Fintype.card α : ℂ) * ((Fintype.card α : ℂ) ^ 2 - 1)) := by
  set d : ℂ := (Fintype.card α : ℂ)
  have hexpand :
      ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose) i₁ l₁ *
          (W i * C * (W i).conjTranspose) i₂ l₂ =
        ∑ j₁ : α, ∑ k₁ : α, ∑ j₂ : α, ∑ k₂ : α,
          (∑ i, (p i : ℂ) * W i i₁ j₁ * star (W i l₁ k₁) * W i i₂ j₂ * star (W i l₂ k₂)) *
            (A j₁ k₁ * C j₂ k₂) := by
    have hinner : ∀ i,
        (p i : ℂ) * (W i * A * (W i).conjTranspose) i₁ l₁ *
            (W i * C * (W i).conjTranspose) i₂ l₂ =
          ∑ j₁ : α, ∑ k₁ : α, ∑ j₂ : α, ∑ k₂ : α,
            ((p i : ℂ) * W i i₁ j₁ * star (W i l₁ k₁) * W i i₂ j₂ * star (W i l₂ k₂)) *
              (A j₁ k₁ * C j₂ k₂) := by
      intro i
      have hA : (W i * A * (W i).conjTranspose) i₁ l₁ =
          ∑ j₁ : α, ∑ k₁ : α, W i i₁ j₁ * star (W i l₁ k₁) * A j₁ k₁ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun k₁ _ => by ring
      have hC : (W i * C * (W i).conjTranspose) i₂ l₂ =
          ∑ j₂ : α, ∑ k₂ : α, W i i₂ j₂ * star (W i l₂ k₂) * C j₂ k₂ := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun k₂ _ => by ring
      rw [hA, hC]
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ => by rw [Finset.sum_mul]
  rw [hexpand]
  simp_rw [h2.moment2]
  have hsum_diag :
      ∑ j₁ : α, ∑ k₁ : α, ∑ j₂ : α, ∑ k₂ : α,
        (if j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂) =
        A.trace * C.trace := by
    have hinner : ∀ j₁ k₁ j₂ : α,
        (∑ k₂ : α, (if j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂)) =
          if j₁ = k₁ then A j₁ k₁ * C j₂ j₂ else 0 := by
      intro j₁ k₁ j₂
      by_cases h : j₁ = k₁
      · subst h
        have : ∀ k₂ : α, (if j₁ = j₁ ∧ j₂ = k₂ then (1 : ℂ) else 0) * (A j₁ j₁ * C j₂ k₂) =
            if j₂ = k₂ then A j₁ j₁ * C j₂ k₂ else 0 := by
          intro k₂; by_cases h2' : j₂ = k₂ <;> simp [h2']
        rw [Finset.sum_congr rfl fun k₂ _ => this k₂, Finset.sum_ite_eq]; simp
      · simp [h]
    simp_rw [hinner]
    have hinner2 : ∀ j₁ : α,
        (∑ k₁ : α, ∑ j₂ : α, if j₁ = k₁ then A j₁ k₁ * C j₂ j₂ else 0) =
          A j₁ j₁ * C.trace := by
      intro j₁
      have : ∀ k₁ : α, (∑ j₂ : α, if j₁ = k₁ then A j₁ k₁ * C j₂ j₂ else 0) =
          if j₁ = k₁ then A j₁ k₁ * C.trace else 0 := by
        intro k₁
        split_ifs
        · rw [← Finset.mul_sum]; rfl
        · simp
      rw [Finset.sum_congr rfl fun k₁ _ => this k₁, Finset.sum_ite_eq]; simp
    simp_rw [hinner2]
    rw [← Finset.sum_mul]; rfl
  have hsum_swap :
      ∑ j₁ : α, ∑ k₁ : α, ∑ j₂ : α, ∑ k₂ : α,
        (if j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂) =
        (A * C).trace := by
    have hinner : ∀ j₁ k₁ j₂ : α,
        (∑ k₂ : α, (if j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂)) =
          if j₂ = k₁ then A j₁ k₁ * C j₂ j₁ else 0 := by
      intro j₁ k₁ j₂
      by_cases h : j₂ = k₁
      · subst h
        have : ∀ k₂ : α, (if j₁ = k₂ ∧ j₂ = j₂ then (1 : ℂ) else 0) * (A j₁ j₂ * C j₂ k₂) =
            if j₁ = k₂ then A j₁ j₂ * C j₂ k₂ else 0 := by
          intro k₂; by_cases h2' : j₁ = k₂ <;> simp [h2']
        rw [Finset.sum_congr rfl fun k₂ _ => this k₂, Finset.sum_ite_eq]; simp
      · simp [h]
    simp_rw [hinner]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hsplit : ∀ j₁ k₁ j₂ k₂ : α,
      (((if i₁ = l₁ ∧ i₂ = l₂ ∧ j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0) +
          (if i₁ = l₂ ∧ i₂ = l₁ ∧ j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0)) / (d ^ 2 - 1) -
        ((if i₁ = l₁ ∧ i₂ = l₂ ∧ j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0) +
          (if i₁ = l₂ ∧ i₂ = l₁ ∧ j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0)) / (d * (d ^ 2 - 1))) *
          (A j₁ k₁ * C j₂ k₂) =
      (if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) / (d ^ 2 - 1) *
          ((if j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂)) +
        (if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) / (d ^ 2 - 1) *
          ((if j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂)) -
        ((if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) / (d * (d ^ 2 - 1)) *
            ((if j₁ = k₂ ∧ j₂ = k₁ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂)) +
          (if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) / (d * (d ^ 2 - 1)) *
            ((if j₁ = k₁ ∧ j₂ = k₂ then (1 : ℂ) else 0) * (A j₁ k₁ * C j₂ k₂))) := by
    intro j₁ k₁ j₂ k₂
    have ha1 : (i₁ = l₁ ∧ i₂ = l₂ ∧ j₁ = k₁ ∧ j₂ = k₂) ↔ (i₁ = l₁ ∧ i₂ = l₂) ∧ (j₁ = k₁ ∧ j₂ = k₂) := by tauto
    have ha2 : (i₁ = l₂ ∧ i₂ = l₁ ∧ j₁ = k₂ ∧ j₂ = k₁) ↔ (i₁ = l₂ ∧ i₂ = l₁) ∧ (j₁ = k₂ ∧ j₂ = k₁) := by tauto
    have ha3 : (i₁ = l₁ ∧ i₂ = l₂ ∧ j₁ = k₂ ∧ j₂ = k₁) ↔ (i₁ = l₁ ∧ i₂ = l₂) ∧ (j₁ = k₂ ∧ j₂ = k₁) := by tauto
    have ha4 : (i₁ = l₂ ∧ i₂ = l₁ ∧ j₁ = k₁ ∧ j₂ = k₂) ↔ (i₁ = l₂ ∧ i₂ = l₁) ∧ (j₁ = k₁ ∧ j₂ = k₂) := by tauto
    simp only [ha1, ha2, ha3, ha4]
    exact four_way_split _ _ _ _ d (A j₁ k₁ * C j₂ k₂)
  rw [Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun k₁ _ =>
    Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun k₂ _ => hsplit j₁ k₁ j₂ k₂]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum_diag, hsum_swap]
  exact two_way_recombine (i₁ = l₁ ∧ i₂ = l₂) (i₁ = l₂ ∧ i₂ = l₁) (A.trace * C.trace) (A * C).trace d

/-! ### 4. Appendix A Lemmas 1–4 (Eqs. (17)–(21)) -/

/-- Appendix A Lemma 1 (Eq. (17)): 1-design average of `Tr[W A W† B]`. -/
theorem lemma1_oneDesign_trace {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {p : ι → ℝ} {W : ι → Matrix α α ℂ} (h1 : IsUnitary1Design p W)
    (A B : Matrix α α ℂ) :
    ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose * B).trace =
      A.trace * B.trace / (Fintype.card α : ℂ) := by
  have hrew :
      ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose * B).trace =
        ∑ a : α, ∑ c : α,
          (∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose) a c) * B c a := by
    have htr : ∀ i,
        (p i : ℂ) * (W i * A * (W i).conjTranspose * B).trace =
          ∑ a : α, ∑ c : α,
            ((p i : ℂ) * (W i * A * (W i).conjTranspose) a c) * B c a := by
      intro i
      rw [Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (p i : ℂ) * ∑ c : α, (W i * A * (W i).conjTranspose) a c * B c a = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp_rw [htr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
  rw [hrew]
  simp_rw [oneDesign_conj_entry h1 A]
  have hinner : ∀ a : α,
      (∑ c : α, ((if a = c then A.trace else 0) / (Fintype.card α : ℂ)) * B c a) =
        A.trace * B a a / (Fintype.card α : ℂ) := by
    intro a
    have : ∀ c : α, ((if a = c then A.trace else 0) / (Fintype.card α : ℂ)) * B c a =
        if a = c then A.trace * B c a / (Fintype.card α : ℂ) else 0 := by
      intro c; split_ifs <;> simp [div_mul_eq_mul_div]
    simp_rw [this]
    simp
  simp_rw [hinner]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  rfl

/-- Appendix A Lemma 2 (Eq. (18)): 2-design average of `Tr[W A W† B W C W† D]`. -/
theorem lemma2_twoDesign_singleTrace {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {p : ι → ℝ} {W : ι → Matrix α α ℂ} (h2 : IsUnitary2Design p W)
    (A B C D : Matrix α α ℂ) :
    ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose * B * W i * C * (W i).conjTranspose * D).trace =
      (A.trace * C.trace * (B * D).trace + (A * C).trace * B.trace * D.trace) /
          ((Fintype.card α : ℂ) ^ 2 - 1) -
      (A.trace * B.trace * C.trace * D.trace + (A * C).trace * (B * D).trace) /
          ((Fintype.card α : ℂ) * ((Fintype.card α : ℂ) ^ 2 - 1)) := by
  set d : ℂ := (Fintype.card α : ℂ)
  have hrew :
      ∑ i, (p i : ℂ) *
          (W i * A * (W i).conjTranspose * B * W i * C * (W i).conjTranspose * D).trace =
        ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
          (∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose) i₁ l₁ *
              (W i * C * (W i).conjTranspose) i₂ l₂) * (B l₁ i₂ * D l₂ i₁) := by
    have htr : ∀ i,
        (p i : ℂ) *
            (W i * A * (W i).conjTranspose * B * W i * C * (W i).conjTranspose * D).trace =
          ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
            ((p i : ℂ) * (W i * A * (W i).conjTranspose) i₁ l₁ *
                (W i * C * (W i).conjTranspose) i₂ l₂) * (B l₁ i₂ * D l₂ i₁) := by
      intro i
      have hassoc :
          W i * A * (W i).conjTranspose * B * W i * C * (W i).conjTranspose * D =
            ((W i * A * (W i).conjTranspose) * B) * ((W i * C * (W i).conjTranspose) * D) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.trace, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      have hexp1 :
          ((W i * A * (W i).conjTranspose * B) * (W i * C * (W i).conjTranspose * D)).diag i₁ =
            ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
              ((W i * A * (W i).conjTranspose) i₁ l₁ * (W i * C * (W i).conjTranspose) i₂ l₂) *
                (B l₁ i₂ * D l₂ i₁) := by
        set X : Matrix α α ℂ := W i * A * (W i).conjTranspose
        set Y : Matrix α α ℂ := W i * C * (W i).conjTranspose
        change ((X * B) * (Y * D)) i₁ i₁ =
          ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α, (X i₁ l₁ * Y i₂ l₂) * (B l₁ i₂ * D l₂ i₁)
        rw [Matrix.mul_apply]
        have hstep : ∀ i₂ : α,
            (X * B) i₁ i₂ * (Y * D) i₂ i₁ =
              ∑ l₁ : α, ∑ l₂ : α, (X i₁ l₁ * Y i₂ l₂) * (B l₁ i₂ * D l₂ i₁) := by
          intro i₂
          rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l₂ _ => by ring
        rw [Finset.sum_congr rfl fun i₂ _ => hstep i₂, Finset.sum_comm]
      rw [hexp1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ => by ring
    simp_rw [htr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ => by rw [Finset.sum_mul]
  rw [hrew]
  simp_rw [twoDesign_conj_tensor_entry h2 A C]
  have hBD :
      ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
        (if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁) =
        (B * D).trace := by
    have hinner : ∀ i₁ l₁ i₂ : α,
        (∑ l₂ : α, (if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁)) =
          if i₁ = l₁ then B l₁ i₂ * D i₂ i₁ else 0 := by
      intro i₁ l₁ i₂
      by_cases h : i₁ = l₁
      · subst h
        have : ∀ l₂ : α, (if i₁ = i₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B i₁ i₂ * D l₂ i₁) =
            if i₂ = l₂ then B i₁ i₂ * D l₂ i₁ else 0 := by
          intro l₂; by_cases h2' : i₂ = l₂ <;> simp [h2']
        rw [Finset.sum_congr rfl fun l₂ _ => this l₂, Finset.sum_ite_eq]; simp
      · simp [h]
    simp_rw [hinner]
    have hinner2 : ∀ i₁ : α,
        (∑ l₁ : α, ∑ i₂ : α, if i₁ = l₁ then B l₁ i₂ * D i₂ i₁ else 0) =
          (B * D) i₁ i₁ := by
      intro i₁
      have : ∀ l₁ : α, (∑ i₂ : α, if i₁ = l₁ then B l₁ i₂ * D i₂ i₁ else 0) =
          if i₁ = l₁ then (B * D) l₁ i₁ else 0 := by
        intro l₁; split_ifs <;> simp [Matrix.mul_apply]
      rw [Finset.sum_congr rfl fun l₁ _ => this l₁, Finset.sum_ite_eq]; simp
    simp_rw [hinner2]; rfl
  have hB_D :
      ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
        (if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁) =
        B.trace * D.trace := by
    have hinner : ∀ i₁ l₁ i₂ : α,
        (∑ l₂ : α, (if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁)) =
          if i₂ = l₁ then B l₁ i₂ * D i₁ i₁ else 0 := by
      intro i₁ l₁ i₂
      by_cases h : i₂ = l₁
      · subst h
        have : ∀ l₂ : α, (if i₁ = l₂ ∧ i₂ = i₂ then (1 : ℂ) else 0) * (B i₂ i₂ * D l₂ i₁) =
            if i₁ = l₂ then B i₂ i₂ * D l₂ i₁ else 0 := by
          intro l₂; by_cases h2' : i₁ = l₂ <;> simp [h2']
        rw [Finset.sum_congr rfl fun l₂ _ => this l₂, Finset.sum_ite_eq]; simp
      · simp [h]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    rw [← Finset.mul_sum]; rfl
  have hsplit : ∀ i₁ l₁ i₂ l₂ : α,
      (((if i₁ = l₁ ∧ i₂ = l₂ then A.trace * C.trace else 0) +
          (if i₁ = l₂ ∧ i₂ = l₁ then (A * C).trace else 0)) / (d ^ 2 - 1) -
        ((if i₁ = l₁ ∧ i₂ = l₂ then (A * C).trace else 0) +
          (if i₁ = l₂ ∧ i₂ = l₁ then A.trace * C.trace else 0)) / (d * (d ^ 2 - 1))) *
          (B l₁ i₂ * D l₂ i₁) =
      (A.trace * C.trace / (d ^ 2 - 1)) *
          ((if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁)) +
        ((A * C).trace / (d ^ 2 - 1)) *
          ((if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁)) -
        (((A * C).trace / (d * (d ^ 2 - 1))) *
            ((if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁)) +
          (A.trace * C.trace / (d * (d ^ 2 - 1))) *
            ((if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₂ * D l₂ i₁))) := by
    intro i₁ l₁ i₂ l₂
    exact two_way_split (i₁ = l₁ ∧ i₂ = l₂) (i₁ = l₂ ∧ i₂ = l₁)
      (A.trace * C.trace) (A * C).trace d (B l₁ i₂ * D l₂ i₁)
  rw [Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun l₁ _ =>
    Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun l₂ _ => hsplit i₁ l₁ i₂ l₂]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hBD, hB_D]
  ring

/-- Appendix A Lemma 3 (Eq. (19)): 2-design average of `Tr[W A W† B] Tr[W C W† D]`. -/
theorem lemma3_twoDesign_prodTrace {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {p : ι → ℝ} {W : ι → Matrix α α ℂ} (h2 : IsUnitary2Design p W)
    (A B C D : Matrix α α ℂ) :
    ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose * B).trace *
        (W i * C * (W i).conjTranspose * D).trace =
      (A.trace * B.trace * C.trace * D.trace + (A * C).trace * (B * D).trace) /
          ((Fintype.card α : ℂ) ^ 2 - 1) -
      (A.trace * C.trace * (B * D).trace + (A * C).trace * B.trace * D.trace) /
          ((Fintype.card α : ℂ) * ((Fintype.card α : ℂ) ^ 2 - 1)) := by
  set d : ℂ := (Fintype.card α : ℂ)
  have hrew :
      ∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose * B).trace *
          (W i * C * (W i).conjTranspose * D).trace =
        ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
          (∑ i, (p i : ℂ) * (W i * A * (W i).conjTranspose) i₁ l₁ *
              (W i * C * (W i).conjTranspose) i₂ l₂) * (B l₁ i₁ * D l₂ i₂) := by
    have htr : ∀ i,
        (p i : ℂ) * (W i * A * (W i).conjTranspose * B).trace *
            (W i * C * (W i).conjTranspose * D).trace =
          ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
            ((p i : ℂ) * (W i * A * (W i).conjTranspose) i₁ l₁ *
                (W i * C * (W i).conjTranspose) i₂ l₂) * (B l₁ i₁ * D l₂ i₂) := by
      intro i
      have h1 : (W i * A * (W i).conjTranspose * B).trace =
          ∑ i₁ : α, ∑ l₁ : α, (W i * A * (W i).conjTranspose) i₁ l₁ * B l₁ i₁ := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      have h2' : (W i * C * (W i).conjTranspose * D).trace =
          ∑ i₂ : α, ∑ l₂ : α, (W i * C * (W i).conjTranspose) i₂ l₂ * D l₂ i₂ := by
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      rw [h1, h2']
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      conv_lhs => arg 1; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l₂ _ => by ring
    simp_rw [htr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₂ _ => by rw [Finset.sum_mul]
  rw [hrew]
  simp_rw [twoDesign_conj_tensor_entry h2 A C]
  have hB_D :
      ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
        (if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂) =
        B.trace * D.trace := by
    have hinner : ∀ i₁ l₁ i₂ : α,
        (∑ l₂ : α, (if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂)) =
          if i₁ = l₁ then B l₁ i₁ * D i₂ i₂ else 0 := by
      intro i₁ l₁ i₂
      by_cases h : i₁ = l₁
      · subst h
        have : ∀ l₂ : α, (if i₁ = i₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B i₁ i₁ * D l₂ i₂) =
            if i₂ = l₂ then B i₁ i₁ * D l₂ i₂ else 0 := by
          intro l₂; by_cases h2' : i₂ = l₂ <;> simp [h2']
        rw [Finset.sum_congr rfl fun l₂ _ => this l₂, Finset.sum_ite_eq]; simp
      · simp [h]
    simp_rw [hinner]
    have hinner2 : ∀ i₁ : α,
        (∑ l₁ : α, ∑ i₂ : α, if i₁ = l₁ then B l₁ i₁ * D i₂ i₂ else 0) =
          B i₁ i₁ * D.trace := by
      intro i₁
      have : ∀ l₁ : α, (∑ i₂ : α, if i₁ = l₁ then B l₁ i₁ * D i₂ i₂ else 0) =
          if i₁ = l₁ then B l₁ i₁ * D.trace else 0 := by
        intro l₁
        split_ifs
        · rw [← Finset.mul_sum]; rfl
        · simp
      rw [Finset.sum_congr rfl fun l₁ _ => this l₁, Finset.sum_ite_eq]; simp
    simp_rw [hinner2]
    rw [← Finset.sum_mul]; rfl
  have hBD :
      ∑ i₁ : α, ∑ l₁ : α, ∑ i₂ : α, ∑ l₂ : α,
        (if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂) =
        (B * D).trace := by
    have hinner : ∀ i₁ l₁ i₂ : α,
        (∑ l₂ : α, (if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂)) =
          if i₂ = l₁ then B l₁ i₁ * D i₁ i₂ else 0 := by
      intro i₁ l₁ i₂
      by_cases h : i₂ = l₁
      · subst h
        have : ∀ l₂ : α, (if i₁ = l₂ ∧ i₂ = i₂ then (1 : ℂ) else 0) * (B i₂ i₁ * D l₂ i₂) =
            if i₁ = l₂ then B i₂ i₁ * D l₂ i₂ else 0 := by
          intro l₂; by_cases h2' : i₁ = l₂ <;> simp [h2']
        rw [Finset.sum_congr rfl fun l₂ _ => this l₂, Finset.sum_ite_eq]; simp
      · simp [h]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hsplit : ∀ i₁ l₁ i₂ l₂ : α,
      (((if i₁ = l₁ ∧ i₂ = l₂ then A.trace * C.trace else 0) +
          (if i₁ = l₂ ∧ i₂ = l₁ then (A * C).trace else 0)) / (d ^ 2 - 1) -
        ((if i₁ = l₁ ∧ i₂ = l₂ then (A * C).trace else 0) +
          (if i₁ = l₂ ∧ i₂ = l₁ then A.trace * C.trace else 0)) / (d * (d ^ 2 - 1))) *
          (B l₁ i₁ * D l₂ i₂) =
      (A.trace * C.trace / (d ^ 2 - 1)) *
          ((if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂)) +
        ((A * C).trace / (d ^ 2 - 1)) *
          ((if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂)) -
        (((A * C).trace / (d * (d ^ 2 - 1))) *
            ((if i₁ = l₁ ∧ i₂ = l₂ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂)) +
          (A.trace * C.trace / (d * (d ^ 2 - 1))) *
            ((if i₁ = l₂ ∧ i₂ = l₁ then (1 : ℂ) else 0) * (B l₁ i₁ * D l₂ i₂))) := by
    intro i₁ l₁ i₂ l₂
    exact two_way_split (i₁ = l₁ ∧ i₂ = l₂) (i₁ = l₂ ∧ i₂ = l₁)
      (A.trace * C.trace) (A * C).trace d (B l₁ i₁ * D l₂ i₂)
  rw [Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun l₁ _ =>
    Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun l₂ _ => hsplit i₁ l₁ i₂ l₂]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hB_D, hBD]
  ring

/-- Appendix A Lemma 4 (Eqs. (20)–(21)): local 1-design twirl over subsystem `α` of `α × β`. -/
theorem lemma4_localOneDesign_partialTrace {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {p : ι → ℝ} {W : ι → Matrix α α ℂ} (h1 : IsUnitary1Design p W)
    (A B : Matrix (α × β) (α × β) ℂ) :
    (∀ (p₁ p₂ : α × β),
      ∑ i, (p i : ℂ) * (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose) p₁ p₂ =
        (if p₁.1 = p₂.1 then partialTraceLeft A p₁.2 p₂.2 else 0) / (Fintype.card α : ℂ)) ∧
    ∑ i, (p i : ℂ) * (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose * B).trace =
      (partialTraceLeft A * partialTraceLeft B).trace / (Fintype.card α : ℂ) := by
  have hentry : ∀ (a₁ a₂ : α) (b₁ b₂ : β),
      ∑ i, (p i : ℂ) * (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose) (a₁, b₁) (a₂, b₂) =
        (if a₁ = a₂ then partialTraceLeft A b₁ b₂ else 0) / (Fintype.card α : ℂ) := by
    intro a₁ a₂ b₁ b₂
    simp_rw [liftLeft_conj_apply, oneDesign_conj_entry h1]
    simp [partialTraceLeft, blockSlice, Matrix.trace, Matrix.diag]
  refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => hentry a₁ a₂ b₁ b₂, ?_⟩
  have hrew :
      ∑ i, (p i : ℂ) * (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose * B).trace =
        ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
          (∑ i, (p i : ℂ) * (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose)
            (a₁, b₁) (a₂, b₂)) * B (a₂, b₂) (a₁, b₁) := by
    have htr : ∀ i,
        (p i : ℂ) * (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose * B).trace =
          ∑ a₁ : α, ∑ b₁ : β, ∑ a₂ : α, ∑ b₂ : β,
            ((p i : ℂ) * (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose)
              (a₁, b₁) (a₂, b₂)) * B (a₂, b₂) (a₁, b₁) := by
      intro i
      rw [Matrix.trace, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      change (p i : ℂ) * ∑ x : α × β,
          (liftLeft β (W i) * A * (liftLeft β (W i)).conjTranspose) (a₁, b₁) x * B x (a₁, b₁) = _
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ => by ring
    simp_rw [htr]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => by rw [Finset.sum_mul]
  rw [hrew]
  simp_rw [hentry]
  have hinner : ∀ a₁ : α, ∀ b₁ : β,
      (∑ a₂ : α, ∑ b₂ : β,
          ((if a₁ = a₂ then partialTraceLeft A b₁ b₂ else 0) / (Fintype.card α : ℂ)) *
            B (a₂, b₂) (a₁, b₁)) =
        ∑ b₂ : β, (partialTraceLeft A b₁ b₂ * B (a₁, b₂) (a₁, b₁)) / (Fintype.card α : ℂ) := by
    intro a₁ b₁
    have : ∀ a₂ : α,
        (∑ b₂ : β, ((if a₁ = a₂ then partialTraceLeft A b₁ b₂ else 0) / (Fintype.card α : ℂ)) *
            B (a₂, b₂) (a₁, b₁)) =
          if a₁ = a₂ then ∑ b₂ : β, (partialTraceLeft A b₁ b₂ * B (a₂, b₂) (a₁, b₁)) / (Fintype.card α : ℂ) else 0 := by
      intro a₂
      split_ifs
      · refine Finset.sum_congr rfl fun b₂ _ => by ring
      · simp
    simp_rw [this]; simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  calc
    ∑ b₁ : β, ∑ a₁ : α, ∑ b₂ : β,
        (partialTraceLeft A b₁ b₂ * B (a₁, b₂) (a₁, b₁)) / (Fintype.card α : ℂ)
        = ∑ b₁ : β, ∑ b₂ : β,
            (partialTraceLeft A b₁ b₂ * ∑ a₁ : α, B (a₁, b₂) (a₁, b₁)) / (Fintype.card α : ℂ) := by
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]
    _ = (partialTraceLeft A * partialTraceLeft B).trace / (Fintype.card α : ℂ) := by
          simp_rw [← Finset.sum_div]
          rfl

/-! ### 5. Exact Projected Kernel Mean, Second Moment, and Purity Twirl -/

/-- Helper reducing a projected kernel overlap on `(S × H) × R` under a block unitary `W` on `S × H`
to a single trace on `S × H`. -/
private lemma projKernel_block_eq_trace {S H R : Type*}
    [Fintype S] [Fintype H] [Fintype R] [DecidableEq H] [DecidableEq R]
    (W : Matrix (S × H) (S × H) ℂ)
    (ρ : Matrix ((S × H) × R) ((S × H) × R) ℂ) (σS : Matrix S S ℂ) :
    (partialTraceRight (α := S) (β := H × R)
        (fun x y => (liftLeft R W * ρ * (liftLeft R W).conjTranspose)
          ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) * σS).trace =
      (W * partialTraceRight ρ * W.conjTranspose * liftLeft H σS).trace := by
  have hpt :
      partialTraceRight (α := S) (β := H × R)
        (fun x y => (liftLeft R W * ρ * (liftLeft R W).conjTranspose)
          ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) =
      partialTraceRight (α := S) (β := H)
        (W * partialTraceRight ρ * W.conjTranspose) := by
    ext s₁ s₂
    rw [← partialTraceRight_liftLeft_conj]
    simp only [partialTraceRight, Fintype.sum_prod_type]
  rw [hpt, trace_partialTraceRight_mul]

/-- Proposition 1 Eq. (9) & Theorem 1 Eq. (11) (Appendix B.1.1 Eq. (25) & B.2.1 Eq. (32)):
Whenever a unitary 1-design `W` acts on a block `S × H` containing the projected subsystem `S`
(with arbitrary complement `R`), the expected projected kernel equals `1 / |S|` for any
unit-trace operators `ρ` and `σS`. -/
theorem local_projKernel_mean {ι S H R : Type*}
    [Fintype ι] [Fintype S] [Fintype H] [Fintype R]
    [DecidableEq S] [DecidableEq H] [DecidableEq R]
    {p : ι → ℝ} {W : ι → Matrix (S × H) (S × H) ℂ} (h1 : IsUnitary1Design p W)
    (ρ : Matrix ((S × H) × R) ((S × H) × R) ℂ) (σS : Matrix S S ℂ)
    (hρ : ρ.trace = 1) (hσS : σS.trace = 1)
    (hH : (Fintype.card H : ℂ) ≠ 0) :
    ∑ i, (p i : ℂ) *
      (partialTraceRight (α := S) (β := H × R)
        (fun x y => (liftLeft R (W i) * ρ * (liftLeft R (W i)).conjTranspose)
          ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) * σS).trace =
      1 / (Fintype.card S : ℂ) := by
  simp_rw [projKernel_block_eq_trace]
  rw [lemma1_oneDesign_trace h1, trace_partialTraceRight, trace_liftLeft, hρ, hσS]
  have hcard : (Fintype.card (S × H) : ℂ) = (Fintype.card S : ℂ) * (Fintype.card H : ℂ) := by
    simp [Fintype.card_prod]
  rw [hcard]
  field_simp [hH]

/-- Unified local 2-design second-moment twirl for the projected quantum kernel (Appendix B.1.2
Eqs. (26), (28) and Appendix B.2.2 Eqs. (36)–(37)). -/
theorem local_twirl_projKernel_sq {ι S H R : Type*}
    [Fintype ι] [Fintype S] [Fintype H] [Fintype R]
    [DecidableEq S] [DecidableEq H] [DecidableEq R]
    {p : ι → ℝ} {W : ι → Matrix (S × H) (S × H) ℂ} (h2 : IsUnitary2Design p W)
    (ρ : Matrix ((S × H) × R) ((S × H) × R) ℂ) (σS : Matrix S S ℂ) :
    let dW : ℂ := (Fintype.card (S × H) : ℂ)
    let dH : ℂ := (Fintype.card H : ℂ)
    let γW : ℂ := purity (partialTraceRight ρ)
    let γσ : ℂ := purity σS
    ∑ i, (p i : ℂ) *
      ((partialTraceRight (α := S) (β := H × R)
          (fun x y => (liftLeft R (W i) * ρ * (liftLeft R (W i)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) * σS).trace) ^ 2 =
      (dH ^ 2 * ρ.trace ^ 2 * σS.trace ^ 2 + dH * γW * γσ) / (dW ^ 2 - 1) -
      (dH * ρ.trace ^ 2 * γσ + dH ^ 2 * γW * σS.trace ^ 2) / (dW * (dW ^ 2 - 1)) := by
  intro dW dH γW γσ
  have hsq : ∀ i,
      (p i : ℂ) * ((partialTraceRight (α := S) (β := H × R)
          (fun x y => (liftLeft R (W i) * ρ * (liftLeft R (W i)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) * σS).trace) ^ 2 =
      (p i : ℂ) * (W i * partialTraceRight ρ * (W i).conjTranspose * liftLeft H σS).trace *
        (W i * partialTraceRight ρ * (W i).conjTranspose * liftLeft H σS).trace := by
    intro i
    rw [projKernel_block_eq_trace, sq, ← mul_assoc]
  simp_rw [hsq]
  rw [lemma3_twoDesign_prodTrace h2, trace_partialTraceRight, liftLeft_mul, trace_liftLeft,
    trace_liftLeft]
  change (ρ.trace * (dH * σS.trace) * ρ.trace * (dH * σS.trace) + γW * (dH * γσ)) / (dW ^ 2 - 1) -
    (ρ.trace * ρ.trace * (dH * γσ) + γW * (dH * σS.trace) * (dH * σS.trace)) / (dW * (dW ^ 2 - 1)) = _
  ring

/-- Unified general `(d₁, d₂)` 2-design purity twirl covering Appendix B Eqs. (29), (40), (41),
and (42) simultaneously. -/
theorem local_twirl_purity_general {ι S₁ S₂ R₁ R₂ : Type*}
    [Fintype ι] [Fintype S₁] [Fintype S₂] [Fintype R₁] [Fintype R₂]
    [DecidableEq S₁] [DecidableEq S₂] [DecidableEq R₁] [DecidableEq R₂]
    {p : ι → ℝ} {W : ι → Matrix (S₁ × S₂) (S₁ × S₂) ℂ} (h2 : IsUnitary2Design p W)
    (A : Matrix ((S₁ × S₂) × (R₁ × R₂)) ((S₁ × S₂) × (R₁ × R₂)) ℂ) :
    let d₁ : ℂ := (Fintype.card S₁ : ℂ)
    let d₂ : ℂ := (Fintype.card S₂ : ℂ)
    let dW : ℂ := d₁ * d₂
    let A' : Matrix ((S₁ × S₂) × R₁) ((S₁ × S₂) × R₁) ℂ :=
      fun p q => ∑ r₂ : R₂, A (p.1, (p.2, r₂)) (q.1, (q.2, r₂))
    let redAfter : ι → Matrix (S₁ × R₁) (S₁ × R₁) ℂ := fun i p q =>
      ∑ s₂ : S₂, ∑ r₂ : R₂,
        (liftLeft (R₁ × R₂) (W i) * A * (liftLeft (R₁ × R₂) (W i)).conjTranspose)
          ((p.1, s₂), (p.2, r₂)) ((q.1, s₂), (q.2, r₂))
    ∑ i, (p i : ℂ) * purity (redAfter i) =
      (d₁ * (d₂ ^ 2 - 1) / (dW ^ 2 - 1)) * purity (partialTraceLeft A') +
      (d₂ * (d₁ ^ 2 - 1) / (dW ^ 2 - 1)) * purity A' := by
  intro d₁ d₂ dW A' redAfter
  have hcard : (Fintype.card (S₁ × S₂) : ℂ) = dW := by simp [dW, d₁, d₂, Fintype.card_prod]
  have hdW : dW ≠ 0 := by rw [← hcard]; exact card_ne_zero_of_ge_two h2.card_ge_two
  have hdW2 : dW ^ 2 - 1 ≠ 0 := by rw [← hcard]; exact card_sq_sub_one_ne_zero h2.card_ge_two
  have hred : ∀ i (s₁ t₁ : S₁) (r₁ q₁ : R₁),
      redAfter i (s₁, r₁) (t₁, q₁) =
        ∑ s₂ : S₂, (W i * blockSlice A' r₁ q₁ * (W i).conjTranspose) (s₁, s₂) (t₁, s₂) := by
    intro i s₁ t₁ r₁ q₁
    simp only [redAfter, liftLeft_conj_apply]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockSlice, A', Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
  have hexp :
      ∑ i, (p i : ℂ) * purity (redAfter i) =
        ∑ r₁ : R₁, ∑ q₁ : R₁, ∑ s₁ : S₁, ∑ t₁ : S₁, ∑ s₂ : S₂, ∑ u₂ : S₂,
          (∑ i, (p i : ℂ) *
            (W i * blockSlice A' r₁ q₁ * (W i).conjTranspose) (s₁, s₂) (t₁, s₂) *
            (W i * blockSlice A' q₁ r₁ * (W i).conjTranspose) (t₁, u₂) (s₁, u₂)) := by
    have hterm : ∀ i,
        (p i : ℂ) * purity (redAfter i) =
          ∑ r₁ : R₁, ∑ q₁ : R₁, ∑ s₁ : S₁, ∑ t₁ : S₁, ∑ s₂ : S₂, ∑ u₂ : S₂,
            (p i : ℂ) *
              (W i * blockSlice A' r₁ q₁ * (W i).conjTranspose) (s₁, s₂) (t₁, s₂) *
              (W i * blockSlice A' q₁ r₁ * (W i).conjTranspose) (t₁, u₂) (s₁, u₂) := by
      intro i
      rw [purity, Matrix.trace, Fintype.sum_prod_type, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      have hmid : ∀ s₁ : S₁,
          (p i : ℂ) * (redAfter i * redAfter i).diag (s₁, r₁) =
            ∑ q₁ : R₁, ∑ t₁ : S₁, ∑ s₂ : S₂, ∑ u₂ : S₂,
              (p i : ℂ) *
                (W i * blockSlice A' r₁ q₁ * (W i).conjTranspose) (s₁, s₂) (t₁, s₂) *
                (W i * blockSlice A' q₁ r₁ * (W i).conjTranspose) (t₁, u₂) (s₁, u₂) := by
        intro s₁
        have hd : (redAfter i * redAfter i).diag (s₁, r₁) =
            ∑ t₁ : S₁, ∑ q₁ : R₁, redAfter i (s₁, r₁) (t₁, q₁) * redAfter i (t₁, q₁) (s₁, r₁) := by
          simp [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
        rw [hd, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₁ _ => ?_
        rw [hred i s₁ t₁ r₁ q₁, hred i t₁ s₁ q₁ r₁, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u₂ _ => by ring
      simp_rw [hmid]
      rw [Finset.sum_comm]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s₂ _ => ?_
    rw [Finset.sum_comm]
  rw [hexp]
  simp_rw [twoDesign_conj_tensor_entry h2, hcard]
  have hcount1 : ∀ (c : ℂ),
      ∑ s₁ : S₁, ∑ t₁ : S₁, ∑ s₂ : S₂, ∑ u₂ : S₂,
        (if (s₁, s₂) = (t₁, s₂) ∧ (t₁, u₂) = (s₁, u₂) then c else 0) =
      d₁ * d₂ ^ 2 * c := by
    intro c
    have hcond : ∀ (s₁ t₁ : S₁) (s₂ u₂ : S₂),
        ((s₁, s₂) = (t₁, s₂) ∧ (t₁, u₂) = (s₁, u₂)) ↔ s₁ = t₁ := by
      intro s₁ t₁ s₂ u₂
      constructor
      · rintro ⟨h, _⟩; exact (Prod.mk.inj h).1
      · rintro rfl; exact ⟨rfl, rfl⟩
    have hinner : ∀ s₁ t₁ : S₁,
        (∑ s₂ : S₂, ∑ u₂ : S₂, if (s₁, s₂) = (t₁, s₂) ∧ (t₁, u₂) = (s₁, u₂) then c else 0) =
          if s₁ = t₁ then d₂ ^ 2 * c else 0 := by
      intro s₁ t₁
      simp_rw [hcond]
      split_ifs
      · simp [d₂, sq, mul_assoc]
      · simp
    simp_rw [hinner]
    simp [d₁, mul_assoc]
  have hcount2 : ∀ (c : ℂ),
      ∑ s₁ : S₁, ∑ t₁ : S₁, ∑ s₂ : S₂, ∑ u₂ : S₂,
        (if (s₁, s₂) = (s₁, u₂) ∧ (t₁, u₂) = (t₁, s₂) then c else 0) =
      d₁ ^ 2 * d₂ * c := by
    intro c
    have hcond : ∀ (s₁ t₁ : S₁) (s₂ u₂ : S₂),
        ((s₁, s₂) = (s₁, u₂) ∧ (t₁, u₂) = (t₁, s₂)) ↔ s₂ = u₂ := by
      intro s₁ t₁ s₂ u₂
      constructor
      · rintro ⟨h, _⟩; exact (Prod.mk.inj h).2
      · rintro rfl; exact ⟨rfl, rfl⟩
    simp_rw [hcond]
    simp [d₁, d₂, sq, mul_assoc]
  have hinner_eval : ∀ r₁ q₁ : R₁,
      ∑ s₁ : S₁, ∑ t₁ : S₁, ∑ s₂ : S₂, ∑ u₂ : S₂,
        (((if (s₁, s₂) = (t₁, s₂) ∧ (t₁, u₂) = (s₁, u₂) then
              (blockSlice A' r₁ q₁).trace * (blockSlice A' q₁ r₁).trace else 0) +
          (if (s₁, s₂) = (s₁, u₂) ∧ (t₁, u₂) = (t₁, s₂) then
              (blockSlice A' r₁ q₁ * blockSlice A' q₁ r₁).trace else 0)) / (dW ^ 2 - 1) -
        ((if (s₁, s₂) = (t₁, s₂) ∧ (t₁, u₂) = (s₁, u₂) then
              (blockSlice A' r₁ q₁ * blockSlice A' q₁ r₁).trace else 0) +
          (if (s₁, s₂) = (s₁, u₂) ∧ (t₁, u₂) = (t₁, s₂) then
              (blockSlice A' r₁ q₁).trace * (blockSlice A' q₁ r₁).trace else 0)) /
          (dW * (dW ^ 2 - 1))) =
      (d₁ * (d₂ ^ 2 - 1) / (dW ^ 2 - 1)) *
          ((blockSlice A' r₁ q₁).trace * (blockSlice A' q₁ r₁).trace) +
      (d₂ * (d₁ ^ 2 - 1) / (dW ^ 2 - 1)) *
          (blockSlice A' r₁ q₁ * blockSlice A' q₁ r₁).trace := by
    intro r₁ q₁
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hcount1, hcount2, hcount1, hcount2]
    field_simp [hdW, hdW2]
    simp only [dW]
    ring
  simp_rw [hinner_eval]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have htr_left :
      ∑ r₁ : R₁, ∑ q₁ : R₁, (blockSlice A' r₁ q₁).trace * (blockSlice A' q₁ r₁).trace =
        purity (partialTraceLeft A') := by
    simp [purity, Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeft, blockSlice]
  have htr_all :
      ∑ r₁ : R₁, ∑ q₁ : R₁, (blockSlice A' r₁ q₁ * blockSlice A' q₁ r₁).trace =
        purity A' := by
    have hL : ∀ r₁ : R₁,
        (∑ q₁ : R₁, (blockSlice A' r₁ q₁ * blockSlice A' q₁ r₁).trace) =
          ∑ a₁ : S₁ × S₂, (A' * A').diag (a₁, r₁) := by
      intro r₁
      have : ∀ q₁ : R₁, (blockSlice A' r₁ q₁ * blockSlice A' q₁ r₁).trace =
          ∑ a₁ : S₁ × S₂, ∑ a₂ : S₁ × S₂, A' (a₁, r₁) (a₂, q₁) * A' (a₂, q₁) (a₁, r₁) := by
        intro q₁; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockSlice]
      simp_rw [this]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      simp [Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hL]
    rw [Finset.sum_comm]
    simp [purity, Matrix.trace, Fintype.sum_prod_type]
  rw [htr_left, htr_all]

/-- Specialization of `local_twirl_purity_general` to equal half-block dimensions
`d₁ = d₂ = q` (`d_W = q²`), giving the exact brickwork light-cone splitting factor
`q / (q² + 1)` (Appendix B.2.2 Eqs. (40)–(41)). -/
theorem local_twirl_purity_equal_split {ι S₁ S₂ R₁ R₂ : Type*}
    [Fintype ι] [Fintype S₁] [Fintype S₂] [Fintype R₁] [Fintype R₂]
    [DecidableEq S₁] [DecidableEq S₂] [DecidableEq R₁] [DecidableEq R₂]
    {p : ι → ℝ} {W : ι → Matrix (S₁ × S₂) (S₁ × S₂) ℂ} (h2 : IsUnitary2Design p W)
    (heq : Fintype.card S₁ = Fintype.card S₂)
    (A : Matrix ((S₁ × S₂) × (R₁ × R₂)) ((S₁ × S₂) × (R₁ × R₂)) ℂ) :
    let q : ℂ := (Fintype.card S₁ : ℂ)
    let A' : Matrix ((S₁ × S₂) × R₁) ((S₁ × S₂) × R₁) ℂ :=
      fun p q => ∑ r₂ : R₂, A (p.1, (p.2, r₂)) (q.1, (q.2, r₂))
    let redAfter : ι → Matrix (S₁ × R₁) (S₁ × R₁) ℂ := fun i p q =>
      ∑ s₂ : S₂, ∑ r₂ : R₂,
        (liftLeft (R₁ × R₂) (W i) * A * (liftLeft (R₁ × R₂) (W i)).conjTranspose)
          ((p.1, s₂), (p.2, r₂)) ((q.1, s₂), (q.2, r₂))
    ∑ i, (p i : ℂ) * purity (redAfter i) =
      (q / (q ^ 2 + 1)) * (purity (partialTraceLeft A') + purity A') := by
  intro q A' redAfter
  have hgen := local_twirl_purity_general h2 A
  have hq : (Fintype.card S₂ : ℂ) = q := by
    change (Fintype.card S₂ : ℂ) = (Fintype.card S₁ : ℂ)
    exact_mod_cast heq.symm
  have hcard : (Fintype.card (S₁ × S₂) : ℂ) = q * q := by
    simp [Fintype.card_prod, hq, q]
  have hq4 : (q * q) ^ 2 - 1 ≠ 0 := by
    rw [← hcard]; exact card_sq_sub_one_ne_zero h2.card_ge_two
  have hq2p1 : q ^ 2 + 1 ≠ 0 := by
    intro h0
    apply hq4
    have : (q * q) ^ 2 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
    rw [this, h0, mul_zero]
  have hcoeff : q * (q ^ 2 - 1) / ((q * q) ^ 2 - 1) = q / (q ^ 2 + 1) := by
    have hfac : (q * q) ^ 2 - 1 = (q ^ 2 - 1) * (q ^ 2 + 1) := by ring
    have hq2m1 : q ^ 2 - 1 ≠ 0 := by
      intro h0; apply hq4; rw [hfac, h0, zero_mul]
    rw [hfac]
    field_simp [hq2m1, hq2p1]
  rw [hgen]
  change (q * ((Fintype.card S₂ : ℂ) ^ 2 - 1) / ((q * (Fintype.card S₂ : ℂ)) ^ 2 - 1)) *
      purity (partialTraceLeft A') +
    ((Fintype.card S₂ : ℂ) * (q ^ 2 - 1) / ((q * (Fintype.card S₂ : ℂ)) ^ 2 - 1)) * purity A' = _
  rw [hq, hcoeff]
  ring

/-! ### 6. Proposition 1 (Global 2-Design) & Last-Layer ALA Variance Reduction (Eqs. (9)–(11), (43)–(44)) -/

/-- Exact last-layer ALA variance reduction (Theorem 1 Eq. (11) & Appendix B.2 Eqs. (32)–(33),
(43)–(44)). -/
theorem ala_lastLayer_mean_and_var_reduction {ι ι' S H R : Type*}
    [Fintype ι] [Fintype ι'] [Fintype S] [Fintype H] [Fintype R]
    [DecidableEq S] [DecidableEq H] [DecidableEq R]
    {p : ι → ℝ} {W : ι → Matrix (S × H) (S × H) ℂ} (hW : IsUnitary2Design p W)
    {p' : ι' → ℝ} {W' : ι' → Matrix (S × H) (S × H) ℂ} (hW' : IsUnitary2Design p' W')
    (ρ σ : Matrix ((S × H) × R) ((S × H) × R) ℂ)
    (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (hS : (Fintype.card S : ℂ) ≠ 0) (hH : (Fintype.card H : ℂ) ≠ 0) :
    let dS : ℂ := (Fintype.card S : ℂ)
    let dW : ℂ := (Fintype.card (S × H) : ℂ)
    let kVal : ι → ι' → ℂ := fun i j =>
      (partialTraceRight (α := S) (β := H × R)
          (fun x y => (liftLeft R (W i) * ρ * (liftLeft R (W i)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) *
       partialTraceRight (α := S) (β := H × R)
          (fun x y => (liftLeft R (W' j) * σ * (liftLeft R (W' j)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2))).trace
    (∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * kVal i j = 1 / dS) ∧
    (∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (kVal i j) ^ 2 - (1 / dS) ^ 2 =
      (dW ^ 2 * (dS ^ 2 - 1) / ((dW ^ 2 - 1) ^ 2 * dS ^ 2)) *
        (purity (partialTraceRight ρ) - 1 / dW) *
        (purity (partialTraceRight σ) - 1 / dW)) := by
  intro dS dW kVal
  have hp'_sum : (∑ j : ι', (p' j : ℂ)) = 1 := sum_ofReal_eq_one hW'.sum_one
  have hdW : dW ≠ 0 := card_ne_zero_of_ge_two hW.card_ge_two
  have hdW2 : dW ^ 2 - 1 ≠ 0 := card_sq_sub_one_ne_zero hW.card_ge_two
  have hcard : dW = dS * (Fintype.card H : ℂ) := by simp [dW, dS, Fintype.card_prod]
  let σS : ι' → Matrix S S ℂ := fun j =>
    partialTraceRight (α := S) (β := H × R)
      (fun x y => (liftLeft R (W' j) * σ * (liftLeft R (W' j)).conjTranspose)
        ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2))
  have hσS_tr : ∀ j, (σS j).trace = 1 := by
    intro j
    have hpt : σS j = partialTraceRight (α := S) (β := H)
        (W' j * partialTraceRight σ * (W' j).conjTranspose) := by
      ext s₁ s₂
      simp only [σS, partialTraceRight, Fintype.sum_prod_type]
      rw [← partialTraceRight_liftLeft_conj]
      rfl
    rw [hpt, trace_partialTraceRight]
    have hunit : (W' j).conjTranspose * W' j = 1 := (Matrix.mem_unitaryGroup_iff').1 (hW'.unitary j)
    calc
      (W' j * partialTraceRight σ * (W' j).conjTranspose).trace
          = ((W' j).conjTranspose * W' j * partialTraceRight σ).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = (partialTraceRight σ).trace := by rw [hunit, Matrix.one_mul]
      _ = 1 := by rw [trace_partialTraceRight, hσ]
  have hmean : ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * kVal i j = 1 / dS := by
    rw [Finset.sum_comm]
    have hstep : ∀ j, ∑ i, (p i : ℂ) * (p' j : ℂ) * kVal i j = (p' j : ℂ) * (1 / dS) := by
      intro j
      have : ∑ i, (p i : ℂ) * (p' j : ℂ) * kVal i j =
          (p' j : ℂ) * ∑ i, (p i : ℂ) * kVal i j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, local_projKernel_mean hW.toIsUnitary1Design ρ (σS j) hρ (hσS_tr j) hH]
    simp_rw [hstep, ← Finset.sum_mul, hp'_sum, one_mul]
  have hpur_avg :
      ∑ j, (p' j : ℂ) * purity (σS j) =
        (dS * ((Fintype.card H : ℂ) ^ 2 - 1) / (dW ^ 2 - 1)) * 1 +
        ((Fintype.card H : ℂ) * (dS ^ 2 - 1) / (dW ^ 2 - 1)) * purity (partialTraceRight σ) := by
    let σLift : Matrix ((S × H) × (Unit × R)) ((S × H) × (Unit × R)) ℂ :=
      fun x y => σ (x.1, x.2.2) (y.1, y.2.2)
    have hgen := local_twirl_purity_general hW' σLift
    have hred_eq : ∀ j,
        purity (σS j) = purity (fun (p q : S × Unit) =>
          ∑ h : H, ∑ r : R,
            (liftLeft (Unit × R) (W' j) * σLift *
              (liftLeft (Unit × R) (W' j)).conjTranspose)
              ((p.1, h), (p.2, r)) ((q.1, h), (q.2, r))) := by
      intro j
      have hentry : ∀ (s₁ s₂ : S) (h : H) (r : R),
          (liftLeft R (W' j) * σ * (liftLeft R (W' j)).conjTranspose) ((s₁, h), r) ((s₂, h), r) =
          (liftLeft (Unit × R) (W' j) * σLift * (liftLeft (Unit × R) (W' j)).conjTranspose)
            ((s₁, h), ((), r)) ((s₂, h), ((), r)) := by
        intro s₁ s₂ h r
        rw [liftLeft_conj_apply, liftLeft_conj_apply]
        rfl
      have hmat : ∀ (s₁ s₂ : S),
          σS j s₁ s₂ =
          ∑ h : H, ∑ r : R,
            (liftLeft (Unit × R) (W' j) * σLift * (liftLeft (Unit × R) (W' j)).conjTranspose)
              ((s₁, h), ((), r)) ((s₂, h), ((), r)) := by
        intro s₁ s₂
        simp only [σS, partialTraceRight, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun r _ => hentry s₁ s₂ h r
      have hM :
          (fun (p q : S × Unit) =>
            ∑ h : H, ∑ r : R,
              (liftLeft (Unit × R) (W' j) * σLift *
                (liftLeft (Unit × R) (W' j)).conjTranspose)
                ((p.1, h), (p.2, r)) ((q.1, h), (q.2, r))) = unitLift (σS j) := by
        ext ⟨s₁, ⟨⟩⟩ ⟨s₂, ⟨⟩⟩
        exact (hmat s₁ s₂).symm
      rw [hM]
      unfold purity
      rw [unitLift_mul, unitLift_trace]
    simp_rw [hred_eq]
    rw [hgen]
    have hA'_left :
        purity (partialTraceLeft (α := S × H) (β := Unit)
          (fun x y => ∑ r : R, σLift (x.1, (x.2, r)) (y.1, (y.2, r)))) = 1 := by
      have htr1 : (∑ a : S × H, ∑ r : R, σ (a, r) (a, r)) = 1 := by
        simpa [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hσ
      simp only [purity, Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeft,
        Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, σLift]
      rw [htr1, one_mul]
    have hA'_eq :
        purity (α := (S × H) × Unit)
          (fun x y => ∑ r : R, σLift (x.1, (x.2, r)) (y.1, (y.2, r))) =
        purity (partialTraceRight σ) := by
      have hUL : (fun x y : (S × H) × Unit => ∑ r : R, σLift (x.1, (x.2, r)) (y.1, (y.2, r))) =
          unitLift (partialTraceRight σ) := by
        ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩; rfl
      rw [hUL, purity, unitLift_mul, unitLift_trace]; rfl
    rw [hA'_left, hA'_eq, ← hcard]
  have hsecond :
      ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (kVal i j) ^ 2 - (1 / dS) ^ 2 =
        (dW ^ 2 * (dS ^ 2 - 1) / ((dW ^ 2 - 1) ^ 2 * dS ^ 2)) *
          (purity (partialTraceRight ρ) - 1 / dW) *
          (purity (partialTraceRight σ) - 1 / dW) := by
    rw [Finset.sum_comm]
    have hinner : ∀ j,
        ∑ i, (p i : ℂ) * (p' j : ℂ) * (kVal i j) ^ 2 =
          (p' j : ℂ) *
            (((Fintype.card H : ℂ) ^ 2 + (Fintype.card H : ℂ) * purity (partialTraceRight ρ) * purity (σS j)) /
                (dW ^ 2 - 1) -
             ((Fintype.card H : ℂ) * purity (σS j) + (Fintype.card H : ℂ) ^ 2 * purity (partialTraceRight ρ)) /
                (dW * (dW ^ 2 - 1))) := by
      intro j
      have : ∑ i, (p i : ℂ) * (p' j : ℂ) * (kVal i j) ^ 2 =
          (p' j : ℂ) * ∑ i, (p i : ℂ) * (kVal i j) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this]
      have hloc := local_twirl_projKernel_sq hW ρ (σS j)
      simp only [hρ, hσS_tr j, one_pow, mul_one] at hloc
      rw [hloc]
    simp_rw [hinner]
    set dH : ℂ := (Fintype.card H : ℂ)
    set g1 : ℂ := purity (partialTraceRight ρ)
    set g2 : ℂ := purity (partialTraceRight σ)
    have hsum_j :
        ∑ j, (p' j : ℂ) *
            ((dH ^ 2 + dH * g1 * purity (σS j)) / (dW ^ 2 - 1) -
             (dH * purity (σS j) + dH ^ 2 * g1) / (dW * (dW ^ 2 - 1))) =
          ((dH ^ 2 - dH ^ 2 * g1 / dW) / (dW ^ 2 - 1)) * (∑ j, (p' j : ℂ)) +
          ((dH * g1 - dH / dW) / (dW ^ 2 - 1)) * (∑ j, (p' j : ℂ) * purity (σS j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hdW, hdW2]
      ring
    rw [hsum_j, hp'_sum, mul_one, hpur_avg]
    have hdS_ne : dS ≠ 0 := hS
    have hdH_ne : dH ≠ 0 := hH
    have hdW_ne : dW ≠ 0 := hdW
    have hdW2_ne : dW ^ 2 - 1 ≠ 0 := hdW2
    set u : ℂ := dW ^ 2 - 1
    have hu : u ≠ 0 := hdW2_ne
    have hlhs_simp :
        (dH ^ 2 - dH ^ 2 * g1 / dW) / u +
          (dH * g1 - dH / dW) / u * (dS * (dH ^ 2 - 1) / u * 1 + dH * (dS ^ 2 - 1) / u * g2) -
          (1 / dS) ^ 2 =
        (dS ^ 2 * (dH ^ 2 * dW - dH ^ 2 * g1) * u +
          dS ^ 2 * (dH * dW * g1 - dH) * (dS * (dH ^ 2 - 1) + dH * (dS ^ 2 - 1) * g2) -
          dW * u ^ 2) / (dS ^ 2 * dW * u ^ 2) := by
      field_simp [hdS_ne, hdW_ne, hu]
    have hrhs_simp :
        (dW ^ 2 * (dS ^ 2 - 1) / (u ^ 2 * dS ^ 2)) * (g1 - 1 / dW) * (g2 - 1 / dW) =
        (dW * (dS ^ 2 - 1) * (dW * g1 - 1) * (dW * g2 - 1)) / (dS ^ 2 * dW * u ^ 2) := by
      field_simp [hdS_ne, hdW_ne, hu]
    rw [hlhs_simp, hrhs_simp]
    congr 1
    simp only [u]
    rw [hcard]
    ring
  exact ⟨hmean, hsecond⟩

/-- Proposition 1 (Eqs. (9)–(10) and Appendix B.1 Eq. (31)): exact expectation and variance of
the projected quantum kernel under independent global unitary 2-designs `U`, `U'` acting on
`S × H` (total dimension `d = d_S d_H`). -/
theorem proposition1_global_exact_mean_var {ι ι' S H : Type*}
    [Fintype ι] [Fintype ι'] [Fintype S] [Fintype H]
    [DecidableEq S] [DecidableEq H]
    {p : ι → ℝ} {U : ι → Matrix (S × H) (S × H) ℂ} (hU : IsUnitary2Design p U)
    {p' : ι' → ℝ} {U' : ι' → Matrix (S × H) (S × H) ℂ} (hU' : IsUnitary2Design p' U')
    (ρ₀ ρ₀' : Matrix (S × H) (S × H) ℂ)
    (hρ₀ : ρ₀.trace = 1) (hρ₀' : ρ₀'.trace = 1)
    (hS : (Fintype.card S : ℂ) ≠ 0) (hH : (Fintype.card H : ℂ) ≠ 0) :
    let dS : ℂ := (Fintype.card S : ℂ)
    let d : ℂ := (Fintype.card (S × H) : ℂ)
    let kVal : ι → ι' → ℂ := fun i j =>
      projKernel (U i * ρ₀ * (U i).conjTranspose) (U' j * ρ₀' * (U' j).conjTranspose)
    (∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * kVal i j = 1 / dS) ∧
    (∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (kVal i j) ^ 2 - (1 / dS) ^ 2 =
      (d ^ 2 * (dS ^ 2 - 1) / ((d ^ 2 - 1) ^ 2 * dS ^ 2)) *
        (purity ρ₀ - 1 / d) * (purity ρ₀' - 1 / d)) ∧
    (purity ρ₀ = 1 → purity ρ₀' = 1 →
      ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (kVal i j) ^ 2 - (1 / dS) ^ 2 =
        (dS ^ 2 - 1) / (dS ^ 2 * (d + 1) ^ 2)) := by
  intro dS d kVal
  let ρLift : Matrix ((S × H) × Unit) ((S × H) × Unit) ℂ := fun x y => ρ₀ x.1 y.1
  let σLift : Matrix ((S × H) × Unit) ((S × H) × Unit) ℂ := fun x y => ρ₀' x.1 y.1
  have hρL : ρLift.trace = 1 := by
    simpa [ρLift, Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hρ₀
  have hσL : σLift.trace = 1 := by
    simpa [σLift, Matrix.trace, Matrix.diag, Fintype.sum_prod_type] using hρ₀'
  have hred := ala_lastLayer_mean_and_var_reduction (R := Unit) hU hU' ρLift σLift hρL hσL hS hH
  have hk_eq : ∀ i j,
      (partialTraceRight (α := S) (β := H × Unit)
          (fun x y => (liftLeft Unit (U i) * ρLift * (liftLeft Unit (U i)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) *
       partialTraceRight (α := S) (β := H × Unit)
          (fun x y => (liftLeft Unit (U' j) * σLift * (liftLeft Unit (U' j)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2))).trace = kVal i j := by
    intro i j
    have hL1 : ∀ (s₁ s₂ : S) (h : H),
        (liftLeft Unit (U i) * ρLift * (liftLeft Unit (U i)).conjTranspose)
          ((s₁, h), ()) ((s₂, h), ()) =
        (U i * ρ₀ * (U i).conjTranspose) (s₁, h) (s₂, h) := by
      intro s₁ s₂ h; rw [liftLeft_conj_apply]; rfl
    have hL2 : ∀ (s₁ s₂ : S) (h : H),
        (liftLeft Unit (U' j) * σLift * (liftLeft Unit (U' j)).conjTranspose)
          ((s₁, h), ()) ((s₂, h), ()) =
        (U' j * ρ₀' * (U' j).conjTranspose) (s₁, h) (s₂, h) := by
      intro s₁ s₂ h; rw [liftLeft_conj_apply]; rfl
    have hmat1 :
        partialTraceRight (α := S) (β := H × Unit)
          (fun x y => (liftLeft Unit (U i) * ρLift * (liftLeft Unit (U i)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) =
        partialTraceRight (U i * ρ₀ * (U i).conjTranspose) := by
      ext s₁ s₂
      simp only [partialTraceRight, Fintype.sum_prod_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun h _ => hL1 s₁ s₂ h
    have hmat2 :
        partialTraceRight (α := S) (β := H × Unit)
          (fun x y => (liftLeft Unit (U' j) * σLift * (liftLeft Unit (U' j)).conjTranspose)
            ((x.1, x.2.1), x.2.2) ((y.1, y.2.1), y.2.2)) =
        partialTraceRight (U' j * ρ₀' * (U' j).conjTranspose) := by
      ext s₁ s₂
      simp only [partialTraceRight, Fintype.sum_prod_type, Finset.univ_unique,
        PUnit.default_eq_unit, Finset.sum_singleton]
      refine Finset.sum_congr rfl fun h _ => hL2 s₁ s₂ h
    rw [hmat1, hmat2]; rfl
  have hpt_ρ : partialTraceRight ρLift = ρ₀ := by
    ext a b; simp [partialTraceRight, ρLift]
  have hpt_σ : partialTraceRight σLift = ρ₀' := by
    ext a b; simp [partialTraceRight, σLift]
  have hred1 : ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * kVal i j = 1 / dS := by
    simpa only [hk_eq] using hred.1
  have hred2 :
      ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (kVal i j) ^ 2 - (1 / dS) ^ 2 =
        (d ^ 2 * (dS ^ 2 - 1) / ((d ^ 2 - 1) ^ 2 * dS ^ 2)) *
          (purity ρ₀ - 1 / d) * (purity ρ₀' - 1 / d) := by
    simpa only [hk_eq, hpt_ρ, hpt_σ] using hred.2
  refine ⟨hred1, hred2, ?_⟩
  intro hpur1 hpur2
  rw [hred2, hpur1, hpur2]
  have hd : d ≠ 0 := card_ne_zero_of_ge_two hU.card_ge_two
  have hd2 : d ^ 2 - 1 ≠ 0 := card_sq_sub_one_ne_zero hU.card_ge_two
  have hd1 : d + 1 ≠ 0 := card_add_one_ne_zero hU.card_ge_two
  field_simp [hS, hd, hd2, hd1]
  ring

/-! ### 7. Appendix B.3 Linear PQK Covariance & Confirmed Erratum `e001` (Refuting Eq. (54)) -/

/-- Exact same-block cross-covariance for disjoint subsystems `S₁` and `S₂` inside a single
2-design unitary block `S_W = (S₁ × S₂) × HR`. -/
theorem linearPQK_sameBlock_disjoint_cov_zero {ι S₁ S₂ HR : Type*}
    [Fintype ι] [Fintype S₁] [Fintype S₂] [Fintype HR]
    [DecidableEq S₁] [DecidableEq S₂] [DecidableEq HR]
    {p : ι → ℝ} {W : ι → Matrix ((S₁ × S₂) × HR) ((S₁ × S₂) × HR) ℂ}
    (h2 : IsUnitary2Design p W)
    (ρ : Matrix ((S₁ × S₂) × HR) ((S₁ × S₂) × HR) ℂ)
    (σ₁ : Matrix S₁ S₁ ℂ) (σ₂ : Matrix S₂ S₂ ℂ)
    (hρ : ρ.trace = 1) (hσ₁ : σ₁.trace = 1) (hσ₂ : σ₂.trace = 1)
    (h1 : (Fintype.card S₁ : ℂ) ≠ 0) (h2c : (Fintype.card S₂ : ℂ) ≠ 0)
    (hR : (Fintype.card HR : ℂ) ≠ 0) :
    let lift1 : Matrix ((S₁ × S₂) × HR) ((S₁ × S₂) × HR) ℂ :=
      liftLeft HR (liftLeft S₂ σ₁)
    let lift2 : Matrix ((S₁ × S₂) × HR) ((S₁ × S₂) × HR) ℂ :=
      liftLeft HR (liftRight S₁ σ₂)
    ∑ i, (p i : ℂ) *
      (W i * ρ * (W i).conjTranspose * lift1).trace *
      (W i * ρ * (W i).conjTranspose * lift2).trace -
      (1 / (Fintype.card S₁ : ℂ)) * (1 / (Fintype.card S₂ : ℂ)) = 0 := by
  intro lift1 lift2
  set d₁ : ℂ := (Fintype.card S₁ : ℂ)
  set d₂ : ℂ := (Fintype.card S₂ : ℂ)
  set dR : ℂ := (Fintype.card HR : ℂ)
  have hdW_eq : (Fintype.card ((S₁ × S₂) × HR) : ℂ) = d₁ * d₂ * dR := by
    simp [d₁, d₂, dR, Fintype.card_prod]
  have hdW : (d₁ * d₂ * dR : ℂ) ≠ 0 := by
    rw [← hdW_eq]; exact card_ne_zero_of_ge_two h2.card_ge_two
  have hdW2 : (d₁ * d₂ * dR : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← hdW_eq]; exact card_sq_sub_one_ne_zero h2.card_ge_two
  have htr1 : lift1.trace = dR * d₂ := by
    simp only [lift1, trace_liftLeft, hσ₁, mul_one, dR, d₂]
  have htr2 : lift2.trace = dR * d₁ := by
    have hrt : (liftRight S₁ σ₂).trace = d₁ * σ₂.trace := by
      simp only [Matrix.trace, Matrix.diag, liftRight, Fintype.sum_prod_type, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d₁]
    simp only [lift2, trace_liftLeft, hrt, hσ₂, mul_one, dR]
  have hprod_entry : ∀ (a₁ a₂ : S₁) (b₁ b₂ : S₂),
      (liftLeft S₂ σ₁ * liftRight S₁ σ₂) (a₁, b₁) (a₂, b₂) = σ₁ a₁ a₂ * σ₂ b₁ b₂ := by
    intro a₁ a₂ b₁ b₂
    simp only [Matrix.mul_apply, liftLeft, liftRight, Fintype.sum_prod_type]
    have hinner : ∀ x : S₁,
        (∑ y : S₂, (if b₁ = y then σ₁ a₁ x else 0) * (if x = a₂ then σ₂ y b₂ else 0)) =
          if x = a₂ then σ₁ a₁ x * σ₂ b₁ b₂ else 0 := by
      intro x
      split_ifs
      · simp [ite_mul]
      · simp
    simp_rw [hinner]
    simp
  have htr12 : (lift1 * lift2).trace = dR := by
    have hmul : lift1 * lift2 = liftLeft HR (liftLeft S₂ σ₁ * liftRight S₁ σ₂) :=
      liftLeft_mul _ _
    have hprod_tr : (liftLeft S₂ σ₁ * liftRight S₁ σ₂).trace = σ₁.trace * σ₂.trace := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, hprod_entry,
        ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hmul, trace_liftLeft, hprod_tr, hσ₁, hσ₂, mul_one, mul_one]
  rw [lemma3_twoDesign_prodTrace h2, hdW_eq, hρ, htr1, htr2, htr12]
  change ((1 * (dR * d₂) * 1 * (dR * d₁) + (ρ * ρ).trace * dR) / ((d₁ * d₂ * dR) ^ 2 - 1) -
    (1 * 1 * dR + (ρ * ρ).trace * (dR * d₂) * (dR * d₁)) /
      ((d₁ * d₂ * dR) * ((d₁ * d₂ * dR) ^ 2 - 1))) - (1 / d₁) * (1 / d₂) = 0
  set D : ℂ := d₁ * d₂ * dR
  have hD : D ≠ 0 := hdW
  have hD2 : D ^ 2 - 1 ≠ 0 := hdW2
  have hnum1 : (1 * (dR * d₂) * 1 * (dR * d₁) + (ρ * ρ).trace * dR) =
      dR * (D + (ρ * ρ).trace) := by simp only [D]; ring
  have hnum2 : (1 * 1 * dR + (ρ * ρ).trace * (dR * d₂) * (dR * d₁)) =
      dR * (1 + (ρ * ρ).trace * D) := by simp only [D]; ring
  have hprod12 : (1 / d₁) * (1 / d₂) = dR / D := by
    simp only [D]; field_simp [h1, h2c, hR]
  rw [hnum1, hnum2, hprod12]
  field_simp [hD, hD2]
  ring

/-- Appendix B.3 Eq. (55): when two subsystems `S₁, S₂` lie in disjoint independent last-layer
1-design unitary blocks `W₁, W₂`, their projected quantum kernels have zero covariance. -/
theorem linearPQK_diffBlock_cov_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p₁ : ι₁ → ℝ) (p₂ : ι₂ → ℝ) (f₁ : ι₁ → ℂ) (f₂ : ι₂ → ℂ)
    (hp₁ : ∑ i, p₁ i = 1) (hp₂ : ∑ j, p₂ j = 1) :
    (∑ i, ∑ j, (p₁ i : ℂ) * (p₂ j : ℂ) * (f₁ i * f₂ j)) -
      (∑ i, ∑ j, (p₁ i : ℂ) * (p₂ j : ℂ) * f₁ i) *
      (∑ i, ∑ j, (p₁ i : ℂ) * (p₂ j : ℂ) * f₂ j) = 0 := by
  have h1 : (∑ i, (p₁ i : ℂ)) = 1 := sum_ofReal_eq_one hp₁
  have h2 : (∑ j, (p₂ j : ℂ)) = 1 := sum_ofReal_eq_one hp₂
  have hprod :
      ∑ i, ∑ j, (p₁ i : ℂ) * (p₂ j : ℂ) * (f₁ i * f₂ j) =
        (∑ i, (p₁ i : ℂ) * f₁ i) * (∑ j, (p₂ j : ℂ) * f₂ j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hm1 :
      ∑ i, ∑ j, (p₁ i : ℂ) * (p₂ j : ℂ) * f₁ i = ∑ i, (p₁ i : ℂ) * f₁ i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ j, (p₁ i : ℂ) * (p₂ j : ℂ) * f₁ i = ((p₁ i : ℂ) * f₁ i) * ∑ j, (p₂ j : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = (p₁ i : ℂ) * f₁ i := by rw [h2, mul_one]
  have hm2 :
      ∑ i, ∑ j, (p₁ i : ℂ) * (p₂ j : ℂ) * f₂ j = ∑ j, (p₂ j : ℂ) * f₂ j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc
      ∑ i, (p₁ i : ℂ) * (p₂ j : ℂ) * f₂ j = (∑ i, (p₁ i : ℂ)) * ((p₂ j : ℂ) * f₂ j) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = (p₂ j : ℂ) * f₂ j := by rw [h1, one_mul]
  rw [hprod, hm1, hm2, sub_self]

/-- **Confirmed Erratum `e001` refuting Appendix B.3 Eq. (54) (p. 24)**:

On a 2-qubit block `S_W = Fin 2 × Fin 2` (`m = 2, d_W = 4`) with pure initial state
`ρ₀ = |00⟩⟨00|` and disjoint single-qubit subsystems `S₁ = {q₀}`, `S₂ = {q₁}` both contained in
`S_W`, for EVERY pair of independent 2-qubit unitary 2-design ensembles `(p, U)` and `(p', U')`:
* `Cov[k_PQ^(1), k_PQ^(2)] = 0`, whereas
* `Var[k_PQ^(1)] = 3 / 100 ≠ 0`.

Thus `Cov[k_PQ^(1), k_PQ^(2)] ≠ Var[k_PQ^(1)]`, refuting Eq. (54). -/
theorem erratum_eq54_sameBlock_cov_ne_var {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {p : ι → ℝ} {U : ι → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU : IsUnitary2Design p U)
    {p' : ι' → ℝ} {U' : ι' → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hU' : IsUnitary2Design p' U') :
    let ρ0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
      fun x y => if x = (0, 0) ∧ y = (0, 0) then 1 else 0
    let k1 : ι → ι' → ℂ := fun i j =>
      projKernel (U i * ρ0 * (U i).conjTranspose) (U' j * ρ0 * (U' j).conjTranspose)
    let k2 : ι → ι' → ℂ := fun i j =>
      (partialTraceLeft (U i * ρ0 * (U i).conjTranspose) *
       partialTraceLeft (U' j * ρ0 * (U' j).conjTranspose)).trace
    let mean1 : ℂ := ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * k1 i j
    let mean2 : ℂ := ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * k2 i j
    let cov12 : ℂ := ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (k1 i j * k2 i j) - mean1 * mean2
    let var1 : ℂ := ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (k1 i j) ^ 2 - mean1 ^ 2
    cov12 = 0 ∧ var1 = (3 : ℂ) / 100 ∧ cov12 ≠ var1 := by
  intro ρ0 k1 k2 mean1 mean2 cov12 var1
  have hρ0_tr : ρ0.trace = 1 := by
    simp [ρ0, Matrix.trace, Matrix.diag]
  have hρ0_pur : purity ρ0 = 1 := by
    have hmul : ρ0 * ρ0 = ρ0 := by
      ext x y
      rw [Matrix.mul_apply]
      by_cases hx : x = (0, 0) <;> by_cases hy : y = (0, 0)
      · subst hx; subst hy
        simp [ρ0]
      · simp [ρ0, hx, hy]
      · simp [ρ0, hx, hy]
      · simp [ρ0, hx, hy]
    unfold purity
    rw [hmul, hρ0_tr]
  have h2ne : (Fintype.card (Fin 2) : ℂ) ≠ 0 := by norm_num
  have hprop1 := proposition1_global_exact_mean_var hU hU' ρ0 ρ0 hρ0_tr hρ0_tr h2ne h2ne
  have hmean1 : mean1 = 1 / 2 := by
    simpa [mean1, k1] using hprop1.1
  have hvar1 : var1 = (3 : ℂ) / 100 := by
    have hv := hprop1.2.2 hρ0_pur hρ0_pur
    simp only [Fintype.card_fin, Fintype.card_prod] at hv
    have hmean1' : (1 : ℂ) / (Fintype.card (Fin 2) : ℂ) = mean1 := by
      rw [hmean1]; norm_num
    rw [show var1 = (∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (k1 i j) ^ 2) - mean1 ^ 2 from rfl,
      ← hmean1']
    have hv' : (∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (k1 i j) ^ 2) -
        (1 / (Fintype.card (Fin 2) : ℂ)) ^ 2 = (3 : ℂ) / 100 := by
      simpa [k1] using hv.trans (by norm_num : ((2 : ℂ) ^ 2 - 1) / ((2 : ℂ) ^ 2 * ((2 * 2 : ℕ) + 1) ^ 2) = 3 / 100)
    exact hv'
  have hp'_sum : (∑ j : ι', (p' j : ℂ)) = 1 := sum_ofReal_eq_one hU'.sum_one
  have hσ_tr : ∀ j, (U' j * ρ0 * (U' j).conjTranspose).trace = 1 := by
    intro j
    have hunit : (U' j).conjTranspose * U' j = 1 := (Matrix.mem_unitaryGroup_iff').1 (hU'.unitary j)
    calc
      (U' j * ρ0 * (U' j).conjTranspose).trace
          = ((U' j).conjTranspose * U' j * ρ0).trace := by
            rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hunit, Matrix.one_mul, hρ0_tr]
  have htrace_left_mul : ∀ (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ),
      (partialTraceLeft A * B).trace = (A * liftRight (Fin 2) B).trace := by
    intro A B
    have hL : (partialTraceLeft A * B).trace =
        ∑ b : Fin 2, ∑ a : Fin 2, ∑ y : Fin 2, A (a, b) (a, y) * B y b := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTraceLeft, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    have hR : (A * liftRight (Fin 2) B).trace =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ y : Fin 2, A (a, b) (a, y) * B y b := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, liftRight, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have : ∀ x : Fin 2, (∑ y : Fin 2, A (a, b) (x, y) * (if x = a then B y b else 0)) =
          if x = a then ∑ y : Fin 2, A (a, b) (x, y) * B y b else 0 := by
        intro x; split_ifs <;> simp
      rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_ite_eq']; simp
    rw [hL, hR, Finset.sum_comm]
  have hmean2 : mean2 = 1 / 2 := by
    have hstep : ∀ j, ∑ i, (p i : ℂ) * (p' j : ℂ) * k2 i j = (p' j : ℂ) * (1 / 2) := by
      intro j
      set σ₂ : Matrix (Fin 2) (Fin 2) ℂ := partialTraceLeft (U' j * ρ0 * (U' j).conjTranspose)
      have hσ₂_tr : σ₂.trace = 1 := by rw [trace_partialTraceLeft, hσ_tr j]
      have hrt : (liftRight (Fin 2) σ₂).trace = 2 := by
        have : (liftRight (Fin 2) σ₂).trace = (Fintype.card (Fin 2) : ℂ) * σ₂.trace := by
          simp only [Matrix.trace, Matrix.diag, liftRight, Fintype.sum_prod_type, ↓reduceIte,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [this, hσ₂_tr]; norm_num
      calc
        ∑ i, (p i : ℂ) * (p' j : ℂ) * k2 i j
            = (p' j : ℂ) * ∑ i, (p i : ℂ) *
                (U i * ρ0 * (U i).conjTranspose * liftRight (Fin 2) σ₂).trace := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show k2 i j = (partialTraceLeft (U i * ρ0 * (U i).conjTranspose) * σ₂).trace from rfl,
                htrace_left_mul]
              ring
        _ = (p' j : ℂ) * (ρ0.trace * (liftRight (Fin 2) σ₂).trace /
              (Fintype.card (Fin 2 × Fin 2) : ℂ)) := by
              rw [lemma1_oneDesign_trace hU.toIsUnitary1Design]
        _ = (p' j : ℂ) * (1 / 2) := by
              rw [hρ0_tr, hrt]; norm_num
    rw [show mean2 = ∑ j, ∑ i, (p i : ℂ) * (p' j : ℂ) * k2 i j from Finset.sum_comm]
    simp_rw [hstep, ← Finset.sum_mul, hp'_sum, one_mul]
  have hcov : cov12 = 0 := by
    let UUnit : ι → Matrix ((Fin 2 × Fin 2) × Unit) ((Fin 2 × Fin 2) × Unit) ℂ :=
      fun i => unitLift (U i)
    have hUUnit : IsUnitary2Design p UUnit := by
      refine ⟨⟨hU.nonneg, hU.sum_one, ?_, ?_⟩, ?_, ?_⟩
      · intro i
        rw [Matrix.mem_unitaryGroup_iff']
        have hu : (U i).conjTranspose * U i = 1 := (Matrix.mem_unitaryGroup_iff').1 (hU.unitary i)
        change (unitLift (U i)).conjTranspose * unitLift (U i) = 1
        rw [unitLift_conjTranspose, unitLift_mul, hu]
        ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
        simp [unitLift, Matrix.one_apply]
      · intro ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩ ⟨c, ⟨⟩⟩ ⟨d, ⟨⟩⟩
        simpa [UUnit, unitLift, Fintype.card_prod] using hU.moment1 a b c d
      · simp [Fintype.card_prod]
      · intro ⟨i₁, ⟨⟩⟩ ⟨j₁, ⟨⟩⟩ ⟨l₁, ⟨⟩⟩ ⟨k₁, ⟨⟩⟩ ⟨i₂, ⟨⟩⟩ ⟨j₂, ⟨⟩⟩ ⟨l₂, ⟨⟩⟩ ⟨k₂, ⟨⟩⟩
        simpa [UUnit, unitLift, Fintype.card_prod] using hU.moment2 i₁ j₁ l₁ k₁ i₂ j₂ l₂ k₂
    let ρUnit : Matrix ((Fin 2 × Fin 2) × Unit) ((Fin 2 × Fin 2) × Unit) ℂ := unitLift ρ0
    have hρUnit_tr : ρUnit.trace = 1 := by
      rw [show ρUnit = unitLift ρ0 from rfl, unitLift_trace, hρ0_tr]
    have hinner : ∀ j,
        ∑ i, (p i : ℂ) * (p' j : ℂ) * (k1 i j * k2 i j) = (p' j : ℂ) * (1 / 4) := by
      intro j
      set σ₁ : Matrix (Fin 2) (Fin 2) ℂ := partialTraceRight (U' j * ρ0 * (U' j).conjTranspose)
      set σ₂ : Matrix (Fin 2) (Fin 2) ℂ := partialTraceLeft (U' j * ρ0 * (U' j).conjTranspose)
      have hσ₁_tr : σ₁.trace = 1 := by rw [trace_partialTraceRight, hσ_tr j]
      have hσ₂_tr : σ₂.trace = 1 := by rw [trace_partialTraceLeft, hσ_tr j]
      have hzero := linearPQK_sameBlock_disjoint_cov_zero (HR := Unit) hUUnit ρUnit σ₁ σ₂
        hρUnit_tr hσ₁_tr hσ₂_tr h2ne h2ne (by norm_num)
      have hsum_eq :
          ∑ i, (p i : ℂ) * (k1 i j * k2 i j) =
            ∑ i, (p i : ℂ) *
              (UUnit i * ρUnit * (UUnit i).conjTranspose *
                liftLeft Unit (liftLeft (Fin 2) σ₁)).trace *
              (UUnit i * ρUnit * (UUnit i).conjTranspose *
                liftLeft Unit (liftRight (Fin 2) σ₂)).trace := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1eq : k1 i j =
            (UUnit i * ρUnit * (UUnit i).conjTranspose *
              liftLeft Unit (liftLeft (Fin 2) σ₁)).trace := by
          have := trace_partialTraceRight_mul (U i * ρ0 * (U i).conjTranspose) σ₁
          rw [show k1 i j = (partialTraceRight (U i * ρ0 * (U i).conjTranspose) * σ₁).trace from rfl,
            this]
          have hlift : liftLeft Unit (liftLeft (Fin 2) σ₁) = unitLift (liftLeft (Fin 2) σ₁) := by
            ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩; simp [liftLeft, unitLift]
          rw [hlift]
          simp only [UUnit, ρUnit, unitLift_conjTranspose, unitLift_mul, unitLift_trace]
        have h2eq : k2 i j =
            (UUnit i * ρUnit * (UUnit i).conjTranspose *
              liftLeft Unit (liftRight (Fin 2) σ₂)).trace := by
          rw [show k2 i j = (partialTraceLeft (U i * ρ0 * (U i).conjTranspose) * σ₂).trace from rfl,
            htrace_left_mul]
          have hlift : liftLeft Unit (liftRight (Fin 2) σ₂) = unitLift (liftRight (Fin 2) σ₂) := by
            ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩; simp [liftLeft, unitLift]
          rw [hlift]
          simp only [UUnit, ρUnit, unitLift_conjTranspose, unitLift_mul, unitLift_trace]
        rw [h1eq, h2eq, ← mul_assoc]
      have hval : ∑ i, (p i : ℂ) * (k1 i j * k2 i j) = 1 / 4 := by
        rw [hsum_eq]
        have hsub : _ = (1 / (Fintype.card (Fin 2) : ℂ)) * (1 / (Fintype.card (Fin 2) : ℂ)) :=
          sub_eq_zero.1 hzero
        rw [hsub]
        norm_num
      calc
        ∑ i, (p i : ℂ) * (p' j : ℂ) * (k1 i j * k2 i j)
            = (p' j : ℂ) * ∑ i, (p i : ℂ) * (k1 i j * k2 i j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        _ = (p' j : ℂ) * (1 / 4) := by rw [hval]
    have hE12 : ∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (k1 i j * k2 i j) = 1 / 4 := by
      rw [Finset.sum_comm]
      simp_rw [hinner, ← Finset.sum_mul, hp'_sum, one_mul]
    rw [show cov12 = (∑ i, ∑ j, (p i : ℂ) * (p' j : ℂ) * (k1 i j * k2 i j)) - mean1 * mean2 from rfl,
      hE12, hmean1, hmean2]
    norm_num
  refine ⟨hcov, hvar1, ?_⟩
  rw [hcov, hvar1]
  norm_num

end QatlibQuantumMachineLearning.Papers.AltLayProjK23
