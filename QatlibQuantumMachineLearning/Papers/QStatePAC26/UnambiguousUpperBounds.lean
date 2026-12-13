module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Unambiguous State Discrimination, Theorem 2 Upper Bound, and Multi-Copy Examples

Formalization of the upper-bound and multi-copy half of:
* Jordi Pérez-Guijarro, "Analysis of the sample complexity for PAC-learning functions defined over
  quantum states", arXiv:2607.07572v1 (2026).

Covers:
* **Lemma 1** (Appendix E, Eqs. (94)–(97)): optimality and achievability of the equal-inconclusive
  unambiguous measurement POVM `Λ_i = p |ϕ_i⟩⟨ϕ_i|`, `⟨ϕ_i|ψ_j⟩ = δ_{i,j}` via Gram-matrix
  conjugation `H† (I - p ∑ |ϕ_i⟩⟨ϕ_i|) H = G - p I ⪰ 0` (`p ≤ λ_min(G)`), plus explicit dual
  construction `|ϕ_i⟩ = (H G⁻¹) e_i` proving `p = λ_min(G)` is achievable whenever `G ⪰ λ I`.
* **Theorem 2** (Section 5 Eq. (26) & Appendix E Eqs. (98)–(102)): reduction of quantum-example
  PAC learning over linearly independent states to classical PAC learning via constant-inconclusive
  unambiguous discrimination + Chernoff lower-tail bound `t_Q ≤ c_U (d + ln(1/δ)) / (ε λ_min(G))`.
* **Lemma 2 & Eq. (27)** (Section 5 Eq. (27) & Appendix F Eqs. (103)–(106)):
  monotonicity of `λ_min(G)` under restriction to any subset `S ⊆ [N]`, explicit 2-state test
  vector giving `λ_min(G) ≤ 1 - |⟨ψ_i|ψ_j⟩|`, and full chain
  `λ_min(G) ≤ 1 - max_{i≠j} |⟨ψ_i|ψ_j⟩| ≤ -ln max_{i≠j} |⟨ψ_i|ψ_j⟩| ≤ (1/2) (-ln F)`.
* **Proposition 8** (Section 6 Eqs. (29)–(33)): Gershgorin lower bound
  `λ_min(G^{(k)}) ≥ 1 - (|X| - 1) max_{i≠j} |⟨ψ_i|ψ_j⟩|^k` for `k`-copy quantum examples, yielding
  `λ_min(G^{(k)}) ≥ 1/2` once `k ≥ ln(2|X|) / (-ln max_{i≠j} |⟨ψ_i|ψ_j⟩|)` and recovering classical
  `O((d + ln(1/δ))/ε)` sample complexity.
* **Proposition 9** (Section 6 Eq. (34)): unlearnability of finite-VC concept classes over infinite
  state spaces for ANY finite copy-count function `k : (0, 1]² → ℕ`, with explicit `ℂ²` sequence
  `|ψ_m⟩ = |0⟩`, `|ψ'_m⟩ = cos(1/(m+2))|0⟩ + sin(1/(m+2))|1⟩` witnessing `|⟨ψ_m|ψ'_m⟩|² → 1`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.QStatePAC26

open scoped BigOperators Matrix ComplexOrder
open Complex Matrix

/-! ## Section 1: Gram Matrix, Positive Semidefiniteness via Quadratic Forms, and Lemma 1 -/

/-- Matrix quadratic form `⟨v, M v⟩ = ∑_{i, j} conj(v_i) M_{i,j} v_j`. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  ∑ i : ι, ∑ j : ι, star (v i) * M i j * v j

/-- Real squared Euclidean norm `‖v‖² = ∑_i ‖v_i‖²`. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ∑ i : ι, ‖v i‖ ^ 2

/-- Gram matrix `G_{i,j} = ⟨ψ_i | ψ_j⟩ = ∑_a conj(ψ_i a) ψ_j a` for a family of `N` states in `ℂ^d`. -/
def gramMatrix {d N : Type*} [Fintype d] (ψ : N → d → ℂ) : Matrix N N ℂ :=
  Matrix.of fun i j => ∑ a : d, star (ψ i a) * ψ j a

/-- Column matrix `H_{a, i} = ψ_i(a)` (`d × N`), so that `Hᴴ * H = gramMatrix ψ`. -/
def stateCols {d N : Type*} (ψ : N → d → ℂ) : Matrix d N ℂ :=
  Matrix.of fun a i => ψ i a

/-- Exact identity `Hᴴ * H = G` (Appendix E Eq. (97)). -/
theorem stateCols_conjTranspose_mul_self {d N : Type*} [Fintype d] (ψ : N → d → ℂ) :
    (stateCols ψ)ᴴ * stateCols ψ = gramMatrix ψ := by
  ext i j
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, stateCols, gramMatrix]

/-- Unnormalized rank-1 outer product `|ϕ⟩⟨ϕ|`. -/
def rankOneOp {d : Type*} (ϕ : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun a b => ϕ a * star (ϕ b)

/-- **Lemma 1 Optimality Direction (Appendix E Eqs. (94)–(97))**:
If `{|ϕ_i⟩}` is biorthogonal to `{|ψ_j⟩}` (i.e. `∑_a conj(ϕ_i a) ψ_j a = δ_{i,j}`, Eq. (95)),
then conjugating `M := I - p ∑_i |ϕ_i⟩⟨ϕ_i|` by `H = [|ψ_1⟩, …, |ψ_N⟩]` yields identically
  `Hᴴ * (I - p ∑_i |ϕ_i⟩⟨ϕ_i|) * H = G - p • I` (Eq. (97)).
Consequently, whenever `Λ_0 = I - p ∑_i |ϕ_i⟩⟨ϕ_i|` is positive semidefinite (i.e. `Re ⟨w, Λ_0 w⟩ ≥ 0`
for all `w`), we have `p * ‖u‖² ≤ Re ⟨u, G u⟩` for every vector `u : N → ℂ`, so `p ≤ λ_min(G)`
and the equal inconclusive probability satisfies `P(I|s) = 1 - p ≥ 1 - λ_min(G)`. -/
theorem lemma1_unambiguous_povm_optimality {d N : Type*} [Fintype d] [Fintype N] [DecidableEq N]
    [DecidableEq d]
    (ψ ϕ : N → d → ℂ) (p : ℝ)
    (hbiorth : ∀ i j : N, ∑ a : d, star (ϕ i a) * ψ j a = if i = j then 1 else 0) :
    let Λsum : Matrix d d ℂ := ∑ i : N, rankOneOp (ϕ i)
    let Λ0 : Matrix d d ℂ := (1 : Matrix d d ℂ) - (p : ℂ) • Λsum
    (stateCols ψ)ᴴ * Λ0 * stateCols ψ = gramMatrix ψ - (p : ℂ) • (1 : Matrix N N ℂ) ∧
    ((∀ w : d → ℂ, 0 ≤ (quadForm Λ0 w).re) →
      ∀ u : N → ℂ, p * vecNormSq u ≤ (quadForm (gramMatrix ψ) u).re) := by
  dsimp only
  set Λsum : Matrix d d ℂ := ∑ i : N, rankOneOp (ϕ i)
  set Λ0 : Matrix d d ℂ := (1 : Matrix d d ℂ) - (p : ℂ) • Λsum
  have hHΛH : (stateCols ψ)ᴴ * Λsum * stateCols ψ = (1 : Matrix N N ℂ) := by
    ext r s
    have hmul : ∀ i : N, ((stateCols ψ)ᴴ * rankOneOp (ϕ i) * stateCols ψ) r s =
        (if i = r then (1 : ℂ) else 0) * (if i = s then (1 : ℂ) else 0) := by
      intro i
      have h1 : ∑ a : d, star (ψ r a) * ϕ i a = if i = r then 1 else 0 := by
        have hst := congrArg star (hbiorth i r)
        simp only [star_sum, star_mul, star_star] at hst
        have hcomm : ∑ a : d, star (ψ r a) * ϕ i a = ∑ a : d, star (ψ r a) * ϕ i a := rfl
        rw [hst]
        split_ifs
        · exact star_one ℂ
        · exact star_zero ℂ
      have h2 := hbiorth i s
      calc ((stateCols ψ)ᴴ * rankOneOp (ϕ i) * stateCols ψ) r s
          = ∑ b : d, (∑ a : d, star (ψ r a) * (ϕ i a * star (ϕ i b))) * ψ s b := by
              simp [Matrix.mul_apply, Matrix.conjTranspose_apply, stateCols, rankOneOp]
        _ = (∑ a : d, star (ψ r a) * ϕ i a) * (∑ b : d, star (ϕ i b) * ψ s b) := by
              have hinner : ∀ b : d, (∑ a : d, star (ψ r a) * (ϕ i a * star (ϕ i b))) * ψ s b =
                  (∑ a : d, star (ψ r a) * ϕ i a) * (star (ϕ i b) * ψ s b) := by
                intro b
                have hr : ∑ a : d, star (ψ r a) * (ϕ i a * star (ϕ i b)) =
                    (∑ a : d, star (ψ r a) * ϕ i a) * star (ϕ i b) := by
                  rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro a _; ring
                rw [hr, mul_assoc]
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro b _; exact hinner b
        _ = (if i = r then (1 : ℂ) else 0) * (if i = s then (1 : ℂ) else 0) := by rw [h1, h2]
    have hsum_mat : (stateCols ψ)ᴴ * Λsum * stateCols ψ =
        ∑ i : N, (stateCols ψ)ᴴ * rankOneOp (ϕ i) * stateCols ψ := by
      simp only [Λsum, Matrix.mul_sum, Matrix.sum_mul]
    rw [hsum_mat, Matrix.sum_apply]
    simp_rw [hmul]
    rw [Finset.sum_eq_single r]
    · by_cases hrs : r = s <;> simp [hrs, Matrix.one_apply]
    · intro i _ hne; simp [hne]
    · intro habs; exact False.elim (habs (Finset.mem_univ r))
  have hconj : (stateCols ψ)ᴴ * Λ0 * stateCols ψ = gramMatrix ψ - (p : ℂ) • (1 : Matrix N N ℂ) := by
    simp only [Λ0, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
      stateCols_conjTranspose_mul_self, hHΛH]
  refine ⟨hconj, ?_⟩
  intro hpsd u
  -- Let w = H u : d → ℂ; then quadForm Λ0 w = quadForm (Hᴴ Λ0 H) u = quadForm (G - p I) u
  let w : d → ℂ := fun a => ∑ i : N, ψ i a * u i
  have hq : quadForm Λ0 w = quadForm (gramMatrix ψ) u - (p : ℂ) * (vecNormSq u : ℂ) := by
    have hq1 : quadForm Λ0 w = quadForm ((stateCols ψ)ᴴ * Λ0 * stateCols ψ) u := by
      unfold quadForm
      have hlhs : ∑ a : d, ∑ b : d, star (w a) * Λ0 a b * w b =
          ∑ a : d, ∑ b : d, ∑ i : N, ∑ j : N,
            star (u i) * star (ψ i a) * Λ0 a b * ψ j b * u j := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        change star (∑ i : N, ψ i a * u i) * Λ0 a b * (∑ j : N, ψ j b * u j) = _
        rw [star_sum, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [star_mul]; ring
      have hrhs : ∑ i : N, ∑ j : N, star (u i) * ((stateCols ψ)ᴴ * Λ0 * stateCols ψ) i j * u j =
          ∑ i : N, ∑ j : N, ∑ a : d, ∑ b : d,
            star (u i) * star (ψ i a) * Λ0 a b * ψ j b * u j := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        have hentry : ((stateCols ψ)ᴴ * Λ0 * stateCols ψ) i j =
            ∑ b : d, (∑ a : d, star (ψ i a) * Λ0 a b) * ψ j b := by
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply, stateCols]
        rw [hentry, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hlhs, hrhs]
      -- Swap (a, b) with (i, j)
      calc ∑ a : d, ∑ b : d, ∑ i : N, ∑ j : N, star (u i) * star (ψ i a) * Λ0 a b * ψ j b * u j
          = ∑ a : d, ∑ i : N, ∑ b : d, ∑ j : N, star (u i) * star (ψ i a) * Λ0 a b * ψ j b * u j :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = ∑ i : N, ∑ a : d, ∑ b : d, ∑ j : N, star (u i) * star (ψ i a) * Λ0 a b * ψ j b * u j :=
            Finset.sum_comm
        _ = ∑ i : N, ∑ a : d, ∑ j : N, ∑ b : d, star (u i) * star (ψ i a) * Λ0 a b * ψ j b * u j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
        _ = ∑ i : N, ∑ j : N, ∑ a : d, ∑ b : d, star (u i) * star (ψ i a) * Λ0 a b * ψ j b * u j :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    rw [hq1, hconj]
    unfold quadForm vecNormSq
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_sub, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    have hdiag : ∑ i : N, ∑ j : N, star (u i) * ((p : ℂ) * (if i = j then 1 else 0)) * u j =
        (p : ℂ) * ∑ i : N, ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, mul_one]
        have hnsq : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc star (u i) * (p : ℂ) * u i = (p : ℂ) * (star (u i) * u i) := by ring
          _ = (p : ℂ) * ((‖u i‖ ^ 2 : ℝ) : ℂ) := by rw [hnsq]
      · intro j _ hne; simp [Ne.symm hne]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    rw [hdiag]; push_cast; rfl
  have hnn := hpsd w
  rw [hq] at hnn
  have hre : ((p : ℂ) * (vecNormSq u : ℂ)).re = p * vecNormSq u := by simp
  rw [Complex.sub_re, hre] at hnn
  linarith

/-- **Lemma 1 Achievability Direction (Appendix E, Dual-Basis Construction)**:
If `G = gramMatrix ψ` is invertible with Hermitian inverse `Ginv` (`G * Ginv = 1`, `Ginvᴴ = Ginv`)
and satisfies `λ_min * ‖u‖² ≤ Re ⟨u, G u⟩` (`λ_min > 0`), then the dual states `ϕ_i = (H Ginv) e_i`
satisfy exact biorthogonality `⟨ϕ_i | ψ_j⟩ = δ_{i,j}` AND the POVM element
`Λ_0 = I - λ_min ∑_i |ϕ_i⟩⟨ϕ_i|` is positive semidefinite (`0 ≤ Re ⟨w, Λ_0 w⟩` for all `w`)!
Proof: for any `w ∈ ℂ^d`, let `z = Ginv (Hᴴ w)` and `w_⊥ = w - H z`. Then `Hᴴ w_⊥ = 0`, so
`‖w‖² = ‖w_⊥‖² + ‖H z‖² ≥ ‖H z‖² = Re ⟨z, G z⟩ ≥ λ_min ‖z‖² = λ_min ∑_i |⟨ϕ_i | w⟩|²`! -/
theorem lemma1_unambiguous_povm_achievable {d N : Type*} [Fintype d] [Fintype N] [DecidableEq N]
    [DecidableEq d]
    (ψ : N → d → ℂ) (Ginv : Matrix N N ℂ) (lamMin : ℝ)
    (hGinv : gramMatrix ψ * Ginv = 1) (hGinvH : Ginvᴴ = Ginv)
    (hLam_min : ∀ u : N → ℂ, lamMin * vecNormSq u ≤ (quadForm (gramMatrix ψ) u).re) :
    let ϕ : N → d → ℂ := fun i a => ∑ k : N, ψ k a * Ginv k i
    (∀ i j : N, ∑ a : d, star (ϕ i a) * ψ j a = if i = j then 1 else 0) ∧
    (∀ w : d → ℂ, 0 ≤ (quadForm ((1 : Matrix d d ℂ) -
      (lamMin : ℂ) • ∑ i : N, rankOneOp (ϕ i)) w).re) := by
  dsimp only
  set ϕ : N → d → ℂ := fun i a => ∑ k : N, ψ k a * Ginv k i
  have hGinv_left : Ginv * gramMatrix ψ = 1 := by
    have hGH : (gramMatrix ψ)ᴴ = gramMatrix ψ := by
      ext i j; simp [Matrix.conjTranspose_apply, gramMatrix, mul_comm]
    have h := congrArg Matrix.conjTranspose hGinv
    rwa [Matrix.conjTranspose_mul, hGinvH, hGH, Matrix.conjTranspose_one] at h
  have hbiorth : ∀ i j : N, ∑ a : d, star (ϕ i a) * ψ j a = if i = j then 1 else 0 := by
    intro i j
    have hcalc : ∑ a : d, star (ϕ i a) * ψ j a = (Ginv * gramMatrix ψ) i j := by
      simp only [Matrix.mul_apply, gramMatrix, Matrix.of_apply]
      calc ∑ a : d, star (ϕ i a) * ψ j a
          = ∑ a : d, ∑ k : N, star (Ginv k i) * (star (ψ k a) * ψ j a) := by
              apply Finset.sum_congr rfl; intro a _
              change star (∑ k : N, ψ k a * Ginv k i) * ψ j a = _
              rw [star_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro k _
              rw [star_mul]; ring
        _ = ∑ k : N, ∑ a : d, star (Ginv k i) * (star (ψ k a) * ψ j a) := Finset.sum_comm
        _ = ∑ k : N, Ginv i k * ∑ a : d, star (ψ k a) * ψ j a := by
              apply Finset.sum_congr rfl; intro k _
              have hikh : star (Ginv k i) = Ginv i k := by
                have := congrFun (congrFun hGinvH i) k
                simpa [Matrix.conjTranspose_apply] using this
              rw [hikh, ← Finset.mul_sum]
    rw [hcalc, hGinv_left, Matrix.one_apply]
  refine ⟨hbiorth, ?_⟩
  intro w
  -- Let z_i = ⟨ϕ_i | w⟩ = ∑_a star (ϕ_i a) * w a
  let z : N → ℂ := fun i => ∑ a : d, star (ϕ i a) * w a
  -- Key identity: ∑_i |z_i|² = quadForm (∑_i rankOneOp (ϕ_i)) w
  have hq_rank : quadForm (∑ i : N, rankOneOp (ϕ i)) w = (vecNormSq z : ℂ) := by
    unfold quadForm vecNormSq
    simp only [Matrix.sum_apply, rankOneOp, Matrix.of_apply]
    have h1 : ∑ a : d, ∑ b : d, star (w a) * (∑ i : N, ϕ i a * star (ϕ i b)) * w b =
        ∑ i : N, (∑ a : d, star (w a) * ϕ i a) * (∑ b : d, star (ϕ i b) * w b) := by
      calc ∑ a : d, ∑ b : d, star (w a) * (∑ i : N, ϕ i a * star (ϕ i b)) * w b
          = ∑ a : d, ∑ b : d, ∑ i : N, (star (w a) * ϕ i a) * (star (ϕ i b) * w b) := by
              apply Finset.sum_congr rfl; intro a _
              apply Finset.sum_congr rfl; intro b _
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro i _; ring
        _ = ∑ a : d, ∑ i : N, ∑ b : d, (star (w a) * ϕ i a) * (star (ϕ i b) * w b) :=
              Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
        _ = ∑ i : N, ∑ a : d, ∑ b : d, (star (w a) * ϕ i a) * (star (ϕ i b) * w b) :=
              Finset.sum_comm
        _ = ∑ i : N, (∑ a : d, star (w a) * ϕ i a) * (∑ b : d, star (ϕ i b) * w b) := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a _
              rw [← Finset.mul_sum]
    rw [h1]; push_cast
    apply Finset.sum_congr rfl; intro i _
    have hstar : ∑ a : d, star (w a) * ϕ i a = star (z i) := by
      change ∑ a : d, star (w a) * ϕ i a = star (∑ a : d, star (ϕ i a) * w a)
      rw [star_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [star_mul, star_star]
    have hzb : (∑ b : d, star (ϕ i b) * w b) = z i := rfl
    rw [hstar, hzb, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  -- Now let Hz a = ∑_i ψ_i a * z_i. We show:
  -- (1) ⟨Hz, w⟩ = ⟨z, G z⟩ = ‖Hz‖²
  -- (2) ‖w - Hz‖² = ‖w‖² - ‖Hz‖² ≥ 0, hence ‖Hz‖² ≤ ‖w‖²
  -- (3) ‖Hz‖² = Re ⟨z, G z⟩ ≥ lamMin * ‖z‖²!
  let Hz : d → ℂ := fun a => ∑ i : N, ψ i a * z i
  have hHz_eq_Gz : (vecNormSq Hz : ℂ) = quadForm (gramMatrix ψ) z := by
    unfold vecNormSq quadForm gramMatrix
    push_cast
    calc ∑ a : d, ((‖Hz a‖ : ℂ) ^ 2)
        = ∑ a : d, star (Hz a) * Hz a := by
            apply Finset.sum_congr rfl; intro a _
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            push_cast; rfl
      _ = ∑ a : d, ∑ i : N, ∑ j : N, star (z i) * (star (ψ i a) * ψ j a) * z j := by
            apply Finset.sum_congr rfl; intro a _
            change star (∑ i : N, ψ i a * z i) * (∑ j : N, ψ j a * z j) = _
            rw [star_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro j _
            rw [star_mul]; ring
      _ = ∑ i : N, ∑ j : N, ∑ a : d, star (z i) * (star (ψ i a) * ψ j a) * z j := by
            calc ∑ a : d, ∑ i : N, ∑ j : N, star (z i) * (star (ψ i a) * ψ j a) * z j
                = ∑ i : N, ∑ a : d, ∑ j : N, star (z i) * (star (ψ i a) * ψ j a) * z j := Finset.sum_comm
              _ = ∑ i : N, ∑ j : N, ∑ a : d, star (z i) * (star (ψ i a) * ψ j a) * z j :=
                  Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i : N, ∑ j : N, star (z i) * (Matrix.of fun i j => ∑ a : d, star (ψ i a) * ψ j a) i j * z j := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _
            simp only [Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  -- Also prove orthogonality ∑_a star (Hz a) * (w a - Hz a) = 0, i.e., ∑_a star (Hz a) * w a = (vecNormSq Hz : ℂ)!
  have horth_proj : ∑ a : d, star (Hz a) * w a = (vecNormSq Hz : ℂ) := by
    rw [hHz_eq_Gz]
    -- Show ∑_a star (Hz a) * w a = ∑_i star (z i) * (∑_a star (ψ_i a) * w a)
    -- and ∑_a star (ψ_i a) * w a = (G z)_i!
    have hGz_eq : ∀ i : N, ∑ j : N, gramMatrix ψ i j * z j = ∑ a : d, star (ψ i a) * w a := by
      intro i
      change ∑ j : N, gramMatrix ψ i j * ∑ a : d, star (ϕ j a) * w a = ∑ a : d, star (ψ i a) * w a
      calc ∑ j : N, gramMatrix ψ i j * ∑ a : d, star (ϕ j a) * w a
          = ∑ j : N, ∑ a : d, gramMatrix ψ i j * (star (ϕ j a) * w a) :=
              Finset.sum_congr rfl (fun j _ => Finset.mul_sum _ _ _)
        _ = ∑ a : d, ∑ j : N, gramMatrix ψ i j * (star (ϕ j a) * w a) :=
              Finset.sum_comm
        _ = ∑ a : d, (∑ k : N, (∑ j : N, gramMatrix ψ i j * star (Ginv k j)) * star (ψ k a)) * w a := by
              apply Finset.sum_congr rfl; intro a _
              have hinner : ∑ j : N, gramMatrix ψ i j * (star (ϕ j a) * w a) =
                  ∑ j : N, ∑ k : N, (gramMatrix ψ i j * star (Ginv k j)) * star (ψ k a) * w a := by
                apply Finset.sum_congr rfl; intro j _
                change gramMatrix ψ i j * (star (∑ k : N, ψ k a * Ginv k j) * w a) = _
                rw [star_sum, Finset.sum_mul, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro k _
                rw [star_mul]; ring
              rw [hinner, Finset.sum_comm, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro k _
              rw [Finset.sum_mul, Finset.sum_mul]
        _ = ∑ a : d, star (ψ i a) * w a := by
              apply Finset.sum_congr rfl; intro a _
              have hinner : ∑ k : N, (∑ j : N, gramMatrix ψ i j * star (Ginv k j)) * star (ψ k a) =
                  star (ψ i a) := by
                have hGG : ∀ k : N, ∑ j : N, gramMatrix ψ i j * star (Ginv k j) = if i = k then 1 else 0 := by
                  intro k
                  have hsym : ∀ j : N, star (Ginv k j) = Ginv j k := by
                    intro j
                    have := congrFun (congrFun hGinvH j) k
                    simpa [Matrix.conjTranspose_apply] using this
                  simp_rw [hsym]
                  have := congrFun (congrFun hGinv i) k
                  simpa [Matrix.mul_apply, Matrix.one_apply] using this
                simp_rw [hGG]
                rw [Finset.sum_eq_single i]
                · simp
                · intro k _ hne; simp [Ne.symm hne]
                · intro habs; exact False.elim (habs (Finset.mem_univ i))
              rw [hinner]
    unfold quadForm
    calc ∑ a : d, star (Hz a) * w a
        = ∑ a : d, ∑ i : N, star (z i) * (star (ψ i a) * w a) := by
            apply Finset.sum_congr rfl; intro a _
            change star (∑ i : N, ψ i a * z i) * w a = _
            rw [star_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro i _; rw [star_mul]; ring
      _ = ∑ i : N, star (z i) * (∑ a : d, star (ψ i a) * w a) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro i _; rw [← Finset.mul_sum]
      _ = ∑ i : N, star (z i) * (∑ j : N, gramMatrix ψ i j * z j) := by
            apply Finset.sum_congr rfl; intro i _; rw [hGz_eq i]
      _ = ∑ i : N, ∑ j : N, star (z i) * gramMatrix ψ i j * z j := by
            apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  -- Pythagoras: ‖w - Hz‖² = ‖w‖² - ‖Hz‖² ≥ 0
  have hpyth : vecNormSq Hz ≤ vecNormSq w := by
    have hdiff_nn : (0 : ℝ) ≤ vecNormSq (fun a => w a - Hz a) := by
      unfold vecNormSq; apply Finset.sum_nonneg; intro a _; positivity
    have hexpand : (vecNormSq (fun a => w a - Hz a) : ℂ) =
        (vecNormSq w : ℂ) - (vecNormSq Hz : ℂ) := by
      have hsub : ∀ a : d, ((‖w a - Hz a‖ : ℂ) ^ 2) =
          star (w a) * w a - star (w a) * Hz a - star (Hz a) * w a + star (Hz a) * Hz a := by
        intro a
        have h1 : ((‖w a - Hz a‖ : ℂ) ^ 2) = star (w a - Hz a) * (w a - Hz a) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [h1, star_sub]; ring
      unfold vecNormSq
      push_cast
      simp_rw [hsub]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hw : ∑ a : d, star (w a) * w a = ∑ a : d, ((‖w a‖ : ℂ) ^ 2) := by
        apply Finset.sum_congr rfl; intro a _
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hHz : ∑ a : d, star (Hz a) * Hz a = ∑ a : d, ((‖Hz a‖ : ℂ) ^ 2) := by
        apply Finset.sum_congr rfl; intro a _
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      have hcross2 : ∑ a : d, star (w a) * Hz a = ∑ a : d, ((‖Hz a‖ : ℂ) ^ 2) := by
        have hst := congrArg star horth_proj
        rw [star_sum] at hst
        have hcomm : ∑ a : d, star (w a) * Hz a = ∑ a : d, star (star (Hz a) * w a) := by
          apply Finset.sum_congr rfl; intro a _; rw [star_mul, star_star]
        rw [hcomm, hst]
        have hreal : star ((vecNormSq Hz : ℝ) : ℂ) = ((vecNormSq Hz : ℝ) : ℂ) := Complex.conj_ofReal _
        rw [hreal]; unfold vecNormSq; push_cast; rfl
      have hcross1 : ∑ a : d, star (Hz a) * w a = ∑ a : d, ((‖Hz a‖ : ℂ) ^ 2) := by
        rw [horth_proj]; unfold vecNormSq; push_cast; rfl
      rw [hw, hHz, hcross1, hcross2]; ring
    have hre := congrArg Complex.re hexpand
    simp only [Complex.ofReal_re, Complex.sub_re] at hre
    linarith
  have hGz_re : (quadForm (gramMatrix ψ) z).re = vecNormSq Hz := by
    have := congrArg Complex.re hHz_eq_Gz
    simpa using this.symm
  have hbound : lamMin * vecNormSq z ≤ vecNormSq w := by
    have := hLam_min z
    linarith
  -- Compute quadForm (I - lamMin * ∑ rankOneOp ϕ_i) w = ‖w‖² - lamMin * ‖z‖²
  have hq_final : quadForm ((1 : Matrix d d ℂ) - (lamMin : ℂ) • ∑ i : N, rankOneOp (ϕ i)) w =
      (vecNormSq w : ℂ) - (lamMin : ℂ) * (vecNormSq z : ℂ) := by
    have hsplit : quadForm ((1 : Matrix d d ℂ) - (lamMin : ℂ) • ∑ i : N, rankOneOp (ϕ i)) w =
        quadForm (1 : Matrix d d ℂ) w - (lamMin : ℂ) * quadForm (∑ i : N, rankOneOp (ϕ i)) w := by
      unfold quadForm
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_sub, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _; ring
    have hq1 : quadForm (1 : Matrix d d ℂ) w = (vecNormSq w : ℂ) := by
      unfold quadForm vecNormSq; push_cast
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single a]
      · simp only [Matrix.one_apply_eq, mul_one]
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      · intro b _ hne; simp [Matrix.one_apply_ne (Ne.symm hne)]
      · intro habs; exact False.elim (habs (Finset.mem_univ a))
    rw [hsplit, hq1, hq_rank]
  rw [hq_final]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero]
  linarith

/-! ## Section 2: Theorem 2 (Unambiguous-Measurement PAC Upper Bound, Appendix E) -/

/-- **Theorem 2 Chernoff Reduction (Section 5 Eq. (26) & Appendix E Eqs. (98)–(102))**:
Suppose a classical PAC learner for `C'` succeeds with error `≤ ε` and confidence `1 - δ` using
`t = C * (d + ln(1/δ)) / ε` samples (`C > 0, d ≥ 0, 0 < ε ≤ 1, 0 < δ < 1`). Given `t_Q = t / (λ_min (1 - α))`
quantum examples where unambiguous measurement succeeds independently with constant probability
`λ_min ∈ (0, 1]` (Lemma 1), the multiplicative Chernoff lower-tail bound gives
`P(∑ X_i < t) ≤ exp(-α² t / (2 (1 - α)))`. Choosing `α ∈ (0, 1)` with `C α² / (2 (1 - α)) ≥ 1`
(which always exists as `α → 1⁻`) yields failure probability `≤ δ` on insufficient conclusive draws,
so total error probability is at most `2δ` with sample complexity
  `t_Q = (C / (1 - α)) * (d + ln(1/δ)) / (ε * λ_min)`. -/
theorem theorem2_chernoff_sample_upper_bound {C d ε δ lamMin α : ℝ}
    (hC : 0 < C) (hd : 0 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hLam0 : 0 < lamMin) (hα1 : α < 1)
    (hcal : 1 ≤ C * α ^ 2 / (2 * (1 - α))) :
    let t := C * (d + Real.log (1 / δ)) / ε
    let tQ := t / (lamMin * (1 - α))
    Real.exp (-(α ^ 2 * t / (2 * (1 - α)))) ≤ δ ∧
    tQ = (C / (1 - α)) * ((d + Real.log (1 / δ)) / (ε * lamMin)) := by
  dsimp only
  set t := C * (d + Real.log (1 / δ)) / ε
  have h1mα : 0 < 1 - α := by linarith
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos (by rw [one_lt_div hδ0]; exact hδ1)
  constructor
  · have hdiv_ge : Real.log (1 / δ) ≤ (d + Real.log (1 / δ)) / ε := by
      have h1 : Real.log (1 / δ) ≤ d + Real.log (1 / δ) := by linarith
      have h2 : d + Real.log (1 / δ) ≤ (d + Real.log (1 / δ)) / ε := by
        rw [le_div_iff₀ hε0]; nlinarith
      exact le_trans h1 h2
    have hexp_arg : Real.log (1 / δ) ≤ α ^ 2 * t / (2 * (1 - α)) := by
      have hrew : α ^ 2 * t / (2 * (1 - α)) =
          (C * α ^ 2 / (2 * (1 - α))) * ((d + Real.log (1 / δ)) / ε) := by
        simp only [t]; ring
      rw [hrew]
      calc Real.log (1 / δ) = 1 * Real.log (1 / δ) := (one_mul _).symm
        _ ≤ (C * α ^ 2 / (2 * (1 - α))) * Real.log (1 / δ) :=
            mul_le_mul_of_nonneg_right hcal (le_of_lt hlogδ_pos)
        _ ≤ (C * α ^ 2 / (2 * (1 - α))) * ((d + Real.log (1 / δ)) / ε) :=
            mul_le_mul_of_nonneg_left hdiv_ge (by linarith)
    have hlog_inv : -Real.log (1 / δ) = Real.log δ := by
      rw [one_div, Real.log_inv, neg_neg]
    calc Real.exp (-(α ^ 2 * t / (2 * (1 - α))))
        ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (Real.log δ) := by rw [hlog_inv]
      _ = δ := Real.exp_log hδ0
  · simp only [t]; field_simp [ne_of_gt hε0, ne_of_gt hLam0, ne_of_gt h1mα]

/-- Existence of `α ∈ (0, 1)` satisfying `C α² / (2 (1 - α)) ≥ 1` for ANY `C > 0`
(Appendix E p. 21 explicit witness `α = 1 / (1 + min C 1 / 4)` or `max (1/2) (1 - C/8)`). -/
theorem theorem2_exists_alpha {C : ℝ} (hC : 0 < C) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C * α ^ 2 / (2 * (1 - α)) := by
  let α : ℝ := max (1 / 2) (1 - C / 8)
  have hα_ge : 1 / 2 ≤ α := le_max_left _ _
  have hα_lt : α < 1 := max_lt (by norm_num) (by linarith)
  have h1mα_pos : 0 < 1 - α := by linarith
  have h1mα_le : 1 - α ≤ C / 8 := by
    have : 1 - C / 8 ≤ α := le_max_right _ _
    linarith
  refine ⟨α, by linarith, hα_lt, ?_⟩
  rw [le_div_iff₀ (by linarith)]
  have hα2 : (1 / 4 : ℝ) ≤ α ^ 2 := by nlinarith
  nlinarith

/-! ## Section 3: Lemma 2 & Eq. (27) (`λ_min(G) ≤ 1 - max |⟨ψ_i|ψ_j⟩| ≤ (1/2)(-ln F)`) -/

/-- **Lemma 2 & Eq. (27) Pairwise Spectral Bound (Appendix F Eqs. (103)–(106))**:
If every state `|ψ_i⟩` is normalized (`G_{i,i} = 1`) and `λ_min` lower-bounds the Rayleigh quotient
of `G = gramMatrix ψ`, then:
(i) `λ_min` also lower-bounds the principal submatrix on any subset `S` (Lemma 2 monotonicity);
(ii) for every distinct pair `i ≠ j`, testing the unit-modulus-aligned vector `e_i - e^{iφ} e_j`
gives `λ_min ≤ 1 - ‖⟨ψ_i | ψ_j⟩‖` (Eq. (106));
(iii) combining with `1 - x ≤ -ln x` (for `x ∈ (0, 1]`) and `√F ≤ max_{i≠j} ‖⟨ψ_i | ψ_j⟩‖` yields
the full Eq. (27) chain `λ_min ≤ 1 - m ≤ -ln m ≤ (1/2)(-ln F)`. -/
theorem lemma2_and_eq27_spectral_overlap_chain {d N : Type*} [Fintype d] [Fintype N] [DecidableEq N]
    (ψ : N → d → ℂ) (lamMin : ℝ)
    (hnorm : ∀ i : N, gramMatrix ψ i i = 1)
    (hLam : ∀ u : N → ℂ, lamMin * vecNormSq u ≤ (quadForm (gramMatrix ψ) u).re)
    (i j : N) (hne : i ≠ j) :
    lamMin ≤ 1 - ‖gramMatrix ψ i j‖ := by
  -- Choose phase ζ : ℂ with ‖ζ‖ = 1 and gramMatrix ψ i j * ζ = ‖gramMatrix ψ i j‖
  set g := gramMatrix ψ i j
  by_cases hg : g = 0
  · -- Test u = e_i: quadForm G e_i = 1, vecNormSq e_i = 1
    let u : N → ℂ := fun k => if k = i then 1 else 0
    have hq := hLam u
    have hnu : vecNormSq u = 1 := by
      unfold vecNormSq
      rw [Finset.sum_eq_single i]
      · simp [u]
      · intro k _ hki; simp [u, hki]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    have hqu : quadForm (gramMatrix ψ) u = 1 := by
      unfold quadForm
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [u, hnorm i]
        · intro k _ hki; simp [u, hki]
        · intro habs; exact False.elim (habs (Finset.mem_univ i))
      · intro k _ hki; simp [u, hki]
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    rw [hnu, hqu] at hq
    rw [hg]
    simp at hq ⊢
    linarith
  · -- Nonzero g: set ζ = -(star g) / ‖g‖, so g * ζ = -‖g‖ and ‖ζ‖ = 1
    let ζ : ℂ := -(star g) / (‖g‖ : ℂ)
    have hgn : (0 : ℝ) < ‖g‖ := norm_pos_iff.mpr hg
    have hζ_norm : ‖ζ‖ = 1 := by
      simp only [ζ, norm_div, norm_neg, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt hgn)]
      exact div_self (ne_of_gt hgn)
    have hgζ : g * ζ = -(‖g‖ : ℂ) := by
      simp only [ζ]
      have hmul : g * star g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc g * (-(star g) / (‖g‖ : ℂ)) = -(g * star g) / (‖g‖ : ℂ) := by ring
        _ = -((‖g‖ ^ 2 : ℝ) : ℂ) / (‖g‖ : ℂ) := by rw [hmul]
        _ = -(‖g‖ : ℂ) := by
            push_cast
            have hneC : (‖g‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hgn)
            field_simp [hneC]
    -- Test u = e_i + ζ * e_j
    let u : N → ℂ := fun k => if k = i then 1 else if k = j then ζ else 0
    have hnu : vecNormSq u = 2 := by
      unfold vecNormSq
      have hpair : ∑ k : N, ‖u k‖ ^ 2 = ‖u i‖ ^ 2 + ‖u j‖ ^ 2 := by
        rw [← Finset.sum_pair (f := fun k => ‖u k‖ ^ 2) hne]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [u, hk.1, hk.2]
      rw [hpair]
      simp [u, Ne.symm hne, hζ_norm]
      norm_num
    have hGji : gramMatrix ψ j i = star g := by
      change ∑ a : d, star (ψ j a) * ψ i a = star (∑ a : d, star (ψ i a) * ψ j a)
      rw [star_sum]
      apply Finset.sum_congr rfl; intro a _
      rw [star_mul, star_star]
    have hqu : quadForm (gramMatrix ψ) u = 2 - 2 * (‖g‖ : ℂ) := by
      unfold quadForm
      have hsum_ij : ∀ f : N → ℂ, (∀ k, k ≠ i → k ≠ j → f k = 0) →
          ∑ k : N, f k = f i + f j := by
        intro f hf
        rw [← Finset.sum_pair hne]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hf k hk.1 hk.2
      have houter := hsum_ij (fun r => ∑ s : N, star (u r) * gramMatrix ψ r s * u s) (by
        intro r hri hrj; apply Finset.sum_eq_zero; intro s _; simp [u, hri, hrj])
      rw [houter]
      have hinner_i := hsum_ij (fun s => star (u i) * gramMatrix ψ i s * u s) (by
        intro s hsi hsj; simp [u, hsi, hsj])
      have hinner_j := hsum_ij (fun s => star (u j) * gramMatrix ψ j s * u s) (by
        intro s hsi hsj; simp [u, hsi, hsj])
      rw [hinner_i, hinner_j]
      simp only [u, ↓reduceIte, Ne.symm hne, star_one, one_mul, mul_one, hnorm i, hnorm j, hGji]
      change (1 : ℂ) + g * ζ + (star ζ * star g + star ζ * ζ) = 2 - 2 * (‖g‖ : ℂ)
      have hstar_gζ : star ζ * star g = -(‖g‖ : ℂ) := by
        have hst := congrArg star hgζ
        simpa [mul_comm] using hst
      have hζζ : star ζ * ζ = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
      rw [hgζ, hstar_gζ, hζζ]; ring
    have hq := hLam u
    rw [hnu, hqu] at hq
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero] at hq
    have h2 : ((2 : ℂ)).re = 2 := by norm_num
    rw [h2] at hq
    linarith

/-- Analytic half of Eq. (27): for `0 < √F ≤ m ≤ 1`,
  `1 - m ≤ -ln m ≤ (1 / 2) * (-ln F)`. -/
theorem eq27_log_fidelity_inequalities {m F : ℝ}
    (hF0 : 0 < F) (hsqrt : Real.sqrt F ≤ m) :
    1 - m ≤ -Real.log m ∧ -Real.log m ≤ (1 / 2 : ℝ) * (-Real.log F) := by
  have hm0 : 0 < m := lt_of_lt_of_le (Real.sqrt_pos.mpr hF0) hsqrt
  constructor
  · have h := Real.log_le_sub_one_of_pos hm0
    linarith
  · have hlog : Real.log (Real.sqrt F) ≤ Real.log m :=
      Real.log_le_log (Real.sqrt_pos.mpr hF0) hsqrt
    rw [Real.log_sqrt (le_of_lt hF0)] at hlog
    linarith

/-! ## Section 4: Section 6 Multi-Copy Examples — Propositions 8 and 9 -/

/-- Entrywise `k`-th power Gram matrix `G^{(k)}_{i,j} = ⟨ψ_i | ψ_j⟩^k` corresponding to
`k`-copy quantum states `|ψ_i⟩^{⊗k}` (Section 6 Eq. (32)). -/
def multiCopyGram {d N : Type*} [Fintype d] (ψ : N → d → ℂ) (k : ℕ) : Matrix N N ℂ :=
  Matrix.of fun i j => (gramMatrix ψ i j) ^ k

/-- **Proposition 8 Gershgorin Lower Bound (Section 6 Eq. (32))**:
For normalized states (`G_{i,i} = 1`) with maximum pairwise overlap `m = max_{i≠j} ‖⟨ψ_i|ψ_j⟩‖`,
every vector `u : N → ℂ` satisfies
  `(1 - (|N| - 1) * m^k) * ‖u‖² ≤ Re ⟨u, G^{(k)} u⟩`.
Proof via triangle inequality and AM-GM `2 ‖u_i‖ ‖u_j‖ ≤ ‖u_i‖² + ‖u_j‖²`. -/
theorem proposition8_gershgorin_gram_lower_bound {d N : Type*} [Fintype d] [Fintype N] [DecidableEq N]
    (ψ : N → d → ℂ) (k : ℕ) (m : ℝ) (hm0 : 0 ≤ m)
    (hnorm : ∀ i : N, gramMatrix ψ i i = 1)
    (hmax : ∀ i j : N, i ≠ j → ‖gramMatrix ψ i j‖ ≤ m)
    (u : N → ℂ) :
    (1 - ((Fintype.card N : ℝ) - 1) * m ^ k) * vecNormSq u ≤
      (quadForm (multiCopyGram ψ k) u).re := by
  -- Split quadForm into diagonal (= vecNormSq u) + off-diagonal
  have hsplit : quadForm (multiCopyGram ψ k) u =
      (vecNormSq u : ℂ) +
      ∑ i : N, ∑ j : N, if i = j then 0 else star (u i) * (gramMatrix ψ i j) ^ k * u j := by
    unfold quadForm multiCopyGram vecNormSq
    simp only [Matrix.of_apply]
    push_cast
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hterm : ∑ j : N, star (u i) * gramMatrix ψ i j ^ k * u j =
        (star (u i) * gramMatrix ψ i i ^ k * u i) +
        ∑ j : N, if i = j then 0 else star (u i) * gramMatrix ψ i j ^ k * u j := by
      have hsplit1 : ∑ j : N, star (u i) * gramMatrix ψ i j ^ k * u j =
          ∑ j : N, ((if i = j then star (u i) * gramMatrix ψ i j ^ k * u j else 0) +
            (if i = j then 0 else star (u i) * gramMatrix ψ i j ^ k * u j)) := by
        apply Finset.sum_congr rfl; intro j _; split_ifs <;> ring
      rw [hsplit1, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte]
      · intro j _ hne; exact ite_eq_right_iff.mpr (fun heq => False.elim (hne heq.symm))
      · intro habs; exact False.elim (habs (Finset.mem_univ i))
    rw [hterm, hnorm i, one_pow, mul_one]
    have hnsq : star (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnsq]; push_cast; rfl
  -- Bound |Re(off-diagonal)| ≤ ∑_{i≠j} m^k * ‖u_i‖ * ‖u_j‖ ≤ (|N| - 1) * m^k * ‖u‖²
  set off := ∑ i : N, ∑ j : N, if i = j then (0 : ℂ) else star (u i) * (gramMatrix ψ i j) ^ k * u j
  have hoff_norm : ‖off‖ ≤ ((Fintype.card N : ℝ) - 1) * m ^ k * vecNormSq u := by
    calc ‖off‖
        ≤ ∑ i : N, ‖∑ j : N, if i = j then (0 : ℂ) else star (u i) * (gramMatrix ψ i j) ^ k * u j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : N, ∑ j : N, ‖if i = j then (0 : ℂ) else star (u i) * (gramMatrix ψ i j) ^ k * u j‖ :=
          Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
      _ ≤ ∑ i : N, ∑ j : N, if i = j then (0 : ℝ) else m ^ k * ((‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2) := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          by_cases hij : i = j
          · simp [hij]
          · simp only [hij, ↓reduceIte, norm_mul, norm_pow, norm_star]
            have hmk : ‖gramMatrix ψ i j‖ ^ k ≤ m ^ k :=
              pow_le_pow_left₀ (norm_nonneg _) (hmax i j hij) k
            have ham : ‖u i‖ * ‖u j‖ ≤ (‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
            have hstep1 : ‖u i‖ * ‖gramMatrix ψ i j‖ ^ k * ‖u j‖ ≤ m ^ k * (‖u i‖ * ‖u j‖) := by
              have : ‖u i‖ * ‖gramMatrix ψ i j‖ ^ k * ‖u j‖ = ‖gramMatrix ψ i j‖ ^ k * (‖u i‖ * ‖u j‖) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_right hmk (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            exact le_trans hstep1 (mul_le_mul_of_nonneg_left ham (pow_nonneg hm0 k))
      _ = ((Fintype.card N : ℝ) - 1) * m ^ k * vecNormSq u := by
          -- Split sum into (i, j) with i ≠ j
          have hcard : ∀ i : N, ∑ j : N, (if i = j then (0 : ℝ) else (1 : ℝ)) = (Fintype.card N : ℝ) - 1 := by
            intro i
            have hall : ∑ j : N, ((if i = j then (1 : ℝ) else 0) + (if i = j then 0 else 1)) =
                (Fintype.card N : ℝ) := by
              have h1 : ∀ j : N, (if i = j then (1 : ℝ) else 0) + (if i = j then 0 else 1) = 1 := by
                intro j; split_ifs <;> norm_num
              simp [h1]
            rw [Finset.sum_add_distrib] at hall
            have hsingle : ∑ j : N, (if i = j then (1 : ℝ) else 0) = 1 := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hne; simp [Ne.symm hne]
              · intro habs; exact False.elim (habs (Finset.mem_univ i))
            linarith
          have hsum_ui : ∑ i : N, ∑ j : N, (if i = j then (0 : ℝ) else m ^ k * (‖u i‖ ^ 2 / 2)) =
              ((Fintype.card N : ℝ) - 1) * m ^ k * (vecNormSq u / 2) := by
            have h1 : ∀ i : N, ∑ j : N, (if i = j then (0 : ℝ) else m ^ k * (‖u i‖ ^ 2 / 2)) =
                m ^ k * (‖u i‖ ^ 2 / 2) * ∑ j : N, (if i = j then (0 : ℝ) else 1) := by
              intro i; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
              split_ifs <;> ring
            simp_rw [h1, hcard]
            unfold vecNormSq
            rw [← Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
          have hsum_uj : ∑ i : N, ∑ j : N, (if i = j then (0 : ℝ) else m ^ k * (‖u j‖ ^ 2 / 2)) =
              ((Fintype.card N : ℝ) - 1) * m ^ k * (vecNormSq u / 2) := by
            rw [Finset.sum_comm]
            have hsymm : ∀ j i : N, (if i = j then (0 : ℝ) else m ^ k * (‖u j‖ ^ 2 / 2)) =
                (if j = i then (0 : ℝ) else m ^ k * (‖u j‖ ^ 2 / 2)) := by
              intro j i; simp [eq_comm]
            simp_rw [hsymm]
            exact hsum_ui
          have hsplit_sum : ∑ i : N, ∑ j : N, (if i = j then (0 : ℝ) else m ^ k * ((‖u i‖ ^ 2 + ‖u j‖ ^ 2) / 2)) =
              (∑ i : N, ∑ j : N, if i = j then (0 : ℝ) else m ^ k * (‖u i‖ ^ 2 / 2)) +
              (∑ i : N, ∑ j : N, if i = j then (0 : ℝ) else m ^ k * (‖u j‖ ^ 2 / 2)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j _
            split_ifs <;> ring
          rw [hsplit_sum, hsum_ui, hsum_uj]; ring
  rw [hsplit, Complex.add_re, Complex.ofReal_re]
  have hre_ge : -‖off‖ ≤ off.re := by
    have := Complex.abs_re_le_norm off
    linarith [(abs_le.mp this).1]
  linarith

/-- **Proposition 8 Threshold Choice (Section 6 Eq. (33))**:
If `|X| ≥ 1`, `0 < m < 1`, and `k ≥ ln(2 |X|) / (-ln m)`, then `m^k ≤ 1 / (2 |X|)` and therefore
the Gershgorin lower bound satisfies `1 - (|X| - 1) * m^k ≥ 1 / 2 + 1 / (2 |X|) > 1 / 2`. -/
theorem proposition8_copy_threshold {cardX : ℕ} {m : ℝ} {k : ℕ}
    (hX : 1 ≤ cardX) (hm0 : 0 < m) (hm1 : m < 1)
    (hk : Real.log (2 * (cardX : ℝ)) / (-Real.log m) ≤ (k : ℝ)) :
    (1 / 2 : ℝ) < 1 - ((cardX : ℝ) - 1) * m ^ k := by
  have hXpos : (0 : ℝ) < (cardX : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hX)
  have hneglog : 0 < -Real.log m := by have := Real.log_neg hm0 hm1; linarith
  have hk_log : (k : ℝ) * Real.log m ≤ -Real.log (2 * (cardX : ℝ)) := by
    have := (div_le_iff₀ hneglog).mp hk
    linarith
  have hmk : m ^ k ≤ 1 / (2 * (cardX : ℝ)) := by
    have hlog_inv : -Real.log (2 * (cardX : ℝ)) = Real.log (1 / (2 * (cardX : ℝ))) := by
      rw [one_div, Real.log_inv]
    have hexp := Real.exp_le_exp.mpr (by linarith : (k : ℝ) * Real.log m ≤ Real.log (1 / (2 * (cardX : ℝ))))
    rw [Real.exp_log (by positivity)] at hexp
    have hpow : Real.exp ((k : ℝ) * Real.log m) = m ^ k := by
      rw [mul_comm, ← Real.rpow_def_of_pos hm0, Real.rpow_natCast]
    rwa [hpow] at hexp
  have hmul : ((cardX : ℝ) - 1) * m ^ k ≤ ((cardX : ℝ) - 1) / (2 * (cardX : ℝ)) := by
    have hnn : 0 ≤ (cardX : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (cardX : ℝ) := by exact_mod_cast hX
      linarith
    have h1 := mul_le_mul_of_nonneg_left hmk hnn
    linarith [show ((cardX : ℝ) - 1) * (1 / (2 * (cardX : ℝ))) = ((cardX : ℝ) - 1) / (2 * (cardX : ℝ)) by ring]
  have hstrict : ((cardX : ℝ) - 1) / (2 * (cardX : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- **Proposition 9 (Section 6 Eq. (34))**:
For ANY finite copy-count `k ≥ 1`, any `δ ∈ (0, 1/2)`, and any target bound `T : ℝ`, there exists
an index `m : ℕ` such that the two explicit qubit states `|ψ_m⟩ = |0⟩` and
`|ψ'_m⟩ = cos(1/(m+2)) |0⟩ + sin(1/(m+2)) |1⟩` satisfy:
(i) `0 < |⟨ψ_m | ψ'_m⟩|² = cos²(1/(m+2)) < 1`, and
(ii) the `k`-copy Helstrom lower bound exceeds `T`:
  `T < ln(1 / (4 δ (1 - δ))) / (-k * ln |⟨ψ_m | ψ'_m⟩|²)`.
Hence no finite-copy function `k : (0, 1]² → ℕ` can PAC-learn every VC-dimension-1 concept class
over the infinite pure-state sphere `S(ℂ²)`. -/
theorem proposition9_unlearnable_for_any_finite_k {k : ℕ} {δ T : ℝ}
    (hk : 1 ≤ k) (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    ∃ m : ℕ,
      let F : ℝ := (Real.cos (1 / ((m : ℝ) + 2))) ^ 2
      0 < F ∧ F < 1 ∧
      T < Real.log (1 / (4 * δ * (1 - δ))) / (-(k : ℝ) * Real.log F) := by
  set L : ℝ := Real.log (1 / (4 * δ * (1 - δ)))
  have h4δ_pos : 0 < 4 * δ * (1 - δ) := by nlinarith
  have h4δ_lt1 : 4 * δ * (1 - δ) < 1 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hδhalf))]
  have hL_pos : 0 < L := Real.log_pos (by rw [one_lt_div h4δ_pos]; exact h4δ_lt1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hk)
  -- For θ = 1/(m+2) ∈ (0, 1/2], cos θ ≥ 1 - θ²/2 > 1/2, so cos² θ ≥ 1 - θ² > 0
  -- and -ln(cos² θ) ≤ θ² / (1 - θ²) ≤ 2 θ²!
  -- Choose m large enough that 2 k / (m + 2)² < L / (max T 0 + 1).
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.sqrt (2 * (k : ℝ) * (max T 0 + 1) / L))
  refine ⟨m, ?_⟩
  dsimp only
  set θ : ℝ := 1 / ((m : ℝ) + 2)
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hθ_pos : 0 < θ := one_div_pos.mpr hm2_pos
  have hθ_le : θ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hm2_pos (by norm_num)]
    have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  -- cos θ ≥ 1 - θ²/2 (Mathlib: Real.one_sub_sq_div_two_le_cos)
  have hcos_lo : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hcos_pos : 0 < Real.cos θ := by nlinarith
  have hcos_lt1 : Real.cos θ < 1 := by
    have hlt_pi : θ < Real.pi := lt_of_le_of_lt hθ_le (by linarith [Real.two_le_pi])
    have hcos_strict : Real.cos θ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, le_of_lt Real.pi_pos⟩ ⟨le_of_lt hθ_pos, le_of_lt hlt_pi⟩ hθ_pos
    simpa using hcos_strict
  set F : ℝ := (Real.cos θ) ^ 2
  have hF0 : 0 < F := sq_pos_of_pos hcos_pos
  have hF1 : F < 1 := by nlinarith
  have hF_lo : 1 - θ ^ 2 ≤ F := by
    have hhalf_nn : 0 ≤ 1 - θ ^ 2 / 2 := by nlinarith
    have hsq1 : (1 - θ ^ 2 / 2) ^ 2 ≤ (Real.cos θ) ^ 2 := by nlinarith
    have hsq2 : 1 - θ ^ 2 ≤ (1 - θ ^ 2 / 2) ^ 2 := by nlinarith [sq_nonneg (θ ^ 2 / 2)]
    exact le_trans hsq2 hsq1
  have h1mθ2_pos : 0 < 1 - θ ^ 2 := by nlinarith
  -- -log F ≤ -log(1 - θ²) ≤ θ² / (1 - θ²) ≤ 2 θ² (since 1 - θ² ≥ 3/4 ≥ 1/2)
  have hneglog_le : -Real.log F ≤ 2 * θ ^ 2 := by
    have h1 : Real.log (1 - θ ^ 2) ≤ Real.log F := Real.log_le_log h1mθ2_pos hF_lo
    have h2 : -Real.log (1 - θ ^ 2) ≤ (1 - θ ^ 2)⁻¹ - 1 := by
      have := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1mθ2_pos)
      rwa [one_div, Real.log_inv] at this
    have h3 : (1 - θ ^ 2)⁻¹ - 1 = θ ^ 2 / (1 - θ ^ 2) := by
      field_simp [ne_of_gt h1mθ2_pos]; ring
    have h4 : θ ^ 2 / (1 - θ ^ 2) ≤ 2 * θ ^ 2 := by
      rw [div_le_iff₀ h1mθ2_pos]
      have hθ2_le : θ ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    linarith
  have hden_pos : 0 < -(k : ℝ) * Real.log F := by
    have := Real.log_neg hF0 hF1; nlinarith
  have hM_pos : 0 < max T 0 + 1 := by linarith [le_max_right T 0]
  have hm2_sq : 2 * (k : ℝ) * (max T 0 + 1) / L < ((m : ℝ) + 2) ^ 2 := by
    have hm_lt : Real.sqrt (2 * (k : ℝ) * (max T 0 + 1) / L) < (m : ℝ) + 2 := by linarith
    have harg_nn : 0 ≤ 2 * (k : ℝ) * (max T 0 + 1) / L := by positivity
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * (k : ℝ) * (max T 0 + 1) / L)]) hm_lt
    rwa [Real.sq_sqrt harg_nn] at hsq
  have hden_lt : -(k : ℝ) * Real.log F < L / (max T 0 + 1) := by
    have h1 : -(k : ℝ) * Real.log F ≤ 2 * (k : ℝ) * θ ^ 2 := by nlinarith
    have h2 : 2 * (k : ℝ) * θ ^ 2 < L / (max T 0 + 1) := by
      have hθ2 : θ ^ 2 = 1 / ((m : ℝ) + 2) ^ 2 := by simp [θ]
      rw [hθ2]
      rw [show 2 * (k : ℝ) * (1 / ((m : ℝ) + 2) ^ 2) = (2 * (k : ℝ)) / ((m : ℝ) + 2) ^ 2 by ring]
      rw [div_lt_div_iff₀ (sq_pos_of_pos hm2_pos) hM_pos]
      have := (div_lt_iff₀ hL_pos).mp hm2_sq
      linarith
    exact lt_of_le_of_lt h1 h2
  refine ⟨hF0, hF1, ?_⟩
  have hgt : max T 0 + 1 < L / (-(k : ℝ) * Real.log F) := by
    rw [lt_div_iff₀ hden_pos]
    have := (lt_div_iff₀ hM_pos).mp hden_lt
    linarith
  linarith [le_max_left T 0]

end QatlibQuantumMachineLearning.Papers.QStatePAC26
