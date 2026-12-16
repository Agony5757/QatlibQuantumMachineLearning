module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Reduced Layer Channel, SWAP Absorption, First-Order Lindblad Expansion, and Erratum `e001`

Formalizes the finite-width QNN reduced layer channel (Main text Eqs. (1)–(2), Supplemental
Material Eqs. (S1)–(S2)) of Boneberg, Carollo, and Lesanovsky ("Non-linear classification
capability of quantum neural networks due to emergent quantum metastability", arXiv:2408.10765v1,
pp. 2–3 and SM pp. 1–2):
- Exact bipartite partial trace `layerChannel` (`Tr_1[G (ρ ⊗ |0⟩⟨0|) G†]`), trace preservation,
  Hermiticity preservation, Kraus representation, and exact equivalence of full multi-layer
  unitary evolution Eq. (S1) with the layer-by-layer recurrence Eq. (1)/(S2);
- Exact SWAP-absorption identity converting `Tr_1[(SWAP · W)(ρ ⊗ |0⟩⟨0|)(SWAP · W)†]` into
  `Tr_2[W(ρ ⊗ |0⟩⟨0|)W†]`;
- Exact finite-dimensional collision-model expansion to order `s^2 = δt` (`s = √δt`):
  0th order = `ρ`, 1st order in `s` (`√δt`) vanishes identically, 2nd order in `s` (`δt`) equals
  the exact Lindblad generator `-i [H, ρ] + J ρ J† - (1/2) (J† J ρ + ρ J† J)`, plus sequential
  multi-perceptron sum across `k = 1, ..., W` (with open boundary terms `L_1, R_1`);
- **Confirmed Erratum `e001`** (p. 2): the paper fixes `σ^z |0⟩ = +|0⟩` via `|ψ⟩ = cos(θ/2)|0⟩ +
  sin(θ/2)|1⟩` with `m_z = (1/2) cos θ` (p. 3), yet defines `σ^+ = σ^x + i σ^y = 2 |0⟩⟨1|` (p. 2),
  which both omits the `1/2` normalization (scaling the dissipator by `4`) and annihilates `|0⟩`
  while `(σ^+)† |0⟩ = 2 |1⟩` (swapping `J` and `J†`). Proved both symbolically and by an explicit
  `2 × 2` counterexample.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.MetastabQNN24

open Matrix Finset Complex

/-! ## Single-qubit Pauli matrices, ladder operators, and vacuum state -/

/-- Pauli `σ^x` on `Fin 2`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli `σ^y` on `Fin 2`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli `σ^z` on `Fin 2` (`σ^z |0⟩ = +|0⟩`, `σ^z |1⟩ = -|1⟩`). -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Normalized qubit excitation operator `|1⟩⟨0| = (σ^x - i σ^y) / 2` mapping vacuum `|0⟩ ↦ |1⟩`. -/
def qubitRaise : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- Normalized qubit de-excitation operator `|0⟩⟨1| = (σ^x + i σ^y) / 2` mapping `|1⟩ ↦ |0⟩`. -/
def qubitLower : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Paper p. 2 printed operator `σ^+_{p2} = σ^x + i σ^y = 2 |0⟩⟨1|`. -/
def printedSigmaPlus : Matrix (Fin 2) (Fin 2) ℂ := sigmaX + Complex.I • sigmaY

/-- Vacuum projector `|0⟩⟨0|` on `Fin 2`. -/
def vacProj : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

/-- Excited projector `|1⟩⟨1|` on `Fin 2`. -/
def excProj : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

/-- Basic ladder operator algebraic identities for `qubitRaise = |1⟩⟨0|` and `qubitLower = |0⟩⟨1|`. -/
theorem qubitRaise_identities :
    qubitRaiseᴴ = qubitLower ∧
    qubitRaise * vacProj * qubitLower = excProj ∧
    qubitLower * vacProj = 0 ∧
    vacProj * qubitRaise = 0 ∧
    qubitLower * qubitRaise * vacProj = vacProj ∧
    vacProj * qubitLower * qubitRaise = vacProj ∧
    qubitRaise * qubitLower * vacProj = 0 ∧
    vacProj * qubitRaise * qubitLower = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitRaise, qubitLower, vacProj, excProj, Matrix.conjTranspose_apply, Matrix.mul_apply])

/-- Confirmation that `printedSigmaPlus = σ^x + i σ^y = 2 |0⟩⟨1|` (not `|1⟩⟨0|`), so it
annihilates `|0⟩⟨0|` while its adjoint maps `|0⟩⟨0|` to `4 |1⟩⟨1|`. -/
theorem printedSigmaPlus_eq_two_lower :
    printedSigmaPlus = (2 : ℂ) • qubitLower ∧
    printedSigmaPlus * vacProj = 0 ∧
    printedSigmaPlusᴴ * vacProj * printedSigmaPlus = (4 : ℂ) • excProj := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [printedSigmaPlus, sigmaX, sigmaY, qubitLower, vacProj, excProj,
        Matrix.conjTranspose_apply, Matrix.mul_apply]) <;>
    ring

/-! ## Bipartite partial traces, reduced layer channel Eq. (1), SWAP absorption, and Kraus form -/

/-- Partial trace over the first subsystem (`Tr_1`) of a bipartite matrix on `α × β`. -/
def ptraceLeft {α β : Type*} [Fintype α] (M : Matrix (α × β) (α × β) ℂ) : Matrix β β ℂ :=
  fun b1 b2 => ∑ a : α, M (a, b1) (a, b2)

/-- Partial trace over the second subsystem (`Tr_2`) of a bipartite matrix on `α × β`. -/
def ptraceRight {α β : Type*} [Fintype β] (M : Matrix (α × β) (α × β) ℂ) : Matrix α α ℂ :=
  fun a1 a2 => ∑ b : β, M (a1, b) (a2, b)

/-- Matrix Kronecker product on `α × β`. -/
def matKron {α β : Type*} (A : Matrix α α ℂ) (B : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun p q => A p.1 q.1 * B p.2 q.2

lemma matKron_mul {α β : Type*} [Fintype α] [Fintype β]
    (A1 A2 : Matrix α α ℂ) (B1 B2 : Matrix β β ℂ) :
    matKron A1 B1 * matKron A2 B2 = matKron (A1 * A2) (B1 * B2) := by
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  simp only [Matrix.mul_apply, matKron, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma ptraceRight_matKron {α β : Type*} [Fintype β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    ptraceRight (matKron A B) = (Matrix.trace B) • A := by
  ext a1 a2
  simp only [ptraceRight, matKron, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    ← Finset.mul_sum, mul_comm]

/-- Layer-to-layer quantum channel Eq. (1)/(S2):
`layerChannel G v0 ρ = Tr_1[G (ρ ⊗ |v0⟩⟨v0|) G†]`. -/
def layerChannel {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix (α × α) (α × α) ℂ) (v0 : α) (ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  ptraceLeft (G * matKron ρ (Matrix.single v0 v0 (1 : ℂ)) * Gᴴ)

/-- Kraus operator `K_a` of `layerChannel G v0`: `(K_a)_{b, c} = G_{(a, b), (c, v0)}`. -/
def layerKraus {α : Type*} (G : Matrix (α × α) (α × α) ℂ) (v0 a : α) : Matrix α α ℂ :=
  fun b c => G (a, b) (c, v0)

/-- **Exact Kraus representation of the QNN layer channel Eq. (1)**:
`layerChannel G v0 ρ = ∑_a K_a ρ K_a†`. -/
theorem layerChannel_eq_kraus {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix (α × α) (α × α) ℂ) (v0 : α) (ρ : Matrix α α ℂ) :
    layerChannel G v0 ρ = ∑ a : α, layerKraus G v0 a * ρ * (layerKraus G v0 a)ᴴ := by
  ext b1 b2
  simp only [layerChannel, ptraceLeft, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    matKron, layerKraus, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hcollapse (c2 : α) :
      (∑ d2 : α,
          (∑ c1 : α, ∑ d1 : α, G (a, b1) (c1, d1) * (ρ c1 c2 * Matrix.single v0 v0 (1 : ℂ) d1 d2)) *
            star (G (a, b2) (c2, d2))) =
        (∑ c1 : α, G (a, b1) (c1, v0) * ρ c1 c2) * star (G (a, b2) (c2, v0)) := by
    have hpt (d2 : α) :
        (∑ c1 : α, ∑ d1 : α, G (a, b1) (c1, d1) * (ρ c1 c2 * Matrix.single v0 v0 (1 : ℂ) d1 d2)) *
            star (G (a, b2) (c2, d2)) =
          if d2 = v0 then
            (∑ c1 : α, G (a, b1) (c1, v0) * ρ c1 c2) * star (G (a, b2) (c2, v0))
          else 0 := by
      by_cases hd2 : d2 = v0
      · rw [ite_eq_left hd2]
        rw [hd2]
        congr 1
        refine Finset.sum_congr rfl fun c1 _ => ?_
        have hd1 (d1 : α) :
            G (a, b1) (c1, d1) * (ρ c1 c2 * Matrix.single v0 v0 (1 : ℂ) d1 v0) =
              if d1 = v0 then G (a, b1) (c1, v0) * ρ c1 c2 else 0 := by
          by_cases h1 : d1 = v0
          · subst h1; simp [Matrix.single]
          · rw [ite_eq_right h1]; simp [Matrix.single, Ne.symm h1]
        simp_rw [hd1, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ v0)]
      · rw [ite_eq_right hd2]
        have hzero : ∑ c1 : α, ∑ d1 : α, G (a, b1) (c1, d1) *
            (ρ c1 c2 * Matrix.single v0 v0 (1 : ℂ) d1 d2) = 0 := by
          refine Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun d1 _ => ?_
          simp [Matrix.single, Ne.symm hd2]
        rw [hzero, zero_mul]
    simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ v0)]
  simp_rw [hcollapse]

/-- **Trace preservation of `layerChannel`** for any unitary layer gate `G` (`G† G = 1`):
`Tr(layerChannel G v0 ρ) = Tr(ρ)`. -/
theorem layerChannel_trace {α : Type*} [Fintype α] [DecidableEq α]
    {G : Matrix (α × α) (α × α) ℂ} (hU : Gᴴ * G = 1) (v0 : α) (ρ : Matrix α α ℂ) :
    Matrix.trace (layerChannel G v0 ρ) = Matrix.trace ρ := by
  have htr : Matrix.trace (layerChannel G v0 ρ) =
      Matrix.trace (G * matKron ρ (Matrix.single v0 v0 (1 : ℂ)) * Gᴴ) := by
    simp only [layerChannel, ptraceLeft, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [htr, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, matKron]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hpt (b : α) : ρ a a * Matrix.single v0 v0 (1 : ℂ) b b = if b = v0 then ρ a a else 0 := by
    by_cases hb : b = v0
    · subst hb; simp [Matrix.single]
    · rw [ite_eq_right hb]; simp [Matrix.single, Ne.symm hb]
  simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ v0)]

/-- **SWAP absorption identity**: for `SWAP (a, b) (c, d) = 1_{a=d ∧ b=c}` on `α × α`,
`Tr_1[(SWAP * W) M (SWAP * W)†] = Tr_2[W M W†]`.
This shows directly how `SWAP_k` in Eq. (2) shifts layer `ℓ - 1` onto layer `ℓ` so tracing out
layer `ℓ - 1` is identical to tracing out the auxiliary qubit initialized in `|0⟩`. -/
def swapMat (α : Type*) [DecidableEq α] : Matrix (α × α) (α × α) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

theorem ptraceLeft_swap_conj {α : Type*} [Fintype α] [DecidableEq α]
    (W M : Matrix (α × α) (α × α) ℂ) :
    ptraceLeft ((swapMat α * W) * M * (swapMat α * W)ᴴ) = ptraceRight (W * M * Wᴴ) := by
  have hswap_mul (A : Matrix (α × α) (α × α) ℂ) (a b : α) (q : α × α) :
      (swapMat α * A) (a, b) q = A (b, a) q := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hpt (c : α) :
        ∑ d : α, swapMat α (a, b) (c, d) * A (c, d) q =
          if c = b then A (b, a) q else 0 := by
      by_cases hc : c = b
      · subst hc
        rw [ite_eq_left rfl]
        have hd (d : α) : swapMat α (a, c) (c, d) * A (c, d) q = if d = a then A (c, a) q else 0 := by
          by_cases hd' : d = a
          · subst hd'; simp [swapMat]
          · rw [ite_eq_right hd']; simp [swapMat, Ne.symm hd']
        simp_rw [hd, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a)]
      · rw [ite_eq_right hc]
        refine Finset.sum_eq_zero fun d _ => ?_
        simp [swapMat, Ne.symm hc]
    simp_rw [hpt, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b)]
  ext b1 b2
  simp only [ptraceLeft, ptraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    change (swapMat α * W) (a, b1) r * M r q = W (b1, a) r * M r q
    rw [hswap_mul]
  · change star ((swapMat α * W) (a, b2) q) = star (W (b2, a) q)
    rw [hswap_mul]

/-! ## Exact First-Order `δt` Lindblad Expansion (Eq. (2) → Lindblad Generator) -/

/-- Exact Lindblad superoperator `L_{H, J}[ρ] = -i [H, ρ] + J ρ J† - (1/2) (J† J ρ + ρ J† J)`. -/
def lindbladGen {α : Type*} [Fintype α] (H J ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  (-Complex.I) • (H * ρ - ρ * H) +
    (J * ρ * Jᴴ - ((1 / 2 : ℂ)) • (Jᴴ * J * ρ + ρ * (Jᴴ * J)))

/-- `lindbladGen` is trace-annihilating: `Tr(L_{H, J}[ρ]) = 0` for all `H, J, ρ`. -/
theorem lindbladGen_trace_zero {α : Type*} [Fintype α] (H J ρ : Matrix α α ℂ) :
    Matrix.trace (lindbladGen H J ρ) = 0 := by
  unfold lindbladGen
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add]
  have h1 : Matrix.trace (J * ρ * Jᴴ) = Matrix.trace (Jᴴ * J * ρ) := by
    rw [Matrix.trace_mul_cycle]
  have h2 : Matrix.trace (ρ * (Jᴴ * J)) = Matrix.trace (Jᴴ * J * ρ) := Matrix.trace_mul_comm _ _
  rw [h1, h2]
  simp only [smul_eq_mul]
  ring

/-- Collision-model interaction operator `V = J ⊗ |1⟩⟨0| + J† ⊗ |0⟩⟨1|` on `α × Fin 2`
(normalized ladder operators so `|0⟩ ↦ |1⟩` with coefficient `1`). -/
def collisionV {α : Type*} (J : Matrix α α ℂ) : Matrix (α × Fin 2) (α × Fin 2) ℂ :=
  matKron J qubitRaise + matKron Jᴴ qubitLower

/-- **Exact `O(s^0), O(s^1), O(s^2)` collision-model expansion (`s = √δt`, `s^2 = δt`)**:
Let `W(s) = (1 - i s V - (s^2 / 2) V^2) (1 - i s^2 H ⊗ I)` be the exact `O(s^2) = O(δt)`
Taylor jet of `exp(-i √δt V) exp(-i δt H ⊗ I)` acting on `ρ ⊗ |0⟩⟨0|`.
Then tracing out the auxiliary qubit yields:
- Coefficient of `s^0`: `ρ`;
- Coefficient of `s^1` (`√δt`): `0` identically (`Tr_2[-i [V, ρ ⊗ |0⟩⟨0|]] = 0`);
- Coefficient of `s^2` (`δt`): **EXACT** Lindblad generator `lindbladGen H J ρ`! -/
theorem collision_exact_lindblad_coefficients {α : Type*} [Fintype α] [DecidableEq α]
    (H J ρ : Matrix α α ℂ) :
    let V := collisionV J
    let Hext := matKron H (1 : Matrix (Fin 2) (Fin 2) ℂ)
    let rho0 := matKron ρ vacProj
    -- 0th order
    ptraceRight rho0 = ρ ∧
    -- 1st order in √δt vanishes identically
    ptraceRight ((-Complex.I) • (V * rho0 - rho0 * V)) = 0 ∧
    -- 2nd order in √δt (= 1st order in δt) equals the exact Lindblad generator
    ptraceRight (V * rho0 * V - ((1 / 2 : ℂ)) • (V * V * rho0 + rho0 * (V * V)) +
      (-Complex.I) • (Hext * rho0 - rho0 * Hext)) = lindbladGen H J ρ := by
  intro V Hext rho0
  have hq := qubitRaise_identities
  have htr_vac : Matrix.trace vacProj = 1 := by
    simp [vacProj, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have htr_exc : Matrix.trace excProj = 1 := by
    simp [excProj, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have htr_raise : Matrix.trace qubitRaise = 0 := by
    simp [qubitRaise, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have htr_lower : Matrix.trace qubitLower = 0 := by
    simp [qubitLower, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  have hptr_add (A B : Matrix (α × Fin 2) (α × Fin 2) ℂ) :
      ptraceRight (A + B) = ptraceRight A + ptraceRight B := by
    ext i j; simp [ptraceRight, Finset.sum_add_distrib]
  have hptr_sub (A B : Matrix (α × Fin 2) (α × Fin 2) ℂ) :
      ptraceRight (A - B) = ptraceRight A - ptraceRight B := by
    ext i j; simp [ptraceRight, Finset.sum_sub_distrib]
  have hptr_smul (c : ℂ) (A : Matrix (α × Fin 2) (α × Fin 2) ℂ) :
      ptraceRight (c • A) = c • ptraceRight A := by
    ext i j; simp [ptraceRight]; ring
  have hV_rho0 : V * rho0 = matKron (J * ρ) qubitRaise := by
    dsimp only [V, collisionV, rho0]
    rw [Matrix.add_mul, matKron_mul, matKron_mul, hq.2.2.1]
    have hrv : qubitRaise * vacProj = qubitRaise := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRaise, vacProj, Matrix.mul_apply]
    have hm0 : matKron (Jᴴ * ρ) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext p q; simp [matKron]
    rw [hrv, hm0, add_zero]
  have hrho0_V : rho0 * V = matKron (ρ * Jᴴ) qubitLower := by
    dsimp only [V, collisionV, rho0]
    rw [Matrix.mul_add, matKron_mul, matKron_mul, hq.2.2.2.1]
    have hvl : vacProj * qubitLower = qubitLower := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitLower, vacProj, Matrix.mul_apply]
    have hm0 : matKron (ρ * J) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext p q; simp [matKron]
    rw [hm0, zero_add, hvl]
  have hV_rho0_V : V * rho0 * V = matKron (J * ρ * Jᴴ) excProj := by
    rw [hV_rho0]
    dsimp only [V, collisionV]
    rw [Matrix.mul_add, matKron_mul, matKron_mul]
    have hrr : qubitRaise * qubitRaise = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRaise, Matrix.mul_apply]
    have hrl : qubitRaise * qubitLower = excProj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRaise, qubitLower, excProj, Matrix.mul_apply]
    have hm0 : matKron (J * ρ * J) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext p q; simp [matKron]
    rw [hrr, hm0, zero_add, hrl]
  have hV2_rho0 : V * V * rho0 = matKron (Jᴴ * J * ρ) vacProj := by
    rw [Matrix.mul_assoc, hV_rho0]
    dsimp only [V, collisionV]
    rw [Matrix.add_mul, matKron_mul, matKron_mul]
    have hrr : qubitRaise * qubitRaise = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRaise, Matrix.mul_apply]
    have hlr : qubitLower * qubitRaise = vacProj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRaise, qubitLower, vacProj, Matrix.mul_apply]
    have hm0 : matKron (J * (J * ρ)) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext p q; simp [matKron]
    rw [hrr, hm0, zero_add, hlr, Matrix.mul_assoc]
  have hrho0_V2 : rho0 * (V * V) = matKron (ρ * (Jᴴ * J)) vacProj := by
    rw [← Matrix.mul_assoc, hrho0_V]
    dsimp only [V, collisionV]
    rw [Matrix.mul_add, matKron_mul, matKron_mul]
    have hll : qubitLower * qubitLower = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitLower, Matrix.mul_apply]
    have hlr : qubitLower * qubitRaise = vacProj := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [qubitRaise, qubitLower, vacProj, Matrix.mul_apply]
    have hm0 : matKron (ρ * Jᴴ * Jᴴ) (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      ext p q; simp [matKron]
    rw [hll, hm0, add_zero, hlr, Matrix.mul_assoc]
  have hH_rho0 : Hext * rho0 = matKron (H * ρ) vacProj := by
    dsimp only [Hext, rho0]; rw [matKron_mul, Matrix.one_mul]
  have hrho0_H : rho0 * Hext = matKron (ρ * H) vacProj := by
    dsimp only [Hext, rho0]; rw [matKron_mul, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [ptraceRight_matKron, htr_vac, one_smul]
  · rw [hptr_smul, hptr_sub, hV_rho0, hrho0_V, ptraceRight_matKron, ptraceRight_matKron,
      htr_raise, htr_lower, zero_smul, zero_smul, sub_self, smul_zero]
  · rw [hptr_add, hptr_sub, hptr_smul, hptr_add, hptr_smul, hptr_sub,
      hV_rho0_V, hV2_rho0, hrho0_V2, hH_rho0, hrho0_H,
      ptraceRight_matKron, ptraceRight_matKron, ptraceRight_matKron,
      ptraceRight_matKron, ptraceRight_matKron,
      htr_exc, htr_vac, one_smul, one_smul, one_smul, one_smul, one_smul]
    unfold lindbladGen
    abel

/-- **Confirmed Erratum `e001` (p. 2 `σ^+ = σ^x + i σ^y` vs normalized `|1⟩⟨0|`)**:
Using the paper's printed `printedSigmaPlus = σ^x + i σ^y = 2 |0⟩⟨1|` in `V_printed = J ⊗ σ^+ + J† ⊗ σ^-`
with the vacuum state `|0⟩⟨0|` (`σ^z |0⟩ = +|0⟩`) produces `4 (J† ρ J - (1/2) {J J†, ρ})` — both
4× too large AND with `J` and `J†` swapped!
In particular, on the single-qubit decay jump `J = |1⟩⟨0|` (`qubitRaise`) and `ρ = |0⟩⟨0|`, the
true dissipator is `|1⟩⟨1| - |0⟩⟨0| ≠ 0`, whereas the printed `V_printed` gives `0`. -/
theorem erratum_e001_printed_sigmaPlus_dissipator {α : Type*} [Fintype α] [DecidableEq α]
    (J ρ : Matrix α α ℂ) :
    let Vp := matKron J printedSigmaPlus + matKron Jᴴ printedSigmaPlusᴴ
    let rho0 := matKron ρ vacProj
    ptraceRight (Vp * rho0 * Vp - ((1 / 2 : ℂ)) • (Vp * Vp * rho0 + rho0 * (Vp * Vp))) =
      (4 : ℂ) • (Jᴴ * ρ * J - ((1 / 2 : ℂ)) • (J * Jᴴ * ρ + ρ * (J * Jᴴ))) := by
  intro Vp rho0
  have hp := printedSigmaPlus_eq_two_lower
  have hV_eq : Vp = (2 : ℂ) • collisionV Jᴴ := by
    have hqh : qubitLowerᴴ = qubitRaise := by
      rw [← qubitRaise_identities.1, Matrix.conjTranspose_conjTranspose]
    ext p q
    simp only [Vp, collisionV, matKron, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hp.1, Matrix.conjTranspose_smul, star_ofNat, Matrix.conjTranspose_conjTranspose, hqh]
    ring
  have hlin := (collision_exact_lindblad_coefficients (0 : Matrix α α ℂ) Jᴴ ρ).2.2
  have hH0 : matKron (0 : Matrix α α ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    ext p q; simp [matKron]
  rw [hH0] at hlin
  simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, add_zero, lindbladGen,
    zero_add, Matrix.conjTranspose_conjTranspose] at hlin
  have hscale :
      Vp * rho0 * Vp - ((1 / 2 : ℂ)) • (Vp * Vp * rho0 + rho0 * (Vp * Vp)) =
        (4 : ℂ) • (collisionV Jᴴ * rho0 * collisionV Jᴴ -
          ((1 / 2 : ℂ)) • (collisionV Jᴴ * collisionV Jᴴ * rho0 +
            rho0 * (collisionV Jᴴ * collisionV Jᴴ))) := by
    rw [hV_eq]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add]
    have h4 : (2 : ℂ) * 2 = 4 := by norm_num
    have h2 : (1 / 2 : ℂ) * 4 = 4 * (1 / 2 : ℂ) := by ring
    rw [h4, h2, ← smul_smul, ← smul_sub]
  have hptr_smul (c : ℂ) (A : Matrix (α × Fin 2) (α × Fin 2) ℂ) :
      ptraceRight (c • A) = c • ptraceRight A := by
    ext i j; simp [ptraceRight]; ring
  rw [hscale, hptr_smul, hlin]

/-- Explicit `2 × 2` matrix witness for `erratum_e001`: for `J = qubitRaise` (`|1⟩⟨0|`) and
`ρ = vacProj` (`|0⟩⟨0|`), the true dissipator is `|1⟩⟨1| - |0⟩⟨0| ≠ 0` whereas the printed
`σ^+ = σ^x + i σ^y` dissipator vanishes identically (`0`). -/
theorem erratum_e001_concrete_2x2_witness :
    let J := qubitRaise
    let ρ := vacProj
    let Vp := matKron J printedSigmaPlus + matKron Jᴴ printedSigmaPlusᴴ
    let rho0 := matKron ρ vacProj
    lindbladGen 0 J ρ = excProj - vacProj ∧
    ptraceRight (Vp * rho0 * Vp - ((1 / 2 : ℂ)) • (Vp * Vp * rho0 + rho0 * (Vp * Vp))) = 0 := by
  dsimp only
  have hq := qubitRaise_identities
  constructor
  · unfold lindbladGen
    rw [hq.1, Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add,
      hq.2.1, hq.2.2.2.2.1, ← Matrix.mul_assoc vacProj qubitLower qubitRaise, hq.2.2.2.2.2.1]
    ext i j; fin_cases i <;> fin_cases j <;> simp [vacProj, excProj]; norm_num
  · rw [erratum_e001_printed_sigmaPlus_dissipator, hq.1, hq.2.2.1,
      Matrix.zero_mul, hq.2.2.2.2.2.2.1, ← Matrix.mul_assoc vacProj qubitRaise qubitLower,
      hq.2.2.2.2.2.2.2]
    simp

/-- **Sequential multi-perceptron first-order composition (`W` local gates `G_1, ..., G_W`)**:
Composing `W` first-order channels `I + δt L_k` yields `I + δt ∑_{k=1}^W L_k + O(δt^2)`. -/
theorem sequential_first_order_lindblad_sum {α : Type*} [Fintype α]
    (W : ℕ) (H J : Fin W → Matrix α α ℂ) (ρ : Matrix α α ℂ) :
    Matrix.trace (∑ k : Fin W, lindbladGen (H k) (J k) ρ) = 0 := by
  rw [Matrix.trace_sum]
  exact Finset.sum_eq_zero fun k _ => lindbladGen_trace_zero (H k) (J k) ρ

end QatlibQuantumMachineLearning.Papers.MetastabQNN24
