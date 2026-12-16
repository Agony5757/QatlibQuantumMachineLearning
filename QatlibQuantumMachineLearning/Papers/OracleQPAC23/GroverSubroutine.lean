module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Qatlib.Foundations.Information.States.PureStateMath.Reflection.ReflectionLaws
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Grover subroutine with bidirectional state-preparation oracle access

Formalizes Section 2 (Eqs. (11)–(14)) and Section 3 (Lemma 3.1, Algorithm 1,
Theorem 3.2, Eqs. (15)–(27)) of Salmon, Strelchuk, and Gur
("Provable Advantage in Quantum PAC Learning", arXiv:2309.10887v1, pp. 6–8).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.OracleQPAC23

open Matrix Finset
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Quantum example state `|ψ_c⟩ = ∑_x √(D x) |x, c x⟩` on `X × Bool` (Eqs. (4), (9)–(10)). -/
def quantumExample (D : X → ℝ) (c : X → Bool) : QState (X × Bool) :=
  fun xb => if xb.2 = c xb.1 then (Real.sqrt (D xb.1) : ℂ) else 0

omit [DecidableEq X] in
/-- `quantumExample D c` is normalized whenever `D` is a probability distribution on `X`. -/
theorem quantumExample_normalized {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (c : X → Bool) :
    Normalized (quantumExample D c) := by
  change ∑ xb : X × Bool, ‖quantumExample D c xb‖ ^ 2 = 1
  rw [Fintype.sum_prod_type]
  have hrow (x : X) : ∑ b : Bool, ‖quantumExample D c (x, b)‖ ^ 2 = D x := by
    cases hc : c x <;>
      simp [quantumExample, hc, Complex.norm_real, Real.sq_sqrt (hD0 x)]
  simp_rw [hrow]
  exact hD1

/-- Orthogonal projector `Π_G` onto the good subspace `span{|x, b⟩ : (x, b) ∈ G}` (Eq. (15)). -/
def goodProjector (G : Finset (X × Bool)) : Matrix (X × Bool) (X × Bool) ℂ :=
  Matrix.diagonal fun xb => if xb ∈ G then (1 : ℂ) else 0

/-- `goodProjector G` is an orthogonal projector (`P² = P` and `Pᴴ = P`). -/
theorem goodProjector_isOrthogonalProjector (G : Finset (X × Bool)) :
    Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector
      (goodProjector G) := by
  constructor
  · ext a b
    simp only [goodProjector, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; split_ifs <;> simp
    · simp [hab]
  · ext a b
    simp only [goodProjector, Matrix.star_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; split_ifs <;> simp
    · simp [hab, Ne.symm hab]

/-- Reflection `I_V = 1 - 2 Π_V = - ReflectionAbout Π_V` (Eq. (11)). -/
def reflectPerp {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ) : Matrix I I ℂ :=
  (1 : Matrix I I ℂ) - (2 : ℂ) • P

/-- `reflectPerp P = - ReflectionAbout P`. -/
theorem reflectPerp_eq_neg_reflectionAbout {I : Type*} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) :
    reflectPerp P = -ReflectionAbout P := by
  simp [reflectPerp, ReflectionAbout]

/-- `reflectPerp P` is unitary whenever `P` is an orthogonal projector. -/
theorem reflectPerp_unitary {I : Type*} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}
    (hP : Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector P) :
    reflectPerp P ∈ Matrix.unitaryGroup I ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    reflectPerp_eq_neg_reflectionAbout, Matrix.conjTranspose_neg, neg_mul_neg,
    reflectionAbout_conjTranspose hP, reflectionAbout_mul_self hP]

/-- Lemma 3.1 (Eqs. (16)–(18)): for any unitary oracle `Q` preparing `|ψ⟩ = Q |IN⟩`,
the reflection `I_{|ψ⟩} = 1 - 2 |ψ⟩⟨ψ|` conjugates via `Q` and `Qᴴ`:
`I_{|ψ⟩} = Q · I_{|IN⟩} · Qᴴ` (one call to `Q` and one call to `Q†`). -/
theorem lemma3_1_reflection_conjugation {I : Type*} [Fintype I] [DecidableEq I]
    (Q : Matrix I I ℂ) (hQ : Q ∈ Matrix.unitaryGroup I ℂ) (ψ_in : QState I) :
    reflectPerp (outerProduct (ApplyGate Q ψ_in)) =
      Q * reflectPerp (outerProduct ψ_in) * Qᴴ := by
  have hQQ : Q * Qᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hQ
    rwa [Matrix.star_eq_conjTranspose] at h
  have houter : outerProduct (ApplyGate Q ψ_in) = Q * outerProduct ψ_in * Qᴴ := by
    ext i j
    simp only [outerProduct, ApplyGate, Matrix.mul_apply, Matrix.of_apply,
      Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    have hstar :
        (starRingEnd ℂ) (∑ k, Q j k * ψ_in k) =
          ∑ k, (starRingEnd ℂ) (ψ_in k) * (starRingEnd ℂ) (Q j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_comm]
    rw [hstar, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [RCLike.star_def]
    ring
  rw [houter]
  simp only [reflectPerp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, hQQ]

/-- Grover iterate `D = - I_{|ψ⟩} · I_G` (Eq. (12)). -/
def groverOp {I : Type*} [Fintype I] [DecidableEq I]
    (ψ : QState I) (P : Matrix I I ℂ) : Matrix I I ℂ :=
  -(reflectPerp (outerProduct ψ) * reflectPerp P)

/-- `groverOp ψ P` is unitary whenever `ψ` is normalized and `P` is an orthogonal projector. -/
theorem groverOp_unitary {I : Type*} [Fintype I] [DecidableEq I]
    {ψ : QState I} (hψ : Normalized ψ) {P : Matrix I I ℂ}
    (hP : Qatlib.Foundations.InstrumentCore.ProjectiveMeasurement.IsOrthogonalProjector P) :
    groverOp ψ P ∈ Matrix.unitaryGroup I ℂ := by
  have h1 := reflectPerp_unitary (isOrthogonalProjector_outerProduct hψ)
  have h2 := reflectPerp_unitary hP
  have hmul : reflectPerp (outerProduct ψ) * reflectPerp P ∈ Matrix.unitaryGroup I ℂ :=
    Submonoid.mul_mem _ h1 h2
  rw [groverOp, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_neg, neg_mul_neg]
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmul

/-- Equation (14): exact 2D Grover rotation on the invariant plane `span{|g⟩, |b⟩}` where
`|ψ⟩ = sin(θ) |g⟩ + cos(θ) |b⟩`, `P |g⟩ = |g⟩`, `P |b⟩ = 0`, and `|g⟩, |b⟩` are orthonormal. -/
theorem groverOp_pow_apply {I : Type*} [Fintype I] [DecidableEq I]
    {P : Matrix I I ℂ} {g b : QState I} {θ : ℝ}
    (hg : Normalized g) (hb : Normalized b) (hgb : Inner g b = 0)
    (hPg : ApplyGate P g = g) (hPb : ApplyGate P b = 0) :
    let ψ : QState I := (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b
    ∀ n : ℕ, ApplyGate (groverOp ψ P ^ n) ψ =
      (Real.sin ((2 * n + 1 : ℝ) * θ) : ℂ) • g +
      (Real.cos ((2 * n + 1 : ℝ) * θ) : ℂ) • b := by
  intro ψ n
  have hbg : Inner b g = 0 := by
    have h := congrArg (starRingEnd ℂ) hgb
    rw [map_zero] at h
    have hsymm : Inner b g = (starRingEnd ℂ) (Inner g b) := by
      simp only [inner_apply, map_sum, map_mul, Complex.conj_conj]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hsymm, h]
  have hgg : Inner g g = 1 := inner_self_eq_one hg
  have hbb : Inner b b = 1 := inner_self_eq_one hb
  have hstep (α : ℝ) :
      ApplyGate (groverOp ψ P) ((Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b) =
        (Real.sin (α + 2 * θ) : ℂ) • g + (Real.cos (α + 2 * θ) : ℂ) • b := by
    have hIG : ApplyGate (reflectPerp P) ((Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b) =
        -(Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b := by
      unfold reflectPerp ApplyGate
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      change (Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b -
        (2 : ℂ) • ((Real.sin α : ℂ) • ApplyGate P g + (Real.cos α : ℂ) • ApplyGate P b) = _
      rw [hPg, hPb, smul_zero, add_zero]
      ext i; simp; ring
    have hIP (w : QState I) :
        ApplyGate (-(reflectPerp (outerProduct ψ))) w = (2 : ℂ) • (Inner ψ w • ψ) - w := by
      unfold reflectPerp ApplyGate
      rw [Matrix.neg_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        outerProduct_mulVec]
      ext i; simp
    have hmul : ApplyGate (groverOp ψ P) ((Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b) =
        ApplyGate (-(reflectPerp (outerProduct ψ)))
          (ApplyGate (reflectPerp P) ((Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b)) := by
      unfold groverOp ApplyGate
      rw [← Matrix.neg_mul, Matrix.mulVec_mulVec]
    rw [hmul, hIG, hIP]
    have hinner : Inner ψ (-(Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b) =
        (Real.cos (α + θ) : ℂ) := by
      have hlin : Inner ψ (-(Real.sin α : ℂ) • g + (Real.cos α : ℂ) • b) =
          (Real.sin θ : ℂ) * (-(Real.sin α : ℂ)) * Inner g g +
          (Real.sin θ : ℂ) * (Real.cos α : ℂ) * Inner g b +
          (Real.cos θ : ℂ) * (-(Real.sin α : ℂ)) * Inner b g +
          (Real.cos θ : ℂ) * (Real.cos α : ℂ) * Inner b b := by
        simp only [inner_apply, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          map_add, map_mul, Complex.conj_ofReal]
        have hpt (i : I) :
            ((Real.sin θ : ℂ) * (starRingEnd ℂ) (g i) + (Real.cos θ : ℂ) * (starRingEnd ℂ) (b i)) *
                (-(Real.sin α : ℂ) * g i + (Real.cos α : ℂ) * b i) =
              ((Real.sin θ : ℂ) * -(Real.sin α : ℂ)) * ((starRingEnd ℂ) (g i) * g i) +
              ((Real.sin θ : ℂ) * (Real.cos α : ℂ)) * ((starRingEnd ℂ) (g i) * b i) +
              ((Real.cos θ : ℂ) * -(Real.sin α : ℂ)) * ((starRingEnd ℂ) (b i) * g i) +
              ((Real.cos θ : ℂ) * (Real.cos α : ℂ)) * ((starRingEnd ℂ) (b i) * b i) := by ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hlin, hgg, hbb, hgb, hbg]
      have hcos : Real.cos (α + θ) = Real.cos α * Real.cos θ - Real.sin α * Real.sin θ :=
        Real.cos_add α θ
      rw [hcos]
      push_cast
      ring
    rw [hinner]
    have hsin2 : Real.sin (α + 2 * θ) = 2 * Real.cos (α + θ) * Real.sin θ + Real.sin α := by
      have h1 := Real.sin_add (α + θ) θ
      have h2 := Real.sin_sub (α + θ) θ
      have h3 : α + θ + θ = α + 2 * θ := by ring
      have h4 : α + θ - θ = α := by ring
      rw [h3] at h1; rw [h4] at h2
      linarith
    have hcos2 : Real.cos (α + 2 * θ) = 2 * Real.cos (α + θ) * Real.cos θ - Real.cos α := by
      have h1 := Real.cos_add (α + θ) θ
      have h2 := Real.cos_sub (α + θ) θ
      have h3 : α + θ + θ = α + 2 * θ := by ring
      have h4 : α + θ - θ = α := by ring
      rw [h3] at h1; rw [h4] at h2
      linarith
    ext i
    simp only [ψ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsin2, hcos2]
    push_cast
    ring
  induction n with
  | zero =>
    simp [ApplyGate, ψ]
  | succ n ih =>
    have hpow : groverOp ψ P ^ (n + 1) = groverOp ψ P * groverOp ψ P ^ n := pow_succ' _ _
    rw [hpow]
    have happ : ApplyGate (groverOp ψ P * groverOp ψ P ^ n) ψ =
        ApplyGate (groverOp ψ P) (ApplyGate (groverOp ψ P ^ n) ψ) := by
      unfold ApplyGate; rw [Matrix.mulVec_mulVec]
    rw [happ, ih, hstep]
    have harg : (2 * (n : ℝ) + 1) * θ + 2 * θ = (2 * ((n + 1 : ℕ) : ℝ) + 1) * θ := by
      push_cast; ring
    rw [harg]

/-- Boyer–Brassard–Høyer–Tapp finite average identity (Eq. (21)):
for every `M ≥ 1` and `θ` with `sin(2 θ) ≠ 0`,
`(1 / M) * ∑_{N=0}^{M-1} sin²((2N + 1) θ) = 1/2 - sin(4 M θ) / (4 M sin(2 θ))`. -/
theorem bbht_avg_sin_sq (M : ℕ) (hM : 0 < M) (θ : ℝ) (hsin : Real.sin (2 * θ) ≠ 0) :
    (∑ N ∈ Finset.range M, Real.sin ((2 * (N : ℝ) + 1) * θ) ^ 2) / (M : ℝ) =
      1 / 2 - Real.sin (4 * (M : ℝ) * θ) / (4 * (M : ℝ) * Real.sin (2 * θ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcos_sum :
      2 * Real.sin (2 * θ) * ∑ N ∈ Finset.range M, Real.cos (2 * (2 * (N : ℝ) + 1) * θ) =
        Real.sin (4 * (M : ℝ) * θ) := by
    rw [Finset.mul_sum]
    have hterm (N : ℕ) :
        2 * Real.sin (2 * θ) * Real.cos (2 * (2 * (N : ℝ) + 1) * θ) =
          Real.sin (4 * ((N + 1 : ℕ) : ℝ) * θ) - Real.sin (4 * (N : ℝ) * θ) := by
      have h1 := Real.sin_add (2 * (2 * (N : ℝ) + 1) * θ) (2 * θ)
      have h2 := Real.sin_sub (2 * (2 * (N : ℝ) + 1) * θ) (2 * θ)
      have ha : 2 * (2 * (N : ℝ) + 1) * θ + 2 * θ = 4 * ((N + 1 : ℕ) : ℝ) * θ := by
        push_cast; ring
      have hb : 2 * (2 * (N : ℝ) + 1) * θ - 2 * θ = 4 * (N : ℝ) * θ := by ring
      rw [ha] at h1; rw [hb] at h2
      linarith
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun k : ℕ => Real.sin (4 * (k : ℝ) * θ)) M]
    simp
  have hsq (N : ℕ) :
      Real.sin ((2 * (N : ℝ) + 1) * θ) ^ 2 =
        (1 - Real.cos (2 * (2 * (N : ℝ) + 1) * θ)) / 2 := by
    have h := Real.cos_two_mul ((2 * (N : ℝ) + 1) * θ)
    have hsc := Real.sin_sq_add_cos_sq ((2 * (N : ℝ) + 1) * θ)
    have harg : 2 * ((2 * (N : ℝ) + 1) * θ) = 2 * (2 * (N : ℝ) + 1) * θ := by ring
    rw [harg] at h
    linarith
  simp_rw [hsq, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  have hcs : ∑ N ∈ Finset.range M, Real.cos (2 * (2 * (N : ℝ) + 1) * θ) =
      Real.sin (4 * (M : ℝ) * θ) / (2 * Real.sin (2 * θ)) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero hsin)]
    linarith [hcos_sum]
  rw [hcs]
  field_simp [hMpos.ne', hsin]
  ring

/-- Theorem 3.2(ii) (Eqs. (22)–(27)): for every `θ ∈ (0, π/2]` and `M ≥ 1` with `M ≥ 2 / sin(θ)`,
the randomized Grover success probability satisfies `ps(θ) ≥ 1/4 > 9/100`. -/
theorem theorem3_2_success_prob_lower_bound (M : ℕ) (hM : 0 < M) (θ : ℝ)
    (hθ0 : 0 < θ) (hθpi : θ ≤ Real.pi / 2)
    (hMge : 2 / Real.sin θ ≤ (M : ℝ)) :
    (9 : ℝ) / 100 <
      (∑ N ∈ Finset.range M, Real.sin ((2 * (N : ℝ) + 1) * θ) ^ 2) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  by_cases htop : θ = Real.pi / 2
  · subst htop
    have hterm (N : ℕ) : Real.sin ((2 * (N : ℝ) + 1) * (Real.pi / 2)) ^ 2 = 1 := by
      have harg : (2 * (N : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + (N : ℝ) * Real.pi := by ring
      rw [harg, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
      rw [mul_one, pow_two, ← mul_pow]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      div_self hMpos.ne']
    norm_num
  · have hθlt : θ < Real.pi / 2 := lt_of_le_of_ne hθpi htop
    have h2θ0 : 0 < 2 * θ := by linarith
    have h2θpi : 2 * θ < Real.pi := by linarith
    have hsin2_pos : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi h2θ0 h2θpi
    rw [bbht_avg_sin_sq M hM θ hsin2_pos.ne']
    by_cases hmid : θ ≤ Real.pi / 4
    · -- Case 1: θ ∈ (0, π/4], so cos θ ≥ √2/2 and sin(2θ) = 2 sin θ cos θ ≥ √2 sin θ > sin θ,
      -- wait: even simpler, cos θ ≥ 1/2 (in fact ≥ √2/2 ≥ 1/2), so sin(2θ) = 2 sin θ cos θ ≥ sin θ!
      have hcos_ge : (1 : ℝ) / 2 ≤ Real.cos θ := by
        have h1 : Real.cos (Real.pi / 3) ≤ Real.cos θ :=
          Real.cos_le_cos_of_nonneg_of_le_pi hθ0.le (by linarith) (by linarith)
        rwa [Real.cos_pi_div_three] at h1
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
      have hsin2_ge : Real.sin θ ≤ Real.sin (2 * θ) := by
        rw [Real.sin_two_mul]
        nlinarith
      have h4M : 4 ≤ 4 * (M : ℝ) * Real.sin (2 * θ) := by
        have h1 : 2 ≤ (M : ℝ) * Real.sin θ := (div_le_iff₀ hsin_pos).mp hMge
        nlinarith
      have hnum : Real.sin (4 * (M : ℝ) * θ) ≤ 1 := Real.sin_le_one _
      have hfrac : Real.sin (4 * (M : ℝ) * θ) / (4 * (M : ℝ) * Real.sin (2 * θ)) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    · push Not at hmid
      by_cases hupper : (1 / 2 - 1 / (4 * (M : ℝ))) * Real.pi ≤ θ
      · -- Case 3: θ ∈ [(1/2 - 1/(4M))π, π/2) => 4Mθ ∈ [(2M - 1)π, 2Mπ) => sin(4Mθ) ≤ 0!
        have h4M_lo : ((2 * M - 1 : ℕ) : ℝ) * Real.pi ≤ 4 * (M : ℝ) * θ := by
          have h1 : (2 * (M : ℝ) - 1) * Real.pi ≤ 4 * (M : ℝ) * θ := by
            have := mul_le_mul_of_nonneg_left hupper (show (0 : ℝ) ≤ 4 * (M : ℝ) by positivity)
            field_simp [hMpos.ne'] at this ⊢
            linarith
          have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [hcast]; exact h1
        have h4M_hi : 4 * (M : ℝ) * θ ≤ (2 * (M : ℝ)) * Real.pi := by nlinarith
        have hsin_nonpos : Real.sin (4 * (M : ℝ) * θ) ≤ 0 := by
          let φ := 4 * (M : ℝ) * θ - ((2 * M - 1 : ℕ) : ℝ) * Real.pi
          have hφ0 : 0 ≤ φ := by dsimp [φ]; linarith
          have hφpi : φ ≤ Real.pi := by
            dsimp [φ]
            have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; push_cast; ring
            rw [hcast]; linarith
          have harg : 4 * (M : ℝ) * θ = φ + ((2 * M - 1 : ℕ) : ℝ) * Real.pi := by
            dsimp [φ]; ring
          rw [harg, Real.sin_add_nat_mul_pi]
          have hodd : Odd (2 * M - 1) := by
            refine ⟨M - 1, by omega⟩
          rw [hodd.neg_one_pow]
          have hsinφ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 hφpi
          linarith
        have hfrac : Real.sin (4 * (M : ℝ) * θ) / (4 * (M : ℝ) * Real.sin (2 * θ)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hsin_nonpos (by positivity)
        linarith
      · -- Case 2: θ ∈ (π/4, (1/2 - 1/(4M))π) => sin(2θ) = sin(π - 2θ) ≥ (2/π)(π - 2θ) = (4/π)(π/2 - θ)
        push Not at hupper
        have hu_pos : 0 < Real.pi - 2 * θ := by linarith
        have hu_le : Real.pi - 2 * θ ≤ Real.pi / 2 := by linarith
        have hsin_lb : (2 / Real.pi) * (Real.pi - 2 * θ) ≤ Real.sin (2 * θ) := by
          rw [← Real.sin_pi_sub]
          exact Real.mul_le_sin (by linarith) hu_le
        have hgap : Real.pi / (4 * (M : ℝ)) ≤ Real.pi / 2 - θ := by
          have : (1 / 2 - 1 / (4 * (M : ℝ))) * Real.pi = Real.pi / 2 - Real.pi / (4 * (M : ℝ)) := by ring
          linarith
        have hsin2_tight : 1 / (M : ℝ) ≤ Real.sin (2 * θ) := by
          have h1 : (2 / Real.pi) * (2 * (Real.pi / (4 * (M : ℝ)))) ≤ Real.sin (2 * θ) :=
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans hsin_lb
          have h2 : (2 / Real.pi) * (2 * (Real.pi / (4 * (M : ℝ)))) = 1 / (M : ℝ) := by
            field_simp [Real.pi_pos.ne', hMpos.ne']; ring
          linarith
        have h4M : 4 ≤ 4 * (M : ℝ) * Real.sin (2 * θ) := by
          have := mul_le_mul_of_nonneg_left hsin2_tight (show (0 : ℝ) ≤ 4 * (M : ℝ) by positivity)
          field_simp [hMpos.ne'] at this ⊢
          linarith
        have hfrac : Real.sin (4 * (M : ℝ) * θ) / (4 * (M : ℝ) * Real.sin (2 * θ)) ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have := Real.sin_le_one (4 * (M : ℝ) * θ)
          nlinarith
        linarith

/-- Theorem 3.2(i): Algorithm 1 picks `N ∈ {0, ..., M - 1}` with `M = ⌈2 / √ε⌉`, making
1 initial `Q_c` call plus 2 calls (`Q_c`, `Q_c†`) per Grover iterate, for at most
`1 + 2 * (M - 1) = 2 * M - 1 ≤ 4 / √ε + 1` bidirectional oracle calls. -/
theorem theorem3_2_part1_oracle_calls {ε : ℝ} (hε : 0 < ε) (M : ℕ)
    (hM : M = Nat.ceil (2 / Real.sqrt ε)) :
    0 < M ∧ 1 + 2 * (M - 1) = 2 * M - 1 ∧
    ((2 * M - 1 : ℕ) : ℝ) ≤ 4 / Real.sqrt ε + 1 := by
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hval_pos : 0 < 2 / Real.sqrt ε := div_pos (by norm_num) hsq
  have hM_pos : 0 < M := by
    rw [hM]; exact Nat.ceil_pos.mpr hval_pos
  have hM_lt : (M : ℝ) < 2 / Real.sqrt ε + 1 := by
    rw [hM]; exact Nat.ceil_lt_add_one hval_pos.le
  refine ⟨hM_pos, by omega, ?_⟩
  have hcast : ((2 * M - 1 : ℕ) : ℝ) = 2 * (M : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have h4 : 2 * (2 / Real.sqrt ε) = 4 / Real.sqrt ε := by ring
  linarith

/-- Theorem 3.2(iii) (Eq. (20)): conditional on measuring a good outcome `(x, c x) ∈ G` after `N`
Grover iterates applied to `|ψ_c⟩ = sin θ |g⟩ + cos θ |b⟩` (where `|g⟩` and `|b⟩` are the
normalized projections of `quantumExample D c` onto `G` and `Gᶜ`), the Born probability of each
good basis element `(x, c x) ∈ G` equals `sin²((2N + 1) θ) * (D x / p_G)` and the total good-event
mass equals `sin²((2N + 1) θ)`, so whenever `sin((2N + 1) θ) ≠ 0` the conditional distribution is
identically `D x / p_G`, independent of `N`. -/
theorem theorem3_2_part3_conditional_law {D : X → ℝ} (hD0 : ∀ x, 0 ≤ D x) (hD1 : ∑ x, D x = 1)
    (c : X → Bool) (G : Finset (X × Bool))
    (hpG0 : 0 < ∑ x : X, if (x, c x) ∈ G then D x else 0)
    (hpG1 : (∑ x : X, if (x, c x) ∈ G then D x else 0) < 1) :
    let pG : ℝ := ∑ x : X, if (x, c x) ∈ G then D x else 0
    let θ : ℝ := Real.arcsin (Real.sqrt pG)
    let g : QState (X × Bool) := fun xb =>
      if xb ∈ G then ((Real.sqrt pG)⁻¹ : ℂ) * quantumExample D c xb else 0
    let b : QState (X × Bool) := fun xb =>
      if xb ∉ G then ((Real.sqrt (1 - pG))⁻¹ : ℂ) * quantumExample D c xb else 0
    quantumExample D c = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b ∧
    ∀ (N : ℕ) (x : X), (x, c x) ∈ G →
      ‖ApplyGate (groverOp (quantumExample D c) (goodProjector G) ^ N)
          (quantumExample D c) (x, c x)‖ ^ 2 =
        Real.sin ((2 * (N : ℝ) + 1) * θ) ^ 2 * (D x / pG) := by
  intro pG θ g b
  have hpG_pos : 0 < pG := hpG0
  have h1pG_pos : 0 < 1 - pG := sub_pos.mpr hpG1
  have hsqG_pos : 0 < Real.sqrt pG := Real.sqrt_pos.mpr hpG_pos
  have hsqB_pos : 0 < Real.sqrt (1 - pG) := Real.sqrt_pos.mpr h1pG_pos
  have hsinθ : Real.sin θ = Real.sqrt pG :=
    Real.sin_arcsin (by linarith) ((Real.sqrt_le_sqrt hpG1.le).trans_eq Real.sqrt_one)
  have hcosθ : Real.cos θ = Real.sqrt (1 - pG) := by
    rw [Real.cos_arcsin, Real.sq_sqrt hpG_pos.le]
  have hdecomp : quantumExample D c = (Real.sin θ : ℂ) • g + (Real.cos θ : ℂ) • b := by
    funext xb
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsinθ, hcosθ, g, b]
    by_cases hmem : xb ∈ G
    · simp only [hmem, ↓reduceIte, not_true_eq_false, mul_zero, add_zero]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsqG_pos.ne'), one_mul]
    · simp only [hmem, ↓reduceIte, not_false_eq_true, mul_zero, zero_add]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hsqB_pos.ne'), one_mul]
  have hg_norm : Normalized g := by
    change ∑ xb : X × Bool, ‖g xb‖ ^ 2 = 1
    rw [Fintype.sum_prod_type]
    have hrow (x : X) : ∑ y : Bool, ‖g (x, y)‖ ^ 2 = if (x, c x) ∈ G then D x / pG else 0 := by
      by_cases hmem : (x, c x) ∈ G
      · cases hc : c x <;>
          (rw [hc] at hmem;
           simp [g, quantumExample, hc, hmem, norm_inv, Complex.norm_real,
             mul_pow, Real.sq_sqrt (hD0 x), Real.sq_sqrt hpG_pos.le, div_eq_inv_mul])
      · cases hc : c x <;>
          (rw [hc] at hmem; simp [g, quantumExample, hc, hmem])
    simp_rw [hrow]
    have hsum : (∑ x : X, if (x, c x) ∈ G then D x / pG else 0) = pG / pG := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hsum, div_self hpG_pos.ne']
  have hb_norm : Normalized b := by
    change ∑ xb : X × Bool, ‖b xb‖ ^ 2 = 1
    rw [Fintype.sum_prod_type]
    have hrow (x : X) : ∑ y : Bool, ‖b (x, y)‖ ^ 2 = if (x, c x) ∉ G then D x / (1 - pG) else 0 := by
      by_cases hmem : (x, c x) ∈ G
      · cases hc : c x <;>
          (rw [hc] at hmem; simp [b, quantumExample, hc, hmem])
      · cases hc : c x <;>
          (rw [hc] at hmem;
           simp [b, quantumExample, hc, hmem, norm_inv, Complex.norm_real,
             mul_pow, Real.sq_sqrt (hD0 x), Real.sq_sqrt h1pG_pos.le, div_eq_inv_mul])
    simp_rw [hrow]
    have hcomp : (∑ x : X, if (x, c x) ∉ G then D x else 0) = 1 - pG := by
      have htot : (∑ x : X, if (x, c x) ∈ G then D x else 0) +
          (∑ x : X, if (x, c x) ∉ G then D x else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hD1]
        refine Finset.sum_congr rfl fun x _ => by by_cases h : (x, c x) ∈ G <;> simp [h]
      linarith
    have hsum : (∑ x : X, if (x, c x) ∉ G then D x / (1 - pG) else 0) = (1 - pG) / (1 - pG) := by
      rw [← hcomp, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [hsum, div_self h1pG_pos.ne']
  have hgb : Qatlib.Foundations.PureStateMath.Inner g b = 0 := by
    simp only [inner_apply, g, b]
    refine Finset.sum_eq_zero fun xb _ => by by_cases h : xb ∈ G <;> simp [h]
  have hPg : ApplyGate (goodProjector G) g = g := by
    funext xb
    dsimp [ApplyGate, goodProjector]
    rw [Matrix.mulVec_diagonal]
    by_cases h : xb ∈ G <;> simp [g, h]
  have hPb : ApplyGate (goodProjector G) b = 0 := by
    funext xb
    dsimp [ApplyGate, goodProjector]
    rw [Matrix.mulVec_diagonal]
    by_cases h : xb ∈ G <;> simp [b, h]
  refine ⟨hdecomp, fun N x hxG => ?_⟩
  rw [hdecomp]
  rw [groverOp_pow_apply hg_norm hb_norm hgb hPg hPb N]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, g, b, hxG, ↓reduceIte, not_true_eq_false,
    mul_zero, add_zero, quantumExample, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  rw [mul_pow, mul_pow, inv_pow, sq_abs, sq_abs, sq_abs, Real.sq_sqrt hpG_pos.le,
    Real.sq_sqrt (hD0 x), div_eq_inv_mul]

end QatlibQuantumMachineLearning.Papers.OracleQPAC23
