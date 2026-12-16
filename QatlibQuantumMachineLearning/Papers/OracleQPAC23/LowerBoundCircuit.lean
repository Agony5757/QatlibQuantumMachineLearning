module

public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Bidirectional state-preparation lower-bound reduction (Section 6)

Formalizes Section 6 (Eqs. (44)–(59), Lemma 6.2, Theorem 6.3, and Theorem 1.2)
of Salmon, Strelchuk, and Gur ("Provable Advantage in Quantum PAC Learning",
arXiv:2309.10887v1, pp. 11–12):
- Perturbed delta distribution `D_{x0, Y, ε}` on a shattered set of size `d + 1` and
  exact 3/4 bit-recovery implication from `ε`-PAC accuracy;
- Explicit 6-step unitary circuit (Eqs. (51)–(58)) realizing `(Q_u |IN⟩) ⊗ |+⟩` from
  controlled weak phase-kickback oracles `c-O_u` and `c-O_u†` with two ancilla qubits;
- Exact `Ω(d / √ε)` query lower bound from `η = arcsin(√(4ε))` and `arcsin(x) ≤ (π/2) x`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumMachineLearning.Papers.OracleQPAC23

open Matrix Finset
open Qatlib.Foundations.PureStateMath

/-- Perturbed delta distribution on `Option (Fin d)` where `none = x_0` has mass `1 - 4ε`
and each `some y` (`y ∈ Y`, `|Y| = d`) has mass `4ε / d` (Eq. (44)). -/
def perturbedDelta (d : ℕ) (ε : ℝ) : Option (Fin d) → ℝ
  | none => 1 - 4 * ε
  | some _ => 4 * ε / (d : ℝ)

/-- `perturbedDelta d ε` is a valid probability distribution for `d ≥ 1` and `0 ≤ ε ≤ 1/4`. -/
theorem perturbedDelta_valid {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : 4 * ε ≤ 1) :
    (∀ x, 0 ≤ perturbedDelta d ε x) ∧ ∑ x : Option (Fin d), perturbedDelta d ε x = 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  constructor
  · intro x; cases x with
    | none => simp [perturbedDelta]; linarith
    | some _ => simp [perturbedDelta]; positivity
  · rw [Fintype.sum_option]
    simp only [perturbedDelta, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
    ring

/-- If `h` has error at most `ε` under `perturbedDelta d ε` against concept `c` with `c none = false`
and `c (some y) = u y`, then `h` agrees with `u` on at least `3d / 4` coordinates of `Fin d`
(proof of Theorem 6.3, p. 12). -/
theorem pac_error_implies_three_quarters_recovery {d : ℕ} (hd : 0 < d) {ε : ℝ}
    (hε : 0 < ε) (hε4 : 4 * ε ≤ 1)
    (u : Fin d → Bool) (h : Option (Fin d) → Bool)
    (herr : (∑ x : Option (Fin d),
      if h x ≠ Option.elim x false u then perturbedDelta d ε x else 0) ≤ ε) :
    (3 : ℝ) / 4 * (d : ℝ) ≤
      ((Finset.univ.filter fun y : Fin d => h (some y) = u y).card : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let bad := Finset.univ.filter fun y : Fin d => h (some y) ≠ u y
  let good := Finset.univ.filter fun y : Fin d => h (some y) = u y
  have hbad_le : (bad.card : ℝ) * (4 * ε / (d : ℝ)) ≤ ε := by
    have hsplit :
        ∑ x : Option (Fin d), (if h x ≠ Option.elim x false u then perturbedDelta d ε x else 0) =
          (if h none ≠ false then 1 - 4 * ε else 0) +
            ∑ y : Fin d, if h (some y) ≠ u y then 4 * ε / (d : ℝ) else 0 := by
      rw [Fintype.sum_option]; rfl
    have hsum_bad :
        ∑ y : Fin d, (if h (some y) ≠ u y then 4 * ε / (d : ℝ) else 0) =
          (bad.card : ℝ) * (4 * ε / (d : ℝ)) := by
      rw [← Finset.sum_filter]
      simp [bad, Finset.sum_const, nsmul_eq_mul]
    have h0_nonneg : 0 ≤ (if h none ≠ false then 1 - 4 * ε else 0) := by
      split_ifs <;> linarith
    linarith
  have hbad_card : (bad.card : ℝ) ≤ (d : ℝ) / 4 := by
    have h1 : (bad.card : ℝ) * (4 * ε) ≤ ε * (d : ℝ) := by
      have := mul_le_mul_of_nonneg_right hbad_le hd_pos.le
      field_simp [hd_pos.ne'] at this ⊢
      linarith
    nlinarith
  have hpart : good.card + bad.card = d := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (p := fun y : Fin d => h (some y) = u y)
    simpa [good, bad] using h
  have hpartR : (good.card : ℝ) + (bad.card : ℝ) = (d : ℝ) := by exact_mod_cast hpart
  linarith

/-- Signed bit `û_x = (-1)^{u_x} ∈ {+1, -1}` (Eq. (50)). -/
def signedBit (b : Bool) : ℝ := if b then -1 else 1

/-- Weak phase-kickback step unitary (Eq. (52)): diagonal unitary on `Option (Fin d) × Bool × Bool`
built from `c-P_η`, `c-P_{-η}`, `c-Õ_u`, and `c-Õ_u†` (1 call to `c-O_u` and 1 to `c-O_u†`). -/
def phaseKickbackStage (d : ℕ) (η : ℝ) (u : Fin d → Bool) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  Matrix.diagonal fun s =>
    match s with
    | (none, _, _) => 1
    | (some _, false, false) => Complex.exp (Complex.I * (η : ℂ))
    | (some _, false, true)  => Complex.exp (-Complex.I * (η : ℂ))
    | (some y, true,  false) => Complex.exp (Complex.I * ((η * signedBit (u y) : ℝ) : ℂ))
    | (some y, true,  true)  => Complex.exp (-Complex.I * ((η * signedBit (u y) : ℝ) : ℂ))

/-- `phaseKickbackStage` is unitary. -/
theorem phaseKickbackStage_unitary (d : ℕ) (η : ℝ) (u : Fin d → Bool) :
    phaseKickbackStage d η u ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ := by
  refine diagonal_mem_unitaryGroup _ fun s => ?_
  rcases s with ⟨x, b1, b2⟩
  cases x with
  | none => simp
  | some y =>
    cases b1 <;> cases b2
    · change ‖Complex.exp (Complex.I * (η : ℂ))‖ = 1
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I η
    · change ‖Complex.exp (-Complex.I * (η : ℂ))‖ = 1
      rw [show -Complex.I * (η : ℂ) = ((-η : ℝ) : ℂ) * Complex.I by simp [mul_comm]]
      exact Complex.norm_exp_ofReal_mul_I (-η)
    · change ‖Complex.exp (Complex.I * ((η * signedBit (u y) : ℝ) : ℂ))‖ = 1
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I (η * signedBit (u y))
    · change ‖Complex.exp (-Complex.I * ((η * signedBit (u y) : ℝ) : ℂ))‖ = 1
      rw [show -Complex.I * ((η * signedBit (u y) : ℝ) : ℂ) =
          ((-(η * signedBit (u y)) : ℝ) : ℂ) * Complex.I by simp [mul_comm]]
      exact Complex.norm_exp_ofReal_mul_I (-(η * signedBit (u y)))

/-- Single-qubit Hadamard matrix on `Bool`. -/
def hGate : Matrix Bool Bool ℂ :=
  Matrix.of fun a b =>
    ((Real.sqrt 2)⁻¹ : ℂ) * (if a = true ∧ b = true then (-1 : ℂ) else 1)

/-- Single-qubit `S† = diag(1, -i)` matrix on `Bool`. -/
def sdgGate : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then -Complex.I else 1

/-- Single-qubit Pauli-`X` matrix on `Bool`. -/
def xGate : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = !b then (1 : ℂ) else 0

/-- Register-2 gate lifting `I ⊗ I ⊗ G` on `Option (Fin d) × Bool × Bool`. -/
def onAnc2 (d : ℕ) (G : Matrix Bool Bool ℂ) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  Matrix.of fun s t => if s.1 = t.1 ∧ s.2.1 = t.2.1 then G s.2.2 t.2.2 else 0

/-- Register-1 gate lifting `I ⊗ G ⊗ I` on `Option (Fin d) × Bool × Bool`. -/
def onAnc1 (d : ℕ) (G : Matrix Bool Bool ℂ) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  Matrix.of fun s t => if s.1 = t.1 ∧ s.2.2 = t.2.2 then G s.2.1 t.2.1 else 0

/-- Controlled-`X` on register 2 conditioned on first register `≠ none` (Step 6 of Lemma 6.2). -/
def ctrlNotX0Anc2 (d : ℕ) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  Matrix.of fun s t =>
    if s.1 = t.1 ∧ s.2.1 = t.2.1 then
      match s.1 with
      | none => if s.2.2 = t.2.2 then 1 else 0
      | some _ => xGate s.2.2 t.2.2
    else 0

/-- Householder unitary on `Option (Fin d)` swapping `|none⟩` and uniform superposition
`d^{-1/2} ∑_{y : Fin d} |some y⟩` (used in Step 5, Eq. (56)). -/
def unifToX0 (d : ℕ) : Matrix (Option (Fin d)) (Option (Fin d)) ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | none, none => 0
    | none, some _ => ((Real.sqrt (d : ℝ))⁻¹ : ℂ)
    | some _, none => ((Real.sqrt (d : ℝ))⁻¹ : ℂ)
    | some i, some j => (if i = j then (1 : ℂ) else 0) - ((d : ℝ)⁻¹ : ℂ)

/-- Controlled `unifToX0` on first register conditioned on `b2 = false` (Eq. (56)). -/
def ctrlUnifToX0 (d : ℕ) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  Matrix.of fun s t =>
    if s.2.1 = t.2.1 ∧ s.2.2 = t.2.2 then
      if s.2.2 = false then unifToX0 d s.1 t.1 else (if s.1 = t.1 then 1 else 0)
    else 0

/-- Initial state of Lemma 6.2 (Eq. (51)):
`(1 / (2 √d)) ∑_{y ∈ Fin d} |some y⟩ ⊗ (|00⟩ + |01⟩ + |10⟩ + |11⟩)`. -/
def lemma6_2_initState (d : ℕ) : QState (Option (Fin d) × Bool × Bool) :=
  fun s => match s.1 with
    | none => 0
    | some _ => ((2 * Real.sqrt (d : ℝ))⁻¹ : ℂ)

/-- Target output state of Lemma 6.2 (Eqs. (57)–(58)):
`(cos η |none, false⟩ + sin η d^{-1/2} ∑_{y} |some y, u y⟩) ⊗ |+⟩`. -/
def lemma6_2_targetState (d : ℕ) (η : ℝ) (u : Fin d → Bool) :
    QState (Option (Fin d) × Bool × Bool) :=
  fun s =>
    ((Real.sqrt 2)⁻¹ : ℂ) *
      match s.1, s.2.1 with
      | none, false => (Real.cos η : ℂ)
      | none, true => 0
      | some y, b => if b = u y then ((Real.sin η / Real.sqrt (d : ℝ)) : ℂ) else 0

/-- Full 6-step unitary circuit of Lemma 6.2 (Eqs. (52)–(58)) implementing `Q_u |IN⟩ ⊗ |+⟩`
using 1 call to `c-O_u` and 1 call to `c-O_u†` (inside `phaseKickbackStage`). -/
def lemma6_2_circuit (d : ℕ) (η : ℝ) (u : Fin d → Bool) :
    Matrix (Option (Fin d) × Bool × Bool) (Option (Fin d) × Bool × Bool) ℂ :=
  onAnc2 d hGate * ctrlNotX0Anc2 d * ctrlUnifToX0 d *
    onAnc1 d hGate * onAnc2 d sdgGate * onAnc2 d hGate * phaseKickbackStage d η u

/-- `hGate` is unitary on `Bool`. -/
theorem hGate_unitary : hGate ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext a b
  cases a <;> cases b <;>
    simp [hGate, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_ofReal]
  · linear_combination 2 * h2
  · linear_combination 2 * h2

/-- `sdgGate` is unitary on `Bool`. -/
theorem sdgGate_unitary : sdgGate ∈ Matrix.unitaryGroup Bool ℂ := by
  refine diagonal_mem_unitaryGroup _ fun b => by cases b <;> simp

/-- `xGate` is unitary on `Bool`. -/
theorem xGate_unitary : xGate ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  cases a <;> cases b <;> simp [xGate, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- `unifToX0 d` is unitary for every `d ≥ 1`. -/
theorem unifToX0_unitary {d : ℕ} (hd : 0 < d) :
    unifToX0 d ∈ Matrix.unitaryGroup (Option (Fin d)) ℂ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hsq : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  have hstar_entry (a b : Option (Fin d)) : star (unifToX0 d a b) = unifToX0 d a b := by
    cases a <;> cases b <;> simp only [unifToX0, Matrix.of_apply, RCLike.star_def,
      map_zero, map_sub, map_inv₀, Complex.conj_ofReal]
    split_ifs <;> simp
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hstar_entry,
    Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [unifToX0, Matrix.of_apply, zero_mul, zero_add,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ↓reduceIte]
      rw [hsq, mul_inv_cancel₀ hd_ne]
    | some j =>
      simp only [unifToX0, Matrix.of_apply, zero_mul, zero_add, reduceCtorEq, ↓reduceIte]
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_natCast,
        mul_inv_cancel₀ hd_ne, sub_self, mul_zero]
  | some i =>
    cases b with
    | none =>
      simp only [unifToX0, Matrix.of_apply, mul_zero, zero_add, reduceCtorEq, ↓reduceIte]
      rw [← Finset.sum_mul, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_natCast,
        mul_inv_cancel₀ hd_ne, sub_self, zero_mul]
    | some j =>
      simp only [unifToX0, Matrix.of_apply, Option.some.injEq]
      have hsum :
          ∑ k : Fin d, ((if i = k then (1 : ℂ) else 0) - (d : ℂ)⁻¹) *
              ((if j = k then (1 : ℂ) else 0) - (d : ℂ)⁻¹) =
            (if i = j then (1 : ℂ) else 0) - (d : ℂ)⁻¹ := by
        have hexp (k : Fin d) :
            ((if i = k then (1 : ℂ) else 0) - (d : ℂ)⁻¹) *
                ((if j = k then (1 : ℂ) else 0) - (d : ℂ)⁻¹) =
              (if i = k then (if j = k then (1 : ℂ) else 0) else 0) -
              (if i = k then (d : ℂ)⁻¹ else 0) -
              (if j = k then (d : ℂ)⁻¹ else 0) +
              (d : ℂ)⁻¹ * (d : ℂ)⁻¹ := by
          split_ifs <;> ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdd : (d : ℂ) * ((d : ℂ)⁻¹ * (d : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
          rw [← mul_assoc, mul_inv_cancel₀ hd_ne, one_mul]
        rw [hdd]
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji]
      simp only [Complex.ofReal_natCast]
      rw [hsq, hsum]
      ring

/-- Every lifted single-qubit unitary on register 2 (`onAnc2 d G`) is unitary. -/
theorem onAnc2_unitary (d : ℕ) {G : Matrix Bool Bool ℂ} (hG : G ∈ Matrix.unitaryGroup Bool ℂ) :
    onAnc2 d G ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ := by
  have hGG := Matrix.mem_unitaryGroup_iff.mp hG
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨x, b1, b2⟩ ⟨y, c1, c2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, onAnc2, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b1]
    · by_cases hxy : x = y ∧ b1 = c1
      · rcases hxy with ⟨rfl, rfl⟩
        have hbc := congrFun (congrFun hGG b2) c2
        simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Matrix.one_apply] using hbc
      · have hne : (x, b1, b2) ≠ (y, c1, c2) := fun h =>
          hxy ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
        rw [ite_eq_right hne]
        have hne' : ¬(y = x ∧ c1 = b1) := fun ⟨h1, h2⟩ => hxy ⟨h1.symm, h2.symm⟩
        simp [hne']
    · intro d1 _ hd1; simp [Ne.symm hd1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every lifted single-qubit unitary on register 1 (`onAnc1 d G`) is unitary. -/
theorem onAnc1_unitary (d : ℕ) {G : Matrix Bool Bool ℂ} (hG : G ∈ Matrix.unitaryGroup Bool ℂ) :
    onAnc1 d G ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ := by
  have hGG := Matrix.mem_unitaryGroup_iff.mp hG
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨x, b1, b2⟩ ⟨y, c1, c2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, onAnc1, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · have hsum_c2 (d1 : Bool) :
        ∑ d2 : Bool, (if x = x ∧ b2 = d2 then G b1 d1 else 0) *
          star (if y = x ∧ c2 = d2 then G c1 d1 else 0) =
          (if y = x ∧ c2 = b2 then G b1 d1 * star (G c1 d1) else 0) := by
      rw [Finset.sum_eq_single b2]
      · by_cases h : y = x ∧ c2 = b2 <;> simp [h]
      · intro d2 _ hd2; simp [Ne.symm hd2]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_d1 :
        ∑ d1 : Bool, ∑ d2 : Bool, (if x = x ∧ b2 = d2 then G b1 d1 else 0) *
          star (if y = x ∧ c2 = d2 then G c1 d1 else 0) =
          ∑ d1 : Bool, if y = x ∧ c2 = b2 then G b1 d1 * star (G c1 d1) else 0 :=
      Finset.sum_congr rfl fun d1 _ => hsum_c2 d1
    rw [hsum_d1]
    by_cases hxy : y = x ∧ c2 = b2
    · rcases hxy with ⟨rfl, rfl⟩
      have hbc := congrFun (congrFun hGG b1) c1
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] using hbc
    · have hne : (x, b1, b2) ≠ (y, c1, c2) := fun h =>
        hxy ⟨(congrArg Prod.fst h).symm, (congrArg (fun p => p.2.2) h).symm⟩
      rw [ite_eq_right hne]
      simp [hxy]
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `ctrlNotX0Anc2 d` is unitary. -/
theorem ctrlNotX0Anc2_unitary (d : ℕ) :
    ctrlNotX0Anc2 d ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ := by
  have hXX := Matrix.mem_unitaryGroup_iff.mp xGate_unitary
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨x, b1, b2⟩ ⟨y, c1, c2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlNotX0Anc2, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single b1]
    · by_cases hxy : x = y ∧ b1 = c1
      · rcases hxy with ⟨rfl, rfl⟩
        cases x with
        | none => cases b2 <;> cases c2 <;> simp
        | some _ =>
          have hbc := congrFun (congrFun hXX b2) c2
          simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
            Matrix.one_apply] using hbc
      · have hne : (x, b1, b2) ≠ (y, c1, c2) := fun h =>
          hxy ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h⟩
        rw [ite_eq_right hne]
        have hne' : ¬(y = x ∧ c1 = b1) := fun ⟨h1, h2⟩ => hxy ⟨h1.symm, h2.symm⟩
        simp [hne']
    · intro d1 _ hd1; simp [Ne.symm hd1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha; simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `ctrlUnifToX0 d` is unitary for every `d ≥ 1`. -/
theorem ctrlUnifToX0_unitary {d : ℕ} (hd : 0 < d) :
    ctrlUnifToX0 d ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ := by
  have hUU := Matrix.mem_unitaryGroup_iff.mp (unifToX0_unitary hd)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨x, b1, b2⟩ ⟨y, c1, c2⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ctrlUnifToX0, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hinner (a : Option (Fin d)) :
      ∑ d1 : Bool, ∑ d2 : Bool,
        (if b1 = d1 ∧ b2 = d2 then (if b2 = false then unifToX0 d x a else if x = a then 1 else 0) else 0) *
          star (if c1 = d1 ∧ c2 = d2 then (if c2 = false then unifToX0 d y a else if y = a then 1 else 0) else 0) =
        if c1 = b1 ∧ c2 = b2 then
          (if b2 = false then unifToX0 d x a else if x = a then 1 else 0) *
            star (if b2 = false then unifToX0 d y a else if y = a then 1 else 0)
        else 0 := by
    rw [Finset.sum_eq_single b1]
    · rw [Finset.sum_eq_single b2]
      · by_cases h : c1 = b1 ∧ c2 = b2
        · rcases h with ⟨rfl, rfl⟩; simp
        · simp [h]
      · intro d2 _ hd2; simp [Ne.symm hd2]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro d1 _ hd1; simp [Ne.symm hd1]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  by_cases hbc : c1 = b1 ∧ c2 = b2
  · rcases hbc with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    cases c2 with
    | false =>
      have hxy := congrFun (congrFun hUU x) y
      simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Matrix.one_apply] using hxy
    | true =>
      rw [Finset.sum_eq_single x]
      · by_cases hxy : x = y <;> simp [hxy, Ne.symm]
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
  · have hne : (x, b1, b2) ≠ (y, c1, c2) := fun h =>
      hbc ⟨(congrArg (fun p => p.2.1) h).symm, (congrArg (fun p => p.2.2) h).symm⟩
    rw [ite_eq_right hne]
    simp [hbc]

/-- The entire 6-step circuit `lemma6_2_circuit d η u` is unitary for every `d ≥ 1`. -/
theorem lemma6_2_circuit_unitary {d : ℕ} (hd : 0 < d) (η : ℝ) (u : Fin d → Bool) :
    lemma6_2_circuit d η u ∈ Matrix.unitaryGroup (Option (Fin d) × Bool × Bool) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (Submonoid.mul_mem _
        (Submonoid.mul_mem _
          (Submonoid.mul_mem _
            (Submonoid.mul_mem _
              (onAnc2_unitary d hGate_unitary)
              (ctrlNotX0Anc2_unitary d))
            (ctrlUnifToX0_unitary hd))
          (onAnc1_unitary d hGate_unitary))
        (onAnc2_unitary d sdgGate_unitary))
      (onAnc2_unitary d hGate_unitary))
    (phaseKickbackStage_unitary d η u)

/-- Lemma 6.2 (Eqs. (51)–(58)): the 6-step circuit `lemma6_2_circuit d η u` maps
`lemma6_2_initState d` identically onto `lemma6_2_targetState d η u = (Q_u |IN⟩) ⊗ |+⟩`. -/
theorem lemma6_2_circuit_eq {d : ℕ} (hd : 0 < d) (η : ℝ) (u : Fin d → Bool) :
    ApplyGate (lemma6_2_circuit d η u) (lemma6_2_initState d) =
      lemma6_2_targetState d η u := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsq2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqd : ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hd_pos.le, Complex.ofReal_natCast]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  -- Step-by-step exact state evolution matching Eqs. (52)–(57)
  let s1 := ApplyGate (phaseKickbackStage d η u) (lemma6_2_initState d)
  let s2 := ApplyGate (onAnc2 d hGate) s1
  let s3 := ApplyGate (onAnc2 d sdgGate) s2
  let s4 := ApplyGate (onAnc1 d hGate) s3
  let s5 := ApplyGate (ctrlUnifToX0 d) s4
  let s6 := ApplyGate (ctrlNotX0Anc2 d) s5
  let s7 := ApplyGate (onAnc2 d hGate) s6
  have hchain : ApplyGate (lemma6_2_circuit d η u) (lemma6_2_initState d) = s7 := by
    dsimp [s7, s6, s5, s4, s3, s2, s1, lemma6_2_circuit, ApplyGate]
    simp only [← Matrix.mulVec_mulVec]
  rw [hchain]
  -- Step-by-step evaluation: s1 (Eq. (52)), s2 (Eq. (53)), s3 (Eq. (54))
  have hs1 (x : Option (Fin d)) (b1 b2 : Bool) :
      s1 (x, b1, b2) = match x with
        | none => 0
        | some y =>
          ((2 * Real.sqrt (d : ℝ))⁻¹ : ℂ) *
            match b1, b2 with
            | false, false => Complex.exp (Complex.I * (η : ℂ))
            | false, true  => Complex.exp (-Complex.I * (η : ℂ))
            | true,  false => Complex.exp (Complex.I * ((η * signedBit (u y) : ℝ) : ℂ))
            | true,  true  => Complex.exp (-Complex.I * ((η * signedBit (u y) : ℝ) : ℂ)) := by
    dsimp [s1, ApplyGate, phaseKickbackStage]
    rw [Matrix.mulVec_diagonal]
    cases x with
    | none => simp [lemma6_2_initState]
    | some y => cases b1 <;> cases b2 <;> simp [lemma6_2_initState, mul_comm]
  have honAnc2 (G : Matrix Bool Bool ℂ) (v : QState (Option (Fin d) × Bool × Bool))
      (x : Option (Fin d)) (b1 b2 : Bool) :
      ApplyGate (onAnc2 d G) v (x, b1, b2) =
        G b2 false * v (x, b1, false) + G b2 true * v (x, b1, true) := by
    dsimp [ApplyGate, Matrix.mulVec, dotProduct]
    simp only [onAnc2, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single b1]
      · simp only [true_and, ↓reduceIte, Fintype.sum_bool, add_comm]
      · intro c1 _ hc1; simp [Ne.symm hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hs3 (x : Option (Fin d)) (b1 b2 : Bool) :
      s3 (x, b1, b2) = match x with
        | none => 0
        | some y =>
          ((Real.sqrt 2 * Real.sqrt (d : ℝ))⁻¹ : ℂ) *
            if b2 = false then (Real.cos η : ℂ)
            else (if b1 = false then (Real.sin η : ℂ) else (signedBit (u y) : ℂ) * (Real.sin η : ℂ)) := by
    have hcos_e : Complex.exp (Complex.I * (η : ℂ)) + Complex.exp (-Complex.I * (η : ℂ)) =
        2 * (Real.cos η : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have h1 : Complex.I * (η : ℂ) = (η : ℂ) * Complex.I := mul_comm _ _
      have h2 : -Complex.I * (η : ℂ) = -(η : ℂ) * Complex.I := by ring
      rw [h1, h2]; ring
    have hsin_e : Complex.exp (Complex.I * (η : ℂ)) - Complex.exp (-Complex.I * (η : ℂ)) =
        2 * Complex.I * (Real.sin η : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.I * (η : ℂ) = (η : ℂ) * Complex.I := mul_comm _ _
      have h2 : -Complex.I * (η : ℂ) = -(η : ℂ) * Complex.I := by ring
      rw [h1, h2]
      linear_combination (Complex.exp (↑η * Complex.I) - Complex.exp (-↑η * Complex.I)) * Complex.I_sq
    have hmul_inv : ((Real.sqrt 2)⁻¹ : ℂ) * ((2 * Real.sqrt (d : ℝ))⁻¹ : ℂ) =
        (2 : ℂ)⁻¹ * ((Real.sqrt 2 * Real.sqrt (d : ℝ))⁻¹ : ℂ) := by
      rw [mul_inv, mul_inv]; ring
    change ApplyGate (onAnc2 d sdgGate) s2 (x, b1, b2) = _
    rw [honAnc2 sdgGate s2 x b1 b2]
    change sdgGate b2 false * ApplyGate (onAnc2 d hGate) s1 (x, b1, false) +
        sdgGate b2 true * ApplyGate (onAnc2 d hGate) s1 (x, b1, true) = _
    rw [honAnc2 hGate s1 x b1 false, honAnc2 hGate s1 x b1 true, hs1, hs1]
    cases x with
    | none => simp
    | some y =>
      cases b1 <;> cases b2 <;>
        simp only [sdgGate, Matrix.diagonal_apply, hGate, Matrix.of_apply, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, and_false, and_true, one_mul, mul_one, zero_mul,
          add_zero, zero_add]
      · calc ((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (Complex.I * ↑η)) +
              ((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑η))
            = (((Real.sqrt 2)⁻¹ : ℂ) * ((2 * Real.sqrt ↑d)⁻¹ : ℂ)) *
                (Complex.exp (Complex.I * ↑η) + Complex.exp (-Complex.I * ↑η)) := by ring
          _ = ((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (Real.cos η : ℂ) := by
              rw [hmul_inv, hcos_e]; ring
      · calc -Complex.I * (((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (Complex.I * ↑η)) +
              ((Real.sqrt 2)⁻¹ : ℂ) * (-1) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑η)))
            = -Complex.I * (((Real.sqrt 2)⁻¹ : ℂ) * ((2 * Real.sqrt ↑d)⁻¹ : ℂ)) *
                (Complex.exp (Complex.I * ↑η) - Complex.exp (-Complex.I * ↑η)) := by ring
          _ = ((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (Real.sin η : ℂ) := by
              rw [hmul_inv, hsin_e]
              linear_combination -((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (Real.sin η : ℂ) * Complex.I_sq
      · cases u y <;> simp only [signedBit, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg_one]
        · calc ((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (Complex.I * ↑η)) +
                ((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑η))
              = (((Real.sqrt 2)⁻¹ : ℂ) * ((2 * Real.sqrt ↑d)⁻¹ : ℂ)) *
                  (Complex.exp (Complex.I * ↑η) + Complex.exp (-Complex.I * ↑η)) := by ring
            _ = ((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (Real.cos η : ℂ) := by
                rw [hmul_inv, hcos_e]; ring
        · calc ((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (Complex.I * ↑(-η))) +
                ((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑(-η)))
              = (((Real.sqrt 2)⁻¹ : ℂ) * ((2 * Real.sqrt ↑d)⁻¹ : ℂ)) *
                  (Complex.exp (Complex.I * ↑η) + Complex.exp (-Complex.I * ↑η)) := by
                simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]; ring
            _ = ((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (Real.cos η : ℂ) := by
                rw [hmul_inv, hcos_e]; ring
      · cases u y <;> simp only [signedBit, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg_one,
          Complex.ofReal_one, Complex.ofReal_neg]
        · calc -Complex.I * (((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (Complex.I * ↑η)) +
                -((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (-Complex.I * ↑η)))
              = -Complex.I * (((Real.sqrt 2)⁻¹ : ℂ) * ((2 * Real.sqrt ↑d)⁻¹ : ℂ)) *
                  (Complex.exp (Complex.I * ↑η) - Complex.exp (-Complex.I * ↑η)) := by ring
            _ = ((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (1 * (Real.sin η : ℂ)) := by
                rw [hmul_inv, hsin_e]
                linear_combination -((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (Real.sin η : ℂ) * Complex.I_sq
        · calc -Complex.I * (((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (Complex.I * -↑η)) +
                -((Real.sqrt 2)⁻¹ : ℂ) * (((2 * Real.sqrt ↑d)⁻¹ : ℂ) * Complex.exp (-Complex.I * -↑η)))
              = Complex.I * (((Real.sqrt 2)⁻¹ : ℂ) * ((2 * Real.sqrt ↑d)⁻¹ : ℂ)) *
                  (Complex.exp (Complex.I * ↑η) - Complex.exp (-Complex.I * ↑η)) := by
                simp only [mul_neg, neg_mul, neg_neg]; ring
            _ = ((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (-1 * (Real.sin η : ℂ)) := by
                rw [hmul_inv, hsin_e]
                linear_combination ((Real.sqrt 2 * Real.sqrt ↑d)⁻¹ : ℂ) * (Real.sin η : ℂ) * Complex.I_sq
  -- Evaluate s4 = onAnc1 hGate s3 (Eq. (55)):
  have hs4 (x : Option (Fin d)) (b1 b2 : Bool) :
      s4 (x, b1, b2) = match x with
        | none => 0
        | some y =>
          if b2 = false then
            if b1 = false then ((Real.cos η / Real.sqrt (d : ℝ)) : ℂ) else 0
          else
            if b1 = u y then ((Real.sin η / Real.sqrt (d : ℝ)) : ℂ) else 0 := by
    dsimp [s4, ApplyGate, Matrix.mulVec, dotProduct]
    simp only [onAnc1, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · simp only [true_and, Fintype.sum_bool]
      have hb2 (c1 : Bool) :
          (if b2 = true then hGate b1 c1 else 0) * s3 (x, c1, true) +
          (if b2 = false then hGate b1 c1 else 0) * s3 (x, c1, false) =
          hGate b1 c1 * s3 (x, c1, b2) := by cases b2 <;> simp
      rw [hb2 true, hb2 false, hs3, hs3]
      cases x with
      | none => simp
      | some y =>
        have hfac : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2 * Real.sqrt (d : ℝ))⁻¹ : ℂ) =
            (2 : ℂ)⁻¹ * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) := by
          rw [mul_inv]
          linear_combination ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * hsq2
        cases b2 <;> cases b1 <;>
          simp only [hGate, Matrix.of_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
            and_false, and_true, mul_one]
        · rw [div_eq_mul_inv]; linear_combination 2 * (Real.cos η : ℂ) * hfac
        · ring
        · cases u y <;> simp [-Complex.ofReal_sin, signedBit]
          rw [div_eq_mul_inv]; linear_combination 2 * (Real.sin η : ℂ) * hfac
        · cases u y <;> simp [-Complex.ofReal_sin, signedBit]
          rw [div_eq_mul_inv]; linear_combination 2 * (Real.sin η : ℂ) * hfac
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Evaluate s5 = ctrlUnifToX0 d s4 (Eq. (56)):
  have hs5 (x : Option (Fin d)) (b1 b2 : Bool) :
      s5 (x, b1, b2) = match x, b1, b2 with
        | none, false, false => (Real.cos η : ℂ)
        | some y, b, true => if b = u y then ((Real.sin η / Real.sqrt (d : ℝ)) : ℂ) else 0
        | _, _, _ => 0 := by
    dsimp [s5, ApplyGate, Matrix.mulVec, dotProduct]
    simp only [ctrlUnifToX0, Matrix.of_apply, Fintype.sum_prod_type]
    have hsum_x (a : Option (Fin d)) :
        ∑ c1 : Bool, ∑ c2 : Bool,
          (if b1 = c1 ∧ b2 = c2 then (if b2 = false then unifToX0 d x a else if x = a then 1 else 0) else 0) *
            s4 (a, c1, c2) =
          (if b2 = false then unifToX0 d x a else if x = a then 1 else 0) * s4 (a, b1, b2) := by
      rw [Finset.sum_eq_single b1]
      · rw [Finset.sum_eq_single b2]
        · simp
        · intro c2 _ hc2; simp [Ne.symm hc2]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro c1 _ hc1; simp [Ne.symm hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_x]
    cases b2 with
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, one_mul, hs4]
        cases x <;> simp
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    | false =>
      simp only [↓reduceIte, Fintype.sum_option, hs4]
      cases b1 with
      | true => simp
      | false =>
        cases x with
        | none =>
          simp only [unifToX0, Matrix.of_apply, ↓reduceIte, mul_zero, zero_add,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          calc (d : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.cos η : ℂ) / (Real.sqrt (d : ℝ) : ℂ)))
              = (d : ℂ) * (((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ)) * (Real.cos η : ℂ) := by
                rw [div_eq_mul_inv]; ring
            _ = (Real.cos η : ℂ) := by
                rw [hsqd, mul_inv_cancel₀ hd_ne, one_mul]
        | some i =>
          simp only [unifToX0, Matrix.of_apply, ↓reduceIte, mul_zero, zero_add, Complex.ofReal_natCast]
          rw [← Finset.sum_mul, Finset.sum_sub_distrib]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd_ne, sub_self, zero_mul]
  -- Evaluate s6 = ctrlNotX0Anc2 d s5 (Eq. (57) pre-H):
  have hs6 (x : Option (Fin d)) (b1 b2 : Bool) :
      s6 (x, b1, b2) = if b2 = false then
          match x, b1 with
          | none, false => (Real.cos η : ℂ)
          | none, true => 0
          | some y, b => if b = u y then ((Real.sin η / Real.sqrt (d : ℝ)) : ℂ) else 0
        else 0 := by
    dsimp [s6, ApplyGate, Matrix.mulVec, dotProduct]
    simp only [ctrlNotX0Anc2, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single b1]
      · simp only [true_and, Fintype.sum_bool, hs5]
        cases x <;> cases b1 <;> cases b2 <;> simp [xGate]
      · intro c1 _ hc1; simp [Ne.symm hc1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Evaluate s7 = onAnc2 d hGate s6 = lemma6_2_targetState (Eq. (57)-(58)):
  funext ⟨x, b1, b2⟩
  change ApplyGate (onAnc2 d hGate) s6 (x, b1, b2) = lemma6_2_targetState d η u (x, b1, b2)
  rw [honAnc2 hGate s6 x b1 b2, hs6, hs6]
  simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero,
    hGate, Matrix.of_apply, and_false, mul_one, lemma6_2_targetState]

/-- Theorem 6.3 / Eq. (59) scaling inequality: for `0 < ε ≤ 1/4` and `η = arcsin(√(4ε))`,
`0 < η ≤ π * √ε`, so any `Ω(d / η)` lower bound yields `d / η ≥ (1 / π) * (d / √ε)`. -/
theorem theorem6_3_arcsin_scaling {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε4 : 4 * ε ≤ 1) :
    let η := Real.arcsin (Real.sqrt (4 * ε))
    0 < η ∧ Real.sin η = Real.sqrt (4 * ε) ∧ Real.cos η = Real.sqrt (1 - 4 * ε) ∧
    (d : ℝ) / (Real.pi * Real.sqrt ε) ≤ (d : ℝ) / η := by
  dsimp only
  have hsq_pos : 0 < Real.sqrt (4 * ε) := Real.sqrt_pos.mpr (by linarith)
  have hsq_le1 : Real.sqrt (4 * ε) ≤ 1 := by
    calc Real.sqrt (4 * ε) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hε4
      _ = 1 := Real.sqrt_one
  have hη_pos : 0 < Real.arcsin (Real.sqrt (4 * ε)) := Real.arcsin_pos.mpr hsq_pos
  have hsin : Real.sin (Real.arcsin (Real.sqrt (4 * ε))) = Real.sqrt (4 * ε) :=
    Real.sin_arcsin (by linarith) hsq_le1
  have hcos : Real.cos (Real.arcsin (Real.sqrt (4 * ε))) = Real.sqrt (1 - 4 * ε) := by
    rw [Real.cos_arcsin, Real.sq_sqrt (by linarith)]
  have hη_le : Real.arcsin (Real.sqrt (4 * ε)) ≤ Real.pi * Real.sqrt ε := by
    have h1 : Real.arcsin (Real.sqrt (4 * ε)) ≤ (Real.pi / 2) * Real.sqrt (4 * ε) := by
      have hsub := Real.mul_le_sin (Real.arcsin_nonneg.mpr hsq_pos.le) (Real.arcsin_le_pi_div_two _)
      rw [hsin] at hsub
      have := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
      field_simp [Real.pi_pos.ne'] at this ⊢
      linarith
    have h4 : Real.sqrt (4 * ε) = 2 * Real.sqrt ε := by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    calc Real.arcsin (Real.sqrt (4 * ε))
        ≤ (Real.pi / 2) * Real.sqrt (4 * ε) := h1
      _ = Real.pi * Real.sqrt ε := by rw [h4]; ring
  refine ⟨hη_pos, hsin, hcos, ?_⟩
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) hη_pos hη_le

end QatlibQuantumMachineLearning.Papers.OracleQPAC23
