/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Audit of HOM-based quantum kernel evaluation: beam-splitter probabilities, fidelity distance and
the MMD classifier

Formalization and theoretical audit of *Quantum Kernel Evaluation via Hong-Ou-Mandel Interference*
(`arXiv:2212.12083v2`). A feature vector is encoded into orthonormal temporal modes of a single
photon (Eq. (9), weights `α_n` with `Σ |α_n|² = 1`); two encoded photons interfere on a balanced
beam splitter and the coincidence and bunching probabilities are read out.

The two-photon sector of the bosonic Fock space over the one-photon space `Fin 2 × N` (two
output ports, `N` internal modes) is the symmetric square. In first quantization a two-photon
wavefunction is a function `W : Mode N → Mode N → ℂ` with the Dirac inner product
`ip2 W V = Σ conj (W ξ₁ ξ₂) * V ξ₁ ξ₂`, the balanced beam splitter acts by the Hadamard matrix on
the ports of both photons, and the detectors resolve the port sectors.

- **Kernel through orthonormal modes (`c001`, Eqs. (9), (12)–(14), (16); `c008`, Eqs. (3)–(5))**:
  for an orthonormal family `{u_n}` the overlap `⟨Σ β_n u_n | Σ α_n u_n⟩` is `Σ conj (β_n) α_n`,
  so the kernel of Eq. (16) is `|Σ α_n(x')* α_n(x)|²`, and every Gram matrix of overlaps is
  positive semidefinite in the sense of Eq. (3).
- **Bunching and coincidence (`c002`, Eq. (15); `c003`, Eq. (17); `c004`, Eq. (19))**: on a
  balanced beam splitter the probability that both photons leave together is `(1 + |⟨u|v⟩|²)/2` and
  the coincidence probability is `(1 − |⟨u|v⟩|²)/2` (errata `e001`, `e002`); the two coincide with
  `|⟨u|v⟩|²` and `1 − |⟨u|v⟩|²` only for identical photons, and Eq. (17) is the raw coincidence
  probability rescaled by the distinguishable-photon rate `1/2`.
- **MMD and the classifier (`c005`, Eqs. (20)–(24); `c006`, Eqs. (25)–(26); `c007`, Eq. (27))**:
  the squared norm `‖μ_P − μ_Q‖² = 2 − 2 Re⟨μ_P|μ_Q⟩` equals `2(1 − |⟨μ_P|μ_Q⟩|²)` only when
  `Re⟨μ_P|μ_Q⟩ = |⟨μ_P|μ_Q⟩|²` (erratum `e003`); the fidelity distance `1 − |⟨u|v⟩|²` is half the
  squared Hilbert–Schmidt distance of the rank-one projectors; Eq. (25) is minus Eq. (26)
  (erratum `e004`); the single-comparison threshold of Eq. (27) is the boundary value of
  `1 − |⟨x|μ_Q⟩|²`, not of `|⟨x|μ_Q⟩|²` (erratum `e005`).
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators ComplexConjugate

open Finset

namespace QatlibQuantumMachineLearning.Papers.HOMQKern22

/-! ## Section 1: modes, ports, product wavefunctions and the balanced beam splitter -/

section Modes

variable {N : Type*}

/-- A photon mode: an output port of the beam splitter together with an internal (temporal) mode. -/
abbrev Mode (N : Type*) := Fin 2 × N

/-- The internal wavefunction `u` carried in port `p`. -/
def atPort (p : Fin 2) (u : N → ℂ) : Mode N → ℂ := fun ξ => if ξ.1 = p then u ξ.2 else 0

/-- The two-photon wavefunction `f ⊗ g` (one photon in `f`, the other in `g`). -/
def tp (f g : Mode N → ℂ) : Mode N → Mode N → ℂ := fun ξ1 ξ2 => f ξ1 * g ξ2

theorem tp_add_left (f g h : Mode N → ℂ) : tp (f + g) h = tp f h + tp g h := by
  funext ξ1 ξ2
  simp only [tp, Pi.add_apply, add_mul]

theorem tp_add_right (f g h : Mode N → ℂ) : tp f (g + h) = tp f g + tp f h := by
  funext ξ1 ξ2
  simp only [tp, Pi.add_apply, mul_add]

theorem tp_sub_left (f g h : Mode N → ℂ) : tp (f - g) h = tp f h - tp g h := by
  funext ξ1 ξ2
  simp only [tp, Pi.sub_apply, sub_mul]

theorem tp_sub_right (f g h : Mode N → ℂ) : tp f (g - h) = tp f g - tp f h := by
  funext ξ1 ξ2
  simp only [tp, Pi.sub_apply, mul_sub]

/-- The Hadamard sign `H[q, p]`: `+1` unless both indices are `1`. -/
def hsign (q p : Fin 2) : ℂ := if q = 0 ∨ p = 0 then 1 else -1

theorem hsign_zero_left (q : Fin 2) : hsign q 0 = 1 := by simp [hsign]

theorem hsign_one_left (q : Fin 2) : hsign q 1 = if q = 0 then 1 else -1 := by simp [hsign]

/-- The balanced beam splitter on one photon in unnormalized Hadamard form `√2 · B`: a photon in
port 0 leaves symmetrically, a photon in port 1 acquires a minus sign in port 1. -/
def hbs (f : Mode N → ℂ) : Mode N → ℂ :=
  fun ξ => f (0, ξ.2) + (if ξ.1 = 0 then (1 : ℂ) else -1) * f (1, ξ.2)

theorem hbs_atPort_zero (u : N → ℂ) : hbs (atPort 0 u) = atPort 0 u + atPort 1 u := by
  funext ⟨q, i⟩
  fin_cases q <;> simp [hbs, atPort]

theorem hbs_atPort_one (v : N → ℂ) : hbs (atPort 1 v) = atPort 0 v - atPort 1 v := by
  funext ⟨q, i⟩
  fin_cases q <;> simp [hbs, atPort]

theorem sum_hsign (f : Mode N → ℂ) (q : Fin 2) (i : N) :
    (∑ p : Fin 2, hsign q p * f (p, i)) = hbs f (q, i) := by
  simp only [hbs, Fin.sum_univ_two, hsign_zero_left, hsign_one_left, one_mul]

/-- The balanced beam splitter on both photons, `B ⊗ B` with `B` the normalized Hadamard: the
factor `1/2` restores the two factors `1/√2`. -/
noncomputable def bsTwo (W : Mode N → Mode N → ℂ) : Mode N → Mode N → ℂ :=
  fun ξ1 ξ2 =>
    ((1 / 2 : ℝ) : ℂ) * ∑ p1 : Fin 2, ∑ p2 : Fin 2,
      hsign ξ1.1 p1 * hsign ξ2.1 p2 * W (p1, ξ1.2) (p2, ξ2.2)

theorem bsTwo_tp (f g : Mode N → ℂ) : bsTwo (tp f g) = ((1 / 2 : ℝ) : ℂ) • tp (hbs f) (hbs g) := by
  funext ⟨q1, i1⟩ ⟨q2, i2⟩
  show ((1 / 2 : ℝ) : ℂ) *
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, hsign q1 p1 * hsign q2 p2 * (f (p1, i1) * g (p2, i2))) =
    ((1 / 2 : ℝ) : ℂ) * (hbs f (q1, i1) * hbs g (q2, i2))
  rw [show (∑ p1 : Fin 2, ∑ p2 : Fin 2, hsign q1 p1 * hsign q2 p2 * (f (p1, i1) * g (p2, i2)))
        = ∑ p1 : Fin 2, ∑ p2 : Fin 2, (hsign q1 p1 * f (p1, i1)) * (hsign q2 p2 * g (p2, i2)) from
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring,
    ← Finset.sum_mul_sum]
  simp only [sum_hsign]

theorem bsTwo_add (W V : Mode N → Mode N → ℂ) : bsTwo (W + V) = bsTwo W + bsTwo V := by
  funext ⟨q1, i1⟩ ⟨q2, i2⟩
  show ((1 / 2 : ℝ) : ℂ) *
      (∑ p1 : Fin 2, ∑ p2 : Fin 2,
        hsign q1 p1 * hsign q2 p2 * (W (p1, i1) (p2, i2) + V (p1, i1) (p2, i2))) =
    ((1 / 2 : ℝ) : ℂ) *
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, hsign q1 p1 * hsign q2 p2 * W (p1, i1) (p2, i2)) +
    ((1 / 2 : ℝ) : ℂ) *
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, hsign q1 p1 * hsign q2 p2 * V (p1, i1) (p2, i2))
  simp only [mul_add, Finset.sum_add_distrib]

theorem bsTwo_smul (c : ℂ) (W : Mode N → Mode N → ℂ) : bsTwo (c • W) = c • bsTwo W := by
  funext ⟨q1, i1⟩ ⟨q2, i2⟩
  show ((1 / 2 : ℝ) : ℂ) *
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, hsign q1 p1 * hsign q2 p2 * (c * W (p1, i1) (p2, i2))) =
    c * (((1 / 2 : ℝ) : ℂ) *
      (∑ p1 : Fin 2, ∑ p2 : Fin 2, hsign q1 p1 * hsign q2 p2 * W (p1, i1) (p2, i2)))
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The input `|1_u⟩|1_v⟩` of Eq. (18): one photon in port 0 with internal wavefunction `u` and one
in port 1 with `v`, symmetrized in first quantization. -/
noncomputable def homInput (u v : N → ℂ) : Mode N → Mode N → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (tp (atPort 0 u) (atPort 1 v) + tp (atPort 1 v) (atPort 0 u))

/-- The unnormalized eight-term output of Eq. (19): the Hadamard image of both photons. -/
def homRaw (u v : N → ℂ) : Mode N → Mode N → ℂ :=
  tp (atPort 0 u + atPort 1 u) (atPort 0 v - atPort 1 v) +
    tp (atPort 0 v - atPort 1 v) (atPort 0 u + atPort 1 u)

/-- The output `B ⊗ B |1_u⟩|1_v⟩` of the balanced beam splitter (Eq. (19)). -/
noncomputable def homOutput (u v : N → ℂ) : Mode N → Mode N → ℂ := bsTwo (homInput u v)

theorem sqrt_eight : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h : (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [h, Real.sqrt_sq (by positivity)]

theorem one_div_sqrt_mul_self (s : ℝ) (hs : 0 < s) :
    (1 / Real.sqrt s) * (1 / Real.sqrt s) = 1 / s := by
  rw [one_div_mul_one_div, Real.mul_self_sqrt hs.le]

/-- Eq. (19): the balanced beam splitter maps the input to the eight-term Hadamard image. -/
theorem bsTwo_homInput (u v : N → ℂ) :
    bsTwo (homInput u v) = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) • homRaw u v := by
  have hc : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Complex.ofReal_inj, one_div_mul_one_div]
    congr 1
    ring
  have key : ∀ X Y : ℂ, ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * X + ((1 / 2 : ℝ) : ℂ) * Y)
      = ((1 / (2 * Real.sqrt 2) : ℝ) : ℂ) * (X + Y) := by
    intro X Y
    linear_combination (X + Y) * hc
  funext ⟨q1, i1⟩ ⟨q2, i2⟩
  simp only [homInput, homRaw, bsTwo_add, bsTwo_smul, bsTwo_tp, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul, hbs_atPort_zero, hbs_atPort_one]
  exact key _ _

theorem homOutput_eq (u v : N → ℂ) : homOutput u v = ((1 / Real.sqrt 8 : ℝ) : ℂ) • homRaw u v := by
  rw [homOutput, bsTwo_homInput, sqrt_eight]

/-- The coincidence sector: one photon in each output port. -/
def coinc (W : Mode N → Mode N → ℂ) : Mode N → Mode N → ℂ :=
  fun ξ1 ξ2 => if ξ1.1 ≠ ξ2.1 then W ξ1 ξ2 else 0

/-- The bunching sector for port `p`: both photons leave through port `p`. -/
def bunch (p : Fin 2) (W : Mode N → Mode N → ℂ) : Mode N → Mode N → ℂ :=
  fun ξ1 ξ2 => if ξ1.1 = p ∧ ξ2.1 = p then W ξ1 ξ2 else 0

theorem coinc_add (W V : Mode N → Mode N → ℂ) : coinc (W + V) = coinc W + coinc V := by
  funext ξ1 ξ2
  simp only [coinc, Pi.add_apply]
  by_cases h : ξ1.1 ≠ ξ2.1 <;> simp [h]

theorem coinc_sub (W V : Mode N → Mode N → ℂ) : coinc (W - V) = coinc W - coinc V := by
  funext ξ1 ξ2
  simp only [coinc, Pi.sub_apply]
  by_cases h : ξ1.1 ≠ ξ2.1 <;> simp [h]

theorem coinc_smul (c : ℂ) (W : Mode N → Mode N → ℂ) : coinc (c • W) = c • coinc W := by
  funext ξ1 ξ2
  simp only [coinc, Pi.smul_apply]
  by_cases h : ξ1.1 ≠ ξ2.1 <;> simp [h]

theorem bunch_add (p : Fin 2) (W V : Mode N → Mode N → ℂ) :
    bunch p (W + V) = bunch p W + bunch p V := by
  funext ξ1 ξ2
  simp only [bunch, Pi.add_apply]
  by_cases h : ξ1.1 = p ∧ ξ2.1 = p <;> simp [h]

theorem bunch_sub (p : Fin 2) (W V : Mode N → Mode N → ℂ) :
    bunch p (W - V) = bunch p W - bunch p V := by
  funext ξ1 ξ2
  simp only [bunch, Pi.sub_apply]
  by_cases h : ξ1.1 = p ∧ ξ2.1 = p <;> simp [h]

theorem bunch_smul (p : Fin 2) (c : ℂ) (W : Mode N → Mode N → ℂ) :
    bunch p (c • W) = c • bunch p W := by
  funext ξ1 ξ2
  simp only [bunch, Pi.smul_apply]
  by_cases h : ξ1.1 = p ∧ ξ2.1 = p <;> simp [h]

theorem coinc_tp_self (p : Fin 2) (f g : N → ℂ) : coinc (tp (atPort p f) (atPort p g)) = 0 := by
  funext ξ1 ξ2
  simp only [coinc, tp, atPort, Pi.zero_apply]
  by_cases h1 : ξ1.1 = p
  · by_cases h2 : ξ2.1 = p
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_right (fun he => he (h1.trans h2.symm))]
    · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_self]
  · rw [ite_eq_right h1, zero_mul, ite_self]

theorem coinc_tp_ne (p q : Fin 2) (h : p ≠ q) (f g : N → ℂ) :
    coinc (tp (atPort p f) (atPort q g)) = tp (atPort p f) (atPort q g) := by
  funext ξ1 ξ2
  simp only [coinc, tp, atPort]
  by_cases h1 : ξ1.1 = p
  · by_cases h2 : ξ2.1 = q
    · rw [ite_eq_left h1, ite_eq_left h2,
        ite_eq_left (fun he => h (h1.symm.trans (he.trans h2)))]
    · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, ite_self]
  · rw [ite_eq_right h1, zero_mul, ite_self]

theorem bunch_tp_self (p : Fin 2) (f g : N → ℂ) :
    bunch p (tp (atPort p f) (atPort p g)) = tp (atPort p f) (atPort p g) := by
  funext ξ1 ξ2
  simp only [bunch, tp, atPort]
  by_cases h1 : ξ1.1 = p
  · by_cases h2 : ξ2.1 = p
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right (fun hh => h2 hh.2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun hh => h1 hh.1), ite_eq_right h1, zero_mul]

theorem bunch_tp_left_ne (r p q : Fin 2) (h : r ≠ p) (f g : N → ℂ) :
    bunch r (tp (atPort p f) (atPort q g)) = 0 := by
  funext ξ1 ξ2
  simp only [bunch, tp, atPort, Pi.zero_apply]
  by_cases hr : ξ1.1 = r ∧ ξ2.1 = r
  · rw [ite_eq_left hr, ite_eq_right (fun he => h (hr.1.symm.trans he)), zero_mul]
  · rw [ite_eq_right hr]

theorem bunch_tp_right_ne (r p q : Fin 2) (h : r ≠ q) (f g : N → ℂ) :
    bunch r (tp (atPort p f) (atPort q g)) = 0 := by
  funext ξ1 ξ2
  simp only [bunch, tp, atPort, Pi.zero_apply]
  by_cases hr : ξ1.1 = r ∧ ξ2.1 = r
  · rw [ite_eq_left hr, ite_eq_right (fun he => h (hr.2.symm.trans he)), mul_zero]
  · rw [ite_eq_right hr]

theorem coinc_add_bunch (W : Mode N → Mode N → ℂ) : coinc W + bunch 0 W + bunch 1 W = W := by
  funext ⟨q1, i1⟩ ⟨q2, i2⟩
  fin_cases q1 <;> fin_cases q2 <;> simp [coinc, bunch]

theorem homRaw_expand (u v : N → ℂ) :
    homRaw u v = tp (atPort 0 u) (atPort 0 v) - tp (atPort 0 u) (atPort 1 v) + tp (atPort 1 u) (atPort 0 v)
      - tp (atPort 1 u) (atPort 1 v) + tp (atPort 0 v) (atPort 0 u) + tp (atPort 0 v) (atPort 1 u)
      - tp (atPort 1 v) (atPort 0 u) - tp (atPort 1 v) (atPort 1 u) := by
  simp only [homRaw, tp_add_left, tp_add_right, tp_sub_left, tp_sub_right]
  abel

/-- The coincidence part of the output: the antisymmetric difference of two product states, as in
the last two terms of Eq. (19). -/
def coincRaw (u v : N → ℂ) : Mode N → Mode N → ℂ :=
  tp (atPort 1 u) (atPort 0 v) - tp (atPort 0 u) (atPort 1 v) + tp (atPort 0 v) (atPort 1 u)
    - tp (atPort 1 v) (atPort 0 u)

/-- Orthogonal ports. -/
theorem port_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

/-- Orthogonal ports. -/
theorem port_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

theorem coinc_homRaw (u v : N → ℂ) : coinc (homRaw u v) = coincRaw u v := by
  rw [homRaw_expand]
  simp only [coinc_add, coinc_sub, coinc_tp_self, coinc_tp_ne _ _ port_zero_ne_one,
    coinc_tp_ne _ _ port_one_ne_zero, coincRaw]
  abel

theorem bunch_zero_homRaw (u v : N → ℂ) :
    bunch 0 (homRaw u v) = tp (atPort 0 u) (atPort 0 v) + tp (atPort 0 v) (atPort 0 u) := by
  rw [homRaw_expand]
  simp only [bunch_add, bunch_sub, bunch_tp_self, bunch_tp_left_ne _ _ _ port_zero_ne_one,
    bunch_tp_right_ne _ _ _ port_zero_ne_one]
  abel

theorem bunch_one_homRaw (u v : N → ℂ) :
    bunch 1 (homRaw u v) = -(tp (atPort 1 u) (atPort 1 v) + tp (atPort 1 v) (atPort 1 u)) := by
  rw [homRaw_expand]
  simp only [bunch_add, bunch_sub, bunch_tp_self, bunch_tp_left_ne _ _ _ port_one_ne_zero,
    bunch_tp_right_ne _ _ _ port_one_ne_zero]
  abel

theorem homRaw_decomp (u v : N → ℂ) :
    homRaw u v = coincRaw u v + (tp (atPort 0 u) (atPort 0 v) + tp (atPort 0 v) (atPort 0 u))
      - (tp (atPort 1 u) (atPort 1 v) + tp (atPort 1 v) (atPort 1 u)) := by
  simp only [coincRaw]
  rw [homRaw_expand]
  abel

end Modes

/-! ## Section 2: the Dirac inner product on finite mode functions and the kernel of Eq. (16) -/

section Inner

variable {N : Type*} [Fintype N]

/-- The Dirac inner product `⟨f|g⟩ = Σ ξ, conj (f ξ) * g ξ`, linear in the second argument. -/
def ip (f g : N → ℂ) : ℂ := ∑ ξ, conj (f ξ) * g ξ

theorem ip_conj (f g : N → ℂ) : ip g f = conj (ip f g) := by
  simp only [ip, map_sum]
  exact Finset.sum_congr rfl fun ξ _ => by rw [map_mul]; simp [mul_comm]

theorem re_sum_ofReal {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    (∑ i ∈ s, (c i : ℂ)).re = ∑ i ∈ s, c i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Complex.add_re, ih]; simp

theorem ip_self_normSq (f : N → ℂ) : ip f f = ∑ ξ, (Complex.normSq (f ξ) : ℂ) := by
  simp only [ip, ← Complex.normSq_eq_conj_mul_self]

theorem ip_self_re (f : N → ℂ) : (ip f f).re = ∑ ξ, Complex.normSq (f ξ) := by
  rw [ip_self_normSq, re_sum_ofReal]

theorem ip_self_re_nonneg (f : N → ℂ) : 0 ≤ (ip f f).re := by
  rw [ip_self_re]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem ip_add_left (f g h : N → ℂ) : ip (f + g) h = ip f h + ip g h := by
  simp only [ip, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem ip_add_right (f g h : N → ℂ) : ip f (g + h) = ip f g + ip f h := by
  simp only [ip, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip_sub_left (f g h : N → ℂ) : ip (f - g) h = ip f h - ip g h := by
  simp only [ip, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem ip_sub_right (f g h : N → ℂ) : ip f (g - h) = ip f g - ip f h := by
  simp only [ip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem ip_smul_left (c : ℂ) (f g : N → ℂ) : ip (c • f) g = conj c * ip f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]

theorem ip_smul_right (c : ℂ) (f g : N → ℂ) : ip f (c • g) = c * ip f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ξ _ => by ring

theorem ip_smul_smul_real (c : ℝ) (f g : N → ℂ) :
    ip ((c : ℂ) • f) ((c : ℂ) • g) = ((c * c : ℝ) : ℂ) * ip f g := by
  rw [ip_smul_left, ip_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]

theorem ip_sum_left {ι : Type*} [Fintype ι] (f : ι → N → ℂ) (g : N → ℂ) :
    ip (∑ i, f i) g = ∑ i, ip (f i) g := by
  simp only [ip, Finset.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem ip_sum_right {ι : Type*} [Fintype ι] (f : N → ℂ) (g : ι → N → ℂ) :
    ip f (∑ i, g i) = ∑ i, ip f (g i) := by
  simp only [ip, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem ip_add_self (f g : N → ℂ) :
    ip (f + g) (f + g) = ip f f + ip g g + (ip f g + ip g f) := by
  rw [ip_add_left, ip_add_right, ip_add_right]
  ring

theorem ip_sub_self (f g : N → ℂ) :
    ip (f - g) (f - g) = ip f f + ip g g - (ip f g + ip g f) := by
  rw [ip_sub_left, ip_sub_right, ip_sub_right]
  ring

theorem ip_neg_left (f g : N → ℂ) : ip (-f) g = -ip f g := by
  rw [← neg_one_smul ℂ f, ip_smul_left]
  simp

theorem ip_neg_right (f g : N → ℂ) : ip f (-g) = -ip f g := by
  rw [← neg_one_smul ℂ g, ip_smul_right]
  simp

theorem ip_neg_self (f : N → ℂ) : ip (-f) (-f) = ip f f := by
  rw [ip_neg_left, ip_neg_right, neg_neg]

theorem ip_atPort_self (p : Fin 2) (u v : N → ℂ) : ip (atPort p u) (atPort p v) = ip u v := by
  simp only [atPort, ip, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single p]
  · simp
  · intro r _ hr
    simp [hr]
  · intro hc
    exact absurd (Finset.mem_univ p) hc

theorem ip_atPort_ne (p q : Fin 2) (h : p ≠ q) (u v : N → ℂ) : ip (atPort p u) (atPort q v) = 0 := by
  simp only [atPort, ip, Fintype.sum_prod_type]
  rw [Finset.sum_eq_zero]
  intro r _
  by_cases h1 : r = p
  · subst h1
    simp [h]
  · simp [h1]

theorem ip_atPort (p q : Fin 2) (u v : N → ℂ) :
    ip (atPort p u) (atPort q v) = if p = q then ip u v else 0 := by
  by_cases h : p = q
  · subst h
    rw [ip_atPort_self]
    simp
  · rw [ip_atPort_ne p q h]
    simp [h]

/-! ### The kernel of Eq. (16) through orthonormal modes and the Gram matrix of Eq. (3) -/

theorem ip_mode_expansion {n : Type*} [Fintype n] [DecidableEq n] (U : n → N → ℂ)
    (hU : ∀ m k, ip (U m) (U k) = if m = k then 1 else 0) (α β : n → ℂ) :
    ip (∑ k, α k • U k) (∑ k, β k • U k) = ∑ k, conj (α k) * β k := by
  have h : ∀ k : n, ip (α k • U k) (∑ k', β k' • U k') = conj (α k) * β k := by
    intro k
    rw [ip_sum_right]
    have h' : ∀ k' : n, ip (α k • U k) (β k' • U k') =
        conj (α k) * (β k' * (if k = k' then (1 : ℂ) else 0)) := by
      intro k'
      rw [ip_smul_left, ip_smul_right, hU]
    rw [show (∑ k', ip (α k • U k) (β k' • U k'))
        = ∑ k', conj (α k) * (β k' * (if k = k' then (1 : ℂ) else 0)) from
      Finset.sum_congr rfl fun k' _ => h' k']
    rw [show (∑ k', conj (α k) * (β k' * (if k = k' then (1 : ℂ) else 0)))
        = ∑ k', (if k = k' then conj (α k) * β k' else 0) from
      Finset.sum_congr rfl fun k' _ => by split <;> simp]
    simp
  rw [ip_sum_left]
  exact Finset.sum_congr rfl fun k _ => h k

theorem ip_mode_expansion_self {n : Type*} [Fintype n] [DecidableEq n] (U : n → N → ℂ)
    (hU : ∀ m k, ip (U m) (U k) = if m = k then 1 else 0) (α : n → ℂ) :
    ip (∑ k, α k • U k) (∑ k, α k • U k) = ∑ k, (Complex.normSq (α k) : ℂ) := by
  rw [ip_mode_expansion U hU]
  rw [show (∑ k, conj (α k) * α k) = ∑ k, (Complex.normSq (α k) : ℂ) from
    Finset.sum_congr rfl fun k _ => by rw [← Complex.normSq_eq_conj_mul_self]]

theorem gram_quad {n : Type*} [Fintype n] (φ : n → N → ℂ) (c : n → ℂ) :
    ∑ i, ∑ j, conj (c i) * c j * ip (φ i) (φ j) = ip (∑ i, c i • φ i) (∑ j, c j • φ j) := by
  rw [ip_sum_left]
  simp only [ip_sum_right, ip_smul_left, ip_smul_right]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Eq. (3): the Gram matrix of overlaps of quantum feature states is positive semidefinite. -/
theorem gram_posSemidef {n : Type*} [Fintype n] (φ : n → N → ℂ) (c : n → ℂ) :
    0 ≤ (∑ i, ∑ j, conj (c i) * c j * ip (φ i) (φ j)).re := by
  rw [gram_quad, ip_self_re]
  exact Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

end Inner

/-! ## Section 3: the two-photon output of Eq. (19) and its port probabilities -/

section BeamSplitter

variable {N : Type*} [Fintype N]

/-- The (first-quantized) inner product of two-photon wavefunctions. -/
def ip2 (W V : Mode N → Mode N → ℂ) : ℂ := ∑ ξ1, ∑ ξ2, conj (W ξ1 ξ2) * V ξ1 ξ2

theorem ip2_tp (f g f' g' : Mode N → ℂ) : ip2 (tp f g) (tp f' g') = ip f f' * ip g g' := by
  simp only [ip2, tp, ip, map_mul]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ip2_add_left (W V U : Mode N → Mode N → ℂ) : ip2 (W + V) U = ip2 W U + ip2 V U := by
  simp only [ip2, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem ip2_sub_left (W V U : Mode N → Mode N → ℂ) : ip2 (W - V) U = ip2 W U - ip2 V U := by
  simp only [ip2, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem ip2_add_right (W V U : Mode N → Mode N → ℂ) : ip2 U (W + V) = ip2 U W + ip2 U V := by
  simp only [ip2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem ip2_sub_right (W V U : Mode N → Mode N → ℂ) : ip2 U (W - V) = ip2 U W - ip2 U V := by
  simp only [ip2, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem ip2_smul_left (c : ℂ) (W U : Mode N → Mode N → ℂ) : ip2 (c • W) U = conj c * ip2 W U := by
  simp only [ip2, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]

theorem ip2_smul_right (c : ℂ) (W U : Mode N → Mode N → ℂ) : ip2 U (c • W) = c * ip2 U W := by
  simp only [ip2, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem ip2_smul_smul_real (c : ℝ) (W V : Mode N → Mode N → ℂ) :
    ip2 ((c : ℂ) • W) ((c : ℂ) • V) = ((c * c : ℝ) : ℂ) * ip2 W V := by
  rw [ip2_smul_left, ip2_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]

theorem ip2_neg_neg (W : Mode N → Mode N → ℂ) : ip2 (-W) (-W) = ip2 W W := by
  rw [← neg_one_smul ℂ W, ip2_smul_left, ip2_smul_right]
  simp

theorem ip2_self_normSq (W : Mode N → Mode N → ℂ) :
    ip2 W W = ∑ ξ1, ∑ ξ2, (Complex.normSq (W ξ1 ξ2) : ℂ) := by
  simp only [ip2, ← Complex.normSq_eq_conj_mul_self]

theorem cast_sum_real {ι : Type*} [Fintype ι] (c : ι → ℝ) :
    ((∑ i, c i : ℝ) : ℂ) = ∑ i, (c i : ℂ) :=
  map_sum Complex.ofRealHom c Finset.univ

theorem ip2_self_re (W : Mode N → Mode N → ℂ) :
    (ip2 W W).re = ∑ ξ1, ∑ ξ2, Complex.normSq (W ξ1 ξ2) := by
  rw [ip2_self_normSq, show (∑ ξ1, ∑ ξ2, (Complex.normSq (W ξ1 ξ2) : ℂ))
      = ∑ ξ1, ((∑ ξ2, Complex.normSq (W ξ1 ξ2) : ℝ) : ℂ) from
    Finset.sum_congr rfl fun ξ1 _ => (cast_sum_real _).symm, re_sum_ofReal]

theorem ip2_self_re_nonneg (W : Mode N → Mode N → ℂ) : 0 ≤ (ip2 W W).re := by
  rw [ip2_self_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem homInput_norm (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (homInput u v) (homInput u v) = 1 := by
  have hc : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [one_div_sqrt_mul_self 2 (by norm_num)]
  simp only [homInput, ip2_smul_smul_real, ip2_add_left, ip2_add_right, ip2_tp, ip_atPort_self,
    ip_atPort_ne _ _ port_zero_ne_one, ip_atPort_ne _ _ port_one_ne_zero, hu, hv, mul_zero,
    add_zero, zero_add]
  rw [hc]
  norm_num

theorem normSq_ip_helpers (u v : N → ℂ) :
    ip u v * conj (ip u v) = (Complex.normSq (ip u v) : ℂ) ∧
      conj (ip u v) * ip u v = (Complex.normSq (ip u v) : ℂ) := by
  constructor
  · rw [mul_comm, Complex.normSq_eq_conj_mul_self]
  · rw [← Complex.normSq_eq_conj_mul_self]

theorem coincRaw_norm (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (coincRaw u v) (coincRaw u v) = 4 - 4 * (Complex.normSq (ip u v) : ℂ) := by
  obtain ⟨ho, ho'⟩ := normSq_ip_helpers u v
  simp only [coincRaw, ip2_sub_left, ip2_sub_right, ip2_add_left, ip2_add_right, ip2_tp,
    ip_atPort_self, ip_atPort_ne _ _ port_zero_ne_one, ip_atPort_ne _ _ port_one_ne_zero, hu, hv,
    ip_conj u v, ho, ho']
  ring

theorem bunch_norm (p : Fin 2) (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (tp (atPort p u) (atPort p v) + tp (atPort p v) (atPort p u))
      (tp (atPort p u) (atPort p v) + tp (atPort p v) (atPort p u)) =
    2 + 2 * (Complex.normSq (ip u v) : ℂ) := by
  obtain ⟨ho, ho'⟩ := normSq_ip_helpers u v
  simp only [ip2_add_left, ip2_add_right, ip2_tp, ip_atPort_self, hu, hv, ip_conj u v, ho, ho']
  ring

theorem homRaw_norm (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (homRaw u v) (homRaw u v) = 8 := by
  obtain ⟨ho, ho'⟩ := normSq_ip_helpers u v
  rw [homRaw_decomp]
  simp only [ip2_add_left, ip2_sub_left, ip2_add_right, ip2_sub_right, coincRaw, ip2_tp,
    ip_atPort_self, ip_atPort_ne _ _ port_zero_ne_one, ip_atPort_ne _ _ port_one_ne_zero, hu, hv,
    ip_conj u v, ho, ho']
  ring

theorem homOutput_norm (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (homOutput u v) (homOutput u v) = 1 := by
  rw [homOutput_eq, ip2_smul_smul_real, homRaw_norm u v hu hv,
    one_div_sqrt_mul_self 8 (by norm_num)]
  push_cast
  ring

/-- The raw coincidence probability of Eq. (19): one photon in each output port. -/
theorem coincProb (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (coinc (homOutput u v)) (coinc (homOutput u v)) = ((1 - Complex.normSq (ip u v)) / 2 : ℝ) := by
  rw [homOutput_eq, coinc_smul, coinc_homRaw, ip2_smul_smul_real, coincRaw_norm u v hu hv,
    one_div_sqrt_mul_self 8 (by norm_num)]
  push_cast
  ring

/-- The raw bunching probability for port 0: both photons leave together through port 0. -/
theorem bunchProb_zero (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (bunch 0 (homOutput u v)) (bunch 0 (homOutput u v)) =
      ((1 + Complex.normSq (ip u v)) / 4 : ℝ) := by
  rw [homOutput_eq, bunch_smul, bunch_zero_homRaw, ip2_smul_smul_real, bunch_norm 0 u v hu hv,
    one_div_sqrt_mul_self 8 (by norm_num)]
  push_cast
  ring

/-- The raw bunching probability for port 1. -/
theorem bunchProb_one (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip2 (bunch 1 (homOutput u v)) (bunch 1 (homOutput u v)) =
      ((1 + Complex.normSq (ip u v)) / 4 : ℝ) := by
  rw [homOutput_eq, bunch_smul, bunch_one_homRaw, ip2_smul_smul_real, ip2_neg_neg,
    bunch_norm 1 u v hu hv, one_div_sqrt_mul_self 8 (by norm_num)]
  push_cast
  ring

/-- The raw coincidence rate: the probability of one photon in each output port. -/
noncomputable def coincRate (u v : N → ℂ) : ℝ := (ip2 (coinc (homOutput u v)) (coinc (homOutput u v))).re

/-- The raw bunching rate `P(2, 0) + P(0, 2)`: the probability that both photons leave together. -/
noncomputable def bunchRate (u v : N → ℂ) : ℝ :=
  (ip2 (bunch 0 (homOutput u v)) (bunch 0 (homOutput u v))).re +
    (ip2 (bunch 1 (homOutput u v)) (bunch 1 (homOutput u v))).re

theorem coincRate_eq (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    coincRate u v = (1 - Complex.normSq (ip u v)) / 2 := by
  rw [coincRate, coincProb u v hu hv]
  simp

theorem bunchRate_eq (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    bunchRate u v = (1 + Complex.normSq (ip u v)) / 2 := by
  rw [bunchRate, bunchProb_zero u v hu hv, bunchProb_one u v hu hv]
  simp
  ring

theorem homProb_total (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    coincRate u v + bunchRate u v = 1 := by
  rw [coincRate_eq u v hu hv, bunchRate_eq u v hu hv]
  ring

theorem homProb_nonneg (u v : N → ℂ) : 0 ≤ coincRate u v ∧ 0 ≤ bunchRate u v := by
  refine ⟨ip2_self_re_nonneg _, ?_⟩
  have h1 := ip2_self_re_nonneg (bunch 0 (homOutput u v))
  have h2 := ip2_self_re_nonneg (bunch 1 (homOutput u v))
  exact add_nonneg h1 h2

theorem coincRate_le_half (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) : coincRate u v ≤ 1 / 2 := by
  rw [coincRate_eq u v hu hv]
  have := Complex.normSq_nonneg (ip u v)
  linarith

/-- Identical photons: perfect HOM interference, no coincidence count. -/
theorem identical_photons (u : N → ℂ) (hu : ip u u = 1) : coincRate u u = 0 ∧ bunchRate u u = 1 := by
  rw [coincRate_eq u u hu hu, bunchRate_eq u u hu hu, hu, Complex.normSq_one]
  norm_num

/-- Eq. (15) is exact exactly for identical photons. -/
theorem eq15_iff (x : ℝ) : (1 + x) / 2 = x ↔ x = 1 := by
  constructor <;> intro h <;> linarith

/-- Eq. (17) is exact exactly for identical photons. -/
theorem eq17_iff (x : ℝ) : (1 - x) / 2 = 1 - x ↔ x = 1 := by
  constructor <;> intro h <;> linarith

theorem eq15_bunching_iff (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    bunchRate u v = Complex.normSq (ip u v) ↔ Complex.normSq (ip u v) = 1 := by
  rw [bunchRate_eq u v hu hv, eq15_iff]

theorem eq17_coincidence_iff (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    coincRate u v = 1 - Complex.normSq (ip u v) ↔ Complex.normSq (ip u v) = 1 := by
  rw [coincRate_eq u v hu hv, eq17_iff]

/-- The dip of Eq. (17) is the raw coincidence rate rescaled by the distinguishable-photon rate. -/
theorem calibrated_dip (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    2 * coincRate u v = 1 - Complex.normSq (ip u v) := by
  rw [coincRate_eq u v hu hv]
  ring

/-! ### Explicit orthogonal photons -/

/-- The first basis vector of `ℂ²`. -/
def e0 : Fin 2 → ℂ := fun i => if i = 0 then 1 else 0

/-- The second basis vector of `ℂ²`. -/
def e1 : Fin 2 → ℂ := fun i => if i = 1 then 1 else 0

/-- A unit vector of `ℂ²` with overlap `3/5` with `e0`. -/
noncomputable def w35 : Fin 2 → ℂ := fun i => if i = 0 then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ)

theorem e0_zero : e0 0 = 1 := rfl

theorem e0_one : e0 1 = 0 := rfl

theorem e1_zero : e1 0 = 0 := rfl

theorem e1_one : e1 1 = 1 := rfl

theorem w35_zero : w35 0 = ((3 / 5 : ℝ) : ℂ) := rfl

theorem w35_one : w35 1 = ((4 / 5 : ℝ) : ℂ) := rfl

theorem ip_e0_e0 : ip e0 e0 = 1 := by
  rw [ip, Fin.sum_univ_two, e0_zero, e0_one]
  norm_num

theorem ip_e0_e1 : ip e0 e1 = 0 := by
  rw [ip, Fin.sum_univ_two, e0_zero, e0_one, e1_zero, e1_one]
  norm_num

theorem ip_e1_e1 : ip e1 e1 = 1 := by
  rw [ip, Fin.sum_univ_two, e1_zero, e1_one]
  norm_num

theorem ip_w35_w35 : ip w35 w35 = 1 := by
  simp only [ip, Fin.sum_univ_two, w35_zero, w35_one, Complex.conj_ofReal]
  norm_num

theorem ip_e0_w35 : ip e0 w35 = ((3 / 5 : ℝ) : ℂ) := by
  rw [ip, Fin.sum_univ_two, e0_zero, e0_one, w35_zero, w35_one]
  norm_num

theorem ip_w35_e0 : ip w35 e0 = ((3 / 5 : ℝ) : ℂ) := by
  rw [ip_conj e0 w35, ip_e0_w35, Complex.conj_ofReal]

theorem normSq_e0_w35 : Complex.normSq (ip e0 w35) = 9 / 25 := by
  rw [ip_e0_w35, Complex.normSq_ofReal]
  norm_num

/-- Erratum `e001`: for orthogonal photons half of the events are bunching events, whereas Eq. (15)
predicts none. -/
theorem eq15_orthogonal : bunchRate e0 e1 = 1 / 2 := by
  rw [bunchRate_eq e0 e1 ip_e0_e0 ip_e1_e1, ip_e0_e1]
  simp [Complex.normSq_apply]

/-- Erratum `e002`: for orthogonal photons half of the events are coincidence events, whereas
Eq. (17) predicts all of them. -/
theorem eq17_orthogonal : coincRate e0 e1 = 1 / 2 := by
  rw [coincRate_eq e0 e1 ip_e0_e0 ip_e1_e1, ip_e0_e1]
  simp [Complex.normSq_apply]

end BeamSplitter

/-! ## Section 4: the MMD of Eq. (22)–(24) against the fidelity distance -/

section MMD

variable {N : Type*} [Fintype N]

theorem conj_add_real (z : ℂ) : z + conj z = ((2 * z.re : ℝ) : ℂ) := by
  simp only [Complex.add_conj]

/-- The squared norm `‖u − v‖²` of Eq. (23) for unit vectors: `2 − 2 Re⟨u|v⟩`. -/
theorem mmd_sq_unit (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip (u - v) (u - v) = ((2 - 2 * (ip u v).re : ℝ) : ℂ) := by
  rw [ip_sub_self, ip_conj u v, hu, hv, conj_add_real]
  push_cast
  ring

theorem ip_add_self_unit (p q : N → ℂ) (hp : ip p p = 1) (hq : ip q q = 1) :
    ip (p + q) (p + q) = ((2 + 2 * (ip p q).re : ℝ) : ℂ) := by
  rw [ip_add_self, ip_conj p q, hp, hq, conj_add_real]
  push_cast
  ring

/-- Eq. (24) identifies the MMD with `2 (1 − |⟨μ_P|μ_Q⟩|²)`; this holds exactly when
`Re⟨u|v⟩ = |⟨u|v⟩|²`. -/
theorem mmd_eq_two_fidelity_iff (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    ip (u - v) (u - v) = 2 * (1 - (Complex.normSq (ip u v) : ℂ)) ↔
      (ip u v).re = Complex.normSq (ip u v) := by
  have h2 : (2 * (1 - (Complex.normSq (ip u v) : ℂ))) =
      ((2 * (1 - Complex.normSq (ip u v)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [mmd_sq_unit u v hu hv, h2, Complex.ofReal_inj]
  constructor <;> intro h <;> linarith

/-- Erratum `e003`: for means of opposite phase `μ_Q = −μ_P` the MMD is `4`. -/
theorem mmd_opposite_phase_value (u : N → ℂ) (hu : ip u u = 1) : ip (u - -u) (u - -u) = 4 := by
  rw [ip_sub_self, ip_neg_self, ip_neg_right, ip_neg_left, hu]
  norm_num

/-- Erratum `e003`: for means of opposite phase `μ_Q = −μ_P` the MMD is `4` while Eq. (24) gives
`0`. -/
theorem mmd_opposite_phase (u : N → ℂ) (hu : ip u u = 1) :
    ip (u - -u) (u - -u) ≠ 2 * (1 - (Complex.normSq (ip u (-u)) : ℂ)) := by
  rw [mmd_opposite_phase_value u hu, ip_neg_right, hu]
  norm_num [Complex.normSq_apply]

/-- Erratum `e003`: for real overlap `3/5` the MMD is `4/5`. -/
theorem mmd_partial_overlap_value : ip (e0 - w35) (e0 - w35) = ((4 / 5 : ℝ) : ℂ) := by
  rw [ip_sub_self, ip_e0_e0, ip_w35_w35, ip_e0_w35, ip_conj e0 w35, ip_e0_w35, Complex.conj_ofReal]
  norm_num

/-- Erratum `e003`: for real overlap `3/5` the MMD is `4/5` while Eq. (24) gives `32/25`. -/
theorem mmd_partial_overlap :
    ip (e0 - w35) (e0 - w35) ≠ 2 * (1 - (Complex.normSq (ip e0 w35) : ℂ)) := by
  rw [mmd_partial_overlap_value, normSq_e0_w35]
  norm_num

theorem mmd_orthogonal (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) (h : ip u v = 0) :
    ip (u - v) (u - v) = 2 := by
  rw [mmd_sq_unit u v hu hv, h]
  norm_num

/-- The rank-one projector `|u⟩⟨u|` of a wavefunction. -/
def proj (u : N → ℂ) : N → N → ℂ := fun i j => u i * conj (u j)

/-- The Hilbert–Schmidt (Frobenius) inner product. -/
def frob (A B : N → N → ℂ) : ℂ := ∑ i, ∑ j, conj (A i j) * B i j

theorem conj_ip (f g : N → ℂ) : conj (ip f g) = ∑ j, f j * conj (g j) := by
  rw [← ip_conj f g]
  simp only [ip]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem frob_proj_proj (u v : N → ℂ) : frob (proj u) (proj v) = ip u v * conj (ip u v) := by
  have term : ∀ i j : N,
      conj (proj u i j) * proj v i j = (conj (u i) * v i) * (u j * conj (v j)) := by
    intro i j
    show conj (u i * conj (u j)) * (v i * conj (v j)) = (conj (u i) * v i) * (u j * conj (v j))
    rw [map_mul, Complex.conj_conj]
    ring
  show (∑ i, ∑ j, conj (proj u i j) * proj v i j) = ip u v * conj (ip u v)
  rw [show (∑ i, ∑ j, conj (proj u i j) * proj v i j)
      = ∑ i, ∑ j, (conj (u i) * v i) * (u j * conj (v j)) from
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => term i j]
  have h : ip u v * conj (ip u v) = ∑ i, ∑ j, (conj (u i) * v i) * (u j * conj (v j)) := by
    rw [conj_ip, show ip u v = ∑ i, conj (u i) * v i from rfl, Finset.sum_mul_sum]
  exact h.symm

theorem frob_sub_self (A B : N → N → ℂ) :
    frob (A - B) (A - B) = frob A A - frob A B - frob B A + frob B B := by
  simp only [frob, Pi.sub_apply, map_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]
  abel

/-- The projector-distance identity: the fidelity distance `1 − |⟨u|v⟩|²` of Eq. (24) is half the
squared Hilbert–Schmidt distance of the rank-one projectors, not half the squared vector distance. -/
theorem projector_distance (u v : N → ℂ) (hu : ip u u = 1) (hv : ip v v = 1) :
    frob (proj u - proj v) (proj u - proj v) =
      2 * (1 - (Complex.normSq (ip u v) : ℂ)) := by
  obtain ⟨ho, ho'⟩ := normSq_ip_helpers u v
  rw [frob_sub_self]
  simp only [frob_proj_proj, hu, hv, map_one, one_mul, ip_conj u v, Complex.conj_conj, ho, ho']
  ring

end MMD

/-! ## Section 5: the classifier of Eqs. (25)–(27) -/

section Classifier

variable {N : Type*} [Fintype N]

/-- Eq. (25) is minus Eq. (26): under the identifications `MMD(x, Q) = 2 (1 − f_Q)` and
`MMD(x, P) = 2 (1 − f_P)` the half difference of the two scores is `f_P − f_Q`. -/
theorem eq25_eq_neg_eq26 (fP fQ : ℝ) : (1 / 2) * (2 * (1 - fQ) - 2 * (1 - fP)) = fP - fQ := by
  ring

/-- Erratum `e004`: by Eq. (25) with its stated sign rule (positive means class `Q`) the class-`P`
mean itself is classified as `Q`. -/
theorem eq25_mean_P (c : ℝ) (hc : c < 1) : 0 < (1 / 2) * (2 * (1 - c) - 2 * (1 - 1)) := by
  linarith

/-- Eq. (26) at the mean `μ_P`: negative, i.e. class `P`. -/
theorem eq26_mean_P (c : ℝ) (hc : c < 1) : c - 1 < 0 := by linarith

/-- The boundary condition behind Eq. (27), `MMD(x, Q) = MMD(P, Q) / 2`, gives the threshold
`(1 + c) / 2` on `f_Q`, not `(1 − c) / 2`. -/
theorem half_mmd_threshold (fQ c : ℝ) : 2 * (1 - fQ) = (1 / 2) * (2 * (1 - c)) ↔ fQ = (1 + c) / 2 := by
  constructor <;> intro h <;> linarith

/-- The bisector of two unit means: the unit vector in the direction `μ_P + μ_Q`. -/
noncomputable def bisector (p q : N → ℂ) : N → ℂ := ((1 / Real.sqrt (2 + 2 * (ip p q).re) : ℝ) : ℂ) • (p + q)

theorem bisector_norm (p q : N → ℂ) (hp : ip p p = 1) (hq : ip q q = 1)
    (h : 0 < 2 + 2 * (ip p q).re) : ip (bisector p q) (bisector p q) = 1 := by
  have h1 : (1 / Real.sqrt (2 + 2 * (ip p q).re)) * (1 / Real.sqrt (2 + 2 * (ip p q).re)) =
      1 / (2 + 2 * (ip p q).re) := one_div_sqrt_mul_self _ h
  have h2 : (1 / (2 + 2 * (ip p q).re)) * (2 + 2 * (ip p q).re) = 1 := one_div_mul_cancel (ne_of_gt h)
  rw [bisector, ip_smul_smul_real, ip_add_self_unit p q hp hq, ← Complex.ofReal_mul, h1, h2,
    Complex.ofReal_one]

theorem bisector_ip (p q : N → ℂ) (hp : ip p p = 1) (hq : ip q q = 1) :
    ip (bisector p q) q = ((1 / Real.sqrt (2 + 2 * (ip p q).re) : ℝ) : ℂ) * (ip p q + 1) ∧
      ip (bisector p q) p = ((1 / Real.sqrt (2 + 2 * (ip p q).re) : ℝ) : ℂ) * (1 + conj (ip p q)) := by
  constructor
  · rw [bisector, ip_smul_left, ip_add_left, hq, Complex.conj_ofReal]
  · rw [bisector, ip_smul_left, ip_add_left, ip_conj p q, hp, Complex.conj_ofReal]

theorem normSq_add_one (z : ℂ) : Complex.normSq (z + 1) = 1 + 2 * z.re + Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

theorem normSq_one_add (z : ℂ) : Complex.normSq (1 + z) = 1 + 2 * z.re + Complex.normSq z := by
  rw [add_comm (1 : ℂ) z, normSq_add_one]

theorem bisector_fidelity (p q : N → ℂ) (hp : ip p p = 1) (hq : ip q q = 1)
    (h : 0 < 2 + 2 * (ip p q).re) :
    Complex.normSq (ip (bisector p q) p) = Complex.normSq (ip (bisector p q) q) ∧
      Complex.normSq (ip (bisector p q) q) =
        (1 + 2 * (ip p q).re + Complex.normSq (ip p q)) / (2 + 2 * (ip p q).re) := by
  obtain ⟨h1, h2⟩ := bisector_ip p q hp hq
  have key : ∀ z : ℂ, Complex.normSq (((1 / Real.sqrt (2 + 2 * (ip p q).re) : ℝ) : ℂ) * z) =
      (1 / (2 + 2 * (ip p q).re)) * Complex.normSq z := by
    intro z
    rw [Complex.normSq_mul, Complex.normSq_ofReal, one_div_sqrt_mul_self _ h]
  constructor
  · rw [h2, h1, key, key, normSq_one_add, Complex.conj_re, Complex.normSq_conj,
      normSq_add_one]
  · rw [h1, key, normSq_add_one, one_div_mul_eq_div]

/-- Eq. (26) vanishes at the bisector of the two means: it is a boundary point of the classifier. -/
theorem eq26_bisector (p q : N → ℂ) (hp : ip p p = 1) (hq : ip q q = 1)
    (h : 0 < 2 + 2 * (ip p q).re) :
    Complex.normSq (ip (bisector p q) q) - Complex.normSq (ip (bisector p q) p) = 0 := by
  rw [(bisector_fidelity p q hp hq h).1]
  ring

/-- Erratum `e005`: for nonnegative overlap the single-comparison rule of Eq. (27) assigns the
bisector (a boundary point of Eq. (26)) to class `Q`. -/
theorem eq27_bisector (p q : N → ℂ) (hp : ip p p = 1) (hq : ip q q = 1)
    (h : 0 < 2 + 2 * (ip p q).re) (hr : 0 ≤ (ip p q).re) :
    (1 - Complex.normSq (ip p q)) / 2 ≤ Complex.normSq (ip (bisector p q) q) := by
  rw [(bisector_fidelity p q hp hq h).2]
  have hc : 0 ≤ Complex.normSq (ip p q) := Complex.normSq_nonneg _
  have hrc : 0 ≤ (ip p q).re * Complex.normSq (ip p q) := mul_nonneg hr hc
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) h]
  nlinarith

/-- Eq. (27) agrees with the boundary of Eq. (26) exactly for orthogonal means. -/
theorem eq27_bisector_eq_iff (p q : N → ℂ) (hp : ip p p = 1) (hq : ip q q = 1)
    (h : 0 < 2 + 2 * (ip p q).re) (hr : 0 ≤ (ip p q).re) :
    (1 - Complex.normSq (ip p q)) / 2 = Complex.normSq (ip (bisector p q) q) ↔
      (ip p q).re = 0 ∧ Complex.normSq (ip p q) = 0 := by
  rw [(bisector_fidelity p q hp hq h).2]
  have hc : 0 ≤ Complex.normSq (ip p q) := Complex.normSq_nonneg _
  have hrc : 0 ≤ (ip p q).re * Complex.normSq (ip p q) := mul_nonneg hr hc
  rw [div_eq_div_iff (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt h)]
  constructor
  · intro heq
    have h4 : 4 * Complex.normSq (ip p q) + 2 * (ip p q).re +
        2 * ((ip p q).re * Complex.normSq (ip p q)) = 0 := by nlinarith
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- The corrected single-comparison rule: under the paper's identifications the boundary of Eq. (26)
on the segment where `f_P + f_Q` is fixed is at `f_Q = (1 + c) / 2`. -/
theorem eq27_correct_threshold (_fP fQ c : ℝ) (h : 2 * (1 - fQ) = (1 / 2) * (2 * (1 - c))) :
    fQ = (1 + c) / 2 := (half_mmd_threshold fQ c).1 h

end Classifier

end QatlibQuantumMachineLearning.Papers.HOMQKern22
