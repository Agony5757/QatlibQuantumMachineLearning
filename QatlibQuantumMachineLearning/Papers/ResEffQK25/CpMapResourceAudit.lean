/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic

/-!
# Resource audit of the CPMap feature map: feature capacity, pair sweeps and CNOT counts

Formalization and theoretical audit of *A Resource Efficient Quantum Kernel*
(`arXiv:2507.03689v4`). The CPMap encodes a batch of features on every active qubit of a register
and reuses the qubits freed by a pooling-like two-qubit unitary `P` after convolution-like
unitaries `C`, halving the active width at each layer.

- **Feature capacity (`c001`, Eq. (5); `c005`)**: with widths rounded up (`w₀ = n`,
  `w_{ℓ+1} = ⌈w_ℓ/2⌉`) the capacity of `n` qubits is `Σ w_ℓ`; for `n = 2^k` the widths are
  `2^k, …, 1` and the capacity is `2^(k+1) − 1`: eight qubits encode fifteen features with active
  sets `8, 4, 2, 1`. The identification of the capacity with the meta-Fibonacci sequence of
  Eq. (5) is refuted (erratum `e001`): every sequence obeying (5) takes the value `4` at `8`
  and `8` at `16`, while eight qubits encode fifteen features and sixteen features need nine
  qubits (the figure used in Table V of the paper); the Table V counts `12, 12, 16` for 21, 22
  and 30 features equal the values of Eq. (5) where ten, eleven and fifteen qubits suffice.
- **Pair sweeps (`c002`, Eqs. (8)–(10))**: the even and odd nearest-neighbour sweeps of a path of
  `w` qubits are matchings of `⌊w/2⌋` and `⌊(w−1)/2⌋` pairs, together `w − 1` pairs; a
  single-qubit layer has no pair at all, and unitaries acting on disjoint pairs commute.
- **Per-layer cost (`c003`, Eq. (12))**: the stated cost `4n/2^ℓ` counts `w` `C` gates per layer;
  the nearest-neighbour path has `w − 1`, so `3(w − 1) + 2⌊w/2⌋ ≤ 4w`, falling short by `3` for
  even widths and by `4` for odd widths, with equality only for the empty layer (erratum
  `e002`); on eight qubits the formula charges `60` CNOTs where the path circuit uses `47` and
  the periodic one `56`.
- **Sums (`c004`, Eqs. (13)–(15))**: the geometric identities `Σ 4n/2^ℓ = 8n(1 − 2^{−L})`,
  `F_L = 2n(1 − 2^{−L})`, `CNOT = 4F_L` and the limit `8n = 4F` hold exactly for the formula of
  Eq. (12); as counts of the nearest-neighbour circuit they are upper bounds.
- **Resource scaling (`c006`, §II.A.1)**: the ZZFeatureMap needs `F` qubits and `F(F − 1)` CNOTs;
  CPMap needs at most `(F + 1)/2 + 1` and at least `F/3` qubits and at most `6F + 18` CNOTs.
- **Coherence pressure (`c007`, Eq. (H1))**: `η = t_gate / min(T₁, T₂) < 1` iff the schedule
  fits in the coherence window; with the reported medians `η ≤ 16/123.3 < 0.13`.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

open Finset

namespace QatlibQuantumMachineLearning.Papers.ResEffQK25

/-! ## Section 1: active widths and the feature capacity -/

section Capacity

/-- Active widths of a CPMap register, rounding up: `w₀ = n` and `w_{ℓ+1} = ⌈w_ℓ/2⌉`, until the
width reaches one. -/
def widthListUp (n : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | 1 => [1]
  | w + 2 => (w + 2) :: widthListUp ((w + 3) / 2)
termination_by n
decreasing_by omega

/-- Active widths, rounding down: `w_{ℓ+1} = ⌊w_ℓ/2⌋`. -/
def widthListDown (n : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | 1 => [1]
  | w + 2 => (w + 2) :: widthListDown ((w + 2) / 2)
termination_by n
decreasing_by omega

/-- Feature capacity of `n` qubits, rounding up: the sum of the active widths. -/
def capUp (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 1
  | w + 2 => w + 2 + capUp ((w + 3) / 2)
termination_by n
decreasing_by omega

/-- Feature capacity of `n` qubits, rounding down. -/
def capDown (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | 1 => 1
  | w + 2 => w + 2 + capDown ((w + 2) / 2)
termination_by n
decreasing_by omega

theorem capUp_eq_sum (n : ℕ) : capUp n = (widthListUp n).sum := by
  induction n using capUp.induct with
  | case1 => simp [capUp, widthListUp]
  | case2 => simp [capUp, widthListUp]
  | case3 w ih => simp [capUp, widthListUp, ih]

theorem capDown_eq_sum (n : ℕ) : capDown n = (widthListDown n).sum := by
  induction n using capDown.induct with
  | case1 => simp [capDown, widthListDown]
  | case2 => simp [capDown, widthListDown]
  | case3 w ih => simp only [capDown, widthListDown, List.sum_cons]; rw [ih]

theorem capUp_eight : capUp 8 = 15 := by simp [capUp]

theorem widthListUp_eight : widthListUp 8 = [8, 4, 2, 1] := by simp [widthListUp]

theorem capUp_ge_self (n : ℕ) : n ≤ capUp n := by
  induction n using capUp.induct with
  | case1 => simp [capUp]
  | case2 => simp [capUp]
  | case3 w _ => simp only [capUp]; omega

theorem two_mul_sub_one_le_capUp (n : ℕ) (hn : 1 ≤ n) : 2 * n - 1 ≤ capUp n := by
  induction n using capUp.induct with
  | case1 => omega
  | case2 => simp [capUp]
  | case3 w ih => simp only [capUp]; omega

theorem capDown_le_two_mul_sub_one (n : ℕ) (hn : 1 ≤ n) : capDown n ≤ 2 * n - 1 := by
  induction n using capDown.induct with
  | case1 => omega
  | case2 => simp [capDown]
  | case3 w ih => simp only [capDown]; omega

theorem capUp_le_three_mul (n : ℕ) : capUp n ≤ 3 * n := by
  induction n using capUp.induct with
  | case1 => simp [capUp]
  | case2 => simp [capUp]
  | case3 w ih => simp only [capUp]; omega

theorem capUp_mono_aux : ∀ m n : ℕ, m ≤ n → capUp m ≤ capUp n := by
  intro m
  induction m using capUp.induct with
  | case1 => intro n _; simp [capUp]
  | case2 => intro n h; simp only [capUp]; exact h.trans (capUp_ge_self n)
  | case3 w ih =>
      intro n h
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      have hn : n = w + d + 2 := by omega
      subst hn
      simp only [capUp]
      have hle : (w + 3) / 2 ≤ (w + d + 3) / 2 := by omega
      have := ih ((w + d + 3) / 2) hle
      omega

theorem capUp_mono : Monotone capUp := fun m n h => capUp_mono_aux m n h

/-- The smallest number of qubits whose capacity (rounding up) is at least `F`. -/
def qubitsFor (F : ℕ) : ℕ := Nat.find (p := fun n => F ≤ capUp n) ⟨F, capUp_ge_self F⟩

theorem qubitsFor_spec (F : ℕ) : F ≤ capUp (qubitsFor F) :=
  Nat.find_spec (p := fun n => F ≤ capUp n) ⟨F, capUp_ge_self F⟩

theorem qubitsFor_le (F m : ℕ) (h : F ≤ capUp m) : qubitsFor F ≤ m := Nat.find_min' _ h

/-- `m` is the qubit requirement of `F` features when `F` fits on `m` qubits and not on `m − 1`. -/
theorem qubitsFor_of_prev (F m : ℕ) (hm : 1 ≤ m) (h : F ≤ capUp m) (hprev : capUp (m - 1) < F) :
    qubitsFor F = m := by
  refine le_antisymm (qubitsFor_le F m h) ?_
  by_contra hc
  have hlt : qubitsFor F ≤ m - 1 := by omega
  have hmono := capUp_mono hlt
  have hspec := qubitsFor_spec F
  omega

theorem qubitsFor_two : qubitsFor 2 = 2 := qubitsFor_of_prev 2 2 (by omega) (by simp [capUp])
  (by simp [capUp])

theorem qubitsFor_six : qubitsFor 6 = 3 := qubitsFor_of_prev 6 3 (by omega) (by simp [capUp])
  (by simp [capUp])

theorem qubitsFor_fifteen : qubitsFor 15 = 8 :=
  qubitsFor_of_prev 15 8 (by omega) (by simp [capUp]) (by simp [capUp])

theorem qubitsFor_sixteen : qubitsFor 16 = 9 :=
  qubitsFor_of_prev 16 9 (by omega) (by simp [capUp]) (by simp [capUp])

theorem qubitsFor_twenty_one : qubitsFor 21 = 10 :=
  qubitsFor_of_prev 21 10 (by omega) (by simp [capUp]) (by simp [capUp])

theorem qubitsFor_twenty_two : qubitsFor 22 = 11 :=
  qubitsFor_of_prev 22 11 (by omega) (by simp [capUp]) (by simp [capUp])

theorem qubitsFor_thirty : qubitsFor 30 = 15 :=
  qubitsFor_of_prev 30 15 (by omega) (by simp [capUp]) (by simp [capUp])

/-- A register of `F` qubits always suffices, and `(F + 1)/2 + 1` qubits always suffice. -/
theorem qubitsFor_le_half (F : ℕ) (hF : 1 ≤ F) : qubitsFor F ≤ (F + 1) / 2 + 1 := by
  refine qubitsFor_le F ((F + 1) / 2 + 1) ?_
  calc F ≤ 2 * ((F + 1) / 2 + 1) - 1 := by omega
    _ ≤ capUp ((F + 1) / 2 + 1) := two_mul_sub_one_le_capUp _ (by omega)

/-- At least `F/3` qubits are needed for `F` features. -/
theorem div_three_le_qubitsFor (F : ℕ) : F / 3 ≤ qubitsFor F := by
  have h1 := qubitsFor_spec F
  have h2 := capUp_le_three_mul (qubitsFor F)
  omega

theorem capUp_two_pow (k : ℕ) : capUp (2 ^ k) = 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => simp [capUp]
  | succ k ih =>
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      have hs : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      have hrw : 2 ^ (k + 1) = (2 ^ (k + 1) - 2) + 2 := by omega
      rw [hrw, capUp]
      have hd : (2 ^ (k + 1) - 2 + 3) / 2 = 2 ^ k := by omega
      rw [hd, ih]
      omega

theorem capUp_two_pow_sub_one (k : ℕ) (hk : 2 ≤ k) : capUp (2 ^ k - 1) = 2 ^ (k + 1) - 2 := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  have hp' : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hps : 2 ^ k = 2 * 2 ^ (k - 1) := by
    have h1 : 2 ^ k = 2 ^ ((k - 1) + 1) := by congr 1; omega
    rw [h1, Nat.pow_succ]
    ring
  have h4 : 4 ≤ 2 ^ k := by
    have h := Nat.pow_le_pow_right (show 1 ≤ 2 by omega) (show 2 ≤ k by omega)
    norm_num at h
    exact h
  have hrw : 2 ^ k - 1 = (2 ^ k - 3) + 2 := by omega
  rw [hrw, capUp]
  have hd : (2 ^ k - 3 + 3) / 2 = 2 ^ (k - 1) := by
    rw [Nat.sub_add_cancel (by omega), hps]
    omega
  rw [hd, capUp_two_pow (k - 1)]
  have e1 : k - 1 + 1 = k := by omega
  have hs : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
  rw [e1, hs]
  omega

theorem capUp_two_pow_sub_one_le (k : ℕ) (hk : 1 ≤ k) : capUp (2 ^ k - 1) ≤ 2 ^ (k + 1) - 2 := by
  by_cases hk2 : 2 ≤ k
  · rw [capUp_two_pow_sub_one k hk2]
  · have hk1 : k = 1 := by omega
    subst hk1
    simp [capUp]

/-- The dyadic instances: `2^k` qubits encode `2^(k+1) − 1` features and no register with fewer
than `2^k` qubits does. -/
theorem qubitsFor_two_pow_sub_one (k : ℕ) : qubitsFor (2 ^ (k + 1) - 1) = 2 ^ k := by
  by_cases hk : k = 0
  · subst hk
    show qubitsFor 1 = 1
    exact qubitsFor_of_prev 1 1 (by omega) (by simp [capUp]) (by simp [capUp])
  · refine qubitsFor_of_prev _ (2 ^ k) (Nat.two_pow_pos k) ?_ ?_
    · rw [capUp_two_pow]
    · have hle := capUp_two_pow_sub_one_le k (by omega)
      have hp : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
      omega

end Capacity

/-! ## Section 2: the meta-Fibonacci sequence of Eq. (5) is not the feature capacity -/

section Eq5

variable (a : ℕ → ℕ)

/-- Every sequence satisfying Eq. (5) up to index `8` has `a₃ = 2, a₄ = 2, a₅ = 3, a₆ = 4,
`a₇ = 4` and `a₈ = 4`. -/
theorem eq5_values (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → N ≤ 8 → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    a 3 = 2 ∧ a 4 = 2 ∧ a 5 = 3 ∧ a 6 = 4 ∧ a 7 = 4 ∧ a 8 = 4 := by
  have a3 : a 3 = 2 := by simp [hrec 3 (by omega) (by omega), h1, h2]
  have a4 : a 4 = 2 := by simp [hrec 4 (by omega) (by omega), h2, a3]
  have a5 : a 5 = 3 := by simp [hrec 5 (by omega) (by omega), h2, a3, a4]
  have a6 : a 6 = 4 := by simp [hrec 6 (by omega) (by omega), a3, a4, a5]
  have a7 : a 7 = 4 := by simp [hrec 7 (by omega) (by omega), a3, a5, a6]
  have a8 : a 8 = 4 := by simp [hrec 8 (by omega) (by omega), a3, a4, a6, a7]
  exact ⟨a3, a4, a5, a6, a7, a8⟩

/-- Continuing Eq. (5) to index `16`: `a₉ = 5`, `a₁₀ = a₁₁ = 6`, `a₁₂ = 7` and `a₁₃ = a₁₄ = a₁₅ = a₁₆ = 8`. -/
theorem eq5_values16 (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → N ≤ 16 → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    a 9 = 5 ∧ a 10 = 6 ∧ a 11 = 6 ∧ a 12 = 7 ∧ a 13 = 8 ∧ a 14 = 8 ∧ a 15 = 8 ∧ a 16 = 8 := by
  obtain ⟨a3, a4, a5, a6, a7, a8⟩ := eq5_values a h1 h2 (fun N hN _ => hrec N hN (by omega))
  have a9 : a 9 = 5 := by
    rw [hrec 9 (by omega) (by omega), a8, a7]
    norm_num [a5, a4]
  have a10 : a 10 = 6 := by
    rw [hrec 10 (by omega) (by omega), a9, a8]
    norm_num [a5, a5]
  have a11 : a 11 = 6 := by
    rw [hrec 11 (by omega) (by omega), a10, a9]
    norm_num [a5, a5]
  have a12 : a 12 = 7 := by
    rw [hrec 12 (by omega) (by omega), a11, a10]
    norm_num [a6, a5]
  have a13 : a 13 = 8 := by
    rw [hrec 13 (by omega) (by omega), a12, a11]
    norm_num [a6, a6]
  have a14 : a 14 = 8 := by
    rw [hrec 14 (by omega) (by omega), a13, a12]
    norm_num [a6, a6]
  have a15 : a 15 = 8 := by
    rw [hrec 15 (by omega) (by omega), a14, a13]
    norm_num [a7, a6]
  have a16 : a 16 = 8 := by
    rw [hrec 16 (by omega) (by omega), a15, a14]
    norm_num [a8, a7]
  exact ⟨a9, a10, a11, a12, a13, a14, a15, a16⟩

/-- Continuing Eq. (5) to index `16` gives `a₁₆ = 8`. -/
theorem eq5_sixteen (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → N ≤ 16 → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    a 16 = 8 := (eq5_values16 a h1 h2 hrec).2.2.2.2.2.2.2

/-- Continuing Eq. (5) to index `30`: `a₂₁ = a₂₂ = 12` and `a₃₀ = 16`, the qubit counts that
Table V lists for 21, 22 and 30 features. -/
theorem eq5_values30 (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → N ≤ 30 → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    a 21 = 12 ∧ a 22 = 12 ∧ a 30 = 16 := by
  obtain ⟨a9, a10, a11, a12, a13, a14, a15, a16⟩ :=
    eq5_values16 a h1 h2 (fun N hN _ => hrec N hN (by omega))
  have a8 := (eq5_values a h1 h2 (fun N hN _ => hrec N hN (by omega))).2.2.2.2.2
  have a17 : a 17 = 9 := by
    rw [hrec 17 (by omega) (by omega), a16, a15]
    norm_num [a9, a8]
  have a18 : a 18 = 10 := by
    rw [hrec 18 (by omega) (by omega), a17, a16]
    norm_num [a9, a9]
  have a19 : a 19 = 10 := by
    rw [hrec 19 (by omega) (by omega), a18, a17]
    norm_num [a9, a9]
  have a20 : a 20 = 11 := by
    rw [hrec 20 (by omega) (by omega), a19, a18]
    norm_num [a10, a9]
  have a21 : a 21 = 12 := by
    rw [hrec 21 (by omega) (by omega), a20, a19]
    norm_num [a10, a10]
  have a22 : a 22 = 12 := by
    rw [hrec 22 (by omega) (by omega), a21, a20]
    norm_num [a10, a10]
  have a23 : a 23 = 12 := by
    rw [hrec 23 (by omega) (by omega), a22, a21]
    norm_num [a11, a10]
  have a24 : a 24 = 13 := by
    rw [hrec 24 (by omega) (by omega), a23, a22]
    norm_num [a12, a11]
  have a25 : a 25 = 14 := by
    rw [hrec 25 (by omega) (by omega), a24, a23]
    norm_num [a12, a12]
  have a26 : a 26 = 14 := by
    rw [hrec 26 (by omega) (by omega), a25, a24]
    norm_num [a12, a12]
  have a27 : a 27 = 15 := by
    rw [hrec 27 (by omega) (by omega), a26, a25]
    norm_num [a13, a12]
  have a28 : a 28 = 16 := by
    rw [hrec 28 (by omega) (by omega), a27, a26]
    norm_num [a13, a13]
  have a29 : a 29 = 16 := by
    rw [hrec 29 (by omega) (by omega), a28, a27]
    norm_num [a13, a13]
  have a30 : a 30 = 16 := by
    rw [hrec 30 (by omega) (by omega), a29, a28]
    norm_num [a14, a13]
  exact ⟨a21, a22, a30⟩

/-- Erratum `e001`: the meta-Fibonacci sequence of Eq. (5) takes the value `4` at `8`, whereas
eight qubits encode fifteen features; it is not the capacity. -/
theorem eq5_not_capacity (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → N ≤ 8 → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    a 8 ≠ capUp 8 := by
  rw [(eq5_values a h1 h2 hrec).2.2.2.2.2, capUp_eight]
  decide

/-- Erratum `e001`: sixteen features need nine qubits, but Eq. (5) gives `a₁₆ = 8`; six features
fit on three qubits, but Eq. (5) gives `a₆ = 4`; two features need two qubits, but `a₂ = 1`. -/
theorem eq5_not_qubits (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → N ≤ 16 → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    a 16 ≠ qubitsFor 16 ∧ a 6 ≠ qubitsFor 6 ∧ a 2 ≠ qubitsFor 2 := by
  obtain ⟨a3, a4, a5, a6, a7, a8⟩ := eq5_values a h1 h2 (fun N hN _ => hrec N hN (by omega))
  refine ⟨?_, ?_, ?_⟩
  · rw [eq5_sixteen a h1 h2 hrec, qubitsFor_sixteen]; decide
  · rw [a6, qubitsFor_six]; decide
  · rw [h2, qubitsFor_two]; decide

/-- Erratum `e001`: no sequence satisfying Eq. (5) for all `N ≥ 3` equals the qubit requirement
of the CPMap on all feature counts. -/
theorem eq5_never_qubitsFor (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    ¬ ∀ F, 1 ≤ F → a F = qubitsFor F := by
  intro h
  have := eq5_not_qubits a h1 h2 (fun N hN _ => hrec N hN)
  exact this.2.1 (h 6 (by omega))

/-- Erratum `e001`: the qubit counts of Table V for 21, 22 and 30 features (`12, 12, 16`) equal
the values of Eq. (5) where ten, eleven and fifteen qubits suffice, and its nine qubits for 16
features contradict Eq. (5), which gives eight. -/
theorem eq5_table_ne_qubits (h1 : a 1 = 1) (h2 : a 2 = 1)
    (hrec : ∀ N, 3 ≤ N → N ≤ 30 → a N = a (N - a (N - 1)) + a (N - 1 - a (N - 2))) :
    a 16 ≠ qubitsFor 16 ∧ a 21 ≠ qubitsFor 21 ∧ a 22 ≠ qubitsFor 22 ∧ a 30 ≠ qubitsFor 30 := by
  obtain ⟨a21, a22, a30⟩ := eq5_values30 a h1 h2 hrec
  have a16 := eq5_sixteen a h1 h2 (fun N hN _ => hrec N hN (by omega))
  rw [a16, qubitsFor_sixteen, a21, qubitsFor_twenty_one, a22, qubitsFor_twenty_two, a30,
    qubitsFor_thirty]
  decide

end Eq5

/-! ## Section 3: even and odd nearest-neighbour pair sweeps -/

section Pairs

/-- Even nearest-neighbour pairs `{(2k, 2k+1)}` of a path of `w` qubits. -/
def evenPairs (w : ℕ) : Finset (ℕ × ℕ) := (Finset.range (w / 2)).image fun k => (2 * k, 2 * k + 1)

/-- Odd nearest-neighbour pairs `{(2k+1, 2k+2)}`. -/
def oddPairs (w : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range ((w - 1) / 2)).image fun k => (2 * k + 1, 2 * k + 2)

/-- A set of pairs in which every qubit occurs in at most one pair, so that the two-qubit gates
of Eq. (8) act on disjoint supports. -/
def IsMatching (E : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

theorem evenPairs_card (w : ℕ) : (evenPairs w).card = w / 2 := by
  rw [evenPairs, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  simp only [Prod.mk.injEq] at hij
  omega

theorem oddPairs_card (w : ℕ) : (oddPairs w).card = (w - 1) / 2 := by
  rw [oddPairs, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  simp only [Finset.mem_coe, Finset.mem_range] at hi hj
  simp only [Prod.mk.injEq] at hij
  omega

theorem mem_evenPairs {w : ℕ} {p : ℕ × ℕ} :
    p ∈ evenPairs w ↔ ∃ k, 2 * k + 1 < w ∧ p = (2 * k, 2 * k + 1) := by
  simp only [evenPairs, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩

theorem mem_oddPairs {w : ℕ} {p : ℕ × ℕ} :
    p ∈ oddPairs w ↔ ∃ k, 2 * k + 2 < w ∧ p = (2 * k + 1, 2 * k + 2) := by
  simp only [oddPairs, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, by omega, rfl⟩

/-- Every pair of a sweep consists of adjacent qubits of the path. -/
theorem mem_evenPairs_adj {w : ℕ} {p : ℕ × ℕ} (hp : p ∈ evenPairs w) : p.2 = p.1 + 1 ∧ p.2 < w := by
  rw [mem_evenPairs] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  simp [hk]

theorem mem_oddPairs_adj {w : ℕ} {p : ℕ × ℕ} (hp : p ∈ oddPairs w) : p.2 = p.1 + 1 ∧ p.2 < w := by
  rw [mem_oddPairs] at hp
  obtain ⟨k, hk, rfl⟩ := hp
  simp [hk]

theorem evenPairs_matching (w : ℕ) : IsMatching (evenPairs w) := by
  intro p hp q hq hpq
  rw [mem_evenPairs] at hp hq
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  have hij : i ≠ j := by
    intro h
    apply hpq
    rw [h]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem oddPairs_matching (w : ℕ) : IsMatching (oddPairs w) := by
  intro p hp q hq hpq
  rw [mem_oddPairs] at hp hq
  obtain ⟨i, hi, rfl⟩ := hp
  obtain ⟨j, hj, rfl⟩ := hq
  have hij : i ≠ j := by
    intro h
    apply hpq
    rw [h]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem evenPairs_not_oddPairs {w : ℕ} {p : ℕ × ℕ} (hp : p ∈ evenPairs w) (hq : p ∈ oddPairs w) :
    False := by
  rw [mem_evenPairs] at hp
  rw [mem_oddPairs] at hq
  obtain ⟨i, hi, hpi⟩ := hp
  obtain ⟨j, hj, hpj⟩ := hq
  rw [hpi] at hpj
  simp only [Prod.mk.injEq] at hpj
  omega

/-- The two sweeps of a path of `w ≥ 1` qubits touch `w − 1` distinct nearest-neighbour pairs:
the open path has no wrap-around pair. -/
theorem pairs_card {w : ℕ} (hw : 1 ≤ w) : ((evenPairs w) ∪ oddPairs w).card = w - 1 := by
  rw [Finset.card_union_of_disjoint]
  · rw [evenPairs_card, oddPairs_card]
    omega
  · exact Finset.disjoint_left.mpr fun p hp hq => evenPairs_not_oddPairs hp hq

/-- A single-qubit layer has no two-qubit gate at all. -/
theorem pairs_one : evenPairs 1 = ∅ ∧ oddPairs 1 = ∅ := by
  constructor <;> simp [evenPairs, oddPairs]

/-- On two qubits the even sweep has the one pair and the odd sweep none. -/
theorem pairs_two : (evenPairs 2).card = 1 ∧ (oddPairs 2).card = 0 := by
  simp [evenPairs_card, oddPairs_card]

end Pairs

/-! ## Section 4: unitaries on disjoint pairs commute -/

section Tensor

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- `U` acting on the first of two tensor factors and as the identity on the second. -/
def tensorLeft (U : Matrix α α ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun (a, c) (b, d) => U a b * if c = d then 1 else 0

/-- The identity on the first tensor factor and `V` on the second. -/
def tensorRight (V : Matrix β β ℂ) : Matrix (α × β) (α × β) ℂ :=
  fun (a, c) (b, d) => (if a = b then 1 else 0) * V c d

theorem tensorLeft_mul_tensorRight (U : Matrix α α ℂ) (V : Matrix β β ℂ) (a b : α) (c d : β) :
    (tensorLeft U * tensorRight V : Matrix (α × β) (α × β) ℂ) (a, c) (b, d) = U a b * V c d := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c]
    · simp [tensorLeft, tensorRight]
    · intro j _ hj
      simp only [tensorLeft, tensorRight, ite_eq_right (Ne.symm hj), mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ c) h
  · intro i _ hi
    simp only [tensorLeft, tensorRight, ite_eq_right hi, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ b) h

theorem tensorRight_mul_tensorLeft (U : Matrix α α ℂ) (V : Matrix β β ℂ) (a b : α) (c d : β) :
    (tensorRight V * tensorLeft U : Matrix (α × β) (α × β) ℂ) (a, c) (b, d) = U a b * V c d := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · simp only [tensorLeft, tensorRight, mul_comm, ite_true, mul_one]
    · intro j _ hj
      simp only [tensorLeft, tensorRight, ite_eq_right hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ d) h
  · intro i _ hi
    simp only [tensorLeft, tensorRight, ite_eq_right (Ne.symm hi), zero_mul, Finset.sum_const_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Two-qubit unitaries acting on disjoint tensor factors commute, so the products `C[E]`,
`P[E]` of Eq. (8) over a matching do not depend on the order of the pairs. -/
theorem disjoint_pairs_commute (U : Matrix α α ℂ) (V : Matrix β β ℂ) :
    tensorLeft U * tensorRight V = tensorRight V * tensorLeft U := by
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [tensorLeft_mul_tensorRight, tensorRight_mul_tensorLeft]

end Tensor

/-! ## Section 5: per-layer CNOT costs -/

section Cost

/-- The per-layer cost of Eq. (12): `3 · w + 2 · w/2 = 4w` for active width `w`, with `C` costing
three and `P` two CNOTs and `w` `C` gates and `w/2` `P` gates per layer. -/
def layerPaper (w : ℕ) : ℕ := 4 * w

/-- The per-layer cost on a nearest-neighbour path: `C` on the `w − 1` pairs of the two sweeps
and `P` on `⌊w/2⌋` pairs; a single-qubit layer has no two-qubit gate. -/
def layerPath (w : ℕ) : ℕ := 3 * (w - 1) + 2 * (w / 2)

/-- The per-layer cost with periodic boundaries: `w` pairs for even `w ≥ 2`, `w − 1` for odd `w`. -/
def layerRing (w : ℕ) : ℕ := 3 * (w - w % 2) + 2 * (w / 2)

theorem layerPath_one : layerPath 1 = 0 := rfl

theorem layerRing_one : layerRing 1 = 0 := rfl

/-- Erratum `e002`: Eq. (12) charges four CNOTs to a layer of active width one, which has no
two-qubit gate. -/
theorem layerPaper_one : layerPaper 1 = 4 := rfl

theorem layerPath_le (w : ℕ) : layerPath w ≤ layerPaper w := by
  simp only [layerPath, layerPaper]
  omega

theorem layerRing_le (w : ℕ) : layerRing w ≤ layerPaper w := by
  simp only [layerRing, layerPaper]
  omega

/-- Erratum `e002`: on the open path the cost of Eq. (12) is exact only for the empty layer of
active width zero; every nonempty layer is overcharged. -/
theorem layerPath_eq_iff (w : ℕ) : layerPath w = layerPaper w ↔ w = 0 := by
  simp only [layerPath, layerPaper]
  constructor
  · intro h
    omega
  · rintro rfl
    rfl

/-- Erratum `e002`: Eq. (12) overcharges a nonempty path layer by three CNOTs for even active
widths and by four for odd widths. -/
theorem layerPaper_sub_path (w : ℕ) (hw : 1 ≤ w) : layerPaper w - layerPath w = 3 + w % 2 := by
  simp only [layerPath, layerPaper]
  omega

/-- With periodic boundaries the cost of Eq. (12) is exact exactly for even active widths. -/
theorem layerRing_eq_iff (w : ℕ) : layerRing w = layerPaper w ↔ w % 2 = 0 := by
  simp only [layerRing, layerPaper]
  constructor
  · intro h
    omega
  · intro h
    omega

/-- Total cost over the active widths of an `n`-qubit register, rounding up. -/
def costUp (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  match n with
  | 0 => f 0
  | 1 => f 1
  | w + 2 => f (w + 2) + costUp f ((w + 3) / 2)
termination_by n
decreasing_by omega

theorem costUp_path_eight : costUp layerPath 8 = 47 := by simp [costUp, layerPath]

theorem costUp_ring_eight : costUp layerRing 8 = 56 := by simp [costUp, layerRing]

theorem costUp_paper_eight : costUp layerPaper 8 = 60 := by simp [costUp, layerPaper]

/-- Eq. (15) for the formula of Eq. (12): the total cost is `4` times the feature capacity. -/
theorem costUp_paper (n : ℕ) : costUp layerPaper n = 4 * capUp n := by
  induction n using costUp.induct with
  | case1 => simp [costUp, capUp, layerPaper]
  | case2 => simp [costUp, capUp, layerPaper]
  | case3 w ih => simp only [costUp, capUp, layerPaper]; omega

theorem costUp_paper_eight' : costUp layerPaper 8 = 4 * capUp 8 := by
  rw [costUp_paper]

/-- The corrected statement of Eqs. (13)–(15): for any per-layer cost bounded by `4w`, the total
cost is at most four times the number of encoded features. -/
theorem costUp_le_four_capUp (f : ℕ → ℕ) (h : ∀ w, f w ≤ 4 * w) (n : ℕ) :
    costUp f n ≤ 4 * capUp n := by
  induction n using costUp.induct with
  | case1 => simp only [costUp, capUp]; have := h 0; omega
  | case2 => simp only [costUp, capUp]; have := h 1; omega
  | case3 w ih => simp only [costUp, capUp]; have := h (w + 2); omega

theorem costUp_path_le (n : ℕ) : costUp layerPath n ≤ 4 * capUp n :=
  costUp_le_four_capUp layerPath (fun w => layerPath_le w) n

theorem costUp_ring_le (n : ℕ) : costUp layerRing n ≤ 4 * capUp n :=
  costUp_le_four_capUp layerRing (fun w => layerRing_le w) n

/-- Erratum `e002`: on eight qubits Eq. (12) charges sixty CNOTs, the nearest-neighbour circuit
uses forty-seven and the periodic one fifty-six. -/
theorem eight_qubits_counts : costUp layerPath 8 < costUp layerRing 8 ∧
    costUp layerRing 8 < costUp layerPaper 8 ∧ costUp layerPaper 8 = 4 * capUp 8 := by
  rw [costUp_path_eight, costUp_ring_eight, costUp_paper_eight, capUp_eight]
  decide

/-- A fidelity kernel entry `|⟨ψ(x')|ψ(x)⟩|²` needs the feature map of `x` and the adjoint of
that of `x'`, so it costs twice the feature map. -/
theorem kernel_entry_cost (f : ℕ → ℕ) (n : ℕ) : 2 * costUp f n = costUp (fun w => 2 * f w) n := by
  induction n using costUp.induct with
  | case1 => simp [costUp]
  | case2 => simp [costUp]
  | case3 w ih => simp only [costUp]; omega

end Cost

/-! ## Section 6: the geometric sums of Eqs. (13)–(15) -/

section Sums

theorem geom_half (L : ℕ) : ∑ ℓ ∈ Finset.range L, (1 / 2 : ℝ) ^ ℓ = 2 * (1 - (1 / 2 : ℝ) ^ L) := by
  rw [geom_sum_eq (by norm_num) L]
  ring

theorem sum_div_pow (c : ℝ) (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, c / 2 ^ ℓ = 2 * c * (1 - (1 / 2 : ℝ) ^ L) := by
  have h : ∀ ℓ : ℕ, c / 2 ^ ℓ = c * ((1 / 2 : ℝ) ^ ℓ) := by
    intro ℓ
    rw [div_eq_mul_one_div, one_div_pow]
  rw [Finset.sum_congr rfl fun ℓ _ => h ℓ, ← Finset.mul_sum, geom_half]
  ring

/-- Eq. (13): the sum of the per-layer cost of Eq. (12) over `L` layers. -/
theorem eq13 (n : ℝ) (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, 4 * n / 2 ^ ℓ = 8 * n * (1 - (1 / 2 : ℝ) ^ L) := by
  rw [sum_div_pow (4 * n) L]
  ring

/-- Eq. (14): the number of features encoded after `L` layers. -/
theorem eq14 (n : ℝ) (L : ℕ) :
    ∑ ℓ ∈ Finset.range L, n / 2 ^ ℓ = 2 * n * (1 - (1 / 2 : ℝ) ^ L) := sum_div_pow n L

/-- Eq. (15): the CNOT count is four times the number of features. -/
theorem eq15 (n : ℝ) (L : ℕ) :
    (∑ ℓ ∈ Finset.range L, 4 * n / 2 ^ ℓ) = 4 * ∑ ℓ ∈ Finset.range L, n / 2 ^ ℓ := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- In the limit `L → ∞` the cost tends to `8n`. -/
theorem eq_limit (n : ℝ) :
    Filter.Tendsto (fun L : ℕ => ∑ ℓ ∈ Finset.range L, 4 * n / 2 ^ ℓ) Filter.atTop (nhds (8 * n)) := by
  have h : Filter.Tendsto (fun L : ℕ => ((1 / 2 : ℝ)) ^ L) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 := (h.const_mul (-(8 * n))).add_const (8 * n)
  have hlim : -(8 * n) * 0 + 8 * n = 8 * n := by ring
  rw [hlim] at h3
  have h3' : Filter.Tendsto (fun L : ℕ => 8 * n * (1 - (1 / 2 : ℝ) ^ L)) Filter.atTop
      (nhds (8 * n)) :=
    h3.congr' (Filter.Eventually.of_forall fun L : ℕ =>
      show -(8 * n) * (1 / 2 : ℝ) ^ L + 8 * n = 8 * n * (1 - (1 / 2 : ℝ) ^ L) by ring)
  exact h3'.congr' (Filter.Eventually.of_forall fun L => (eq13 n L).symm)

end Sums

/-! ## Section 7: resource scaling of §II.A.1 -/

section Scaling

/-- ZZFeatureMap on `F` qubits: one `ZZ` gate, of two CNOTs, on each of the `F(F − 1)/2` pairs. -/
def zzCNOT (F : ℕ) : ℕ := 2 * F.choose 2

theorem two_dvd_mul_pred (F : ℕ) : 2 ∣ F * (F - 1) := by
  rcases Nat.even_or_odd F with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨k * (F - 1), ?_⟩
    rw [hk]
    ring
  · have h1 : F - 1 = 2 * k := by omega
    exact ⟨F * k, by rw [h1]; ring⟩

theorem zzCNOT_eq (F : ℕ) : zzCNOT F = F * (F - 1) := by
  rw [zzCNOT, Nat.choose_two_right, mul_comm, Nat.div_mul_cancel (two_dvd_mul_pred F)]

theorem zzCNOT_seven : zzCNOT 7 = 42 := by decide

theorem zzCNOT_fifteen : zzCNOT 15 = 210 := by decide

/-- CPMap: a linear CNOT bound in the number of features. -/
theorem cpmapCost_linear (F : ℕ) (hF : 1 ≤ F) : costUp layerPath (qubitsFor F) ≤ 6 * F + 18 := by
  have h1 : costUp layerPath (qubitsFor F) ≤ 4 * capUp (qubitsFor F) := costUp_path_le _
  have h2 : capUp (qubitsFor F) ≤ 3 * qubitsFor F := capUp_le_three_mul _
  have h3 : qubitsFor F ≤ (F + 1) / 2 + 1 := qubitsFor_le_half F hF
  omega

/-- At fifteen features the ZZFeatureMap needs `210` CNOTs and CPMap at most `108`. -/
theorem fifteen_features : zzCNOT 15 = 210 ∧ costUp layerPath 8 ≤ 6 * 15 + 18 := by
  refine ⟨rfl, ?_⟩
  have h8 : qubitsFor 15 = 8 := qubitsFor_fifteen
  have := cpmapCost_linear 15 (by omega)
  rw [h8] at this
  omega

end Scaling

/-! ## Section 8: coherence pressure of Eq. (H1) -/

section Coherence

/-- Eq. (H1): the schedule fits in the coherence window iff `η = t_gate / min(T₁, T₂) < 1`. -/
theorem eta_lt_one_iff {t T1 T2 : ℝ} (h : 0 < min T1 T2) :
    t / min T1 T2 < 1 ↔ t < min T1 T2 := by
  rw [div_lt_one h]

/-- With the medians of Fig. 20 (`T₂ = 123.3 µs`, schedules of at most `16 µs`), `η ≤ 0.13`. -/
theorem eta_bound {t T1 T2 : ℝ} (ht : t ≤ 16) (hT1 : 123.3 ≤ T1) (hT2 : 123.3 ≤ T2) :
    t / min T1 T2 ≤ 16 / 123.3 := by
  have hm : 0 < min T1 T2 := lt_of_lt_of_le (by norm_num) (le_min hT1 hT2)
  calc t / min T1 T2 ≤ 16 / min T1 T2 := by
        exact div_le_div_of_nonneg_right ht hm.le
    _ ≤ 16 / 123.3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (le_min hT1 hT2)

theorem coherence_pressure : (16 : ℝ) / 123.3 < 1 := by norm_num

theorem eta_below_unity {t T1 T2 : ℝ} (ht : t ≤ 16) (hT1 : 123.3 ≤ T1) (hT2 : 123.3 ≤ T2) :
    t / min T1 T2 < 1 :=
  lt_of_le_of_lt (eta_bound ht hT1 hT2) coherence_pressure

end Coherence

end QatlibQuantumMachineLearning.Papers.ResEffQK25
