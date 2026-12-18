module

public import QatlibQuantumMachineLearning.Papers.CVQKernelML24.SegalBargmannAndIntegrals

/-!
# Displaced Fock State Kernel, Fourier Erratum `e003`, and Infinite-Rank Error Transfer

Formalization of Sections 4 (infinite stellar rank), 5.1–5.2, and Appendices E and F of
Laura J. Henderson, Rishi Goel, and Sally Shrapnel,
*Quantum Kernel Machine Learning With Continuous Variables*
(Quantum 8, 1531 (2024) / `arXiv:2401.05647v6`).

## Contents

1. **Displaced Fock state kernel closed forms (§5.1 Eqs. (38)–(42), App. F.1, F.7 Eqs. (123)–(124), (146)–(147))**:
   Evaluates the actual 2D Lebesgue Segal–Bargmann overlap `⟨F_α⋆ | F_β⋆⟩_SB` both to the
   Laguerre closed form `exp(-‖β - α‖^2 / 2 + i Im(α* β)) L_n(‖β - α‖^2)` and to the 6-fold
   trinomial-`γ` sum of Eq. (42) / Eq. (124), establishing their exact equality for all `n ∈ ℕ`
   and `α, β ∈ ℂ`.
2. **Symmetries, bandwidth, bounds, explicit table & multi-mode product (§5.1–5.2, App. F.2–F.5)**:
   Proves translation invariance (Eq. (125)), rotation invariance (Eq. (130)), radiality in
   `‖α - β‖^2` (Eq. (43)/(139)), bandwidth scaling `α ↦ c α` (Eqs. (44)–(45)), unit diagonal
   `k_D(α, α) = 1`, exact bounds `0 ≤ k_D(α, β) ≤ 1` (hence `|L_n(u)| ≤ e^{u/2}`), Appendix F.2
   explicit formulas for `n = 0, 1, 2, 3`, and multi-mode product factorization.
3. **Exact 2D integral = `π` & Confirmed Erratum `e003` (App. F.6–F.7 Eqs. (141)–(153))**:
   Proves `∫_{ℝ × ℝ} k_D(n)(s, 0) ds = π` for every `n ∈ ℕ` (Eq. (153)), computes the exact 2D
   Fourier transform for `n = 0` (`(1/2) e^{-|ω|^2/4}`) and at `ω = 0` for every `n` (`1/2`),
   and refutes Appendix F.6 Eqs. (142)–(143)'s missing factor of `2π` (`1/(4π) ≠ 1/2`).
4. **Infinite stellar-rank approximation error transfer (§4 Eqs. (34)–(37), App. E Eqs. (98)–(122))**:
   In any complex Hilbert space `H`, proves pure-state phase alignment, the exact Appendix E
   error-transfer bound `|k(ψ₁, ψ₂) - k(F₁, F₂)| ≤ 2 √2 (ε₁ + ε₂) ≤ 4 √2 max(ε₁, ε₂)`, and
   uniform kernel convergence from uniform trace-distance approximation over any data space `X`.
-/

set_option autoImplicit false

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.CVQKernelML24

open Complex MeasureTheory Finset Filter
open scoped BigOperators Real Topology

/-! ### Part 1: Displaced Fock state kernel — Laguerre and trinomial-`γ` closed forms -/

/-- Displaced Fock state stellar function `D̂(α)|n⟩ ↔ e^{α z - |α|^2 / 2} (z - α*)^n / √(n!)`
(Section 5.1 Eq. (39)). -/
noncomputable def displacedFockStellar (n : ℕ) (α z : ℂ) : ℂ :=
  Complex.exp (α * z - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
    (z - starRingEnd ℂ α) ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)

/-- Single-mode displaced Fock state quantum kernel `k_D(α, β) = |⟨F_α⋆ | F_β⋆⟩_SB|^2`
(Section 5.1 Eq. (40)). -/
noncomputable def displacedFockKernel (n : ℕ) (α β : ℂ) : ℝ :=
  sbKernel1 (displacedFockStellar n α) (displacedFockStellar n β)

/-- Laguerre polynomial `L_n(u) = ∑_{j=0}^n C(n, j) (-1)^j u^j / j!` (Appendix F.7 Eqs. (146)–(147)). -/
noncomputable def laguerreEval (n : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ range (n + 1), (Nat.choose n j : ℝ) * (-1 : ℝ) ^ j * u ^ j / (Nat.factorial j : ℝ)

/-- Six-fold trinomial-`γ` inner product polynomial factor from Section 5.1 Eq. (42) /
Appendix F.1 Eq. (124). -/
noncomputable def displacedFockTrinomialSum (n : ℕ) (α β : ℂ) : ℂ :=
  ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
    ∑ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1),
      ∑ p ∈ range (i + k + 1), ∑ q ∈ range (j + l + 1),
        ((-I) ^ j * (-α) ^ (n - i - j) /
          ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ))) *
        (I ^ l * (-starRingEnd ℂ β) ^ (n - k - l) /
          ((Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (n - k - l) : ℂ))) *
        (gammaCoeff (i + k) p : ℂ) * (gammaCoeff (j + l) q : ℂ) *
        (starRingEnd ℂ α + β) ^ p * (-I * (starRingEnd ℂ α - β)) ^ q

/-- **Section 5.1 Eq. (41) & Appendix F.7 Eq. (146)**: Exact evaluation of the 2D Lebesgue
Segal–Bargmann inner product of displaced Fock states `D̂(α)|n⟩` and `D̂(β)|n⟩` to the
Laguerre closed form `exp(-‖β - α‖^2 / 2 + i Im(α* β)) L_n(‖β - α‖^2)`. -/
theorem displacedFock_sbInner1_eq_laguerre (n : ℕ) (α β : ℂ) :
    sbInner1 (displacedFockStellar n α) (displacedFockStellar n β) =
      Complex.exp (-((‖β - α‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((starRingEnd ℂ α * β).im : ℂ)) *
        (laguerreEval n (‖β - α‖ ^ 2) : ℂ) := by
  unfold sbInner1 displacedFockStellar
  -- Step 1: Translate `p ↦ p + (β.re, -β.im)`, i.e. `z ↦ z + β*`, `z* ↦ z* + β`
  let shift : ℝ × ℝ := (β.re, -β.im)
  have hshift :
      ∫ p : ℝ × ℝ,
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          starRingEnd ℂ (Complex.exp (α * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
            (((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ α) ^ n /
              ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) *
          (Complex.exp (β * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) *
            (((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ β) ^ n /
              ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) =
      ∫ p : ℝ × ℝ,
        (Complex.exp (-((‖β - α‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((starRingEnd ℂ α * β).im : ℂ)) /
            (Nat.factorial n : ℂ)) *
          (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ (α - β) * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            (((p.1 : ℂ) - (p.2 : ℂ) * I) + (β - α)) ^ n *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n) := by
    rw [← integral_add_right_eq_self _ shift]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [shift, Prod.fst_add, Prod.snd_add]
    have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hsqrt_sq : ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) * ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) =
        (Nat.factorial n : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt hfac_pos.le, ofReal_natCast]
    have hsqrt_ne : ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hfac_pos)
    have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hz_shift : ((p.1 + β.re : ℝ) : ℂ) + ((p.2 + -β.im : ℝ) : ℂ) * I =
        ((p.1 : ℂ) + (p.2 : ℂ) * I) + starRingEnd ℂ β := by
      have hβ : starRingEnd ℂ β = (β.re : ℂ) - (β.im : ℂ) * I := by
        apply Complex.ext <;> simp
      rw [hβ]; push_cast; ring
    have hzc_shift : starRingEnd ℂ (((p.1 + β.re : ℝ) : ℂ) + ((p.2 + -β.im : ℝ) : ℂ) * I) =
        ((p.1 : ℂ) - (p.2 : ℂ) * I) + β := by
      rw [hz_shift, map_add, map_add, map_mul, starRingEnd_self_apply,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [map_div₀, map_mul, map_pow, map_sub, starRingEnd_self_apply, Complex.conj_ofReal,
      ← Complex.exp_conj, map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat,
      hz_shift]
    have hzc_eq : starRingEnd ℂ (((p.1 : ℂ) + (p.2 : ℂ) * I) + starRingEnd ℂ β) =
        ((p.1 : ℂ) - (p.2 : ℂ) * I) + β := by
      rw [map_add, map_add, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hzc_eq]
    have hsubβ : ((p.1 : ℂ) + (p.2 : ℂ) * I) + starRingEnd ℂ β - starRingEnd ℂ β =
        (p.1 : ℂ) + (p.2 : ℂ) * I := by ring
    have hsubα : ((p.1 : ℂ) - (p.2 : ℂ) * I) + β - α =
        ((p.1 : ℂ) - (p.2 : ℂ) * I) + (β - α) := by ring
    rw [hsubβ, hsubα]
    have hexp_eq :
        Complex.exp (-(((p.1 + β.re : ℝ) : ℂ) ^ 2 + ((p.2 + -β.im : ℝ) : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ α * (((p.1 : ℂ) - (p.2 : ℂ) * I) + β) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
          Complex.exp (β * (((p.1 : ℂ) + (p.2 : ℂ) * I) + starRingEnd ℂ β) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) =
        Complex.exp (-((‖β - α‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((starRingEnd ℂ α * β).im : ℂ)) *
          (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ (α - β) * ((p.1 : ℂ) - (p.2 : ℂ) * I))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      apply Complex.ext
      · simp only [add_re, sub_re, neg_re, mul_re, div_ofNat_re, ← Complex.ofReal_pow,
          ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im, Complex.sq_norm, Complex.normSq_apply,
          add_im, sub_im, mul_im]
        ring
      · simp only [add_im, sub_im, neg_im, mul_im, div_ofNat_im, ← Complex.ofReal_pow,
          ofReal_re, ofReal_im, I_re, I_im, conj_re, conj_im, add_re, sub_re, mul_re]
        ring
    calc Complex.exp (-(((p.1 + β.re : ℝ) : ℂ) ^ 2 + ((p.2 + -β.im : ℝ) : ℂ) ^ 2)) *
          (Complex.exp (starRingEnd ℂ α * (((p.1 : ℂ) - (p.2 : ℂ) * I) + β) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
            (((p.1 : ℂ) - (p.2 : ℂ) * I) + (β - α)) ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) *
          (Complex.exp (β * (((p.1 : ℂ) + (p.2 : ℂ) * I) + starRingEnd ℂ β) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ))
        = (Complex.exp (-(((p.1 + β.re : ℝ) : ℂ) ^ 2 + ((p.2 + -β.im : ℝ) : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ α * (((p.1 : ℂ) - (p.2 : ℂ) * I) + β) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
            Complex.exp (β * (((p.1 : ℂ) + (p.2 : ℂ) * I) + starRingEnd ℂ β) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2)) *
            (((p.1 : ℂ) - (p.2 : ℂ) * I) + (β - α)) ^ n * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n /
            (((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) * ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) := by
          ring
      _ = (Complex.exp (-((‖β - α‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((starRingEnd ℂ α * β).im : ℂ)) *
            (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              Complex.exp (starRingEnd ℂ (α - β) * ((p.1 : ℂ) - (p.2 : ℂ) * I)))) *
            (((p.1 : ℂ) - (p.2 : ℂ) * I) + (β - α)) ^ n * ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n /
            (Nat.factorial n : ℂ) := by
          rw [hexp_eq, hsqrt_sq]
      _ = _ := by ring
  rw [hshift, integral_const_mul]
  -- Step 2: Expand `(z* + (β - α))^n` via binomial theorem and integrate term-by-term with `sbInner1_exp_mul_pow`
  have hbinom : ∀ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        Complex.exp (starRingEnd ℂ (α - β) * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
        (((p.1 : ℂ) - (p.2 : ℂ) * I) + (β - α)) ^ n *
        ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n =
      ∑ k ∈ range (n + 1),
        ((Nat.choose n k : ℂ) * (β - α) ^ (n - k)) *
          (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            Complex.exp (starRingEnd ℂ (α - β) * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
            ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k *
            ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n) := by
    intro p
    rw [add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hbinom]
  rw [integral_finsetSum _ (fun k _ => (integrable_sb_exp_monomial (α - β) k n).const_mul _)]
  simp_rw [integral_const_mul]
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc 1 / (Real.pi : ℂ) *
        (Complex.exp (-((‖β - α‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((starRingEnd ℂ α * β).im : ℂ)) /
            (Nat.factorial n : ℂ) *
          ∑ k ∈ range (n + 1),
            (Nat.choose n k : ℂ) * (β - α) ^ (n - k) *
              ∫ p : ℝ × ℝ,
                Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                  Complex.exp (starRingEnd ℂ (α - β) * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
                  ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k *
                  ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n)
      = Complex.exp (-((‖β - α‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((starRingEnd ℂ α * β).im : ℂ)) *
          ((1 / (Nat.factorial n : ℂ)) *
            ∑ k ∈ range (n + 1),
              (Nat.choose n k : ℂ) * (β - α) ^ (n - k) *
                ((1 / (Real.pi : ℂ)) *
                  ∫ p : ℝ × ℝ,
                    Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                      Complex.exp (starRingEnd ℂ (α - β) * ((p.1 : ℂ) - (p.2 : ℂ) * I)) *
                      ((p.1 : ℂ) - (p.2 : ℂ) * I) ^ k *
                      ((p.1 : ℂ) + (p.2 : ℂ) * I) ^ n)) := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
    _ = Complex.exp (-((‖β - α‖ ^ 2 : ℝ) : ℂ) / 2 + I * ((starRingEnd ℂ α * β).im : ℂ)) *
          (laguerreEval n (‖β - α‖ ^ 2) : ℂ) := by
        congr 1
        simp_rw [sbInner1_exp_mul_pow]
        rw [Finset.mul_sum]
        have hterm :
            ∑ k ∈ range (n + 1),
              1 / (Nat.factorial n : ℂ) *
                ((Nat.choose n k : ℂ) * (β - α) ^ (n - k) *
                  if k ≤ n then
                    (Nat.factorial n : ℂ) / (Nat.factorial (n - k) : ℂ) *
                      (starRingEnd ℂ (α - β)) ^ (n - k)
                  else 0) =
            ∑ k ∈ range (n + 1),
              (Nat.choose n (n - k) : ℂ) * (-1 : ℂ) ^ (n - k) *
                (((‖β - α‖ ^ 2 : ℝ) : ℂ)) ^ (n - k) / (Nat.factorial (n - k) : ℂ) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [hkn, ↓reduceIte]
          have hch_symm : (Nat.choose n k : ℂ) = (Nat.choose n (n - k) : ℂ) := by
            rw [Nat.choose_symm hkn]
          have hmul_conj : (β - α) * starRingEnd ℂ (α - β) = -(((‖β - α‖ ^ 2 : ℝ) : ℂ)) := by
            have hneg : starRingEnd ℂ (α - β) = -starRingEnd ℂ (β - α) := by
              rw [show α - β = -(β - α) by ring, map_neg]
            rw [hneg, mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have hpow : (β - α) ^ (n - k) * (starRingEnd ℂ (α - β)) ^ (n - k) =
              (-1 : ℂ) ^ (n - k) * (((‖β - α‖ ^ 2 : ℝ) : ℂ)) ^ (n - k) := by
            rw [← mul_pow, hmul_conj, show -(((‖β - α‖ ^ 2 : ℝ) : ℂ)) = (-1 : ℂ) * ((‖β - α‖ ^ 2 : ℝ) : ℂ) by ring,
              mul_pow]
          have hfac_sub : (Nat.factorial (n - k) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hch_symm]
          calc 1 / (Nat.factorial n : ℂ) *
                ((Nat.choose n (n - k) : ℂ) * (β - α) ^ (n - k) *
                  ((Nat.factorial n : ℂ) / (Nat.factorial (n - k) : ℂ) *
                    (starRingEnd ℂ (α - β)) ^ (n - k)))
              = (Nat.choose n (n - k) : ℂ) *
                  ((β - α) ^ (n - k) * (starRingEnd ℂ (α - β)) ^ (n - k)) /
                  (Nat.factorial (n - k) : ℂ) := by
                field_simp [hfac_ne, hfac_sub]
            _ = (Nat.choose n (n - k) : ℂ) * (-1 : ℂ) ^ (n - k) *
                  (((‖β - α‖ ^ 2 : ℝ) : ℂ)) ^ (n - k) / (Nat.factorial (n - k) : ℂ) := by
                rw [hpow]; ring
        rw [hterm]
        have href := Finset.sum_range_reflect (fun j =>
          (Nat.choose n j : ℂ) * (-1 : ℂ) ^ j * ((‖β - α‖ ^ 2 : ℝ) : ℂ) ^ j /
            (Nat.factorial j : ℂ)) (n + 1)
        simp only [Nat.add_sub_cancel] at href
        rw [href]
        unfold laguerreEval
        simp only [ofReal_sum, ofReal_div, ofReal_mul, ofReal_pow, ofReal_neg, ofReal_one,
          ofReal_natCast]

/-- **Appendix F.7 Eq. (147)**: Closed-form Laguerre expression of the displaced Fock state
quantum kernel `k_D(α, β) = exp(-‖α - β‖^2) * (L_n(‖α - β‖^2))^2`. -/
theorem displacedFockKernel_eq_laguerre_sq (n : ℕ) (α β : ℂ) :
    displacedFockKernel n α β =
      Real.exp (-‖α - β‖ ^ 2) * (laguerreEval n (‖α - β‖ ^ 2)) ^ 2 := by
  unfold displacedFockKernel sbKernel1
  rw [displacedFock_sbInner1_eq_laguerre, norm_mul, mul_pow, Complex.norm_exp,
    ← Real.exp_nat_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_sub_rev]
  congr 1
  congr 1
  simp only [add_re, div_ofNat_re, neg_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
  ring

private lemma trinomial_pow (a b c : ℂ) (n : ℕ) :
    (a + b + c) ^ n =
      ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
        ((Nat.factorial n : ℂ) /
          ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ))) *
        a ^ i * b ^ j * c ^ (n - i - j) := by
  rw [add_assoc, add_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [add_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : (Nat.choose n i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (n - i) : ℂ) =
      (Nat.factorial n : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
  have h2 : (Nat.choose (n - i) j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ) =
      (Nat.factorial (n - i) : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hji
  have hf1 : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hf2 : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hf3 : (Nat.factorial (n - i - j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcoeff : (Nat.choose n i : ℂ) * (Nat.choose (n - i) j : ℂ) =
      (Nat.factorial n : ℂ) /
        ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ)) := by
    field_simp [hf1, hf2, hf3]
    calc (Nat.choose n i : ℂ) * (Nat.choose (n - i) j : ℂ) *
          (Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ)
        = (Nat.choose n i : ℂ) * (Nat.factorial i : ℂ) *
            ((Nat.choose (n - i) j : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ)) := by
          ring
      _ = (Nat.choose n i : ℂ) * (Nat.factorial i : ℂ) * (Nat.factorial (n - i) : ℂ) := by
          rw [h2]
      _ = (Nat.factorial n : ℂ) := h1
  calc a ^ i * (b ^ j * c ^ (n - i - j) * (Nat.choose (n - i) j : ℂ)) * (Nat.choose n i : ℂ)
      = ((Nat.choose n i : ℂ) * (Nat.choose (n - i) j : ℂ)) * a ^ i * b ^ j * c ^ (n - i - j) := by ring
    _ = _ := by rw [hcoeff]

/-- **Appendix F.1 Eq. (124)**: Direct derivation of the 6-fold trinomial-`γ` inner product
formula from the 2D Lebesgue Segal–Bargmann integral via `gaussianMoment_eq_closed_form`. -/
theorem displacedFock_sbInner1_eq_trinomial (n : ℕ) (α β : ℂ) :
    sbInner1 (displacedFockStellar n α) (displacedFockStellar n β) =
      (Nat.factorial n : ℂ) *
        Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ) + starRingEnd ℂ α * β) *
        displacedFockTrinomialSum n α β := by
  unfold sbInner1 displacedFockStellar
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hsqrt_sq : ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) * ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) =
      (Nat.factorial n : ℂ) := by
    rw [← ofReal_mul, Real.mul_self_sqrt hfac_pos.le, ofReal_natCast]
  have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  -- Expand both trinomial factors in Cartesian coordinates `z = x + i y`
  have hexpand : ∀ p : ℝ × ℝ,
      Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
        starRingEnd ℂ (Complex.exp (α * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
          (((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ α) ^ n /
            ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) *
        (Complex.exp (β * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) *
          (((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ β) ^ n /
            ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) =
      ((Nat.factorial n : ℂ) * Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ))) *
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
          ∑ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1),
            (((-I) ^ j * (-α) ^ (n - i - j) /
                ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ))) *
             (I ^ l * (-starRingEnd ℂ β) ^ (n - k - l) /
                ((Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (n - k - l) : ℂ)))) *
            ((Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (p.1 : ℂ)) *
                (p.1 : ℂ) ^ (i + k)) *
             (Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (p.2 : ℂ)) *
                (p.2 : ℂ) ^ (j + l))) := by
    intro p
    rw [map_div₀, map_mul, map_pow, map_sub, starRingEnd_self_apply, Complex.conj_ofReal,
      ← Complex.exp_conj, map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat,
      map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    have ht1 : (((p.1 : ℂ) + (p.2 : ℂ) * -I) - α) ^ n =
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
          ((Nat.factorial n : ℂ) /
            ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ))) *
          (p.1 : ℂ) ^ i * (-I * (p.2 : ℂ)) ^ j * (-α) ^ (n - i - j) := by
      have harg : ((p.1 : ℂ) + (p.2 : ℂ) * -I) - α = (p.1 : ℂ) + (-I * (p.2 : ℂ)) + (-α) := by ring
      rw [harg, trinomial_pow]
    have ht2 : (((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ β) ^ n =
        ∑ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1),
          ((Nat.factorial n : ℂ) /
            ((Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (n - k - l) : ℂ))) *
          (p.1 : ℂ) ^ k * (I * (p.2 : ℂ)) ^ l * (-starRingEnd ℂ β) ^ (n - k - l) := by
      have harg : ((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ β =
          (p.1 : ℂ) + (I * (p.2 : ℂ)) + (-starRingEnd ℂ β) := by ring
      rw [harg, trinomial_pow]
    have hexp :
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ α * ((p.1 : ℂ) + (p.2 : ℂ) * -I) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
          Complex.exp (β * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) =
        Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) *
          (Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (p.1 : ℂ)) *
           Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (p.2 : ℂ))) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hpull_div :
        Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          (Complex.exp (starRingEnd ℂ α * ((p.1 : ℂ) + (p.2 : ℂ) * -I) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
            (((p.1 : ℂ) + (p.2 : ℂ) * -I) - α) ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) *
          (Complex.exp (β * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2) *
            (((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ β) ^ n / ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) =
        (Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          Complex.exp (starRingEnd ℂ α * ((p.1 : ℂ) + (p.2 : ℂ) * -I) - ((‖α‖ ^ 2 : ℝ) : ℂ) / 2) *
          Complex.exp (β * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖β‖ ^ 2 : ℝ) : ℂ) / 2)) *
          ((((p.1 : ℂ) + (p.2 : ℂ) * -I) - α) ^ n *
            (((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ β) ^ n) /
          (((Real.sqrt (Nat.factorial n) : ℝ) : ℂ) * ((Real.sqrt (Nat.factorial n) : ℝ) : ℂ)) := by
      ring
    rw [hpull_div, hsqrt_sq, hexp, ht1, ht2]
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow, mul_pow, pow_add, pow_add]
    have hfac_cancel : (Nat.factorial n : ℂ) * (Nat.factorial n : ℂ) / (Nat.factorial n : ℂ) =
        (Nat.factorial n : ℂ) := mul_div_cancel_right₀ _ hfac_ne
    calc Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) *
          (Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (p.1 : ℂ)) *
            Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (p.2 : ℂ))) *
          ((Nat.factorial n : ℂ) /
              ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ)) *
            (p.1 : ℂ) ^ i * ((-I) ^ j * (p.2 : ℂ) ^ j) * (-α) ^ (n - i - j) *
            ((Nat.factorial n : ℂ) /
              ((Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (n - k - l) : ℂ)) *
              (p.1 : ℂ) ^ k * (I ^ l * (p.2 : ℂ) ^ l) * (-starRingEnd ℂ β) ^ (n - k - l))) /
          (Nat.factorial n : ℂ)
        = ((Nat.factorial n : ℂ) * (Nat.factorial n : ℂ) / (Nat.factorial n : ℂ)) *
            Complex.exp (-(((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) / 2 : ℝ) : ℂ)) *
            (((-I) ^ j * (-α) ^ (n - i - j) /
                ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ))) *
              (I ^ l * (-starRingEnd ℂ β) ^ (n - k - l) /
                ((Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (n - k - l) : ℂ))) *
              (Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (p.1 : ℂ)) *
                ((p.1 : ℂ) ^ i * (p.1 : ℂ) ^ k) *
                (Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (p.2 : ℂ)) *
                  ((p.2 : ℂ) ^ j * (p.2 : ℂ) ^ l)))) := by ring
      _ = _ := by rw [hfac_cancel]
  simp_rw [hexpand]
  rw [integral_const_mul]
  -- Integrability of each product term
  have hint_prod : ∀ i j k l : ℕ, Integrable (fun p : ℝ × ℝ =>
      (Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (p.1 : ℂ)) * (p.1 : ℂ) ^ (i + k)) *
      (Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (p.2 : ℂ)) * (p.2 : ℂ) ^ (j + l))) :=
    fun i j k l =>
      (integrable_cexp_quadratic_mul_pow (by simp : 0 < (1 : ℂ).re) _ _).mul_prod
        (integrable_cexp_quadratic_mul_pow (by simp : 0 < (1 : ℂ).re) _ _)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      integrable_finsetSum _ (fun k _ => integrable_finsetSum _ (fun l _ =>
        (hint_prod i j k l).const_mul _))))]
  have hterm_int : ∀ i j k l : ℕ,
      ∫ p : ℝ × ℝ,
        (Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (p.1 : ℂ)) * (p.1 : ℂ) ^ (i + k)) *
        (Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (p.2 : ℂ)) * (p.2 : ℂ) ^ (j + l)) =
      (Real.pi : ℂ) * Complex.exp (starRingEnd ℂ α * β) *
        (gammaPoly (i + k) (starRingEnd ℂ α + β) * gammaPoly (j + l) (-I * (starRingEnd ℂ α - β))) := by
    intro i j k l
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun x : ℝ => Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (x : ℂ)) * (x : ℂ) ^ (i + k))
        (g := fun y : ℝ => Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (y : ℂ)) * (y : ℂ) ^ (j + l))]
    change gaussianMoment (i + k) 1 (starRingEnd ℂ α + β) *
      gaussianMoment (j + l) 1 (-I * (starRingEnd ℂ α - β)) = _
    rw [gaussianMoment_eq_closed_form (by simp : 0 < (1 : ℂ).re),
      gaussianMoment_eq_closed_form (by simp : 0 < (1 : ℂ).re)]
    simp only [Complex.one_cpow, one_pow, div_one, mul_one]
    have hsqrt_pi : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) = (Real.pi : ℂ) := by
      rw [← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    have hexp_ab : Complex.exp ((starRingEnd ℂ α + β) ^ 2 / 4) *
        Complex.exp ((-I * (starRingEnd ℂ α - β)) ^ 2 / 4) =
        Complex.exp (starRingEnd ℂ α * β) := by
      rw [← Complex.exp_add]
      congr 1; ring_nf; simp only [I_sq]; ring
    calc ((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp ((starRingEnd ℂ α + β) ^ 2 / 4) *
            gammaPoly (i + k) (starRingEnd ℂ α + β) *
          (((Real.sqrt Real.pi : ℝ) : ℂ) * Complex.exp ((-I * (starRingEnd ℂ α - β)) ^ 2 / 4) *
            gammaPoly (j + l) (-I * (starRingEnd ℂ α - β)))
        = (((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)) *
          (Complex.exp ((starRingEnd ℂ α + β) ^ 2 / 4) *
            Complex.exp ((-I * (starRingEnd ℂ α - β)) ^ 2 / 4)) *
          (gammaPoly (i + k) (starRingEnd ℂ α + β) *
            gammaPoly (j + l) (-I * (starRingEnd ℂ α - β))) := by ring
      _ = _ := by rw [hsqrt_pi, hexp_ab]
  -- Simplify nested integrals and expand `gammaPoly * gammaPoly` into `∑ p, ∑ q`
  unfold displacedFockTrinomialSum
  rw [Complex.exp_add]
  have hsum_eq :
      ∑ i ∈ range (n + 1),
        ∫ p : ℝ × ℝ,
          ∑ j ∈ range (n - i + 1), ∑ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1),
            (((-I) ^ j * (-α) ^ (n - i - j) /
                ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ))) *
             (I ^ l * (-starRingEnd ℂ β) ^ (n - k - l) /
                ((Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (n - k - l) : ℂ)))) *
            ((Complex.exp (-(1 : ℂ) * (p.1 : ℂ) ^ 2 + (starRingEnd ℂ α + β) * (p.1 : ℂ)) * (p.1 : ℂ) ^ (i + k)) *
             (Complex.exp (-(1 : ℂ) * (p.2 : ℂ) ^ 2 + (-I * (starRingEnd ℂ α - β)) * (p.2 : ℂ)) * (p.2 : ℂ) ^ (j + l))) =
      ((Real.pi : ℂ) * Complex.exp (starRingEnd ℂ α * β)) *
        ∑ i ∈ range (n + 1), ∑ j ∈ range (n - i + 1),
          ∑ k ∈ range (n + 1), ∑ l ∈ range (n - k + 1),
            ∑ p ∈ range (i + k + 1), ∑ q ∈ range (j + l + 1),
              ((-I) ^ j * (-α) ^ (n - i - j) /
                ((Nat.factorial i : ℂ) * (Nat.factorial j : ℂ) * (Nat.factorial (n - i - j) : ℂ))) *
              (I ^ l * (-starRingEnd ℂ β) ^ (n - k - l) /
                ((Nat.factorial k : ℂ) * (Nat.factorial l : ℂ) * (Nat.factorial (n - k - l) : ℂ))) *
              (gammaCoeff (i + k) p : ℂ) * (gammaCoeff (j + l) q : ℂ) *
              (starRingEnd ℂ α + β) ^ p * (-I * (starRingEnd ℂ α - β)) ^ q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ =>
        integrable_finsetSum _ (fun l _ => (hint_prod i j k l).const_mul _))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ (fun k _ =>
        integrable_finsetSum _ (fun l _ => (hint_prod i j k l).const_mul _)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ (fun l _ => (hint_prod i j k l).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, hterm_int i j k l]
    unfold gammaPoly
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [hsum_eq]
  field_simp [hpi_ne]

/-- **Section 5.1 Eq. (42) = Appendix F.7 Eq. (147)**: The 6-fold trinomial-`γ` closed form
of Eq. (42) equals the displaced Fock kernel and identically matches the Laguerre squared form
`exp(-‖α - β‖^2) (L_n(‖α - β‖^2))^2` for all `n ∈ ℕ` and all `α, β ∈ ℂ`. -/
theorem displacedFockKernel_eq_trinomial_and_laguerre (n : ℕ) (α β : ℂ) :
    displacedFockKernel n α β =
      ((Nat.factorial n : ℝ) ^ 2) * Real.exp (-‖α - β‖ ^ 2) *
        ‖displacedFockTrinomialSum n α β‖ ^ 2 ∧
    ((Nat.factorial n : ℝ) ^ 2) * Real.exp (-‖α - β‖ ^ 2) *
        ‖displacedFockTrinomialSum n α β‖ ^ 2 =
      Real.exp (-‖α - β‖ ^ 2) * (laguerreEval n (‖α - β‖ ^ 2)) ^ 2 := by
  have htr : displacedFockKernel n α β =
      ((Nat.factorial n : ℝ) ^ 2) * Real.exp (-‖α - β‖ ^ 2) *
        ‖displacedFockTrinomialSum n α β‖ ^ 2 := by
    unfold displacedFockKernel sbKernel1
    rw [displacedFock_sbInner1_eq_trinomial, norm_mul, norm_mul, mul_pow, mul_pow,
      Complex.norm_natCast, Complex.norm_exp, ← Real.exp_nat_mul]
    congr 1; congr 1; congr 1
    simp only [add_re, neg_re, ofReal_re, mul_re, conj_re, conj_im, neg_mul, sub_neg_eq_add]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [sub_re, sub_im]
    ring
  exact ⟨htr, htr.symm.trans (displacedFockKernel_eq_laguerre_sq n α β)⟩

/-! ### Part 2: Symmetries, bandwidth, bounds, explicit table & multi-mode product -/

/-- **Appendix F.3 Eq. (125)**: Translation (shift) invariance `k_D(α + h, β + h) = k_D(α, β)`. -/
theorem displacedFockKernel_translation_invariant (n : ℕ) (α β h : ℂ) :
    displacedFockKernel n (α + h) (β + h) = displacedFockKernel n α β := by
  rw [displacedFockKernel_eq_laguerre_sq, displacedFockKernel_eq_laguerre_sq, add_sub_add_right_eq_sub]

/-- **Appendix F.4 Eq. (130)**: Rotational invariance `k_D(e^{i θ} α, e^{i θ} β) = k_D(α, β)`. -/
theorem displacedFockKernel_rotation_invariant (n : ℕ) (α β : ℂ) (θ : ℝ) :
    displacedFockKernel n (Complex.exp (I * θ) * α) (Complex.exp (I * θ) * β) =
      displacedFockKernel n α β := by
  rw [displacedFockKernel_eq_laguerre_sq, displacedFockKernel_eq_laguerre_sq,
    ← mul_sub, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

/-- **Section 5.1 Eq. (43) & Appendix F.5 Eqs. (136), (139)**: Radiality — `k_D(α, β)` depends
solely on the squared Euclidean distance `‖α - β‖^2`. -/
theorem displacedFockKernel_radial (n : ℕ) {α₁ β₁ α₂ β₂ : ℂ}
    (h : ‖α₁ - β₁‖ = ‖α₂ - β₂‖) :
    displacedFockKernel n α₁ β₁ = displacedFockKernel n α₂ β₂ := by
  rw [displacedFockKernel_eq_laguerre_sq, displacedFockKernel_eq_laguerre_sq, h]

/-- **Section 5.2 Eqs. (44)–(45)**: Bandwidth tuning `α ↦ c α` scales the radial argument by `|c|`. -/
theorem displacedFockKernel_bandwidth (n : ℕ) (c : ℝ) (α β : ℂ) :
    displacedFockKernel n ((c : ℂ) * α) ((c : ℂ) * β) =
      Real.exp (-(c ^ 2 * ‖α - β‖ ^ 2)) * (laguerreEval n (c ^ 2 * ‖α - β‖ ^ 2)) ^ 2 := by
  rw [displacedFockKernel_eq_laguerre_sq, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]

private lemma abs_pow_le_exp_mul_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ^ k ≤ C * Real.exp (c * x ^ 2) := by
  refine ⟨max 1 ((Nat.factorial k : ℝ) / c ^ k), le_max_of_le_left zero_le_one, fun x => ?_⟩
  by_cases hx : |x| ≤ 1
  · calc |x| ^ k ≤ 1 ^ k := pow_le_pow_left₀ (abs_nonneg x) hx k
      _ = 1 * 1 := by simp
      _ ≤ max 1 ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * x ^ 2) :=
          mul_le_mul (le_max_left _ _) (Real.one_le_exp (by positivity)) zero_le_one
            (le_max_of_le_left zero_le_one)
  · push Not at hx
    have h1 : |x| ≤ x ^ 2 := by nlinarith [sq_abs x]
    have h2 : |x| ^ k ≤ (x ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg x) h1 k
    have hexp := Real.pow_div_factorial_le_exp (c * x ^ 2) (by positivity) k
    have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hcp_pos : (0 : ℝ) < c ^ k := pow_pos hc k
    have h3 : (x ^ 2) ^ k ≤ ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * x ^ 2) := by
      rw [mul_pow] at hexp
      have hmul : c ^ k * (x ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (c * x ^ 2) := by
        simpa [mul_comm] using (div_le_iff₀ hfac_pos).mp hexp
      calc (x ^ 2) ^ k = (c ^ k * (x ^ 2) ^ k) / c ^ k := by field_simp [hcp_pos.ne']
        _ ≤ ((Nat.factorial k : ℝ) * Real.exp (c * x ^ 2)) / c ^ k :=
            div_le_div_of_nonneg_right hmul hcp_pos.le
        _ = ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * x ^ 2) := by ring
    calc |x| ^ k ≤ (x ^ 2) ^ k := h2
      _ ≤ ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * x ^ 2) := h3
      _ ≤ max 1 ((Nat.factorial k : ℝ) / c ^ k) * Real.exp (c * x ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-- Diagonal normalization `k_D(α, α) = 1`, nonnegativity, and upper bound `k_D(α, β) ≤ 1`
(which also certifies the Laguerre envelope `|L_n(u)| ≤ exp(u / 2)` for all `u ≥ 0`). -/
theorem displacedFockKernel_bounds (n : ℕ) (α β : ℂ) :
    displacedFockKernel n α α = 1 ∧
    0 ≤ displacedFockKernel n α β ∧
    displacedFockKernel n α β ≤ 1 := by
  have hself : displacedFockKernel n α α = 1 := by
    rw [displacedFockKernel_eq_laguerre_sq, sub_self, norm_zero, zero_pow two_ne_zero,
      neg_zero, Real.exp_zero, one_mul]
    have hL0 : laguerreEval n 0 = 1 := by
      unfold laguerreEval
      rw [Finset.sum_range_succ']
      simp [Finset.sum_eq_zero]
    rw [hL0, one_pow]
  have hnonneg : 0 ≤ displacedFockKernel n α β := by
    unfold displacedFockKernel sbKernel1; positivity
  -- Prove `‖sbInner1 F_α F_β‖ ≤ 1` via pointwise AM-GM + normalization `sbInner1 F_α F_α = 1`!
  have hnorm_le : ‖sbInner1 (displacedFockStellar n α) (displacedFockStellar n β)‖ ≤ 1 := by
    have hint_self : ∀ γ : ℂ, Integrable (fun p : ℝ × ℝ =>
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
          ‖displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) := by
      intro γ
      have hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ × ℝ,
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 ≤
          C * (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) := by
        obtain ⟨Cx, hCx, hpx⟩ := abs_pow_le_exp_mul_sq (2 * n) (c := 1 / 4) (by norm_num)
        let M1 : ℝ := (3 : ℝ) ^ (2 * n) * (2 * Cx + ‖γ‖ ^ (2 * n)) / (Nat.factorial n : ℝ) *
          Real.exp (3 * ‖γ‖ ^ 2)
        refine ⟨M1, by positivity, fun p => ?_⟩
        unfold displacedFockStellar
        have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
        rw [norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow,
          Real.sq_sqrt hfac_pos.le, ← Real.exp_nat_mul, ← mul_div_assoc, ← mul_assoc,
          ← Real.exp_add]
        have htri : ‖((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ γ‖ ≤ |p.1| + |p.2| + ‖γ‖ := by
          calc ‖((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ γ‖
              ≤ ‖(p.1 : ℂ) + (p.2 : ℂ) * I‖ + ‖starRingEnd ℂ γ‖ := norm_sub_le _ _
            _ ≤ (‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * I‖) + ‖γ‖ := by
                rw [Complex.norm_conj]; gcongr; exact norm_add_le _ _
            _ = |p.1| + |p.2| + ‖γ‖ := by
                rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                  Real.norm_eq_abs, Real.norm_eq_abs]
        have hpow_le : (‖((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ γ‖ ^ n) ^ 2 ≤
            (3 : ℝ) ^ (2 * n) * (2 * Cx + ‖γ‖ ^ (2 * n)) *
              Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) := by
          rw [← pow_mul, mul_comm n 2]
          have h1 : (|p.1| + |p.2| + ‖γ‖) ^ (2 * n) ≤
              (3 : ℝ) ^ (2 * n) * (|p.1| ^ (2 * n) + |p.2| ^ (2 * n) + ‖γ‖ ^ (2 * n)) := by
            let m := max (max |p.1| |p.2|) ‖γ‖
            have hm1 : |p.1| ≤ m := (le_max_left _ _).trans (le_max_left _ _)
            have hm2 : |p.2| ≤ m := (le_max_right _ _).trans (le_max_left _ _)
            have hm3 : ‖γ‖ ≤ m := le_max_right _ _
            have hle3 : |p.1| + |p.2| + ‖γ‖ ≤ 3 * m := by linarith
            have hm_nn : 0 ≤ m := (abs_nonneg p.1).trans hm1
            have hmpow : m ^ (2 * n) ≤ |p.1| ^ (2 * n) + |p.2| ^ (2 * n) + ‖γ‖ ^ (2 * n) := by
              rcases le_total (max |p.1| |p.2|) ‖γ‖ with h | h
              · have : m = ‖γ‖ := max_eq_right h
                rw [this]; linarith [pow_nonneg (abs_nonneg p.1) (2 * n), pow_nonneg (abs_nonneg p.2) (2 * n)]
              · have : m = max |p.1| |p.2| := max_eq_left h
                rw [this]
                rcases le_total |p.1| |p.2| with h' | h'
                · rw [max_eq_right h']
                  linarith [pow_nonneg (abs_nonneg p.1) (2 * n), pow_nonneg (norm_nonneg γ) (2 * n)]
                · rw [max_eq_left h']
                  linarith [pow_nonneg (abs_nonneg p.2) (2 * n), pow_nonneg (norm_nonneg γ) (2 * n)]
            calc (|p.1| + |p.2| + ‖γ‖) ^ (2 * n)
                ≤ (3 * m) ^ (2 * n) := pow_le_pow_left₀ (by positivity) hle3 (2 * n)
              _ = 3 ^ (2 * n) * m ^ (2 * n) := mul_pow _ _ _
              _ ≤ 3 ^ (2 * n) * (|p.1| ^ (2 * n) + |p.2| ^ (2 * n) + ‖γ‖ ^ (2 * n)) :=
                  mul_le_mul_of_nonneg_left hmpow (by positivity)
          have h2 : |p.1| ^ (2 * n) + |p.2| ^ (2 * n) + ‖γ‖ ^ (2 * n) ≤
              (2 * Cx + ‖γ‖ ^ (2 * n)) * Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) := by
            have hx := hpx p.1
            have hy := hpx p.2
            have he1 : Real.exp ((1 / 4 : ℝ) * p.1 ^ 2) ≤ Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) :=
              Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p.2])
            have he2 : Real.exp ((1 / 4 : ℝ) * p.2 ^ 2) ≤ Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) :=
              Real.exp_le_exp.mpr (by nlinarith [sq_nonneg p.1])
            have he3 : (1 : ℝ) ≤ Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) :=
              Real.one_le_exp (by positivity)
            nlinarith [pow_nonneg (norm_nonneg γ) (2 * n)]
          calc ‖((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ γ‖ ^ (2 * n)
              ≤ (|p.1| + |p.2| + ‖γ‖) ^ (2 * n) := pow_le_pow_left₀ (norm_nonneg _) htri (2 * n)
            _ ≤ (3 : ℝ) ^ (2 * n) * (|p.1| ^ (2 * n) + |p.2| ^ (2 * n) + ‖γ‖ ^ (2 * n)) := h1
            _ ≤ (3 : ℝ) ^ (2 * n) * ((2 * Cx + ‖γ‖ ^ (2 * n)) *
                  Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) :=
                mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = _ := by ring
        have hexp_le :
            Real.exp (-(p.1 ^ 2 + p.2 ^ 2) +
              2 * (γ * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖γ‖ ^ 2 : ℝ) : ℂ) / 2).re) *
              Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2)) ≤
            Real.exp (3 * ‖γ‖ ^ 2) *
              (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) := by
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          apply Real.exp_le_exp.mpr
          simp only [sub_re, mul_re, mul_im, add_re, add_im, div_ofNat_re, ofReal_re, ofReal_im,
            I_re, I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
          have hnorm : ‖γ‖ ^ 2 = γ.re ^ 2 + γ.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; ring
          rw [hnorm]
          nlinarith [sq_nonneg (p.1 / 2 - 2 * γ.re), sq_nonneg (p.2 / 2 + 2 * γ.im)]
        calc Real.exp (-(p.1 ^ 2 + p.2 ^ 2) +
                2 * (γ * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖γ‖ ^ 2 : ℝ) : ℂ) / 2).re) *
              (‖((p.1 : ℂ) + (p.2 : ℂ) * I) - starRingEnd ℂ γ‖ ^ n) ^ 2 / (Nat.factorial n : ℝ)
            ≤ Real.exp (-(p.1 ^ 2 + p.2 ^ 2) +
                2 * (γ * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖γ‖ ^ 2 : ℝ) : ℂ) / 2).re) *
              ((3 : ℝ) ^ (2 * n) * (2 * Cx + ‖γ‖ ^ (2 * n)) *
                Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) / (Nat.factorial n : ℝ) := by
              gcongr
          _ = ((3 : ℝ) ^ (2 * n) * (2 * Cx + ‖γ‖ ^ (2 * n)) / (Nat.factorial n : ℝ)) *
              (Real.exp (-(p.1 ^ 2 + p.2 ^ 2) +
                2 * (γ * ((p.1 : ℂ) + (p.2 : ℂ) * I) - ((‖γ‖ ^ 2 : ℝ) : ℂ) / 2).re) *
                Real.exp ((1 / 4 : ℝ) * (p.1 ^ 2 + p.2 ^ 2))) := by ring
          _ ≤ ((3 : ℝ) ^ (2 * n) * (2 * Cx + ‖γ‖ ^ (2 * n)) / (Nat.factorial n : ℝ)) *
              (Real.exp (3 * ‖γ‖ ^ 2) *
                (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2))) := by
              gcongr
          _ = M1 * (Real.exp (-(1 / 2 : ℝ) * p.1 ^ 2) * Real.exp (-(1 / 2 : ℝ) * p.2 ^ 2)) := by
              simp only [M1]; ring
      obtain ⟨C, _, hC⟩ := hdom
      exact (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mul_prod
        (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2))).const_mul C).mono'
        (by unfold displacedFockStellar; fun_prop)
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (by positivity)]; exact hC p)
    have hself_norm : ∀ γ : ℂ,
        ∫ p : ℝ × ℝ,
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 = Real.pi := by
      intro γ
      have h1 := displacedFock_sbInner1_eq_laguerre n γ γ
      have hL0 : laguerreEval n 0 = 1 := by
        unfold laguerreEval; rw [Finset.sum_range_succ']; simp [Finset.sum_eq_zero]
      have him0 : (starRingEnd ℂ γ * γ).im = 0 := by
        simp [mul_im, conj_re, conj_im]; ring
      rw [sub_self, norm_zero, zero_pow two_ne_zero, him0, hL0] at h1
      simp only [ofReal_zero, neg_zero, zero_div, mul_zero, add_zero, Complex.exp_zero,
        ofReal_one, mul_one] at h1
      unfold sbInner1 at h1
      have hre : (∫ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
            displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)) = (Real.pi : ℂ) := by
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
        have hmul : (Real.pi : ℂ) * ((1 / (Real.pi : ℂ)) *
            ∫ p : ℝ × ℝ,
              Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
                starRingEnd ℂ (displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
                displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)) = (Real.pi : ℂ) * 1 :=
          congrArg ((Real.pi : ℂ) * ·) h1
        rw [← mul_assoc, mul_one_div_cancel hpi_ne, one_mul, mul_one] at hmul
        exact hmul
      have hpt : ∀ p : ℝ × ℝ,
          Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
            starRingEnd ℂ (displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
            displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I) =
          Complex.ofRealCLM (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) := by
        intro p
        change _ = ((Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖displacedFockStellar n γ ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
        rw [mul_assoc, mul_comm (starRingEnd ℂ _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
          ofReal_mul, Complex.ofReal_exp]
        push_cast; rfl
      simp_rw [hpt] at hre
      rw [Complex.ofRealCLM.integral_comp_comm (hint_self γ)] at hre
      exact Complex.ofReal_injective hre
    -- Pointwise AM-GM bound on the integrand
    have hpt_amgm : ∀ p : ℝ × ℝ,
        ‖Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          starRingEnd ℂ (displacedFockStellar n α ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
          displacedFockStellar n β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ≤
        (1 / 2 : ℝ) * (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖displacedFockStellar n α ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 +
          Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
            ‖displacedFockStellar n β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) := by
      intro p
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_conj]
      have hre : (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)).re = -(p.1 ^ 2 + p.2 ^ 2) := by
        simp [← Complex.ofReal_pow]
      rw [hre]
      have hexp_nn : 0 ≤ Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := (Real.exp_pos _).le
      nlinarith [sq_nonneg (‖displacedFockStellar n α ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ -
        ‖displacedFockStellar n β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖)]
    have hint_cross : Integrable (fun p : ℝ × ℝ =>
        ‖Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
          starRingEnd ℂ (displacedFockStellar n α ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
          displacedFockStellar n β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖) :=
      (((hint_self α).add (hint_self β)).const_mul (1 / 2 : ℝ)).mono'
        (by unfold displacedFockStellar; fun_prop)
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt_amgm p)
    unfold sbInner1
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    calc (1 / Real.pi) *
          ‖∫ p : ℝ × ℝ,
            Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              starRingEnd ℂ (displacedFockStellar n α ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
              displacedFockStellar n β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖
        ≤ (1 / Real.pi) *
          ∫ p : ℝ × ℝ,
            ‖Complex.exp (-((p.1 : ℂ) ^ 2 + (p.2 : ℂ) ^ 2)) *
              starRingEnd ℂ (displacedFockStellar n α ((p.1 : ℂ) + (p.2 : ℂ) * I)) *
              displacedFockStellar n β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
      _ ≤ (1 / Real.pi) *
          ∫ p : ℝ × ℝ,
            (1 / 2 : ℝ) * (Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
                ‖displacedFockStellar n α ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2 +
              Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) *
                ‖displacedFockStellar n β ((p.1 : ℂ) + (p.2 : ℂ) * I)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (integral_mono hint_cross (((hint_self α).add (hint_self β)).const_mul _) hpt_amgm)
            (by positivity)
      _ = (1 / Real.pi) * ((1 / 2 : ℝ) * (Real.pi + Real.pi)) := by
          rw [integral_const_mul, integral_add (hint_self α) (hint_self β),
            hself_norm α, hself_norm β]
      _ = 1 := by field_simp [Real.pi_ne_zero]; ring
  refine ⟨hself, hnonneg, ?_⟩
  unfold displacedFockKernel sbKernel1
  nlinarith [norm_nonneg (sbInner1 (displacedFockStellar n α) (displacedFockStellar n β))]

/-- **Appendix F.2 explicit table (`n = 0, 1, 2, 3`)**: Exact displaced Fock kernel closed forms
for the first four Fock states. -/
theorem displacedFockKernel_explicit_0_1_2_3 (α β : ℂ) :
    let u : ℝ := ‖α - β‖ ^ 2
    displacedFockKernel 0 α β = Real.exp (-u) ∧
    displacedFockKernel 1 α β = Real.exp (-u) * (u - 1) ^ 2 ∧
    displacedFockKernel 2 α β = (Real.exp (-u) / 4) * (2 - 4 * u + u ^ 2) ^ 2 ∧
    displacedFockKernel 3 α β = (Real.exp (-u) / 36) * (-6 + 18 * u - 9 * u ^ 2 + u ^ 3) ^ 2 := by
  intro u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [displacedFockKernel_eq_laguerre_sq]; unfold laguerreEval
    simp [u]
  · rw [displacedFockKernel_eq_laguerre_sq]; unfold laguerreEval
    simp [u, Finset.sum_range_succ]; ring
  · rw [displacedFockKernel_eq_laguerre_sq]; unfold laguerreEval
    simp [u, Finset.sum_range_succ, Nat.factorial]; ring
  · rw [displacedFockKernel_eq_laguerre_sq]; unfold laguerreEval
    simp [u, Finset.sum_range_succ, Nat.factorial]; ring

/-- Multi-mode tensor-product displaced Fock state kernel (separating multi-mode from single-mode
encodings per Intake Obligation 2). -/
noncomputable def displacedFockKernelMulti (m : ℕ) (n : Fin m → ℕ) (α β : Fin m → ℂ) : ℝ :=
  sbKernel m (productModeStellar m (fun k => displacedFockStellar (n k) (α k)))
    (productModeStellar m (fun k => displacedFockStellar (n k) (β k)))

theorem displacedFockKernelMulti_eq_prod (m : ℕ) (n : Fin m → ℕ) (α β : Fin m → ℂ) :
    displacedFockKernelMulti m n α β =
      ∏ k : Fin m, (Real.exp (-‖α k - β k‖ ^ 2) * (laguerreEval (n k) (‖α k - β k‖ ^ 2)) ^ 2) := by
  unfold displacedFockKernelMulti
  rw [sbKernel_productMode_eq_prod]
  refine Finset.prod_congr rfl fun k _ => displacedFockKernel_eq_laguerre_sq (n k) (α k) (β k)

/-! ### Part 3: Exact 2D integral = `π` (App. F.7 Eq. (153)) & Confirmed Erratum `e003` (App. F.6) -/

private lemma integrableOn_Ioi_pow_exp_neg_sq (d : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) (Set.Ioi 0) := by
  obtain ⟨C, _, hC⟩ := abs_pow_le_exp_mul_sq d (c := 1 / 2) (by norm_num)
  have hfull : Integrable (fun r : ℝ => r ^ d * Real.exp (-r ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C).mono'
      (by fun_prop)
      (Filter.Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
        calc |r| ^ d * Real.exp (-r ^ 2)
            ≤ (C * Real.exp ((1 / 2 : ℝ) * r ^ 2)) * Real.exp (-r ^ 2) :=
              mul_le_mul_of_nonneg_right (hC r) (Real.exp_pos _).le
          _ = C * (Real.exp ((1 / 2 : ℝ) * r ^ 2) * Real.exp (-r ^ 2)) := by ring
          _ = C * Real.exp (-(1 / 2 : ℝ) * r ^ 2) := by rw [← Real.exp_add]; congr 2; ring)
  exact hfull.integrableOn

private lemma integral_Ioi_pow_odd_exp_neg_sq (m : ℕ) :
    ∫ r : ℝ in Set.Ioi 0, r ^ (2 * m + 1) * Real.exp (-r ^ 2) = (Nat.factorial m : ℝ) / 2 := by
  have hint : ∀ k : ℕ, IntegrableOn (fun r : ℝ => r ^ (2 * k + 1) * Real.exp (-r ^ 2)) (Set.Ioi 0) :=
    fun k => integrableOn_Ioi_pow_exp_neg_sq (2 * k + 1)
  induction m with
  | zero =>
    have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2))
          (r ^ (2 * 0 + 1) * Real.exp (-r ^ 2)) r := by
      intro r _
      have h1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * r) r := by
        convert (hasDerivAt_pow 2 r).neg using 1; ring
      convert (h1.exp.const_mul (-(1 / 2 : ℝ))) using 1; ring
    have hc : Continuous (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2)) := by fun_prop
    have htop : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * Real.exp (-t ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun t : ℝ => Real.exp (-t ^ 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop two_ne_zero))
      simpa using this.const_mul (-(1 / 2 : ℝ))
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hderiv (hint 0) htop
    simpa using hval
  | succ k ih =>
    -- `d/dr (-(1/2) r^{2k+2} e^{-r^2}) = -(k+1) r^{2k+1} e^{-r^2} + r^{2k+3} e^{-r^2}`
    have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ (2 * k + 2) * Real.exp (-t ^ 2)))
          (r ^ (2 * (k + 1) + 1) * Real.exp (-r ^ 2) -
            ((k + 1 : ℝ)) * (r ^ (2 * k + 1) * Real.exp (-r ^ 2))) r := by
      intro r _
      have hp : HasDerivAt (fun t : ℝ => t ^ (2 * k + 2)) ((2 * k + 2 : ℝ) * r ^ (2 * k + 1)) r := by
        convert hasDerivAt_pow (2 * k + 2) r using 1; push_cast; ring
      have he : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2)) (Real.exp (-r ^ 2) * (-2 * r)) r := by
        have h1 : HasDerivAt (fun t : ℝ => -t ^ 2) (-2 * r) r := by
          convert (hasDerivAt_pow 2 r).neg using 1; ring
        exact h1.exp
      convert ((hp.mul he).const_mul (-(1 / 2 : ℝ))) using 1
      have hpow : r ^ (2 * (k + 1) + 1) = r ^ (2 * k + 2) * r := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, pow_succ]
      rw [hpow]; ring
    have hc : Continuous (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ (2 * k + 2) * Real.exp (-t ^ 2))) := by
      fun_prop
    have htop : Tendsto (fun t : ℝ => -(1 / 2 : ℝ) * (t ^ (2 * k + 2) * Real.exp (-t ^ 2))) atTop (𝓝 0) := by
      obtain ⟨C, _, hC⟩ := abs_pow_le_exp_mul_sq (2 * k + 2) (c := 1 / 2) (by norm_num)
      refine squeeze_zero_norm' (a := fun t : ℝ => ((1 / 2 : ℝ) * C) * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (pow_nonneg ht _), abs_of_pos (Real.exp_pos _)]
        have h1 := hC t
        rw [abs_of_nonneg ht] at h1
        have h2 : t ^ (2 * k + 2) * Real.exp (-t ^ 2) ≤ C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
          calc t ^ (2 * k + 2) * Real.exp (-t ^ 2)
              ≤ (C * Real.exp ((1 / 2 : ℝ) * t ^ 2)) * Real.exp (-t ^ 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = C * (Real.exp ((1 / 2 : ℝ) * t ^ 2) * Real.exp (-t ^ 2)) := by ring
            _ = C * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by rw [← Real.exp_add]; congr 2; ring
        linarith
      · have he : Tendsto (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0))
        simpa using he.const_mul ((1 / 2 : ℝ) * C)
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt hderiv
      ((hint (k + 1)).sub ((hint k).const_mul _)) htop
    simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, sub_self] at hval
    rw [integral_sub (hint (k + 1)) ((hint k).const_mul _),
      integral_const_mul, ih] at hval
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    linarith

/-- Generalized alternating-binomial identity with arbitrary shift `c`:
`∑_{j=0}^n (-1)^j C(n, j) C(j + c, k) = if k = n then (-1)^n else 0` for all `k ≤ n` and `c : ℕ`. -/
private lemma alternating_choose_mul_choose_shift :
    ∀ (n k c : ℕ), k ≤ n →
      (∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ) * (Nat.choose (j + c) k : ℤ)) =
        if k = n then (-1 : ℤ) ^ n else 0 := by
  intro n
  induction n with
  | zero =>
    intro k c hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0; simp
  | succ m ih =>
    intro k c hk
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.zero_ne_add_one, ↓reduceIte]
      have hbin := add_pow (-1 : ℤ) (1 : ℤ) (m + 1)
      rw [neg_add_cancel, zero_pow (Nat.succ_ne_zero m)] at hbin
      simpa only [one_pow, mul_one, one_mul, mul_comm] using hbin.symm
    | succ r =>
      have hpascal : ∀ j : ℕ, (Nat.choose (m + 1) (j + 1) : ℤ) =
          (Nat.choose m (j + 1) : ℤ) + (Nat.choose m j : ℤ) := fun j => by
        have h := Nat.choose_succ_succ' m j
        rw [add_comm (Nat.choose m j)] at h
        exact_mod_cast h
      have hstep :
          (∑ j ∈ range (m + 2), (-1 : ℤ) ^ j * (Nat.choose (m + 1) j : ℤ) *
            (Nat.choose (j + c) (r + 1) : ℤ)) =
          -(∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) *
            (Nat.choose (j + c) r : ℤ)) := by
        rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ j * (Nat.choose (m + 1) j : ℤ) *
          (Nat.choose (j + c) (r + 1) : ℤ)) (m + 1)]
        simp_rw [hpascal, mul_add, add_mul]
        rw [Finset.sum_add_distrib]
        have h1 :
            (∑ j ∈ range (m + 1), (-1 : ℤ) ^ (j + 1) * (Nat.choose m (j + 1) : ℤ) *
              (Nat.choose (j + 1 + c) (r + 1) : ℤ)) +
            (-1 : ℤ) ^ 0 * (Nat.choose (m + 1) 0 : ℤ) * (Nat.choose (0 + c) (r + 1) : ℤ) =
            ∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) *
              (Nat.choose (j + c) (r + 1) : ℤ) := by
          rw [Finset.sum_range_succ (fun j => (-1 : ℤ) ^ (j + 1) * (Nat.choose m (j + 1) : ℤ) *
            (Nat.choose (j + 1 + c) (r + 1) : ℤ)) m]
          simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, zero_mul, add_zero,
            pow_zero, Nat.choose_zero_right, zero_add, Nat.cast_one, one_mul]
          rw [Finset.sum_range_succ' (fun j => (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) *
            (Nat.choose (j + c) (r + 1) : ℤ)) m]
          simp
        have hcomb :
            ((∑ j ∈ range (m + 1), (-1 : ℤ) ^ (j + 1) * (Nat.choose m (j + 1) : ℤ) *
                (Nat.choose (j + 1 + c) (r + 1) : ℤ)) +
              (∑ j ∈ range (m + 1), (-1 : ℤ) ^ (j + 1) * (Nat.choose m j : ℤ) *
                (Nat.choose (j + 1 + c) (r + 1) : ℤ))) +
            (-1 : ℤ) ^ 0 * (Nat.choose (m + 1) 0 : ℤ) * (Nat.choose (0 + c) (r + 1) : ℤ) =
            (∑ j ∈ range (m + 1), (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) *
              (Nat.choose (j + c) (r + 1) : ℤ)) +
            (∑ j ∈ range (m + 1), (-1 : ℤ) ^ (j + 1) * (Nat.choose m j : ℤ) *
              (Nat.choose (j + 1 + c) (r + 1) : ℤ)) := by
          linear_combination h1
        rw [hcomb, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hp2 : (Nat.choose (j + 1 + c) (r + 1) : ℤ) =
            (Nat.choose (j + c) (r + 1) : ℤ) + (Nat.choose (j + c) r : ℤ) := by
          have : j + 1 + c = (j + c) + 1 := by omega
          rw [this]
          have h := Nat.choose_succ_succ' (j + c) r
          rw [add_comm (Nat.choose (j + c) r)] at h
          exact_mod_cast h
        rw [hp2, pow_succ']
        ring
      rw [hstep, ih r c (Nat.le_of_succ_le_succ hk)]
      by_cases hrm : r = m
      · subst hrm; simp [pow_succ']
      · simp [hrm]

/-- Combinatorial alternating-binomial identity underlying Appendix F.7 Eqs. (151)–(153):
`∑_{j=0}^n (-1)^j C(n, j) C(j + k, k) = if k = n then (-1)^n else 0` for `k ≤ n`. -/
private lemma alternating_choose_mul_choose (n k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ) * (Nat.choose (j + k) k : ℤ)) =
      if k = n then (-1 : ℤ) ^ n else 0 :=
  alternating_choose_mul_choose_shift n k k hk

/-- **Appendix F.7 Eq. (153)**: For every Fock number `n ∈ ℕ`, the 2D integral of the displaced
Fock state kernel over `ℝ^2` equals `π` identically. -/
theorem displacedFockKernel_integral_eq_pi (n : ℕ) :
    ∫ p : ℝ × ℝ, displacedFockKernel n ((p.1 : ℂ) + (p.2 : ℂ) * I) 0 = Real.pi := by
  -- Rewrite integrand as `exp(-(x^2 + y^2)) * (laguerreEval n (x^2 + y^2))^2`
  have hrew : (fun p : ℝ × ℝ => displacedFockKernel n ((p.1 : ℂ) + (p.2 : ℂ) * I) 0) =
      (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) * (laguerreEval n (p.1 ^ 2 + p.2 ^ 2)) ^ 2) := by
    ext p
    rw [displacedFockKernel_eq_laguerre_sq, sub_zero, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    congr 1
    · congr 1; ring
    · congr 1; congr 1; ring
  rw [hrew, ← integral_comp_polarCoord_symm]
  -- Simplify `(r cos θ)^2 + (r sin θ)^2 = r^2`
  have hpolar : ∀ q : ℝ × ℝ,
      q.1 • (Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)) *
        (laguerreEval n ((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)) ^ 2) =
      (q.1 * Real.exp (-q.1 ^ 2) * (laguerreEval n (q.1 ^ 2)) ^ 2) * (1 : ℝ) := by
    intro q
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    have hcs : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
      have := Real.cos_sq_add_sin_sq q.2
      nlinarith
    rw [hcs]; ring
  have heq_target :
      ∫ q in polarCoord.target,
        q.1 • (Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)) *
          (laguerreEval n ((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2)) ^ 2) =
      (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2) * (laguerreEval n (r ^ 2)) ^ 2) *
        (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) := by
    rw [← setIntegral_prod_mul]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun q _ => hpolar q)
  rw [heq_target]
  have htheta : ∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      smul_eq_mul, mul_one]
    rw [Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]
    ring
  rw [htheta]
  -- Expand `(laguerreEval n (r^2))^2` and integrate term-by-term via `integral_Ioi_pow_odd_exp_neg_sq`
  have hexp_sq : ∀ r : ℝ,
      r * Real.exp (-r ^ 2) * (laguerreEval n (r ^ 2)) ^ 2 =
      ∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        (((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
         ((Nat.choose n k : ℝ) * (-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) *
        (r ^ (2 * (j + k) + 1) * Real.exp (-r ^ 2)) := by
    intro r
    unfold laguerreEval
    rw [pow_two (∑ j ∈ range (n + 1), _), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : r * ((r ^ 2) ^ j * (r ^ 2) ^ k) = r ^ (2 * (j + k) + 1) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_succ']
      congr 1; omega
    calc r * Real.exp (-r ^ 2) *
          ((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j * (r ^ 2) ^ j / (Nat.factorial j : ℝ) *
            ((Nat.choose n k : ℝ) * (-1 : ℝ) ^ k * (r ^ 2) ^ k / (Nat.factorial k : ℝ)))
        = (((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
           ((Nat.choose n k : ℝ) * (-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) *
          ((r * ((r ^ 2) ^ j * (r ^ 2) ^ k)) * Real.exp (-r ^ 2)) := by ring
      _ = _ := by rw [hpow]
  have hint_jk : ∀ j k : ℕ,
      IntegrableOn (fun r : ℝ => r ^ (2 * (j + k) + 1) * Real.exp (-r ^ 2)) (Set.Ioi 0) :=
    fun j k => integrableOn_Ioi_pow_exp_neg_sq (2 * (j + k) + 1)
  simp_rw [hexp_sq]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hint_jk j k).const_mul _))]
  have hinner_sum :
      (∑ j ∈ range (n + 1),
        ∫ r in Set.Ioi (0 : ℝ),
          ∑ k ∈ range (n + 1),
            (((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
             ((Nat.choose n k : ℝ) * (-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) *
            (r ^ (2 * (j + k) + 1) * Real.exp (-r ^ 2))) =
      (1 / 2 : ℝ) *
        ((∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) *
          (∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ) *
            (Nat.choose (j + k) k : ℤ)) : ℤ) : ℝ) := by
    have h1 : ∀ j ∈ range (n + 1),
        (∫ r in Set.Ioi (0 : ℝ),
          ∑ k ∈ range (n + 1),
            (((Nat.choose n j : ℝ) * (-1 : ℝ) ^ j / (Nat.factorial j : ℝ)) *
             ((Nat.choose n k : ℝ) * (-1 : ℝ) ^ k / (Nat.factorial k : ℝ))) *
            (r ^ (2 * (j + k) + 1) * Real.exp (-r ^ 2))) =
        ∑ k ∈ range (n + 1),
          (1 / 2 : ℝ) * (((-1 : ℤ) ^ k * (Nat.choose n k : ℤ) *
            ((-1 : ℤ) ^ j * (Nat.choose n j : ℤ) * (Nat.choose (j + k) k : ℤ)) : ℤ) : ℝ) := by
      intro j _
      rw [integral_finsetSum _ (fun k _ => (hint_jk j k).const_mul _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, integral_Ioi_pow_odd_exp_neg_sq]
      have hch : (Nat.choose (j + k) k : ℝ) * (Nat.factorial k : ℝ) * (Nat.factorial j : ℝ) =
          (Nat.factorial (j + k) : ℝ) := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k j)
        rw [Nat.add_sub_cancel] at this
        exact_mod_cast this
      have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      push_cast
      field_simp [hfj, hfk]
      rw [← hch]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  rw [hinner_sum]
  have hcomb :
      (∑ k ∈ range (n + 1), (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) *
        (∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ) *
          (Nat.choose (j + k) k : ℤ))) = 1 := by
    have hinner_eq : ∀ k ∈ range (n + 1),
        (-1 : ℤ) ^ k * (Nat.choose n k : ℤ) *
          (∑ j ∈ range (n + 1), (-1 : ℤ) ^ j * (Nat.choose n j : ℤ) *
            (Nat.choose (j + k) k : ℤ)) =
        if k = n then 1 else 0 := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [alternating_choose_mul_choose n k hkn]
      by_cases h : k = n
      · subst h
        simp only [↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one, ← mul_pow]
        norm_num
      · simp [h]
    rw [Finset.sum_congr rfl hinner_eq]
    simp
  rw [hcomb]
  push_cast
  ring

/-- Paper's printed Appendix F.6 Eq. (143) formula for the 2D Fourier transform of a radial
degree-`4n` Gaussian-polynomial kernel `e^{-|s|^2} ∑_{j=0}^{2n} a_j |s|^{2j}` (missing a
factor of `2π` dropped between lines 1 and 2 of Eq. (142)). -/
noncomputable def printedEq143Fourier (n : ℕ) (a : ℕ → ℝ) (ω : ℝ) : ℝ :=
  (Real.exp (-ω ^ 2 / 4) / (4 * Real.pi)) *
    ∑ j ∈ range (2 * n + 1), (Nat.factorial j : ℝ) ^ 2 * a j *
      ∑ l ∈ range (j + 1),
        (-1 : ℝ) ^ l / ((Nat.factorial l : ℝ) ^ 2 * (Nat.factorial (j - l) : ℝ)) *
        (ω / 2) ^ (2 * l)

/-- Exact 2D Fourier transform `(1 / (2π)) ∫_{ℝ^2} e^{i (s₁ ω₁ + s₂ ω₂)} k_D(0)(s, 0) ds`
for the `n = 0` Gaussian kernel: equals `(1 / 2) e^{-(ω₁^2 + ω₂^2)/4}` (NOT `(1/(4π)) e^{-|ω|^2/4}`). -/
theorem displacedFockKernel_n0_fourier2d (ω₁ ω₂ : ℝ) :
    (1 / (2 * (Real.pi : ℂ))) *
      ∫ s : ℝ × ℝ,
        Complex.exp (I * ((s.1 : ℂ) * (ω₁ : ℂ) + (s.2 : ℂ) * (ω₂ : ℂ))) *
          (displacedFockKernel 0 ((s.1 : ℂ) + (s.2 : ℂ) * I) 0 : ℂ) =
    (((1 / 2 : ℝ) * Real.exp (-(ω₁ ^ 2 + ω₂ ^ 2) / 4) : ℝ) : ℂ) := by
  have hsplit : ∀ s : ℝ × ℝ,
      Complex.exp (I * ((s.1 : ℂ) * (ω₁ : ℂ) + (s.2 : ℂ) * (ω₂ : ℂ))) *
        (displacedFockKernel 0 ((s.1 : ℂ) + (s.2 : ℂ) * I) 0 : ℂ) =
      (Complex.exp (I * (ω₁ : ℂ) * (s.1 : ℂ)) * Complex.exp (-(1 : ℂ) * (s.1 : ℂ) ^ 2)) *
      (Complex.exp (I * (ω₂ : ℂ) * (s.2 : ℂ)) * Complex.exp (-(1 : ℂ) * (s.2 : ℂ) ^ 2)) := by
    intro s
    have hk0 := (displacedFockKernel_explicit_0_1_2_3 ((s.1 : ℂ) + (s.2 : ℂ) * I) 0).1
    rw [hk0, sub_zero, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, add_zero, zero_add, sub_zero]
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hsplit]
  rw [Measure.volume_eq_prod,
    integral_prod_mul (f := fun x : ℝ => Complex.exp (I * (ω₁ : ℂ) * (x : ℂ)) * Complex.exp (-(1 : ℂ) * (x : ℂ) ^ 2))
      (g := fun y : ℝ => Complex.exp (I * (ω₂ : ℂ) * (y : ℂ)) * Complex.exp (-(1 : ℂ) * (y : ℂ) ^ 2)),
    fourierIntegral_gaussian (by simp : 0 < (1 : ℂ).re) (ω₁ : ℂ),
    fourierIntegral_gaussian (by simp : 0 < (1 : ℂ).re) (ω₂ : ℂ)]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsq : ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) = (Real.pi : ℂ) := by
    rw [div_one, ← Complex.cpow_add _ _ hpi_ne]; norm_num
  calc 1 / (2 * (Real.pi : ℂ)) *
        (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp (-(ω₁ : ℂ) ^ 2 / (4 * 1)) *
          (((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * Complex.exp (-(ω₂ : ℂ) ^ 2 / (4 * 1))))
      = (1 / (2 * (Real.pi : ℂ))) *
        ((((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ) * ((Real.pi : ℂ) / 1) ^ (1 / 2 : ℂ)) *
          (Complex.exp (-(ω₁ : ℂ) ^ 2 / (4 * 1)) * Complex.exp (-(ω₂ : ℂ) ^ 2 / (4 * 1)))) := by ring
    _ = (((1 / 2 : ℝ) * Real.exp (-(ω₁ ^ 2 + ω₂ ^ 2) / 4) : ℝ) : ℂ) := by
        rw [hsq, ← Complex.exp_add, ofReal_mul, Complex.ofReal_exp]
        have hexp : -(ω₁ : ℂ) ^ 2 / (4 * 1) + -(ω₂ : ℂ) ^ 2 / (4 * 1) =
            ((-(ω₁ ^ 2 + ω₂ ^ 2) / 4 : ℝ) : ℂ) := by push_cast; ring
        rw [hexp]; push_cast; field_simp [hpi_ne]

/-- Exact 2D Fourier transform of the displaced Fock kernel at `ω = 0` for EVERY `n ∈ ℕ`:
by Eq. (153) (`∫ k_D = π`), `(1 / (2π)) ∫ k_D = 1 / 2` identically. -/
theorem displacedFockKernel_fourier2d_at_zero (n : ℕ) :
    (1 / (2 * Real.pi)) *
      ∫ s : ℝ × ℝ, displacedFockKernel n ((s.1 : ℂ) + (s.2 : ℂ) * I) 0 = 1 / 2 := by
  rw [displacedFockKernel_integral_eq_pi]
  field_simp [Real.pi_ne_zero]

/-- **Confirmed Erratum `e003` (Appendix F.6 Eqs. (142)–(143), p. 44)**:
Between lines 1 and 2 of Eq. (142), the angular integral `∫_0^{2π} e^{i s ω cos θ} dθ = 2π J_0(ω s)`
loses its factor of `2π`, causing Eq. (143) to be `1/(2π)` times the true 2D Fourier transform.
At `n = 0` (`a_0 = 1`) and any `ω = (ω₁, ω₂)`, the exact 2D Fourier transform is
`(1/2) exp(-|ω|^2/4)` (equaling `1/2` at `ω = 0`, forced for ALL `n` by Eq. (153)), whereas
printed Eq. (143) yields `(1/(4π)) exp(-|ω|^2/4)` (`1/(4π) ≠ 1/2` at `ω = 0`). Restoring the
factor `2π` recovers the exact Fourier transform and preserves the qualitative characteristic-kernel
conclusion (Gaussian times degree-`4n` polynomial). -/
theorem erratum_e003_fourier_missing_2pi (ω : ℝ) :
    let a0 : ℕ → ℝ := fun j => if j = 0 then 1 else 0
    printedEq143Fourier 0 a0 ω = Real.exp (-ω ^ 2 / 4) / (4 * Real.pi) ∧
    (2 * Real.pi) * printedEq143Fourier 0 a0 ω = (1 / 2 : ℝ) * Real.exp (-ω ^ 2 / 4) ∧
    printedEq143Fourier 0 a0 0 ≠
      (1 / (2 * Real.pi)) * ∫ s : ℝ × ℝ, displacedFockKernel 0 ((s.1 : ℂ) + (s.2 : ℂ) * I) 0 := by
  intro a0
  have hpr : ∀ t : ℝ, printedEq143Fourier 0 a0 t = Real.exp (-t ^ 2 / 4) / (4 * Real.pi) := by
    intro t
    unfold printedEq143Fourier
    simp [a0]
  refine ⟨hpr ω, ?_, ?_⟩
  · rw [hpr ω]; field_simp [Real.pi_ne_zero]; ring
  · rw [hpr 0, displacedFockKernel_fourier2d_at_zero 0]
    simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
    intro h
    have hpi : Real.pi = 1 / 2 := by
      have hne : (4 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp [hne] at h
      linarith
    linarith [Real.two_le_pi]

/-! ### Part 4: Infinite stellar-rank approximation error transfer (§4 Eqs. (34)–(37), App. E) -/

/-- Pure-state trace distance `T(|ψ⟩⟨ψ|, |ϕ⟩⟨ϕ|) = √(1 - |⟨ψ | ϕ⟩|^2)` (Eqs. (35), (99)). -/
noncomputable def pureTraceDist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ ϕ : H) : ℝ :=
  Real.sqrt (1 - ‖inner ℂ ψ ϕ‖ ^ 2)

/-- **Appendix E Eqs. (100)–(102)**: Phase alignment — for any two vectors `ψ, F` in a complex
Hilbert space, there exists a unit phase `u ∈ ℂ` (`‖u‖ = 1`) such that
`⟨ψ | u • F⟩ = ‖⟨ψ | F⟩‖`. -/
theorem phaseAligned_inner_eq_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ F : H) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ inner ℂ ψ (u • F) = (‖inner ℂ ψ F‖ : ℂ) := by
  by_cases h0 : inner ℂ ψ F = 0
  · refine ⟨1, norm_one, ?_⟩
    simp [h0]
  · set c : ℂ := inner ℂ ψ F
    have hc_norm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr h0
    refine ⟨(‖c‖ : ℂ) / c, ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg c),
        div_self hc_norm]
    · rw [inner_smul_right]
      change ((‖c‖ : ℂ) / c) * c = (‖c‖ : ℂ)
      exact div_mul_cancel₀ _ h0

/-- **Appendix E Eq. (104)**: If unit vectors `ψ, F` satisfy `T(|ψ⟩⟨ψ|, |F⟩⟨F|) ≤ ε` (`ε ≥ 0`),
then for the phase-aligned vector `F̃ = u • F`, `‖ψ - F̃‖ ≤ √2 * ε`. -/
theorem norm_sub_phaseAligned_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ F : H} {u : ℂ} {ε : ℝ}
    (hψ : ‖ψ‖ = 1) (hF : ‖F‖ = 1) (hu : ‖u‖ = 1)
    (halign : inner ℂ ψ (u • F) = (‖inner ℂ ψ F‖ : ℂ))
    (hε : 0 ≤ ε) (htd : pureTraceDist ψ F ≤ ε) :
    ‖ψ - u • F‖ ≤ Real.sqrt 2 * ε := by
  have hcs : ‖inner ℂ ψ F‖ ≤ 1 := by
    calc ‖inner ℂ ψ F‖ ≤ ‖ψ‖ * ‖F‖ := norm_inner_le_norm ψ F
      _ = 1 := by rw [hψ, hF, mul_one]
  have h1m : 1 - ‖inner ℂ ψ F‖ ^ 2 ≤ ε ^ 2 := by
    have hnn : 0 ≤ 1 - ‖inner ℂ ψ F‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ ψ F)]
    have hsq : Real.sqrt (1 - ‖inner ℂ ψ F‖ ^ 2) ^ 2 ≤ ε ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) htd 2
    rwa [Real.sq_sqrt hnn] at hsq
  have hnorm_sq : ‖ψ - u • F‖ ^ 2 = 2 - 2 * ‖inner ℂ ψ F‖ := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hu, one_mul, hψ, hF, one_pow,
      halign, RCLike.re_to_complex, ofReal_re]
    ring
  have hle_sq : ‖ψ - u • F‖ ^ 2 ≤ (Real.sqrt 2 * ε) ^ 2 := by
    rw [hnorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hge : ‖inner ℂ ψ F‖ ^ 2 ≤ ‖inner ℂ ψ F‖ := by
      nlinarith [norm_nonneg (inner ℂ ψ F)]
    nlinarith
  have hrhs_nn : 0 ≤ Real.sqrt 2 * ε := by positivity
  nlinarith [norm_nonneg (ψ - u • F)]

/-- **Appendix E Eq. (117)**: Two-sided inner-product magnitude error transfer from pure-state
trace-distance approximations `T(ψ₁, F₁) ≤ ε₁` and `T(ψ₂, F₂) ≤ ε₂`. -/
theorem abs_norm_inner_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ₁ ψ₂ F₁ F₂ : H} {ε₁ ε₂ : ℝ}
    (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1) (hF₁ : ‖F₁‖ = 1) (hF₂ : ‖F₂‖ = 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (htd₁ : pureTraceDist ψ₁ F₁ ≤ ε₁) (htd₂ : pureTraceDist ψ₂ F₂ ≤ ε₂) :
    |‖inner ℂ ψ₁ ψ₂‖ - ‖inner ℂ F₁ F₂‖| ≤ Real.sqrt 2 * (ε₁ + ε₂) := by
  obtain ⟨u₁, hu₁, ha₁⟩ := phaseAligned_inner_eq_norm ψ₁ F₁
  obtain ⟨u₂, hu₂, ha₂⟩ := phaseAligned_inner_eq_norm ψ₂ F₂
  have hd₁ : ‖ψ₁ - u₁ • F₁‖ ≤ Real.sqrt 2 * ε₁ :=
    norm_sub_phaseAligned_le hψ₁ hF₁ hu₁ ha₁ hε₁ htd₁
  have hd₂ : ‖ψ₂ - u₂ • F₂‖ ≤ Real.sqrt 2 * ε₂ :=
    norm_sub_phaseAligned_le hψ₂ hF₂ hu₂ ha₂ hε₂ htd₂
  have huF₁ : ‖u₁ • F₁‖ = 1 := by rw [norm_smul, hu₁, hF₁, mul_one]
  have hphase_eq : ‖inner ℂ (u₁ • F₁) (u₂ • F₂)‖ = ‖inner ℂ F₁ F₂‖ := by
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj, hu₁, hu₂,
      one_mul, one_mul]
  have h1 : |‖inner ℂ ψ₁ ψ₂‖ - ‖inner ℂ (u₁ • F₁) ψ₂‖| ≤ Real.sqrt 2 * ε₁ := by
    calc |‖inner ℂ ψ₁ ψ₂‖ - ‖inner ℂ (u₁ • F₁) ψ₂‖|
        ≤ ‖inner ℂ ψ₁ ψ₂ - inner ℂ (u₁ • F₁) ψ₂‖ := abs_norm_sub_norm_le _ _
      _ = ‖inner ℂ (ψ₁ - u₁ • F₁) ψ₂‖ := by rw [inner_sub_left]
      _ ≤ ‖ψ₁ - u₁ • F₁‖ * ‖ψ₂‖ := norm_inner_le_norm _ _
      _ = ‖ψ₁ - u₁ • F₁‖ := by rw [hψ₂, mul_one]
      _ ≤ Real.sqrt 2 * ε₁ := hd₁
  have h2 : |‖inner ℂ (u₁ • F₁) ψ₂‖ - ‖inner ℂ (u₁ • F₁) (u₂ • F₂)‖| ≤ Real.sqrt 2 * ε₂ := by
    calc |‖inner ℂ (u₁ • F₁) ψ₂‖ - ‖inner ℂ (u₁ • F₁) (u₂ • F₂)‖|
        ≤ ‖inner ℂ (u₁ • F₁) ψ₂ - inner ℂ (u₁ • F₁) (u₂ • F₂)‖ := abs_norm_sub_norm_le _ _
      _ = ‖inner ℂ (u₁ • F₁) (ψ₂ - u₂ • F₂)‖ := by rw [inner_sub_right]
      _ ≤ ‖u₁ • F₁‖ * ‖ψ₂ - u₂ • F₂‖ := norm_inner_le_norm _ _
      _ = ‖ψ₂ - u₂ • F₂‖ := by rw [huF₁, one_mul]
      _ ≤ Real.sqrt 2 * ε₂ := hd₂
  rw [hphase_eq] at h2
  have htri : |‖inner ℂ ψ₁ ψ₂‖ - ‖inner ℂ F₁ F₂‖| ≤
      |‖inner ℂ ψ₁ ψ₂‖ - ‖inner ℂ (u₁ • F₁) ψ₂‖| +
      |‖inner ℂ (u₁ • F₁) ψ₂‖ - ‖inner ℂ F₁ F₂‖| := abs_sub_le _ _ _
  linarith

/-- **Section 4 Eq. (37) & Appendix E Eqs. (121)–(122)**: Exact error transfer from pure-state
trace-distance approximations `T(ψ₁, F₁) ≤ ε₁`, `T(ψ₂, F₂) ≤ ε₂` to quantum kernel values
`|k(ψ₁, ψ₂) - k(F₁, F₂)| ≤ 2 √2 (ε₁ + ε₂) ≤ 4 √2 max(ε₁, ε₂)`. -/
theorem infinite_stellar_rank_kernel_approx_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ₁ ψ₂ F₁ F₂ : H} {ε₁ ε₂ : ℝ}
    (hψ₁ : ‖ψ₁‖ = 1) (hψ₂ : ‖ψ₂‖ = 1) (hF₁ : ‖F₁‖ = 1) (hF₂ : ‖F₂‖ = 1)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (htd₁ : pureTraceDist ψ₁ F₁ ≤ ε₁) (htd₂ : pureTraceDist ψ₂ F₂ ≤ ε₂) :
    |‖inner ℂ ψ₁ ψ₂‖ ^ 2 - ‖inner ℂ F₁ F₂‖ ^ 2| ≤ 2 * Real.sqrt 2 * (ε₁ + ε₂) ∧
    |‖inner ℂ ψ₁ ψ₂‖ ^ 2 - ‖inner ℂ F₁ F₂‖ ^ 2| ≤ 4 * Real.sqrt 2 * max ε₁ ε₂ := by
  have habs := abs_norm_inner_sub_le hψ₁ hψ₂ hF₁ hF₂ hε₁ hε₂ htd₁ htd₂
  have hcs₁ : ‖inner ℂ ψ₁ ψ₂‖ ≤ 1 := by
    calc ‖inner ℂ ψ₁ ψ₂‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hψ₁, hψ₂, mul_one]
  have hcs₂ : ‖inner ℂ F₁ F₂‖ ≤ 1 := by
    calc ‖inner ℂ F₁ F₂‖ ≤ ‖F₁‖ * ‖F₂‖ := norm_inner_le_norm _ _
      _ = 1 := by rw [hF₁, hF₂, mul_one]
  have hsum_le : ‖inner ℂ ψ₁ ψ₂‖ + ‖inner ℂ F₁ F₂‖ ≤ 2 := by linarith
  have hsum_nn : 0 ≤ ‖inner ℂ ψ₁ ψ₂‖ + ‖inner ℂ F₁ F₂‖ := by positivity
  have hbound1 : |‖inner ℂ ψ₁ ψ₂‖ ^ 2 - ‖inner ℂ F₁ F₂‖ ^ 2| ≤ 2 * Real.sqrt 2 * (ε₁ + ε₂) := by
    have hfac : ‖inner ℂ ψ₁ ψ₂‖ ^ 2 - ‖inner ℂ F₁ F₂‖ ^ 2 =
        (‖inner ℂ ψ₁ ψ₂‖ - ‖inner ℂ F₁ F₂‖) * (‖inner ℂ ψ₁ ψ₂‖ + ‖inner ℂ F₁ F₂‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
    calc |‖inner ℂ ψ₁ ψ₂‖ - ‖inner ℂ F₁ F₂‖| * (‖inner ℂ ψ₁ ψ₂‖ + ‖inner ℂ F₁ F₂‖)
        ≤ (Real.sqrt 2 * (ε₁ + ε₂)) * 2 :=
          mul_le_mul habs hsum_le hsum_nn (by positivity)
      _ = 2 * Real.sqrt 2 * (ε₁ + ε₂) := by ring
  refine ⟨hbound1, ?_⟩
  have hmax : ε₁ + ε₂ ≤ 2 * max ε₁ ε₂ := by linarith [le_max_left ε₁ ε₂, le_max_right ε₁ ε₂]
  have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- **Topology & uniform approximation transfer (Intake Obligation 3)**:
Pointwise trace-distance convergence `T(ψ(x), F_N(x)) ≤ ε_N(x)` transfers pointwise to kernel
values; if the trace-distance error bound `ε_N` is uniform across `X` and `ε_N → 0`, then the
finite-rank kernel converges uniformly on `X × X` at rate `≤ 4 √2 ε_N`. -/
theorem uniform_traceDist_approx_implies_uniform_kernel_approx
    {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ : X → H) (F : ℕ → X → H) (ε : ℕ → ℝ)
    (hψ : ∀ x, ‖ψ x‖ = 1) (hF : ∀ N x, ‖F N x‖ = 1)
    (hε_nn : ∀ N, 0 ≤ ε N)
    (happrox : ∀ N x, pureTraceDist (ψ x) (F N x) ≤ ε N)
    (htend : Tendsto ε atTop (𝓝 0)) :
    (∀ N x₁ x₂,
      |‖inner ℂ (ψ x₁) (ψ x₂)‖ ^ 2 - ‖inner ℂ (F N x₁) (F N x₂)‖ ^ 2| ≤
        4 * Real.sqrt 2 * ε N) ∧
    ∀ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x₁ x₂ : X,
      |‖inner ℂ (ψ x₁) (ψ x₂)‖ ^ 2 - ‖inner ℂ (F N x₁) (F N x₂)‖ ^ 2| < δ := by
  have hrate : ∀ N x₁ x₂,
      |‖inner ℂ (ψ x₁) (ψ x₂)‖ ^ 2 - ‖inner ℂ (F N x₁) (F N x₂)‖ ^ 2| ≤
        4 * Real.sqrt 2 * ε N := by
    intro N x₁ x₂
    have h := (infinite_stellar_rank_kernel_approx_bound
      (hψ x₁) (hψ x₂) (hF N x₁) (hF N x₂) (hε_nn N) (hε_nn N)
      (happrox N x₁) (happrox N x₂)).2
    simpa [max_self] using h
  refine ⟨hrate, fun δ hδ => ?_⟩
  have h4pos : 0 < 4 * Real.sqrt 2 := by positivity
  have hball : ∀ᶠ N in atTop, ε N < δ / (4 * Real.sqrt 2) := by
    have hlim := Metric.tendsto_atTop.mp htend (δ / (4 * Real.sqrt 2)) (div_pos hδ h4pos)
    obtain ⟨N₀, hN₀⟩ := hlim
    refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN => ?_⟩
    have := hN₀ N hN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn N)] at this
    exact this
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hball
  refine ⟨N₀, fun N hN x₁ x₂ => ?_⟩
  have h1 := hrate N x₁ x₂
  have h2 := hN₀ N hN
  calc |‖inner ℂ (ψ x₁) (ψ x₂)‖ ^ 2 - ‖inner ℂ (F N x₁) (F N x₂)‖ ^ 2|
      ≤ 4 * Real.sqrt 2 * ε N := h1
    _ < 4 * Real.sqrt 2 * (δ / (4 * Real.sqrt 2)) := mul_lt_mul_of_pos_left h2 h4pos
    _ = δ := mul_div_cancel₀ δ h4pos.ne'

end QatlibQuantumMachineLearning.Papers.CVQKernelML24
