module

public import Qatlib.Concepts.Information.Communication.QuditTeleport.TeleportCore.Transform
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# The Fourier decomposition of the padded coupon ensemble

The registers are ordered as in Nayak and Sinha, arXiv:2403.03295v1, §4.1.
The first register holds all coupon indices and the second holds all padding symbols.
-/

@[expose] public section

namespace QatlibQuantumMachineLearning.Papers.ProperQPAC24

open Matrix Finset
open scoped BigOperators
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.Reflection (outerProduct outerProduct_apply)
open Qatlib.Concepts.QuditTeleport.TeleportCore (zmodQFTGate zmodQFTGate_apply
  zmodQFTGate_mul_conjTranspose)

/-- Basis of the reordered coupon and padding registers of a batch of samples. -/
abbrev PadBasis (n p t : ℕ) := (Fin t → Fin n) × (Fin t → ZMod p)

/-- Product of the uniform single-sample amplitudes on an alphabet of size `k`. -/
noncomputable def copyAmplitude (k t : ℕ) : ℂ :=
  (Real.sqrt (k : ℝ) : ℂ)⁻¹ ^ t

/-- A single padded sample for coupon set `S` and padding function `f`. -/
noncomputable def paddedSample {n p : ℕ} [NeZero p]
    (S : Finset (Fin n)) (f : Fin n → ZMod p) (i : Fin n) (x : ZMod p) : ℂ :=
  if i ∈ S ∧ x = f i then copyAmplitude S.card 1 else 0

/-- The tensor power of a single padded sample, after collecting the two registers. -/
noncomputable def paddedCopies {n p t : ℕ} [NeZero p]
    (S : Finset (Fin n)) (f : Fin n → ZMod p) (a : PadBasis n p t) : ℂ :=
  ∏ r, paddedSample S f (a.1 r) (a.2 r)

/-- A tensor-power amplitude is constant on the graph of the padding function and zero
elsewhere. -/
theorem paddedCopies_apply {n p t : ℕ} [NeZero p]
    (S : Finset (Fin n)) (f : Fin n → ZMod p) (a : PadBasis n p t) :
    paddedCopies S f a =
      if (∀ r, a.1 r ∈ S) ∧ a.2 = f ∘ a.1 then copyAmplitude S.card t else 0 := by
  classical
  by_cases h : ∀ r, a.1 r ∈ S ∧ a.2 r = f (a.1 r)
  · have ha : (∀ r, a.1 r ∈ S) ∧ a.2 = f ∘ a.1 :=
      ⟨fun r => (h r).1, funext fun r => (h r).2⟩
    simp [paddedCopies, paddedSample, h, ha, copyAmplitude]
  · obtain ⟨r, hr⟩ := not_forall.mp h
    have ha : ¬ ((∀ r, a.1 r ∈ S) ∧ a.2 = f ∘ a.1) :=
      fun hh => hr ⟨hh.1 r, congrFun hh.2 r⟩
    rw [ite_eq_right ha, paddedCopies]
    exact Finset.prod_eq_zero (mem_univ r) (ite_eq_right hr)

/-- Average of the pure density matrices over the uniform padding function (Eq. 4.1). -/
noncomputable def paddedEnsemble {n p t : ℕ} [NeZero p] (S : Finset (Fin n)) :
    Matrix (PadBasis n p t) (PadBasis n p t) ℂ :=
  ((p : ℂ) ^ n)⁻¹ • ∑ f : Fin n → ZMod p, outerProduct (paddedCopies S f)

private theorem copyAmplitude_square (k t : ℕ) :
    copyAmplitude k t * starRingEnd ℂ (copyAmplitude k t) = ((k : ℂ) ^ t)⁻¹ := by
  have hroot : (Real.sqrt (k : ℝ) : ℂ) ^ 2 = (k : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg k), Complex.ofReal_natCast]
  simp only [copyAmplitude, map_pow, map_inv₀, Complex.conj_ofReal]
  rw [← mul_pow, ← mul_inv, ← pow_two, hroot, inv_pow]

private theorem sum_coupon_words {n t : ℕ} (S : Finset (Fin n)) (z : ℝ) :
    (∑ i : Fin t → Fin n, if ∀ r, i r ∈ S then z else 0) = (S.card : ℝ) ^ t * z := by
  classical
  have h (i : Fin t → Fin n) :
      (∏ r, if i r ∈ S then (1 : ℝ) else 0) = if ∀ r, i r ∈ S then 1 else 0 := by
    simp [Fintype.prod_ite_zero]
  calc
    _ = (∑ i : Fin t → Fin n, ∏ r, if i r ∈ S then (1 : ℝ) else 0) * z := by
      rw [Finset.sum_mul]
      simp_rw [h, ite_mul, one_mul, zero_mul]
    _ = _ := by
      rw [← Fintype.prod_sum (fun (_ : Fin t) (j : Fin n) => if j ∈ S then (1 : ℝ) else 0)]
      simp

/-- The tensor-power padded sample is normalized for every nonempty coupon set. -/
theorem normalized_paddedCopies {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (hS : S.Nonempty) (f : Fin n → ZMod p) :
    Normalized (paddedCopies (t := t) S f) := by
  classical
  have hscale : ‖copyAmplitude S.card t‖ ^ 2 = ((S.card : ℝ) ^ t)⁻¹ := by
    apply Complex.ofReal_injective
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, copyAmplitude_square]
    push_cast
    rfl
  have hk : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [Normalized, Fintype.sum_prod_type]
  simp only [paddedCopies_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2),
    norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simp_rw [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', mem_univ, ite_true,
    Finset.sum_const_zero]
  rw [sum_coupon_words, hscale, mul_inv_cancel₀ (pow_ne_zero t hk)]

/-- Entrywise expansion of the averaged sample density matrix in Eq. (4.1). -/
theorem paddedEnsemble_apply {n p t : ℕ} [NeZero p]
    (S : Finset (Fin n)) (a b : PadBasis n p t) :
    paddedEnsemble S a b =
      ((p : ℂ) ^ n)⁻¹ * ((S.card : ℂ) ^ t)⁻¹ *
        ∑ f : Fin n → ZMod p,
          if ((∀ r, a.1 r ∈ S) ∧ a.2 = f ∘ a.1) ∧
              ((∀ r, b.1 r ∈ S) ∧ b.2 = f ∘ b.1) then 1 else 0 := by
  classical
  simp only [paddedEnsemble, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    outerProduct_apply, paddedCopies_apply, mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  split_ifs <;> simp_all [copyAmplitude_square]

/-- The modulus-`p` total of the padding frequencies attached to each coupon (Eq. 4.4). -/
def modularSignature {n p t : ℕ} (a : PadBasis n p t) (q : Fin n) : ZMod p :=
  ∑ r, if a.1 r = q then a.2 r else 0

/-- A coupon absent from an index tuple has zero modular signature. -/
theorem modularSignature_eq_zero {n p t : ℕ} (a : PadBasis n p t) (q : Fin n)
    (hq : ∀ r, a.1 r ≠ q) : modularSignature a q = 0 := by
  simp [modularSignature, hq]

private theorem phase_eq_signature {n p t : ℕ} (a : PadBasis n p t)
    (f : Fin n → ZMod p) :
    (∑ r, f (a.1 r) * a.2 r) = ∑ q, f q * modularSignature a q := by
  classical
  simp only [modularSignature, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

private theorem stdChar_sum {p : ℕ} [NeZero p] {I : Type*} [Fintype I]
    (v : I → ZMod p) :
    ZMod.stdAddChar (∑ q, v q) = ∏ q, ZMod.stdAddChar (v q) := by
  classical
  exact congrArg Additive.toMul (map_sum (ZMod.stdAddChar (N := p)).toAddMonoidHom v univ)

private theorem padding_char_prod {p : ℕ} [NeZero p] {I : Type*} [Fintype I] [DecidableEq I]
    (s : I → ZMod p) :
    (∑ f : I → ZMod p, ZMod.stdAddChar (∑ q, f q * s q)) =
      if s = 0 then (p : ℂ) ^ Fintype.card I else 0 := by
  classical
  simp_rw [stdChar_sum]
  rw [← Fintype.prod_sum (fun q x => ZMod.stdAddChar (x * s q))]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  by_cases h : s = 0
  · subst s
    simp
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (mem_univ q) (by simp [show s q ≠ 0 from hq])

/-- The uniform padding character sum is zero between different modular signatures (Eq. 4.3). -/
theorem padding_character_sum {n p t : ℕ} [NeZero p] (a b : PadBasis n p t) :
    (∑ f : Fin n → ZMod p,
      ZMod.stdAddChar ((∑ r, f (a.1 r) * a.2 r) - ∑ r, f (b.1 r) * b.2 r)) =
      if modularSignature a = modularSignature b then (p : ℂ) ^ n else 0 := by
  classical
  simp_rw [phase_eq_signature, ← Finset.sum_sub_distrib, ← mul_sub]
  simpa [Pi.sub_apply, sub_eq_zero] using
    (padding_char_prod (modularSignature a - modularSignature b))

/-- Identity on coupon indices and a copy of Qatlib's cyclic Fourier gate on each padding
coordinate. -/
noncomputable def paddingFourier {n p t : ℕ} [NeZero p] :
    Matrix (PadBasis n p t) (PadBasis n p t) ℂ :=
  fun a b => if a.1 = b.1 then ∏ r, zmodQFTGate (a.2 r) (b.2 r) else 0

/-- The registerwise Fourier matrix is unitary. -/
theorem paddingFourier_unitary {n p t : ℕ} [NeZero p] :
    paddingFourier (n := n) (p := p) (t := t) ∈ Matrix.unitaryGroup (PadBasis n p t) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  have hentry (x y : ZMod p) :
      (∑ z : ZMod p, zmodQFTGate x z * star (zmodQFTGate y z)) =
        if x = y then 1 else 0 := by
    have h := congrFun (congrFun (zmodQFTGate_mul_conjTranspose (NeZero.pos p)) x) y
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · by_cases h : a.1 = b.1
    · simp only [paddingFourier, Matrix.conjTranspose_apply, h.symm, ite_true,
        star_prod, ← Finset.prod_mul_distrib]
      rw [← Fintype.prod_sum (fun r z => zmodQFTGate (a.2 r) z * star (zmodQFTGate (b.2 r) z))]
      simp_rw [hentry]
      by_cases h₂ : a.2 = b.2
      · have hab : a = b := Prod.ext h h₂
        simp [Matrix.one_apply, hab]
      · obtain ⟨r, hr⟩ := Function.ne_iff.mp h₂
        have hab : a ≠ b := fun hab => h₂ (congrArg Prod.snd hab)
        rw [Matrix.one_apply, ite_eq_right hab]
        exact Finset.prod_eq_zero (mem_univ r) (ite_eq_right hr)
    · have hab : a ≠ b := fun hab => h (congrArg Prod.fst hab)
      rw [Matrix.one_apply, ite_eq_right hab]
      simp [paddingFourier, Matrix.conjTranspose_apply, Ne.symm h]
  · intro i _ hi
    exact Finset.sum_eq_zero fun x _ => by simp [paddingFourier, Ne.symm hi]
  · simp

/-- Fourier amplitudes of a padded sample batch, as used in Eq. (4.2). -/
theorem paddingFourier_mulVec_copies {n p t : ℕ} [NeZero p]
    (S : Finset (Fin n)) (f : Fin n → ZMod p) (a : PadBasis n p t) :
    (paddingFourier *ᵥ paddedCopies S f) a =
      if ∀ r, a.1 r ∈ S then
        copyAmplitude p t * copyAmplitude S.card t *
          ZMod.stdAddChar (∑ r, f (a.1 r) * a.2 r)
      else 0 := by
  classical
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a.1]
  · rw [Finset.sum_eq_single (f ∘ a.1)]
    · by_cases hS : ∀ r, a.1 r ∈ S
      · rw [paddedCopies_apply, ite_eq_left ⟨hS, rfl⟩, ite_eq_left hS]
        simp only [paddingFourier, ite_true, zmodQFTGate_apply, Finset.prod_mul_distrib,
          Finset.prod_const, card_univ, Fintype.card_fin, Function.comp_apply,
          copyAmplitude, stdChar_sum]
        simp_rw [mul_comm (a.2 _) (f (a.1 _))]
        ring
      · rw [paddedCopies_apply, ite_eq_right (fun h => hS h.1), mul_zero, ite_eq_right hS]
    · intro x _ hx
      simp [paddedCopies_apply, hx]
    · simp
  · intro i _ hi
    exact Finset.sum_eq_zero fun x _ => by simp [paddingFourier, Ne.symm hi]
  · simp

/-- The unnormalized indicator vector of a modular-signature block in Eq. (4.5). -/
noncomputable def signatureBlock {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    (s : Fin n → ZMod p) (a : PadBasis n p t) : ℂ :=
  if (∀ r, a.1 r ∈ S) ∧ modularSignature a = s then 1 else 0

/-- Distinct signature blocks have disjoint support and therefore zero inner product. -/
theorem signatureBlock_orthogonal {n p t : ℕ} [NeZero p] (S : Finset (Fin n))
    {s u : Fin n → ZMod p} (h : s ≠ u) :
    (∑ a : PadBasis n p t, starRingEnd ℂ (signatureBlock S s a) * signatureBlock S u a) = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : (∀ r, a.1 r ∈ S) ∧ modularSignature a = s
  · simp [signatureBlock, ha, h]
  · simp [signatureBlock, ha]

/-- The squared norms of all signature blocks sum to the number of allowed register pairs
in Eq. (4.6). -/
theorem signatureBlock_sum_norm_sq {n p t : ℕ} [NeZero p] (S : Finset (Fin n)) :
    (∑ s : Fin n → ZMod p, ∑ a : PadBasis n p t, ‖signatureBlock S s a‖ ^ 2) =
      (S.card : ℝ) ^ t * (p : ℝ) ^ t := by
  classical
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  simp only [signatureBlock, apply_ite (fun z : ℂ => ‖z‖ ^ 2),
    norm_one, one_pow, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simp_rw [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq, mem_univ, ite_true,
    Finset.sum_const_zero]
  simp only [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Nat.cast_pow, mul_one]
  exact sum_coupon_words S ((p : ℝ) ^ t)

private theorem outerProduct_mulVec_eq {I : Type*} [Fintype I]
    (W : Matrix I I ℂ) (ψ : I → ℂ) :
    outerProduct (W *ᵥ ψ) = W * outerProduct ψ * Wᴴ := by
  ext i j
  have star_eq (z : ℂ) : starRingEnd ℂ z = star z := rfl
  simp only [outerProduct_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_eq, star_sum, star_mul]
  rw [Finset.mul_sum]
  simp only [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem fourier_copies_outer_apply {n p t : ℕ} [NeZero p]
    (S : Finset (Fin n)) (f : Fin n → ZMod p) (a b : PadBasis n p t)
    (ha : ∀ r, a.1 r ∈ S) (hb : ∀ r, b.1 r ∈ S) :
    outerProduct (paddingFourier *ᵥ paddedCopies S f) a b =
      ((p : ℂ) ^ t)⁻¹ * ((S.card : ℂ) ^ t)⁻¹ *
        ZMod.stdAddChar ((∑ r, f (a.1 r) * a.2 r) - ∑ r, f (b.1 r) * b.2 r) := by
  simp only [outerProduct_apply, paddingFourier_mulVec_copies, ite_eq_left ha, ite_eq_left hb, map_mul]
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
    ← copyAmplitude_square p t, ← copyAmplitude_square S.card t]
  ring

/-- The Fourier-transformed density matrix has constant entries within each allowed signature
block and vanishing entries across distinct blocks. -/
theorem padded_fourier_entry {n p t : ℕ} [NeZero p]
    (S : Finset (Fin n)) (a b : PadBasis n p t) :
    (paddingFourier (p := p) (t := t) * paddedEnsemble S * paddingFourierᴴ :
      Matrix (PadBasis n p t) (PadBasis n p t) ℂ) a b =
      if (∀ r, a.1 r ∈ S) ∧ (∀ r, b.1 r ∈ S) ∧ modularSignature a = modularSignature b then
        ((p : ℂ) ^ t)⁻¹ * ((S.card : ℂ) ^ t)⁻¹
      else 0 := by
  classical
  simp only [paddedEnsemble, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
    ← outerProduct_mulVec_eq, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  by_cases ha : ∀ r, a.1 r ∈ S
  · by_cases hb : ∀ r, b.1 r ∈ S
    · simp only [iff_true_intro ha, iff_true_intro hb, true_and, fourier_copies_outer_apply S _ _ _ ha hb,
        ← Finset.mul_sum, padding_character_sum]
      by_cases h : modularSignature a = modularSignature b
      · have hp : (p : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne p))
        simp only [h, ite_true]
        calc
          _ = (((p : ℂ) ^ n)⁻¹ * (p : ℂ) ^ n) *
              (((p : ℂ) ^ t)⁻¹ * ((S.card : ℂ) ^ t)⁻¹) := by ring
          _ = _ := by rw [inv_mul_cancel₀ hp, one_mul]
      · simp [h]
    · simp [hb, outerProduct_apply, paddingFourier_mulVec_copies]
  · simp [ha, outerProduct_apply, paddingFourier_mulVec_copies]

/-- The ensemble becomes the orthogonal sum of the signature outer products in Eq. (4.5).
The two frequency registers in the selection condition are the row and column frequencies,
respectively, as follows from Eq. (4.3). -/
theorem padded_fourier_blocks {n p t : ℕ} [NeZero p] (S : Finset (Fin n)) :
    (paddingFourier : Matrix (PadBasis n p t) (PadBasis n p t) ℂ) *
        paddedEnsemble S * paddingFourierᴴ =
      (((p : ℂ) ^ t)⁻¹ * ((S.card : ℂ) ^ t)⁻¹) •
        ∑ s : Fin n → ZMod p, outerProduct (signatureBlock S s : PadBasis n p t → ℂ) := by
  classical
  ext a b
  simp only [padded_fourier_entry, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  by_cases ha : ∀ r, a.1 r ∈ S
  · by_cases hb : ∀ r, b.1 r ∈ S
    · simp only [iff_true_intro ha, iff_true_intro hb, true_and, outerProduct_apply,
        signatureBlock, apply_ite (starRingEnd ℂ), map_one, map_zero]
      rw [Finset.sum_eq_single (modularSignature a)]
      · simp [eq_comm]
      · intro s _ hs
        simp [Ne.symm hs]
      · simp
    · simp [hb, signatureBlock, outerProduct_apply]
  · simp [ha, signatureBlock, outerProduct_apply]

end QatlibQuantumMachineLearning.Papers.ProperQPAC24
