/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumMachineLearning.Papers.AmpInvReqTang26.Reductions.HKOTSimpleTop
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# A continuous phase representative for the good tomography estimate

The good event of Proposition 2.2 in
[Haah, Kothari, O'Donnell, and Tang](https://arxiv.org/abs/2302.14066v2)
has a unique normalized top eigenvector with positive real overlap
with the input. The representative depends continuously on the good
operator and is equivariant under each isometry fixing the input.
This choice describes the output direction in the analysis.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open InnerProductSpace Set MeasureTheory
open scoped InnerProductSpace

namespace Qatlib.Papers.AmpInvReqTang26.Reductions

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Hermitian estimates in the open half-unit operator ball about the true pure projector. -/
abbrev HkotGoodOperator (ψ : E) :=
  {A : E →L[ℂ] E // A.IsSymmetric ∧ ‖A - rankOne ℂ ψ ψ‖ < 1 / 2}

/-- The unique positively aligned unit top direction on the good operator domain. -/
def hkotGoodTop (ψ : E) (hψ : ‖ψ‖ = 1) (A : HkotGoodOperator ψ) :
    Metric.sphere (0 : E) 1 :=
  let h := hkot_good_positive_top_unique A.val ψ A.property.1 hψ A.property.2
  ⟨Classical.choose h, by
    simpa only [Metric.mem_sphere, dist_zero_right] using (Classical.choose_spec h).1.1⟩

/-- The selected direction satisfies the closed normalized, phase and Rayleigh conditions. -/
theorem hkot_good_top_spec (ψ : E) (hψ : ‖ψ‖ = 1) (A : HkotGoodOperator ψ) :
    hkotPositiveTop A.val ψ (hkotGoodTop ψ hψ A : E) :=
  (Classical.choose_spec
    (hkot_good_positive_top_unique A.val ψ A.property.1 hψ A.property.2)).1

/-- A vector satisfying the same conditions is exactly the selected direction. -/
theorem hkot_good_top_eq_of_spec (ψ : E) (hψ : ‖ψ‖ = 1) (A : HkotGoodOperator ψ)
    (v : E) (hv : hkotPositiveTop A.val ψ v) :
    (hkotGoodTop ψ hψ A : E) = v :=
  ((Classical.choose_spec
    (hkot_good_positive_top_unique A.val ψ A.property.1 hψ A.property.2)).2 v hv).symm

/-- The selected phase has strictly positive overlap with the input and realizes the top
eigenvalue. -/
theorem hkot_good_top_positive (ψ : E) (hψ : ‖ψ‖ = 1) (A : HkotGoodOperator ψ) :
    0 < (inner ℂ ψ (hkotGoodTop ψ hψ A : E)).re ∧
    A.val (hkotGoodTop ψ hψ A : E) =
      ((inner ℂ (hkotGoodTop ψ hψ A : E) (A.val (hkotGoodTop ψ hψ A : E))).re : ℂ) •
        (hkotGoodTop ψ hψ A : E) := by
  let v : E := hkotGoodTop ψ hψ A
  obtain ⟨hv, him, hre, htop⟩ := hkot_good_top_spec ψ hψ A
  have heig := hkot_unit_maximizer_eigen A.val A.property.1 v hv htop
  have hn := hkot_good_top_overlap_ne_zero A.val ψ v _ hψ hv heig htop A.property.2
  refine ⟨lt_of_le_of_ne hre (Ne.symm ?_), heig⟩
  intro hx
  apply hn
  exact Complex.ext hx (by simpa using him)

/-- On the good domain the phase-aligned top eigenvector is continuous. The graph is
closed in the product with the compact unit sphere. -/
theorem hkot_good_top_continuous (ψ : E) (hψ : ‖ψ‖ = 1) :
    Continuous (hkotGoodTop ψ hψ) := by
  let : ProperSpace E := FiniteDimensional.proper_rclike ℂ E
  let : CompactSpace (Metric.sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  apply continuous_of_isClosed_graph
  let P := HkotGoodOperator ψ × Metric.sphere (0 : E) 1
  let op (p : P) : E →L[ℂ] E := p.1.val
  let v (p : P) : E := p.2.val
  have hop : Continuous op := continuous_subtype_val.comp continuous_fst
  have hv : Continuous v := continuous_subtype_val.comp continuous_snd
  let im0 : Set P := {p | (inner ℂ ψ (v p)).im = 0}
  let reN : Set P := {p | 0 ≤ (inner ℂ ψ (v p)).re}
  let maxQ : Set P := ⋂ w : Metric.sphere (0 : E) 1,
    {p | (inner ℂ w.val (op p w.val)).re ≤ (inner ℂ (v p) (op p (v p))).re}
  have him : IsClosed im0 :=
    isClosed_eq (Complex.continuous_im.comp (continuous_const.inner hv)) continuous_const
  have hre : IsClosed reN :=
    isClosed_le continuous_const (Complex.continuous_re.comp (continuous_const.inner hv))
  have hmax : IsClosed maxQ := by
    apply isClosed_iInter
    intro w
    have hw : Continuous (fun p => (inner ℂ w.val (op p w.val)).re) :=
      Complex.continuous_re.comp (continuous_const.inner (hop.clm_apply continuous_const))
    have hq : Continuous (fun p => (inner ℂ (v p) (op p (v p))).re) :=
      Complex.continuous_re.comp (hv.inner (hop.clm_apply hv))
    exact isClosed_le hw hq
  have heq : (hkotGoodTop ψ hψ).graph = im0 ∩ reN ∩ maxQ := by
    ext p
    rcases p with ⟨A, w⟩
    change (hkotGoodTop ψ hψ A = w) ↔ (A, w) ∈ im0 ∩ reN ∩ maxQ
    simp only [im0, reN, maxQ, mem_inter_iff, mem_iInter, op, v]
    have hw : ‖w.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using w.property
    constructor
    · intro he
      have hs := hkot_good_top_spec ψ hψ A
      rw [he] at hs
      exact ⟨⟨hs.2.1, hs.2.2.1⟩, fun u =>
        hs.2.2.2 u.val (by simpa only [Metric.mem_sphere, dist_zero_right] using u.property)⟩
    · rintro ⟨⟨hi, hr⟩, hq⟩
      apply Subtype.ext
      refine hkot_good_top_eq_of_spec ψ hψ A w.val ⟨hw, hi, hr, ?_⟩
      intro x hx
      exact hq ⟨x, by simpa only [Metric.mem_sphere, dist_zero_right]⟩
  rw [heq]
  exact (him.inter hre).inter hmax

/-- An isometry fixing the input rotates the selected positive-phase direction whenever
it conjugates the two good estimates. -/
theorem hkot_good_top_covariant (ψ : E) (hψ : ‖ψ‖ = 1)
    (A B : HkotGoodOperator ψ) (T : E ≃ₗᵢ[ℂ] E) (hfix : T ψ = ψ)
    (hrot : ∀ x, B.val (T x) = T (A.val x)) :
    (hkotGoodTop ψ hψ B : E) = T (hkotGoodTop ψ hψ A : E) := by
  let v : E := hkotGoodTop ψ hψ A
  obtain ⟨hv, him, hre, htop⟩ := hkot_good_top_spec ψ hψ A
  have hI : inner ℂ ψ (T v) = inner ℂ ψ v := by
    conv_lhs => rw [← hfix]
    exact T.inner_map_map ψ v
  apply hkot_good_top_eq_of_spec
  refine ⟨(T.norm_map v).trans hv, hI ▸ him, hI ▸ hre, ?_⟩
  intro w hw
  obtain ⟨x, rfl⟩ := T.surjective w
  rw [hrot, hrot, T.inner_map_map, T.inner_map_map]
  exact htop x ((T.norm_map x).symm.trans hw)

/-- In the corresponding Borel spaces the positively aligned vector is a measurable function
of a good estimated operator. -/
theorem hkot_good_top_measurable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace (E →L[ℂ] E)] [BorelSpace (E →L[ℂ] E)] (ψ : E) (hψ : ‖ψ‖ = 1) :
    Measurable (fun A : HkotGoodOperator ψ => (hkotGoodTop ψ hψ A : E)) :=
  (continuous_subtype_val.comp (hkot_good_top_continuous ψ hψ)).measurable

end

end Qatlib.Papers.AmpInvReqTang26.Reductions
