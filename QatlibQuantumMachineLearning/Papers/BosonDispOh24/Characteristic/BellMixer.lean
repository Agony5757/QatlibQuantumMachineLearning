/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/
module

public import Qatlib.Concepts.Query.Classes.CountingClasses.ClassTransport.LinearOpticsComplexityModelsDefs
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Balanced mixing in the continuous-variable Bell measurement

[BosonDispOh24], Supplement S2.C, Eq. (S67), sends two displacement amplitudes
to their normalized difference and sum before homodyne readout. This calculation
uses the passive mode matrix of a balanced beam splitter at zero relative phase.
It describes the amplitude action at the mixer.
-/

public section

namespace Qatlib.Papers.BosonDispOh24

open Qatlib.Concepts.CountingClasses.ClassTransport
open scoped Matrix

/-- The 50:50 beam splitter at zero relative phase implements the amplitude
change in the Bell measurement for any two complex displacement labels. -/
theorem bell_mixer_amplitudes (a b : ℂ) :
    loBeamSplitter 2 0 1 (Real.pi / 4) 0 *ᵥ ![a, b] =
      ![(a-b) / (Real.sqrt 2 : ℂ), (a+b) / (Real.sqrt 2 : ℂ)] := by
  have hreal := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hreal
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  ext i
  fin_cases i <;> simp [loBeamSplitter, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Real.sin_pi_div_four, Real.cos_pi_div_four] <;> field_simp [hn] <;>
    ring_nf <;> rw [hs] <;> ring

end Qatlib.Papers.BosonDispOh24
