/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NLagrangeSpectrumMarkoffPointsMemNLagrangeSpectrumIff
import Mathlib.Tactic.NormNum.Prime

namespace MathlibExtTest.NumberTheory.NLagrangeSpectrumMarkoffPointsMemNLagrangeSpectrumIff

open MetaMathlibExt

example : Real.sqrt 5 ∈ nLagrangeSpectrum 5 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 5 (by decide)).1.mpr (by decide)

example : Real.sqrt 5 ∈ nLagrangeSpectrum 11 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 11 (by decide)).1.mpr (by decide)

example : Real.sqrt 5 ∈ nLagrangeSpectrum 19 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 19 (by decide)).1.mpr (by decide)

example : Real.sqrt 5 ∉ nLagrangeSpectrum 7 := by
  rw [(markoff_points_mem_nLagrangeSpectrum_iff 7 (by decide)).1]
  decide

example : 2 * Real.sqrt 2 ∈ nLagrangeSpectrum 2 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 2 (by decide)).2.1.mpr (by decide)

example : 2 * Real.sqrt 2 ∈ nLagrangeSpectrum 7 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 7 (by decide)).2.1.mpr (by decide)

example : 2 * Real.sqrt 2 ∈ nLagrangeSpectrum 17 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 17 (by decide)).2.1.mpr (by decide)

example : 2 * Real.sqrt 2 ∉ nLagrangeSpectrum 11 := by
  rw [(markoff_points_mem_nLagrangeSpectrum_iff 11 (by decide)).2.1]
  decide

example : Real.sqrt 221 / 5 ∈ nLagrangeSpectrum 43 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 43 (by decide)).2.2.1.mpr
    ⟨⟨2, by decide⟩, ⟨3, by decide⟩⟩

example : Real.sqrt 221 / 5 ∉ nLagrangeSpectrum 3 := by
  intro h
  have hs := ((markoff_points_mem_nLagrangeSpectrum_iff 3 (by decide)).2.2.1.mp h).2
  exact (by decide : ¬ ∃ r : ZMod 17, (3 : ZMod 17) = r * r) hs

example : Real.sqrt 1517 / 13 ∈ nLagrangeSpectrum 73 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 73 (by decide)).2.2.2.1.mpr
    ⟨⟨6, by decide⟩, ⟨14, by decide⟩⟩

example : Real.sqrt 1517 / 13 ∉ nLagrangeSpectrum 3 := by
  intro h
  have hs := ((markoff_points_mem_nLagrangeSpectrum_iff 3 (by decide)).2.2.2.1.mp h).2
  exact (by decide : ¬ ∃ r : ZMod 41, (3 : ZMod 41) = r * r) hs

example : Real.sqrt 7565 / 29 ∈ nLagrangeSpectrum 179 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 179 (by norm_num)).2.2.2.2.mpr
    ⟨⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩⟩

example : Real.sqrt 7565 / 29 ∈ nLagrangeSpectrum 89 :=
  (markoff_points_mem_nLagrangeSpectrum_iff 89 (by decide)).2.2.2.2.mpr
    ⟨⟨2, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩⟩

example : Real.sqrt 7565 / 29 ∉ nLagrangeSpectrum 5 := by
  intro h
  have hs := ((markoff_points_mem_nLagrangeSpectrum_iff 5 (by decide)).2.2.2.2.mp h).2.1
  exact (by decide : ¬ ∃ r : ZMod 17, (5 : ZMod 17) = r * r) hs

end MathlibExtTest.NumberTheory.NLagrangeSpectrumMarkoffPointsMemNLagrangeSpectrumIff
