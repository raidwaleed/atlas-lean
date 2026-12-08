/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.BuckleyLeverettCharacteristicsComplete
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.BuckleyLeverettCharacteristicsComplete

open Set WantedExt.Physics

/-- Positive nonzero test: linear fractional flow `f s = s`, porosity `φ = 2`, flux `q = 6`
(characteristic speed `3`), traveling wave `S t y = y - 3 * t`, and curve `x t = 1 + 3 * t` on
`T = univ` with `t₀ = 0` give `S 4 (x 4) = 1` and `x 4 = 13`. -/
theorem test_traveling_wave_characteristic :
    let S : ℝ → ℝ → ℝ := fun t y => y - 3 * t
    let x : ℝ → ℝ := fun t => 1 + 3 * t
    S 4 (x 4) = 1 ∧ x 4 = 13 := by
  have hS : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => p.2 - 3 * p.1) univ :=
    (contDiff_snd.sub (contDiff_const.mul contDiff_fst)).contDiffOn
  have hf : ContDiffOn ℝ 1 (fun s : ℝ => s) univ := contDiff_id.contDiffOn
  have hx : ContDiffOn ℝ 1 (fun t : ℝ => (1 : ℝ) + 3 * t) univ :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hPDE : ∀ p : ℝ × ℝ, p ∈ univ →
      (2 : ℝ) * deriv (fun τ => p.2 - 3 * τ) p.1 +
        deriv (fun y => (6 : ℝ) * (y - 3 * p.1)) p.2 = 0 := by
    intro p _
    have h1 : HasDerivAt (fun τ : ℝ => p.2 - 3 * τ) (-3) p.1 := by
      have hm : HasDerivAt (fun τ : ℝ => (3 : ℝ) * τ) 3 p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul (3 : ℝ)
      convert (hasDerivAt_const p.1 p.2).sub hm using 1
      norm_num
    have h2 : HasDerivAt (fun y : ℝ => (6 : ℝ) * (y - 3 * p.1)) 6 p.2 := by
      simpa using ((hasDerivAt_id p.2).sub_const (3 * p.1)).const_mul 6
    rw [h1.deriv, h2.deriv]
    norm_num
  have hchar : ∀ t ∈ (univ : Set ℝ),
      deriv (fun τ : ℝ => (1 : ℝ) + 3 * τ) t =
        (6 : ℝ) * deriv (fun s : ℝ => s) ((1 + 3 * t) - 3 * t) / 2 := by
    intro t _
    have h1 : HasDerivAt (fun τ : ℝ => (1 : ℝ) + 3 * τ) 3 t := by
      have hm : HasDerivAt (fun τ : ℝ => (3 : ℝ) * τ) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      convert (hasDerivAt_const t (1 : ℝ)).add hm using 1
      norm_num
    rw [h1.deriv, deriv_id'']
    norm_num
  have hmain := buckley_leverett_characteristics_before_shocks isOpen_univ isOpen_univ isOpen_univ
    isPreconnected_univ (mem_univ (0 : ℝ)) (by norm_num)
    (fun t y => y - 3 * t) (fun s => s) (fun t => 1 + 3 * t)
    hS (fun _ _ => mem_univ _) hf hPDE hx (fun _ _ => mem_univ _) hchar 4 (mem_univ 4)
  refine ⟨?_, ?_⟩
  · exact hmain.2.1.trans (by norm_num)
  · have h2 := hmain.2.2
    rw [deriv_id''] at h2
    exact h2.trans (by norm_num)

/-- Genuine negative boundary test: dropping `IsPreconnected T` on the disconnected open set
`T = Ioo (-2) (-1) ∪ Ioo 1 2` with `S t y = y`, `f = 0`, `q = 0`, `φ = 1`, `t₀ = -3 / 2`, and
locally constant `x t = if t < 0 then 0 else 5` preserves all other hypotheses yet
`S (3 / 2) (x (3 / 2)) = 5 ≠ 0 = S (-3 / 2) (x (-3 / 2))`. -/
theorem test_disconnected_time_domain_breaks_constancy :
    let T : Set ℝ := Ioo (-2) (-1) ∪ Ioo 1 2
    let S : ℝ → ℝ → ℝ := fun _ y => y
    let x : ℝ → ℝ := fun t => if t < 0 then 0 else 5
    IsOpen T ∧ (-3 / 2 : ℝ) ∈ T ∧ (3 / 2 : ℝ) ∈ T ∧
      ContDiffOn ℝ 1 x T ∧ (∀ t ∈ T, deriv x t = 0) ∧
      S (3 / 2) (x (3 / 2)) ≠ S (-3 / 2) (x (-3 / 2)) := by
  have hT : IsOpen (Ioo (-2 : ℝ) (-1) ∪ Ioo 1 2) := isOpen_Ioo.union isOpen_Ioo
  have hlt : ∀ t ∈ Ioo (-2 : ℝ) (-1), (fun τ : ℝ => if τ < 0 then (0 : ℝ) else 5) =ᶠ[nhds t]
      fun _ => (0 : ℝ) := by
    intro t ht
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    simp [show τ < 0 by linarith [hτ.2]]
  have hgt : ∀ t ∈ Ioo (1 : ℝ) 2, (fun τ : ℝ => if τ < 0 then (0 : ℝ) else 5) =ᶠ[nhds t]
      fun _ => (5 : ℝ) := by
    intro t ht
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    simp [show ¬ τ < 0 by linarith [hτ.1]]
  refine ⟨hT, Or.inl ⟨by norm_num, by norm_num⟩, Or.inr ⟨by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · intro t ht
    rcases ht with h1 | h2
    · exact ((contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hlt t h1)).contDiffWithinAt
    · exact ((contDiffAt_const (c := (5 : ℝ))).congr_of_eventuallyEq (hgt t h2)).contDiffWithinAt
  · intro t ht
    rcases ht with h1 | h2
    · rw [(hlt t h1).deriv_eq, deriv_const]
    · rw [(hgt t h2).deriv_eq, deriv_const]
  · norm_num

end DomainsTest.Physics.BuckleyLeverettCharacteristicsComplete
