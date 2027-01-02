/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.TumorEstrogenFatResistance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Tests of the well-posedness of the resistance-extended tumor–estrogen–fat model

The parameters are `l = 1 / 2` and `1` for all others, and the treatment factor is `1 / 2`. For
`l = 1 / 2` the power `Eˡ` is not Lipschitz at `E = 0`.

* From `(0, 0, 0, 1)`, the solution on `[0, ∞)` is `S = R = 0`, `E(t) = (1 - e⁻ᵗ) / 2`, `F = 1`.
* From `(1, 1, 0, 1)`, there is a solution, and two solutions agree on `[0, ∞)`.
-/

public section

open Set
open WantedExt.Biology.CancerGenomics.TumorEstrogenFatWanted

namespace DomainsTest.Biology.CancerGenomics.TumorEstrogenFatResistance

/-- The parameters `l = 1 / 2` and `1` for all others. -/
private noncomputable def P : ResistanceParams where
  k₁ := 1
  a₁ := 1
  m₁ := 1
  r := 1
  μ := 1
  α := 1
  k₂ := 1
  k₃ := 1
  a₂ := 1
  a₃ := 1
  m₂ := 1
  c := 1
  l := 1 / 2
  η := 1
  k₁_pos := one_pos
  a₁_pos := one_pos
  m₁_pos := one_pos
  r_pos := one_pos
  μ_pos := one_pos
  α_pos := one_pos
  k₂_pos := one_pos
  k₃_pos := one_pos
  a₂_pos := one_pos
  a₃_pos := one_pos
  m₂_pos := one_pos
  c_pos := one_pos
  l_pos := by norm_num
  η_pos := one_pos

/-- An explicit solution without tumor cells. -/
private lemma isResistanceSolution_tumorFree : IsResistanceSolution P (1 / 2) (fun _ => 0)
    (fun _ => 0) (fun t => (1 - Real.exp (-t)) / 2) (fun _ => 1) where
  deriv_sensitive t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)
  deriv_resistant t _ := by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : ℝ)
  deriv_estrogen t _ := by
    refine ((((hasDerivAt_neg t).exp.const_sub 1).div_const 2).congr_deriv ?_).hasDerivWithinAt
    simp only [P]
    ring
  deriv_fat t _ := by simpa [P] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (1 : ℝ)

/-- Every solution from `(0, 0, 0, 1)` has `E(t) = (1 - e⁻ᵗ) / 2` and no tumor cells for
`t ≥ 0`. -/
example (S R E F : ℝ → ℝ) (h : IsResistanceSolution P (1 / 2) S R E F) (hS : S 0 = 0)
    (hR : R 0 = 0) (hE : E 0 = 0) (hF : F 0 = 1) (t : ℝ) (ht : 0 ≤ t) :
    S t = 0 ∧ R t = 0 ∧ E t = (1 - Real.exp (-t)) / 2 ∧ F t = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := (isResistanceSolution_spec P (p := 1 / 2) (by norm_num) (by norm_num)
    le_rfl le_rfl le_rfl zero_le_one).2.1 S R E F _ _ _ _ h hS hR hE hF
    isResistanceSolution_tumorFree rfl rfl (by simp) rfl
  exact ⟨h1 ht, h2 ht, h3 ht, h4 ht⟩

/-- From `(1, 1, 0, 1)` there is a solution, and two solutions agree on `[0, ∞)`. -/
example : (∃ S R E F : ℝ → ℝ, IsResistanceSolution P (1 / 2) S R E F ∧
      S 0 = 1 ∧ R 0 = 1 ∧ E 0 = 0 ∧ F 0 = 1) ∧
    ∀ S R E F S' R' E' F' : ℝ → ℝ, IsResistanceSolution P (1 / 2) S R E F →
      S 0 = 1 → R 0 = 1 → E 0 = 0 → F 0 = 1 → IsResistanceSolution P (1 / 2) S' R' E' F' →
      S' 0 = 1 → R' 0 = 1 → E' 0 = 0 → F' 0 = 1 →
      EqOn S S' (Ici 0) ∧ EqOn R R' (Ici 0) ∧ EqOn E E' (Ici 0) ∧ EqOn F F' (Ici 0) := by
  obtain ⟨h1, h2, -⟩ := isResistanceSolution_spec P (p := 1 / 2) (by norm_num) (by norm_num)
    zero_le_one zero_le_one le_rfl zero_le_one
  exact ⟨h1, h2⟩

end DomainsTest.Biology.CancerGenomics.TumorEstrogenFatResistance
