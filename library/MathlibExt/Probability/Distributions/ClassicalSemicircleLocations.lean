/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Semicircle

/-!
# Classical semicircle eigenvalue locations

For a positive matrix size `N`, the classical locations `γ i` are the midpoint quantiles of the
semicircle law: the semicircle mass of `[-2, γ i]` is `(i + 1/2) / N`. They exist by the
intermediate value theorem, since the semicircle distribution function from `-2` is continuous,
vanishes at `-2` and equals `1` at `2`.

## Implementation notes

`classicalSemicircleLocations` realizes the wanted definition of that name, with its full name,
statement and docstring. The total mass `1` comes from
`ProbabilityTheory.integral_pow_two_mul_semicircleReal` at `k = 0`.
-/

@[expose] public section

open ProbabilityTheory

namespace MathlibExt.Probability.ClassicalSemicircleLocationsWanted

/-- **Classical semicircle eigenvalue locations.** For a positive matrix size `N`, the
locations are points `γ i` of `(-2, 2)`, each at its midpoint semicircle quantile: the
semicircle mass of `[-2, γ i]` is `(i.val + 1 / 2) / N`. The zero-based index `i : Fin N`
represents `k = i.val + 1`, so the level `(i.val + 1 / 2) / N` is `(k - 1 / 2) / N`.

Source: P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the
characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), 161–253,
Section 1.2, equation (1.6), https://doi.org/10.1007/s00039-025-00701-5. -/
noncomputable def classicalSemicircleLocations (N : ℕ) (hN : 1 ≤ N) :
    {γ : Fin N → ℝ // ∀ i : Fin N,
      γ i ∈ Set.Ioo (-2 : ℝ) 2 ∧
        (∫ x in (-2 : ℝ)..γ i, semicirclePDFReal x) = ((i.val : ℝ) + 1 / 2) / (N : ℝ)} :=
  have key : ∀ i : Fin N, ∃ γ ∈ Set.Ioo (-2 : ℝ) 2,
      (∫ x in (-2 : ℝ)..γ, semicirclePDFReal x) = ((i.val : ℝ) + 1 / 2) / (N : ℝ) := by
    intro i
    have htot : (∫ x in (-2 : ℝ)..2, semicirclePDFReal x) = 1 := by
      have h := integral_pow_two_mul_semicircleReal 0
      rw [integral_semicircleReal] at h
      simpa using h
    have hcont : Continuous fun y : ℝ ↦ ∫ x in (-2 : ℝ)..y, semicirclePDFReal x :=
      continuous_iff_continuousAt.2 fun y ↦
        (continuous_semicirclePDFReal.integral_hasStrictDerivAt (-2) y).hasDerivAt.continuousAt
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlt : (i.val : ℝ) + 1 / 2 < N := by
      have : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      linarith
    have hmem : ((i.val : ℝ) + 1 / 2) / (N : ℝ) ∈ Set.Ioo
        (∫ x in (-2 : ℝ)..(-2), semicirclePDFReal x) (∫ x in (-2 : ℝ)..2, semicirclePDFReal x) := by
      rw [intervalIntegral.integral_same, htot]
      exact ⟨by positivity, (div_lt_one hNpos).2 hlt⟩
    exact intermediate_value_Ioo (by norm_num) hcont.continuousOn hmem
  ⟨fun i ↦ (key i).choose, fun i ↦ (key i).choose_spec⟩

end MathlibExt.Probability.ClassicalSemicircleLocationsWanted
