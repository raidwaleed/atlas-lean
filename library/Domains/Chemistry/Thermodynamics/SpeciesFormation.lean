/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Thermodynamics.TransformedGibbsEnergy
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Standard transformed Gibbs energy of formation of a species

At fixed pressure, temperature and ionic strength, `RT` is the product of the gas constant
and absolute temperature. The standard formation energies `g`, `gH` and `gMg` of the species
and free ions include the activity corrections at this ionic strength. The independent
variables pH and pMg are negative decimal logarithms of dimensionless concentrations.
The pH-only transform uses a zero magnesium count and needs no magnesium data.

## References

* [R. A. Alberty et al., *Recommendations for terminology and databases for biochemical
  thermodynamics* (2011, August 2010 author manuscript, §4 (4-7)–(4-9), §6 (6-1)–(6-5),
  §7 (7-12) and §14, list of symbols and note 2)][alberty2011terminology], with the
  magnesium sign corrected and, in the ionic-strength formula, the pH sign and the
  factor `RT` multiplying `α` corrected.
* [R. A. Alberty et al., *Recommendations for nomenclature and tables in biochemical
  thermodynamics* (1994, web version, §5 (60) and §5.3 (58))][alberty1994nomenclature].
-/

@[expose] public section

open Chemistry.Thermodynamics Chemistry.SolutionComposition

namespace Domains.Chemistry.Thermodynamics

noncomputable section

/-- Standard transformed formation energy subtracts the free-ion potentials at the specified
pH and pMg once per hydrogen and magnesium atom, respectively, from the standard value `g`. -/
def standardTransformedFormation (RT g gH gMg : ℝ) (nH nMg : ℕ) (pH pMg : ℝ) : ℝ :=
  g - nH * (gH - RT * Real.log 10 * pH) - nMg * (gMg - RT * Real.log 10 * pMg)

/-- Transformed formation energy at relative concentration `c` applies the same reservoir
shift to `g + RT * log c`, with `c > 0` physically and `Real.log` on all reals in Lean. -/
def transformedFormation (RT g gH gMg : ℝ) (nH nMg : ℕ) (pH pMg c : ℝ) : ℝ :=
  standardTransformedFormation RT (g + RT * Real.log c) gH gMg nH nMg pH pMg

variable (RT g gH gMg : ℝ) (nH nMg : ℕ) (pH pMg : ℝ)

/-- For a species without magnesium the standard transform is the pH-only shift. -/
theorem standardTransformedFormation_noMagnesium :
    standardTransformedFormation RT g gH gMg nH 0 pH pMg =
      g - nH * (gH - RT * Real.log 10 * pH) := by
  simp [standardTransformedFormation]

/-- The transformed formation energy differs from its standard value by `RT * log c`. -/
theorem transformedFormation_eq (c : ℝ) :
    transformedFormation RT g gH gMg nH nMg pH pMg c =
      standardTransformedFormation RT g gH gMg nH nMg pH pMg + RT * Real.log c := by
  unfold transformedFormation standardTransformedFormation
  ring

/-- For positive `RT` the standard formation transform is nondecreasing in each ion scale,
with respective slopes `RT * log 10` times the hydrogen and magnesium counts. -/
theorem standardTransformedFormation_derivatives (hRT : 0 < RT) :
    let E := standardTransformedFormation RT g gH gMg nH nMg
    (∀ x, HasDerivAt (fun y => E y pMg) (RT * Real.log 10 * nH) x) ∧
    (∀ x, HasDerivAt (E pH) (RT * Real.log 10 * nMg) x) ∧
    Monotone (fun x => E x pMg) ∧ Monotone (E pH) := by
  intro E
  have shift (a b x : ℝ) (n : ℕ) :
      HasDerivAt (fun y => a - n * (b - RT * Real.log 10 * y)) (RT * Real.log 10 * n) x := by
    simpa only [mul_one, mul_neg, neg_neg, mul_comm (n : ℝ) (RT * Real.log 10)] using!
      ((((hasDerivAt_id' x).const_mul (RT * Real.log 10)).const_sub b).const_mul
        (n : ℝ)).const_sub a
  have dh (x : ℝ) : HasDerivAt (fun y => E y pMg) (RT * Real.log 10 * nH) x :=
    (shift g gH x nH).sub_const (nMg * (gMg - RT * Real.log 10 * pMg))
  have dm (x : ℝ) : HasDerivAt (E pH) (RT * Real.log 10 * nMg) x :=
    shift (g - nH * (gH - RT * Real.log 10 * pH)) gMg x nMg
  have h := mul_pos hRT (Real.log_pos (by norm_num : (1 : ℝ) < 10))
  exact ⟨dh, dm, monotone_of_hasDerivAt_nonneg dh (fun _ => mul_nonneg h.le (Nat.cast_nonneg _)),
    monotone_of_hasDerivAt_nonneg dm (fun _ => mul_nonneg h.le (Nat.cast_nonneg _))⟩

/-- For positive `RT` the standard transform is constant in both scales exactly when both
atom counts vanish. -/
theorem standardTransformedFormation_constant_iff (hRT : 0 < RT) :
    let E := standardTransformedFormation RT g gH gMg nH nMg
    (∀ x y, E x y = E 0 0) ↔ nH = 0 ∧ nMg = 0 := by
  intro E
  constructor
  · intro h
    have hp := mul_pos hRT (Real.log_pos (by norm_num : (1 : ℝ) < 10))
    have ⟨dh, dm, _⟩ := standardTransformedFormation_derivatives RT g gH gMg nH nMg 0 0 hRT
    have hh : (fun x => E x 0) = fun _ => E 0 0 := funext fun x => h x 0
    have hm : E 0 = fun _ => E 0 0 := funext (h 0)
    have hz := (dh 0).unique (hh.symm ▸ hasDerivAt_const (0 : ℝ) (E 0 0) :
      HasDerivAt (fun x => E x 0) 0 0)
    have mz := (dm 0).unique (hm.symm ▸ hasDerivAt_const (0 : ℝ) (E 0 0) :
      HasDerivAt (E 0) 0 0)
    simpa [hp.ne'] using And.intro hz mz
  · rintro ⟨rfl, rfl⟩
    simp [E, standardTransformedFormation]

/-- At the specified free-ion concentrations the standard transforms are `RT * log 10`
times the respective ion scales, and both actual transforms vanish. -/
theorem transformedFormation_ions (cH cMg : ℝ) (hH : pH = -Real.logb 10 cH)
    (hMg : pMg = -Real.logb 10 cMg) :
    standardTransformedFormation RT gH gH gMg 1 0 pH pMg = RT * Real.log 10 * pH ∧
    standardTransformedFormation RT gMg gH gMg 0 1 pH pMg = RT * Real.log 10 * pMg ∧
    transformedFormation RT gH gH gMg 1 0 pH pMg cH = 0 ∧
    transformedFormation RT gMg gH gMg 0 1 pH pMg cMg = 0 := by
  have hlog := (Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  simp [transformedFormation, standardTransformedFormation, hH, hMg, Real.logb,
    mul_assoc, mul_div_cancel₀ _ hlog]

/-- In the pH-only extended Debye–Hückel model with positive `RT` and `α`, subtract
`z² * u I` from the zero-strength energy, where `u I = RT * α * √I / (1 + 1.6 * √I)` for
`I` in mol/L and the free proton has charge one and zero energy at zero strength (so its
standard value is `-u I`); the transform adds `nH * RT * log 10 * pH` and replaces `z²`
by `z² - nH`, giving independence of nonnegative ionic strength exactly when `z² = nH`. -/
theorem standardTransformedFormation_debyeHuckel (z : ℤ) (α : ℝ) (hRT : 0 < RT) (hα : 0 < α) :
    let u := fun I : ℝ => RT * α * Real.sqrt I / (1 + 1.6 * Real.sqrt I)
    let E := fun I => standardTransformedFormation RT (g - (z : ℝ) ^ 2 * u I) (-u I) 0 nH 0 pH 0
    (∀ I, E I = g + nH * RT * Real.log 10 * pH - ((z : ℝ) ^ 2 - nH) * u I) ∧
    ((∀ I ≥ 0, E I = E 0) ↔ (z : ℝ) ^ 2 = nH) := by
  intro u E
  have eqn (I : ℝ) : E I = g + nH * RT * Real.log 10 * pH - ((z : ℝ) ^ 2 - nH) * u I := by
    rw [show E I = _ from standardTransformedFormation_noMagnesium RT _ _ _ _ _ _]
    ring
  refine ⟨eqn, ?_⟩
  have hu : 0 < u 1 := by
    simp only [u, Real.sqrt_one, mul_one]
    exact div_pos (mul_pos hRT hα) (by norm_num)
  have hu0 : u 0 = 0 := by simp [u]
  constructor
  · intro h
    simpa [eqn, hu0, hu.ne', sub_eq_self, sub_eq_zero] using h 1 one_pos.le
  · intro h I _
    simp [eqn, h]

namespace BufferedState

variable {k : ℕ} (s : BufferedState k) (j : Fin k)

/-- If the molar potential of species `j` is `g` plus `RT` times the natural logarithm of its
molarity relative to 1 mol/L, its pH-only transformed potential is the transformed formation
energy with zero magnesium count at the state's own pH. -/
theorem transformedPotentialPH_eq_formation
    (h : s.molarPotential j = g + s.gasConstant * temp s.relation.S s.state *
      Real.log (molarity (s.moles j) s.state.2.1)) :
    s.transformedPotentialPH j = transformedFormation (s.gasConstant * temp s.relation.S s.state)
      g s.hydrogenStandard 0 (s.hydrogenCount j) 0 (s.ionScale s.hydrogen) 0
      (molarity (s.moles j) s.state.2.1) := by
  rw [transformedPotentialPH, h, transformedFormation, standardTransformedFormation_noMagnesium]
  rfl

/-- If the molar potential of species `j` is `g` plus `RT` times the natural logarithm of its
molarity relative to 1 mol/L, its transformed chemical potential equals the transformed
formation energy at the state's own pH and pMg. -/
theorem transformedChemPot_eq_formation (mg : s.Magnesium)
    (h : s.molarPotential j = g + s.gasConstant * temp s.relation.S s.state *
      Real.log (molarity (s.moles j) s.state.2.1)) :
    s.transformedChemPot mg j = transformedFormation (s.gasConstant * temp s.relation.S s.state)
      g s.hydrogenStandard mg.standard (s.hydrogenCount j) (mg.count j) (s.ionScale s.hydrogen)
      (s.ionScale mg.ion) (molarity (s.moles j) s.state.2.1) := by
  rw [transformedChemPot, transformedPotentialPH, h]
  rfl

end BufferedState

end

end Domains.Chemistry.Thermodynamics
