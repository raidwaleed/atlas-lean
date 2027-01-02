/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Order.Basic
public import MathlibExt.Analysis.SpecialFunctions.Log.AlternatingHarmonic

/-!
# Interatomic pair potentials

Equilibrium spacing, bond stiffness, modulus estimates, and Madelung sums for
bonding models.

## i. Overview

A pair potential is a function `φ : ℝ → ℝ` of interatomic separation (used on
`r > 0`). An equilibrium spacing `r₀` satisfies `φ'(r₀) = 0` and the bond
stiffness is `S₀ = φ''(r₀)`. The Lennard-Jones potential
`φ(r) = 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)` has equilibrium spacing
`r₀ = 2 ^ (1 / 6) * σ`, energy `φ(r₀) = -ε`, and stiffness
`S₀ = 72 * ε / (2 ^ (1 / 3) * σ ^ 2)`.

The simple-cubic estimate `E ~ S₀ / r₀` is recorded as a MODEL estimate
(`bondModulusEstimate`), never as a theorem about real solids. The 1D
alternating-ion Madelung constant `2 * log 2` is the limit of explicitly
ordered finite partial sums (conditional convergence forbids an unconditional
`tsum`). The Born-Lande lattice energy takes the empirical Born exponent `n`
as an explicit input parameter (MODEL+EMP).

Reuse-verified against Mathlib/Physlib/ATLAS main; no ATLAS-50 prerequisite PR
dependency.

## ii. Key results

- `PairPotentials.lennardJones_eq_at_min` : `φ(r₀) = -ε`.
- `PairPotentials.lennardJones_deriv_at_min` : `φ'(r₀) = 0`.
- `PairPotentials.lennardJones_second_deriv_at_min` : `S₀ = φ''(r₀)`.
- `PairPotentials.madelung_one_dim` : the 1D Madelung constant as an ordered limit.
- `PairPotentials.bondModulusEstimate` : the `S₀ / r₀` model estimate.
- `PairPotentials.bondModulusEstimate_lennardJones` : its Lennard-Jones evaluation.
- `PairPotentials.bornLandeEnergy` : Born-Lande energy with empirical exponent `n`.
- `PairPotentials.bornLandeEnergy_neg_of_pos` : it is negative.
- `PairPotentials.bornLandeEnergy_factor_mem` : the factor `1 - 1 / n` lies in `(0, 1)`.

## iii. Table of contents

- A. Lennard-Jones pair potential
- B. One-dimensional Madelung constant
- C. Bond modulus estimate
- D. Born-Lande lattice energy

## iv. References

* N. W. Ashcroft and N. D. Mermin, *Solid State Physics*, Holt, Rinehart and Winston (1976),
  Chapters 3 and 20, for bonding, elastic moduli, and Madelung energies.
* C. Kittel, *Introduction to Solid State Physics*, 8th ed., Wiley (2005),
  Chapter 3, for the Lennard-Jones potential and the Born-Lande energy.

-/

@[expose] public section

open scoped Topology

namespace PairPotentials

/-! ## A. Lennard-Jones pair potential -/

-- `(σ / r₀) ^ 6 = 1 / 2`.

private lemma lj_upow_six (σ r₀ : ℝ) (hσ : 0 < σ)
    (hr₀ : r₀ = Real.rpow 2 (1 / 6) * σ) : (σ / r₀) ^ 6 = 1 / 2 := by
  change r₀ = (2 : ℝ) ^ (1 / 6 : ℝ) * σ at hr₀
  rw [div_pow, hr₀, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
  field_simp

/-- Lennard-Jones energy at the stationary spacing `r₀` (a minimum for `ε > 0`):
for real `ε`, `σ > 0` and `r₀ = 2^(1/6) σ`, the
potential `φ(r) = 4ε((σ/r)^12 - (σ/r)^6)` has `φ(r₀) = -ε`. -/

lemma lennardJones_eq_at_min (ε σ r₀ : ℝ) (hσ : 0 < σ)
    (hr₀ : r₀ = Real.rpow 2 (1 / 6) * σ) :
    4 * ε * ((σ / r₀) ^ 12 - (σ / r₀) ^ 6) = -ε := by
  rw [show 12 = 6 * 2 from rfl, pow_mul, lj_upow_six σ r₀ hσ hr₀]
  ring

/-- For real `ε`, `σ` and `r ≠ 0`, the Lennard-Jones potential
`φ(r) = 4ε((σ/r)^12 - (σ/r)^6)` has `φ'(r) = (24ε/r)((σ/r)^6 - 2(σ/r)^12)`. -/
private lemma hasDerivAt_lj (ε σ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6))
      (24 * ε / r * ((σ / r) ^ 6 - 2 * (σ / r) ^ 12)) r := by
  have hd := (hasDerivAt_const r σ).fun_div (hasDerivAt_id' r) hr
  refine (((hd.fun_pow 12).fun_sub (hd.fun_pow 6)).const_mul (4 * ε)).congr_deriv ?_
  simp only [show 12 - 1 = 11 from rfl, show 6 - 1 = 5 from rfl]
  field_simp
  ring

/-- Lennard-Jones equilibrium condition: for real `ε`, `σ > 0` and `r₀ = 2^(1/6) σ`, the
potential `φ(r) = 4ε((σ/r)^12 - (σ/r)^6)` has `φ'(r₀) = 0`. -/

lemma lennardJones_deriv_at_min (ε σ r₀ : ℝ) (hσ : 0 < σ)
    (hr₀ : r₀ = Real.rpow 2 (1 / 6) * σ) :
    HasDerivAt (fun r => 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)) 0 r₀ := by
  have hr0 : r₀ ≠ 0 := hr₀ ▸ (mul_pos (Real.rpow_pos_of_pos two_pos _) hσ).ne'
  refine (hasDerivAt_lj ε σ hr0).congr_deriv ?_
  rw [show 12 = 6 * 2 from rfl, pow_mul, lj_upow_six σ r₀ hσ hr₀]
  ring

/-- Lennard-Jones stiffness: for real `ε`, `σ > 0` and `r₀ = 2^(1/6) σ`, the potential
`φ(r) = 4ε((σ/r)^12 - (σ/r)^6)` has bond stiffness `S₀ = φ''(r₀) = 72 ε / (2^(1/3) σ²)`. -/

lemma lennardJones_second_deriv_at_min (ε σ r₀ : ℝ) (hσ : 0 < σ)
    (hr₀ : r₀ = Real.rpow 2 (1 / 6) * σ) :
    HasDerivAt (deriv (fun r => 4 * ε * ((σ / r) ^ 12 - (σ / r) ^ 6)))
      (72 * ε / (Real.rpow 2 (1 / 3) * σ ^ 2)) r₀ := by
  have hr0pos : 0 < r₀ := hr₀ ▸ mul_pos (Real.rpow_pos_of_pos two_pos _) hσ
  have hd := (hasDerivAt_const r₀ σ).fun_div (hasDerivAt_id' r₀) hr0pos.ne'
  have hu := lj_upow_six σ r₀ hσ hr₀
  have hr2 : r₀ ^ 2 = Real.rpow 2 (1 / 3) * σ ^ 2 := by
    change r₀ = (2 : ℝ) ^ (1 / 6 : ℝ) * σ at hr₀
    rw [hr₀, mul_pow, ← Real.rpow_mul_natCast zero_le_two]
    norm_num
  -- Differentiate the first derivative from `hasDerivAt_lj`, which holds near `r₀`.
  have h := ((hasDerivAt_const r₀ (24 * ε)).fun_div (hasDerivAt_id' r₀) hr0pos.ne').fun_mul
    ((hd.fun_pow 6).fun_sub ((hd.fun_pow 12).const_mul 2))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq
    ((eventually_gt_nhds hr0pos).mono fun r hr => (hasDerivAt_lj ε σ hr.ne').deriv)
  trans 24 * ε / r₀ ^ 2 * (26 * ((σ / r₀) ^ 6) ^ 2 - 7 * (σ / r₀) ^ 6)
  · simp only [show 12 - 1 = 11 from rfl, show 6 - 1 = 5 from rfl]
    field_simp
    ring
  · rw [hu, ← hr2]
    ring

/-! ## B. One-dimensional Madelung constant -/

/-- The 1D Madelung constant `2 * log 2` as an ordered partial-sum limit: twice the
alternating harmonic limit `Real.tendsto_sum_alternating_harmonic`. -/
lemma madelung_one_dim :
    Filter.Tendsto (fun N : ℕ => 2 * ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / (k + 1))
      Filter.atTop (𝓝 (2 * Real.log 2)) :=
  Real.tendsto_sum_alternating_harmonic.const_mul 2

/-! ## C. Bond modulus estimate -/

/-- Model estimate `S₀ / r₀` of an elastic modulus from a bond stiffness `S₀` and an equilibrium
spacing `r₀` (with `S₀ / 0 = 0`); a model estimate, not a theorem about real solids. -/
noncomputable def bondModulusEstimate (S₀ r₀ : ℝ) : ℝ := S₀ / r₀

/-- For real `ε` and `σ > 0`, the bond-model estimate at the Lennard-Jones stiffness
`S₀ = 72 ε / (2^(1/3) σ²)` and spacing `r₀ = 2^(1/6) σ` equals `72 ε / (√2 σ³)` (`σ > 0` is
retained as the model's positivity hypothesis; the identity also holds at `σ = 0`, where both
sides are `0` by Lean's division-by-zero convention). -/

lemma bondModulusEstimate_lennardJones (ε σ : ℝ) (hσ : 0 < σ) :
    bondModulusEstimate (72 * ε / (Real.rpow 2 (1 / 3) * σ ^ 2)) (Real.rpow 2 (1 / 6) * σ) =
      72 * ε / (Real.sqrt 2 * σ ^ 3) := by
  clear hσ
  have hBA : Real.rpow 2 (1 / 3) * Real.rpow 2 (1 / 6) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_add two_pos _ _).symm.trans ?_
    norm_num
  rw [bondModulusEstimate, div_div, ← hBA]
  ring

/-! ## D. Born-Lande lattice energy -/

/-- Born-Lande lattice energy `-(N_A M zPlus zMinus e² / (4π eps0 r₀)) (1 - 1/n)`, for all real
parameters, with division by `0` read as `0`: `N_A` Avogadro number, `M` Madelung constant,
`zPlus`/`zMinus` cation/anion charge numbers, `e` elementary charge, `eps0` vacuum permittivity,
`r₀` equilibrium spacing, `n` the empirical Born exponent. It is negative when all parameters
are positive and `1 < n` (`bornLandeEnergy_neg_of_pos`). -/
noncomputable def bornLandeEnergy (N_A M zPlus zMinus e eps0 r₀ n : ℝ) : ℝ :=
  -(N_A * M * zPlus * zMinus * e ^ 2 / (4 * Real.pi * eps0 * r₀)) * (1 - 1 / n)

/-- The Born-Lande factor `1 - 1 / n` lies strictly between `0` and `1`. -/
lemma bornLandeEnergy_factor_mem (n : ℝ) (hn : 1 < n) : 0 < 1 - 1 / n ∧ 1 - 1 / n < 1 := by
  have hnpos : (0 : ℝ) < n := by linarith
  constructor
  · rw [sub_pos, div_lt_one hnpos]
    exact hn
  · have h1n : (0 : ℝ) < 1 / n := div_pos one_pos hnpos
    linarith

/-- The Born-Lande lattice energy is negative when all parameters are positive and `1 < n`. -/
lemma bornLandeEnergy_neg_of_pos (N_A M zPlus zMinus e eps0 r₀ n : ℝ)
    (hNA : 0 < N_A) (hM : 0 < M) (hZp : 0 < zPlus) (hZm : 0 < zMinus)
    (he : 0 < e) (heps : 0 < eps0) (hr : 0 < r₀) (hn : 1 < n) :
    bornLandeEnergy N_A M zPlus zMinus e eps0 r₀ n < 0 := by
  have hfac : 0 < 1 - 1 / n := (bornLandeEnergy_factor_mem n hn).1
  have hmain : 0 < N_A * M * zPlus * zMinus * e ^ 2 / (4 * Real.pi * eps0 * r₀) := by
    apply div_pos _ _
    · positivity
    · positivity
  simp only [bornLandeEnergy]
  rw [neg_mul]
  exact neg_lt_zero.mpr (mul_pos hmain hfac)


end PairPotentials
