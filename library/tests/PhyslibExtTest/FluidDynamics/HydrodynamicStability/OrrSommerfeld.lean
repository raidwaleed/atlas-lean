/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.FluidDynamics.HydrodynamicStability.OrrSommerfeld

/-!
# Orr–Sommerfeld mode checks

## i. Overview

Applications of the public results of
`PhyslibExt.FluidDynamics.HydrodynamicStability.OrrSommerfeld`, and the axioms they use. No new
definitions or results are introduced here.

## ii. Key results

- For an `OrrSommerfeldMode` `φ` on `[a, b]` with wavenumbers `(3, 4)` at Reynolds number `10`:
  the same `φ` is a mode with wavenumbers `(5, 0)` at Reynolds number `6`, for the same `U` and
  `c`.
- For an `OrrSommerfeldMode` `φ` on `[a, b]` with wavenumbers `α` and `β` at Reynolds number `Re`:
  there are `κ` and `Re₂ ≤ Re` such that `φ` is a mode with wavenumbers `(κ, 0)` at Reynolds
  number `Re₂`, for the same `U` and `c`.
- For an `OrrSommerfeldMode` with wavenumbers `α` and `β ≠ 0` at Reynolds number `Re`:
  `α * Re / √(α ^ 2 + β ^ 2) < Re`.
- `#print axioms` for three public results of the module.

## iii. Table of contents

- A. Reduction to two-dimensional modes
- B. Axioms
-/

open FluidDynamics.HydrodynamicStability

namespace PhyslibExtTest.FluidDynamics.HydrodynamicStability.OrrSommerfeld

/-! ### A. Reduction to two-dimensional modes -/

/-- A mode with wavenumbers `(3, 4)` at Reynolds number `10` is also a mode with wavenumbers
`(5, 0)` at Reynolds number `6`, on the same interval `[a, b]` and with the same profile `U`, phase
speed `c` and amplitude `φ`. -/
example {a b : ℝ} {U : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ} (h : OrrSommerfeldMode a b 3 4 10 U c φ) :
    OrrSommerfeldMode a b 5 0 6 U c φ := by
  have h5 : √((3 : ℝ) ^ 2 + 4 ^ 2) = 5 := by
    rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h6 : (3 : ℝ) * 10 / 5 = 6 := by norm_num
  have h2 := h.squire
  rwa [h5, h6] at h2

/-- For every mode at Reynolds number `Re` there are a streamwise wavenumber `κ` and a Reynolds
number `Re₂ ≤ Re` such that the same `φ` is a mode with wavenumbers `(κ, 0)` at Reynolds number
`Re₂`, on the same interval `[a, b]` and with the same profile `U` and phase speed `c`. -/
example {a b α β Re : ℝ} {U : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ}
    (h : OrrSommerfeldMode a b α β Re U c φ) :
    ∃ κ Re₂ : ℝ, Re₂ ≤ Re ∧ OrrSommerfeldMode a b κ 0 Re₂ U c φ :=
  ⟨_, _, squire_reynolds_le h.α_pos β h.re_pos.le, h.squire⟩

/-- For a mode with wavenumbers `α` and `β ≠ 0` at Reynolds number `Re`, the number
`α * Re / √(α ^ 2 + β ^ 2)` is strictly less than `Re`. -/
example {a b α β Re : ℝ} {U : ℝ → ℝ} {c : ℂ} {φ : ℝ → ℂ}
    (h : OrrSommerfeldMode a b α β Re U c φ) (hβ : β ≠ 0) :
    α * Re / √(α ^ 2 + β ^ 2) < Re :=
  lt_of_le_of_ne (squire_reynolds_le h.α_pos β h.re_pos.le)
    (mt (squire_reynolds_eq_iff h.α_pos h.re_pos).1 hβ)

/-! ### B. Axioms -/

#print axioms OrrSommerfeldMode.squire

#print axioms squire_reynolds_le

#print axioms squire_reynolds_eq_iff

end PhyslibExtTest.FluidDynamics.HydrodynamicStability.OrrSommerfeld
