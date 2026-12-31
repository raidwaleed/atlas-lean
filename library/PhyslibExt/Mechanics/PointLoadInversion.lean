/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import PhyslibExt.Elasticity.SlabRadius

/-!
# Inverting the interior point-load law

## i. Overview

The scalar law relates a positive support modulus to deflection at the load. The slab
application assumes the radius and deflection equations, not a solution of a plate equation.

## ii. Key results

- `PointLoadInversion.deflection_bijOn`: the law and its inverse on the positive reals.
- `PointLoadInversion.recover_subgrade_modulus`: recovery from the two slab inputs.

## iii. Table of contents

- A. The scalar law
- B. Subgrade modulus of a pavement slab

## iv. References

For the pavement conventions only: [H. M. Westergaard, *Stresses in Concrete Pavements
Computed by Theoretical Analysis* (p. 25, equation (1) and Case II; p. 33, equations (14),
(17) and (18))][westergaard1926pavements] (not read; unverified).
-/

@[expose] public noncomputable section

open Set

namespace PointLoadInversion

/-! ## A. The scalar law -/

/-- For real rigidity `D`, point load `P` and support modulus `k`, the deflection is
`P / (8 * k * ℓ ^ 2)` with `ℓ = √(√(D / k))`. The model uses positive inputs. On all real
inputs, division by zero and square roots of negative numbers give zero. -/
def deflection (D P k : ℝ) : ℝ := P / (8 * k * (√(√(D / k))) ^ 2)

/-- The recovery formula `1 / D * (P / (8 * z)) ^ 2` for real rigidity `D`, load `P` and
interior deflection `z`. Division by zero gives zero. -/
def recover (D P z : ℝ) : ℝ := 1 / D * (P / (8 * z)) ^ 2

/-- For positive real rigidity `D` and load `P`, the map `k ↦ P / (8 * k * ℓ ^ 2)`, with
`ℓ` the positive fourth root of `D / k`, is a bijection of the positive reals onto themselves.
The map `z ↦ 1 / D * (P / (8 * z)) ^ 2` takes positive values to positive values and is its
inverse in both directions there. This is derived here from the scalar law.

Source: [H. M. Westergaard, *Stresses in Concrete Pavements Computed by Theoretical Analysis*
(p. 25, equation (1) and Case II; p. 33, equations (14), (17) and (18))][westergaard1926pavements]
(not read; unverified), for the conventions only. -/
lemma deflection_bijOn {D P : ℝ} (hD : 0 < D) (hP : 0 < P) :
    BijOn (deflection D P) (Ioi 0) (Ioi 0) ∧ MapsTo (recover D P) (Ioi 0) (Ioi 0) ∧
      LeftInvOn (recover D P) (deflection D P) (Ioi 0) ∧
      RightInvOn (recover D P) (deflection D P) (Ioi 0) := by
  have hf : MapsTo (deflection D P) (Ioi 0) (Ioi 0) := by
    simp only [MapsTo, mem_Ioi, deflection]
    intro k hk
    positivity
  have hg : MapsTo (recover D P) (Ioi 0) (Ioi 0) := by
    simp only [MapsTo, mem_Ioi, recover]
    intro z hz
    positivity
  have law {k z : ℝ} (hk : 0 < k) (hz : 0 < z) : deflection D P k = z ↔ recover D P z = k := by
    rw [← sq_eq_sq₀ (show 0 < deflection D P k from hf hk).le hz.le, deflection,
      Real.sq_sqrt (Real.sqrt_nonneg _), div_pow, mul_pow, Real.sq_sqrt (div_pos hD hk).le,
      recover, div_pow]
    field_simp
  have inv : InvOn (recover D P) (deflection D P) (Ioi 0) (Ioi 0) :=
    ⟨fun _ hk => (law hk (hf hk)).mp rfl, fun _ hz => (law (hg hz) hz).mpr rfl⟩
  exact ⟨inv.bijOn hf hg, hg, inv⟩

/-! ## B. Subgrade modulus of a pavement slab -/

-- The scalar calculation only needs the rigidity ratio to be positive.
private lemma recover_of_pos_rigidity {a b k P ℓ z : ℝ} (hD : 0 < a / b) (hk : 0 < k)
    (hP : 0 < P) (hℓ : ℓ = √(√(a / (b * k)))) (hz : z = P / (8 * k * ℓ ^ 2)) :
    0 < z ∧ k = b / a * (P / (8 * z)) ^ 2 := by
  have h := deflection_bijOn hD hP
  rw [show z = deflection (a / b) P k by rw [hz, hℓ, deflection, div_div]]
  refine ⟨h.1.mapsTo hk, ?_⟩
  simpa only [recover, one_div_div] using (h.2.2.1 hk).symm

/-- Model a homogeneous isotropic slab as an infinite thin plate in static equilibrium.
Let Young's modulus `E`, uniform thickness `h`, subgrade modulus `k` (upward pressure per
unit downward deflection) and downward point load `P` be positive, with Poisson's ratio
`-1 < ν < 1/2`. Assume the radius `ℓ = √(√(E * h ^ 3 / (12 * (1 - ν ^ 2) * k)))` and the
interior deflection `z = P / (8 * k * ℓ ^ 2)` at zero contact radius. Then `z > 0` and
`k = 12 * (1 - ν ^ 2) / (E * h ^ 3) * (P / (8 * z)) ^ 2`. This is derived here for the
model value of `z`, not an arbitrary measurement.

Source: [H. M. Westergaard, *Stresses in Concrete Pavements Computed by Theoretical Analysis*
(p. 25, equation (1) and Case II; p. 33, equations (14), (17) and (18))][westergaard1926pavements]
(not read; unverified), for the conventions only. -/
lemma recover_subgrade_modulus {E h k P ν ℓ z : ℝ} (hE : 0 < E) (hh : 0 < h) (hk : 0 < k)
    (hP : 0 < P) (hlo : -1 < ν) (hhi : ν < 1 / 2)
    (hℓ : ℓ = √(√(E * h ^ 3 / (12 * (1 - ν ^ 2) * k)))) (hz : z = P / (8 * k * ℓ ^ 2)) :
    0 < z ∧ k = 12 * (1 - ν ^ 2) / (E * h ^ 3) * (P / (8 * z)) ^ 2 :=
  recover_of_pos_rigidity
    (div_pos (mul_pos hE (pow_pos hh _))
      (pos_of_mul_pos_left (SlabRadius.rules ⟨E, h, ν, k, hE, hh, hlo, hhi, hk⟩).2.1 hk.le))
    hk hP hℓ hz

end PointLoadInversion
