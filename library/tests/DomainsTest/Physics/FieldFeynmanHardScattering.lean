/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.FieldFeynmanHardScattering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests of the Field–Feynman hard-scattering model

The kinematics at `s = 4` and `t = u = -1`, the relation between the three invariants of the
quark–quark scattering, a model without fragmentation, and the sign of the cross section.
-/

open MeasureTheory Set

namespace DomainsTest.Physics.FieldFeynmanHardScattering

open WantedExt.Physics

-- Both quarks may carry the whole momentum, and then the hadron has half of the jet's.
example : ((1, 1) : ℝ × ℝ) ∈ ffOmega 4 (-1) (-1) := by
  norm_num [ffOmega]

example : ffZc 4 (-1) (-1) (1, 1) = 1 / 2 := by
  norm_num [ffZc]

example : ffSHat 4 (1, 1) = 4 ∧ ffTHat 4 (-1) (-1) (1, 1) = -2 ∧
    ffUHat 4 (-1) (-1) (1, 1) = -2 := by
  norm_num [ffSHat, ffTHat, ffUHat, ffZc]

-- Quarks without mass: the three invariants have the sum `0`.
example (s t u x y : ℝ) (hs : s ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (hz : ffZc s t u (x, y) ≠ 0) :
    ffSHat s (x, y) + ffTHat s t u (x, y) + ffUHat s t u (x, y) = 0 := by
  have h : x * t + y * u = -(ffSHat s (x, y) * ffZc s t u (x, y)) := by
    simp only [ffSHat, ffZc]
    field_simp
    ring
  rw [add_assoc, ffTHat, ffUHat, ← add_div, h, neg_div, mul_div_cancel_right₀ _ hz, add_neg_cancel]

variable {Flavor : Type*}

private theorem ffF1_zero (s t u : ℝ) (G_A G_B : Flavor → ℝ → ℝ)
    (dsig : Flavor → Flavor → ℝ → ℝ → ℝ) (a b : Flavor) :
    ffF1 Flavor s t u G_A G_B (fun _ _ => 0) dsig a b = fun _ => 0 :=
  funext fun p => by simp [ffF1]

private theorem ffF2_zero (s t u : ℝ) (G_A G_B : Flavor → ℝ → ℝ)
    (dsig : Flavor → Flavor → ℝ → ℝ → ℝ) (a b : Flavor) :
    ffF2 Flavor s t u G_A G_B (fun _ _ => 0) dsig a b = fun _ => 0 :=
  funext fun p => by simp [ffF2]

variable [Fintype Flavor]

-- If no quark fragments into the hadron, its cross section is `0`.
example (G : Flavor → ℝ → ℝ) (dsig : Flavor → Flavor → ℝ → ℝ → ℝ)
    (hG : ∀ a x, x ∈ Ioc (0 : ℝ) 1 → 0 ≤ G a x) (hd : ∀ a b x y, 0 ≤ dsig a b x y) :
    (fieldFeynman_hardScattering Flavor 4 (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) G G (fun _ _ => 0) dsig hG hG (fun _ _ _ => le_rfl) hd
      (fun a b => ⟨by rw [ffF1_zero]; exact integrableOn_zero,
        by rw [ffF2_zero]; exact integrableOn_zero⟩)).1 = 0 := by
  simp [fieldFeynman_hardScattering, ffF1_zero, ffF2_zero]

-- The specification determines the cross section.
example {s t u : ℝ} (hs : 0 < s) (h1 : 0 < -u / s) (h2 : 0 < -t / s) (h3 : -u / s + -t / s < 1)
    {G_A G_B D : Flavor → ℝ → ℝ} {dsig : Flavor → Flavor → ℝ → ℝ → ℝ}
    (hA : ∀ a x, x ∈ Ioc (0 : ℝ) 1 → 0 ≤ G_A a x) (hB : ∀ b x, x ∈ Ioc (0 : ℝ) 1 → 0 ≤ G_B b x)
    (hD : ∀ c z, z ∈ Ioc (0 : ℝ) 1 → 0 ≤ D c z) (hd : ∀ a b x y, 0 ≤ dsig a b x y)
    (hi : ∀ a b, IntegrableOn (ffF1 Flavor s t u G_A G_B D dsig a b) (ffOmega s t u) ∧
      IntegrableOn (ffF2 Flavor s t u G_A G_B D dsig a b) (ffOmega s t u))
    (E : type_of% (fieldFeynman_hardScattering Flavor s t u hs h1 h2 h3 G_A G_B D dsig hA hB hD hd
      hi)) :
    E = fieldFeynman_hardScattering Flavor s t u hs h1 h2 h3 G_A G_B D dsig hA hB hD hd hi :=
  Subtype.ext E.2

end DomainsTest.Physics.FieldFeynmanHardScattering
