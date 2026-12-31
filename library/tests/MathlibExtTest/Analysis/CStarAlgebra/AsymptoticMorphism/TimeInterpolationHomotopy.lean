/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua
-/
import MathlibExt.Analysis.CStarAlgebra.AsymptoticMorphism.TimeInterpolationHomotopy

/-! # Time interpolation and reparametrization endpoints -/

open Filter AsymptoticMorphism
open scoped CStarAlgebra

example (r : AsymptoticTime → AsymptoticTime) (t : AsymptoticTime) :
    blendTime r t 0 = r t := blendTime_zero r t

example (r : AsymptoticTime → AsymptoticTime) (t : AsymptoticTime) :
    blendTime r t 1 = t := blendTime_one r t

example (r : AsymptoticTime → AsymptoticTime)
    (t : AsymptoticTime) (s : unitInterval) :
    (1 : ℝ) ≤ (blendTime r t s : ℝ) := Set.mem_Ici.mp (blendTime r t s).property

example {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (φ : AsymptoticMorphism A B) (r p : C(AsymptoticTime, AsymptoticTime))
    (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop) (t : AsymptoticTime) (a : A) :
    (reparamInterpolation φ r p hr hp).family t a 0 = φ (r t) a ∧
    (reparamInterpolation φ r p hr hp).family t a 1 = φ (p t) a ∧
    mkClass (φ.reparam r r.continuous hr) = mkClass φ ∧
    mkClass (φ.reparam p p.continuous hp) = mkClass φ := by
  rw [reparamInterpolation_family_apply, reparamInterpolation_family_apply,
    blendTimeChanges_zero, blendTimeChanges_one]
  exact ⟨rfl, rfl, φ.mkClass_reparam_eq r hr, φ.mkClass_reparam_eq p hp⟩
