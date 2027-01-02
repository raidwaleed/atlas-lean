/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.BoundedDeterminantCharacters

open CategoryTheory MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

variable {R : Type} [CommRing R]

example (u : Rˣ) : signed (-3) u = u⁻¹ := by simp [signed, show ¬ Even (-3 : ℤ) by decide]

example (f : ℤ → Rˣ) (h : Function.HasFiniteMulSupport f) :
    alternating (fun i => f i * f (i + 1)) = 1 := alternating_pairs h

example [ProjectiveSources R]
    (C : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R) :
    character C (Iso.refl _) = 1 := by
  have := determinantObject_invertible R C
  rw [character, determinantIso_refl]
  exact MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules.lineScalar_refl
