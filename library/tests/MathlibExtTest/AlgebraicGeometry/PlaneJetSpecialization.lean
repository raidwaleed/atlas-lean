/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.PlaneJetSpecialization
import Mathlib.Algebra.Field.ZMod

namespace MathlibExt

-- Specializing to characteristic two does not require the given polynomial to stay nonzero.
example (p : Fin 2 → ℤ) {f : MvPolynomial (Fin 2) ℚ} (hf : f ≠ 0)
    (hd : DegreeBelow 3 f) (hp : VanishesTo (Int.castRingHom ℚ ∘ p) 2 f) :
    ∃ g : MvPolynomial (Fin 2) (ZMod 2), g ≠ 0 ∧ DegreeBelow 3 g ∧
      VanishesTo (Int.castRingHom (ZMod 2) ∘ p) 2 g := by
  obtain ⟨g, h, h', h''⟩ := specialize_plane_jets (p := fun _ : Unit => p)
    (m := fun _ => 2) (e := Int.castRingHom ℚ) Int.cast_injective
    (Int.castRingHom (ZMod 2)) hf hd (fun _ => hp)
  exact ⟨g, h, h', h'' ()⟩

end MathlibExt
