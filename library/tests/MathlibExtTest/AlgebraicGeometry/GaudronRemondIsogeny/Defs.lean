/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.GaudronRemondIsogeny.Defs

/-!
# Composition of isogenies over a scheme

The finite flat convention implies flatness of a composite. In the category of abelian
schemes a chain of isogenies is an isogeny without adding flatness to the definition.
-/

open AlgebraicGeometry CategoryTheory MathlibExt
open MathlibExt.AlgebraicGeometry.AbelianSchemes
open WantedExt.AlgebraicGeometry.GaudronRemondIsogeny

universe u

variable {S : Scheme.{u}}

example {A B C : AbelianScheme S} (f : A.model ⟶ B.model) (g : B.model ⟶ C.model)
    (hf : IsIsogeny f) (hg : IsIsogeny g) : Flat (f.left ≫ g.left) :=
  ((isIsogeny_id_and_comp A B C).2 f g hf hg).2.2.1

example {A B C : AbelianSchemeCat S} (f : A ⟶ B) (g : B ⟶ C) (hf : AbelianSchemeCat.IsIsogeny f)
    (hg : AbelianSchemeCat.IsIsogeny g) : AbelianSchemeCat.IsIsogeny (f ≫ g ≫ 𝟙 C) :=
  hf.comp (hg.comp (AbelianSchemeCat.IsIsogeny.id C))
