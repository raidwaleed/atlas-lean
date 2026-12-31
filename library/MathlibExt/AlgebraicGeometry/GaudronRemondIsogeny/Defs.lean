/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import MathlibExt.AlgebraicGeometry.AbelianSchemes
public import MathlibExt.AlgebraicGeometry.AbelianSchemeCat

/-!
# Identities and composites of isogenies

For abelian schemes over an arbitrary base we use the finite, flat, surjective convention of
the Gaudron–Rémond estimate. Its definition and the identity and composition result retain
their original namespace. We also give the corresponding results in `AbelianSchemeCat`, where
morphisms are already homomorphisms and `IsIsogeny` requires finiteness and surjectivity only.
-/

@[expose] public noncomputable section

universe u

namespace WantedExt.AlgebraicGeometry.GaudronRemondIsogeny

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AbelianSchemes

/-- **Isogeny of abelian schemes.** Let $A$ and $B$ be abelian schemes over a scheme $S$. A
morphism $f : A \to B$ over $S$ is an isogeny if it is a homomorphism of group schemes and the
underlying morphism of schemes is finite, flat and surjective. Its degree is the rank of the
locally free $\mathcal{O}_B$-module $f_* \mathcal{O}_A$, which is the rank function
`Scheme.Hom.finrank` of the underlying morphism.

Over a field this is the usual notion: a surjective homomorphism of abelian varieties with finite
kernel is finite and flat. See J. S. Milne, *Abelian Varieties*, course notes, version 2.00
(2008), Chapter I, §7, <https://www.jmilne.org/math/CourseNotes/AV.pdf>. -/
def IsIsogeny {S : Scheme.{u}} {A B : AbelianScheme S} (f : A.model ⟶ B.model) : Prop :=
  IsMonHom f ∧ IsFinite f.left ∧ Flat f.left ∧ Surjective f.left

/-- **Identity and composites of isogenies.** Let $S$ be a scheme and $A$, $B$, $C$ abelian
schemes over $S$. The identity $\mathrm{id}_A \colon A \to A$ is an isogeny, and if
$f \colon A \to B$ and $g \colon B \to C$ are isogenies, then so is $g \circ f \colon A \to C$.
Here an isogeny is a homomorphism of group schemes over $S$ whose underlying morphism of schemes
is finite, flat and surjective.

Source: Mathlib at commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the revision this
repository pins. Homomorphisms of monoid objects:
[`CategoryTheory.instIsMonHomId`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Mon.lean#L220)
(identity) and
[`CategoryTheory.instIsMonHomComp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/Mon.lean#L223)
(composite), `Mathlib/CategoryTheory/Monoidal/Mon.lean`, lines 220 and 223. Finite, flat and
surjective morphisms contain the identities and are stable under composition:
[`AlgebraicGeometry.IsFinite.instIsMultiplicativeScheme`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Finite.lean#L69)
(`Mathlib/AlgebraicGeometry/Morphisms/Finite.lean`, line 69),
[`AlgebraicGeometry.Flat.instIsMultiplicativeScheme`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/Flat.lean#L75)
(`Mathlib/AlgebraicGeometry/Morphisms/Flat.lean`, line 75) and
[`AlgebraicGeometry.instIsMultiplicativeSchemeSurjective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Morphisms/UnderlyingMap.lean#L80)
(`Mathlib/AlgebraicGeometry/Morphisms/UnderlyingMap.lean`, line 80). Underlying morphisms over
$S$:
[`CategoryTheory.Over.id_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Basic.lean#L90)
and
[`CategoryTheory.Over.comp_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Basic.lean#L94)
(`Mathlib/CategoryTheory/Comma/Over/Basic.lean`, lines 90 and 94). The source does not prove the
lemma for isogenies itself, only the facts above. -/
public theorem isIsogeny_id_and_comp {S : Scheme.{u}} (A B C : AbelianScheme S) :
    IsIsogeny (𝟙 A.model) ∧
      ∀ (f : A.model ⟶ B.model) (g : B.model ⟶ C.model), IsIsogeny f → IsIsogeny g →
        IsIsogeny (f ≫ g) := by
  constructor
  · exact ⟨inferInstance, inferInstanceAs (IsFinite (𝟙 A.model.left)),
      inferInstanceAs (Flat (𝟙 A.model.left)), inferInstanceAs (Surjective (𝟙 A.model.left))⟩
  · rintro f g ⟨_, _, _, _⟩ ⟨_, _, _, _⟩
    exact ⟨inferInstance, inferInstanceAs (IsFinite (f.left ≫ g.left)),
      inferInstanceAs (Flat (f.left ≫ g.left)), inferInstanceAs (Surjective (f.left ≫ g.left))⟩

end WantedExt.AlgebraicGeometry.GaudronRemondIsogeny

namespace MathlibExt.AbelianSchemeCat.IsIsogeny

open CategoryTheory _root_.AlgebraicGeometry

variable {S : Scheme.{u}}

/-- **The identity of an abelian scheme is an isogeny.** Let `A` be an abelian scheme over any
scheme `S`. The identity of `A` is an isogeny in `AbelianSchemeCat`: its underlying scheme map is
finite and surjective. -/
theorem id (A : AbelianSchemeCat S) : IsIsogeny (𝟙 A) :=
  ⟨inferInstanceAs (IsFinite (𝟙 A.obj.X.left)), inferInstanceAs (Surjective (𝟙 A.obj.X.left))⟩

/-- **Composites of isogenies of abelian schemes.** Isogenies in `AbelianSchemeCat` are closed under
composition: if `f : A → B` and `g : B → C` are homomorphisms of abelian schemes over the same
scheme `S` with finite surjective underlying maps, the underlying map of their composite is also
finite and surjective. -/
theorem comp {A B C : AbelianSchemeCat S} {f : A ⟶ B} {g : B ⟶ C} (hf : IsIsogeny f)
    (hg : IsIsogeny g) : IsIsogeny (f ≫ g) := by
  obtain ⟨_, _⟩ := hf
  obtain ⟨_, _⟩ := hg
  exact ⟨inferInstanceAs (IsFinite (f.hom.hom.hom.left ≫ g.hom.hom.hom.left)),
    inferInstanceAs (Surjective (f.hom.hom.hom.left ≫ g.hom.hom.hom.left))⟩

end MathlibExt.AbelianSchemeCat.IsIsogeny
