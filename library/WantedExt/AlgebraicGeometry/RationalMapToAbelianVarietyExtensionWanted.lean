/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.AlgebraicGeometry.AbelianSchemes

public section

namespace WantedExt.AlgebraicGeometry.RationalMapToAbelianVarietyExtensionWanted

open CategoryTheory
open _root_.AlgebraicGeometry
open _root_.MathlibExt.AlgebraicGeometry.AbelianSchemes

universe u

/-- **Extension of rational maps to an abelian variety.** Let $X$ be a smooth variety
over a field $k$, let $A$ be an abelian variety over $k$, and let $U \subseteq X$ be
a dense open subset. Every $k$-morphism $f : U \to A$ extends to a unique
$k$-morphism $F : X \to A$ satisfying $F|_{U} = f$.

Here a variety is an integral separated scheme of finite type over $k$.
Irreducibility follows the source, which assumes it throughout Chapter I, Section 3 (p. 15).
Smoothness gives local finite type, so quasi-compactness of the structure morphism
supplies the finite type condition.

J. S. Milne, *Abelian Varieties*, version 2.00 (2008), Chapter I, Theorem 3.2, p. 17. -/
theorem_wanted existsUnique_extension
    {k : Type u} [_field : Field k] (X : Over (Spec (.of k)))
    [_integral : IsIntegral X.left] [_separated : IsSeparated X.hom]
    [_smooth : Smooth X.hom] [_quasiCompact : QuasiCompact X.hom]
    (A : AbelianScheme (Spec (.of k))) (U : X.left.Opens)
    (_dense : Dense (U : Set X.left))
    (f : Over.mk (U.ι ≫ X.hom) ⟶ A.model) :
    ∃! F : X ⟶ A.model, U.ι ≫ F.left = f.left

end WantedExt.AlgebraicGeometry.RationalMapToAbelianVarietyExtensionWanted
