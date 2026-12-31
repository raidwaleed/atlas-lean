/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sets.Opens
import MathlibExt.AlgebraicGeometry.ClosedPointDimension
import MathlibExt.AlgebraicGeometry.Group.IrreducibleComponentOfIdentity
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Group schemes locally of finite type over a field are equidimensional

Let `G` be a group scheme locally of finite type over a field `k`.

* `ringKrullDim_stalk_eq_of_grpObj_of_isClosed`: the local rings of `G` at all closed points have
  the same dimension, the dimension of the local ring at the identity.
* `equidimensional_of_grpObj`: this common dimension is the dimension of `G`, of every irreducible
  component of `G` and of every nonempty open subset of `G`.

For the first statement, let `g` be a closed point of `G`. Its residue field `κ` is a finite
extension of `k`. The base change of `G` to `κ` has a rational point over `g`, and the translation
by this point sends the identity to it. The projection of the base change to `G` is flat and finite,
so it preserves the dimension of the local rings. The second statement follows, because the
dimension of a scheme locally of finite type over a field can be read off at the closed points
(`topologicalKrullDim_eq_of_forall_isClosed` and the two theorems after it).

## References

* [The Stacks project authors, *The Stacks Project* (Tag 045X, Lemma 39.8.1)
  (not read; unverified)][stacks-project]
* [The Stacks project authors, *The Stacks Project* (Tag 0055, Definition 5.10.1)
  (not read; unverified)][stacks-project]
-/

@[expose] public section

open CategoryTheory Limits MonObj
open _root_.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {G : Scheme.{u}} (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)]
  [LocallyOfFiniteType f]

/-- **The local rings of a group scheme at the closed points have the same dimension.** Let `G` be a
group scheme over a field `k`, with structure morphism `f` locally of finite type. Then the local
ring of `G` at every closed point has the Krull dimension of the local ring at the identity. -/
theorem ringKrullDim_stalk_eq_of_grpObj_of_isClosed {g : G} (hg : IsClosed {g}) :
    ringKrullDim (G.presheaf.stalk g) =
      ringKrullDim (G.presheaf.stalk (η[Over.mk f].left (IsLocalRing.closedPoint k))) := by
  let u : Spec (.of (G.residueField g)) ⟶ Spec (.of k) := G.fromSpecResidueField g ≫ f
  have : IsClosedImmersion (G.fromSpecResidueField g) :=
    isClosed_singleton_iff_isClosedImmersion.1 hg
  have : IsFinite u := isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.2 inferInstance
  obtain ⟨he, T, hT⟩ := Internal.exists_iso_pullback_residueField f g
  rw [← he, ← ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite (pullback.fst f u),
    ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite T.hom,
    ringKrullDim_stalk_eq_of_flat_of_locallyQuasiFinite (pullback.fst f u), hT]

end AlgebraicGeometry

namespace WantedExt.AlgebraicGeometry.GroupSchemeEquidimensional

open CategoryTheory _root_.AlgebraicGeometry

/-- **Group schemes locally of finite type over a field are equidimensional.** The Stacks
Project, Lemma 39.8.1 (Tag 045X) (not read; unverified), states that if `G` is a group scheme
over a field `k` whose structure morphism `G ⟶ Spec k` is locally of finite type, then `G` is
equidimensional, that is, all irreducible components of `G` have the same dimension, and
$\dim G = \dim_g G$ for every point $g$ of `G`, and that for every closed point $g$ of `G`,
$\dim G$ equals the Krull dimension of the local ring $\mathcal{O}_{G,g}$. The Stacks Project,
Definition 5.10.1 (Tag 0055) (not read; unverified), defines $\dim G$, the Krull dimension of
the underlying topological space of `G`, and $\dim_g G$, the dimension of `G` at $g$.

In this statement the structure morphism is `f`, and the group structure is a group-object
structure on `f` in schemes over `Spec k` (`GrpObj (Over.mk f)`). $\dim G$ is
`topologicalKrullDim` of the underlying space, the supremum of the lengths $n$ of chains
$Z_0 \subsetneq Z_1 \subsetneq \cdots \subsetneq Z_n$ of irreducible closed subsets, and an
irreducible component is given the dimension of its subspace. The dimension $\dim_g G$, the least
value of $\dim U$ as $U$ runs over the open neighbourhoods of $g$, is written as their infimum,
which is attained, and the Krull dimension of the local ring is `ringKrullDim` of the stalk.

Source: [The Stacks project authors, *The Stacks Project* (Tag 045X, Lemma 39.8.1)
(not read; unverified)][stacks-project].

Source: [The Stacks project authors, *The Stacks Project* (Tag 0055, Definition 5.10.1)
(not read; unverified)][stacks-project]. -/
theorem equidimensional_of_grpObj {k : Type u} [Field k] {G : Scheme.{u}}
    (f : G ⟶ Spec (.of k)) [GrpObj (Over.mk f)] [LocallyOfFiniteType f] :
    (∀ Z ∈ irreducibleComponents G, ∀ Z' ∈ irreducibleComponents G,
      topologicalKrullDim Z = topologicalKrullDim Z') ∧
    (∀ g : G, topologicalKrullDim G =
      ⨅ U : TopologicalSpace.OpenNhdsOf g, topologicalKrullDim U) ∧
    ∀ g : G, IsClosed ({g} : Set G) → topologicalKrullDim G = ringKrullDim (G.presheaf.stalk g) :=
  have : JacobsonSpace G := LocallyOfFiniteType.jacobsonSpace f
  have : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have h (x : G) (hx : IsClosed {x}) := ringKrullDim_stalk_eq_of_grpObj_of_isClosed f hx
  have hG (g : G) := @topologicalKrullDim_eq_of_forall_isClosed _ _ _ h ⟨g⟩
  have hU (g : G) (U : TopologicalSpace.OpenNhdsOf g) :=
    topologicalKrullDim_opens_eq_of_forall_isClosed h U.toOpens ⟨g, U.mem⟩
  ⟨fun _ hZ _ hZ' ↦ (topologicalKrullDim_irreducibleComponent_eq_of_forall_isClosed h hZ).trans
      (topologicalKrullDim_irreducibleComponent_eq_of_forall_isClosed h hZ').symm,
    fun g ↦ (hG g).trans ((iInf_congr (hU g)).trans iInf_const).symm,
    fun g hg ↦ (hG g).trans (h g hg).symm⟩

end WantedExt.AlgebraicGeometry.GroupSchemeEquidimensional
