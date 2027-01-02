/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.KrullDimension
import Mathlib.RingTheory.KrullDimension.Field
import MathlibExt.RingTheory.KrullDimension.DimensionFormula

/-!
# The dimension of an irreducible scheme locally of finite type over a field

Let `X` be an irreducible scheme, locally of finite type over a field.

* `AlgebraicGeometry.coheight_eq_topologicalKrullDim_of_isClosed`: every closed point of `X` has
  codimension `dim X`.
* `AlgebraicGeometry.topologicalKrullDim_opens_eq`: every nonempty open subset of `X` has the
  dimension of `X`.

Here the codimension of a point `x` is `Order.coheight x` for the specialization order. It is the
dimension of the local ring at `x`, by Mathlib's `ringKrullDim_stalk_eq_coheight`.

## Proof

Let `U` be a nonempty affine open subset of `X`. Its ring of functions modulo the nilradical is a
finitely generated domain over the field. By the dimension formula, every maximal ideal has the
height `dim U`, so every closed point of `X` in `U` has the codimension `dim U`. Every nonempty open
subset of `X` contains a closed point of `X`, and `X` is irreducible, so two nonempty affine open
subsets have a closed point of `X` in common, and hence the same dimension. As the codimension of a
point is at most the dimension of an affine open subset which contains it, this common value is
`dim X`. The second statement follows from the first one for `X` and for the open subset, at a
closed point of `X` in the open subset.

The file `MathlibExt.AlgebraicGeometry.FibreDimension` contains a related private argument, for an
integral scheme over an algebraically closed field.

## References

* [The Stacks project authors, *The Stacks Project* (Tag 0A21, Lemma 33.20.3)][stacks-project]
-/

public section

open CategoryTheory TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

-- Let `A` be a finitely generated algebra over a field with an irreducible spectrum. Every maximal
-- ideal of `A` has the height `dim A`.
private theorem height_eq_ringKrullDim_of_isMaximal (k : Type u) [Field k] {A : Type u}
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [IrreducibleSpace (PrimeSpectrum A)]
    (m : Ideal A) [hm : m.IsMaximal] : (m.height : WithBot ℕ∞) = ringKrullDim A := by
  -- the prime ideals of `A` are those of the domain `A ⧸ N`
  let N := nilradical A
  have hN : N.IsPrime := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 ‹_›
  let e : PrimeSpectrum (A ⧸ N) ≃o PrimeSpectrum A :=
    N.primeSpectrumQuotientOrderIsoZeroLocus.trans
      ((Set.orderIsoOfEq _ _ PrimeSpectrum.zeroLocus_nilradical).trans OrderIso.Set.univ)
  let x : PrimeSpectrum A := ⟨m, hm.isPrime⟩
  let q := e.symm x
  have hq : q.asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isMax_iff]
    exact (e.symm.isMax_apply).2 ((PrimeSpectrum.isMax_iff).2 hm)
  have h := Algebra.height_add_ringKrullDim_quotient (K := k) q.asIdeal
  rw [ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hq),
    add_zero, PrimeSpectrum.height_eq_orderHeight, Order.height_orderIso] at h
  rw [show m = x.asIdeal from rfl, PrimeSpectrum.height_eq_orderHeight, h]
  exact Order.krullDim_eq_of_orderIso e

-- The codimension of a point is the height of its ideal in an affine open subset.
private theorem coheight_eq_height {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    Order.coheight x.1 = (hU.primeIdealOf x).asIdeal.height := by
  have := hU.isLocalization_stalk x
  have h := ringKrullDim_stalk_eq_coheight x.1
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (hU.primeIdealOf x).asIdeal
    (X.presheaf.stalk x.1)] at h
  exact (WithBot.coe_injective h).symm

-- A nonempty open subset of an irreducible scheme is irreducible.
private theorem irreducibleSpace_opens {X : Scheme.{u}} [IrreducibleSpace X] (U : X.Opens)
    (hU : (U : Set X).Nonempty) : IrreducibleSpace U :=
  Subtype.irreducibleSpace ⟨hU, (PreirreducibleSpace.isPreirreducible_univ (X := X)).open_subset
    U.isOpen (Set.subset_univ _)⟩

variable {k : Type u} [Field k] {X : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Spec (.of k))
  [LocallyOfFiniteType f]

include f

-- The codimension of a closed point is the dimension of every affine open subset which contains it.
private theorem coheight_eq_ringKrullDim {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hxU : x ∈ U) (hx : IsClosed {x}) :
    (Order.coheight x : WithBot ℕ∞) = ringKrullDim Γ(X, U) := by
  let φ : CommRingCat.of k ⟶ Γ(X, U) := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U le_top
  have hφ : φ.hom.FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top _) hU le_top).comp (.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  let : Algebra k Γ(X, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := hφ
  have : IrreducibleSpace U := irreducibleSpace_opens U ⟨x, hxU⟩
  have : IrreducibleSpace (PrimeSpectrum Γ(X, U)) :=
    hU.isoSpec.hom.homeomorph.irreducibleSpace_iff.1 this
  have := hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hxU⟩ hx
  rw [coheight_eq_height hU ⟨x, hxU⟩]
  exact height_eq_ringKrullDim_of_isMaximal k _

/-- **Closed points have the codimension `dim X`.** Let `X` be an irreducible scheme, locally of
finite type over a field. Then every closed point of `X` has codimension `dim X`; equivalently, the
local ring at a closed point has dimension `dim X`.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0A21, Lemma 33.20.3, items (2) and
(3))][stacks-project]. -/
theorem coheight_eq_topologicalKrullDim_of_isClosed {x : X} (hx : IsClosed {x}) :
    (Order.coheight x : WithBot ℕ∞) = topologicalKrullDim X := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
  refine (Order.coheight_le_krullDim x).antisymm ?_
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun y ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  -- a closed point in both affine open subsets
  obtain ⟨z, ⟨hzU, hzV⟩, hz⟩ := nonempty_inter_closedPoints
    (nonempty_preirreducible_inter U.isOpen V.isOpen ⟨x, hxU⟩ ⟨y, hyV⟩)
    (U.isOpen.inter V.isOpen).isLocallyClosed
  calc
    (Order.coheight y : WithBot ℕ∞) = (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.height := by
      rw [coheight_eq_height hV ⟨y, hyV⟩]
    _ ≤ ringKrullDim Γ(X, V) :=
      Ideal.height_le_ringKrullDim_of_ne_top (hV.primeIdealOf ⟨y, hyV⟩).isPrime.ne_top
    _ = Order.coheight z := (coheight_eq_ringKrullDim f hV hzV hz).symm
    _ = ringKrullDim Γ(X, U) := coheight_eq_ringKrullDim f hU hzU hz
    _ = Order.coheight x := (coheight_eq_ringKrullDim f hU hxU hx).symm

/-- **Nonempty open subsets have the dimension `dim X`.** Let `X` be an irreducible scheme, locally
of finite type over a field. Then every nonempty open subset of `X` has the dimension of `X`.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0A21, Lemma 33.20.3, item
(3))][stacks-project]. -/
theorem topologicalKrullDim_opens_eq (U : X.Opens) [Nonempty U] :
    topologicalKrullDim U = topologicalKrullDim X := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have : IrreducibleSpace (U : Scheme.{u}) :=
    irreducibleSpace_opens U (Set.nonempty_coe_sort.1 ‹Nonempty U›)
  obtain ⟨x, hxU, hx⟩ := nonempty_inter_closedPoints (Set.nonempty_coe_sort.1 ‹Nonempty U›)
    U.isOpen.isLocallyClosed
  let y : (U : Scheme.{u}) := ⟨x, hxU⟩
  have hy : IsClosed {y} := by
    have h : ({y} : Set (U : Scheme.{u})) = U.ι ⁻¹' {x} := by
      ext z
      exact ⟨fun h ↦ congrArg U.ι h, fun h ↦ Subtype.ext h⟩
    rw [h]
    exact (show IsClosed {x} from hx).preimage U.ι.continuous
  have h₁ := coheight_eq_topologicalKrullDim_of_isClosed (U.ι ≫ f) hy
  have h₂ : Order.coheight (U.ι y) = Order.coheight y := coheight_eq_of_isOpenImmersion U.ι
  have h₃ := coheight_eq_topologicalKrullDim_of_isClosed f (show IsClosed {x} from hx)
  exact h₁.symm.trans ((congrArg _ h₂.symm).trans h₃)

end AlgebraicGeometry
