/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Finiteness

/-!
# Tests for the finiteness of coherent cohomology

The cohomology groups of a coherent sheaf on a proper scheme over the integers are finitely
generated abelian groups. Over a field, the cohomology spaces are finite-dimensional. If the
spectrum of an algebra `B` over a Noetherian ring `A` is proper over the spectrum of `A`, then `B`
is a finitely generated module over `A`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.FlatBaseChange (secAdd)

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

-- The base ring is the ring of the integers.
example {X : Scheme.{0}} (f : X ⟶ Spec (.of ℤ)) [IsProper f] {F : X.Modules} (hF : IsCoh F)
    (n : ℕ) : AddGroup.FG (H f F n) := by
  refine Module.Finite.iff_addGroup_fg.1 ?_
  convert (finCoh_of_isProper f hF).1 n
  exact Subsingleton.elim (α := Module ℤ (H f F n)) _ _

-- The base ring is a field.
example {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K)) [IsProper f]
    {F : X.Modules} (hF : IsCoh F) (n : ℕ) : FiniteDimensional K (H f F n) :=
  (finCoh_of_isProper f hF).1 n

-- An algebra whose spectrum is proper over a Noetherian ring is a finitely generated module.
example {A B : Type u} [CommRing A] [IsNoetherianRing A] [CommRing B] [Algebra A B]
    [IsProper (Spec.map (CommRingCat.ofHom (algebraMap A B)))] : Module.Finite A B := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap A B))
  have := isLocallyNoetherian_of_locallyOfFiniteType f
  have h := (finCoh_of_isProper f (isCoh_structureModule (X := Spec (.of B)))).1 0
  let e : Γ(Spec (.of B), ⊤) ≃+* B := (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv
  have he (a : A) : e (((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom a) = algebraMap A B a := by
    have h₁ := congrArg (fun φ ↦ φ.hom ((Scheme.ΓSpecIso (.of A)).inv a))
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A B)))
    refine h₁.trans ?_
    simp
  let ψ : H f (structureModule (Spec (.of B))) 0 →ₗ[A] B :=
    { toFun x := e (secAdd ⊤ (structureModule (Spec (.of B))) x)
      map_add' x y := (congrArg e (map_add (secAdd ⊤ _) x y)).trans (map_add e _ _)
      map_smul' a x := by
        refine (congrArg e (Internal.secAdd_smul f _ a x)).trans ((map_mul e _ _).trans ?_)
        rw [he, RingHom.id_apply, Algebra.smul_def] }
  exact Module.Finite.of_surjective ψ (e.surjective.comp (secAdd ⊤ _).surjective)

end MathlibExt.AlgebraicGeometry.ModulesCohomology
