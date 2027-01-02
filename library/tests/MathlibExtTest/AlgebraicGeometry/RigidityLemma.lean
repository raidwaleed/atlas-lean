/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RigidityLemma
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
import MathlibExt.AlgebraicGeometry.GeometricConstantSections

/-!
# Tests for the rigidity lemma

Let `X` be a proper and geometrically integral scheme over a field `k`, `Y` a connected and locally
Noetherian scheme over `k`, `Z` a separated scheme over `k` and `f : X × Y ⟶ Z` a morphism over `k`.
Let `y` be a point of `Y` such that the restriction of `f` to the fibre `X × {y}` factors through
the spectrum of the residue field of `y`. Then `f` factors through the projection to `Y`.

The hypothesis on the geometric fibres is necessary. Let `L` be a field extension of `k` with
`L ≠ k`. The identity of `Spec L` maps the only fibre of `Spec L ⟶ Spec k` to a point, but it does
not factor through `Spec L ⟶ Spec k`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

namespace MathlibExt.AlgebraicGeometry.RigidityLemma

-- The rigidity theorem for products over a field.
example {k : Type u} [Field k] {X Y Z : Scheme.{u}} (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k))
    (c : Z ⟶ Spec (.of k)) [IsProper a] [GeometricallyIntegral a] [ConnectedSpace Y]
    [IsLocallyNoetherian Y] [IsSeparated c] (f : pullback a b ⟶ Z)
    (hf : f ≫ c = pullback.snd a b ≫ b) (y : Y) (z : Spec (Y.residueField y) ⟶ Z)
    (hz : (pullback.snd a b).fiberι y ≫ f = (pullback.snd a b).fiberToSpecResidueField y ≫ z) :
    ∃ g : Y ⟶ Z, pullback.snd a b ≫ g = f := by
  let α : pullback a b ⟶ pullback c b := pullback.lift f (pullback.snd a b) hf
  let q := (pullback.snd a b).fiberToSpecResidueField y
  have hz' : z ≫ c = Y.fromSpecResidueField y ≫ b := by
    have : Epi q := by
      have : GeometricallyIntegral q := inferInstanceAs
        (GeometricallyIntegral (pullback.snd (pullback.snd a b) (Y.fromSpecResidueField y)))
      have : IsProper q := inferInstanceAs
        (IsProper (pullback.snd (pullback.snd a b) (Y.fromSpecResidueField y)))
      exact Flat.epi_of_flat_of_surjective _
    rw [← cancel_epi q, ← Category.assoc, ← hz, Category.assoc, hf, ← Category.assoc,
      Scheme.Hom.fiber_fac, Category.assoc]
  let w : Spec (Y.residueField y) ⟶ pullback c b := pullback.lift z (Y.fromSpecResidueField y) hz'
  have hw : (pullback.snd a b).fiberι y ≫ α = q ≫ w := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, hz]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Scheme.Hom.fiber_fac]
  obtain ⟨g, -, hg⟩ := exists_section_comp_eq (pullback.snd a b) (fun Ω _ _ p ↦
    HasConstantGlobalSections.of_geometricallyIntegral (pullback.snd (pullback.snd a b) p))
    (pullback.snd c b) (α := α) (pullback.lift_snd _ _ _) (s := y)
    (v' := w (IsLocalRing.closedPoint _)) (by
      rintro v hv
      obtain ⟨v, rfl⟩ : v ∈ Set.range ((pullback.snd a b).fiberι y) := by
        rw [Scheme.Hom.range_fiberι]
        exact hv
      rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]
      exact congrArg w (Subsingleton.elim (α := PrimeSpectrum (Y.residueField y)) _ _))
  exact ⟨g ≫ pullback.fst c b, by rw [← Category.assoc, hg, pullback.lift_fst]⟩

-- The identity of the spectrum of a nontrivial field extension does not factor.
example {k L : Type u} [Field k] [Field L] [Algebra k L]
    (h : ¬ Function.Surjective (algebraMap k L)) : ¬ ∃ α' : Spec (.of k) ⟶ Spec (.of L),
      Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ α' = 𝟙 _ := by
  rintro ⟨α', hα'⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective α'
  rw [← Spec.map_comp, ← Spec.map_id] at hα'
  have h₁ := Spec.map_injective hα'
  exact h fun x ↦ ⟨φ.hom x, congrArg (fun θ : CommRingCat.of L ⟶ CommRingCat.of L ↦ θ.hom x) h₁⟩

end MathlibExt.AlgebraicGeometry.RigidityLemma
