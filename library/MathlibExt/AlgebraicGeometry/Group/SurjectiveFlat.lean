/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import MathlibExt.AlgebraicGeometry.AbelianSchemeCat
public import MathlibExt.AlgebraicGeometry.GroupSchemeTranslates
import Mathlib.AlgebraicGeometry.ResidueField
import MathlibExt.AlgebraicGeometry.SmoothReduced
import MathlibExt.RingTheory.LocalRing.FlatTower

/-!
# Flatness of surjective homomorphisms onto reduced group schemes

Let `f : G → H` be a surjective homomorphism of group schemes over a field, with `H` reduced.
Choose a generic point of a component of `H` and a point of `G` above it. Writing `W` for the
spectrum of its residue field, we get `j : W → G` such that `fj` is flat: the local ring of
`H` at the chosen generic point is a field.

The map `p : G × W → G` sending `(g,w)` to `g · j(w)` is a flat surjection, since it is a shear
followed by a projection. The composite `fp` is flat too: it factors as `id × (fj)` followed
by the shear `(g,h) ↦ (g, f(g) · h)` and the projection to `H`. Flatness descends along `p`.
No finite type assumption is used in this argument.

## References

* Related work: [J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type
  over a Field* (Proposition 1.70, p. 28)][milne2022algebraicgroups] (not read; unverified).
* Related work: [D. Robert, *Theory of Abelian Varieties and Their Moduli Spaces*
  (Proposition B.1.4, pp. 86–87)][robert2023theory] (not read; unverified).
-/

public section

open CategoryTheory Limits MonoidalCategory MonObj CartesianMonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry

-- Descent on local rings. A local flat map of local rings is faithfully flat.
private lemma flat_of_flat_cover {X Y Z : Scheme.{u}} (p : X ⟶ Y) (f : Y ⟶ Z)
    [Flat p] [Surjective p] (h : Flat (p ≫ f)) : Flat f := by
  apply Flat.of_stalkMap
  intro y
  obtain ⟨x, rfl⟩ := p.surjective y
  have h₁ := Flat.stalkMap (p ≫ f) x
  rw [Scheme.Hom.stalkMap_comp] at h₁
  let := (f.stalkMap (p x)).hom.toAlgebra
  let := (p.stalkMap x).hom.toAlgebra
  let := ((p.stalkMap x).hom.comp (f.stalkMap (p x)).hom).toAlgebra
  have : IsScalarTower (Z.presheaf.stalk (f (p x))) (Y.presheaf.stalk (p x))
      (X.presheaf.stalk x) := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Flat (Z.presheaf.stalk (f (p x))) (X.presheaf.stalk x) := h₁
  have : Module.FaithfullyFlat (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _ (Flat.stalkMap p x)
      (p.toLRSHom.prop x)
  exact LocalCritPort.flat_of_faithfullyFlat_of_flat (Z.presheaf.stalk (f (p x)))
    (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)

-- Right multiplication in the first variable, with multiplier depending on the second.
private noncomputable def rightShear {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G W : C} [GrpObj G] (j : W ⟶ G) : G ⊗ W ≅ G ⊗ W where
  hom := lift (fst G W * (snd G W ≫ j)) (snd G W)
  inv := lift (fst G W * (snd G W ≫ j)⁻¹) (snd G W)
  hom_inv_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, GrpObj.comp_inv]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul]

variable {k : Type u} [Field k] {G H W : Over (Spec (.of k))}

-- Taking the product with a fixed scheme over the base is a base change.
private lemma flat_tensor_right (G : Over (Spec (.of k))) (u : W ⟶ H) (hu : Flat u.left) :
    Flat (G ◁ u).left := by
  have h : IsPullback (snd G W).left (G ◁ u).left u.left (snd G H).left := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback G.hom H.hom).flip
    · rw [← Over.fst_left, ← Over.comp_left, whiskerLeft_fst, Over.w]
      exact (IsPullback.of_hasPullback G.hom W.hom).flip
    · rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  exact MorphismProperty.of_isPullback h hu

variable [GrpObj G] [GrpObj H] (f : G ⟶ H) [IsMonHom f]

private lemma flat_of_flat_point (j : W ⟶ G) [Nonempty W.left] (hj : Flat (j ≫ f).left) :
    Flat f.left := by
  have : Surjective W.hom := by
    obtain ⟨w⟩ : Nonempty W.left := inferInstance
    exact ⟨fun x ↦ ⟨w, Subsingleton.elim _ _⟩⟩
  let p := (rightShear j).hom ≫ fst G W
  have : Surjective p.left := by
    unfold p
    rw [Over.comp_left, Over.fst_left]
    infer_instance
  have : Flat p.left := by
    unfold p
    rw [Over.comp_left, Over.fst_left]
    infer_instance
  have he : p ≫ f = (G ◁ (j ≫ f)) ≫ (GrpObj.shearIso f).hom ≫ snd G H := by
    simp only [p, rightShear, Category.assoc, lift_fst, MonObj.mul_comp, GrpObj.shearIso_hom,
      lift_snd, ← Hom.mul_def, MonObj.comp_mul, whiskerLeft_fst_assoc, whiskerLeft_snd]
  apply flat_of_flat_cover p.left
  rw [← Over.comp_left, he, Over.comp_left, Over.comp_left, Over.snd_left]
  have := flat_tensor_right G (j ≫ f) hj
  infer_instance

/-- **Surjective homomorphisms onto reduced group schemes.** Let `G` and `H` be group schemes
over a field and `f : G ⟶ H` a surjective homomorphism over that field. If `H` is reduced,
then `f` is flat. -/
theorem flat_of_surjective_of_isMonHom [IsReduced H.left] [Surjective f.left] : Flat f.left := by
  let e := η[H].left (IsLocalRing.closedPoint k)
  have hZ : IsIrreducible (irreducibleComponent e) := isIrreducible_irreducibleComponent
  obtain ⟨x, hx⟩ := f.left.surjective hZ.genericPoint
  let j := G.left.fromSpecResidueField x
  let W := Over.mk (j ≫ G.hom)
  let a : W ⟶ G := Over.homMk j rfl
  have : Nonempty W.left := inferInstanceAs (Nonempty (Spec (G.left.residueField x)))
  apply flat_of_flat_point f a
  apply Flat.of_stalkMap
  intro w
  refine RingHom.Flat.of_isField (isField_stalk_of_closure_mem_irreducibleComponents _ _ ?_) _
  change closure {f.left (G.left.fromSpecResidueField x w)} ∈ irreducibleComponents H.left
  rw [Scheme.fromSpecResidueField_apply, hx, hZ.closure_genericPoint isClosed_irreducibleComponent]
  exact irreducibleComponent_mem_irreducibleComponents e

-- Retain the finite type hypotheses of the statement for group schemes of finite type.
/-- **Faithful flatness over a reduced target.** Let `f : G ⟶ H` be a homomorphism of group
schemes of finite type over a field. If `H` is reduced and `f` is surjective, then `f` is
faithfully flat, meaning flat and surjective. In particular, if `H` is smooth over the field
and `f` is surjective, then `f` is flat.

Related work: [J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type
over a Field* (Proposition 1.70, p. 28)][milne2022algebraicgroups] (not read; unverified);
[D. Robert, *Theory of Abelian Varieties and Their Moduli Spaces* (Proposition B.1.4,
pp. 86–87)][robert2023theory] (not read; unverified). -/
@[nolint unusedArguments]
theorem faithfullyFlat_of_surjective_of_isMonHom [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]
    [LocallyOfFiniteType H.hom] [QuasiCompact H.hom] [Surjective f.left] :
    (IsReduced H.left → Flat f.left ∧ Surjective f.left) ∧ (Smooth H.hom → Flat f.left) := by
  refine ⟨fun h ↦ ⟨flat_of_surjective_of_isMonHom f, inferInstance⟩, fun h ↦ ?_⟩
  have := isReduced_of_smooth_over_field h
  exact flat_of_surjective_of_isMonHom f

end AlgebraicGeometry

open AlgebraicGeometry

/-- **Flatness of isogenies of abelian varieties.** Let `A` and `B` be abelian varieties over
any field, that is, smooth proper geometrically connected group schemes over the field. An
isogeny `A ⟶ B` (a finite surjective homomorphism) is flat. -/
theorem MathlibExt.AbelianSchemeCat.IsIsogeny.flat {k : Type u} [Field k]
    {A B : MathlibExt.AbelianVarietyCat k} {φ : A ⟶ B}
    (h : MathlibExt.AbelianSchemeCat.IsIsogeny φ) : Flat φ.hom.hom.hom.left := by
  have := h.2
  exact (faithfullyFlat_of_surjective_of_isMonHom φ.hom.hom.hom).2 inferInstance
