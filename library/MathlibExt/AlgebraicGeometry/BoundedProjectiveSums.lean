/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedDeterminantTransportModels
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Split sums of bounded projective complexes

For bounded complexes of finite projectives over a commutative ring, every derived
morphism has a cochain representative, and cochain maps with the same derived image
are homotopic. In a termwise product of two such complexes, if the second represents
zero, inclusion of the first factor becomes an isomorphism in the derived category.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] (A B C : Complex R)

/-- The object of the standard derived category represented by a bounded complex of finite
projective modules over a commutative ring. -/
abbrev obj := Q.obj A.cochain

/-- A bounded cochain complex of finite projectives over a commutative ring is K-projective. -/
lemma kProjective : A.cochain.IsKProjective := by
  obtain ⟨_, b, h⟩ := A.bounded
  have : A.cochain.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ b).2
    (fun i hi => h i (Or.inr hi))
  exact CochainComplex.isKProjective_of_projective _ b

/-- For every derived morphism between two bounded complexes of finite projectives over a
commutative ring, there exists a cochain map whose derived image is that morphism. -/
lemma exists_map (f : A.obj ⟶ B.obj) : ∃ a : A.cochain ⟶ B.cochain, Q.map a = f := by
  have := kProjective A
  let i := quotientCompQhIso (ModuleCat.{0} R)
  let F := HomotopyCategory.quotient (ModuleCat.{0} R) (ComplexShape.up ℤ)
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective A.cochain
    (F.obj B.cochain)).surjective (i.hom.app _ ≫ f ≫ i.inv.app _)
  refine ⟨F.preimage g, ?_⟩
  apply (cancel_epi (i.hom.app A.cochain)).mp
  rw [← quotientCompQhIso_hom_naturality, Functor.map_preimage, hg]
  simp [i]

/-- For bounded complexes of finite projectives over a commutative ring, construct a
homotopy between two cochain maps when their images in the derived category are equal. -/
def homotopyOfMapEq (a b : A.cochain ⟶ B.cochain) (h : Q.map a = Q.map b) : Homotopy a b := by
  have := kProjective A
  apply HomotopyCategory.homotopyOfEq
  apply (CochainComplex.IsKProjective.Qh_map_bijective A.cochain _).injective
  apply (cancel_mono ((quotientCompQhIso _).hom.app B.cochain)).mp
  rw [quotientCompQhIso_hom_naturality, quotientCompQhIso_hom_naturality, h]

/-- The termwise product of two bounded complexes of finite projectives over a commutative ring,
viewed as a cochain complex. -/
def prodCochain : CochainComplex (ModuleCat.{0} R) ℤ := {
    X := fun i => ModuleCat.of R (A.cochain.X i × B.cochain.X i)
    d := fun i j => ModuleCat.ofHom ((A.cochain.d i j).hom.prodMap (B.cochain.d i j).hom)
    shape := by
      intro i j h
      rw [A.cochain.shape i j h, B.cochain.shape i j h]
      rfl
    d_comp_d' := by
      intro i j k _ _
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Prod.ext
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (A.cochain.d_comp_d i j k)) x.1)
        (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (B.cochain.d_comp_d i j k)) x.2) }

/-- The termwise product of two bounded complexes of finite projectives over a commutative ring,
with its induced bounds and finite projective terms. -/
def prod : Complex R where
  cochain := A.prodCochain B
  bounded := by
    obtain ⟨a, b, ha⟩ := A.bounded
    obtain ⟨c, d, hb⟩ := B.bounded
    refine ⟨min a c, max b d, fun i hi => ?_⟩
    have := ModuleCat.isZero_iff_subsingleton.mp (ha i (by omega))
    have := ModuleCat.isZero_iff_subsingleton.mp (hb i (by omega))
    exact ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton
      (A.cochain.X i × B.cochain.X i)))
  finite i := inferInstanceAs (Module.Finite R (A.cochain.X i × B.cochain.X i))
  projective i := inferInstanceAs (Module.Projective R (A.cochain.X i × B.cochain.X i))

/-- Include the first of two bounded complexes of finite projectives over a commutative ring
into their termwise product. -/
def incl : A.cochain ⟶ (A.prod B).cochain where
  f i := ModuleCat.ofHom (LinearMap.inl R (A.cochain.X i) (B.cochain.X i))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (map_zero (B.cochain.d i j).hom)

/-- Include the second of two bounded complexes of finite projectives over a commutative ring
into their termwise product. -/
def incl₂ : B.cochain ⟶ (A.prod B).cochain where
  f i := ModuleCat.ofHom (LinearMap.inr R (A.cochain.X i) (B.cochain.X i))
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext (map_zero (A.cochain.d i j).hom) rfl

/-- Project the product of two bounded complexes of finite projectives over a commutative ring
onto its first factor. -/
def proj : (A.prod B).cochain ⟶ A.cochain where
  f i := ModuleCat.ofHom (LinearMap.fst R (A.cochain.X i) (B.cochain.X i))
  comm' _ _ _ := rfl

/-- Project the product of two bounded complexes of finite projectives over a commutative ring
onto its second factor. -/
def proj₂ : (A.prod B).cochain ⟶ B.cochain where
  f i := ModuleCat.ofHom (LinearMap.snd R (A.cochain.X i) (B.cochain.X i))
  comm' _ _ _ := rfl

/-- For two bounded complexes of finite projectives over a commutative ring, projecting onto the
first summand retracts its inclusion. -/
@[simp] lemma incl_proj : A.incl B ≫ A.proj B = 𝟙 _ := rfl
/-- For two bounded complexes of finite projectives over a commutative ring, projecting onto the
second summand retracts its inclusion. -/
@[simp] lemma incl₂_proj₂ : A.incl₂ B ≫ A.proj₂ B = 𝟙 _ := rfl

private lemma prod_id : A.proj B ≫ A.incl B + A.proj₂ B ≫ A.incl₂ B = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (x.1, (0 : B.cochain.X i)) + ((0 : A.cochain.X i), x.2) = x
  simp
  rfl

/-- For two bounded complexes of finite projectives over a commutative ring, if the
second represents zero, the first inclusion and projection give inverse isomorphisms in
the derived category. -/
def stabilize (h : IsZero B.obj) : A.obj ≅ (A.prod B).obj where
  hom := Q.map (A.incl B)
  inv := Q.map (A.proj B)
  hom_inv_id := by rw [← Functor.map_comp, incl_proj, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    have hz : Q.map (A.proj₂ B) = 0 := h.eq_of_tgt _ _
    have hh := congrArg Q.map (A.prod_id B)
    rw [Functor.map_add, Functor.map_comp, Functor.map_comp, hz, zero_comp, add_zero,
      CategoryTheory.Functor.map_id] at hh
    exact hh

/-- If two bounded complexes of finite projectives over a commutative ring both represent zero
in the derived category, their product also represents zero. -/
lemma prod_zero (ha : IsZero A.obj) (hb : IsZero B.obj) : IsZero (A.prod B).obj :=
  ha.of_iso (A.stabilize B hb).symm

variable {A B C} {D : Complex R}

/-- Two cochain isomorphisms between bounded complexes of finite projectives over a commutative
ring induce a componentwise cochain isomorphism on their products. -/
def prodIso (e : A.cochain ≅ B.cochain) (f : C.cochain ≅ D.cochain) :
    (A.prod C).cochain ≅ (B.prod D).cochain :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    (((HomologicalComplex.eval _ _ i).mapIso e).toLinearEquiv.prodCongr
      ((HomologicalComplex.eval _ _ i).mapIso f).toLinearEquiv).toModuleIso) (by
    intro i j _
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Prod.ext
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.comm i j)) x.1)
      (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (f.hom.comm i j)) x.2))

/-- The product of two cochain isomorphisms between bounded complexes of finite projectives over
a commutative ring restricts to the first isomorphism along the first inclusions. -/
lemma incl_prodIso (e : A.cochain ≅ B.cochain) (f : C.cochain ≅ D.cochain) :
    A.incl C ≫ (prodIso (A := A) (B := B) (C := C) (D := D) e f).hom = e.hom ≫ B.incl D := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext rfl (map_zero (f.hom.f i).hom)

variable (A B C)

/-- Reassociate a product of three bounded complexes of finite projectives over a commutative
ring by a cochain isomorphism. -/
def assocIso : ((A.prod B).prod C).cochain ≅ (A.prod (B.prod C)).cochain :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    (LinearEquiv.prodAssoc R (A.cochain.X i) (B.cochain.X i) (C.cochain.X i)).toModuleIso)
    (fun _ _ _ => rfl)

/-- Exchange the factors of the product of two bounded complexes of finite projectives over a
commutative ring by a cochain isomorphism. -/
def swapIso : (A.prod B).cochain ≅ (B.prod A).cochain :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    (LinearEquiv.prodComm R (A.cochain.X i) (B.cochain.X i)).toModuleIso)
    (fun _ _ _ => rfl)

/-- For three bounded complexes of finite projectives over a commutative ring, reassociation
takes the iterated first inclusion to the first inclusion. -/
lemma incl_assoc : A.incl B ≫ (A.prod B).incl C ≫ (A.assocIso B C).hom =
    A.incl (B.prod C) := rfl

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex
