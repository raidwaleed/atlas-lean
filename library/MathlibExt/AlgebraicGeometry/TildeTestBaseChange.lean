/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps
import MathlibExt.AlgebraicGeometry.Modules.SectionPullback

/-!
# Restricting a coefficient map to étale tests

We first compose pullback units on global sections. Pasting these units over a triangle
gives restriction of sections of a pulled back module. The two paths around a square of
tests then reduce to restriction along the same composite.
-/

open CategoryTheory Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels
open MathlibExt.AlgebraicGeometry.ClassicalComplexCoefficientMaps

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.TildeTestBaseChange

universe u

set_option backward.isDefEq.respectTransparency false

open Scheme.Modules

variable {W X Y Z : Scheme.{u}}

/-- Naturality of the pullback unit on global sections for a scheme map and a module morphism,
obtained by evaluating the adjunction unit's naturality. -/
@[reassoc]
private theorem unit_naturality (f : X ⟶ Y) {M N : Y.Modules} (a : M ⟶ N) :
    a.app ⊤ ≫ globalPullbackUnit f N =
      globalPullbackUnit f M ≫ ((pullback f).map a).app ⊤ := by
  have h := (pullbackPushforwardAdjunction f).unit.naturality a
  simp only [globalPullbackUnit, eqToIso.hom, eqToHom_refl]
  exact congrArg (fun b => b.app ⊤) h

/-- The global pullback units compose by `PullSections.pullbackComp_inv_app_localPullback`
applied on the top open. -/
private theorem unit_comp (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    globalPullbackUnit g M ≫ globalPullbackUnit f ((pullback g).obj M) =
      globalPullbackUnit (f ≫ g) M ≫ ((pullbackComp f g).inv.app M).app ⊤ := by
  ext m
  exact (PullSections.pullbackComp_inv_app_localPullback f g M ⊤ m).symm

private def restrict (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z) (h : f ≫ g = p) (M : Z.Modules) :
    Γ((pullback g).obj M, ⊤) ⟶ Γ((pullback p).obj M, ⊤) :=
  globalPullbackUnit f _ ≫ ((pullbackComp f g ≪≫ pullbackCongr h).hom.app M).app ⊤

/-- Pulling a module map past restriction uses `unit_naturality` and naturality of the
composition comparison. -/
@[reassoc]
private theorem restrict_naturality (f : X ⟶ Y) (g : Y ⟶ Z) (p : X ⟶ Z)
    (h : f ≫ g = p) {M N : Z.Modules} (a : M ⟶ N) :
    ((pullback g).map a).app ⊤ ≫ restrict f g p h N =
      restrict f g p h M ≫ ((pullback p).map a).app ⊤ := by
  unfold restrict
  rw [unit_naturality_assoc, Category.assoc, ← Hom.comp_app, ← Hom.comp_app]
  exact congrArg (fun b => globalPullbackUnit f _ ≫ b.app ⊤)
    ((pullbackComp f g ≪≫ pullbackCongr h).hom.naturality a)

/-- Compatibility of restriction with an extra pullback, by `pseudofunctor_associativity`. -/
@[reassoc]
private theorem restrict_pullback (f : W ⟶ X) (g : X ⟶ Y) (p : W ⟶ Y) (h : f ≫ g = p)
    (q : Y ⟶ Z) (M : Z.Modules) :
    restrict f g p h ((pullback q).obj M) ≫ ((pullbackComp p q).hom.app M).app ⊤ =
      ((pullbackComp g q).hom.app M).app ⊤ ≫
        restrict f (g ≫ q) (p ≫ q) (by rw [← h, Category.assoc]) M := by
  subst p
  have e := congrArg (fun a => a.app M) (pseudofunctor_associativity f g q)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp, eqToHom_app] at e
  unfold restrict
  simp only [Category.assoc, unit_naturality_assoc, ← Hom.comp_app]
  congr 2
  simp only [Iso.trans_hom, pullbackCongr, eqToIso.hom, eqToHom_refl, Category.comp_id]
  have a := congrArg (fun b => (pullback f).map ((pullbackComp g q).hom.app M) ≫
    (pullbackComp f (g ≫ q)).hom.app M ≫ b) e
  simpa [← Functor.map_comp_assoc] using a

/-- Successive triangle restrictions paste by `unit_comp` and `restrict_pullback`. -/
private theorem restrict_comp (f : W ⟶ X) (g : X ⟶ Y) (q : Y ⟶ Z)
    (p : X ⟶ Z) (r : W ⟶ Z) (h : g ≫ q = p) (i : f ≫ p = r) (M : Z.Modules) :
    restrict g q p h M ≫ restrict f p r i M =
      restrict (f ≫ g) q r (by rw [Category.assoc, h, i]) M := by
  subst p
  subst r
  have e := restrict_pullback f g (f ≫ g) rfl q M
  change (globalPullbackUnit g ((pullback q).obj M) ≫ ((pullbackComp g q).hom.app M).app ⊤) ≫
    restrict f (g ≫ q) ((f ≫ g) ≫ q) (Category.assoc _ _ _).symm M = _
  rw [Category.assoc (globalPullbackUnit g _), ← e]
  simp only [restrict, pullbackCongr, Iso.trans_hom, eqToIso.hom, eqToHom_refl,
    Category.comp_id, Category.assoc]
  rw [← Category.assoc (globalPullbackUnit g _), unit_comp]
  simp [← Hom.comp_app]

/-- Move an inverse composition isomorphism through restriction by `restrict_pullback`. -/
@[reassoc]
private theorem restrict_inv (f : W ⟶ X) (g : X ⟶ Y) (p : W ⟶ Y) (h : f ≫ g = p)
    (q : Y ⟶ Z) (M : Z.Modules) :
    ((pullbackComp g q).inv.app M).app ⊤ ≫ restrict f g p h ((pullback q).obj M) =
      restrict f (g ≫ q) (p ≫ q) (by rw [← h, Category.assoc]) M ≫
        ((pullbackComp p q).inv.app M).app ⊤ := by
  have e := restrict_pullback_assoc f g p h q M (((pullbackComp p q).inv.app M).app ⊤)
  have a := congrArg (fun b => ((pullbackComp g q).inv.app M).app ⊤ ≫ b) e
  simpa [← Hom.comp_app, ← Category.assoc] using a

/-- Two factorizations of a test square give the same section map. -/
private theorem square {U V U' V' : Scheme.{u}} (q : Y ⟶ Z)
    (u : U ⟶ Z) (v : V ⟶ Z) (u' : U' ⟶ Y) (v' : V' ⟶ Y)
    (d : U ⟶ V) (d' : U' ⟶ V') (b : U' ⟶ U) (c : V' ⟶ V)
    (hd : d ≫ v = u) (hd' : d' ≫ v' = u') (hb : b ≫ u = u' ≫ q) (hc : c ≫ v = v' ≫ q)
    (w : b ≫ d = d' ≫ c) {M : Z.Modules} {N : Y.Modules} (a : (pullback q).obj M ⟶ N) :
    restrict d v u hd M ≫ restrict b u (u' ≫ q) hb M ≫
      ((pullbackComp u' q).inv.app M).app ⊤ ≫ ((pullback u').map a).app ⊤ =
      (restrict c v (v' ≫ q) hc M ≫ ((pullbackComp v' q).inv.app M).app ⊤ ≫
        ((pullback v').map a).app ⊤) ≫ restrict d' v' u' hd' N := by
  simp only [Category.assoc, restrict_naturality, restrict_inv_assoc]
  rw [← Category.assoc (restrict d _ _ _ _), ← Category.assoc (restrict c _ _ _ _),
    restrict_comp, restrict_comp]
  congr 2

open CategoryTheory.Limits.pullback (fst condition)

variable {A B : CommRingCat.{u}} {f : A ⟶ B}
  {K : CochainComplex (ModuleCat.{u} A) ℤ} {K' : CochainComplex (ModuleCat.{u} B) ℤ}
  (a : ((pullback (Spec.map f)).mapHomologicalComplex (.up ℤ)).obj
    (((tilde.functor A).mapHomologicalComplex (.up ℤ)).obj K) ⟶
      ((tilde.functor B).mapHomologicalComplex (.up ℤ)).obj K')

private theorem test_eq (n : ℤ) (U : (Spec A).Etale) :
    let b := fst U.hom (Spec.map f)
    let c := Limits.pullback.snd U.hom (Spec.map f)
    let M := (tilde.functor A).obj (K.X n)
    tildeCoefficientMapAtTest a n U =
      restrict b U.hom (c ≫ Spec.map f) condition M ≫
        ((pullbackComp c (Spec.map f)).inv.app M).app ⊤ ≫ ((pullback c).map (a.f n)).app ⊤ := by
  simp only [tildeCoefficientMapAtTest, restrict, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Hom.comp_app, Category.assoc]

private theorem zar_eq (M : ModuleCat.{u} A) {U V : (Spec A).Etale} (d : U ⟶ V) :
    zarEtaleRestriction A M d = restrict d.left V.hom U.hom (by cat_disch)
      ((tilde.functor A).obj M) := by
  simp only [zarEtaleRestriction, restrict, globalPullbackUnit, Category.assoc]

set_option maxHeartbeats 800000 in
-- Matching the two actual pullback projections with the base-changed test unfolds the limit cone.
/-- In every degree of a cochain map from the pullback of a tilde complex over `A` to a tilde
complex over `B` along `Spec.map f`, the section map commutes with every étale test arrow. -/
theorem restriction (n : ℤ) {U V : (Spec A).Etale} (d : U ⟶ V) :
    zarEtaleRestriction A (K.X n) d ≫ tildeCoefficientMapAtTest a n U =
      tildeCoefficientMapAtTest a n V ≫
        zarEtaleRestriction B (K'.X n) ((etaleBaseChange (Spec.map f)).map d) := by
  let F := etaleBaseChange (Spec.map f)
  have w : fst U.hom (Spec.map f) ≫ d.left = (F.map d).left ≫ fst V.hom (Spec.map f) := by
    simp [F, etaleBaseChange, MorphismProperty.Over.pullback_map_left]
  rw [zar_eq, test_eq, test_eq, zar_eq]
  exact square (Spec.map f) U.hom V.hom (Limits.pullback.snd U.hom (Spec.map f))
    (Limits.pullback.snd V.hom (Spec.map f)) d.left (F.map d).left
    (fst U.hom (Spec.map f)) (fst V.hom (Spec.map f)) (MorphismProperty.Over.w d)
    (MorphismProperty.Over.w (F.map d))
    condition condition w (M := (tilde.functor A).obj (K.X n)) (N := (tilde.functor B).obj
      (K'.X n)) (a.f n)

/-- Let `f : A ⟶ B` be a ring map and `a` a cochain map from the pullback along `Spec.map f`
of a tilde complex over `A` to a tilde complex over `B`. For every degree `n` and étale test
`U` over `Spec A`, `tildeCoefficientMapAtTest a n U` is semilinear for pullback of global
functions along the first projection from the base-changed test. This follows by applying
`Scheme.Modules.Hom.app_smul` to the adjoint of the composite defining the section map. -/
theorem map_smul (n : ℤ) (U : (Spec A).Etale) (r : Γ(U.left, ⊤))
    (s : Γ((pullback U.hom).obj ((tilde.functor A).obj (K.X n)), ⊤)) :
    tildeCoefficientMapAtTest a n U (r • s) =
      (fst U.hom (Spec.map f)).appTop r • tildeCoefficientMapAtTest a n U s := by
  let b := fst U.hom (Spec.map f)
  let c := Limits.pullback.snd U.hom (Spec.map f)
  let e := pullbackComp b U.hom ≪≫ pullbackCongr (show b ≫ U.hom = c ≫ Spec.map f from
    condition) ≪≫ (pullbackComp c (Spec.map f)).symm
  exact Hom.app_smul ((pullbackPushforwardAdjunction b).homEquiv _ _
    (e.hom.app ((tilde.functor A).obj (K.X n)) ≫ (pullback c).map (a.f n))) r s

private theorem map_square (b : W ⟶ X) (c : W ⟶ Y) (p : X ⟶ Z) (q : Y ⟶ Z)
    (e : pullback p ⋙ pullback b ≅ pullback q ⋙ pullback c)
    {M M' : Z.Modules} {N N' : Y.Modules} (d : M ⟶ M') (d' : N ⟶ N')
    (x : (pullback q).obj M ⟶ N) (y : (pullback q).obj M' ⟶ N')
    (h : (pullback q).map d ≫ y = x ≫ d') :
    ((pullback p).map d).app ⊤ ≫ globalPullbackUnit b ((pullback p).obj M') ≫
      (e.hom.app M').app ⊤ ≫ ((pullback c).map y).app ⊤ =
    (globalPullbackUnit b ((pullback p).obj M) ≫ (e.hom.app M).app ⊤ ≫
      ((pullback c).map x).app ⊤) ≫ ((pullback c).map d').app ⊤ := by
  have t := e.hom.naturality_assoc d ((pullback c).map y)
  simp only [Functor.comp_map] at t
  rw [← Functor.map_comp, h, Functor.map_comp] at t
  simp only [Category.assoc, unit_naturality_assoc, ← Hom.comp_app]
  exact congrArg (fun z => globalPullbackUnit b _ ≫ z.app ⊤) t

/-- The degreewise section maps of a cochain map of pulled back tilde complexes commute
with the two differentials on every étale test by `map_square`. -/
theorem differential (i j : ℤ) (U : (Spec A).Etale) :
    ((pullback U.hom).map ((tilde.functor A).map (K.d i j))).app ⊤ ≫
        tildeCoefficientMapAtTest a j U =
      tildeCoefficientMapAtTest a i U ≫
        ((pullback ((etaleBaseChange (Spec.map f)).obj U).hom).map
          ((tilde.functor B).map (K'.d i j))).app ⊤ := by
  let b := fst U.hom (Spec.map f)
  let c := Limits.pullback.snd U.hom (Spec.map f)
  let e := pullbackComp b U.hom ≪≫
    pullbackCongr (show b ≫ U.hom = c ≫ Spec.map f from condition) ≪≫
      (pullbackComp c (Spec.map f)).symm
  exact map_square b c U.hom (Spec.map f) e ((tilde.functor A).map (K.d i j))
    ((tilde.functor B).map (K'.d i j)) (a.f i) (a.f j) (a.comm i j).symm

end MathlibExt.AlgebraicGeometry.TildeTestBaseChange
