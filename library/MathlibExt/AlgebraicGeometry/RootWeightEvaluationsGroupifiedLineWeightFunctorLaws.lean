/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootWeightEvaluations

/-!
# Functoriality of groupified root-weight line arrows

This module proves `groupifiedLineWeightFunctorLaws`, the identity and composition laws
for the fixed section-induced maps `RootWeightEvaluations.lineArrow`.

Source: Niels Borne and Angelo Vistoli, *Parabolic sheaves on logarithmic schemes*,
https://arxiv.org/abs/1001.0466v2, Proposition 5.2/Corollary 5.4 and
the root-weight functor used in Theorem 6.1.
-/

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.NativeTensorComparisons
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.AlgebraicLineBundleFamilies
open MathlibExt.AlgebraicGeometry.DeligneFaltingsCategories
open MathlibExt.AlgebraicGeometry.ParabolicSheafCategories
open MathlibExt.AlgebraicGeometry.RootWeightEvaluations

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

@[expose] public noncomputable section

private def insertSection {X : Scheme.{u}} {L : X.Modules}
    (s : Section L) (M : X.Modules) : M ⟶ moduleTensor X L M :=
  (tensorLeftUnit X M).inv ≫ tensorMap s (𝟙 M)

private theorem tensorMap_apply {X : Scheme.{u}} {L L' M M' : X.Modules}
    (f : L ⟶ L') (g : M ⟶ M') (U : X.Opensᵒᵖ)
    (l : ((forgetModules X).obj L).obj U) (m : ((forgetModules X).obj M).obj U) :
    ((forgetModules X).map (tensorMap f g)).app' U
      (((moduleAdjunction X).unit.app
        ((forgetModules X).obj L ⊗ (forgetModules X).obj M)).app' U (l ⊗ₜ m)) =
      ((moduleAdjunction X).unit.app
        ((forgetModules X).obj L' ⊗ (forgetModules X).obj M')).app' U
          (((forgetModules X).map f).app' U l ⊗ₜ ((forgetModules X).map g).app' U m) := by
  rw [tensorMap_eq]
  exact unit_naturality_apply X
    ((forgetModules X).map f ⊗ₘ (forgetModules X).map g) U (l ⊗ₜ m)

/-- For every scheme `X`, module `M`, open `U` and section `m` of `M` over `U`, the inverse of the
left unit isomorphism sends `m` to the class of `1 ⊗ m` in the sheaf tensor product. -/
private theorem leftUnit_inv_apply (X : Scheme.{u}) (M : X.Modules) (U : X.Opensᵒᵖ)
    (m : ((forgetModules X).obj M).obj U) :
    ((forgetModules X).map (tensorLeftUnit X M).inv).app' U m =
      ((moduleAdjunction X).unit.app
        ((forgetModules X).obj (structureModule X) ⊗ (forgetModules X).obj M)).app' U
          ((1 : X.sheaf.obj.obj U) ⊗ₜ m) := by
  have h : (forgetModules X).map (tensorLeftUnit X M).inv =
      (λ_ ((forgetModules X).obj M)).inv ≫ (moduleAdjunction X).unit.app _ := by
    rw [← cancel_mono ((forgetModules X).map (tensorLeftUnit X M).hom),
      ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.assoc, Iso.eq_inv_comp, Category.comp_id]
    exact (((moduleAdjunction X).homEquiv _ M).apply_symm_apply
      (λ_ ((forgetModules X).obj M)).hom).symm
  rw [h]
  rfl

private theorem insertSection_apply {X : Scheme.{u}} {L : X.Modules}
    (s : Section L) (M : X.Modules) (U : X.Opensᵒᵖ)
    (m : ((forgetModules X).obj M).obj U) :
    ((forgetModules X).map (insertSection s M)).app' U m =
      ((moduleAdjunction X).unit.app
        ((forgetModules X).obj L ⊗ (forgetModules X).obj M)).app' U
          (((forgetModules X).map s).app' U (1 : X.sheaf.obj.obj U) ⊗ₜ m) :=
  (congrArg _ (leftUnit_inv_apply X M U m)).trans (tensorMap_apply s (𝟙 M) U _ m)

private theorem tensorSection_apply {X : Scheme.{u}} {L M : X.Modules}
    (s : Section L) (t : Section M) (U : X.Opensᵒᵖ) :
    ((forgetModules X).map (tensorSection s t)).app' U (1 : X.sheaf.obj.obj U) =
      ((moduleAdjunction X).unit.app
        ((forgetModules X).obj L ⊗ (forgetModules X).obj M)).app' U
          (((forgetModules X).map s).app' U (1 : X.sheaf.obj.obj U) ⊗ₜ
            ((forgetModules X).map t).app' U (1 : X.sheaf.obj.obj U)) :=
  (congrArg _ (leftUnit_inv_apply X (structureModule X) U _)).trans (tensorMap_apply s t U _ _)

private theorem insertSection_natural {X : Scheme.{u}} {L M N : X.Modules}
    (s : Section L) (f : M ⟶ N) :
    f ≫ insertSection s N = insertSection s M ≫ tensorMap (𝟙 L) f := by
  ext U m
  exact (insertSection_apply s N (.op U) _).trans ((congrArg _
    (insertSection_apply s M (.op U) m)).trans (tensorMap_apply (𝟙 L) f (.op U) _ m)).symm

private theorem insertSection_assoc {X : Scheme.{u}} {L M : X.Modules}
    (s : Section L) (t : Section M) (N : X.Modules) :
    insertSection t N ≫ insertSection s (moduleTensor X M N) =
      insertSection (tensorSection s t) N ≫ (tensorAssociator X L M N).hom := by
  ext U n
  change ((forgetModules X).map (insertSection s (moduleTensor X M N))).app' (.op U)
    (((forgetModules X).map (insertSection t N)).app' (.op U) n) =
      ((forgetModules X).map (tensorAssociator X L M N).hom).app' (.op U)
        (((forgetModules X).map (insertSection (tensorSection s t) N)).app' (.op U) n)
  rw [insertSection_apply, insertSection_apply, insertSection_apply, tensorSection_apply]
  exact (tensorAssociator_hom_apply_tmul X L M N (.op U) _ _ n).symm

private theorem insertSection_post {X : Scheme.{u}} {L L' : X.Modules}
    (s : Section L) (f : L ⟶ L') (M : X.Modules) :
    insertSection (s ≫ f) M = insertSection s M ≫ tensorMap f (𝟙 M) := by
  dsimp only [insertSection]
  rw [Category.assoc, ← tensorMap_comp]
  simp only [Category.comp_id]

private theorem tensorSection_post {X : Scheme.{u}} {L L' M M' : X.Modules}
    (s : Section L) (t : Section M) (f : L ⟶ L') (g : M ⟶ M') :
    tensorSection (s ≫ f) (t ≫ g) = tensorSection s t ≫ tensorMap f g := by
  simp only [tensorSection, tensorMap_comp, Category.assoc]

private def groupSection {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D) (p : P) :
    Section (G.line (Algebra.GrothendieckGroup.of p)) :=
  D.sectionMap p ≫ (G.positive p).inv

private theorem groupSection_unit {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D) :
    groupSection G 1 ≫
      eqToHom (congrArg G.line (map_one Algebra.GrothendieckGroup.of)) ≫ G.unit.hom =
        𝟙 (structureModule Y) := by
  dsimp only [groupSection]
  rw [Category.assoc, ← G.positive_unit, Iso.inv_hom_id_assoc]
  exact D.unit_section

private theorem groupSection_mul {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D) (p q : P) :
    tensorSection (groupSection G p) (groupSection G q) ≫
      (G.multiplication (Algebra.GrothendieckGroup.of p) (Algebra.GrothendieckGroup.of q)).hom ≫
        eqToHom (congrArg G.line (map_mul Algebra.GrothendieckGroup.of p q).symm) =
          groupSection G (p*q) := by
  apply (cancel_mono (G.positive (p*q)).hom).1
  rw [Category.assoc, Category.assoc, ← G.positive_multiplication]
  simp only [groupSection, tensorSection_post, Category.assoc]
  rw [← Category.assoc (tensorMap (G.positive p).inv (G.positive q).inv)
    (tensorMap (G.positive p).hom (G.positive q).hom) (D.multiplication p q).hom,
    ← tensorMap_comp]
  simp only [Iso.inv_hom_id, tensorMap_id, Category.id_comp]
  exact D.multiplication_section p q

private theorem lineArrow_eq {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D)
    {v w : Weight P} (a : v ⟶ w) :
    lineArrow G a = insertSection (groupSection G a.label) (G.line v.value) ≫
      (G.multiplication (Algebra.GrothendieckGroup.of a.label) v.value).hom ≫
        eqToHom (congrArg G.line a.equation) := by
  rw [groupSection, insertSection_post]
  simp only [lineArrow, insertSection, Category.assoc]

private theorem groupAssociativity {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D) (p q r : Groupification P) :
    tensorMap (G.multiplication p q).hom (𝟙 (G.line r)) ≫ (G.multiplication (p*q) r).hom =
      (tensorAssociator Y (G.line p) (G.line q) (G.line r)).hom ≫
        tensorMap (𝟙 (G.line p)) (G.multiplication q r).hom ≫
          (G.multiplication p (q*r)).hom ≫ eqToHom (congrArg G.line (mul_assoc p q r).symm) := by
  apply (cancel_epi (tripleLeft Y (G.line p) (G.line q) (G.line r))).1
  simpa only [← Category.assoc, tripleLeft_comp_tensorAssociator_hom] using G.associativity p q r

/-- For a groupified chart `G`, a section `s` of the line of a weight `p`, and weights with `p = p'`
(hypothesis `hp`) and `p' * q = r` (hypothesis `h`), tensoring the line of `q` with `s` transported
to the line of `p'` and multiplying into the line of `r` equals tensoring with `s` itself and
multiplying into the line of `r`. -/
private theorem insertSection_transport {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D) {p p' q r : Groupification P}
    (s : Section (G.line p)) (hp : p = p') (h : p' * q = r) :
    insertSection (s ≫ eqToHom (congrArg G.line hp)) (G.line q) ≫
      (G.multiplication p' q).hom ≫ eqToHom (congrArg G.line h) =
    insertSection s (G.line q) ≫ (G.multiplication p q).hom ≫
      eqToHom (congrArg G.line (by rw [hp, h])) := by
  subst p'
  rw [eqToHom_refl, Category.comp_id]

private theorem groupified_identity {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D) (v : Weight P) :
    lineArrow G (𝟙 v) = 𝟙 (G.line v.value) := by
  rw [lineArrow_eq]
  refine (insertSection_transport G (groupSection G 1) (map_one Algebra.GrothendieckGroup.of)
    (one_mul v.value)).symm.trans ?_
  rw [G.left_unit, ← Category.assoc, ← insertSection_post, Category.assoc, groupSection_unit]
  simp only [insertSection, tensorMap_id, Category.comp_id, Iso.inv_hom_id]

private theorem groupified_composition {Y : Scheme.{u}} {P : CommMonCat.{u}}
    {D : DeligneFaltingsChart Y P} (G : GroupifiedChart D)
    {v w z : Weight P} (a : v ⟶ w) (b : w ⟶ z) :
    lineArrow G (a ≫ b) = lineArrow G a ≫ lineArrow G b := by
  have h : a ≫ b = (⟨b.label * a.label, by
      rw [map_mul, mul_assoc, a.equation, b.equation]⟩ : WeightHom P v z) :=
    WeightHom.ext (mul_comm a.label b.label)
  rw [h, lineArrow_eq, lineArrow_eq, lineArrow_eq]
  rcases v with ⟨v⟩
  rcases w with ⟨w⟩
  rcases z with ⟨z⟩
  rcases a with ⟨p, hp⟩
  rcases b with ⟨q, hq⟩
  obtain rfl : Algebra.GrothendieckGroup.of p * v = w := hp
  obtain rfl : Algebra.GrothendieckGroup.of q * (Algebra.GrothendieckGroup.of p * v) = z := hq
  dsimp only
  rw [← groupSection_mul, ← Category.assoc (tensorSection _ _),
    insertSection_transport G _ (map_mul _ q p).symm (by rw [map_mul, mul_assoc]),
    insertSection_post]
  simp only [Category.assoc, eqToHom_refl, Category.comp_id]
  rw [reassoc_of% groupAssociativity G, ← reassoc_of% insertSection_assoc,
    ← reassoc_of% insertSection_natural]
  simp only [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- **Root-weight line arrows of a groupified chart are functorial.** Let $Y$ be a scheme, $P$ a
commutative monoid, $D$ a Deligne–Faltings chart of $Y$ over $P$ (line bundles $L_p$ with sections
$s_p$ for $p \in P$, compatible with units and tensor products) and $G$ an extension of $D$ to the
groupification $P^{\mathrm{gp}}$ (line bundles $L_v$ for $v \in P^{\mathrm{gp}}$, with unit and
multiplication isomorphisms and identifications $L_{[p]} \cong L_p$). For a weight arrow
$a : v \to w$ labelled by $p \in P$ with $[p]\,v = w$, let $L_v \to L_w$ (`lineArrow G a`) be
tensoring with the section $s_p$, followed by $L_p \cong L_{[p]}$ and the multiplication
$L_{[p]} \otimes L_v \cong L_w$. These arrows send identities to identities and composites to
composites (`LineFunctorLaws G`). -/
theorem groupifiedLineWeightFunctorLaws (Y : Scheme.{u}) (P : CommMonCat.{u})
    (D : DeligneFaltingsChart Y P) (G : GroupifiedChart D) : LineFunctorLaws G
    := by
  exact ⟨groupified_identity G, groupified_composition G⟩
