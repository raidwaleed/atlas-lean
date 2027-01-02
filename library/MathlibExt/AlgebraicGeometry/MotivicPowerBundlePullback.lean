/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicPowerDescentModels
import MathlibExt.AlgebraicGeometry.RootStackArtin.PullbackAssociativity
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Pullback of the associated power bundle

The universal vector on the original total space pulls back to the fiber product.
The comparison for composite inverse images identifies sections on each test scheme,
so this fiber product represents sections of the pulled-back module.

Sources: Voevodsky, *Reduced power operations in motivic cohomology*, Construction 5.3;
Stacks Project, Tag 01M1 (vector bundles).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry TopologicalSpace
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open MotivicFinitePermutationModels MotivicPowerQuotientModels MotivicPowerDescentModels
open GeneralModuleTotalSpaces MotivicBundleModels GeneralMotivicBundleFrameMaps
open GenericSectionMaps LineBundleTaskContracts
open _root_.AlgebraicGeometry.RootStackArtin.BaseFrames (pbOver_coherence section_comp)

/-- The global section given by the value at one of a morphism `s` from the structure module of
`S` to `M`. -/
private def atOne {S : Scheme.{0}} {M : S.Modules} (s : Section M) : Γ(M, ⊤) :=
  (s.val.app (op ⊤)).hom (1 : Γ(S, ⊤))

/-- For a morphism `s` from the structure module to `M` and a morphism `c : M ⟶ N`, applying `c` to
the value of `s` at one gives the value of `s ≫ c` at one. -/
private lemma atOne_comp {S : Scheme.{0}} {M N : S.Modules} (s : Section M) (c : M ⟶ N) :
    c.app ⊤ (atOne s) = atOne (s ≫ c) := rfl

/-- For `h : a ≫ p = f` and a morphism `s` from the structure module of `Z` to the inverse image of
`M` along `p`, pulling the value of `s` at one back along `a` gives the value at one of the pullback
of `s`, followed by the comparisons for `a ≫ p` and for `h`. -/
private lemma pulledSection_atOne {S T Z : Scheme.{0}} (M : S.Modules) (p : Z ⟶ S)
    (s : Section ((Scheme.Modules.pullback p).obj M)) (f : T ⟶ S) (a : T ⟶ Z) (h : a ≫ p = f) :
    pulledSection M p (atOne s) f a h = atOne (pullbackSection a s ≫
      (Scheme.Modules.pullbackComp a p).hom.app M ≫ (Scheme.Modules.pullbackCongr h).hom.app M) :=
  congrArg (fun x => atOne (pullbackSection a x ≫ _))
    (sectionHom_homSection (Over.mk Z.toSpecΓ) _ s)

private lemma locallyFreePullback {S T : Scheme.{0}} (f : T ⟶ S) {M : S.Modules} {r : ℕ}
    (hM : AlgebraicBundleGeometry.IsBundle M r) :
    AlgebraicBundleGeometry.IsBundle ((Scheme.Modules.pullback f).obj M) r := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := hM (f x)
  refine ⟨f ⁻¹ᵁ U, hx, ⟨((Scheme.Modules.pullbackComp (f ⁻¹ᵁ U).ι f).app M) ≪≫
    ((Scheme.Modules.pullbackCongr (morphismRestrict_ι f U).symm).app M) ≪≫
    ((Scheme.Modules.pullbackComp (f ∣_ U) U.ι).symm.app M) ≪≫
    (Scheme.Modules.pullback (f ∣_ U)).mapIso e ≪≫ ?_⟩⟩
  exact (asIso (sigmaComparison (Scheme.Modules.pullback (f ∣_ U)) _)).symm ≪≫
    Sigma.mapIso (fun _ => AlgebraicBundleGeometry.pullbackUnit _ _ (f ∣_ U))

section BaseChange

variable {S B D : Scheme.{0}} {M : S.Modules} (V : TotalSpace S M)
  (f : B ⟶ S) (q : D ⟶ V.total) (p : D ⟶ B) (w : q ≫ V.projection = p ≫ f)

/-- For `w : q ≫ V.projection = p ≫ f`, the universal section of `V` pulled back along `q`, as a
morphism from the structure module of `D` to the iterated inverse image of `M` along `f` and `p`. -/
private def vectorHom :
    Section ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback f).obj M)) :=
  pullbackSection q (topSectionHom _ _ V.universalSection) ≫
    ((Scheme.Modules.pullbackComp q V.projection).hom.app M ≫
      (Scheme.Modules.pullbackCongr w).hom.app M) ≫ (Scheme.Modules.pullbackComp p f).inv.app M

/-- For `w : q ≫ V.projection = p ≫ f` and `ha : a ≫ p = t`, pulling the value of `vectorHom` at
one back along `a` gives, after the comparison for `t ≫ f`, the universal section of `V` pulled
back along `a ≫ q`. -/
private lemma vectorHom_spec {T : Scheme.{0}} (t : T ⟶ B) (a : T ⟶ D) (ha : a ≫ p = t) :
    ((Scheme.Modules.pullbackComp t f).hom.app M).app ⊤
        (pulledSection _ p (atOne (vectorHom V f q p w)) t a ha) =
      pulledSection M V.projection V.universalSection (t ≫ f) (a ≫ q)
        (by rw [Category.assoc, w, ← Category.assoc, ha]) := by
  subst t
  let u := topSectionHom _ _ V.universalSection
  let σ := vectorHom V f q p w
  have h₁ := pbOver_coherence a p f _ _ rfl (Category.assoc a p f).symm M
  have h₂ := pbOver_coherence a q V.projection _ _ w (Category.assoc a p f).symm M
  have h₃ : pullbackSection a σ ≫ (Scheme.Modules.pullback a).map
        ((Scheme.Modules.pullbackComp p f).hom.app M) =
      pullbackSection a (pullbackSection q u) ≫ (Scheme.Modules.pullback a).map
        ((Scheme.Modules.pullbackComp q V.projection).hom.app M ≫
          (Scheme.Modules.pullbackCongr w).hom.app M) := by
    simp [σ, u, vectorHom, pullbackSection, ← Functor.map_comp]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
    Category.comp_id] at h₁ h₂ h₃
  have key : pullbackSection a σ ≫ (Scheme.Modules.pullbackComp a p).hom.app _ ≫
        (Scheme.Modules.pullbackComp (a ≫ p) f).hom.app M =
      pullbackSection (a ≫ q) u ≫ (Scheme.Modules.pullbackComp (a ≫ q) V.projection).hom.app M ≫
        (Scheme.Modules.pullbackCongr (by rw [Category.assoc, w, ← Category.assoc])).hom.app M :=
    (congrArg (pullbackSection a σ ≫ ·) h₁).trans <| ((reassoc_of% h₃) _).trans <|
      (congrArg (pullbackSection a (pullbackSection q u) ≫ ·) h₂.symm).trans <|
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (section_comp a q u))
  rw [pulledSection_atOne, atOne_comp, pulledSection]
  refine congrArg atOne (Eq.trans ?_ key)
  simp [σ, Scheme.Modules.pullbackCongr]

/-- For `w : q ≫ V.projection = p ≫ f`, the inverse image of the identity along `p` followed by the
comparison for `p ≫ f` takes the value of `vectorHom` at one to the universal section of `V` pulled
back along `q`. -/
private lemma atOne_vectorHom :
    ((Scheme.Modules.pullback p).map (𝟙 _) ≫ (Scheme.Modules.pullbackComp p f).hom.app M).app ⊤
        (atOne (vectorHom V f q p w)) =
      pulledSection M V.projection V.universalSection (p ≫ f) q w := by
  rw [atOne_comp, pulledSection]
  exact congrArg atOne (by simp [vectorHom])

private def changedTotal (square : IsPullback q p V.projection f) :
    TotalSpace B ((Scheme.Modules.pullback f).obj M) where
  total := D
  projection := p
  universalSection := atOne (vectorHom V f q p square.w)
  universal T t s := by
    let c := (Scheme.Modules.pullbackComp t f).app M
    let s' := c.hom.app ⊤ s
    let v := V.lift (t ≫ f) s'
    let g := square.lift v t (V.lift_over _ _)
    have hg : g ≫ p = t := square.lift_snd _ _ _
    refine ⟨g, ⟨hg, ?_⟩, ?_⟩
    · have hv := vectorHom_spec V f q p square.w t g hg
      have hq : g ≫ q = v := square.lift_fst _ _ _
      simp only [hq] at hv
      rw [V.lift_section] at hv
      exact (ConcreteCategory.bijective_of_isIso (c.hom.app ⊤)).injective hv
    · rintro g' ⟨hp, hs⟩
      apply square.hom_ext _ (hp.trans hg.symm)
      rw [show g ≫ q = v from square.lift_fst _ _ _]
      apply V.lift_unique _ _ _ (by rw [Category.assoc, square.w, ← Category.assoc, hp])
      rw [← vectorHom_spec V f q p square.w t g' hp, hs]
      rfl

end BaseChange

section Geometry

variable {k : Type} [Field k]

/-- Let $X$ and $Y$ be smooth separated schemes of finite type over a field $k$.
In any chosen smooth product system, the two projections from $X \times_k Y$ form a
pullback square of schemes with the structure maps to $\operatorname{Spec} k$. -/
public lemma productSquare (P : SmoothProductSystem k) (X Y : SmoothScheme k) :
    IsPullback (P.geometry X Y).snd.left (P.geometry X Y).fst.left Y.scheme.hom X.scheme.hom := by
  apply IsPullback.flip
  exact IsPullback.of_iso_pullback ⟨(Over.w _).trans (Over.w _).symm⟩
    (P.geometry X Y).iso rfl rfl

/-- Let $X$, $Y$ and $Z$ be smooth separated schemes of finite type over a field $k$,
and let $g : Y \to Z$ be a $k$-morphism. In any chosen smooth product system, the square
of schemes with sides $g$, $\mathrm{id}_X \times g : X \times_k Y \to X \times_k Z$
and the two second projections is a pullback. -/
public lemma productMapSquare (P : SmoothProductSystem k) (X : SmoothScheme k)
    {Y Z : SmoothScheme k} (g : Y ⟶ Z) :
    IsPullback (P.geometry X Y).snd.left (((P.tensor.obj X).map g).left)
      g.left (P.geometry X Z).snd.left := by
  have hs : ((P.tensor.obj X).map g).left ≫ (P.geometry X Z).snd.left =
      (P.geometry X Y).snd.left ≫ g.left := by
    have h : (P.tensor.obj X).map g ≫ (P.geometry X Z).snd = (P.geometry X Y).snd ≫ g := by
      simpa using P.map_snd X X Y Z (𝟙 X) g
    exact congrArg Over.Hom.left h
  have hf : ((P.tensor.obj X).map g).left ≫ (P.geometry X Z).fst.left =
      (P.geometry X Y).fst.left := by
    have h : (P.tensor.obj X).map g ≫ (P.geometry X Z).fst = (P.geometry X Y).fst := by
      simpa using P.map_fst X X Y Z (𝟙 X) g
    exact congrArg Over.Hom.left h
  apply IsPullback.of_bot _ hs.symm (productSquare P X Z)
  rw [hf, Over.w]
  exact productSquare P X Y

private def openSmooth (Y : SmoothScheme k) (O : Y.scheme.left.Opens) : SmoothScheme k := by
  letI : NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
  letI : IsNoetherian O.toScheme :=
    { toIsLocallyNoetherian := inferInstance, toCompactSpace := NoetherianSpace.compactSpace _ }
  exact { scheme := Over.mk (O.ι ≫ Y.scheme.hom)
          finiteType := inferInstanceAs (LocallyOfFiniteType (O.ι ≫ Y.scheme.hom))
          quasiCompact := inferInstanceAs (QuasiCompact (O.ι ≫ Y.scheme.hom))
          noetherian := inferInstanceAs (IsNoetherian O.toScheme)
          smooth := inferInstanceAs (Smooth (O.ι ≫ Y.scheme.hom))
          separated := inferInstanceAs (IsSeparated (O.ι ≫ Y.scheme.hom)) }

private def geometryOfTotal {B Y : SmoothScheme k} {M : B.scheme.left.Modules} {r : ℕ}
    (V : TotalSpace B.scheme.left M) (e : Y.scheme.left ≅ V.total)
    (hp : Y.scheme.hom = e.hom ≫ V.projection ≫ B.scheme.hom)
    (hM : AlgebraicBundleGeometry.IsBundle M r) : BundleGeometry B M r := by
  letI : IsSeparated (V.projection ≫ B.scheme.hom) := by
    have hh : V.projection ≫ B.scheme.hom = e.inv ≫ Y.scheme.hom := by simp [hp]
    rw [hh]
    infer_instance
  letI : IsSeparated V.projection := IsSeparated.of_comp V.projection B.scheme.hom
  letI : IsClosedImmersion (V.zero ≫ V.projection) := by rw [V.zero_projection]; infer_instance
  letI : IsClosedImmersion V.zero := IsClosedImmersion.of_comp V.zero V.projection
  let O : Y.scheme.left.Opens :=
    ⟨(Set.range (V.zero ≫ e.inv))ᶜ, (V.zero ≫ e.inv).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  exact { locallyFree := hM, total := V, smoothTotal := Y, totalIso := e, base_eq := hp,
          complement := openSmooth Y O, complementInclusion := Over.homMk O.ι rfl,
          openComplement := inferInstanceAs (IsOpenImmersion O.ι), complement_eq := O.range_ι }

private def productBundle (P : SmoothProductSystem k) (X : SmoothScheme k)
    {Y : SmoothScheme k} {M : Y.scheme.left.Modules} {r : ℕ} (G : BundleGeometry Y M r) :
    {H : BundleGeometry (P.obj X Y) ((Scheme.Modules.pullback (P.geometry X Y).snd.left).obj M) r //
      IsPullback (moduleSmoothMap H G (P.geometry X Y).snd (𝟙 _)).left
        H.projection.left G.projection.left (P.geometry X Y).snd.left} := by
  let f := (P.geometry X Y).snd
  let Z := P.obj X G.smoothTotal
  let p := (P.tensor.obj X).map G.projection
  let q := (P.geometry X G.smoothTotal).snd
  let q' := q.left ≫ G.totalIso.hom
  have sq : IsPullback q.left p.left G.projection.left f.left := productMapSquare P X G.projection
  have sq' : IsPullback q' p.left G.total.projection f.left := by
    exact sq.of_iso (Iso.refl _) G.totalIso (Iso.refl _) (Iso.refl _) (by simp [q'])
      (by simp) (by simp [BundleGeometry.projection]) (by simp)
  let T := changedTotal G.total f.left q' p.left sq'
  let H := geometryOfTotal (Y := Z) T (Iso.refl _)
    (by change Z.scheme.hom = 𝟙 _ ≫ p.left ≫ (P.obj X Y).scheme.hom
        rw [Category.id_comp]; exact (Over.w p).symm) (locallyFreePullback f.left G.locallyFree)
  have hq : moduleTotalMap H G f (𝟙 _) = q' :=
    (G.total.lift_unique _ _ _ sq'.w (atOne_vectorHom G.total f.left q' p.left sq'.w).symm).symm
  have hmap : (moduleSmoothMap H G f (𝟙 _)).left = q.left := by
    change 𝟙 _ ≫ moduleTotalMap H G f (𝟙 _) ≫ G.totalIso.inv = _
    simp [hq, q']
  have hproj : H.projection.left = p.left := Category.id_comp _
  exact ⟨H, by rw [hmap, hproj]; exact sq⟩

end Geometry

section Coordinates

variable {k H : Type} [Field k] [Group H] [Fintype H]
  [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
  (U : FreeQuotient (k := k) (H := H)) {n : ℕ} (r : H →* Equiv.Perm (Fin n))
  (X : SmoothScheme k) (A : StandardSchemes P) (i : ℕ) (V : VectorQuotient P U r A i)

-- Read a point's vector on the original torsor, using its actual total-space arrow.
private def readVector (T : Over (Spec (.of k)))
    (v : T ⟶ (powerTotal P U (n := n) (A.affine i)).scheme)
    (y : T.left ⟶ V.bundle.smoothTotal.scheme.left) (hy : y = (v ≫ V.map P U r).left) :
    Γ((Scheme.Modules.pullback (v ≫ totalU P U (n := n) (A.affine i) ≫ U.projection).left).obj
      V.module.module, ⊤) :=
  pulledSection _ V.bundle.total.projection V.bundle.total.universalSection _
    (y ≫ V.bundle.totalIso.hom) (by
      subst y
      have h := congrArg Over.Hom.left (V.map_over P U r)
      change (V.map P U r).left ≫ (V.bundle.totalIso.hom ≫ V.bundle.total.projection) =
        (totalU P U (n := n) (A.affine i)).left ≫ U.projection.left at h
      change ((v.left ≫ (V.map P U r).left) ≫ V.bundle.totalIso.hom) ≫ _ = v.left ≫
        ((totalU P U (n := n) (A.affine i)).left ≫ U.projection.left)
      simpa only [Category.assoc] using congrArg (fun a => v.left ≫ a) h)

-- The Cartesian lift preserves all the prescribed coordinates, including over nonreduced tests.
private def normalizedBundle (hV : V.IsNormalized P U r) :
    {W : PullbackPowerBundle P U r A i V (X := X) //
      ∀ (T : Over (Spec (.of k))) (v : T ⟶ (powerTotal P U (n := n) (A.affine i)).scheme)
        (b : T.left ⟶ (P.obj X U.base).scheme.left),
        (v ≫ V.map P U r).left ≫ V.bundle.projection.left = b ≫ (P.geometry X U.base).snd.left →
        ∃ t : T.left ⟶ W.bundle.smoothTotal.scheme.left, t ≫ W.bundle.projection.left = b ∧
          ∃ ht : t ≫ (W.map P U r A i V).left = (v ≫ V.map P U r).left, ∀ j,
            V.module.toPermutationFrame.coordinate T (v ≫ totalU P U (n := n) (A.affine i)) j
                (readVector P U r A i V T v _ ht) =
              powerAffineCoordinate P A i T (v ≫ (P.geometry _ U.total).fst) j} := by
  let B := productBundle P X V.bundle
  let W : PullbackPowerBundle P U r A i V (X := X) := ⟨B.val, B.property⟩
  refine ⟨W, fun T v b h => ?_⟩
  let c := W.cartesian
  refine ⟨c.lift _ b h, c.lift_snd _ b h, c.lift_fst _ b h, ?_⟩
  have read (y : T.left ⟶ V.bundle.smoothTotal.scheme.left) (hy : y = (v ≫ V.map P U r).left) :
      readVector P U r A i V T v y hy = V.section P U r T v := by subst y; rfl
  intro j
  rw [read]
  exact hV T v j

end Coordinates

/-- Construct the native associated bundle pulled to the original X times U/G base. -/
public def powerBundlePullback (k H : Type) [Field k] [Group H] [Fintype H]
    [C : ConstantGroupGeometry (k := k) (H := H)] (P : SmoothProductSystem k)
    (U : FreeQuotient (k := k) (H := H)) (n : ℕ) (r : H →* Equiv.Perm (Fin n))
    (X : SmoothScheme k) (A : StandardSchemes P) (i : ℕ)
    (V : VectorQuotient P U r A i) (hV : V.IsNormalized P U r) :
    PullbackPowerBundle P U r A i V (X := X) :=
  (normalizedBundle P U r X A i V hV).val

end WantedExt.AlgebraicGeometry.MotivicPowerCycleSourcesWanted
