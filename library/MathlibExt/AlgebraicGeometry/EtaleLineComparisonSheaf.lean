/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.Modules.SectionPullback
public import Mathlib.AlgebraicGeometry.Sites.Etale
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.PullbackSections
import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
import MathlibExt.AlgebraicGeometry.SmallEtaleStructureSheaf
import Mathlib.Algebra.Category.Ring.Adjunctions
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Étale descent of maps into a line bundle

On a covering sieve of the small étale site, a compatible family of maps from the pullbacks
of a sheaf of modules to those of a line bundle descends to a unique map. Evaluate the maps
on pullbacks of local sections. On each open trivializing the target, the values descend by
the étale sheaf condition for regular functions. The Zariski sheaf condition then gives values
on every open, and adjunction recovers the maps.
-/

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry CoherentCurveLinearSeries ModuleTensorPullbackSections
open AlgebraicGeometry.Scheme.Modules.PullSections (pullbackComp_inv_app_localPullback
  pullbackStructureModuleIso_hom_localPullback)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace MathlibExt.AlgebraicGeometry.EtaleLineComparison

section Sections

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {N : X.Modules} (O : X.Opens)

private lemma pull_open (N : X.Modules) : Function.Bijective (localPullback O.ι N O) := by
  have : IsIso (homOfLE (O.ι.image_preimage_le O)) :=
    ⟨homOfLE (by simp), Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : IsIso (((restrictAdjunction O.ι).unit.app N).app O) := by
    rw [restrictAdjunction_unit_app_app]
    exact N.presheaf.map_isIso _
  change Function.Bijective (((pullbackPushforwardAdjunction O.ι).unit.app N).app O)
  rw [← Adjunction.unit_leftAdjointUniq_hom_app (restrictAdjunction O.ι), Hom.comp_app]
  exact ConcreteCategory.bijective_of_isIso _

/-- A map `φ` from the pullback of `N` along `f` to the structure module gives one from the pullback
of `N` along `g ≫ f`, for a morphism `g` to the source of `f`. -/
private def along (φ : (pullback f).obj N ⟶ structureModule Y) {Z : Scheme.{u}} (g : Z ⟶ Y) :
    (pullback (g ≫ f)).obj N ⟶ structureModule Z :=
  (pullbackComp g f).inv.app N ≫ (pullback g).map φ ≫ (pullbackStructureModuleIso g).hom

/-- Let `φ` be a map from the pullback of `N` along `f` to the structure module, and let `z` and `w`
be sections over the preimages of `O` of the pullbacks of `N` along `g ≫ f` and `f`. If the
composition isomorphism sends `z` to the pullback of `w` along `g`, then the map induced by `φ`
along `g` sends `z` to the image under `g` of `φ w`. -/
private lemma along_app (φ : (pullback f).obj N ⟶ structureModule Y) {Z : Scheme.{u}} (g : Z ⟶ Y)
    {z : Γ((pullback (g ≫ f)).obj N,(g ≫ f) ⁻¹ᵁ O)} {w : Γ((pullback f).obj N,f ⁻¹ᵁ O)}
    (h : ((pullbackComp g f).inv.app N).app _ z = localPullback g _ _ w) :
    (along f φ g).app _ z = g.app _ (φ.app _ w) := by
  change (pullbackStructureModuleIso g).hom.app _ (((pullback g).map φ).app _
    (((pullbackComp g f).inv.app N).app _ z)) = _
  rw [h]
  exact (congrArg ((pullbackStructureModuleIso g).hom.app _) (FractionDescent.pull_map g φ w)).trans
    (pullbackStructureModuleIso_hom_localPullback g (f ⁻¹ᵁ O) _)

/-- Inducing a map `φ` from the pullback of `N` along `f` to the structure module along `g`, then
along `h`, gives the map induced along `h ≫ g`. -/
private lemma along_comp (φ : (pullback f).obj N ⟶ structureModule Y) {Z T : Scheme.{u}}
    (g : Z ⟶ Y) (h : T ⟶ Z) : along f φ (h ≫ g) = along (g ≫ f) (along f φ g) h := by
  apply ((pullbackPushforwardAdjunction _).homEquiv _ _).injective
  apply Scheme.Modules.hom_ext
  intro W
  apply ConcreteCategory.hom_ext
  intro y
  have k {T : Scheme.{u}} (g : T ⟶ Y) :=
    along_app f W φ g (pullbackComp_inv_app_localPullback g f N W y)
  exact (k (h ≫ g)).trans ((congrArg (h.app _) (k g)).symm.trans (along_app (g ≫ f) W _ h
    (pullbackComp_inv_app_localPullback h (g ≫ f) N W y)).symm)

end Sections

section Scalars

open ClassicalComplexesSourceModels

variable {X : Scheme.{u}} {U : X.Etale} {S : Sieve U}

-- The site has objects in Type (u+1), but the coefficient rings and their elements are small.
private lemma scalar_sheaf (X : Scheme.{u}) : Presieve.IsSheaf X.smallEtaleTopology
    (etaleStructurePresheaf X ⋙ forget RingCat) := by
  let P := (Scheme.Etale.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ
  have h : Presheaf.IsSheaf X.smallEtaleTopology P :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (classical_etale_structure_source X).isSheaf
  exact (isSheaf_iff_isSheaf_of_type _ (P ⋙ forget CommRingCat)).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ _ h)

private lemma glue_scalars (hS : S ∈ X.smallEtaleTopology U) (O : U.left.Opens) (hO : O = ⊤)
    (r : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → Γ(V.left, f.left ⁻¹ᵁ O))
    (hr : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
      r (g ≫ f) (S.downward_closed hf g) = g.left.app _ (r f hf)) :
    ∃! a : Γ(U.left,O), ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f), f.left.app O a = r f hf := by
  subst O
  let t : Presieve.FamilyOfElements (etaleStructurePresheaf X ⋙ forget RingCat) S.arrows :=
    fun _ f hf => r f hf
  exact scalar_sheaf X S hS t ((Presieve.compatible_iff_sieveCompatible t).mpr hr)

end Scalars

section Descent

variable {X : Scheme.{u}} {U : X.Etale} {S : Sieve U} {N : U.left.Modules} {O : U.left.Opens}

private abbrev Values (S : Sieve U) (N : U.left.Modules) (O : U.left.Opens) :=
  ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → Γ((pullback f.left).obj N, f.left ⁻¹ᵁ O)

private def Matches (t : Values S N O) (y : Γ(N,O)) : Prop :=
  ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f), localPullback f.left N O y = t f hf

private def Consistent (t : Values S N O) : Prop :=
  ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
    ((pullbackComp g.left f.left).inv.app N).app ((g ≫ f).left ⁻¹ᵁ O)
      (t (g ≫ f) (S.downward_closed hf g)) = localPullback g.left _ _ (t f hf)

private abbrev sub {V : X.Etale} (D : V.left.Opens) : X.Etale :=
  Scheme.Etale.mk (D.ι ≫ V.hom)

private abbrev incl {V : X.Etale} (D : V.left.Opens) : sub (V := V) D ⟶ V :=
  MorphismProperty.Over.homMk D.ι rfl

private lemma match_open (t : Values S N O) (ht : Consistent t) (y : Γ(N,O))
    (h : ∀ ⦃V : X.Etale⦄ (q : V ⟶ sub (V := U) O) (hq : S (q ≫ incl O)),
      localPullback (q ≫ incl O).left N O y = t (q ≫ incl O) hq) : Matches t y := by
  intro V f hf
  let D := f.left ⁻¹ᵁ O
  let i := incl (V := V) D
  let q : sub (V := V) D ⟶ sub (V := U) O := MorphismProperty.Over.homMk (f.left ∣_ O) (by
    change (f.left ∣_ O) ≫ O.ι ≫ U.hom = D.ι ≫ V.hom
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, MorphismProperty.Over.w])
  have e : i ≫ f = q ≫ incl O := by
    apply (Scheme.Etale.forget X).map_injective
    ext1
    exact (morphismRestrict_ι f.left O).symm
  have a : localPullback (i ≫ f).left N O y = t (i ≫ f) (S.downward_closed hf i) := by
    suffices ∀ p : S (i ≫ f), localPullback (i ≫ f).left N O y = t (i ≫ f) p from this _
    rw [e]
    exact h q
  apply (pull_open D _).injective
  exact (pullbackComp_inv_app_localPullback i.left f.left N O y).symm.trans
    ((congrArg (((pullbackComp i.left f.left).inv.app N).app _) a).trans (ht f i hf))

private lemma descend_trivial (hS : S ∈ X.smallEtaleTopology U) (t : Values S N O)
    (ht : Consistent t) (e : (pullback O.ι).obj N ≅ structureModule O) :
    ∃! y, Matches t y := by
  let i := incl (V := U) O
  have bij := (ConcreteCategory.bijective_of_isIso (e.hom.app (O.ι ⁻¹ᵁ O))).comp (pull_open O N)
  obtain ⟨a, ha, ua⟩ := glue_scalars (X.smallEtaleTopology.pullback_stable i hS) (O.ι ⁻¹ᵁ O)
    O.ι_preimage_self (fun _ f hf => (along O.ι e.hom f.left).app _ (t (f ≫ i) hf))
    (fun V W f g hf => by
      refine Eq.trans ?_ (along_app (f ≫ i).left O _ g.left (ht (f ≫ i) g hf))
      exact congrArg (fun k => Hom.app k ((g ≫ f ≫ i).left ⁻¹ᵁ O)
        (t (g ≫ f ≫ i) (S.downward_closed hf g))) (along_comp O.ι e.hom f.left g.left))
  have iff (y : Γ(N,O)) {V : X.Etale} (f : V ⟶ sub (V := U) O) (hf : S (f ≫ i)) :
      f.left.app _ (e.hom.app _ (localPullback O.ι N O y)) =
          (along O.ι e.hom f.left).app _ (t (f ≫ i) hf) ↔
        localPullback (f ≫ i).left N O y = t (f ≫ i) hf := by
    have : IsIso (along O.ι e.hom f.left) := by unfold along; infer_instance
    refine Iff.trans ?_
      (ConcreteCategory.bijective_of_isIso ((along O.ι e.hom f.left).app _)).injective.eq_iff
    exact (congrArg (· = _) (along_app O.ι O e.hom f.left
      (pullbackComp_inv_app_localPullback f.left O.ι N O y))).symm.to_iff
  obtain ⟨y, rfl⟩ := bij.surjective a
  exact ⟨y, match_open t ht y fun _ f hf => (iff y f hf).mp (ha f hf), fun z hz =>
    bij.injective (ua _ fun _ f hf => (iff z f hf).mpr (hz _ hf))⟩

variable {L : U.left.Modules}

private abbrev Family (S : Sieve U) (L N : U.left.Modules) :=
  ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → ((pullback f.left).obj L ⟶ (pullback f.left).obj N)

private def Compatible (a : Family S L N) : Prop :=
  ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
    a (g ≫ f) (S.downward_closed hf g) ≫ (pullbackComp g.left f.left).inv.app N =
      (pullbackComp g.left f.left).inv.app L ≫ (pullback g.left).map (a f hf)

private abbrev mate (a : Family S L N) {V : X.Etale} (f : V ⟶ U) (hf : S f) :=
  (pullbackPushforwardAdjunction f.left).unit.app L ≫ (pushforward f.left).map (a f hf)

private def values (a : Family S L N) (x : Γ(L,O)) : Values S N O :=
  fun _ f hf => (mate a f hf).app O x

private lemma consistent_values {a : Family S L N} (ha : Compatible a) (x : Γ(L,O)) :
    Consistent (values a x) := by
  intro V W f g hf
  refine (congrArg (fun k => Hom.app k ((g ≫ f).left ⁻¹ᵁ O)
    (localPullback (g.left ≫ f.left) L O x)) (ha f g hf)).trans ?_
  exact (congrArg (((pullback g.left).map (a f hf)).app (g.left ⁻¹ᵁ (f.left ⁻¹ᵁ O)))
    (pullbackComp_inv_app_localPullback g.left f.left L O x)).trans
      (FractionDescent.pull_map g.left (a f hf) (localPullback f.left L O x))

private lemma match_restrict {a : Family S L N} {x : Γ(L,O)} {y : Γ(N,O)}
    (hy : Matches (values a x) y) {D : U.left.Opens} (i : D ⟶ O) :
    Matches (values a (L.presheaf.map i.op x)) (N.presheaf.map i.op y) := by
  intro V f hf
  exact (PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction f.left).unit.app N).val i.op y).trans
      ((congrArg (((pushforward f.left).obj ((pullback f.left).obj N)).presheaf.map i.op)
        (hy f hf)).trans (PresheafOfModules.naturality_apply (mate a f hf).val i.op x).symm)

private lemma trivial_cover (hN : IsLineBundle N) (O : U.left.Opens) :
    ∃ D : O → U.left.Opens, (∀ x, D x ≤ O) ∧ O ≤ iSup D ∧
      ∀ x, Nonempty ((pullback (D x).ι).obj N ≅ structureModule (D x)) := by
  choose D hx i e using fun x : O => hN.exists_restrict_iso x.property
  refine ⟨fun x => (D x).1, i, ?_, fun x =>
    ⟨((restrictFunctorIsoPullback (D x).1.ι).app N).symm ≪≫ (e x).some⟩⟩
  intro x h
  exact (le_iSup (fun y : O => (D y).1) ⟨x, h⟩) (hx ⟨x, h⟩)

private abbrev abSheaf {Z : Scheme.{u}} (M : Z.Modules) : TopCat.Sheaf Ab Z :=
  ⟨M.presheaf, M.isSheaf⟩

private lemma unique_value (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N)
    {a : Family S L N} (ha : Compatible a) {x : Γ(L,O)} {y z : Γ(N,O)}
    (hy : Matches (values a x) y) (hz : Matches (values a x) z) : y = z := by
  obtain ⟨D, i, hD, e⟩ := trivial_cover hN O
  apply (abSheaf N).eq_of_locally_eq' D O (fun j => homOfLE (i j)) hD y z
  intro j
  exact (descend_trivial hS _ (consistent_values ha _) (e j).some).unique
    (match_restrict hy _) (match_restrict hz _)

private lemma descend_value (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N)
    {a : Family S L N} (ha : Compatible a) (x : Γ(L,O)) : ∃ y, Matches (values a x) y := by
  obtain ⟨D, i, hD, e⟩ := trivial_cover hN O
  let j := fun p => homOfLE (i p)
  choose y hy using fun p => (descend_trivial hS _ (consistent_values ha
    (L.presheaf.map (j p).op x)) (e p).some).exists
  have cy : TopCat.Presheaf.IsCompatible N.presheaf D y := by
    intro p q
    have hp := match_restrict (hy p) (homOfLE (inf_le_left (a := D p) (b := D q)))
    have hq := match_restrict (hy q) (homOfLE (inf_le_right (a := D p) (b := D q)))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp] at hp hq
    exact unique_value hS hN ha hp hq
  obtain ⟨z, hz, -⟩ := (abSheaf N).existsUnique_gluing' D O j hD y cy
  refine ⟨z, fun V f hf => ?_⟩
  apply (abSheaf ((pushforward f.left).obj ((pullback f.left).obj N))).eq_of_locally_eq'
    D O j hD
  intro p
  have h := hy p f hf
  rw [← show N.presheaf.map (j p).op z = y p from hz p] at h
  exact ((PresheafOfModules.naturality_apply
    ((pullbackPushforwardAdjunction f.left).unit.app N).val (j p).op z).symm.trans h).trans
      (PresheafOfModules.naturality_apply (mate a f hf).val (j p).op x)

/-- Maps of module sheaves into a line bundle descend uniquely along a covering sieve
of the small étale site, provided each refinement pulls back the given map. -/
public theorem existsUnique_hom (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N)
    (a : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → ((pullback f.left).obj L ⟶ (pullback f.left).obj N))
    (ha : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
      a (g ≫ f) (S.downward_closed hf g) ≫ (pullbackComp g.left f.left).inv.app N =
        (pullbackComp g.left f.left).inv.app L ≫ (pullback g.left).map (a f hf)) :
    ∃! b : L ⟶ N, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f), (pullback f.left).map b = a f hf := by
  choose v hv using fun O (x : Γ(L,O)) => descend_value hS hN (a := a) ha x
  have vadd (D : U.left.Opens) (x y : Γ(L,D)) : v D (x + y) = v D x + v D y := by
    apply unique_value hS hN ha (hv D _)
    intro V f hf
    change ((pullbackPushforwardAdjunction f.left).unit.app N).app D _ = (mate a f hf).app D _
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (hv D x f hf) (hv D y f hf)
  have vsmul (D : U.left.Opens) (r : Γ(U.left,D)) (x : Γ(L,D)) : v D (r • x) = r • v D x := by
    apply unique_value hS hN ha (hv D _)
    intro V f hf
    change ((pullbackPushforwardAdjunction f.left).unit.app N).app D _ = (mate a f hf).app D _
    rw [Hom.app_smul, Hom.app_smul]
    exact congrArg (r • ·) (hv D x f hf)
  let b : L ⟶ N := ⟨{
    app := fun D => ModuleCat.ofHom (show Γ(L,D.unop) →ₗ[Γ(U.left,D.unop)] Γ(N,D.unop) from
      { toFun := v D.unop, map_add' := vadd D.unop, map_smul' := vsmul D.unop })
    naturality := by
      intro D E i
      apply ModuleCat.hom_ext
      ext x
      exact unique_value hS hN ha (hv _ _) (match_restrict (hv D.unop x) i.unop) }⟩
  refine ⟨b, ?_, ?_⟩
  · intro V f hf
    apply ((pullbackPushforwardAdjunction f.left).homEquiv _ _).injective
    refine ((pullbackPushforwardAdjunction f.left).unit.naturality b).symm.trans ?_
    apply Scheme.Modules.hom_ext
    intro D
    apply ConcreteCategory.hom_ext
    intro x
    exact hv D x f hf
  · intro b' hb'
    apply Scheme.Modules.hom_ext
    intro D
    apply ConcreteCategory.hom_ext
    intro x
    refine unique_value hS hN ha (fun V f hf => ?_) (hv D x)
    unfold values mate
    rw [← hb' f hf]
    exact (FractionDescent.pull_map f.left b' x).symm

/-- The pullbacks along a small étale covering sieve detect equality of maps into a line. -/
public theorem hom_ext (hS : S ∈ X.smallEtaleTopology U) (hN : IsLineBundle N) {a b : L ⟶ N}
    (h : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → (pullback f.left).map a = (pullback f.left).map b) :
    a = b := by
  apply (existsUnique_hom (L := L) hS hN (fun _ f _ => (pullback f.left).map b) ?_).unique h
    (fun _ _ _ => rfl)
  intro V W f g hf
  exact (pullbackComp g.left f.left).inv.naturality b

/-- Compatible isomorphisms between the pullbacks of two line bundles along a small étale
covering sieve descend to an isomorphism of the two line bundles. -/
public theorem exists_iso (hS : S ∈ X.smallEtaleTopology U) (hL : IsLineBundle L)
    (hN : IsLineBundle N)
    (a : ∀ ⦃V : X.Etale⦄ (f : V ⟶ U), S f → ((pullback f.left).obj L ≅ (pullback f.left).obj N))
    (ha : ∀ ⦃V W : X.Etale⦄ (f : V ⟶ U) (g : W ⟶ V) (hf : S f),
      (a (g ≫ f) (S.downward_closed hf g)).hom ≫ (pullbackComp g.left f.left).inv.app N =
        (pullbackComp g.left f.left).inv.app L ≫ (pullback g.left).map (a f hf).hom) :
    ∃ b : L ≅ N, ∀ ⦃V : X.Etale⦄ (f : V ⟶ U) (hf : S f),
      (pullback f.left).map b.hom = (a f hf).hom := by
  obtain ⟨b, hb, -⟩ := existsUnique_hom (L := L) hS hN (fun _ f hf => (a f hf).hom) ha
  have hi : Compatible (S := S) (L := N) (N := L) (fun _ f hf => (a f hf).inv) := by
    intro V W f g hf
    rw [← cancel_epi (a (g ≫ f) (S.downward_closed hf g)).hom, Iso.hom_inv_id_assoc,
      ← Category.assoc, ha f g hf, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  obtain ⟨c, hc, -⟩ := existsUnique_hom (L := N) hS hL (fun _ f hf => (a f hf).inv) hi
  refine ⟨⟨b, c, hom_ext hS hL fun V f hf => ?_, hom_ext hS hN fun V f hf => ?_⟩, hb⟩ <;>
    simp [hb f hf, hc f hf]

end Descent

end MathlibExt.AlgebraicGeometry.EtaleLineComparison
