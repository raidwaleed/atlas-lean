/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# Extension from a slice site

Extension of modules from a slice, its branches, and their comparison with the restricted extension.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Extension from the slice of a ringed presheaf category

For a presheaf on the slice over `U`, the left adjoint of restriction takes at `X` the sum
over the arrows `X ⟶ U`. The formula also shows that the left adjoint preserves monomorphisms.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v

variable {C : Type v} [Category.{u} C] (R : Cᵒᵖ ⥤ RingCat.{u}) (U : C)

/- The restriction of the ring `R` to the slice over `U`. -/
abbrev over := (Over.forget U).op ⋙ R
/- The restriction of presheaves of modules to the slice over `U`. -/
abbrev restrict := PresheafOfModules.pushforward₀.{u} (Over.forget U) R

variable {R U} (M : PresheafOfModules.{u} (over R U))

/- The value of `M` at the map `a`. -/
abbrev part (X : Cᵒᵖ) (a : X.unop ⟶ U) : ModuleCat.{u} (R.obj X) :=
  M.obj (op (Over.mk a))

/- The sum of the values of `M` at all maps to `U`. -/
abbrev sum (X : Cᵒᵖ) : ModuleCat.{u} (R.obj X) := ∐ part M X

/- The inclusion of the value at `a`. -/
abbrev leg {X : Cᵒᵖ} (a : X.unop ⟶ U) : part M X a ⟶ sum M X := Sigma.ι _ a

/- The map in the slice over `U` given by a commuting triangle. -/
def step {X Y : Cᵒᵖ} (f : X ⟶ Y) {a : X.unop ⟶ U} {b : Y.unop ⟶ U}
    (e : f.unop ≫ a = b) : Over.mk b ⟶ Over.mk a := Over.homMk f.unop e

/- The map of sums induced by a map of the site. -/
def reindex {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    sum M X ⟶ (ModuleCat.restrictScalars (R.map f).hom).obj (sum M Y) :=
  Sigma.desc fun a => M.map (step f (a := a) rfl).op ≫
    (ModuleCat.restrictScalars (R.map f).hom).map (leg M (X := Y) (f.unop ≫ a))

/- The map `reindex M f` sends the part at `a` to the part at `b` by restriction. -/
theorem reindex_apply {X Y : Cᵒᵖ} (f : X ⟶ Y) {a : X.unop ⟶ U} {b : Y.unop ⟶ U}
    (e : f.unop ≫ a = b) (x : part M X a) :
    (reindex M f).hom ((leg M (X := X) a).hom x) =
      (leg M (X := Y) b).hom ((M.map (step f e).op).hom x) := by
  subst b
  exact congrArg (fun t => t.hom x) (Sigma.ι_comp_desc (f := part M X)
    (fun a => M.map (step f (a := a) rfl).op ≫
      (ModuleCat.restrictScalars (R.map f).hom).map (leg M (X := Y) (f.unop ≫ a))) a)

/- Maps out of `sum M X` are equal if they agree on all parts. -/
theorem sum_ext {X : Cᵒᵖ} {N : ModuleCat.{u} (R.obj X)} {a b : sum M X ⟶ N}
    (h : ∀ (i : X.unop ⟶ U) (x : part M X i),
      a.hom ((leg M (X := X) i).hom x) = b.hom ((leg M (X := X) i).hom x)) : a = b := by
  apply Sigma.hom_ext
  intro i
  ext x
  exact h i x

/- The extension of a presheaf of modules from the slice over `U`. -/
def extend : PresheafOfModules.{u} R where
  obj := sum M
  map := reindex M
  map_id X := by
    apply sum_ext
    intro i x
    have e : (𝟙 X).unop ≫ i = i := Category.id_comp _
    refine (reindex_apply M _ e x).trans ?_
    have h : step (𝟙 X) e = 𝟙 _ := by ext; rfl
    rw [h, op_id, M.map_id]
    rfl
  map_comp {X Y Z} f g := by
    apply sum_ext
    intro i x
    let j := f.unop ≫ i
    let k := g.unop ≫ j
    have e : (f ≫ g).unop ≫ i = k := Category.assoc _ _ _
    have h : step (f ≫ g) e = step g (a := j) rfl ≫ step f (a := i) rfl := by ext; rfl
    refine (reindex_apply M _ e x).trans ?_
    change _ = (reindex M g).hom ((reindex M f).hom ((leg M (X := X) i).hom x))
    erw [h, op_comp, M.map_comp_apply, reindex_apply M f (a := i) rfl,
      reindex_apply M g (a := j) rfl]

variable {M} {N : PresheafOfModules.{u} R}

/- The map out of `M` given by a map out of its extension. -/
def toSlice (f : extend M ⟶ N) : M ⟶ (restrict R U).obj N where
  app X := leg M (X := op X.unop.left) X.unop.hom ≫ f.app _
  naturality {X Y} a := by
    ext x
    let g := ((Over.forget U).map a.unop).op
    have e : g.unop ≫ X.unop.hom = Y.unop.hom := Over.w a.unop
    have h := PresheafOfModules.naturality_apply f g
      ((leg M (X := op X.unop.left) X.unop.hom).hom x)
    exact (congrArg (f.app (op Y.unop.left)).hom (reindex_apply M g e x).symm).trans h

/- The map out of the extension given by a map out of `M`. -/
def fromSlice (g : M ⟶ (restrict R U).obj N) : extend M ⟶ N where
  app X := Sigma.desc fun a => g.app (op (Over.mk a))
  naturality {X Y} f := by
    apply sum_ext
    intro a x
    let b := f.unop ≫ a
    let u (X : Cᵒᵖ) : sum M X ⟶ N.obj X := Sigma.desc fun a => g.app (op (Over.mk a))
    have h (X : Cᵒᵖ) (a : X.unop ⟶ U) (x : part M X a) :
        (u X).hom ((leg M (X := X) a).hom x) = (g.app (op (Over.mk a))).hom x :=
      congrArg (fun t : part M X a ⟶ N.obj X => t.hom x)
        (Sigma.ι_comp_desc (f := part M X) (fun i => g.app (op (Over.mk i))) a)
    change (u Y).hom ((reindex M f).hom ((leg M (X := X) a).hom x)) =
      (N.map f).hom ((u X).hom ((leg M (X := X) a).hom x))
    erw [reindex_apply M f (a := a) rfl, h, h]
    exact PresheafOfModules.naturality_apply g (step f (a := a) rfl).op x

/- Maps out of the extension of `M` are maps from `M` to the restriction. -/
def equiv (M : PresheafOfModules.{u} (over R U)) (N : PresheafOfModules.{u} R) :
    (extend M ⟶ N) ≃ (M ⟶ (restrict R U).obj N) where
  toFun := toSlice
  invFun := fromSlice
  left_inv f := by
    apply PresheafOfModules.hom_ext
    intro X
    apply Sigma.hom_ext
    intro a
    exact Sigma.ι_comp_desc _ a
  right_inv g := by
    apply PresheafOfModules.hom_ext
    intro X
    exact Sigma.ι_comp_desc _ X.unop.hom

variable (R U) in
/- The bijection `equiv` is natural in the target. -/
theorem equiv_natural (M : PresheafOfModules.{u} (over R U)) (N N' : PresheafOfModules.{u} R)
    (g : N ⟶ N') (f : extend M ⟶ N) :
    equiv M N' (f ≫ g) = equiv M N f ≫ (restrict R U).map g := by
  apply PresheafOfModules.hom_ext
  intro X
  exact (Category.assoc _ _ _).symm

/- Extension from the slice over `U`, as a functor. -/
def extendFunctor (R : Cᵒᵖ ⥤ RingCat.{u}) (U : C) :
    PresheafOfModules.{u} (over R U) ⥤ PresheafOfModules.{u} R :=
  Adjunction.leftAdjointOfEquiv (G := restrict R U) (F_obj := extend) equiv (equiv_natural R U)

/- Extension from the slice over `U` is left adjoint to restriction. -/
def adjunction (R : Cᵒᵖ ⥤ RingCat.{u}) (U : C) : extendFunctor R U ⊣ restrict R U :=
  Adjunction.adjunctionOfEquivLeft (G := restrict R U) (F_obj := extend) equiv (equiv_natural R U)

/- The map of extensions induced by `f` is `f` on each part. -/
theorem leg_map {M M' : PresheafOfModules.{u} (over R U)} (f : M ⟶ M')
    (X : Cᵒᵖ) (a : X.unop ⟶ U) :
    leg M (X := X) a ≫ ((extendFunctor R U).map f).app X =
      f.app (op (Over.mk a)) ≫ leg M' (X := X) a := by
  have h := (adjunction R U).homEquiv_naturality_left f (𝟙 ((extendFunctor R U).obj M'))
  rw [Category.comp_id, adjunction, Adjunction.adjunctionOfEquivLeft,
    Adjunction.mkOfHomEquiv_homEquiv] at h
  have e := congrArg (fun g => g.app (op (Over.mk a))) h
  change leg M (X := X) a ≫ _ = f.app (op (Over.mk a)) ≫ leg M' (X := X) a ≫ 𝟙 _ at e
  rw [Category.comp_id] at e
  exact e

private theorem sum_mono {k : RingCat.{u}} {I : Type u} {S T : I → ModuleCat.{u} k}
    (f : ∀ i, S i ⟶ T i) [∀ i, Mono (f i)] : Mono (Limits.Sigma.map f) := by
  let a := Discrete.natTrans (F := Discrete.functor S) (G := Discrete.functor T)
    (fun i => f i.as)
  have : ∀ i, Mono (a.app i) := fun i => inferInstanceAs (Mono (f i.as))
  have : Mono a := NatTrans.mono_of_mono_app _
  let H := colim (J := Discrete I) (C := ModuleCat.{u} k)
  have : PreservesFiniteLimits H := by unfold H; infer_instance
  have : Mono (H.map a) := inferInstance
  have e : Limits.Sigma.map f = H.map a := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_map]
    exact (ι_colimMap a (Discrete.mk i)).symm
  rw [e]
  infer_instance

private instance extend_mono (R : Cᵒᵖ ⥤ RingCat.{u}) (U : C) :
    (extendFunctor R U).PreservesMonomorphisms where
  preserves {M M'} f hf := by
    refine PresheafOfModules.mono_of_injective fun X => ?_
    let u (i : X.unop ⟶ U) : part M X i ⟶ part M' X i := f.app (op (Over.mk i))
    have hu (i : X.unop ⟶ U) : Mono (u i) :=
      (ModuleCat.mono_iff_injective _).2 (PresheafOfModules.injective_of_mono f (op (Over.mk i)))
    have e : ((extendFunctor R U).map f).app X = Limits.Sigma.map u := by
      apply Sigma.hom_ext
      intro i
      exact (leg_map f X i).trans (Sigma.ι_map u i).symm
    rw [e]
    exact (ModuleCat.mono_iff_injective _).1 (sum_mono u)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

end

/-!
## An exact extension functor for a slice site

For a ringed site, sheafifying the extension of presheaves from a slice gives a left adjoint
to restriction. It is exact since both the extension on presheaves and sheafification preserve
monomorphisms. This requires sheafification on the base, not on the slice.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    (U : C)

/- The restriction of sheaves of modules to the slice over `U`. -/
abbrev sheafRestrict : SheafOfModules.{u} R ⥤ SheafOfModules.{u} (R.over U) :=
  SheafOfModules.pushforward (F := Over.forget U) (𝟙 (R.over U))

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The extension of sheaves of modules from the slice over `U`. -/
def sheafExtend : SheafOfModules.{u} (R.over U) ⥤ SheafOfModules.{u} R :=
  SheafOfModules.forget _ ⋙ extendFunctor R.obj U ⋙ PresheafOfModules.sheafification
    (R := R) (𝟙 R.obj)

/- Extension from the slice over `U` is left adjoint to restriction. -/
def sheafAdj : sheafExtend R U ⊣ sheafRestrict R U := by
  let a := (adjunction R.obj U).comp (PresheafOfModules.sheafificationAdjunction.{u}
    (R := R) (𝟙 R.obj))
  let H (M : SheafOfModules.{u} (R.over U)) (N : SheafOfModules.{u} R) :
      ((sheafExtend R U).obj M ⟶ N) ≃ (M ⟶ (sheafRestrict R U).obj N) :=
    (a.homEquiv M.val N).trans ((SheafOfModules.fullyFaithfulForget _).homEquiv
      (X := M) (Y := (sheafRestrict R U).obj N)).symm
  refine Adjunction.mkOfHomEquiv ⟨H, ?_, ?_⟩
  · intro M M' N f g
    exact a.homEquiv_naturality_left_symm f.val g.val
  · intro M N N' g h
    apply SheafOfModules.hom_ext
    exact a.homEquiv_naturality_right g h

/- Extension of sheaves of modules from the slice over `U` preserves monomorphisms. -/
instance sheafExtend_mono : (sheafExtend R U).PreservesMonomorphisms := by
  constructor
  intro M N f hf
  have h : Mono ((SheafOfModules.forget _).map f) := inferInstance
  have h' : Mono ((extendFunctor R.obj U).map ((SheafOfModules.forget _).map f)) := inferInstance
  exact (PresheafOfModules.sheafification (R := R) (𝟙 R.obj)).map_mono
    ((extendFunctor R.obj U).map ((SheafOfModules.forget _).map f))

section Exact

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    (F : A ⥤ B) {G : B ⥤ A} (h : F ⊣ G) [F.PreservesMonomorphisms]

include h in
/- A left adjoint that preserves monomorphisms is additive and preserves homology. -/
theorem exact_left : ∃ (_ : F.Additive), F.PreservesHomology := by
  have := h.isLeftAdjoint
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  have hF : F.Additive := Functor.additive_of_preservesBinaryBiproducts _
  exact ⟨hF, F.preservesHomology_of_preservesMonos_and_cokernels⟩

end Exact

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

end

/-!
## Comparing the branches of extension from a slice

After restricting the extension from `W` to the slice over `V`, a map `V ⟶ W` singles
out one of its summands. Before sheafification this is just a direct sum inclusion at
each test. The unit of sheafification remains locally bijective on the second slice.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    {V W : C} (s : V ⟶ W)

/- The restriction of modules on a slice along `s`. -/
abbrev branch : SheafOfModules.{u} (R.over W) ⥤ SheafOfModules.{u} (R.over V) :=
  SheafOfModules.pushforward.{u} (F := Over.map s) (𝟙 (R.over V))

/- Restriction to the slice over `W` and then along `s` is restriction to that over `V`. -/
def forgetBranch : sheafRestrict R W ⋙ branch R s ≅ sheafRestrict R V := Iso.refl _

variable (M : SheafOfModules.{u} (R.over W))

private abbrev before (V : C) := (restrict R.obj V).obj (extend M.val)

private def preLeg : ((branch R s).obj M).val ⟶ before R M V where
  app X := leg M.val (X := op X.unop.left) (X.unop.hom ≫ s)
  naturality {X Y} f := by
    ext x
    let g := ((Over.forget V).map f.unop).op
    have he : g.unop ≫ X.unop.hom ≫ s = Y.unop.hom ≫ s := by
      rw [← Category.assoc]
      exact congrArg (· ≫ s) (Over.w f.unop)
    exact (reindex_apply M.val g he x).symm

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

private abbrev sectionsMap (V : C) : before R M V ⟶ ((sheafRestrict R V).obj
    ((sheafExtend R W).obj M)).val :=
  (restrict R.obj V).map ((PresheafOfModules.sheafificationAdjunction (R := R)
    (𝟙 R.obj)).unit.app (extend M.val))

/- The natural map from the restriction along `s` to the restriction of the extension. -/
def prong : branch R s ⟶ sheafExtend R W ⋙ sheafRestrict R V :=
  Functor.whiskerRight (sheafAdj R W).unit (branch R s) ≫
    (Functor.associator (sheafExtend R W) (sheafRestrict R W) (branch R s)).hom ≫
    Functor.whiskerLeft (sheafExtend R W) (forgetBranch R s).hom

private theorem preLeg_sections : preLeg R s M ≫ sectionsMap R M V = ((prong R s).app M).val := by
  apply PresheafOfModules.hom_ext
  intro X
  change _ = (_ ≫ 𝟙 _) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  rfl

private theorem local_inj (V : C) : Presheaf.IsLocallyInjective (J.over V)
    ((PresheafOfModules.toPresheaf (R.over V).obj).map (sectionsMap R M V)) := by
  let P := (extend M.val).presheaf
  have hi : Presheaf.IsLocallyInjective J (toSheafify J P) := by infer_instance
  exact Presheaf.isLocallyInjective_whisker (J.over V) J (Over.forget V) (toSheafify J P)

private theorem local_surj (V : C) : Presheaf.IsLocallySurjective (J.over V)
    ((PresheafOfModules.toPresheaf (R.over V).obj).map (sectionsMap R M V)) := by
  let P := (extend M.val).presheaf
  have hi : Presheaf.IsLocallySurjective J (toSheafify J P) := by infer_instance
  exact Presheaf.isLocallySurjective_whisker (J.over V) J (Over.forget V) (toSheafify J P)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

end

/-!
## Local images of coproduct generators

The elements locally in the image of a morphism form an additive subgroup. Thus one
can prove local surjectivity in the presence of a pointwise direct sum by lifting one
summand at a time, allowing different covers for different summands.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v w

section Local

variable {C : Type v} [Category.{w} C] (J : GrothendieckTopology C) {P Q : Cᵒᵖ ⥤ AddCommGrpCat.{u}}
    (f : P ⟶ Q) (X : C)

private def localImage : AddSubgroup (Q.obj (op X)) where
  carrier := {x | Presheaf.imageSieve f (U := X) x ∈ J X}
  zero_mem' := by
    refine J.superset_covering ?_ (J.top_mem X)
    intro Y g _
    exact ⟨0, (map_zero (f.app (op Y)).hom).trans (map_zero (Q.map g.op).hom).symm⟩
  add_mem' := by
    intro a b ha hb
    refine J.superset_covering ?_ (J.intersection_covering ha hb)
    rintro Y g ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨x + y, ?_⟩
    change (f.app (op Y)).hom (x + y) = (Q.map g.op).hom (a + b)
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) hx hy
  neg_mem' := by
    intro a ha
    refine J.superset_covering ?_ ha
    rintro Y g ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    change (f.app (op Y)).hom (-x) = (Q.map g.op).hom (-a)
    rw [map_neg, map_neg]
    exact congrArg Neg.neg hx

private theorem local_on_sum {I : Type*} {V : I → AddCommGrpCat.{u}} (ι : ∀ i, V i ⟶ Q.obj (op X))
    (h : IsColimit (Cofan.mk _ ι)) (hl : ∀ i x, (ι i).hom x ∈ localImage J f X)
    (y : Q.obj (op X)) : Presheaf.imageSieve f y ∈ J X := by
  let S := localImage J f X
  let l (i : I) : V i ⟶ AddCommGrpCat.of S := AddCommGrpCat.ofHom ((ι i).hom.codRestrict S (hl i))
  let a : Q.obj (op X) ⟶ AddCommGrpCat.of S := Cofan.IsColimit.desc h l
  let b : AddCommGrpCat.of S ⟶ Q.obj (op X) := AddCommGrpCat.ofHom S.subtype
  have he : a ≫ b = 𝟙 _ := by
    refine Cofan.IsColimit.hom_ext h _ _ fun i => ?_
    change ι i ≫ a ≫ b = ι i ≫ 𝟙 _
    rw [← Category.assoc, show ι i ≫ a = l i from Cofan.IsColimit.fac h l i, Category.comp_id]
    rfl
  have e : (a.hom y : Q.obj (op X)) = y := congrArg (fun k => k.hom y) he
  change y ∈ S
  exact e ▸ (a.hom y : S).property

end Local

section Split

variable {A : Type*} [Category* A] [HasZeroMorphisms A] {I J : Type*} {V : J → A}
    (p : I → J) {X Y : A} (ι : ∀ i, V (p i) ⟶ X) (κ : ∀ j, V j ⟶ Y)
    (h : IsColimit (Cofan.mk X ι)) (k : IsColimit (Cofan.mk Y κ))
    (f : X ⟶ Y) (hf : ∀ i, ι i ≫ f = κ (p i))

include h k hf in
private theorem subfamily_mono (hp : Function.Injective p ∨ ∀ i, IsZero (V (p i))) : Mono f := by
  classical
  have hb (j : J) : ∃ b : V j ⟶ X, ∀ i (e : p i = j), eqToHom (congrArg V e) ≫ b = ι i := by
    by_cases e : ∃ i, p i = j
    · obtain ⟨i, rfl⟩ := e
      refine ⟨ι i, ?_⟩
      intro t ht
      rcases hp with hinj | hz
      · obtain rfl := hinj ht
        exact Category.id_comp _
      · exact (hz t).eq_of_src _ _
    · exact ⟨0, fun i hi => (e ⟨i, hi⟩).elim⟩
  choose b he using hb
  let r := Cofan.IsColimit.desc k b
  have fr : f ≫ r = 𝟙 X := by
    refine Cofan.IsColimit.hom_ext h _ _ fun i => ?_
    change ι i ≫ f ≫ r = ι i ≫ 𝟙 _
    rw [← Category.assoc, hf, show κ (p i) ≫ r = b (p i) from Cofan.IsColimit.fac k b (p i),
      Category.comp_id]
    simpa only [eqToHom_refl, Category.id_comp] using he (p i) i rfl
  exact mono_of_mono_fac fr

end Split

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

end

/-!
## Comparing a finite family of branches with the restricted extension

The comparison is locally onto provided that, on a cover of each test, an arbitrary lift
to the first slice is either one of the given branches or receives zero coefficients.
Disjointness on tests with nonzero coefficients gives injectivity.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} (R : Sheaf J RingCat.{u})
    {V W : C} {I : Type} (s : I → (V ⟶ W)) (M : SheafOfModules.{u} (R.over W))

/- On every test, the maps `s i` are distinct or the values of `M` vanish. -/
def Separated : Prop := ∀ (X : C) (a : X ⟶ V), Function.Injective (fun i => a ≫ s i) ∨
  ∀ i, IsZero (part M.val (op X) (a ≫ s i))

/- Locally, a map to `W` factors through some `s i`, or the values of `M` vanish. -/
def Exhaustive : Prop := ∀ (X : C) (a : X ⟶ V) (b : X ⟶ W), ∃ S ∈ J X,
  ∀ ⦃Y : C⦄ (g : Y ⟶ X), S g → (∃ i, g ≫ b = g ≫ a ≫ s i) ∨ IsZero (part M.val (op Y) (g ≫ b))

/- The restriction of `M` along the map `s i`. -/
abbrev pieces (i : I) := (branch R (s i)).obj M

variable [Finite I] {B : SheafOfModules.{u} (R.over V)} (ι : ∀ i, pieces R s M i ⟶ B)
    (h : IsColimit (Cofan.mk B ι))

private def preComparison : B.val ⟶ before R M V :=
  Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit (SheafOfModules.forget _) _ ι h)
    (fun i => preLeg R (s i) M)

private theorem leg_comparison (i : I) : (ι i).val ≫ preComparison R s M ι h = preLeg R (s i) M :=
  Cofan.IsColimit.fac (isColimitCofanMkObjOfIsColimit (SheafOfModules.forget _) _ ι h)
    (fun i => preLeg R (s i) M) i

private theorem leg_component (X : Over V) (i : I) :
    (ι i).val.app (op X) ≫ (preComparison R s M ι h).app (op X) =
      leg M.val (X := op X.left) (X.hom ≫ s i) :=
  congrArg (fun t => t.app (op X)) (leg_comparison R s M ι h i)

private abbrev preUnderlying :=
    (PresheafOfModules.toPresheaf (R.over V).obj).map (preComparison R s M ι h)

private theorem part_injective (hs : Separated R s M) :
    Presheaf.IsLocallyInjective (J.over V) (preUnderlying R s M ι h) := by
  apply Presheaf.isLocallyInjective_of_injective
  intro X
  let F := SheafOfModules.forget.{u} (R.over V) ⋙ PresheafOfModules.evaluation (R.over V).obj X
  let P := part M.val (op X.unop.left)
  let p (i : I) := X.unop.hom ≫ s i
  have hm : Mono ((preComparison R s M ι h).app X) :=
    subfamily_mono p (V := P) (fun i => (ι i).val.app X) (Sigma.ι P)
      (isColimitCofanMkObjOfIsColimit F _ ι h) (coproductIsCoproduct P) _
      (leg_component R s M ι h X.unop) (hs _ _)
  exact (ModuleCat.mono_iff_injective _).mp hm

private theorem lift_one (he : Exhaustive R s M) (X : Over V) (b : X.left ⟶ W)
    (x : part M.val (op X.left) b) : (leg M.val (X := op X.left) b).hom x ∈
      localImage (J.over V) (preUnderlying R s M ι h) X := by
  obtain ⟨S, hS, hs⟩ := he X.left X.hom b
  refine (J.over V).superset_covering ?_ ((Over.forget V).cover_lift (J.over V) J hS)
  intro Y g hg
  let a := ((Over.forget V).map g).op
  let y := (M.val.map (step a (a := b) rfl).op).hom x
  rcases hs g.left hg with ⟨i, hi⟩ | hz
  · have e : a.unop ≫ b = Y.hom ≫ s i := hi.trans ((Category.assoc ..).symm.trans
      (congrArg (· ≫ s i) (Over.w g)))
    let z := (M.val.map (step a e).op).hom x
    refine ⟨((ι i).val.app (op Y)).hom z, ?_⟩
    exact (congrArg (fun t => t.hom z) (leg_component R s M ι h Y i)).trans
      (reindex_apply M.val a e x).symm
  · refine ⟨0, ?_⟩
    have hy : y = 0 := ConcreteCategory.congr_hom (hz.eq_of_src (𝟙 _) 0) y
    change ((preComparison R s M ι h).app (op Y)).hom 0 =
      (reindex M.val a).hom ((leg M.val (X := op X.left) b).hom x)
    rw [map_zero]
    refine Eq.trans ?_ (reindex_apply M.val a (a := b) rfl x).symm
    exact ((congrArg (leg M.val (X := op Y.left) (g.left ≫ b)).hom hy).trans (map_zero _)).symm

private theorem part_surjective (he : Exhaustive R s M) :
    Presheaf.IsLocallySurjective (J.over V) (preUnderlying R s M ι h) := by
  constructor
  intro X x
  let F := forget₂ (ModuleCat.{u} (R.obj.obj (op X.left))) AddCommGrpCat.{u}
  let P := part M.val (op X.left)
  exact local_on_sum (J.over V) (preUnderlying R s M ι h) X (fun b => F.map (Sigma.ι P b))
    (isColimitOfHasCoproductOfPreservesColimit F P) (lift_one R s M ι h he X) x

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/- The map from the sum of the pieces to the restriction of the extension. -/
def comparison : B ⟶ (sheafRestrict R V).obj ((sheafExtend R W).obj M) :=
  Cofan.IsColimit.desc h (fun i => (prong R (s i)).app M)

private theorem comparison_eq : (comparison R s M ι h).val = preComparison R s M ι h ≫
    sectionsMap R M V := by
  let k := isColimitCofanMkObjOfIsColimit (SheafOfModules.forget _) _ ι h
  refine Cofan.IsColimit.hom_ext k _ _ ?_
  intro i
  change (ι i).val ≫ _ = (ι i).val ≫ _
  have hh : ι i ≫ comparison R s M ι h = (prong R (s i)).app M := Cofan.IsColimit.fac h _ i
  rw [← Category.assoc, leg_comparison, preLeg_sections, ← hh]
  rfl

/- If the branches are separated and exhaustive, the comparison is an isomorphism. -/
theorem comparison_iso (hs : Separated R s M) (he : Exhaustive R s M) :
    IsIso (comparison R s M ι h) := by
  let F := SheafOfModules.toSheaf.{u} (R.over V)
  suffices hF : IsIso (F.map (comparison R s M ι h)) from isIso_of_reflects_iso _ F
  refine (Sheaf.isLocallyBijective_iff_isIso (F.map (comparison R s M ι h))).mp ?_
  let G := PresheafOfModules.toPresheaf.{u} (R.over V).obj
  have hh : (F.map (comparison R s M ι h)).hom = preUnderlying R s M ι h ≫ G.map
    (sectionsMap R M V) := by
    change G.map (comparison R s M ι h).val = _
    rw [comparison_eq, G.map_comp]
  have := local_inj R M V
  have := local_surj R M V
  have := part_injective R s M ι h hs
  have := part_surjective R s M ι h he
  change Presheaf.IsLocallyInjective _ (F.map _).hom ∧ Presheaf.IsLocallySurjective _ (F.map _).hom
  rw [hh]
  exact ⟨Presheaf.isLocallyInjective_comp _ _ _, Presheaf.isLocallySurjective_comp _ _ _⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

end
