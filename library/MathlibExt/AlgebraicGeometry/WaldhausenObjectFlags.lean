/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenFlagContraction
import MathlibExt.CategoryTheory.Limits.Shapes.BiproductFunctor

/-!
# The simplicial set of exact flags, and flags over the vertices of a flag

Let `F` be an exact functor between abelian categories which sends the objects of `P` to objects of
`Q` and satisfies `IsArtinReesLocalization P Q F`, and let `W` be an exact flag with objects in `Q`.
For every vertex of `W`, the exact flags of objects killed by `F` include in the flags over `W` by a
map which realizes to a homotopy equivalence.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open MathlibExt.ArtinRees SSet.OrdinalSum MonoidalCategory CartesianMonoidalCategory

universe u v

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]

/-- The simplicial set of exact flags with objects in `P`: its `k`-simplices are the exact flags on
the intervals of `[k]`, and simplicial operators act by restriction. -/
def flagObjects (P : ObjectProperty C) : SSet.{max u v} where
  obj k := SLevel P k.unop.len
  map θ := ↾fun A => (restrictFunctor P θ.unop.toOrderHom).obj A
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl
  map_comp _ _ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    rfl

variable {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} {m : ℕ} {W : SLevel Q m}

/-- An additive functor `F` sends the objects of an exact flag with objects in `killed P F` to zero
objects. -/
lemma isZero_killedFlag [F.Additive] {k : ℕ} (A : SLevel (killed P F) k)
    (a : Arrow (Fin (k + 1))) : IsZero (F.obj (A.obj.obj a)) :=
  (A.property.1 a).elim (fun h => F.map_isZero h) And.right

/-- The objects of the restriction of an exact flag along a constant map are zero. -/
lemma isZero_restriction_const {k : ℕ} (i : Fin (m + 1)) (a : Arrow (Fin (k + 1))) :
    IsZero ((restriction (OrderHom.const _ i) W.obj).obj a) := W.property.2.1 i

/-- Flags over a vertex of `W` are determined by the vertex and the flag. -/
private lemma FlagPart.eq_of_isZero {k : SimplexCategory} {s t : FlagPart P F W k}
    (hv : s.vertex = t.vertex) (hf : s.flag = t.flag)
    (hz : ∀ a, IsZero ((restriction t.vertex W.obj).obj a)) : s = t := by
  obtain ⟨v, A, φ⟩ := s
  obtain ⟨v', A', φ'⟩ := t
  dsimp only at hv hf
  subst hv hf
  exact FlagPart.mk_ext v (𝟙 _) (fun _ => rfl) (fun _ => rfl) fun a => (hz a).eq_of_tgt _ _

variable [F.Additive] (hz : ∀ X, IsZero X → P X)

omit [Abelian C] [Abelian D] [F.Additive] in
include hz in
/-- If `P` holds for all zero objects, then `P` holds for the objects in `killed P F`. -/
lemma killed_le (X : C) (h : killed P F X) : P X := h.elim (hz X) And.left

variable (W) in
/-- The map from the simplicial set of exact flags of objects killed by `F` to the simplicial set of
flags over `W`, for which all vertices lie over the vertex `i` of `W`. -/
def vertexInc (i : Fin (m + 1)) : flagObjects (killed P F) ⟶ flagParts P F W where
  app k := ↾fun (A : SLevel (killed P F) k.unop.len) =>
    { vertex := OrderHom.const _ i
      flag := ⟨A.obj, fun a => killed_le hz _ (A.property.1 a), A.property.2⟩
      iso := IsZero.iso (Functor.isZero _ (isZero_killedFlag A))
        (Functor.isZero _ (isZero_restriction_const i)) }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun A => ?_
    exact FlagPart.eq_of_isZero rfl rfl (isZero_restriction_const i)

section Last

omit [Abelian D] [F.Additive] in
/-- Flags over a vertex consist of killed objects. -/
private lemma isSFlag_killed {k : ℕ} {A : Arrow (Fin (k + 1)) ⥤ C} (hA : IsSFlag P k A)
    (h : ∀ a, IsZero (F.obj (A.obj a))) : IsSFlag (killed P F) k A :=
  ⟨fun a => .inr ⟨hA.1 a, h a⟩, hA.2⟩

/-- The flags of killed objects are the flags over the last vertex. -/
private def toLastPart : flagObjects (killed P F) ⟶ SSet.lastPart (flagCut P F W) :=
  SSet.Subcomplex.lift (vertexInc W hz (Fin.last m)) (by
    rintro ⟨⟨k⟩⟩ _ ⟨A, rfl⟩ j
    exact (vert_flagCut (P := P) (F := F) (W := W) _ j).mpr rfl)

private instance isIso_toLastPart : IsIso (toLastPart (W := W) (F := F) hz) := by
  have : ∀ k, IsIso ((toLastPart (W := W) (F := F) hz).app k) := by
    rintro ⟨⟨k⟩⟩
    rw [isIso_iff_bijective]
    constructor
    · intro A A' h
      have h1 := congrArg (fun s : (SSet.lastPart (flagCut P F W) : SSet) _⦋k⦌ =>
        (FlagPart.flag (k := ⦋k⦌) s.1).obj) h
      exact ObjectProperty.FullSubcategory.ext h1
    · rintro ⟨s, hs⟩
      have hv : FlagPart.vertex (k := ⦋k⦌) s = OrderHom.const _ (Fin.last m) :=
        OrderHom.ext _ _ (funext fun j => (vert_flagCut s j).mp (hs j))
      have h0 (a) : IsZero ((restriction (FlagPart.vertex (k := ⦋k⦌) s) W.obj).obj a) := by
        rw [hv]; exact isZero_restriction_const _ a
      refine ⟨⟨(FlagPart.flag (k := ⦋k⦌) s).obj, isSFlag_killed (FlagPart.isSFlag (k := ⦋k⦌) s)
        fun a => (h0 a).of_iso ((FlagPart.iso (k := ⦋k⦌) s).app a)⟩, Subtype.ext ?_⟩
      exact FlagPart.eq_of_isZero (k := ⦋k⦌) (t := s) hv.symm rfl h0
  exact NatIso.isIso_of_isIso_app _

/-- **The last vertex.** The flags of killed objects include by an equivalence at the last vertex of
a flag. -/
private theorem realizationEquiv_vertexInc_last [PreservesFiniteLimits F]
    [PreservesFiniteColimits F]
    (hF : ∀ X, P X → Q (F.obj X)) (h : IsArtinReesLocalization P Q F) :
    SSet.RealizationEquiv (vertexInc (F := F) W hz (Fin.last m)) := by
  have h1 := SSet.realizationEquiv_lastPart (flagCut P F W)
    fun n x _ => contractibleSpace_flagExtensions hF h x
  exact (SSet.RealizationEquiv.of_isIso (toLastPart (W := W) (F := F) hz)).comp h1

end Last

section PartsMap

variable (P F W)

omit [F.Additive] in
/-- Flags over a restriction of `W` map to flags over `W`. -/
private def partsMap {m' : ℕ} (e : Fin (m' + 1) →o Fin (m + 1)) :
    flagParts P F ((restrictFunctor Q e).obj W) ⟶ flagParts P F W where
  app k := ↾fun (s : FlagPart P F ((restrictFunctor Q e).obj W) k.unop) =>
    { vertex := e.comp s.vertex
      flag := s.flag
      iso := s.iso }
  naturality _ _ _ := rfl

variable {F} in
private lemma vertexInc_partsMap {m' : ℕ} (e : Fin (m' + 1) →o Fin (m + 1)) (i : Fin (m' + 1)) :
    vertexInc (F := F) ((restrictFunctor Q e).obj W) hz i ≫ partsMap P F W e =
      vertexInc W hz (e i) := by
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun A => ?_)
  exact FlagPart.eq_of_isZero rfl rfl (isZero_restriction_const (e i))

end PartsMap

section Sum

variable {𝓙 : Type*} [Category 𝓙]

open scoped Classical in
/-- The pointwise direct sum of two diagrams `A` and `B`, except that its object at `j` is `A.obj j`
where `B.obj j` is a zero object. -/
private def strictSum (A B : 𝓙 ⥤ C) : 𝓙 ⥤ C :=
  (A.prod' B ⋙ biprodFunctor C).copyObj
    (fun j => if IsZero (B.obj j) then A.obj j else A.obj j ⊞ B.obj j) fun j =>
      if h : IsZero (B.obj j) then (isoBiprodZero h).symm ≪≫ eqToIso (ite_eq_left h).symm
      else eqToIso (ite_eq_right h).symm

/-- If every object of the diagram `B` is a zero object, then `strictSum A B` is `A`. -/
private lemma strictSum_eq (A B : 𝓙 ⥤ C) (hB : ∀ j, IsZero (B.obj j)) : strictSum A B = A :=
  CategoryTheory.Functor.ext (fun j => ite_eq_left (hB j)) fun i j f => by
    simp [strictSum, Functor.copyObj, hB]

/-- The projection from the pointwise direct sum of two diagrams to the second one. -/
private def sumSnd (A B : 𝓙 ⥤ C) : A.prod' B ⋙ biprodFunctor C ⟶ B where
  app j := biprod.snd

private lemma shortExact_biprod {S T : ShortComplex C} (hS : S.ShortExact) (hT : T.ShortExact)
    (w : biprod.map S.f T.f ≫ biprod.map S.g T.g = 0) :
    (ShortComplex.mk (biprod.map S.f T.f) (biprod.map S.g T.g) w).ShortExact := by
  have := hS.mono_f
  have := hT.mono_f
  have := hS.epi_g
  have := hT.epi_g
  refine .mk' (ShortComplex.exact_of_f_is_kernel _ ?_) inferInstance inferInstance
  refine KernelFork.IsLimit.ofι' _ _ fun {A} k hk => ?_
  have h1 : (k ≫ biprod.fst) ≫ S.g = 0 := by simpa using congr($hk ≫ biprod.fst)
  have h2 : (k ≫ biprod.snd) ≫ T.g = 0 := by simpa using congr($hk ≫ biprod.snd)
  exact ⟨biprod.lift (hS.exact.lift _ h1) (hT.exact.lift _ h2), by ext <;> simp⟩

private lemma isSFlag_sum (hb : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y)) {k : ℕ}
    {A B : Arrow (Fin (k + 1)) ⥤ C} (hA : IsSFlag P k A) (hB : IsSFlag P k B) :
    IsSFlag P k (A.prod' B ⋙ biprodFunctor C) := by
  refine ⟨fun a => hb (hA.1 a) (hB.1 a), fun i => ?_, fun i j l h h' => ?_⟩
  · exact (biprod_isZero_iff _ _).mpr ⟨hA.2.1 i, hB.2.1 i⟩
  · obtain ⟨w, hw⟩ := hA.2.2 i j l h h'
    obtain ⟨w', hw'⟩ := hB.2.2 i j l h h'
    have h0 : biprod.map (A.map (first h h')) (B.map (first h h')) ≫
      biprod.map (A.map (second h h')) (B.map (second h h')) = 0 := by ext <;> simp [w, w']
    exact ⟨h0, shortExact_biprod hw hw' h0⟩

omit [Abelian C] [Abelian D] [F.Additive] in
/-- If `P` is stable under isomorphisms, then so is `killed P F`. -/
lemma killed_iso (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y) {X Y : C} (e : X ≅ Y)
    (h : killed P F X) : killed P F Y :=
  h.imp (fun h => h.of_iso e.symm) fun h => ⟨hiso e h.1, h.2.of_iso (F.mapIso e).symm⟩

private lemma isIso_map_snd {X Y : C} (hX : IsZero (F.obj X)) :
    IsIso (F.map (biprod.snd : X ⊞ Y ⟶ Y)) := by
  refine ⟨F.map biprod.inr, ?_, by rw [← F.map_comp, biprod.inr_snd, F.map_id]⟩
  rw [← F.map_comp, ← F.map_id, ← biprod.total, F.map_add, F.map_comp biprod.fst,
    hX.eq_of_tgt (F.map biprod.fst) 0, zero_comp, zero_add]

end Sum

section First

variable (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y) (hb : ∀ {X Y : C}, P X → P Y → P (X ⊞ Y))
  (B : SLevel P 1)

variable {W : SLevel Q 1} (β : B.obj ⋙ F ≅ W.obj)

/-- Let `P` hold for zero objects and be stable under isomorphisms and binary direct sums, let `W`
be an exact flag with one step, let `F` be additive, and let `B` be an exact flag with objects in
`P` whose image under `F` is isomorphic to `W` by `β`. This map sends an exact flag of objects
killed by `F` and a monotone sequence of vertices of `W` to the flag over `W` given by the
`strictSum` of the flag and the restriction of `B` to these vertices. -/
private def addFlag : flagObjects (killed P F) ⊗ Δ[1] ⟶ flagParts P F W where
  app k := ↾fun (x : SLevel (killed P F) k.unop.len × (Δ[1] : SSet).obj k) =>
    let v := (SSet.stdSimplex.objEquiv x.2).toOrderHom
    let e := Functor.isoCopyObj (x.1.obj.prod' (restriction v B.obj) ⋙ biprodFunctor C) _ _
    let p := Functor.whiskerRight (sumSnd x.1.obj (restriction v B.obj)) F
    { vertex := v
      flag := ⟨strictSum x.1.obj (restriction v B.obj),
        (isSFlag_sum hb ⟨fun a => killed_le hz _ (x.1.property.1 a), x.1.property.2⟩
          (restriction_isSFlag P _ B.obj B.property)).of_iso hiso e⟩
      iso :=
        have h1 (a) : IsIso (p.app a) := isIso_map_snd (isZero_killedFlag x.1 a)
        have := NatIso.isIso_of_isIso_app p
        Functor.isoWhiskerRight e.symm F ≪≫ asIso p ≪≫
          Functor.isoWhiskerLeft (orderFunctor v).mapArrow β }
  naturality k l θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine FlagPart.mk_ext _ (𝟙 _) (fun _ => rfl) (fun _ => rfl) fun a => ?_
    exact (congrArg (· ≫ _) (F.map_id _)).trans (Category.id_comp _)

/-- Let `P` hold for zero objects and be stable under isomorphisms and binary direct sums, let `W`
be an exact flag with one step, let `F` be additive, and let `B` be an exact flag with objects in
`P` whose image under `F` is isomorphic to `W` by `β`. At the end `c` of the interval, the map
`addFlag` is the inclusion `vertexInc` at the vertex `c` of `W`. -/
private lemma ends_addFlag (c : Fin 2) :
    ![SSet.ι₀, SSet.ι₁] c ≫ addFlag (F := F) hz hiso hb B β = vertexInc W hz c := by
  rw [SSet.ends_eq]
  refine NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun A => ?_)
  exact FlagPart.eq_of_isZero rfl (ObjectProperty.FullSubcategory.ext
    (strictSum_eq _ _ fun _ => B.property.2.1 c)) (isZero_restriction_const c)

include hiso hb β in
private lemma realizationEquiv_vertexInc_first_iff :
    SSet.RealizationEquiv (vertexInc (F := F) W hz 0) ↔
      SSet.RealizationEquiv (vertexInc (F := F) W hz 1) := by
  rw [← ends_addFlag hz hiso hb B β 0, ← ends_addFlag hz hiso hb B β 1]
  exact SSet.RealizationEquiv.end_iff _

end First

section Vertices

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F] (hF : ∀ X, P X → Q (F.obj X))
  (h : IsArtinReesLocalization P Q F)

include hF h

/-- Flags with one step lift. -/
private lemma exists_lift_flag (W : SLevel Q 1) : ∃ B : SLevel P 1, Nonempty
    (B.obj ⋙ F ≅ W.obj) := by
  obtain ⟨x, hx⟩ : ∃ x : FlagPart P F W ⦋0⦌, x.vertex 0 = 0 :=
    ⟨(vertexInc W h.zero 0).app (op ⦋0⦌) (zeroFlag (killed P F) (.inl (isZero_zero _)) 0), rfl⟩
  have : IsCofiltered (ObjectExtension P F (lastMapHom x)) :=
    ObjectExtension.isCofiltered h (x.isSFlag.1 _) (W.property.1 _)
  obtain ⟨E⟩ : Nonempty (ObjectExtension P F (lastMapHom x)) := IsCofiltered.nonempty
  obtain ⟨z, -⟩ := exists_lift hF x h.iso h.cokernel (r := 0) ((Functor.const _).obj E)
  have hv : (extFlag z).vertex = (OrderHom.id : Fin 2 →o Fin 2) := by
    refine OrderHom.ext _ _ (funext fun j => ?_)
    rcases sum_cases (n := 0) (k := 0) j with ⟨i, rfl⟩ | ⟨b, rfl⟩
    · refine (ext_vertex_inl z i).trans ?_
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hx
    · refine (ext_vertex_inr z b).trans ?_
      obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  have e : restriction (OrderHom.id : Fin 2 →o Fin 2) W.obj = W.obj := rfl
  exact ⟨(extFlag z).flag,
    ⟨(extFlag z).iso ≪≫ eqToIso ((congrArg (restriction · W.obj) hv).trans e)⟩⟩

/-- **Flags over a vertex.** Let `F` be an exact functor between abelian categories which sends the
objects of `P` to objects of `Q` and satisfies `IsArtinReesLocalization P Q F`, and let `W` be an
exact flag with objects in `Q`. For every vertex of `W`, the map from the simplicial set of exact
flags of objects killed by `F` to the flags over `W` at this vertex realizes to a homotopy
equivalence. -/
theorem realizationEquiv_vertexInc (W : SLevel Q m) (i : Fin (m + 1)) :
    SSet.RealizationEquiv (vertexInc (F := F) W h.zero i) := by
  let e : Fin 2 →o Fin (m + 1) := ⟨![i, Fin.last m], by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact le_rfl
    · exact Fin.le_last _
    · exact absurd hab (by decide)
    · exact le_rfl⟩
  have h1 : SSet.RealizationEquiv (vertexInc (F := F) ((restrictFunctor Q e).obj W) h.zero 1) :=
    realizationEquiv_vertexInc_last (m := 1) h.zero hF h
  have h2 : SSet.RealizationEquiv (partsMap P F W e) := by
    refine h1.of_comp_left ?_
    rw [vertexInc_partsMap]
    exact realizationEquiv_vertexInc_last h.zero hF h
  obtain ⟨B, ⟨β⟩⟩ := exists_lift_flag hF h ((restrictFunctor Q e).obj W)
  have h3 := (realizationEquiv_vertexInc_first_iff h.zero h.iso h.biprod B β).mpr h1
  have h4 := h3.comp h2
  rw [vertexInc_partsMap] at h4
  exact h4

end Vertices

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
