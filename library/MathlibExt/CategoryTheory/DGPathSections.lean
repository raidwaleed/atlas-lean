/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.CosimplicialDGMappingModels
public import MathlibExt.CategoryTheory.DGPathData
public import MathlibExt.CategoryTheory.DGPathFactorization
public import MathlibExt.CategoryTheory.DGTrivialFibrationCriterion

/-!
# Sections of DG categories of homotopies

Let `P` be homotopy data over a DG category `A` (`MathlibExt.DGSource.DGPathData`). We say that
`P` is liftable when selected paths exist at every object, naturality defects of closed
degree-zero morphisms are coboundaries, and the sub-bimodule has no cohomology in negative degrees.
Under these conditions the projection `P.Obj ⥤ A` behaves like a fibration whose fibres have
cohomology in positive degrees only.

The main result is `DGPathData.exists_section_extending`. Let `i : A ⟶ B` be a cofibration and
suppose a liftable projection over `B` has a section. If every liftable projection over `A` has a
section (`HasSections A`), then every partial section along `i` extends to a section over `B`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Limits

namespace MathlibExt.DGSource

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGFibrations

universe v u u' w w'

/-! ### Identifications of equal objects -/

section Ext

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C]

/-- The identity morphism between two equal objects. -/
def idOf {x y : C} (h : x = y) : DGHom R 0 x y := h ▸ dgId R x

@[simp]
private theorem idOf_rfl (x : C) : idOf (R := R) (rfl : x = x) = dgId R x := rfl

/-- The identification of two equal objects is a homotopy equivalence. -/
theorem isHomotopyEquiv_idOf {x y : C} (h : x = y) : IsHomotopyEquiv (idOf (R := R) h) := by
  subst h
  exact isHomotopyEquiv_dgId x

/-- A DG functor equal to the identity commutes with the identifications of objects. -/
theorem dgMap_comp_idOf {H : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C C}
    (hH : H = EnrichedFunctor.id _ C) {x y : C} (hx : H.obj x = x) (hy : H.obj y = y) {n m : ℤ}
    (b : DGHom R n x y) (e : n + 0 = m) (e' : 0 + n = m) :
    dgComp R (H.dgMap n b) (idOf (R := R) hy) e = dgComp R (idOf (R := R) hx) b e' := by
  subst hH
  obtain rfl : n = m := by omega
  rw [EnrichedFunctor.id_dgMap]
  exact (dgComp_dgId R b).trans (dgId_dgComp R b).symm

end Ext

/-- If subtracting two terms successively from zero gives zero, their sum vanishes. -/
theorem add_eq_zero_of_sub_sub {M : Type*} [AddCommGroup M] {a s t : M} (ha : a = 0)
    (h : a - s - t = 0) : s + t = 0 := by
  subst ha
  have := congrArg Neg.neg h
  simpa [sub_eq_add_neg, add_comm] using this

/-- Subtracting two terms from zero gives `r` if they sum to `-r`. -/
theorem sub_sub_eq_of_add_eq_neg {M : Type*} [AddCommGroup M] {a s t r : M} (ha : a = 0)
    (h : s + t = -r) : a - s - t = r := by
  subst ha
  rw [sub_sub, h, zero_sub, neg_neg]

namespace DGPathData

section Liftable

variable {R : Type v} [CommRing R] {A : Type u} {E : Type w} [DGCategory R A] [DGCategory R E]

/-- Homotopy data whose projection has path lifting properties: selected paths exist everywhere,
closed degree-zero morphisms lift to closed morphisms, and the sub-bimodule has no cohomology in
negative degrees. -/
structure IsLiftable (P : DGPathData R A E) : Prop where
  exists_path (x : A) : ∃ ψ, P.Good x ψ
  exists_defect (X Y : P.Obj) (b : DGHom R 0 X.base Y.base) (hb : dgDifferential R 0 b = 0) :
    ∃ h ∈ P.sub X.base Y.base (-1), ((dgHomComplex R (P.F.obj X.base) (P.G.obj Y.base)).d
      (-1) 0).hom h = dgComp R (P.F.dgMap 0 b) Y.path (add_zero 0) -
        dgComp R X.path (P.G.dgMap 0 b) (add_zero 0)
  exact (x y : A) (m : ℤ) (hm : m ≤ -1) (h : DGHom R m (P.F.obj x) (P.G.obj y))
    (hh : h ∈ P.sub x y m) (hd : dgDifferential R m h = 0) :
    ∃ h' ∈ P.sub x y (m - 1),
      ((dgHomComplex R (P.F.obj x) (P.G.obj y)).d (m - 1) m).hom h' = h

variable {P : DGPathData R A E}

/-- Two objects of the DG category of homotopies are equal if their components are. -/
theorem obj_ext {X Y : P.Obj} (h : X.base = Y.base) (h' : X.path ≍ Y.path) : X = Y := by
  obtain ⟨x, ψ, _⟩ := X
  obtain ⟨y, φ, _⟩ := Y
  obtain rfl : x = y := h
  obtain rfl : ψ = φ := eq_of_heq h'
  rfl

/-- The second component of a coboundary, with free degrees. -/
theorem snd_d' {X Y : P.Obj} {n m : ℤ} (e : n + 1 = m) (f : DGHom R n X Y) :
    snd (((dgHomComplex R X Y).d n m).hom f) =
      dgComp R (P.F.dgMap n (fst f)) Y.path (by omega) -
      dgComp R X.path (P.G.dgMap n (fst f)) (by omega) -
      ((dgHomComplex R (P.F.obj X.base) (P.G.obj Y.base)).d (n - 1) (m - 1)).hom (snd f) := by
  subst e
  exact snd_d f

/-- The first component of a coboundary, with free degrees. -/
theorem fst_d' {X Y : P.Obj} {n m : ℤ} (e : n + 1 = m) (f : DGHom R n X Y) :
    fst (((dgHomComplex R X Y).d n m).hom f) =
      ((dgHomComplex R X.base Y.base).d n m).hom (fst f) := by
  subst e
  exact fst_d f

/-- The naturality defect of a closed morphism is closed. -/
theorem d_defect (X Y : P.Obj) (b : DGHom R 0 X.base Y.base) (hb : dgDifferential R 0 b = 0) :
    dgDifferential R 0 (dgComp R (P.F.dgMap 0 b) Y.path (add_zero 0) -
      dgComp R X.path (P.G.dgMap 0 b) (zero_add 0)) = 0 := by
  rw [map_sub, dgDifferential_dgComp, dgDifferential_dgComp, X.closed, Y.closed,
    P.F.dgDifferential_dgMap_eq_zero hb, P.G.dgDifferential_dgMap_eq_zero hb]
  simp

/-- The second component of the equation satisfied by a closed morphism. -/
theorem snd_of_closed {X Y : P.Obj} {n : ℤ} {f : DGHom R n X Y} (hf : dgDifferential R n f = 0) :
    dgComp R (P.F.dgMap n (fst f)) Y.path (add_zero n) -
      dgComp R X.path (P.G.dgMap n (fst f)) (zero_add n) -
      ((dgHomComplex R (P.F.obj X.base) (P.G.obj Y.base)).d (n - 1) n).hom (snd f) = 0 := by
  have h := congrArg snd hf
  rw [snd_d, map_zero] at h
  have aux (j : ℤ) (hj : j = n + 1 - 1) :
      dgComp R (P.F.dgMap n (fst f)) Y.path (by omega : n + 0 = j) -
        dgComp R X.path (P.G.dgMap n (fst f)) (by omega : 0 + n = j) -
        ((dgHomComplex R (P.F.obj X.base) (P.G.obj Y.base)).d (n - 1) j).hom (snd f) = 0 := by
    subst hj
    exact h
  exact aux n (by omega)

/-- Homogeneous morphisms lift along the projection. -/
theorem exists_fst_eq (X Y : P.Obj) {n : ℤ} (b : DGHom R n X.base Y.base) :
    ∃ f : DGHom R n X Y, fst f = b :=
  ⟨homMk X Y b 0 (zero_mem _), rfl⟩

/-- Closed degree-zero morphisms lift to closed morphisms. -/
theorem IsLiftable.exists_closed_lift (hP : P.IsLiftable) (X Y : P.Obj)
    (b : DGHom R 0 X.base Y.base) (hb : dgDifferential R 0 b = 0) :
    ∃ f : DGHom R 0 X Y, dgDifferential R 0 f = 0 ∧ fst f = b := by
  obtain ⟨h, hh, hd⟩ := hP.exists_defect X Y b hb
  refine ⟨homMk X Y b h hh, hom_ext ?_ ?_, rfl⟩
  · rw [fst_d, fst_homMk, hb, map_zero]
  · rw [snd_d, fst_homMk, snd_homMk, map_zero]
    exact sub_eq_zero.2 hd.symm

/-- A cocycle of nonpositive degree in the kernel of the projection is a coboundary in the
kernel. -/
theorem IsLiftable.exists_primitive (hP : P.IsLiftable) {X Y : P.Obj} {n m : ℤ} (e : m + 1 = n)
    (hn : n ≤ 0) (f : DGHom R n X Y) (hf : dgDifferential R n f = 0) (hf' : fst f = 0) :
    ∃ g : DGHom R m X Y, fst g = 0 ∧ ((dgHomComplex R X Y).d m n).hom g = f := by
  obtain rfl : m = n - 1 := by omega
  have h := congrArg snd hf
  rw [snd_d, hf', map_zero, map_zero, map_zero, zero_dgComp, dgComp_zero, sub_zero, zero_sub,
    neg_eq_zero] at h
  obtain ⟨h', hh', hd⟩ := hP.exact X.base Y.base (n - 1) (by omega) (snd f) (snd_mem f) (by
    rw [show n + 1 - 1 = n - 1 + 1 by omega] at h
    exact h)
  refine ⟨homMk X Y 0 (-h') (neg_mem hh'), rfl, hom_ext ?_ ?_⟩
  · rw [fst_d' (by omega), fst_homMk, map_zero, hf']
  · rw [snd_d' (by omega), fst_homMk, snd_homMk, map_zero, map_zero, zero_dgComp, dgComp_zero,
      sub_zero, zero_sub, map_neg, neg_neg]
    exact hd

/-- A closed morphism of a liftable DG category of homotopies is a homotopy equivalence as soon
as its projection is one. -/
theorem IsLiftable.isHomotopyEquiv (hP : P.IsLiftable) {X Y : P.Obj} {f : DGHom R 0 X Y}
    (hf : dgDifferential R 0 f = 0) (h : IsHomotopyEquiv (fst f)) : IsHomotopyEquiv f := by
  obtain ⟨-, v, hv, ⟨b, hb⟩, ⟨b', hb'⟩⟩ := isHomotopyEquiv_iff.1 h
  obtain ⟨g, hg, rfl⟩ := hP.exists_closed_lift Y X v hv
  have key {Z : P.Obj} (a : DGHom R 0 Z Z) (ha : dgDifferential R 0 a = 0)
      (b : DGHom R (-1) Z.base Z.base)
      (hb : fst a = dgId R Z.base + ((dgHomComplex R Z.base Z.base).d (-1) 0).hom b) :
      ∃ c : DGHom R (-1) Z Z, a = dgId R Z + ((dgHomComplex R Z Z).d (-1) 0).hom c := by
    obtain ⟨b', hb'⟩ := exists_fst_eq Z Z b
    obtain ⟨c, -, hc⟩ := hP.exists_primitive (m := -1) (by norm_num) le_rfl
      (a - dgId R Z - ((dgHomComplex R Z Z).d (-1) 0).hom b') (by
        rw [map_sub, map_sub, ha, dgDifferential_dgId, sub_zero, zero_sub, neg_eq_zero]
        exact d_d_apply _ _ _ _) (by
        rw [map_sub, map_sub, fst_dgId, fst_d' (by norm_num), hb', hb, add_sub_cancel_left,
          sub_self])
    refine ⟨b' + c, ?_⟩
    rw [map_add]
    exact eq_add_of_sub_eq' (eq_add_of_sub_eq' hc.symm)
  refine isHomotopyEquiv_iff.2 ⟨hf, g, hg, key _ ?_ b ((fst_comp _ _ _).trans hb),
    key _ ?_ b' ((fst_comp _ _ _).trans hb')⟩
  · rw [dgDifferential_dgComp, hf, hg]
    simp
  · rw [dgDifferential_dgComp, hf, hg]
    simp

/-- Over a homotopy equivalence of the base, the cone of a closed morphism is acyclic on the
kernels of the projection. -/
theorem IsLiftable.exists_cone_primitive (hP : P.IsLiftable) {x y z : P.Obj} {ψ : DGHom R 0 x y}
    (hψ : dgDifferential R 0 ψ = 0) (h : IsHomotopyEquiv (fst ψ))
    {n : ℤ} {β : DGHom R n y z} {η : DGHom R (n - 1) x z} (hβ : fst β = 0) (hη : fst η = 0)
    (hdβ : dgDifferential R n β = 0)
    (hdη : dgComp R ψ β (zero_add n) + ((dgHomComplex R x z).d (n - 1) n).hom η = 0) :
    ∃ (β' : DGHom R (n - 1) y z) (η' : DGHom R (n - 1 - 1) x z), fst β' = 0 ∧ fst η' = 0 ∧
      ((dgHomComplex R y z).d (n - 1) n).hom β' = β ∧
      dgComp R ψ β' (zero_add _) + ((dgHomComplex R x z).d (n - 1 - 1) (n - 1)).hom η' = -η := by
  obtain ⟨β', hβ', η', hη', h₁, h₂⟩ := (hP.isHomotopyEquiv hψ h).exists_cone_primitive (z := z)
    (fun t m ↦ LinearMap.ker (fst (P := P) (X := t) (Y := z) (n := m)))
    (fun h a s hs ↦ by
      rw [LinearMap.mem_ker] at hs ⊢
      rw [fst_comp, hs, dgComp_zero])
    (m := n - 1) (l := n - 1 - 1) (by omega) (by omega) hβ hη hdβ hdη
  exact ⟨β', η', hβ', hη', h₁, h₂⟩

variable {A' : Type u'} [DGCategory R A']

/-- Base change preserves liftability. -/
theorem IsLiftable.comap (hP : P.IsLiftable)
    (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A) : (P.comap c).IsLiftable where
  exists_path x := hP.exists_path (c.obj x)
  exists_defect X Y b hb := by
    obtain ⟨h, hh, hd⟩ := hP.exists_defect (P.comapObj c X) (P.comapObj c Y) (c.dgMap 0 b)
      (c.dgDifferential_dgMap_eq_zero hb)
    refine ⟨h, hh, hd.trans ?_⟩
    erw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap]
    rfl
  exact x y m hm h hh hd := hP.exact (c.obj x) (c.obj y) m hm h hh hd

end Liftable

section Sections

variable {k : Type u} [CommRing k] {B : DGCat k} {E : Type w} [DGCategory k E]

/-- The DG category of homotopies as a bundled DG category. -/
abbrev total (P : DGPathData k B E) : DGCat k := DGCat.of k P.Obj

/-- The projection as a morphism of bundled DG categories. -/
abbrev π (P : DGPathData k B E) : P.total ⟶ B := P.proj

/-- The comparison from a base change as a morphism of bundled DG categories. -/
abbrev comapHom (P : DGPathData k B E) {A : DGCat k} (c : A ⟶ B) : (P.comap c).total ⟶ P.total :=
  P.comapFunctor c

/-- The functor on total categories induced by base change lies over the base map. -/
theorem comapHom_π (P : DGPathData k B E) {A : DGCat k} (c : A ⟶ B) :
    P.comapHom c ≫ P.π = (P.comap c).π ≫ c := by
  refine dgFunctor_ext (fun _ ↦ rfl) fun X Y n f ↦ ?_
  change EnrichedFunctor.dgMap (EnrichedFunctor.comp _ (P.comapFunctor c) P.proj) n f ≍
    EnrichedFunctor.dgMap (EnrichedFunctor.comp _ (P.comap c).proj c) n f
  rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap, comapFunctor_dgMap]
  exact heq_of_eq ((P.proj_dgMap _).trans (congrArg _ ((P.comap c).proj_dgMap f).symm))

/-- Postcomposing with the projection takes the first component of the image of a morphism. -/
theorem comp_π_dgMap (P : DGPathData k B E) {A : DGCat k} (s : A ⟶ P.total) {x y : A} {n : ℤ}
    (b : DGHom k n x y) : EnrichedFunctor.dgMap (s ≫ P.π) n b =
      fst (P := P) (X := s.obj x) (Y := s.obj y) (EnrichedFunctor.dgMap s n b) :=
  (EnrichedFunctor.comp_dgMap _ _ _).trans (P.proj_dgMap _)

/-- A functor precomposed with the projection acts on the first component of each morphism. -/
theorem comp_dgMap_π {P : DGPathData k B E} {D : DGCat k} (ε : B ⟶ D) {x y : P.Obj} {n : ℤ}
    (b : DGHom k n x y) :
    EnrichedFunctor.dgMap (P.π ≫ ε) n b = EnrichedFunctor.dgMap ε n (fst b) :=
  (EnrichedFunctor.comp_dgMap _ _ _).trans (congrArg _ (P.proj_dgMap _))

/-- A DG category `A` has sections of liftable projections. -/
def HasSections (A : DGCat k) : Prop :=
  ∀ (E' : DGCat k) (Q : DGPathData k A E'), Q.IsLiftable → ∃ s : A ⟶ Q.total, s ≫ Q.π = 𝟙 A

variable {P : DGPathData k B E} (s₀ : B ⟶ P.total) (hs₀ : s₀ ≫ P.π = 𝟙 B)

include hs₀ in
/-- The object chosen by a section projects back to the given base object. -/
theorem section_obj_base (x : B) : (s₀.obj x).base = x :=
  congrArg (fun F : B ⟶ B ↦ F.obj x) hs₀

/-- Homotopies over the base from the composite of the projection with a section `s₀` to the
identity of the total DG category. -/
def toSection : DGPathData k P.total P.total where
  F := EnrichedFunctor.comp _ P.proj s₀
  G := EnrichedFunctor.id _ _
  sub X Y n := LinearMap.ker (fst (P := P) (X := s₀.obj X.base) (Y := Y) (n := n))
  sub_d {X Y} i j h hh := by
    by_cases hij : i + 1 = j
    · exact (fst_d' (P := P) (X := s₀.obj X.base) (Y := Y) hij h).trans
        ((congrArg _ hh).trans (map_zero _))
    · rw [HomologicalComplex.shape _ _ _ hij]
      exact zero_mem _
  sub_left {X Y Z p q n} e b h hh :=
    (fst_comp (P := P) (X := s₀.obj X.base) (Y := s₀.obj Y.base) (Z := Z) _ h e).trans
      ((congrArg (fun t ↦ dgComp k _ t e) hh).trans (dgComp_zero k _ e))
  sub_right {X Y Z p q n} e h hh b :=
    (fst_comp (P := P) (X := s₀.obj X.base) (Y := Y) (Z := Z) h _ e).trans
      ((congrArg (fun t ↦ dgComp k t _ e) hh).trans (zero_dgComp k _ e))
  Good X ψ := dgDifferential k 0 ψ = 0 ∧
    fst (P := P) (X := s₀.obj X.base) (Y := X) ψ = idOf (section_obj_base s₀ hs₀ X.base)
  closed h := h.1
  defect {X Y ψ ψ'} hψ hψ' n m e e' b := by
    refine (map_sub (fst (P := P) (X := s₀.obj X.base) (Y := Y)) _ _).trans (sub_eq_zero.2 ?_)
    refine (fst_comp (P := P) (X := s₀.obj X.base) (Y := s₀.obj Y.base) (Z := Y) _ _ _).trans
      (Eq.trans ?_ (fst_comp (P := P) (X := s₀.obj X.base) (Y := X) (Z := Y) _ _ _).symm)
    rw [hψ.2, hψ'.2, EnrichedFunctor.comp_dgMap, EnrichedFunctor.id_dgMap, proj_dgMap]
    exact (congrArg (fun t ↦ dgComp k t _ e) (comp_π_dgMap P s₀ (fst b)).symm).trans
      (dgMap_comp_idOf (H := s₀ ≫ P.π) hs₀ _ _ (fst b) e e')

private theorem toSection_isLiftable (hP : P.IsLiftable) : (toSection s₀ hs₀).IsLiftable where
  exists_path X := by
    obtain ⟨ψ, h₁, h₂⟩ := hP.exists_closed_lift (s₀.obj X.base) X
      (idOf (section_obj_base s₀ hs₀ X.base)) ((mem_dgCycles k).1 (isHomotopyEquiv_idOf _).1)
    exact ⟨ψ, h₁, h₂⟩
  exists_defect X Y b hb := by
    obtain ⟨h, h₁, h₂⟩ := hP.exists_primitive (X := s₀.obj X.base.base) (Y := Y.base) (m := -1)
      (by norm_num) le_rfl _ (d_defect X Y b hb)
      ((toSection s₀ hs₀).defect X.good Y.good (add_zero 0) (add_zero 0) b)
    exact ⟨h, h₁, h₂⟩
  exact X Y m hm h hh hd := by
    obtain ⟨h', h₁, h₂⟩ := hP.exists_primitive (X := s₀.obj X.base) (Y := Y) (m := m - 1)
      (by omega) (by omega) h hd hh
    exact ⟨h', h₁, h₂⟩

private theorem toSection_F_dgMap {X Y : P.Obj} {n : ℤ} (f : DGHom k n X Y) :
    (toSection s₀ hs₀).F.dgMap n f = EnrichedFunctor.dgMap s₀ n (fst f) :=
  (EnrichedFunctor.comp_dgMap _ _ _).trans (congrArg _ (P.proj_dgMap _))

private theorem toSection_G_dgMap {X Y : P.Obj} {n : ℤ} (f : DGHom k n X Y) :
    (toSection s₀ hs₀).G.dgMap n f = f := EnrichedFunctor.id_dgMap _

private theorem comp_toSection_π_dgMap {X Y : (toSection s₀ hs₀).Obj} {n : ℤ} (f : DGHom k n X Y) :
    EnrichedFunctor.dgMap ((toSection s₀ hs₀).π ≫ P.π) n f = fst (P := P) (fst f) :=
  (comp_π_dgMap P (toSection s₀ hs₀).π f).trans
    (congrArg _ ((toSection s₀ hs₀).proj_dgMap f))

/-- The kernels of the projection from the homotopies starting at a section to the base are
acyclic. -/
theorem toSection_exists_primitive (hP : P.IsLiftable) {X Y : (toSection s₀ hs₀).Obj} {n : ℤ}
    (a : DGHom k n X Y) (ha : dgDifferential k n a = 0) (hβ : fst (P := P) (fst a) = 0) :
    ∃ a' : DGHom k (n - 1) X Y, fst (P := P) (fst a') = 0 ∧
      ((dgHomComplex k X Y).d (n - 1) n).hom a' = a := by
  have hη := snd_of_closed ha
  rw [toSection_F_dgMap, toSection_G_dgMap, hβ, map_zero] at hη
  have he : IsHomotopyEquiv (fst (P := P) (X := s₀.obj X.base.base) (Y := X.base) X.path) :=
    X.good.2 ▸ isHomotopyEquiv_idOf _
  obtain ⟨β', η', hβ', hη', h₁, h₂⟩ := hP.exists_cone_primitive (x := s₀.obj X.base.base)
    (y := X.base) (z := Y.base) X.closed he (β := fst a) (η := snd a) hβ (snd_mem a)
    ((fst_d a).symm.trans ((congrArg _ ha).trans (map_zero _)))
    (add_eq_zero_of_sub_sub (zero_dgComp k _ _) hη)
  refine ⟨homMk X Y β' η' hη', hβ', hom_ext ((fst_d' (by omega) _).trans h₁) ?_⟩
  refine (snd_d' (by omega) _).trans ?_
  rw [fst_homMk, snd_homMk, toSection_F_dgMap, toSection_G_dgMap, hβ', map_zero]
  exact sub_sub_eq_of_add_eq_neg (zero_dgComp k _ _) h₂

/-- The projection from the homotopies starting at a section to the base is a trivial
fibration. -/
theorem toSection_isTrivialFibration (hP : P.IsLiftable) :
    IsTrivialFibration ((toSection s₀ hs₀).π ≫ P.π) := by
  refine isTrivialFibration_of_acyclic_kernel _ (fun x ↦ ?_) (fun X Y n b ↦ ?_)
    fun X Y n a ha ha' ↦ ?_
  · obtain ⟨ψ, hψ⟩ := (toSection_isLiftable s₀ hs₀ hP).exists_path (s₀.obj x)
    exact ⟨⟨s₀.obj x, ψ, hψ⟩, section_obj_base s₀ hs₀ x⟩
  · obtain ⟨c, hc⟩ := exists_fst_eq (P := P) X.base Y.base b
    obtain ⟨a, ha⟩ := exists_fst_eq (P := toSection s₀ hs₀) X Y c
    exact ⟨a, (comp_toSection_π_dgMap s₀ hs₀ a).trans ((congrArg _ ha).trans hc)⟩
  · obtain ⟨a', h₁, h₂⟩ := toSection_exists_primitive s₀ hs₀ hP a ha
      ((comp_toSection_π_dgMap s₀ hs₀ a).symm.trans ha')
    exact ⟨a', (comp_toSection_π_dgMap s₀ hs₀ a').trans h₁, h₂⟩

/-- **Extension of sections along a cofibration.** Let `i : A ⟶ B` be a cofibration of DG
categories and `P` liftable homotopy data over `B` which has a section. If `A` has sections of all
liftable projections, then every partial section over `A` extends to a section over `B`. -/
theorem exists_section_extending (s₀ : B ⟶ P.total) (hs₀ : s₀ ≫ P.π = 𝟙 B) {A : DGCat k}
    (i : A ⟶ B) (hi : dgCofibrations k i) (hA : HasSections A) (hP : P.IsLiftable)
    (a : A ⟶ P.total) (ha : a ≫ P.π = i) : ∃ s : B ⟶ P.total, i ≫ s = a ∧ s ≫ P.π = 𝟙 B := by
  obtain ⟨u, hu⟩ : ∃ u : A ⟶ (toSection s₀ hs₀).total, u ≫ (toSection s₀ hs₀).π = a := by
    obtain ⟨t, ht⟩ := hA P.total ((toSection s₀ hs₀).comap a)
      ((toSection_isLiftable s₀ hs₀ hP).comap a)
    refine ⟨t ≫ (toSection s₀ hs₀).comapHom a, ?_⟩
    rw [Category.assoc, comapHom_π, reassoc_of% ht]
  obtain ⟨l, hl₁, hl₂⟩ := hi _ _ ((toSection s₀ hs₀).π ≫ P.π)
    (toSection_isTrivialFibration s₀ hs₀ hP) u (𝟙 B)
    (by rw [← Category.assoc, hu, ha, Category.comp_id])
  exact ⟨l ≫ (toSection s₀ hs₀).π, by rw [← Category.assoc, hl₁, hu],
    by rw [Category.assoc, hl₂]⟩

end Sections

end DGPathData

end MathlibExt.DGSource
