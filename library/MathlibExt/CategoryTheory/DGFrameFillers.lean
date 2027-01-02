/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGFrameSections
public import MathlibExt.CategoryTheory.DGInducedCategory

/-!
# Extending DG functors from the boundary of a frame

Let `R` be a Reedy cofibrant cosimplicial resolution of the unit DG category, let `n ≥ 1`, and let
`g` be a DG functor from the `n`-th latching object of `R` to a DG category `D`. Assume that every
value of `g` receives a homotopy class of equivalences from a fixed object `x₀`, compatibly with the
closed morphisms on the faces, and that the morphisms from `x₀` to the values of `g` have no
cohomology in negative degrees. Then `g` extends to the `n`-th term of the frame, and so does the
family of homotopy classes (`DGFrameFillers.exists_extension`).

The proof builds a DG category of homotopies `x₀ ⟶ g w` which projects to the unit DG category by
a trivial fibration, and lifts the augmentation of the frame.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Limits

namespace MathlibExt.DGSource

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGFibrations
open DGHomotopyCategory

universe u w

variable {k : Type u} [CommRing k]

/-- The cone of a homotopy equivalence is acyclic. -/
theorem exists_cone_primitive {D : Type w} [DGCategory k D] {x y z : D} {ψ : DGHom k 0 x y}
    (hψ : IsHomotopyEquiv ψ) {n : ℤ} (β : DGHom k n y z) (η : DGHom k (n - 1) x z)
    (hβ : dgDifferential k n β = 0)
    (hη : 0 - dgComp k ψ β (zero_add n) - ((dgHomComplex k x z).d (n - 1) n).hom η = 0) :
    ∃ (β' : DGHom k (n - 1) y z) (η' : DGHom k (n - 1 - 1) x z),
      ((dgHomComplex k y z).d (n - 1) n).hom β' = β ∧
      0 - dgComp k ψ β' (zero_add (n - 1)) -
        ((dgHomComplex k x z).d (n - 1 - 1) (n - 1)).hom η' = η := by
  obtain ⟨β', -, η', -, h₁, h₂⟩ := hψ.exists_cone_primitive (z := z) (fun _ _ ↦ ⊤)
    (fun _ _ _ _ ↦ Submodule.mem_top) (m := n - 1) (l := n - 1 - 1) (by omega) (by omega)
    (β := β) (η := η) Submodule.mem_top Submodule.mem_top hβ (add_eq_zero_of_sub_sub rfl hη)
  exact ⟨β', η', h₁, sub_sub_eq_of_add_eq_neg rfl h₂⟩

namespace DGFrameFillers

variable {T : DGCat k} (U : DGUnitStructure k T) {L B : DGCat k} {D : Type w} [DGCategory k D]

section ClassPath

variable (ε : L ⟶ T) (g : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) L D) {x₀ : D}
  (κ : ∀ w : L, of k x₀ ⟶ of k (g.obj w))

/-- The homotopies from the constant DG functor at `x₀` to `g` in prescribed homotopy classes. The
base has the objects of `L`, and its morphisms are pairs of a morphism of the unit DG category and
a morphism of `D`. -/
def classPath : DGPathData k (DGInducedProd ε.obj g.obj) D where
  F := EnrichedFunctor.comp (CochainComplex (ModuleCat.{u} k) ℤ)
    (DGInducedProd.projFst ε.obj g.obj) (U.point x₀)
  G := DGInducedProd.projSnd ε.obj g.obj
  sub _ _ _ := ⊤
  sub_d _ _ _ _ := Submodule.mem_top
  sub_left _ _ _ _ := Submodule.mem_top
  sub_right _ _ _ _ := Submodule.mem_top
  Good w ψ := ∃ hψ : (show DGHom k 0 x₀ (g.obj w) from ψ) ∈ dgCycles k x₀ (g.obj w),
    homOf k (X := x₀) (Y := g.obj w) ψ hψ = κ w
  closed h := (mem_dgCycles k).1 h.choose
  defect _ _ _ _ _ _ _ := Submodule.mem_top

/-- The base change of the homotopies to `L`. -/
abbrev classPathOver : DGPathData k L D :=
  (classPath U ε g κ).comap (DGInducedProd.lift ε g)

end ClassPath

section TrivialFibration

variable (ε : L ⟶ T) (g : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) L D) {x₀ : D}
  (κ : ∀ w : L, of k x₀ ⟶ of k (g.obj w))

/-- The base of the homotopies as a bundled DG category. -/
abbrev classBase : DGCat k := DGCat.of k (DGInducedProd ε.obj g.obj)

/-- The homotopies as homotopy data over a bundled DG category. -/
abbrev classData : DGPathData k (classBase ε g) D := classPath U ε g κ

/-- The projection of the homotopies to the unit DG category. -/
abbrev classProj : (classData U ε g κ).total ⟶ T :=
  (classData U ε g κ).π ≫ (DGInducedProd.projFst ε.obj g.obj : classBase ε g ⟶ T)

private theorem classProj_dgMap {X Y : (classPath U ε g κ).Obj} {n : ℤ} (a : DGHom k n X Y) :
    EnrichedFunctor.dgMap (classProj U ε g κ) n a = DGInducedProd.fst (DGPathData.fst a) :=
  (DGPathData.comp_dgMap_π (P := classData U ε g κ) (DGInducedProd.projFst ε.obj g.obj) a).trans
    (DGInducedProd.projFst_dgMap _)

private theorem classPath_F_dgMap {X Y : DGInducedProd ε.obj g.obj} {n : ℤ} (a : DGHom k n X Y) :
    (classPath U ε g κ).F.dgMap n a = U.pointMap x₀ n (DGInducedProd.fst a) :=
  (EnrichedFunctor.comp_dgMap _ _ _).trans
    ((U.point_dgMap x₀ _).trans (congrArg _ (DGInducedProd.projFst_dgMap a)))

private theorem classPath_G_dgMap {X Y : DGInducedProd ε.obj g.obj} {n : ℤ} (a : DGHom k n X Y) :
    (classPath U ε g κ).G.dgMap n a = DGInducedProd.snd a := DGInducedProd.projSnd_dgMap a

/-- The second component of the coboundary of a homotopy whose component in the unit DG category
vanishes. -/
theorem snd_d_of_fst_eq_zero {X Y : (classPath U ε g κ).Obj} {m n : ℤ} (e : m + 1 = n)
    (a : DGHom k m X Y) (ha : DGInducedProd.fst (DGPathData.fst a) = 0) :
    @Eq (DGHom k (n - 1) x₀ (g.obj Y.base))
      (DGPathData.snd (((dgHomComplex k X Y).d m n).hom a))
      (0 - dgComp k (X := x₀) (Y := g.obj X.base) (Z := g.obj Y.base) X.path
          (DGInducedProd.snd (DGPathData.fst a)) (by omega : 0 + m = n - 1) -
        ((dgHomComplex k x₀ (g.obj Y.base)).d (m - 1) (n - 1)).hom (DGPathData.snd a)) := by
  have h := DGPathData.snd_d' e a
  rw [classPath_F_dgMap, classPath_G_dgMap, ha, map_zero, zero_dgComp] at h
  exact h

variable [∀ w, IsIso (κ w)]

omit [∀ w, IsIso (κ w)] in
/-- The coboundary of a homotopy with given components. -/
theorem exists_d_eq {X Y : (classPath U ε g κ).Obj} {n : ℤ} (a : DGHom k n X Y)
    (ha : DGInducedProd.fst (DGPathData.fst a) = 0)
    (β' : DGHom k (n - 1) (g.obj X.base) (g.obj Y.base))
    (η' : DGHom k (n - 1 - 1) x₀ (g.obj Y.base))
    (h₁ : ((dgHomComplex k (g.obj X.base) (g.obj Y.base)).d (n - 1) n).hom β' =
      DGInducedProd.snd (DGPathData.fst a))
    (h₂ : 0 - dgComp k (X := x₀) (Y := g.obj X.base) (Z := g.obj Y.base) X.path β'
          (zero_add (n - 1)) -
        ((dgHomComplex k x₀ (g.obj Y.base)).d (n - 1 - 1) (n - 1)).hom η' = DGPathData.snd a) :
    ∃ a' : DGHom k (n - 1) X Y, DGInducedProd.fst (DGPathData.fst a') = 0 ∧
      ((dgHomComplex k X Y).d (n - 1) n).hom a' = a := by
  obtain ⟨a', ha₁, ha₂, ha₃⟩ : ∃ a' : DGHom k (n - 1) X Y,
      DGInducedProd.fst (DGPathData.fst a') = 0 ∧ DGInducedProd.snd (DGPathData.fst a') = β' ∧
        DGPathData.snd a' = η' :=
    ⟨DGPathData.homMk (P := classPath U ε g κ) X Y (DGInducedProd.homMk _ _ 0 β') η'
      Submodule.mem_top, rfl, rfl, rfl⟩
  subst ha₂ ha₃
  have e : n - 1 + 1 = n := by omega
  refine ⟨a', ha₁, DGPathData.hom_ext
    ((DGPathData.fst_d' e a').trans (DGInducedProd.hom_ext ?_ ?_))
    ((snd_d_of_fst_eq_zero U ε g κ e a' ha₁).trans h₂)⟩
  · exact (DGInducedProd.fst_d' e (DGPathData.fst a')).trans
      ((congrArg _ ha₁).trans ((map_zero _).trans ha.symm))
  · exact (DGInducedProd.snd_d' e (DGPathData.fst a')).trans h₁

private theorem classProj_exists_primitive {X Y : (classPath U ε g κ).Obj} {n : ℤ}
    (a : DGHom k n X Y)
    (ha : dgDifferential k n a = 0) (ha' : DGInducedProd.fst (DGPathData.fst a) = 0) :
    ∃ a' : DGHom k (n - 1) X Y, DGInducedProd.fst (DGPathData.fst a') = 0 ∧
      ((dgHomComplex k X Y).d (n - 1) n).hom a' = a := by
  have hη := DGPathData.snd_of_closed ha
  rw [classPath_F_dgMap, classPath_G_dgMap, ha', map_zero, zero_dgComp] at hη
  have hdβ : dgDifferential k n (DGInducedProd.snd (DGPathData.fst a)) = 0 := by
    rw [← DGInducedProd.snd_d, ← DGPathData.fst_d, ha, map_zero, map_zero]
  obtain ⟨hψ, hψ'⟩ := X.good
  have hi : IsHomotopyEquiv (x := x₀) (y := g.obj X.base) X.path := ⟨hψ, by
    rw [hψ']
    infer_instance⟩
  obtain ⟨β', η', h₁, h₂⟩ := exists_cone_primitive (x := x₀) (y := g.obj X.base)
    (z := g.obj Y.base) hi _ _ hdβ hη
  exact exists_d_eq U ε g κ a ha' β' η' h₁ h₂

/-- Let `L` have at least one object and the unit DG category `T` at most one, and let all classes
`κ w` be invertible. Then the projection of the homotopies to `T` is a trivial fibration. -/
theorem classProj_isTrivialFibration [Subsingleton T] [Nonempty L] :
    IsTrivialFibration (classProj U ε g κ) := by
  refine isTrivialFibration_of_acyclic_kernel _ (fun t ↦ ?_) (fun X Y n b ↦ ?_)
    fun X Y n a ha ha' ↦ ?_
  · obtain ⟨w⟩ := ‹Nonempty L›
    obtain ⟨ψ, hψ, hψ'⟩ := exists_homOf_eq k (κ w)
    exact ⟨(⟨w, ψ, hψ, hψ'⟩ : (classPath U ε g κ).Obj), Subsingleton.elim _ _⟩
  · refine ⟨DGPathData.homMk (P := classPath U ε g κ) X Y (DGInducedProd.homMk _ _ b 0) 0
      Submodule.mem_top, ?_⟩
    exact classProj_dgMap U ε g κ _
  · obtain ⟨a', h₁, h₂⟩ := classProj_exists_primitive U ε g κ a ha
      ((classProj_dgMap U ε g κ a).symm.trans ha')
    exact ⟨a', (classProj_dgMap U ε g κ a').trans h₁, h₂⟩

end TrivialFibration

section Extension

variable (i : L ⟶ B) (ε : B ⟶ T) (g : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) L D)
  {x₀ : D} (κ : ∀ w : L, of k x₀ ⟶ of k (g.obj w))

/-- A family of homotopy classes from `x₀` to the values of a DG functor is natural if it is
compatible with closed morphisms of degree zero, up to their augmentation. -/
def IsNaturalFamily (ε : B ⟶ T) (g : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) B D)
    (κ : ∀ w : B, of k x₀ ⟶ of k (g.obj w)) : Prop :=
  ∀ ⦃v w : B⦄ (b : DGHom k 0 v w) (hb : dgDifferential k 0 b = 0),
    κ v ≫ homOf k (g.dgMap 0 b) ((mem_dgCycles k).2 (g.dgDifferential_dgMap_eq_zero hb)) =
      U.coord (EnrichedFunctor.dgMap ε 0 b) • κ w

/-- The class of the path of an object of the DG category of homotopies. -/
theorem homOf_path (ε : L ⟶ T) (X : (classPath U ε g κ).Obj) :
    homOf k (X := x₀) (Y := g.obj X.base) X.path ((mem_dgCycles k).2 X.closed) = κ X.base :=
  X.good.choose_spec

/-- For a closed path morphism of degree zero, the second projection of its base morphism
is closed. -/
theorem snd_fst_closed (ε : L ⟶ T) {X Y : (classPath U ε g κ).Obj} {a : DGHom k 0 X Y}
    (ha : dgDifferential k 0 a = 0) :
    dgDifferential k 0 (DGInducedProd.snd (DGPathData.fst a)) = 0 := by
  rw [← DGInducedProd.snd_d, ← DGPathData.fst_d, ha, map_zero, map_zero]

/-- A homotopy between a multiple of `ψ'` and the composite of `ψ` with `b` gives an equality of
homotopy classes. -/
theorem homOf_comp_eq_smul {x y z : D} {ψ : DGHom k 0 x y} {ψ' : DGHom k 0 x z}
    {b : DGHom k 0 y z} (hψ : ψ ∈ dgCycles k x y) (hψ' : ψ' ∈ dgCycles k x z)
    (hb : b ∈ dgCycles k y z) (c : k) (η : DGHom k (0 - 1) x z)
    (h : dgComp k (c • dgId k x) ψ' (add_zero 0) - dgComp k ψ b (zero_add 0) -
      ((dgHomComplex k x z).d (0 - 1) 0).hom η = 0) :
    homOf k ψ hψ ≫ homOf k b hb = c • homOf k ψ' hψ' := by
  rw [smul_dgComp, dgId_dgComp] at h
  rw [← homOf_smul, homOf_comp, homOf_eq_iff, mem_dgBoundaries, dgCompZero_def]
  refine ⟨-η, ?_⟩
  rw [map_neg, neg_eq_iff_eq_neg, neg_sub]
  exact (sub_eq_zero.1 h).symm

/-- Closed morphisms of homotopies are compatible with the classes of the paths. -/
theorem comp_homOf_snd (ε : L ⟶ T) {X Y : (classPath U ε g κ).Obj} (a : DGHom k 0 X Y)
    (ha : dgDifferential k 0 a = 0) :
    κ X.base ≫ homOf k (X := g.obj X.base) (Y := g.obj Y.base)
        (DGInducedProd.snd (DGPathData.fst a)) ((mem_dgCycles k).2 (snd_fst_closed U g κ ε ha)) =
      U.coord (DGInducedProd.fst (DGPathData.fst a)) • κ Y.base := by
  have h := DGPathData.snd_of_closed ha
  rw [classPath_F_dgMap, classPath_G_dgMap, U.pointMap_zero] at h
  rw [← homOf_path U g κ ε X, ← homOf_path U g κ ε Y]
  exact homOf_comp_eq_smul _ _ _ _ (DGPathData.snd a) h

private theorem coord_dgMap_of_eq {F G : B ⟶ T} (h : F = G) {v w : B} (b : DGHom k 0 v w) :
    U.coord (EnrichedFunctor.dgMap F 0 b) = U.coord (EnrichedFunctor.dgMap G 0 b) := by
  subst h
  rfl

/-- **Extension of a DG functor from a section of the homotopies.** Let `i : L ⟶ B` be a
cofibration over the unit DG category `T`, where `L` has at least one object and `T` at most one.
Let `g` be a DG functor on `L` and `κ` a family of invertible classes from `x₀` to the values of
`g`. If the homotopies in the classes `κ` have a section over `L`, then `g` and `κ` extend to
`B`. -/
theorem exists_extension_of_section [Subsingleton T] [Nonempty L] (hi : dgCofibrations k i)
    [∀ w, IsIso (κ w)]
    (hs : ∃ s : L ⟶ (classPathOver U (i ≫ ε) g κ).total,
      s ≫ (classPathOver U (i ≫ ε) g κ).π = 𝟙 L) :
    ∃ (g' : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) B D)
      (κ' : ∀ v : B, of k x₀ ⟶ of k (g'.obj v)),
      EnrichedFunctor.comp _ i g' = g ∧ (∀ w, κ' (i.obj w) ≍ κ w) ∧
        IsNaturalFamily U ε g' κ' := by
  obtain ⟨s, hs⟩ := hs
  let j : L ⟶ classBase (i ≫ ε) g := DGInducedProd.lift (i ≫ ε) g
  let u : L ⟶ (classData U (i ≫ ε) g κ).total := s ≫ (classData U (i ≫ ε) g κ).comapHom j
  have hu : u ≫ (classData U (i ≫ ε) g κ).π = j := by
    rw [Category.assoc, DGPathData.comapHom_π, ← Category.assoc]
    exact (congrArg (· ≫ j) hs).trans (Category.id_comp j)
  obtain ⟨l, hl, hl'⟩ := hi _ _ (classProj U (i ≫ ε) g κ)
    (classProj_isTrivialFibration U (i ≫ ε) g κ) u ε (by
      rw [← Category.assoc, hu]
      exact DGInducedProd.lift_projFst (i ≫ ε) g)
  have hj : i ≫ l ≫ (classData U (i ≫ ε) g κ).π = j := by rw [← Category.assoc, hl, hu]
  have hg' {v w : B} {n : ℤ} (b : DGHom k n v w) :
      (EnrichedFunctor.comp _ (l ≫ (classData U (i ≫ ε) g κ).π)
        (DGInducedProd.projSnd (i ≫ ε).obj g.obj)).dgMap n b =
      DGInducedProd.snd (DGPathData.fst (P := classPath U (i ≫ ε) g κ)
        (X := l.obj v) (Y := l.obj w) (EnrichedFunctor.dgMap l n b)) :=
    (EnrichedFunctor.comp_dgMap _ _ _).trans ((DGInducedProd.projSnd_dgMap _).trans
      (congrArg _ (DGPathData.comp_π_dgMap (classData U (i ≫ ε) g κ) l b)))
  refine ⟨EnrichedFunctor.comp _ (l ≫ (classData U (i ≫ ε) g κ).π)
    (DGInducedProd.projSnd (i ≫ ε).obj g.obj), fun v ↦ κ (l.obj v).base, ?_, fun w ↦ ?_,
    fun v w b hb ↦ ?_⟩
  · refine Eq.trans (dgFunctor_ext (fun _ ↦ rfl) fun X Y n f ↦ heq_of_eq ?_)
      ((congrArg (fun F : L ⟶ classBase (i ≫ ε) g ↦ EnrichedFunctor.comp _ F
        (DGInducedProd.projSnd (i ≫ ε).obj g.obj)) hj).trans (DGInducedProd.lift_projSnd (i ≫ ε) g))
    refine (EnrichedFunctor.comp_dgMap _ _ _).trans ((EnrichedFunctor.comp_dgMap _ _ _).trans ?_)
    refine Eq.trans ?_ (EnrichedFunctor.comp_dgMap _ _ _).symm
    exact (EnrichedFunctor.comp_dgMap _ _ _).symm
  · exact congr_arg_heq κ (congrArg (fun F : L ⟶ classBase (i ≫ ε) g ↦ F.obj w) hj)
  · have ha := EnrichedFunctor.dgDifferential_dgMap_eq_zero l hb
    have h := comp_homOf_snd U g κ (i ≫ ε) (X := l.obj v) (Y := l.obj w) _ ha
    have hc : U.coord (DGInducedProd.fst (DGPathData.fst (P := classPath U (i ≫ ε) g κ)
        (X := l.obj v) (Y := l.obj w) (EnrichedFunctor.dgMap l 0 b))) =
        U.coord (EnrichedFunctor.dgMap ε 0 b) := by
      rw [← coord_dgMap_of_eq U hl' b]
      exact congrArg _ ((EnrichedFunctor.comp_dgMap _ _ _).trans
        (classProj_dgMap U (i ≫ ε) g κ (EnrichedFunctor.dgMap l 0 b))).symm
    rw [hc] at h
    refine Eq.trans ?_ h
    congr 2
    exact hg' b

end Extension

section Frame

open DGFrameSections

variable [Subsingleton T] [Nonempty T] (R : DGFrame k T) (n : SimplexCategory)

/-- The inclusion of a proper face in the latching object. -/
abbrev face (a : LatchingIndex n) :
    R.diagram.obj a.obj.left ⟶ (R.latching n).cocone.pt :=
  (R.latching n).cocone.ι.app a

omit [Subsingleton T] [Nonempty T] in
/-- Restricting the boundary augmentation to a face gives the augmentation of that face. -/
theorem face_augmentation (a : LatchingIndex n) :
    face R n a ≫ boundaryMap R n ≫ R.augmentation.app n = R.augmentation.app a.obj.left := by
  rw [← Category.assoc]
  refine (congrArg (· ≫ R.augmentation.app n) (ι_latchingMap R.diagram R.latching n a)).trans ?_
  exact (R.augmentation.naturality a.obj.hom).trans (Category.comp_id _)

omit [Subsingleton T] [Nonempty T] in
/-- The boundary map restricts on a face to the frame map for that face. -/
theorem face_boundaryMap (a : LatchingIndex n) :
    face R n a ≫ boundaryMap R n = R.diagram.map a.obj.hom :=
  ι_latchingMap R.diagram R.latching n a

variable {R n}

/-- An equality of homotopy classes gives a homotopy. -/
theorem exists_homotopy_of_homOf_comp_eq_smul {x y z : D} {ψ : DGHom k 0 x y} {ψ' : DGHom k 0 x z}
    {b : DGHom k 0 y z} (hψ : ψ ∈ dgCycles k x y) (hψ' : ψ' ∈ dgCycles k x z)
    (hb : b ∈ dgCycles k y z) (c : k)
    (h : homOf k ψ hψ ≫ homOf k b hb = c • homOf k ψ' hψ') :
    ∃ η : DGHom k (-1) x z, ((dgHomComplex k x z).d (-1) 0).hom η =
      dgComp k (c • dgId k x) ψ' (add_zero 0) - dgComp k ψ b (zero_add 0) := by
  rw [← homOf_smul, homOf_comp, homOf_eq_iff, mem_dgBoundaries, dgCompZero_def] at h
  obtain ⟨η, hη⟩ := h
  refine ⟨-η, ?_⟩
  rw [smul_dgComp, dgId_dgComp, map_neg, neg_eq_iff_eq_neg, neg_sub]
  exact hη

private theorem exists_primitive_of_exactAt {x y : D} {m m' : ℤ} (e : m' + 1 = m)
    (h : (dgHomComplex k x y).ExactAt m) (z : DGHom k m x y) (hz : dgDifferential k m z = 0) :
    ∃ z' : DGHom k m' x y, ((dgHomComplex k x y).d m' m).hom z' = z := by
  subst e
  exact (exactAt_iff_forall_exists_dgDifferential_eq k).1 h z hz

variable (g : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (R.latching n).cocone.pt D)
  {x₀ : D} (κ : ∀ w : (R.latching n).cocone.pt, of k x₀ ⟶ of k (g.obj w))

omit [Subsingleton T] [Nonempty T] in
private theorem classPathOver_F_dgMap (ε : L ⟶ T)
    (g : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) L D)
    (κ : ∀ w : L, of k x₀ ⟶ of k (g.obj w)) {x y : L} {m : ℤ} (b : DGHom k m x y) :
    (classPathOver U ε g κ).F.dgMap m b = U.pointMap x₀ m (EnrichedFunctor.dgMap ε m b) :=
  (EnrichedFunctor.comp_dgMap (DGInducedProd.lift ε g) (classData U ε g κ).F b).trans
    ((classPath_F_dgMap U ε g κ _).trans (congrArg (U.pointMap x₀ m)
      (congrArg DGInducedProd.fst (DGInducedProd.lift_dgMap ε g b))))

omit [Subsingleton T] [Nonempty T] in
private theorem classPathOver_G_dgMap (ε : L ⟶ T)
    (g : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) L D)
    (κ : ∀ w : L, of k x₀ ⟶ of k (g.obj w)) {x y : L} {m : ℤ} (b : DGHom k m x y) :
    (classPathOver U ε g κ).G.dgMap m b = g.dgMap m b :=
  (EnrichedFunctor.comp_dgMap (DGInducedProd.lift ε g) (classData U ε g κ).G b).trans
    ((classPath_G_dgMap U ε g κ _).trans
      (congrArg DGInducedProd.snd (DGInducedProd.lift_dgMap ε g b)))

omit [Subsingleton T] [Nonempty T] in
private theorem isLiftable_face (a : LatchingIndex n)
    (h₁ : IsNaturalFamily U (face R n a ≫ boundaryMap R n ≫ R.augmentation.app n)
      (EnrichedFunctor.comp _ (face R n a) g) fun w ↦ κ ((face R n a).obj w))
    (h₂ : ∀ w (m : ℤ), m < 0 → (dgHomComplex k x₀ (g.obj w)).ExactAt m) :
    ((classPathOver U (boundaryMap R n ≫ R.augmentation.app n) g κ).comap
      (face R n a)).IsLiftable where
  exists_path x := by
    obtain ⟨ψ, hψ, hψ'⟩ := exists_homOf_eq k (κ ((face R n a).obj x))
    exact ⟨ψ, hψ, hψ'⟩
  exists_defect X Y b hb := by
    obtain ⟨hψ, hψ'⟩ := X.good
    obtain ⟨hφ, hφ'⟩ := Y.good
    obtain ⟨η, hη⟩ := exists_homotopy_of_homOf_comp_eq_smul (x := x₀)
      (y := g.obj ((face R n a).obj X.base)) (z := g.obj ((face R n a).obj Y.base))
      (ψ := X.path) (ψ' := Y.path) hψ hφ
      ((mem_dgCycles k).2 ((EnrichedFunctor.comp _ (face R n a) g).dgDifferential_dgMap_eq_zero hb))
      _ (by rw [hψ', hφ']; exact h₁ b hb)
    refine ⟨η, Submodule.mem_top, hη.trans ?_⟩
    let Q := classPathOver U (boundaryMap R n ≫ R.augmentation.app n) g κ
    erw [EnrichedFunctor.comp_dgMap (face R n a) Q.F b,
      EnrichedFunctor.comp_dgMap (face R n a) Q.G b]
    rw [classPathOver_F_dgMap, classPathOver_G_dgMap, U.pointMap_zero]
    exact congrArg₂ (fun (s : k)
        (t : DGHom k 0 (g.obj ((face R n a).obj X.base)) (g.obj ((face R n a).obj Y.base))) ↦
      dgComp k (X := x₀) (Y := x₀) (Z := g.obj ((face R n a).obj Y.base))
          (s • dgId k x₀) Y.path (add_zero 0) -
        dgComp k (X := x₀) (Y := g.obj ((face R n a).obj X.base))
          (Z := g.obj ((face R n a).obj Y.base)) X.path t (zero_add 0))
      (congrArg U.coord (EnrichedFunctor.comp_dgMap _ _ _)) (EnrichedFunctor.comp_dgMap _ _ _)
  exact x y m hm h _ hd := by
    obtain ⟨h', hh'⟩ := exists_primitive_of_exactAt (m' := m - 1) (by omega)
      (h₂ ((face R n a).obj y) m (by omega)) h hd
    exact ⟨h', Submodule.mem_top, hh'⟩

omit [Subsingleton T] in
private theorem nonempty_latching (hn : 0 < n.len) : Nonempty (R.latching n).cocone.pt := by
  let a : LatchingIndex n := ⟨Over.mk (SimplexCategory.const (SimplexCategory.mk 0) n 0), hn,
    fun (i j : Fin 1) _ ↦ Subsingleton.elim i j⟩
  obtain ⟨r, -⟩ := (R.augmentation_weak (SimplexCategory.mk 0)).essentiallySurjective
    (Classical.arbitrary T)
  exact ⟨(face R n a).obj r⟩

/-- **Extension of DG functors from the boundary of a frame.** Let `n ≥ 1`, let `g` be a DG functor
on the `n`-th latching object of a frame of the unit DG category, and let `κ` be a family of
invertible homotopy classes from `x₀` to the values of `g`, natural on every proper face. If the
morphisms from `x₀` to the values of `g` have no cohomology in negative degrees, then `g` and `κ`
extend to the `n`-th term of the frame. -/
theorem exists_extension (hn : 0 < n.len) [∀ w, IsIso (κ w)]
    (h₁ : ∀ a : LatchingIndex n,
      IsNaturalFamily U (face R n a ≫ boundaryMap R n ≫ R.augmentation.app n)
        (EnrichedFunctor.comp _ (face R n a) g) fun w ↦ κ ((face R n a).obj w))
    (h₂ : ∀ w (m : ℤ), m < 0 → (dgHomComplex k x₀ (g.obj w)).ExactAt m) :
    ∃ (g' : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (R.diagram.obj n) D)
      (κ' : ∀ v : R.diagram.obj n, of k x₀ ⟶ of k (g'.obj v)),
      EnrichedFunctor.comp _ (boundaryMap R n) g' = g ∧
        (∀ w, κ' ((boundaryMap R n).obj w) ≍ κ w) ∧
          IsNaturalFamily U (R.augmentation.app n) g' κ' := by
  have := nonempty_latching (R := R) hn
  exact exists_extension_of_section U (boundaryMap R n) (R.augmentation.app n) g κ
    (R.reedy_cofibrant n) (exists_section_of_faces U R n _ fun a ↦
      isLiftable_face U g κ a (h₁ a) h₂)

end Frame

end DGFrameFillers

end MathlibExt.DGSource
