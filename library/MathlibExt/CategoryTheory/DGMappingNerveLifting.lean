/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGFrameGluing
public import MathlibExt.CategoryTheory.DGMappingNerve

/-!
# The classifying map of a mapping space is a trivial Kan fibration

Let `R` be a frame of the unit DG category and let `D` be a large DG category with a property `P`
of objects. If the endomorphisms of the objects satisfying `P` have no cohomology in negative
degrees, then the classifying map `DGMappingNerve.toNerve` has the right lifting property against
the boundary inclusions of all simplices (`DGMappingNerve.toNerve_hasLiftingProperty`).

A lifting problem consists of a compatible family of DG functors on the proper faces and a functor
`σ` to the groupoid of homotopy equivalences. The functor `σ` provides homotopy classes from the
value at the zeroth vertex to all the values of the family, and the family extends by
`DGFrameFillers.exists_extension_of_faces`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex Opposite
open scoped Simplicial

namespace MathlibExt.DGSource.DGMappingNerve

open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGFibrations
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open DGHomotopyCategory

universe u

variable {k : Type u} [CommRing k]

/-! ### Exactness only depends on the homotopy class -/

/-- Exactness of a Hom complex is invariant under homotopy equivalences of the target. -/
theorem exactAt_of_iso {D : Type*} [DGCategory k D] {x y z : D} (e : of k y ≅ of k z) {m : ℤ}
    (h : (dgHomComplex k x y).ExactAt m) : (dgHomComplex k x z).ExactAt m := by
  obtain ⟨u, hu, -⟩ := exists_isHomotopyEquiv e
  have := hu.quasiIso_eHomWhiskerLeft x
  exact (exactAt_iff_of_quasiIsoAt (eHomWhiskerLeft (Cochains k)
    (ForgetEnrichment.of (Cochains k) x) (dgClosedHomOf k u hu.1)) m).1 h

variable {T : DGCat k} (U : DGUnitStructure k T) {R : DGFrame k T} {r : R.diagram.obj ⦋0⦌}
  {D : Type (u + 1)} [DGCategory k D] {P : D → Prop}

/-! ### The homotopy classes of a lifting problem -/

section ClassAt

variable {m n : SimplexCategory} (σ : Fin (n.len + 1) ⥤ EquivGroupoid k D P) (a : m ⟶ n)
  (x : EnrichedFunctor (Cochains k) (R.diagram.obj m) D)
  {hx : ∀ i, P (x.obj (vertex R r m i))}
  (hσ : simplexFunctor U x hx = a.toOrderHom.monotone.functor ⋙ σ)

include hσ in
/-- For a compatible simplex and face, corresponding vertices agree in the homotopy category. -/
theorem of_obj_eq (i : Fin (m.len + 1)) :
    of k (σ.obj (a.toOrderHom i)).obj = of k (x.obj (vertex R r m i)) :=
  congrArg (fun z ↦ of k z.obj) (CategoryTheory.Functor.congr_obj hσ i).symm

/-- The class from the zeroth value of `σ` to the values of `x`, through the `i`-th vertex. -/
def classAt (i : Fin (m.len + 1)) (w : R.diagram.obj m) :
    of k (σ.obj 0).obj ⟶ of k (x.obj w) :=
  (σ.map (homOfLE (Fin.zero_le (a.toOrderHom i)))).down.hom ≫
    eqToHom (of_obj_eq U σ a x hσ i) ≫
      (U.valueIso (R.augmentation.app m) (R.augmentation_weak m) x (vertex R r m i) w).hom

private instance isIso_classAt (i : Fin (m.len + 1)) (w : R.diagram.obj m) :
    IsIso (classAt U σ a x hσ i w) := by
  unfold classAt
  infer_instance

include hσ in
private theorem valueIso_vertex {i j : Fin (m.len + 1)} (hij : i ≤ j) :
    (U.valueIso (R.augmentation.app m) (R.augmentation_weak m) x (vertex R r m i)
        (vertex R r m j)).hom =
      eqToHom (of_obj_eq U σ a x hσ i).symm ≫
        (σ.map (homOfLE (a.toOrderHom.monotone hij))).down.hom ≫
          eqToHom (of_obj_eq U σ a x hσ j) := by
  have h := congrArg (fun f ↦ f.down.hom) (CategoryTheory.Functor.congr_hom hσ (homOfLE hij))
  refine h.trans ?_
  rw [EquivGroupoid.comp_down_hom, EquivGroupoid.comp_down_hom, EquivGroupoid.eqToHom_down_hom,
    EquivGroupoid.eqToHom_down_hom]
  rfl

private theorem classAt_eq_of_le {i j : Fin (m.len + 1)} (hij : i ≤ j) (w : R.diagram.obj m) :
    classAt U σ a x hσ i w = classAt U σ a x hσ j w := by
  have h : σ.map (homOfLE (Fin.zero_le (a.toOrderHom j))) =
      σ.map (homOfLE (Fin.zero_le (a.toOrderHom i))) ≫
        σ.map (homOfLE (a.toOrderHom.monotone hij)) := by
    rw [← σ.map_comp]
    rfl
  rw [classAt, classAt, h, EquivGroupoid.comp_down_hom,
    ← U.valueIso_hom_comp _ _ x (vertex R r m i) (vertex R r m j) w,
    valueIso_vertex U σ a x hσ hij]
  simp

private theorem classAt_eq (i j : Fin (m.len + 1)) (w : R.diagram.obj m) :
    classAt U σ a x hσ i w = classAt U σ a x hσ j w := by
  rcases le_total i j with h | h
  · exact classAt_eq_of_le U σ a x hσ h w
  · exact (classAt_eq_of_le U σ a x hσ h w).symm

private theorem classAt_isNaturalFamily (i : Fin (m.len + 1)) :
    DGFrameFillers.IsNaturalFamily U (R.augmentation.app m) x (classAt U σ a x hσ i) := by
  intro w w' b hb
  have h := U.valueIso_isNaturalFamily (R.augmentation.app m) (R.augmentation_weak m) x
    (vertex R r m i) b hb
  rw [classAt, classAt, Category.assoc, Category.assoc, h, Linear.comp_smul, Linear.comp_smul]

/-- The classes of a lifting problem are compatible with faces. -/
theorem classAt_comp {m' : SimplexCategory} (c : m ⟶ m') (a' : m' ⟶ n)
    (x' : EnrichedFunctor (Cochains k) (R.diagram.obj m') D)
    {hx' : ∀ i, P (x'.obj (vertex R r m' i))}
    (hσ' : simplexFunctor U x' hx' = a'.toOrderHom.monotone.functor ⋙ σ) (ha : c ≫ a' = a)
    (h : EnrichedFunctor.comp (Cochains k) (R.diagram.map c) x' = x) (w : R.diagram.obj m) :
    classAt U σ a' x' hσ' 0 ((R.diagram.map c).obj w) ≍ classAt U σ a x hσ 0 w := by
  subst ha h
  refine heq_of_eq ?_
  rw [classAt_eq U σ a' x' hσ' 0 (c.toOrderHom 0)]
  unfold classAt
  rw [valueIso_map, U.valueIso_hom_eqToHom _ _ x' (map_vertex R r c 0),
    ← Category.assoc (eqToHom _), eqToHom_trans]

/-- The class at a vertex. -/
theorem classAt_vertex (i : Fin (m.len + 1)) :
    classAt U σ a x hσ i (vertex R r m i) =
      (σ.map (homOfLE (Fin.zero_le (a.toOrderHom i)))).down.hom ≫
        eqToHom (of_obj_eq U σ a x hσ i) := by
  rw [classAt, U.valueIso_self, Iso.refl_hom, Category.comp_id]

end ClassAt

/-! ### Solution of the lifting problem -/

section Lifting

variable {n : SimplexCategory} (x : ∀ a : LatchingIndex n, (space R r D P).obj (op a.obj.left))
  (hx : ∀ {a a' : LatchingIndex n} (f : a ⟶ a'),
    (space R r D P).map f.hom.left.op (x a') = x a)
  (σ : Fin (n.len + 1) ⥤ EquivGroupoid k D P)
  (hσ : ∀ a, (toNerve U R r D P).app _ (x a) = a.obj.hom.toOrderHom.monotone.functor ⋙ σ)

/-- The family of DG functors with homotopy classes given by a lifting problem. -/
def faceFamily : DGFrameFillers.FaceFamily R n (σ.obj 0).obj where
  functor a := (x a).val
  cls a w := classAt U σ a.obj.hom (x a).val (hσ a) 0 w
  functor_comp f := congrArg Subtype.val (hx f)
  cls_comp {a a'} f w := classAt_comp U σ a.obj.hom (x a).val (hσ a) f.hom.left a'.obj.hom
    (x a').val (hσ a') (Over.w f.hom) (congrArg Subtype.val (hx f)) w

/-- A proper vertex of a simplex. -/
def vertexIndex (hn : 0 < n.len) (i : Fin (n.len + 1)) : LatchingIndex n :=
  ⟨Over.mk (SimplexCategory.const ⦋0⦌ n i), hn, fun (i j : Fin 1) _ ↦ Subsingleton.elim i j⟩

variable [Subsingleton T] [Nonempty T]

include hx hσ in
/-- **Fillers.** Suppose `n ≥ 1` and the endomorphism complex of every object satisfying `P` has
zero cohomology in negative degrees. A compatible family of simplices on the proper faces of the
`n`-simplex extends to a simplex classified by `σ` if the restriction of `σ` to each face is its
classifying functor. -/
theorem exists_simplex (hn : 0 < n.len)
    (hP : ∀ d : D, P d → ∀ m : ℤ, m < 0 → (dgHomComplex k d d).ExactAt m) :
    ∃ y : (space R r D P).obj (op n),
      (∀ a : LatchingIndex n, (space R r D P).map a.obj.hom.op y = x a) ∧
        (toNerve U R r D P).app _ y = σ := by
  obtain ⟨y, κ, hy, hκ, hκ'⟩ := DGFrameFillers.exists_extension_of_faces U hn
    (faceFamily U x hx σ hσ) (fun a w ↦ isIso_classAt U σ a.obj.hom (x a).val (hσ a) 0 w)
    (fun a ↦ classAt_isNaturalFamily U σ a.obj.hom (x a).val (hσ a) 0)
    (fun a w m hm ↦ exactAt_of_iso
      (@asIso _ _ _ _ _ (isIso_classAt U σ a.obj.hom (x a).val (hσ a) 0 w))
      (hP _ (σ.obj 0).property m hm))
  have hobj (i : Fin (n.len + 1)) : (σ.obj i).obj = y.obj (vertex R r n i) := by
    let a := vertexIndex hn i
    have h₁ : (σ.obj i).obj = (x a).val.obj (vertex R r ⦋0⦌ 0) :=
      congrArg EquivGroupoid.obj (CategoryTheory.Functor.congr_obj (hσ a) 0).symm
    have h₂ : (x a).val.obj (vertex R r ⦋0⦌ 0) =
        y.obj ((R.diagram.map a.obj.hom).obj (vertex R r ⦋0⦌ 0)) :=
      congrArg (fun F ↦ EnrichedFunctor.obj F (vertex R r ⦋0⦌ 0)) (hy a).symm
    exact h₁.trans (h₂.trans (congrArg y.obj (map_vertex R r a.obj.hom 0)))
  have hκv (i : Fin (n.len + 1)) : κ (vertex R r n i) =
      (σ.map (homOfLE (Fin.zero_le i))).down.hom ≫ eqToHom (congrArg (of k) (hobj i)) := by
    let a := vertexIndex hn i
    have h₁ : κ (vertex R r n i) ≍ κ ((R.diagram.map a.obj.hom).obj (vertex R r ⦋0⦌ 0)) :=
      congr_arg_heq κ (map_vertex R r a.obj.hom 0).symm
    have h₂ := (hκ a (vertex R r ⦋0⦌ 0)).trans (heq_of_eq
      (classAt_vertex U σ a.obj.hom (x a).val (hσ a) 0))
    exact eq_of_heq ((h₁.trans h₂).trans ((comp_eqToHom_heq _ _).trans
      (comp_eqToHom_heq _ _).symm))
  refine ⟨⟨y, (SSet.mem_fullEnhancedSubcategory_obj_iff _ _).2 fun v ↦ ?_⟩,
    fun a ↦ Subtype.ext (hy a), CategoryTheory.Functor.ext
      (fun i ↦ EquivGroupoid.ext (hobj i).symm) fun i j f ↦ EquivGroupoid.hom_ext ?_⟩
  · rw [SimplexCategory.eq_const_of_zero v]
    have h := (σ.obj (v 0)).property
    rw [hobj] at h
    exact h
  · rw [EquivGroupoid.comp_down_hom, EquivGroupoid.comp_down_hom, EquivGroupoid.eqToHom_down_hom,
      EquivGroupoid.eqToHom_down_hom]
    have h := hκ'.comp_valueIso U (R.augmentation_weak n) (vertex R r n i) (vertex R r n j)
    have hs : σ.map (homOfLE (Fin.zero_le j)) = σ.map (homOfLE (Fin.zero_le i)) ≫ σ.map f := by
      rw [← σ.map_comp]
      rfl
    rw [hκv i, hκv j, hs, EquivGroupoid.comp_down_hom, Category.assoc, Category.assoc,
      cancel_epi] at h
    refine Eq.trans ?_ (congrArg (eqToHom (congrArg (of k) (hobj i)).symm ≫ ·) h)
    rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rfl

end Lifting

/-! ### The lifting property -/

section Boundary

variable {n : ℕ}

/-- The simplex of the boundary given by a proper face. -/
def faceSimplex (a : LatchingIndex ⦋n⦌) : (∂Δ[n] : SSet.{u + 1}).obj (op a.obj.left) :=
  ⟨SSet.stdSimplex.objEquiv.symm a.obj.hom, fun h ↦ by
    have h' := Fintype.card_le_of_surjective _ h
    simp only [Fintype.card_fin] at h'
    exact absurd a.property.1 (by change ¬ _ < n; omega)⟩

private theorem map_faceSimplex {a a' : LatchingIndex ⦋n⦌} (f : a ⟶ a') :
    (∂Δ[n] : SSet.{u + 1}).map f.hom.left.op (faceSimplex a') = faceSimplex a :=
  Subtype.ext ((SSet.stdSimplex.map_objEquiv_symm _ _).trans
    (congrArg SSet.stdSimplex.objEquiv.symm (Over.w f.hom)))

variable [Subsingleton T] [Nonempty T]

/-- **The classifying map is a trivial Kan fibration.** If the endomorphisms of the objects
satisfying `P` have no cohomology in negative degrees, then the classifying map of the mapping space
has the right lifting property against the boundary inclusions. -/
theorem toNerve_hasLiftingProperty
    (hP : ∀ d : D, P d → ∀ m : ℤ, m < 0 → (dgHomComplex k d d).ExactAt m) (n : ℕ) :
    HasLiftingProperty (SSet.boundary.{u + 1} n).ι (toNerve U R r D P) where
  sq_hasLift {φ σ} sq := by
    have h₁ {a a' : LatchingIndex ⦋n⦌} (f : a ⟶ a') : (space R r D P).map f.hom.left.op
        (φ.app _ (faceSimplex a')) = φ.app _ (faceSimplex a) := by
      rw [← map_faceSimplex f]
      exact (NatTrans.naturality_apply φ _ _).symm
    have h₂ (a : LatchingIndex ⦋n⦌) : (toNerve U R r D P).app _ (φ.app _ (faceSimplex a)) =
        a.obj.hom.toOrderHom.monotone.functor ⋙ SSet.yonedaEquiv σ := by
      refine (congrArg (fun f ↦ f.app (op a.obj.left) (faceSimplex a)) sq.w).trans ?_
      have h := SSet.yonedaEquiv_symm_app_objEquiv_symm (m := op a.obj.left)
        (SSet.yonedaEquiv σ) a.obj.hom
      rw [Equiv.symm_apply_apply] at h
      exact h
    obtain _ | n := n
    · obtain ⟨d, hd⟩ : ∃ d, d = CategoryTheory.Functor.obj (SSet.yonedaEquiv σ) (0 : Fin 1) :=
        ⟨_, rfl⟩
      let y : (space R r D P).obj (op ⦋0⦌) :=
        ⟨EnrichedFunctor.comp (Cochains k) (R.augmentation.app ⦋0⦌) (U.point d.obj),
          (SSet.mem_fullEnhancedSubcategory_obj_zero_iff _ _).2 d.property⟩
      refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm y, SSet.boundary.hom_ext₀, ?_⟩
      rw [SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_eq]
      refine CategoryTheory.Functor.ext (fun i ↦ ?_) fun i j f ↦ ?_
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact EquivGroupoid.ext (congrArg EquivGroupoid.obj hd)
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
          eqToHom_trans, eqToHom_refl]
    · obtain ⟨y, hy, hy'⟩ := exists_simplex U (n := ⦋n + 1⦌) (fun a ↦ φ.app _ (faceSimplex a))
        h₁ (SSet.yonedaEquiv σ) h₂ (Nat.succ_pos n) hP
      refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm y, SSet.boundary.hom_ext fun i ↦ ?_, ?_⟩
      · let a : LatchingIndex ⦋n + 1⦌ := ⟨Over.mk (SimplexCategory.δ i), Nat.lt_succ_self n,
          (SimplexCategory.mono_iff_injective (f := SimplexCategory.δ i)).1 inferInstance⟩
        apply SSet.yonedaEquiv.injective
        exact hy a
      · rw [SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_eq]
        exact hy'

end Boundary

end MathlibExt.DGSource.DGMappingNerve
