/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedAction

/-!
# Adjunction on cochain Hom complexes

The ordinary mate bijection applies independently to each component of a cochain. It respects
the Hom differential and hence induces bijections on the cohomology groups in all degrees.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open CochainComplex CochainComplex.HomComplex

universe u v w

variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D]
    [Preadditive C] [Preadditive D]
    {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (h : F ⊣ G)
    {X X' : CochainComplex C ℤ} {Y Y' : CochainComplex D ℤ}

/- The complex obtained by applying `F` to the terms of `X`. -/
abbrev applied (F : C ⥤ D) [F.Additive] (X : CochainComplex C ℤ) :=
  (F.mapHomologicalComplex (.up ℤ)).obj X

/- The adjunction on cochains of degree `n`. -/
def equiv (X : CochainComplex C ℤ) (Y : CochainComplex D ℤ) (n : ℤ) :
    Cochain (applied F X) Y n ≃+ Cochain X (applied G Y) n where
  toFun a := Cochain.mk fun i j e => h.homEquiv (X.X i) (Y.X j) (a.v i j e)
  invFun a := Cochain.mk fun i j e => (h.homEquiv (X.X i) (Y.X j)).symm (a.v i j e)
  left_inv a := Cochain.ext _ _ fun i j e => by
    rw [Cochain.mk_v, Cochain.mk_v, Equiv.symm_apply_apply]
  right_inv a := Cochain.ext _ _ fun i j e => by
    rw [Cochain.mk_v, Cochain.mk_v, Equiv.apply_symm_apply]
  map_add' a b := Cochain.ext _ _ fun i j e => by
    simp only [Cochain.mk_v, Cochain.add_v, Adjunction.homEquiv_apply, G.map_add,
      Preadditive.comp_add]

/- The components of `equiv h X Y n a` are the adjuncts of those of `a`. -/
theorem equiv_v {n : ℤ} (a : Cochain (applied F X) Y n) (i j : ℤ) (e : i + n = j) :
    (equiv h X Y n a).v i j e = h.homEquiv (X.X i) (Y.X j) (a.v i j e) :=
  Cochain.mk_v (F := X) (G := applied G Y) (n := n)
    (fun p q hpq => h.homEquiv (X.X p) (Y.X q) (a.v p q hpq)) i j e

omit [F.Additive] in
private theorem hom_sum {P : C} {Q : D} (a b : F.obj P ⟶ Q) (s : ℤˣ) :
    h.homEquiv _ _ (a + s • b) = h.homEquiv _ _ a + s • h.homEquiv _ _ b := by
  rcases Int.units_eq_one_or s with hs | hs <;>
    simp only [hs, Units.neg_smul, one_smul, Adjunction.homEquiv_apply, G.map_add, G.map_neg,
      Preadditive.comp_add, Preadditive.comp_neg]

/- The adjunction on cochains commutes with the differential. -/
theorem equiv_d {n : ℤ} (a : Cochain (applied F X) Y n) :
    δ n (n + 1) (equiv h X Y n a) = equiv h X Y (n + 1) (δ n (n + 1) a) := by
  refine Cochain.ext _ _ fun p q e => ?_
  rw [δ_v n (n + 1) rfl _ p q e (q - 1) (p + 1) rfl rfl, equiv_v, equiv_v, equiv_v,
    δ_v n (n + 1) rfl _ p q e (q - 1) (p + 1) rfl rfl, hom_sum,
    h.homEquiv_naturality_right]
  change _ + _ = _ + _ • h.homEquiv _ _ (F.map (X.d p (p + 1)) ≫ _)
  rw [h.homEquiv_naturality_left]
  rfl

/- The adjunction on cochains is natural in the first variable. -/
theorem equiv_pre {n p m : ℤ} (a : Cochain X X' n) (b : Cochain (applied F X') Y p)
    (e : n + p = m) :
    equiv h X Y m ((a.map F).comp b e) = a.comp (equiv h X' Y p b) e := by
  refine Cochain.ext _ _ fun i j hij => ?_
  rw [equiv_v, Cochain.comp_v _ _ e i (i + n) j rfl (by omega), Cochain.map_v,
    h.homEquiv_naturality_left, Cochain.comp_v _ _ e i (i + n) j rfl (by omega), equiv_v]

/- The adjunction on cochains is natural in the second variable. -/
theorem equiv_post {n p m : ℤ} (a : Cochain (applied F X) Y n) (b : Cochain Y Y' p)
    (e : n + p = m) :
    equiv h X Y' m (a.comp b e) = (equiv h X Y n a).comp (b.map G) e := by
  refine Cochain.ext _ _ fun i j hij => ?_
  rw [equiv_v, Cochain.comp_v _ _ e i (i + n) j rfl (by omega), h.homEquiv_naturality_right,
    Cochain.comp_v _ _ e i (i + n) j rfl (by omega), equiv_v, Cochain.map_v]

variable (k : Type u) [CommRing k] [Linear k C] [Linear k D]

/- The adjunction on the Hom complexes, as an additive map. -/
def mate (X : CochainComplex C ℤ) (Y : CochainComplex D ℤ) (n : ℤ) :
    DGHom k n (applied F X) Y →+ DGHom k n X (applied G Y) := (equiv h X Y n).toAddMonoidHom

/- The adjunction on Hom complexes commutes with the differential. -/
theorem mate_d (n : ℤ) (a : DGHom k n (applied F X) Y) :
    dgDifferential k n (mate h k X Y n a) = mate h k X Y (n + 1) (dgDifferential k n a) := by
  rw [dgDifferential_linearHomComplex, dgDifferential_linearHomComplex]
  exact equiv_d h a

/- The map on cohomology classes induced by `mate h k`. -/
def onClasses (X : CochainComplex C ℤ) (Y : CochainComplex D ℤ) (n : ℤ) :
    DGExt k n (applied F X) Y →+ DGExt k n X (applied G Y) :=
  Weighted.classes (mate h k X Y) (mate_d h k) n

/- The adjunction is bijective on cohomology classes. -/
theorem onClasses_bijective (n : ℤ) : Function.Bijective (onClasses h k X Y n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := x.exists_rep
    obtain ⟨b, hb⟩ := (DGExt.mk_eq_zero_iff_exists rfl (f := mate h k X Y (m + 1) a)
      (hf := Weighted.closed_map _ _ _ ha (mate_d h k))).1 hx
    obtain ⟨w, rfl⟩ := (equiv h X Y m).surjective b
    refine (DGExt.mk_eq_zero_iff_exists rfl).2 ⟨w, (equiv h X Y (m + 1)).injective ?_⟩
    exact (mate_d h k m w).symm.trans hb
  · intro x
    obtain ⟨a, ha, rfl⟩ := x.exists_rep
    obtain ⟨w, hw⟩ := (equiv h X Y (m + 1)).surjective a
    have h0 : dgDifferential k (X := applied F X) (Y := Y) (m + 1) w = 0 := by
      apply (equiv h X Y (m + 1 + 1)).injective
      rw [map_zero]
      refine (mate_d h k (m + 1) w).symm.trans ?_
      exact (congrArg (dgDifferential k (X := X) (Y := applied G Y) (m + 1)) hw).trans ha
    refine ⟨DGExt.mk w h0, DGExt.mk_eq_mk_iff.2 ?_⟩
    change mate h k X Y (m + 1) w - a ∈ boundaries k _ X (applied G Y)
    rw [show mate h k X Y (m + 1) w = a from hw, sub_self]
    exact zero_mem _

section Normalized

variable (R : EnrichedFunctor (CochainComplex (ModuleCat.{u} k) ℤ)
    (CochainComplex C ℤ) (CochainComplex D ℤ))
    (obj : ∀ X, R.obj X = applied F X)

/- Transport of morphisms along an equality of sources. -/
def adjust {U V : CochainComplex D ℤ} (e : U = V) (Y : CochainComplex D ℤ) (n : ℤ) :
    DGHom k n U Y →+ DGHom k n V Y := by subst V; exact AddMonoidHom.id _

private theorem adjust_pre {U V : CochainComplex D ℤ} (e : U = applied F X)
    (e' : V = applied F X') {n : ℤ} (a : DGHom k n X X') (b : DGHom k n U V)
    (hb : HEq b ((a : Cochain X X' n).map F)) (c : DGHom k 0 V Y) :
    adjust k e Y n (dgComp k b c (add_zero n)) = dgComp k (X := applied F X)
      (Y := applied F X') (Z := Y) (p := n) (q := 0) ((a : Cochain X X' n).map F)
      (adjust k e' Y 0 c) (add_zero n) := by
  subst U V
  rw [eq_of_heq hb]
  rfl

/- The adjunction on the Hom complexes, for a functor `R` that agrees with `F` on objects. -/
def normalizedMate (X : CochainComplex C ℤ) (Y : CochainComplex D ℤ) (n : ℤ) :
    DGHom k n (R.obj X) Y →+ DGHom k n X (applied G Y) :=
  (mate h k X Y n).comp (adjust k (obj X) Y n)

private theorem normalizedMate_bijective (X : CochainComplex C ℤ) (Y : CochainComplex D ℤ) (n : ℤ) :
    Function.Bijective (normalizedMate h k R obj X Y n) := by
  have he {U V : CochainComplex D ℤ} (e : U = V) : Function.Bijective (adjust k e Y n) := by
    subst V; exact Function.bijective_id
  exact (equiv h X Y n).bijective.comp (he (obj X))

/- The normalized adjunction commutes with the differential. -/
theorem normalizedMate_d (n : ℤ) (a : DGHom k n (R.obj X) Y) :
    dgDifferential k n (normalizedMate h k R obj X Y n a) =
      normalizedMate h k R obj X Y (n + 1) (dgDifferential k n a) := by
  have he {U V : CochainComplex D ℤ} (e : U = V) (x : DGHom k n U Y) :
      dgDifferential k n (adjust k e Y n x) = adjust k e Y (n + 1) (dgDifferential k n x) := by
    subst V; rfl
  simp only [normalizedMate, AddMonoidHom.comp_apply, mate_d, he]

/- The normalized adjunction turns precomposition with `R.dgMap n a` into that with `a`. -/
theorem normalizedMate_formula {n : ℤ} (a : DGHom k n X X')
    (ha : HEq (R.dgMap n a) ((a : Cochain X X' n).map F))
    (c : DGHom k 0 (R.obj X') Y) (b : DGHom k 0 Y Y) :
    normalizedMate h k R obj X Y n
      (dgComp k (dgComp k (R.dgMap n a) c (add_zero n)) b (add_zero n)) =
      dgComp k (X := X) (Y := X') (Z := applied G Y) (p := n) (q := 0) a
        (normalizedMate h k R obj X' Y 0 (dgComp k c b (add_zero 0))) (add_zero n) := by
  rw [dgComp_assoc k (R.dgMap n a) c b (add_zero n) (add_zero 0) (by omega)]
  simp only [normalizedMate, AddMonoidHom.comp_apply]
  rw [adjust_pre k (obj X) (obj X') a _ ha, dgComp_linearHomComplex, dgComp_linearHomComplex k a,
    mul_zero, Int.negOnePow_zero, one_smul, one_smul]
  exact equiv_pre h (a : Cochain X X' n) (adjust k (obj X') Y 0 (dgComp k c b (add_zero 0))) _

/- The normalized adjunction commutes with scalars in degree `0`. -/
theorem normalizedMate_smul (hom : ∀ a : DGHom k 0 X X,
    HEq (R.dgMap 0 a) ((a : Cochain X X 0).map F)) (r : k) (c : DGHom k 0 (R.obj X) Y) :
    normalizedMate h k R obj X Y 0 (r • c) = r • normalizedMate h k R obj X Y 0 c := by
  have e := normalizedMate_formula h k R obj (r • dgId k X) (hom _) c (dgId k Y)
  rw [map_smul, R.dgMap_dgId, smul_dgComp, dgId_dgComp, dgComp_dgId, dgComp_dgId,
    smul_dgComp, dgId_dgComp] at e
  exact e

/- If the adjuncts of the `a z` sum to that of `c` in cohomology, the `a z` sum to `c` there. -/
theorem normalizedMate_span {n : ℤ} {l : ℕ} (a : Fin l → DGHom k n (R.obj X) Y)
    (c : DGHom k n (R.obj X) Y) (hc : dgDifferential k n c = 0)
    (he : ∃ h', DGExt.mk (∑ z, normalizedMate h k R obj X Y n (a z)) h' =
      DGExt.mk (normalizedMate h k R obj X Y n c) (by rw [normalizedMate_d, hc, map_zero])) :
    ∃ h', DGExt.mk (∑ z, a z) h' = DGExt.mk c hc := by
  rw [← map_sum] at he
  obtain ⟨hd, he⟩ := he
  have hs : dgDifferential k n (∑ z, a z) = 0 := by
    apply (normalizedMate_bijective h k R obj X Y (n + 1)).1
    rw [← normalizedMate_d, hd, map_zero]
  refine ⟨hs, DGExt.mk_eq_mk_iff.2 ?_⟩
  rw [DGExt.mk_eq_mk_iff, ← map_sub] at he
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨v, hv⟩ := mem_boundaries_succ.1 he
  obtain ⟨w, rfl⟩ := (normalizedMate_bijective h k R obj X Y m).2 v
  exact mem_boundaries_succ.2 ⟨w, (normalizedMate_bijective h k R obj X Y _).1
    ((normalizedMate_d h k R obj m w).symm.trans hv)⟩

end Normalized

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCochainAdjunction
