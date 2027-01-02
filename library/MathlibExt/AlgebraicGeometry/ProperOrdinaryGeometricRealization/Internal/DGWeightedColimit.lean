/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedPresentation

/-!
# Constructing weighted colimits of cochain diagrams

Take a direct sum of shifted disks, one for each homogeneous generator of the weight, and impose
additivity, compatibility with differentials, and the balancing relations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex

universe v u w t

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {C : Type u} [DGCategory k C] {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q C}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → C} {D : Tests H Y r T} {M : RightModule k W}

/- The differentials of related morphisms are related. -/
theorem Tests.Related.d {i j : I} {q : ℤ} {a : DGHom k q (rep (r i)) (rep (r j))}
    {b : DGHom k q (T i) (T j)} (h : D.Related a b) :
    D.Related (dgDifferential k q a) (dgDifferential k q b) := by
  intro g p m e f
  obtain rfl : m = q + p + 1 := by omega
  have hh := congrArg (dgDifferential k (q + p)) (h g p (q + p) rfl f)
  rw [D.d_ev, dgDifferential_dgComp, dgDifferential_dgComp, D.d_ev, map_add,
    map_zsmul_unit, h g _ _ _ (dgDifferential k p f)] at hh
  exact add_right_cancel hh

/- The elements of degree `p` of `M` at `r i`. -/
abbrev Weight (r : I → W) (M : RightModule k W) (i : I) (p : ℤ) :=
  DGHom k p (rep (r i)) M

/- The generators: the elements of `M` at the objects `r i`. -/
abbrev Gen (r : I → W) (M : RightModule k W) := Σ i : I, Σ p : ℤ, Weight r M i p

/- The relations: additivity, and compatibility with the differential and with the action. -/
inductive Rel (D : Tests H Y r T) (M : RightModule k W) where
  | add (i : I) (p : ℤ) (a b : Weight r M i p)
  | diff (i : I) (p : ℤ) (a : Weight r M i p)
  | act (i j : I) (q p : ℤ) (a : DGHom k q (rep (r i)) (rep (r j))) (b : DGHom k q (T i) (T j))
      (h : D.Related a b) (x : Weight r M j p)

/- The object `T i` at which a relation lives. -/
abbrev Rel.obj : Rel D M → C
  | .add i .. | .diff i .. | .act i .. => T i

/- The degree of a relation. -/
abbrev Rel.deg : Rel D M → ℤ
  | .add _ p .. => p
  | .diff _ p .. => p + 1
  | .act _ _ q p .. => q + p

variable {V Z : C} (F : Free (k := k) (fun a : Gen r M => T a.1) (fun a => a.2.1) V)

/- The basis element given by `x`. -/
abbrev genLeg (i : I) (p : ℤ) (x : Weight r M i p) : DGHom k p (T i) V := F.e ⟨i,p,x⟩

/- The element of the free object that a relation sets to zero. -/
def relation : (s : Rel D M) → DGHom k s.deg s.obj V
  | .add i p a b => genLeg F i p (a + b) - (genLeg F i p a + genLeg F i p b)
  | .diff i p a => dgDifferential k p (genLeg F i p a) - genLeg F i (p + 1) (dgDifferential k p a)
  | .act i j q p a b _ x => genLeg F i (q + p) (dgComp k a x rfl) -
      dgComp k b (genLeg F j p x) rfl

variable (P : QuotientBy (I := Rel D M) (X := Rel.obj) (p := Rel.deg) (relation F) Z)

private theorem sub_comp {X Y Z : C} {p n m : ℤ} (a b : DGHom k p X Y) (g : DGHom k n Y Z)
    (h : p + n = m) : dgComp k (a - b) g h = dgComp k a g h - dgComp k b g h := by
  rw [sub_eq_add_neg, add_dgComp, neg_dgComp, sub_eq_add_neg]

private theorem balanced_zsmul {n : ℤ} {b : Family r T M Z n} (hb : Balanced D M Z b)
    (i : I) (p m : ℤ) (h : p + n = m) (u : ℤˣ) (a : Weight r M i p) :
    b i p m h (u • a) = u • b i p m h a :=
  map_zsmul_unit (AddMonoidHom.mk' (b i p m h) (hb.add i p m h)) u a

private theorem rel_vanish {n : ℤ} (b : Family r T M Z n) (hb : Balanced D M Z b)
    (f : DGHom k n V Z)
    (h : ∀ i p m (e : p + n = m) a, dgComp k (genLeg F i p a) f e = b i p m e a)
    (h' : ∀ i p m (e : p + 1 + n = m) a,
      dgComp k (dgDifferential k p (genLeg F i p a)) f e = b i (p + 1) m e (dgDifferential k p a))
    (s : Rel D M) : dgComp k (relation F s) f rfl = 0 ∧
      dgComp k (dgDifferential k s.deg (relation F s)) f rfl = 0 := by
  cases s with
  | add i p a a' =>
    simp only [relation, Rel.deg, Rel.obj, map_sub, map_add, sub_comp, add_dgComp, h, h', hb.add,
      sub_self, true_and]
  | diff i p a =>
    have h0 (l m : ℤ) (e : l + n = m) : b i l m e 0 = 0 :=
      (AddMonoidHom.mk' (b i l m e) (hb.add i l m e)).map_zero
    simp only [relation, Rel.deg, Rel.obj, map_sub, sub_comp, dgDifferential_dgDifferential,
      zero_dgComp, h, h', h0, sub_self, true_and]
  | act i j q p a v ha x =>
    constructor
    · simp only [Rel.deg, Rel.obj, relation, sub_comp, h, sub_eq_zero]
      rw [dgComp_assoc k v _ f rfl rfl rfl, h, hb.rel ha p (q + p) (p + n) _ x rfl rfl rfl]
    · simp only [Rel.deg, Rel.obj, relation, map_sub, sub_comp, sub_eq_zero]
      rw [h', dgDifferential_dgComp, dgDifferential_dgComp, hb.add, balanced_zsmul hb,
        add_dgComp, units_smul_dgComp,
        dgComp_assoc k (dgDifferential k q v) _ f _ rfl (by omega),
        dgComp_assoc k v _ f _ rfl (by omega), h, h',
        hb.rel ha.d p _ (p + n) _ x _ rfl _,
        hb.rel ha (p + 1) _ (p + 1 + n) _ _ _ rfl _]

include P in
private theorem weighted_of_quotient : Nonempty (Weighted D M Z) := by
  let leg (i : I) (p : ℤ) (x : Weight r M i p) := dgComp k (genLeg F i p x) P.π (add_zero _)
  have hdiff (i : I) (p : ℤ) (x : Weight r M i p) :
      dgComp k (dgDifferential k p (genLeg F i p x)) P.π (add_zero _) =
        leg i (p + 1) (dgDifferential k p x) := by
    have h := P.zero (.diff i p x)
    simp only [relation, Rel.obj, Rel.deg, sub_comp, sub_eq_zero] at h
    exact h
  refine ⟨⟨leg, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i p a
    unfold leg
    rw [dgDifferential_dgComp, P.closed, dgComp_zero, smul_zero, add_zero]
    exact hdiff i p a
  · intro i p a b
    have h := P.zero (.add i p a b)
    simp only [relation, Rel.obj, Rel.deg, sub_comp, sub_eq_zero, add_dgComp] at h
    exact h
  · intro i j q u v hu p m e x
    subst m
    have h := P.zero (.act i j q p u v hu x)
    simp only [relation, Rel.obj, Rel.deg, sub_comp, sub_eq_zero] at h
    rw [dgComp_assoc k v _ P.π rfl (add_zero _) (by omega)] at h
    exact h
  · intro g n b hb
    obtain ⟨f, hf, hf'⟩ := F.desc (Z := g) (n := n)
      (fun s => b s.1 s.2.1 _ rfl s.2.2)
      (fun s => b s.1 (s.2.1 + 1) _ rfl (dgDifferential k s.2.1 s.2.2))
    have h (i : I) (p m : ℤ) (e : p + n = m) (a : Weight r M i p) :
        dgComp k (genLeg F i p a) f e = b i p m e a := by
      subst m
      exact hf ⟨i,p,a⟩
    have h' (i : I) (p m : ℤ) (e : p + 1 + n = m) (a : Weight r M i p) :
        dgComp k (dgDifferential k p (genLeg F i p a)) f e = b i (p + 1) m e
          (dgDifferential k p a) := by
      subst m
      exact hf' ⟨i,p,a⟩
    have hv := rel_vanish F b hb f h h'
    obtain ⟨t, ht⟩ := P.desc f (fun s => (hv s).1) (fun s => (hv s).2)
    refine ⟨t, fun i p m e x => ?_⟩
    unfold leg
    rw [dgComp_assoc k _ _ _ _ (zero_add n) (by omega), ht, h]
  · intro g n f f' h
    apply P.ext
    apply F.ext
    · rintro ⟨i,p,x⟩
      specialize h i p _ rfl x
      unfold leg at h
      rw [dgComp_assoc k _ _ f _ (zero_add n) (by omega),
        dgComp_assoc k _ _ f' _ (zero_add n) (by omega)] at h
      exact h
    · rintro ⟨i,p,x⟩
      change dgComp k (dgDifferential k p (genLeg F i p x)) (dgComp k P.π f (zero_add n)) rfl =
        dgComp k (dgDifferential k p (genLeg F i p x)) (dgComp k P.π f' (zero_add n)) rfl
      rw [← dgComp_assoc k _ P.π f (add_zero _) _ (by omega),
        ← dgComp_assoc k _ P.π f' (add_zero _) _ (by omega), hdiff]
      exact h _ _ _ _ _

section Small

/- If `T j` is a retract of a test object, a morphism has at most one related morphism. -/
theorem Tests.related_unique {j : I}
    (hj : ∃ (g : Q) (e : DGHom k 0 (T j) (H.obj g)) (p : DGHom k 0 (H.obj g) (T j)),
      dgComp k e p (add_zero 0) = dgId k (T j))
    {i : I} {q : ℤ} {a : DGHom k q (rep (r i)) (rep (r j))} {b b' : DGHom k q (T i) (T j)}
    (h : D.Related a b) (h' : D.Related a b') : b = b' := by
  obtain ⟨g, e, p, hep⟩ := hj
  let x := ((D.val j g).inv.f 0).hom e
  have hx : D.ev j g 0 x = e := congrArg (fun f => f.hom e)
    (show (D.val j g).inv.f 0 ≫ (D.val j g).hom.f 0 = 𝟙 _ by
      rw [← HomologicalComplex.comp_f, Iso.inv_hom_id]; rfl)
  have eq := (h g 0 q (add_zero q) x).symm.trans (h' g 0 q (add_zero q) x)
  rw [hx] at eq
  rw [← dgComp_dgId k b, ← dgComp_dgId k b', ← hep,
    ← dgComp_assoc k b e p (add_zero _) _ (by omega),
    ← dgComp_assoc k b' e p (add_zero _) _ (by omega), eq]

private theorem small_rel (D : Tests H Y r T) (M : RightModule k W)
    (gen : ∀ i p, Small.{t} (Weight r M i p))
    (arrows : ∀ i j q, Small.{t} (DGHom k q (rep (r i)) (rep (r j))))
    (split : ∀ j, ∃ (g : Q) (e : DGHom k 0 (T j) (H.obj g)) (p : DGHom k 0 (H.obj g) (T j)),
      dgComp k e p (add_zero 0) = dgId k (T j)) : Small.{t} (Rel D M) := by
  let R := fun i j q => { a : DGHom k q (rep (r i)) (rep (r j)) //
    ∃ b : DGHom k q (T i) (T j), D.Related (i := i) (j := j) a b }
  have hs (i j : I) (q : ℤ) : Small.{t} (R i j q) := by
    let := arrows i j q
    exact small_of_injective (f := fun a : R i j q => a.val) Subtype.val_injective
  let L := (Σ i : I, Σ p : ℤ, Weight r M i p × Weight r M i p) ⊕ Gen r M ⊕
    (Σ i : I, Σ j : I, Σ q : ℤ, Σ p : ℤ, R i j q × Weight r M j p)
  let toRel : L → Rel D M
    | .inl ⟨i,p,a,b⟩ => .add i p a b
    | .inr (.inl ⟨i,p,a⟩) => .diff i p a
    | .inr (.inr ⟨i,j,q,p,a,x⟩) => .act i j q p a.val a.property.choose a.property.choose_spec x
  have hl : Small.{t} L := by unfold L Gen; infer_instance
  apply small_of_surjective (f := toRel)
  rintro (⟨i,p,a,b⟩ | ⟨i,p,a⟩ | ⟨i,j,q,p,a,b,h,x⟩)
  · exact ⟨.inl ⟨i,p,a,b⟩, rfl⟩
  · exact ⟨.inr (.inl ⟨i,p,a⟩), rfl⟩
  · let r' : R i j q := ⟨a,b,h⟩
    refine ⟨.inr (.inr ⟨i,j,q,p,r',x⟩), ?_⟩
    change Rel.act i j q p a r'.property.choose r'.property.choose_spec x = _
    congr 1
    exact Tests.related_unique (split j) r'.property.choose_spec h

end Small

section Complexes

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {H' : EnrichedFunctor (Cochains k) Q (CochainComplex A ℤ)} {T' : I → CochainComplex A ℤ}

private theorem exists_weighted (D' : Tests H' Y r T') (M' : RightModule k W)
    [HasColimitsOfShape (Discrete (Gen r M')) A] [HasColimitsOfShape (Discrete (Rel D' M')) A] :
    ∃ Z, Nonempty (Weighted D' M' Z) := by
  obtain ⟨V, ⟨F⟩⟩ := exists_free k (fun a : Gen r M' => T' a.1) (fun a => a.2.1)
  obtain ⟨Z, ⟨P⟩⟩ := exists_quotient k (I := Rel D' M') (X := Rel.obj) (p := Rel.deg) (relation F)
  exact ⟨Z, weighted_of_quotient F P⟩

omit [Abelian A] in
private theorem discrete_colimits [HasColimitsOfSize.{t, t} A] (J : Type*) [Small.{t} J] :
    HasColimitsOfShape (Discrete J) A :=
  hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{t} J).symm)

/- Weighted colimits exist for small weights, if each `T' j` is a retract of a test object. -/
theorem exists_weighted_of_small [HasColimitsOfSize.{t, t} A]
    (D' : Tests H' Y r T') (M' : RightModule k W)
    (gen : ∀ i p, Small.{t} (Weight r M' i p))
    (arrows : ∀ i j q, Small.{t} (DGHom k q (rep (r i)) (rep (r j))))
    (split : ∀ j, ∃ (g : Q) (e : DGHom k 0 (T' j) (H'.obj g)) (p : DGHom k 0 (H'.obj g) (T' j)),
      dgComp k e p (add_zero 0) = dgId k (T' j)) : ∃ Z, Nonempty (Weighted D' M' Z) := by
  have hs : Small.{t} (Gen r M') := by unfold Gen; infer_instance
  have hr := small_rel D' M' gen arrows split
  have hsg := discrete_colimits (A := A) (Gen r M')
  have hsr := discrete_colimits (A := A) (Rel D' M')
  exact exists_weighted D' M'

end Complexes

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
