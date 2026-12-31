/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGModuleAdjoint
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedDerived

/-!
# Weighted colimits: sums, cells and compactness

Weighted colimits of representable modules and of sums, cellular approximation, and finite support.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Weighted colimits of representable modules

Suppose that a collection `Q` is full on homogeneous arrows and that each test is a graded
retract of an object in that collection. Every arrow between representable weights then acts on
the tests, and the colimit weighted by a representable is the corresponding test.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection

universe v u w t

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {C : Type u} [DGCategory k C] {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q C}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → C} {D : Tests H Y r T}

/- `H` is full, and every `T j` is a retract of an object in its image. -/
structure DenseTests (H : EnrichedFunctor (Cochains k) Q C) (T : I → C) : Prop where
  /- The functor `H` is surjective on morphisms. -/
  full : ∀ g g' : Q, ∀ n : ℤ, Function.Surjective (H.dgMap n (X := g) (Y := g'))
  /- Every `T j` is a retract of some `H.obj g`. -/
  split : ∀ j, ∃ (g : Q) (e : DGHom k 0 (T j) (H.obj g)) (p : DGHom k 0 (H.obj g) (T j)),
    dgComp k e p (add_zero 0) = dgId k (T j)

namespace Tests

variable {i j l : I} {q p m : ℤ}

private theorem related_id (D : Tests H Y r T) (i : I) :
    D.Related (i := i) (j := i) (dgId k (rep (r i))) (dgId k (T i)) := by
  intro g n m h b
  obtain rfl : m = n := by omega
  rw [dgId_dgComp, dgId_dgComp]

/- Sums of related morphisms are related. -/
theorem Related.add {a b : DGHom k q (rep (r i)) (rep (r j))} {a' b' : DGHom k q (T i) (T j)}
    (ha : D.Related a a') (hb : D.Related b b') : D.Related (i := i) (j := j) (a + b)
      (a' + b') := by
  intro g n m h z
  rw [add_dgComp, map_add, ha g n m h z, hb g n m h z, add_dgComp]

/- Composites of related morphisms are related. -/
theorem Related.comp {a : DGHom k q (rep (r i)) (rep (r j))}
    {b : DGHom k p (rep (r j)) (rep (r l))} {a' : DGHom k q (T i) (T j)}
    {b' : DGHom k p (T j) (T l)} (ha : D.Related a a') (hb : D.Related b b') (h : q + p = m) :
    D.Related (i := i) (j := l) (dgComp k a b h) (dgComp k a' b' h) := by
  intro g n s e z
  rw [dgComp_assoc k a b z h rfl (by omega), ha g _ _ _ _, hb g _ _ _ _,
    dgComp_assoc k a' b' _ h rfl (by omega)]

variable (D) (S : DenseTests H T)

include S in
/- Under `DenseTests`, every morphism of represented modules has a related morphism. -/
theorem exists_related (a : DGHom k q (rep (r i)) (rep (r j))) :
    ∃ b : DGHom k q (T i) (T j), D.Related a b := by
  obtain ⟨g, e, p, hp⟩ := S.split j
  have h (x : I) (g : Q) (s : ℤ) : Function.Bijective (D.ev x g s) :=
    (ConcreteCategory.isIso_iff_bijective ((D.val x g).hom.f s)).1 inferInstance
  obtain ⟨w, hw⟩ := (h j g 0).2 e
  refine ⟨dgComp k (D.ev i g q (dgComp k a w (add_zero q))) p (add_zero q), ?_⟩
  intro g' n m hmn x
  obtain ⟨z, hz⟩ := S.full g g' n (dgComp k p (D.ev j g' n x) (zero_add n))
  have hx : dgComp k w (Y.dgMap n z) (zero_add n) = x := by
    apply (h j g' n).1
    rw [show D.ev j g' n (dgComp k w (Y.dgMap n z) (zero_add n)) =
      dgComp k (D.ev j g 0 w) (H.dgMap n z) (zero_add n) from D.post j _ w z,
      hz, hw, ← dgComp_assoc k e p _ (add_zero 0) (zero_add n) (by omega), hp, dgId_dgComp]
  conv_lhs => rw [← hx, ← dgComp_assoc k a w _ (add_zero q) (zero_add n) (by omega)]
  exact (D.post i hmn (dgComp k a w (add_zero q)) z).trans (by
    rw [hz, dgComp_assoc k _ p _ (add_zero _) (zero_add n) (by omega)])

/- The morphism from `T i` to `T j` related to a morphism of represented modules. -/
def action (i j : I) (p : ℤ) (a : DGHom k p (rep (r i)) (rep (r j))) : DGHom k p (T i) (T j) :=
  (D.exists_related S a).choose

/- The morphism `D.action S i j p a` is related to `a`. -/
theorem related_action (i j : I) (p : ℤ) (a : DGHom k p (rep (r i)) (rep (r j))) :
    D.Related a (D.action S i j p a) := (D.exists_related S a).choose_spec

private theorem action_id (j : I) : D.action S j j 0 (dgId k (rep (r j))) = dgId k (T j) :=
  related_unique (S.split j) (D.related_action S j j 0 _) (D.related_id j)

/- `T j` is the weighted colimit for the module represented by `r j`. -/
def repWeighted (j : I) : Weighted D (rep (r j)) (T j) where
  leg i := D.action S i j
  d_leg i p a := related_unique (S.split j) (D.related_action S i j p a).d
    (D.related_action S _ _ _ _)
  add_leg i p a b := related_unique (S.split j) (D.related_action S _ _ _ _)
    ((D.related_action S i j p a).add (D.related_action S i j p b))
  rel_leg h _ _ e b := related_unique (S.split j) (D.related_action S _ _ _ _)
    (h.comp (D.related_action S _ _ _ b) e)
  universal {g n} b hb := by
    refine ⟨b j 0 n (zero_add n) (dgId k (rep (r j))), fun i p m h a => ?_⟩
    have e := hb.rel (D.related_action S i j p a) 0 p n m (dgId k (rep (r j))) (add_zero _)
      (zero_add _) h
    rw [dgComp_dgId] at e
    exact e.symm
  ext {g n f f'} h := by
    have e := h j 0 n (zero_add n) (dgId k (rep (r j)))
    rw [D.action_id, dgId_dgComp, dgId_dgComp] at e
    exact e

end Tests

namespace Weighted

variable {M N P : RightModule k W} {X Z U : C} (K : Weighted D M X) (L : Weighted D N Z)
    (B : Weighted D P U) {n p m : ℤ}

/- The maps `K.leg i n`, as additive maps. -/
abbrev legHom (i : I) (n : ℤ) : DGHom k n (rep (r i)) M →+ DGHom k n (T i) X :=
  AddMonoidHom.mk' (K.leg i n) (K.add_leg i n)

private theorem leg_zsmul (i : I) (n : ℤ) (u : ℤˣ) (a : DGHom k n (rep (r i)) M) :
    K.leg i n (u • a) = u • K.leg i n a := map_zsmul_unit (K.legHom i n) u a

/- The map `K.leg i n` sends zero to zero. -/
theorem leg_zero (i : I) (n : ℤ) : K.leg i n 0 = 0 := (K.legHom i n).map_zero

/- A morphism of weights induces a morphism of weighted colimits. -/
theorem exists_push (f : DGHom k n M N) :
    ∃ b : DGHom k n X Z, ∀ i p m h a,
      dgComp k (K.leg i p a) b h = L.leg i m (dgComp k a f h) := by
  refine K.universal (fun i _ m h a => L.leg i m (dgComp k a f h)) ⟨?_, ?_⟩
  · intro i p m h a b
    rw [add_dgComp, L.add_leg]
  · intro i j q u v h p s l m a e e' he
    rw [dgComp_assoc k u a f e e' (by omega : q + p + n = m), L.rel_leg h]

/- The map of weighted colimits induced by a morphism of weights. -/
def push (f : DGHom k n M N) : DGHom k n X Z := (K.exists_push L f).choose

private theorem leg_push (i : I) (a : DGHom k p (rep (r i)) M) (f : DGHom k n M N) (h : p + n = m) :
    dgComp k (K.leg i p a) (K.push L f) h = L.leg i m (dgComp k a f h) :=
  (K.exists_push L f).choose_spec i p m h a

/- The map `K.push L` commutes with the differential. -/
theorem push_d (f : DGHom k n M N) :
    dgDifferential k n (K.push L f) = K.push L (dgDifferential k n f) := by
  refine K.ext fun i p m h a => ?_
  obtain rfl : m = p + n + 1 := by omega
  have hh := congrArg (dgDifferential k (p + n)) (K.leg_push L i a f rfl)
  rw [dgDifferential_dgComp, K.d_leg, K.leg_push, L.d_leg, dgDifferential_dgComp,
    L.add_leg, L.leg_zsmul] at hh
  rw [K.leg_push]
  exact (MulAction.injective p.negOnePow) (add_left_cancel hh)

/- The map `K.push L` is additive. -/
theorem push_add (f g : DGHom k n M N) : K.push L (f + g) = K.push L f + K.push L g := by
  refine K.ext fun i p m h a => ?_
  rw [dgComp_add k _ (K.push L f), K.leg_push, K.leg_push, K.leg_push, dgComp_add, L.add_leg]

private theorem push_zero : K.push L (0 : DGHom k n M N) = 0 := by
  refine K.ext fun i p m h a => ?_
  rw [K.leg_push, dgComp_zero, dgComp_zero, L.leg_zero]

private theorem push_id : K.push K (dgId k M) = dgId k X := by
  refine K.ext fun i p m h a => ?_
  obtain rfl : m = p := by omega
  rw [K.leg_push, dgComp_dgId, dgComp_dgId]

private theorem push_comp (f : DGHom k p M N) (g : DGHom k n N P) (h : p + n = m) :
    K.push B (dgComp k f g h) = dgComp k (K.push L f) (L.push B g) h := by
  refine K.ext fun i q l e a => ?_
  rw [K.leg_push, ← dgComp_assoc k _ _ _ rfl h (by omega),
    ← dgComp_assoc k _ _ _ rfl h (by omega), K.leg_push, L.leg_push]

section Classes

variable {V : Type*} [DGCategory k V] {S R : V}
    (f : ∀ n : ℤ, DGHom k n S R →+ DGHom k n X Z)
    (df : ∀ (n : ℤ) a, dgDifferential k n (f n a) = f (n + 1) (dgDifferential k n a))

/- A family commuting with the differential sends closed morphisms to closed ones. -/
theorem closed_map (n : ℤ) (a : DGHom k n S R) (ha : dgDifferential k n a = 0)
    (h : ∀ (i : ℤ) b, dgDifferential k i (f i b) = f (i + 1) (dgDifferential k i b)) :
    dgDifferential k n (f n a) = 0 := by rw [h, ha, map_zero]

/- The map on cohomology classes induced by maps that commute with the differential. -/
def classes (n : ℤ) : DGExt k n S R →+ DGExt k n X Z :=
  AddMonoidHom.mk' (fun x => Quotient.liftOn' x
    (fun z => DGExt.mk (f n z.1) (closed_map f n z.1 z.2 df)) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ h
      rw [Submodule.quotientRel_def] at h
      refine DGExt.mk_eq_mk_iff.2 ?_
      rw [← map_sub]
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨w, hw⟩ := (mem_boundaries_succ (f := a - b)).1 h
      exact mem_boundaries_succ.2 ⟨f m w, by rw [df, hw]⟩)) (by
        intro x y
        obtain ⟨a, ha, rfl⟩ := x.exists_rep
        obtain ⟨b, hb, rfl⟩ := y.exists_rep
        refine DGExt.mk_eq_mk_iff.2 ?_
        change f n (a + b) - (f n a + f n b) ∈ boundaries k n X Z
        rw [map_add, sub_self]
        exact zero_mem _)

end Classes

/- The map on cohomology classes induced by `K.leg i`. -/
def legH (i : I) (n : ℤ) : DGExt k n (rep (r i)) M →+ DGExt k n (T i) X :=
  classes (K.legHom i) (K.d_leg i) n

/- The map on cohomology classes induced by `K.push L`. -/
def pushH (n : ℤ) : DGExt k n M N →+ DGExt k n X Z :=
  classes (fun _ => AddMonoidHom.mk' (K.push L) (K.push_add L)) (fun _ => K.push_d L) n

private theorem legH_comp (i : I) (a : DGExt k p (rep (r i)) M) (b : DGExt k n M N)
    (h : p + n = m) :
    (K.legH i p a).comp (K.pushH L n b) h = L.legH i m (a.comp b h) := by
  obtain ⟨x, hx, rfl⟩ := a.exists_rep
  obtain ⟨y, hy, rfl⟩ := b.exists_rep
  apply DGExt.mk_eq_mk_iff.2
  change dgComp k (K.leg i p x) (K.push L y) h - L.leg i m (dgComp k x y h) ∈ _
  rw [K.leg_push, sub_self]
  exact zero_mem _

/- The maps `pushH` are compatible with composition. -/
theorem pushH_comp (a : DGExt k p M N) (b : DGExt k n N P) (h : p + n = m) :
    (K.pushH L p a).comp (L.pushH B n b) h = K.pushH B m (a.comp b h) := by
  obtain ⟨x, hx, rfl⟩ := a.exists_rep
  obtain ⟨y, hy, rfl⟩ := b.exists_rep
  apply DGExt.mk_eq_mk_iff.2
  change dgComp k (K.push L x) (L.push B y) h - K.push B (dgComp k x y h) ∈ _
  rw [← K.push_comp, sub_self]
  exact zero_mem _

/- The map `K.pushH K 0` sends the identity class to the identity class. -/
theorem pushH_id : K.pushH K 0 (DGExt.id k M) = DGExt.id k X := by
  apply DGExt.mk_eq_mk_iff.2
  change K.push K (dgId k M) - dgId k X ∈ _
  rw [K.push_id, sub_self]
  exact zero_mem _

/- The weighted colimits of a cone of weights form a cone. -/
def cone {f : DGHom k 0 M N} (A : DGCone f P) : DGCone (K.push L f) U where
  i := L.push B A.i
  j := K.push B A.j
  p := B.push K A.p
  q := B.push L A.q
  i_q := by rw [← push_comp, A.i_q, push_id]
  j_p := by rw [← push_comp, A.j_p, push_id]
  i_p := by rw [← push_comp, A.i_p, push_zero]
  j_q := by rw [← push_comp, A.j_q, push_zero]
  sum := by rw [← push_comp, ← push_comp, ← push_add, A.sum, push_id]
  d_i := by rw [push_d, A.d_i, push_zero]
  d_p := by rw [push_d, A.d_p, push_zero]
  d_j := by
    change dgDifferential k (-1) (K.push B A.j) = _
    rw [push_d, ← push_comp]
    exact congrArg (K.push B) A.d_j
  d_q := by rw [push_d, A.d_q, push_comp B K L]

end Weighted

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

end

/-!
## A calculus of fractions for the graded legs of a weighted colimit

Use quasi-isomorphisms into the test as denominators. Equality after a further denominator
suffices, and is preserved by composing with arbitrary homogeneous classes on the target side.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open CochainComplex CochainComplex.HomComplex

universe v u w t
attribute [local instance] HasDerivedCategory.standard

section Fractions

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {X Y Z : CochainComplex A ℤ} {n : ℤ}

/- The cohomology class of a chain map. -/
def homClass (k : Type v) [CommRing k] [Linear k A] (s : X ⟶ Y) :
    DGExt k 0 X Y := DGExt.mk (Cochain.ofHom s) (by rw [dgDifferential_linearHomComplex, δ_ofHom])

/- The class of a composite of chain maps is the composite of their classes. -/
theorem homClass_comp (s : X ⟶ Y) (t : Y ⟶ Z) :
    homClass k (s ≫ t) = (homClass k s).comp (homClass k t) (add_zero 0) := by
  rw [homClass, homClass, homClass, DGExt.mk_comp_mk]
  congr 1
  rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul, Cochain.ofHom_comp]

/- The class of the identity is the identity class. -/
theorem homClass_id (X : CochainComplex A ℤ) : homClass k (𝟙 X) = DGExt.id k X := by
  unfold homClass DGExt.id
  congr 1
  rw [dgId_linearHomComplex]

/- The morphism in the derived category given by a cohomology class. -/
def asDerived (x : DGExt k n X Y) : DerivedCategory.Q.obj X ⟶ (DerivedCategory.Q.obj Y)⟦n⟧ :=
  onDerived (X := X) (Y := Y) (fun _ => AddMonoidHom.id _) (fun _ _ => rfl) n x

/- For a K-injective `Y`, the map `asDerived` is bijective. -/
theorem asDerived_surjective [Y.IsKInjective] (n : ℤ) :
    Function.Bijective (asDerived (k := k) (X := X) (Y := Y) (n := n)) := by
  apply onDerived_bijective
  · exact fun _ _ => rfl
  · exact fun _ => Function.bijective_id

private theorem asDerived_mk (a : DGHom k n X Y) (ha : dgDifferential k n a = 0) :
    asDerived (DGExt.mk a ha) = derived (cocycle a ha) := rfl

/- The map `asDerived` is compatible with precomposition by a chain map. -/
theorem asDerived_pre (s : X ⟶ Y) (x : DGExt k n Y Z) :
    asDerived ((homClass k s).comp x (zero_add n)) = DerivedCategory.Q.map s ≫ asDerived x := by
  obtain ⟨a, ha, rfl⟩ := x.exists_rep
  rw [homClass, DGExt.mk_comp_mk, asDerived_mk, asDerived_mk]
  have h : cocycle (dgComp k (Cochain.ofHom s : DGHom k 0 X Y) a (zero_add n))
      (DGExt.dgComp_closed (by rw [dgDifferential_linearHomComplex, δ_ofHom]) ha _) =
      (cocycle a ha).precomp s := by
    apply Subtype.ext
    rw [Cocycle.precomp_coe]
    change dgComp k (Cochain.ofHom s : DGHom k 0 X Y) a _ = _
    rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
    rfl
  rw [h, derived, derived, Cocycle.equivHomShift_symm_precomp, Functor.map_comp, Category.assoc]

/- Every derived morphism becomes a cohomology class after a quasi-isomorphism `s`. -/
theorem asDerived_of_fraction (k : Type v) [CommRing k] [Linear k A]
    (z : DerivedCategory.Q.obj X ⟶ (DerivedCategory.Q.obj Y)⟦n⟧) :
    ∃ (V : CochainComplex A ℤ) (s : V ⟶ X) (_ : QuasiIso s) (x : DGExt k n V Y),
      DerivedCategory.Q.map s ≫ z = asDerived x := by
  obtain ⟨V, s, hs, g, hg⟩ := DerivedCategory.right_fac
    (z ≫ (DerivedCategory.Q.commShiftIso n).inv.app Y)
  let a := Cocycle.equivHomShift g
  have h : dgDifferential k (X := V) (Y := Y) n a.1 = 0 := by
    rw [dgDifferential_linearHomComplex]; exact a.δ_eq_zero _
  refine ⟨V, s, (DerivedCategory.isIso_Q_map_iff_quasiIso A s).1 hs, DGExt.mk _ h, ?_⟩
  change _ = derived a
  rw [derived, show Cocycle.equivHomShift.symm a = g from AddEquiv.symm_apply_apply _ _,
    ← cancel_mono ((DerivedCategory.Q.commShiftIso n).inv.app Y), Category.assoc, hg,
    IsIso.hom_inv_id_assoc, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id (DerivedCategory.Q.map g)).symm

end Fractions

section Legs

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {I : Type t} {W : DGCat k} {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q (CochainComplex A ℤ)}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → CochainComplex A ℤ} {D : Tests H Y r T}
    {M N P : RightModule k W} {Z U V X X' : CochainComplex A ℤ}
    (K : Weighted D M Z) (L : Weighted D N U) (B : Weighted D P V)
    {i : I} {n p m : ℤ}

/- Precomposition with a chain map, on cohomology classes. -/
abbrev pre (k : Type v) [CommRing k] [Linear k A] (s : X' ⟶ X) (n : ℤ) (Z : CochainComplex A ℤ) :=
  DGExt.compLeft (Z := Z) (homClass k s) (zero_add n)

/- Precomposition with a quasi-isomorphism is bijective on classes into a K-injective. -/
theorem pre_bijective {X Z Y : CochainComplex A ℤ} (s : X ⟶ Z) [QuasiIso s]
    [Y.IsKInjective] (n : ℤ) : Function.Bijective (pre k s n Y) := by
  apply (Function.Bijective.of_comp_iff' (asDerived_surjective (k := k) (X := X) (Y := Y) n) _).1
  have e : asDerived ∘ pre k s n Y = (fun t => DerivedCategory.Q.map s ≫ t) ∘ asDerived :=
    funext (asDerived_pre s)
  rw [e]
  exact Function.Bijective.comp ⟨fun _ _ he => (cancel_epi _).1 he,
    fun z => ⟨inv (DerivedCategory.Q.map s) ≫ z, IsIso.hom_inv_id_assoc _ z⟩⟩
      (asDerived_surjective n)

/- The map `K.legH i n`, followed by precomposition with `s`. -/
def Weighted.along (s : X ⟶ T i) (n : ℤ) := (pre k s n Z).comp (K.legH i n)

private theorem Weighted.along_comp (s : X ⟶ T i) (x : DGExt k p (rep (r i)) M)
    (y : DGExt k n M N) (h : p + n = m) :
    (K.along s p x).comp (K.pushH L n y) h = L.along s m (x.comp y h) := by
  simp only [along, pre, AddMonoidHom.comp_apply, DGExt.compLeft_apply,
    DGExt.comp_assoc (homClass k s) _ _ (zero_add p) h (by omega : 0 + p + n = m), K.legH_comp]

private theorem pre_comp (s : X' ⟶ X) (x : DGExt k p X Z) (y : DGExt k n Z U) (h : p + n = m) :
    (pre k s p Z x).comp y h = pre k s m U (x.comp y h) :=
  DGExt.comp_assoc (homClass k s) x y (zero_add p) h (by omega)

private theorem Weighted.along_pre (s : X ⟶ T i) (t : X' ⟶ X) (x : DGExt k n (rep (r i)) M) :
    K.along (t ≫ s) n x = pre k t n Z (K.along s n x) := by
  simp only [along, pre, AddMonoidHom.comp_apply, DGExt.compLeft_apply, homClass_comp,
    DGExt.comp_assoc (homClass k t) (homClass k s) _ (add_zero 0) (zero_add n) (by omega : 0+0+n=n)]

/- Precomposition with `s` and then `t` is precomposition with `t ≫ s`. -/
theorem pre_pre {X'' : CochainComplex A ℤ} (s : X' ⟶ X) (t : X'' ⟶ X') (x : DGExt k n X Z) :
    pre k t n Z (pre k s n Z x) = pre k (t ≫ s) n Z x := by
  simp only [pre, DGExt.compLeft_apply, homClass_comp,
    DGExt.comp_assoc (homClass k t) (homClass k s) _ (add_zero 0) (zero_add n) (by omega : 0+0+n=n)]

/- After refinement along quasi-isomorphisms, the maps `K.along` are bijective. -/
structure Weighted.Exact : Prop where
  /- The maps `K.along s n` are injective. -/
  inj : ∀ {i : I} {X : CochainComplex A ℤ} (s : X ⟶ T i) [QuasiIso s] (n : ℤ),
    Function.Injective (K.along s n)
  /- After refinement, every class with values in `Z` comes from `K.along`. -/
  lift : ∀ {i : I} {X : CochainComplex A ℤ} (s : X ⟶ T i) [QuasiIso s] (n : ℤ) (x : DGExt k n X Z),
    ∃ (X' : CochainComplex A ℤ) (t : X' ⟶ X) (_ : QuasiIso t) (a : DGExt k n (rep (r i)) M),
      pre k t n Z x = K.along (t ≫ s) n a

variable {K L B}

private theorem Weighted.Exact.zero (h : K.Exact) (s : X ⟶ T i) [QuasiIso s]
    (x : DGExt k n (rep (r i)) M) (hx : K.along s n x = 0) : x = 0 :=
  h.inj s n (hx.trans (map_zero _).symm)

/- If `K` is exact, the maps `K.legD i n` are surjective. -/
theorem Weighted.Exact.legD_surj (h : K.Exact) (i : I) (n : ℤ) :
    Function.Surjective (K.legD i n) := by
  intro z
  obtain ⟨X, s, hs, x, hx⟩ := asDerived_of_fraction k z
  obtain ⟨X', t, ht, a, ha⟩ := h.lift s n x
  refine ⟨a, ?_⟩
  have he : K.legD i n a = asDerived (K.legH i n a) := by
    obtain ⟨f, hf, rfl⟩ := a.exists_rep
    rfl
  rw [he, ← cancel_epi (DerivedCategory.Q.map (t ≫ s)), ← asDerived_pre]
  change asDerived (K.along (t ≫ s) n a) = _
  rw [← ha, Functor.map_comp, Category.assoc, hx, ← asDerived_pre]
  rfl

/- For a K-injective `Z`, `K` is exact if the maps `K.legH i n` are bijective. -/
theorem Weighted.exact_of_injective_target [Z.IsKInjective]
    (h : ∀ i n, Function.Bijective (K.legH i n)) : K.Exact := by
  have bij {i : I} {X : CochainComplex A ℤ} (s : X ⟶ T i) [QuasiIso s] (n : ℤ) :
      Function.Bijective (K.along s n) := by
    refine (Function.Bijective.of_comp_iff' (asDerived_surjective (k := k) (X := X) (Y :=
      Z) n) _).1 ?_
    have eq : asDerived ∘ (K.along s n) =
        (fun f => DerivedCategory.Q.map s ≫ f) ∘ asDerived ∘ K.legH i n := by
      funext x
      exact asDerived_pre s (K.legH i n x)
    rw [eq]
    refine Function.Bijective.comp ?_ ((asDerived_surjective n).comp (h i n))
    exact ⟨fun _ _ e => (cancel_epi _).1 e,
      fun f => ⟨inv (DerivedCategory.Q.map s) ≫ f, IsIso.hom_inv_id_assoc _ f⟩⟩
  constructor
  · exact fun s _ n => (bij s n).1
  · intro i X s hs n x
    obtain ⟨a, ha⟩ := (bij s n).2 x
    refine ⟨X, 𝟙 X, inferInstance, a, ?_⟩
    rw [K.along_pre, ha]

private theorem Weighted.Exact.cone {f : DGHom k 0 M N} (C : DGCone f P)
    (hK : K.Exact) (hL : L.Exact) (B : Weighted D P V) : B.Exact := by
  let C' := K.cone L B C
  have he : C'.cls = K.pushH L 0 C.cls := rfl
  have hi : C'.iota = L.pushH B 0 C.iota := rfl
  have hp : C'.pi = B.pushH K 1 C.pi := rfl
  constructor
  · intro i X s hs n
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hπ : x.comp C.pi rfl = 0 := hK.zero s _ (by
      rw [← B.along_comp, hx, DGExt.zero_comp])
    obtain ⟨y, rfl⟩ := C.exists_comp_iota_eq rfl x hπ
    rw [← L.along_comp, ← hi] at hx
    obtain ⟨z, hz⟩ := C'.exists_comp_eq (L.along s n y) hx
    obtain ⟨X', t, ht, a, ha⟩ := hK.lift s n z
    have hy : a.comp C.cls (add_zero n) = y := hL.inj (t ≫ s) n (by
      rw [← K.along_comp, ← ha, ← he, pre_comp, hz, L.along_pre])
    rw [← hy, DGExt.comp_assoc a C.cls C.iota (add_zero n) (add_zero 0) (by omega),
      C.comp_iota, DGExt.comp_zero]
  · intro i X s hs n z
    obtain ⟨X', t, ht, a, ha⟩ := hK.lift s (n + 1) (z.comp C'.pi rfl)
    have h0 : a.comp C.cls (add_zero _) = 0 := hL.zero (t ≫ s) _ (by
      rw [← K.along_comp, ← ha, ← he, pre_comp, DGExt.comp_assoc z C'.pi C'.cls rfl
        (add_zero 1) (by omega), C'.pi_comp, DGExt.comp_zero, map_zero])
    obtain ⟨x, hx⟩ := C.exists_comp_pi_eq rfl a h0
    have hb : (pre k t n V z - B.along (t ≫ s) n x).comp C'.pi rfl = 0 := by
      rw [DGExt.sub_comp, pre_comp, ha, hp, B.along_comp, hx, sub_self]
    obtain ⟨y, hy⟩ := C'.exists_comp_iota_eq rfl _ hb
    obtain ⟨X'', u, hu, b, hb'⟩ := hL.lift (t ≫ s) n y
    refine ⟨X'', u ≫ t, inferInstance, x + b.comp C.iota (add_zero n), ?_⟩
    rw [Category.assoc, map_add, ← L.along_comp, ← hb', ← hi, pre_comp, hy, map_sub,
      pre_pre, ← B.along_pre]
    abel

private theorem Weighted.Exact.shift (hK : K.Exact) (L : Weighted D N U)
    {a b : ℤ} {e : a + b = 0} (S : DGShift (R := k) M N a b e) : L.Exact := by
  let S' : DGShift (R := k) Z U a b e :=
    ⟨L.pushH K a S.hom, K.pushH L b S.inv,
      by rw [L.pushH_comp, S.hom_inv, L.pushH_id],
      by rw [K.pushH_comp, S.inv_hom, K.pushH_id]⟩
  constructor
  · intro i X s hs n
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (S.bijective_comp_hom _ rfl).1
    apply hK.inj s (n + a)
    change K.along s _ (x.comp S.hom _) = K.along s _ ((0 : DGExt k n _ _).comp S.hom _)
    rw [← L.along_comp, hx, DGExt.zero_comp, DGExt.zero_comp, map_zero]
  · intro i X s hs n z
    obtain ⟨X', t, ht, x, hx⟩ := hK.lift s (n + a) (z.comp S'.hom rfl)
    obtain ⟨y, rfl⟩ := (S.bijective_comp_hom _ rfl).2 x
    refine ⟨X', t, ht, y, (S'.bijective_comp_hom _ rfl).1 ?_⟩
    change (pre k t n U z).comp (L.pushH K a S.hom) _ =
      (L.along (t ≫ s) n y).comp (L.pushH K a S.hom) _
    rw [pre_comp, L.along_comp]
    exact hx

section Sum

variable {J : Type*} {M' : J → RightModule k W} {Z' : J → CochainComplex A ℤ}
    (K' : ∀ j, Weighted D (M' j) (Z' j)) (L : Weighted D N U)
    (S : CompactSum (R := k) (fun i => rep (r i)) M' N)

include S in
private theorem detect_sum (x : DGExt k n (rep (r i)) N)
    (h : ∀ j, ∀ p : DGExt k 0 N (M' j), x.comp p (add_zero _) = 0) : x = 0 := by
  classical
  obtain ⟨s, y, rfl⟩ := S.finite i n x
  apply Finset.sum_eq_zero
  intro j hj
  let b : ∀ l, DGExt k 0 (M' l) (M' j) :=
    fun l => if e : l = j then e.symm ▸ DGExt.id k (M' j) else 0
  obtain ⟨p, hp⟩ := (S.bijective (M' j) 0).2 b
  have hp' (l : J) : (S.inj l).comp p (add_zero 0) = b l := congrFun hp l
  have he := h j p
  rw [DGExt.sum_comp, Finset.sum_eq_single j] at he
  · rw [DGExt.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), hp',
      show b j = DGExt.id k (M' j) by simp [b], DGExt.comp_id] at he
    rw [he, DGExt.zero_comp]
  · intro l _ hl
    rw [DGExt.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), hp',
      show b l = 0 by simp [b, hl], DGExt.comp_zero]
  · exact fun hn => (hn hj).elim

/- After refinement, every class from `T i` to `U` is a finite sum over the terms. -/
def FiniteSupport : Prop :=
  ∀ {i : I} {X : CochainComplex A ℤ} (s : X ⟶ T i) [QuasiIso s] (n : ℤ) (x : DGExt k n X U),
    ∃ (X' : CochainComplex A ℤ) (t : X' ⟶ X) (_ : QuasiIso t) (l : Finset J)
      (y : ∀ j, DGExt k n X' (Z' j)),
      pre k t n U x = ∑ j ∈ l, (y j).comp ((K' j).pushH L 0 (S.inj j)) (add_zero n)

variable {K' L}

private theorem lift_sum (hK : ∀ j, (K' j).Exact) (L : Weighted D N U)
    (s : X ⟶ T i) [QuasiIso s] (n : ℤ) (y : ∀ j, DGExt k n X (Z' j)) (l : Finset J) :
    ∃ (X' : CochainComplex A ℤ) (t : X' ⟶ X) (_ : QuasiIso t) (a : DGExt k n (rep (r i)) N),
      pre k t n U (∑ j ∈ l, (y j).comp ((K' j).pushH L 0 (S.inj j)) (add_zero n)) =
        L.along (t ≫ s) n a := by
  classical
  induction l using Finset.induction with
  | empty => exact ⟨X, 𝟙 _, inferInstance, 0, by rw [Finset.sum_empty, map_zero, map_zero]⟩
  | insert j l hj ih =>
    obtain ⟨X', t, ht, b, hb⟩ := ih
    obtain ⟨X'', u, hu, a, ha⟩ := (hK j).lift (t ≫ s) n (pre k t n (Z' j) (y j))
    refine ⟨X'', u ≫ t, inferInstance, a.comp (S.inj j) (add_zero _) + b, ?_⟩
    rw [Finset.sum_insert hj, ← pre_pre, map_add, hb, map_add, map_add,
      ← pre_comp, ← pre_comp, ha, Weighted.along_comp, ← L.along_pre, Category.assoc]

private theorem Weighted.Exact.sum (hK : ∀ j, (K' j).Exact) (h : FiniteSupport K' L S) : L.Exact :=
    by
  constructor
  · intro i X s hs n
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine detect_sum S x fun j p => (hK j).zero s _ ?_
    rw [← L.along_comp, hx, DGExt.zero_comp]
  · intro i X s hs n x
    obtain ⟨X', t, ht, l, y, hy⟩ := h s n x
    obtain ⟨X'', u, hu, a, ha⟩ := lift_sum S hK L (t ≫ s) n y l
    exact ⟨X'', u ≫ t, inferInstance, a, by rw [← pre_pre, hy, ha, Category.assoc]⟩

end Sum

end Legs

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

end

/-!
## Weighted colimits commute with direct sums of weights

First prove the assertion for a pointwise direct sum. A homogeneous element of a module is a
finite sum in this case, so compatible additive families on the individual weights determine one
on the direct sum.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift

universe v u w t

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {J : Type t} {M : J → RightModule k W} {N : RightModule k W} {r : I → W}

/- A coproduct of modules in which every element has finite support. -/
structure PointwiseSum (r : I → W) (M : J → RightModule k W) (N : RightModule k W)
    extends DGCoproduct (R := k) M N where
  /- A morphism from `rep (r i)` is a finite sum of morphisms to the summands. -/
  finite : ∀ i n (a : DGHom k n (rep (r i)) N),
    ∃ (s : Finset J) (y : ∀ j, DGHom k n (rep (r i)) (M j)),
      a = ∑ j ∈ s, dgComp k (y j) (inj j) (add_zero n)

namespace PointwiseSum

variable (S : PointwiseSum r M N)

open Classical in
/- The projection from the sum to the summand `M j`. -/
def proj (j : J) : DGHom k 0 N (M j) :=
  S.toDGCoproduct.desc fun i => if h : i = j then h.symm ▸ dgId k (M j) else 0

private theorem diagonal (j : J) : dgComp k (S.inj j) (S.proj j) (add_zero 0) = dgId k (M j) := by
  rw [proj, DGCoproduct.inj_desc, dite_eq_left rfl]

private theorem off {i j : J} (h : i ≠ j) : dgComp k (S.inj i) (S.proj j) (add_zero 0) = 0 := by
  rw [proj, DGCoproduct.inj_desc, dite_eq_right h]

private theorem support {i : I} {n : ℤ} (a : DGHom k n (rep (r i)) N) :
    ∃ s : Finset J, ∀ j ∉ s, dgComp k a (S.proj j) (add_zero n) = 0 := by
  obtain ⟨s, y, rfl⟩ := S.finite i n a
  refine ⟨s, fun j hj => ?_⟩
  rw [sum_dgComp]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [dgComp_assoc k _ _ _ (add_zero n) (add_zero 0) (by omega),
    S.off (show l ≠ j from fun h => hj (h ▸ hl)), dgComp_zero]

variable {C : Type u} [DGCategory k C] {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q C}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {T : I → C} {D : Tests H Y r T} {Z : J → C} {U V : C}
    (K : ∀ j, Weighted D (M j) (Z j)) (L : Weighted D N U)
    {n : ℤ} (f : ∀ j, DGHom k n (Z j) V)

/- The sum of the families given by the summands. -/
def assemble : Family r T N V n := fun i p _ h a =>
  ∑ᶠ j, dgComp k ((K j).leg i p (dgComp k a (S.proj j) (add_zero p))) (f j) h

private theorem assemble_sum (i : I) (p m : ℤ) (h : p + n = m) (a : Weight r N i p)
    (s : Finset J) (hs : ∀ j ∉ s, dgComp k a (S.proj j) (add_zero p) = 0) :
    S.assemble K f i p m h a =
      ∑ j ∈ s, dgComp k ((K j).leg i p (dgComp k a (S.proj j) (add_zero p))) (f j) h := by
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hn
  exact hj (by dsimp only; rw [hs j hn, Weighted.leg_zero, zero_dgComp])

private theorem assemble_balanced : Balanced D N V (S.assemble K f) where
  add i p m h a b := by
    classical
    obtain ⟨s, hs⟩ := S.support a
    obtain ⟨t, ht⟩ := S.support b
    have ha (j) (hj : j ∉ s ∪ t) := hs j (fun h => hj (Finset.mem_union_left _ h))
    have hb (j) (hj : j ∉ s ∪ t) := ht j (fun h => hj (Finset.mem_union_right _ h))
    rw [S.assemble_sum K f _ _ _ _ _ (s ∪ t) (fun j hj => by rw [add_dgComp, ha j hj, hb j hj,
      add_zero]), S.assemble_sum K f _ _ _ _ a _ ha, S.assemble_sum K f _ _ _ _ b _ hb]
    simp only [add_dgComp, Weighted.add_leg, Finset.sum_add_distrib]
  rel {i j q u v} huv p b l m a h h' e := by
    obtain ⟨s, hs⟩ := S.support a
    have ht (z) (hz : z ∉ s) : dgComp k (dgComp k u a h) (S.proj z) (add_zero b) = 0 := by
      rw [dgComp_assoc k u a _ h (add_zero p) (by omega), hs z hz, dgComp_zero]
    rw [S.assemble_sum K f _ _ _ _ _ s ht, S.assemble_sum K f _ _ _ _ _ s hs, dgComp_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [dgComp_assoc k u a _ h (add_zero p) (by omega), Weighted.rel_leg _ huv,
      dgComp_assoc k v _ _ h h' (by omega)]

private theorem assemble_inj (i : I) (p m : ℤ) (h : p + n = m) (j : J) (a : Weight r (M j) i p) :
    S.assemble K f i p m h (dgComp k a (S.inj j) (add_zero p)) = dgComp k ((K j).leg i p a)
      (f j) h := by
  unfold assemble
  rw [finsum_eq_single _ j]
  · rw [dgComp_assoc k a _ _ (add_zero p) (add_zero 0) (by omega), S.diagonal, dgComp_dgId]
  · intro l hl
    rw [dgComp_assoc k a _ _ (add_zero p) (add_zero 0) (by omega), S.off (Ne.symm hl),
      dgComp_zero, Weighted.leg_zero, zero_dgComp]

/- The weighted colimits of the summands form a coproduct. -/
def pushSum : DGCoproduct (R := k) Z U where
  inj j := (K j).push L (S.inj j)
  d_inj j := by rw [Weighted.push_d, S.d_inj, Weighted.push_zero]
  bij V n := by
    constructor
    · intro a b h
      refine L.ext fun i p m e x => ?_
      obtain ⟨s, y, rfl⟩ := S.finite i p x
      have hs : ∀ (z : J → Weight r N i p), L.leg i p (∑ j ∈ s, z j) = ∑ j ∈ s, L.leg i p (z j) :=
        fun z => map_sum (L.legHom i p) z s
      rw [hs, sum_dgComp, sum_dgComp]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : dgComp k ((K j).push L (S.inj j)) a (zero_add n) =
          dgComp k ((K j).push L (S.inj j)) b (zero_add n) := congrFun h j
      rw [← (K j).leg_push, dgComp_assoc k _ _ a (add_zero p) (zero_add n) (by omega),
        dgComp_assoc k _ _ b (add_zero p) (zero_add n) (by omega), hj]
    · intro f
      obtain ⟨z, hz⟩ := L.universal _ (S.assemble_balanced K f)
      refine ⟨z, funext fun j => (K j).ext fun i p m h a => ?_⟩
      change dgComp k _ (dgComp k ((K j).push L (S.inj j)) z (zero_add n)) h = _
      rw [← dgComp_assoc k _ _ _ (add_zero p) _ (by omega), Weighted.leg_push, hz, S.assemble_inj]

end PointwiseSum

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

end

/-!
## Cellular approximation for weighted diagrams

The property that the graded legs compute the derived morphisms from each test extends from
representable weights to small cofibrant weights if the tests see finite support on sums of
cellular diagrams.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift

universe v u w t

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {M N P : RightModule k W} {r : I → W}

/- The module represented by `r i`. -/
abbrev Reps (r : I → W) (i : I) := rep (r i)

/- The values of `M` at the `r i` are small. -/
def SmallTerms (r : I → W) (M : RightModule k W) : Prop :=
  ∀ i n, Small.{t} (DGHom k n (rep (r i)) M)

private theorem SmallTerms.homology (h : SmallTerms r M) (i : I) (n : ℤ) :
    Small.{t} (DGExt k n (rep (r i)) M) := by
  have := h i n
  have : Small.{t} (cycles k n (rep (r i)) M) := small_of_injective Subtype.val_injective
  exact small_of_surjective (f := fun x : cycles k n (rep (r i)) M => DGExt.mk x.1 x.2)
    (fun x => by obtain ⟨a, ha, rfl⟩ := x.exists_rep; exact ⟨⟨a, ha⟩, rfl⟩)

private theorem SmallTerms.cone {f : DGHom k 0 M N} (K : DGCone f P) (hM : SmallTerms r M)
    (hN : SmallTerms r N) : SmallTerms r P := by
  intro i n
  have := hM i (n + 1)
  have := hN i n
  refine small_of_injective (f := fun a : DGHom k n (rep (r i)) P =>
    (dgComp k a K.p rfl, dgComp k a K.q (add_zero n))) ?_
  intro a b e
  obtain ⟨h, h'⟩ := Prod.mk.inj e
  rw [← dgComp_dgId k a, ← dgComp_dgId k b, ← K.sum, dgComp_add, dgComp_add,
    ← dgComp_assoc k a K.p K.j rfl _ (by omega), ← dgComp_assoc k b K.p K.j rfl _ (by omega),
    ← dgComp_assoc k a K.q K.i (add_zero n) _ (by omega),
    ← dgComp_assoc k b K.q K.i (add_zero n) _ (by omega), h, h']

private theorem SmallTerms.shift {m m' : ℤ} (K : ObjShift (R := k) M N m m') (hM : SmallTerms r M) :
    SmallTerms r N := by
  intro i n
  have := hM i (n + m)
  refine small_of_injective (f := fun a : DGHom k n (rep (r i)) N => dgComp k a K.a rfl) ?_
  intro a b h
  change dgComp k a K.a rfl = dgComp k b K.a rfl at h
  have he := K.add
  rw [← dgComp_dgId k a, ← dgComp_dgId k b, ← K.a_b,
    ← dgComp_assoc k a K.a K.b rfl _ (by omega), ← dgComp_assoc k b K.a K.b rfl _ (by omega), h]

private theorem SmallTerms.sum {J : Type t} [HasColimitsOfShape (Discrete J) (ModuleCat.{v} k)]
    {F : J → RightModule k W} (hF : ∀ j, SmallTerms r (F j))
    (hs : ∀ x : Wᵒᵖ, M.toEnrichedFunctor.obj x = ∐ fun j => (F j).toEnrichedFunctor.obj x) :
    SmallTerms r M := by
  intro i n
  suffices hh : Small.{t} ((M.toEnrichedFunctor.obj (op (r i))).X n) from
    small_of_injective (dgRepresentableHomEquiv k (r i) M.toEnrichedFunctor n).injective
  let K (j : J) := (F j).toEnrichedFunctor.obj (op (r i))
  have h (j : J) : Small.{t} ((K j).X n) := by
    have := hF j i n
    exact small_of_surjective (dgRepresentableHomEquiv k (r i) (F j).toEnrichedFunctor n).surjective
  rw [hs]
  refine small_of_surjective (α := Σ _ : Finset J, ∀ j, (K j).X n)
    (f := fun p => ∑ j ∈ p.1, ((Sigma.ι K j).f n).hom (p.2 j)) fun x => ?_
  obtain ⟨s, e⟩ := exists_finite_sum K n x
  exact ⟨⟨s, fun j => ((sigmaProj K j).f n).hom x⟩, e.symm⟩

section Cellular

variable {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q (CochainComplex A ℤ)}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {T : I → CochainComplex A ℤ} (D : Tests H Y r T)

/- A property of weighted colimits. -/
abbrev Condition := ∀ ⦃M : RightModule k W⦄ ⦃Z : CochainComplex A ℤ⦄, Weighted D M Z → Prop

private def CellularWeight (P : Condition D) (M : RightModule k W) : Prop :=
  SmallTerms r M ∧ KProj (R := k) (Reps r) M ∧
    ∃ (Z : CochainComplex A ℤ) (K : Weighted D M Z), P K

/- The condition `P` is stable under the constructions listed in the fields. -/
structure Stable (P : Condition D) : Prop where
  /- The condition passes to weighted colimits over shifts of the weight. -/
  shift : ∀ {M N : RightModule k W} {X Y : CochainComplex A ℤ} {n m : ℤ} {e : n + m = 0}
    (K : Weighted D M X) (L : Weighted D N Y), P K → DGShift (R := k) M N n m e → P L
  /- The condition passes to weighted colimits over sums of weights. -/
  sum : ∀ {J : Type t} {F : J → RightModule k W} {M : RightModule k W}
    {V : J → CochainComplex A ℤ} {Z : CochainComplex A ℤ}
    (B : CompactSum (R := k) (Reps r) F M) (R : PointwiseSum r F M)
    (L : ∀ j, Weighted D (F j) (V j)) (K : Weighted D M Z),
    (∀ j, B.inj j = DGExt.mk (R.inj j) (R.d_inj j)) →
    (∀ j, SmallTerms r (F j)) → (∀ j, KProj (R := k) (Reps r) (F j)) →
    (∀ j, P (L j)) → P K
  /- The condition passes to weighted colimits over cones of weights. -/
  cone : ∀ {M N U : RightModule k W} {f : DGHom k 0 M N} {X Y Z : CochainComplex A ℤ}
    (_ : DGCone f U) (L : Weighted D M X) (V : Weighted D N Y) (K : Weighted D U Z),
    P L → P V → P K

/- `Z` is an exact weighted colimit of a `KProj` weight with small terms. -/
def Admissible (Z : CochainComplex A ℤ) : Prop :=
  ∃ (M : RightModule k W) (K : Weighted D M Z),
    SmallTerms r M ∧ KProj (R := k) (Reps r) M ∧ K.Exact

/- After refinement, a class from `T i` to a sum of admissible complexes has finite support. -/
def Supports : Prop :=
  ∀ {J : Type t} (Z : J → CochainComplex A ℤ) (U : CochainComplex A ℤ)
    (B : DGCoproduct (R := k) Z U), (∀ j, Admissible D (Z j)) →
    ∀ (i : I) (X : CochainComplex A ℤ) (s : X ⟶ T i) [QuasiIso s] (n : ℤ) (x : DGExt k n X U),
    ∃ (X' : CochainComplex A ℤ) (t : X' ⟶ X) (_ : QuasiIso t) (l : Finset J)
      (y : ∀ j, DGExt k n X' (Z j)),
      pre k t n U x = ∑ j ∈ l, (y j).comp (DGExt.mk (B.inj j) (B.d_inj j)) (add_zero n)

variable {D} [HasColimitsOfSize.{t, t} A]
    [∀ J : Type t, HasColimitsOfShape (Discrete J) (ModuleCat.{v} k)]
    (S : DenseTests H T) (hs : ∀ i, SmallTerms r (rep (r i)))

include hs S in
private theorem stable_closed {P : Condition D} (ht : ∀ i, P (D.repWeighted S i))
    (hp : Stable D P) :
    CellularClosed (R := k) (Reps r) (CellularWeight D P) where
  shift i n := by
    let B := functorShift (rep (r i)) (fun x => cochainShift k _ (-n) n (neg_add_cancel n))
      (neg_add_cancel n)
    have h := SmallTerms.shift B (hs i)
    obtain ⟨Z, ⟨K⟩⟩ := exists_weighted_of_small D _ h (fun i j => hs j i) S.split
    exact ⟨_, ⟨h, (KProj.rep i).shift B.toDGShift, Z, K, hp.shift _ K (ht i) B.toDGShift⟩,
      ⟨B.toDGShift⟩⟩
  sum F hF := by
    obtain ⟨M, B, P, e, hinj, hspan⟩ := exists_moduleSum r F
    have h := SmallTerms.sum (fun i => (hF i).1) e
    obtain ⟨Z, ⟨K⟩⟩ := exists_weighted_of_small D M h (fun i j => hs j i) S.split
    choose U L hL using fun i => (hF i).2.2
    let R : PointwiseSum r F M := ⟨P, hspan⟩
    exact ⟨M, ⟨h, KProj.sum B (fun i => (hF i).2.1), Z, K,
      hp.sum B R L K hinj (fun i => (hF i).1) (fun i => (hF i).2.1) hL⟩, ⟨B⟩⟩
  cone f hf hM hN := by
    obtain ⟨M, ⟨B⟩⟩ := exists_moduleCone f hf
    have h := SmallTerms.cone B hM.1 hN.1
    obtain ⟨Z, ⟨K⟩⟩ := exists_weighted_of_small D M h (fun i j => hs j i) S.split
    obtain ⟨_, L, hL⟩ := hM.2.2
    obtain ⟨_, U, hU⟩ := hN.2.2
    exact ⟨M, ⟨h, KProj.cone B hM.2.1 hN.2.1, Z, K, hp.cone B L U K hL hU⟩, ⟨B⟩⟩
  small _ h := h.1.homology

include hs S in
/- A stable condition true for the modules `rep (r i)` holds for small `KProj` weights. -/
theorem weighted_induction {P : Condition D} (ht : ∀ i, P (D.repWeighted S i)) (hst : Stable D P)
    (hM : SmallTerms r M) (hp : KProj (R := k) (Reps r) M)
    {Z : CochainComplex A ℤ} (K : Weighted D M Z) : P K := by
  obtain ⟨N, ⟨-, hn, _, L, hL⟩, q, hq⟩ := (stable_closed S hs ht hst).exists_approximation
    M hM.homology
  obtain ⟨f, hf, rfl⟩ := q.exists_rep
  obtain ⟨P, ⟨B⟩⟩ := exists_moduleCone f hf
  have hP : DGExt.id k P = 0 := KProj.cone B hn hp P
    (fun i n x => eq_zero_of_bijective B _ (hq i) n x) 0 _
  obtain ⟨p, h⟩ := (bijective_cls_comp B hP N 0).2 (DGExt.id k N)
  have h' : p.comp B.cls (add_zero 0) = DGExt.id k M := by
    apply (bijective_cls_comp B hP M 0).1
    change B.cls.comp (p.comp B.cls _) _ = B.cls.comp (DGExt.id k M) _
    change B.cls.comp p (add_zero 0) = DGExt.id k N at h
    rw [← DGExt.comp_assoc B.cls p _ (add_zero 0) _ (by omega), h, DGExt.id_comp, DGExt.comp_id]
  exact hst.shift L K hL (n := 0) (m := 0) (e := rfl) ⟨p, B.cls, h', h⟩

private def exactCondition (D : Tests H Y r T) : Condition D := fun ⦃_ _⦄ K => K.Exact

omit [HasColimitsOfSize.{t, t, v, u} A] [∀ (J : Type t), HasColimitsOfShape (Discrete J)
  (ModuleCat k)] in
private theorem exact_stable (hfin : Supports D) : Stable D (exactCondition D) where
  shift K L h B := Weighted.Exact.shift h L B
  cone B L V K hL hV := Weighted.Exact.cone B hL hV K
  sum := by
    intro J F M V Z B R L K hinj hF hp hL
    refine Weighted.Exact.sum B hL ?_
    intro i X s _ n x
    simp only [hinj]
    exact hfin V Z (R.pushSum L K) (fun j => ⟨F j, L j, hF j, hp j, hL j⟩) i X s n x

include hs S in
private theorem cellular_weight_closed (ht : ∀ i, (D.repWeighted S i).Exact) (hfin : Supports D) :
    CellularClosed (R := k) (Reps r) (CellularWeight D (exactCondition D)) :=
  stable_closed S hs ht (exact_stable hfin)

include hs S in
/- Weighted colimits over `KProj` weights with small terms are exact, given `Supports D`. -/
theorem exact_of_cellular (ht : ∀ i, (D.repWeighted S i).Exact) (hfin : Supports D)
    (hM : SmallTerms r M) (hp : KProj (R := k) (Reps r) M)
    {Z : CochainComplex A ℤ} (K : Weighted D M Z) : K.Exact :=
  weighted_induction S hs ht (exact_stable hfin) hM hp K

end Cellular

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

end

/-!
## Finite support from derived compactness for a family

A test only needs compactness on direct sums of intervening weighted diagrams. Right fractions
allow the finite support statement to be used before localizing at quasi-isomorphisms.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift
open CochainComplex CochainComplex.HomComplex

universe v u w t
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {X Y Z : CochainComplex A ℤ} {n : ℤ}

/- The map from cohomology classes to morphisms in the derived category. -/
def derivedMap (k : Type v) [CommRing k] [Linear k A] (X Y : CochainComplex A ℤ) (n : ℤ) :
    DGExt k n X Y →+ (DerivedCategory.Q.obj X ⟶ (DerivedCategory.Q.obj Y)⟦n⟧) :=
  AddMonoidHom.mk' asDerived (by
    intro x y
    obtain ⟨f, hf, rfl⟩ := x.exists_rep
    obtain ⟨g, hg, rfl⟩ := y.exists_rep
    rw [DGExt.mk_add, asDerived_mk, asDerived_mk, asDerived_mk,
      show cocycle (f + g) _ = cocycle f hf + cocycle g hg by rfl]
    simp only [derived, map_add, Functor.map_add, Preadditive.add_comp])

/- The map `asDerived` is compatible with postcomposition by a chain map. -/
theorem asDerived_post (x : DGExt k n X Y) (f : Y ⟶ Z) :
    asDerived (x.comp (homClass k f) (add_zero n)) = asDerived x ≫
      (DerivedCategory.Q.map f)⟦n⟧' := by
  obtain ⟨a, ha, rfl⟩ := x.exists_rep
  rw [homClass, DGExt.mk_comp_mk, asDerived_mk, asDerived_mk, ← derived_postcomp]
  apply congrArg derived
  apply Subtype.ext
  rw [Cocycle.postcomp_coe]
  change dgComp k a (Cochain.ofHom f : DGHom k 0 Y Z) _ = _
  rw [dgComp_linearHomComplex, mul_zero, Int.negOnePow_zero, one_smul]
  rfl

/- A class that is zero as a derived morphism is killed by some quasi-isomorphism `s`. -/
theorem refine_zero (x : DGExt k n X Y) (h : asDerived x = 0) :
    ∃ (X' : CochainComplex A ℤ) (s : X' ⟶ X) (_ : QuasiIso s), pre k s n Y x = 0 := by
  obtain ⟨a, ha, rfl⟩ := x.exists_rep
  let z := cocycle a ha
  let f := Cocycle.equivHomShift.symm z
  let F := HomotopyCategory.quotient A (.up ℤ)
  have hq : DerivedCategory.Q.map f = 0 := by
    rw [← cancel_mono ((DerivedCategory.Q.commShiftIso n).hom.app Y), zero_comp]
    exact h
  have h' : DerivedCategory.Qh.map (F.map f) = DerivedCategory.Qh.map (0 : F.obj X ⟶ F.obj
    (Y⟦n⟧)) := by
    rw [Functor.map_zero, ← cancel_mono ((DerivedCategory.quotientCompQhIso A).hom.app (Y⟦n⟧)),
      zero_comp]
    exact ((DerivedCategory.quotientCompQhIso A).hom.naturality f).trans (by rw [hq, comp_zero])
  obtain ⟨X', s, hs, hs'⟩ := (MorphismProperty.map_eq_iff_precomp DerivedCategory.Qh
    (HomotopyCategory.quasiIso A (.up ℤ)) _ _).1 h'
  obtain ⟨X', rfl⟩ := HomotopyCategory.quotient_obj_surjective X'
  obtain ⟨s, rfl⟩ := F.map_surjective s
  refine ⟨X', s, (HomotopyCategory.quotient_map_mem_quasiIso_iff s).1 hs, ?_⟩
  have he : CohomologyClass.toHom (CohomologyClass.mk (z.precomp s)) = 0 := by
    rw [CohomologyClass.toHom_mk, Cocycle.equivHomShift_symm_precomp, Functor.map_comp]
    exact hs'.trans (comp_zero)
  obtain ⟨w, hw⟩ := (mem_coboundaries_iff _ (n - 1) (by omega)).1
    ((CohomologyClass.toHom_mk_eq_zero_iff _).1 he)
  rw [pre, DGExt.compLeft_apply, homClass, DGExt.mk_comp_mk, DGExt.mk_eq_zero_iff_exists
    (m := n - 1) (by omega)]
  refine ⟨w, (CochainComplex.linearHomComplex_d_hom_apply k X' Y _ _ w).trans (hw.trans ?_)⟩
  rw [Cocycle.precomp_coe, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
  rfl

section Sums

variable {J : Type t} {V : J → CochainComplex A ℤ} {U : CochainComplex A ℤ}
    (B : DGCoproduct (R := k) V U)

/- The inclusion of a summand, as a chain map. -/
def injMap (j : J) : V j ⟶ U := (closedCochainCone (B.inj j) (B.d_inj j)).1

private theorem ofHom_injMap (j : J) : (Cochain.ofHom (injMap B j) : DGHom k 0 (V j) U) = B.inj j :=
  Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk (B.inj j) 1 (by omega)
    ((dgDifferential_linearHomComplex k 0 _).symm.trans (B.d_inj j)))

private theorem injMap_class (j : J) :
    homClass k (injMap B j) = DGExt.mk (B.inj j) (B.d_inj j) := by
  rw [homClass]
  congr 1
  exact ofHom_injMap B j

private theorem injMap_ext (f g : U ⟶ X) (h : ∀ j, injMap B j ≫ f = injMap B j ≫ g) : f = g := by
  have e : (Cochain.ofHom f : DGHom k 0 U X) = Cochain.ofHom g := by
    refine B.hom_ext fun j => ?_
    rw [← ofHom_injMap, dgComp_linearHomComplex, dgComp_linearHomComplex, zero_mul,
      Int.negOnePow_zero, one_smul, one_smul, ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, h]
  ext i
  simpa only [Cochain.ofHom_v] using congrArg (fun c : Cochain U X 0 => c.v i i (add_zero i)) e

/- A DG coproduct of complexes is isomorphic to their coproduct, compatibly with inclusions. -/
theorem sum_iso [HasCoproduct V] : ∃ e : (∐ V) ≅ U, ∀ j, Sigma.ι V j ≫ e.hom = injMap B j := by
  let f := Sigma.desc (injMap B)
  let x (j : J) := (Cochain.ofHom (Sigma.ι V j) : DGHom k 0 (V j) (∐ V))
  have hx : dgDifferential k 0 (B.desc x) = 0 := by
    refine B.hom_ext fun j => ?_
    rw [B.inj_d, B.inj_desc, dgComp_zero, dgDifferential_linearHomComplex]
    exact δ_ofHom _
  let g := (closedCochainCone (B.desc x) hx).1
  have hg : (Cochain.ofHom g : DGHom k 0 U (∐ V)) = B.desc x :=
    Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk _ 1 (by omega)
      ((dgDifferential_linearHomComplex k 0 _).symm.trans hx))
  have hf (j : J) : Sigma.ι V j ≫ f = injMap B j := Sigma.ι_comp_desc _ _
  have e (j : J) : injMap B j ≫ g = Sigma.ι V j := by
    have h : dgComp k (X := V j) (Y := U) (Z := (∐ V : CochainComplex A ℤ))
        (p := 0) (q := 0) (Cochain.ofHom (injMap B j)) (Cochain.ofHom g) (add_zero 0) = x j := by
      rw [ofHom_injMap, hg, B.inj_desc]
    rw [dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul, ← Cochain.ofHom_comp] at h
    ext i
    unfold x at h
    simpa only [Cochain.ofHom_v] using congrArg (fun c : Cochain (V j) (∐ V) 0 => c.v i i
      (add_zero i)) h
  exact ⟨⟨f, g, Sigma.hom_ext _ _ fun j => by rw [← Category.assoc, hf, e, Category.comp_id],
    injMap_ext B _ _ fun j => by rw [← Category.assoc, e, hf, Category.comp_id]⟩, hf⟩

end Sums

section Compact

variable {I : Type t} {W : DGCat k} {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q (CochainComplex A ℤ)}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → CochainComplex A ℤ} (D : Tests H Y r T)

/- Maps from `T i` to a sum of admissible complexes have finite support. -/
def CompactOnDiagrams : Prop :=
  ∀ {J : Type t} (V : J → CochainComplex A ℤ) [HasCoproduct V],
    (∀ j, Admissible D (V j)) → ∀ (i : I) (n : ℤ)
    (x : DerivedCategory.Q.obj (T i) ⟶ (DerivedCategory.Q.obj (∐ V))⟦n⟧),
    ∃ (s : Finset J) (y : ∀ j, DerivedCategory.Q.obj (T i) ⟶ (DerivedCategory.Q.obj (V j))⟦n⟧),
      x = ∑ j ∈ s, y j ≫ (DerivedCategory.Q.map (Sigma.ι V j))⟦n⟧'

private theorem compact_summands {J : Type t} (V : J → CochainComplex A ℤ) [HasCoproduct V]
    (U : CochainComplex A ℤ) (B : DGCoproduct (R := k) V U) (hV : ∀ j, Admissible D (V j))
    (hc : CompactOnDiagrams D) (i : I) (n : ℤ)
    (x : DerivedCategory.Q.obj (T i) ⟶ (DerivedCategory.Q.obj U)⟦n⟧) :
    ∃ (s : Finset J) (y : ∀ j, DGExt k n (T i) (V j)),
      x = ∑ j ∈ s, asDerived (y j) ≫ (DerivedCategory.Q.map (injMap B j))⟦n⟧' := by
  obtain ⟨e, he⟩ := sum_iso B
  obtain ⟨s, y, hy⟩ := hc V hV i n (x ≫ (DerivedCategory.Q.map e.inv)⟦n⟧')
  have hrep (j : J) : ∃ a : DGExt k n (T i) (V j), asDerived a = y j := by
    obtain ⟨M, K, -, -, hK⟩ := hV j
    obtain ⟨a, ha⟩ := hK.legD_surj i n (y j)
    refine ⟨K.legH i n a, ?_⟩
    obtain ⟨b, hb, rfl⟩ := a.exists_rep
    exact ha
  choose a ha using hrep
  refine ⟨s, a, ?_⟩
  have h := congrArg (fun f => f ≫ (DerivedCategory.Q.map e.hom)⟦n⟧') hy
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
    Preadditive.sum_comp] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, he, ha]

/- The condition `CompactOnDiagrams D` implies `Supports D`. -/
theorem supports_of_compact [HasColimitsOfSize.{t, t} A] (hc : CompactOnDiagrams D) :
    Supports D := by
  intro J V U B hV i X s hs n x
  obtain ⟨l, y, hy⟩ := compact_summands D V U B hV hc i n
    (inv (DerivedCategory.Q.map s) ≫ asDerived x)
  let b : DGExt k n X U := ∑ j ∈ l, (pre k s n (V j) (y j)).comp
    (DGExt.mk (B.inj j) (B.d_inj j)) (add_zero n)
  have hb : derivedMap k X U n b = asDerived x := by
    unfold b
    rw [map_sum]
    have he := congrArg (fun f => DerivedCategory.Q.map s ≫ f) hy
    rw [IsIso.hom_inv_id_assoc, Preadditive.comp_sum] at he
    rw [he]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← injMap_class]
    change asDerived (((homClass k s).comp (y j) (zero_add n)).comp (homClass k _) _) = _
    rw [asDerived_post, asDerived_pre, Category.assoc]
  have h0 : derivedMap k X U n (x - b) = 0 := by rw [map_sub, hb]; exact sub_self _
  obtain ⟨X', t, ht, e⟩ := refine_zero (x - b) h0
  rw [map_sub, sub_eq_zero] at e
  refine ⟨X', t, ht, l, fun j => pre k t n (V j) (pre k s n (V j) (y j)), ?_⟩
  rw [e]
  unfold b
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (pre_comp t _ _ _).symm

end Compact

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

end

/-!
## Weighted diagrams on resolutions of a family of complexes

The terms of a replacement need not be K-injective. The test for a weighted colimit can
instead be made in the derived category, or after mapping to K-injective targets by a
quasi-isomorphism. In particular it is unchanged by resolving the original tests.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleAdjoint
open CochainComplex CochainComplex.HomComplex

universe v u w t
attribute [local instance] HasDerivedCategory.standard

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {Q : Type w} [DGCategory k Q]
    {H : EnrichedFunctor (Cochains k) Q (CochainComplex A ℤ)}
    {Y : EnrichedFunctor (Cochains k) Q (RightModule k W)}
    {r : I → W} {T : I → CochainComplex A ℤ} {D : Tests H Y r T}
    {M : RightModule k W} {Z Z' X : CochainComplex A ℤ} (K : Weighted D M Z)
    {i : I} {n : ℤ}

/- The map `K.legD i n` is `K.legH i n` followed by `asDerived`. -/
theorem Weighted.asDerived_legH (a : DGExt k n (rep (r i)) M) :
    asDerived (K.legH i n a) = K.legD i n a := by
  obtain ⟨f, hf, rfl⟩ := a.exists_rep
  rfl

private theorem Weighted.asDerived_along (s : X ⟶ T i) (a : DGExt k n (rep (r i)) M) :
    asDerived (K.along s n a) = DerivedCategory.Q.map s ≫ K.legD i n a := by
  rw [← K.asDerived_legH, ← asDerived_pre]
  rfl

variable {K}

private theorem Weighted.exact_of_derived (h : ∀ i n, Function.Bijective (K.legD i n)) :
    K.Exact where
  inj {i X} s _ n := by
    intro a b hab
    have e := congrArg asDerived hab
    rw [K.asDerived_along, K.asDerived_along, cancel_epi] at e
    exact (h i n).1 e
  lift {i X} s _ n x := by
    obtain ⟨a, ha⟩ := (h i n).2 (inv (DerivedCategory.Q.map s) ≫ asDerived x)
    have hz : derivedMap k X Z n (x - K.along s n a) = 0 := by
      rw [map_sub, sub_eq_zero]
      change asDerived x = asDerived (K.along s n a)
      rw [K.asDerived_along, ha, IsIso.hom_inv_id_assoc]
    obtain ⟨X', t, ht, he⟩ := refine_zero _ hz
    rw [map_sub, sub_eq_zero, ← K.along_pre] at he
    exact ⟨X', t, ht, a, he⟩

/- Exactness of `K` can be tested after a quasi-isomorphism to a K-injective complex. -/
theorem Weighted.exact_of_resolution [Z'.IsKInjective] (e : Z ⟶ Z') [QuasiIso e]
    (h : ∀ i n, Function.Bijective (fun a : DGExt k n (rep (r i)) M =>
      (K.legH i n a).comp (homClass k e) (add_zero n))) : K.Exact := by
  refine Weighted.exact_of_derived fun i n => ?_
  have he : IsIso ((DerivedCategory.Q.map e)⟦n⟧') := inferInstance
  let g := fun a : DerivedCategory.Q.obj (T i) ⟶ (DerivedCategory.Q.obj Z)⟦n⟧ =>
    a ≫ (DerivedCategory.Q.map e)⟦n⟧'
  have hg : Function.Bijective g := ⟨fun _ _ h => (cancel_mono _).1 h,
    fun a => ⟨a ≫ inv ((DerivedCategory.Q.map e)⟦n⟧'), by simp [g]⟩⟩
  apply (Function.Bijective.of_comp_iff' hg _).1
  have eq : g ∘ K.legD i n = asDerived ∘ (fun a : DGExt k n (rep (r i)) M =>
      (K.legH i n a).comp (homClass k e) (add_zero n)) := by
    funext a
    simp only [Function.comp_apply, asDerived_post, K.asDerived_legH, g]
  rw [eq]
  exact (asDerived_surjective n).comp (h i n)

variable (D) [HasColimitsOfSize.{t, t} A]
    [∀ J : Type t, HasColimitsOfShape (Discrete J) (ModuleCat.{v} k)]
    (S : DenseTests H T) (hs : ∀ i, SmallTerms r (rep (r i)))

include S hs in
/- Every weight with small terms has a `KProj` resolution with exact weighted colimit. -/
theorem exists_resolved_weight (ht : ∀ i, (D.repWeighted S i).Exact) (hc : CompactOnDiagrams D)
    (hM : SmallTerms r M) :
    ∃ (N : RightModule k W) (Z : CochainComplex A ℤ) (L : Weighted D N Z)
      (q : DGExt k 0 N M), L.Exact ∧ KProj (R := k) (Reps r) N ∧
        ∀ i n, Function.Bijective (fun a : DGExt k n (rep (r i)) N => a.comp q (add_zero n)) := by
  obtain ⟨N, ⟨-, hp, Z, L, hL⟩, q, hq⟩ := (cellular_weight_closed S hs ht
    (supports_of_compact D hc)).exists_approximation M hM.homology
  exact ⟨N, Z, L, q, hL, hp, hq⟩

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

end
