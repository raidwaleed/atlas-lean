/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGHomCohomology
public import MathlibExt.CategoryTheory.DGModuleCone
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGCellularAdjoints

/-!
# Cones and shifts of cochain complexes and of DG modules

The mapping cone of a map of cochain complexes is a strict cone in the DG category of cochain
complexes, and the cone of a map of right DG modules is a strict cone in the DG category of right
DG modules. A DG functor can be shifted: conjugating its action by closed invertible morphisms of
degree `n` gives a DG functor which is its shift in the DG category of DG functors.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGCellularAdjoints
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex

universe v u u₁ u₂

section Cochain

variable (R : Type v) [CommRing R] {A : Type u} [Category.{v} A] [Preadditive A] [Linear R A]
  [HasBinaryBiproducts A]

/- The mapping cone of a map of cochain complexes, as a strict cone in the DG category of cochain
complexes. The projection onto the source carries a sign. -/
def cochainCone {K L : CochainComplex A ℤ} (φ : K ⟶ L) :
    DGCone (R := R) (C := CochainComplex A ℤ) (Cochain.ofHom φ : DGHom R 0 K L)
      (mappingCone φ) where
  i := (Cochain.ofHom (mappingCone.inr φ) : DGHom R 0 L (mappingCone φ))
  j := (mappingCone.inl φ : DGHom R (-1) K (mappingCone φ))
  p := (-(mappingCone.fst φ).1 : Cochain _ _ 1)
  q := (mappingCone.snd φ : DGHom R 0 (mappingCone φ) L)
  i_q := by
    rw [dgComp_linearHomComplex, dgId_linearHomComplex]
    simp
  j_p := by
    rw [dgComp_linearHomComplex, dgId_linearHomComplex]
    simp
  i_p := by
    rw [dgComp_linearHomComplex]
    simp
  j_q := by
    rw [dgComp_linearHomComplex]
    simp
  sum := by
    rw [dgComp_linearHomComplex, dgComp_linearHomComplex, dgId_linearHomComplex]
    simpa using mappingCone.id φ
  d_i := by
    rw [dgDifferential_linearHomComplex]
    exact δ_ofHom _
  d_p := by
    rw [dgDifferential_linearHomComplex]
    simp
  d_j := by
    rw [dgComp_linearHomComplex]
    refine (CochainComplex.linearHomComplex_d_hom_apply R K (mappingCone φ) (-1) 0
      (mappingCone.inl φ)).trans ?_
    simp
  d_q := by
    rw [dgDifferential_linearHomComplex, dgComp_linearHomComplex]
    simp

end Cochain

section Functor

variable {R : Type v} [CommRing R] {C : Type v} {D : Type u₂} [DGCategory R C] [DGCategory R D]

/- A natural family of morphisms of degree `n`, as a morphism of DG functors. -/
def homOfNatural {F G : DGFunctor R C D} {n : ℤ}
    (η : ∀ x, DGHom R n (F.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj x))
    (h : DGFunctor.IsNatural η) : DGHom R n F G :=
  (DGFunctor.dgHomEquiv R F G n).symm ⟨η, DGFunctor.mem_natTransSubmodule.2 h⟩

/- The component of `homOfNatural η h` at `x` is `η x`. -/
@[simp]
theorem dgApp_homOfNatural {F G : DGFunctor R C D} {n : ℤ}
    (η : ∀ x, DGHom R n (F.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj x))
    (h : DGFunctor.IsNatural η) (x : C) : DGFunctor.dgApp R n x (homOfNatural η h) = η x :=
  DGFunctor.dgApp_dgHomEquiv_symm_apply R _ x

private theorem dgApp_d {F G : DGFunctor R C D} {n m : ℤ} (η : DGHom R n F G) (x : C) :
    DGFunctor.dgApp R m x (((dgHomComplex R F G).d n m).hom η) =
      ((dgHomComplex R (F.toEnrichedFunctor.obj x) (G.toEnrichedFunctor.obj x)).d n m).hom
        (DGFunctor.dgApp R n x η) := by
  by_cases h : n + 1 = m
  · subst h
    exact DGFunctor.dgApp_dgDifferential R η x
  · rw [(dgHomComplex R F G).shape _ _ h, (dgHomComplex R _ _).shape _ _ h]
    simp

/- An object `T` with a closed invertible morphism of degree `n` to `M`. -/
structure ObjShift (M T : D) (n n' : ℤ) where
  /- The morphism of degree `n`. -/
  a : DGHom R n T M
  /- Its inverse. -/
  b : DGHom R n' M T
  /- The two degrees are opposite. -/
  add : n + n' = 0
  /- The morphism `a` followed by `b` is the identity. -/
  a_b : dgComp R a b add = dgId R T
  /- The morphism `b` followed by `a` is the identity. -/
  b_a : dgComp R b a (by omega) = dgId R M
  /- The morphism `a` is closed. -/
  d_a : dgDifferential R n a = 0
  /- The morphism `b` is closed. -/
  d_b : dgDifferential R n' b = 0

/- The class of a strict shift. -/
def ObjShift.toDGShift {M T : D} {n n' : ℤ} (S : ObjShift (R := R) M T n n') :
    DGShift (R := R) M T n n' S.add where
  hom := DGExt.mk S.a S.d_a
  inv := DGExt.mk S.b S.d_b
  hom_inv := by
    rw [DGExt.mk_comp_mk, DGExt.id]
    congr 1
    exact S.a_b
  inv_hom := by
    rw [DGExt.mk_comp_mk, DGExt.id]
    congr 1
    exact S.b_a

section Shift

variable (F : DGFunctor R C D) {T : C → D} {n n' : ℤ}
  (S : ∀ x, ObjShift (R := R) (F.toEnrichedFunctor.obj x) (T x) n n')

/- The action of a homogeneous morphism on the shift of a DG functor. -/
def shiftAction (x y : C) (p : ℤ) : DGHom R p x y →ₗ[R] DGHom R p (T x) (T y) where
  toFun f := (p * n).negOnePow • dgComp R (S x).a
    (dgComp R (F.toEnrichedFunctor.dgMap p f) (S y).b rfl) (by have := (S x).add; omega)
  map_add' f g := by rw [map_add, add_dgComp, dgComp_add, smul_add]
  map_smul' r f := by
    rw [map_smul, smul_dgComp, dgComp_smul, RingHom.id_apply, smul_comm]

private theorem shiftAction_apply {x y : C} {p m : ℤ} (f : DGHom R p x y) (h₁ : p + n' = m)
    (h₂ : n + m = p) : shiftAction F S x y p f = (p * n).negOnePow • dgComp R (S x).a
      (dgComp R (F.toEnrichedFunctor.dgMap p f) (S y).b h₁) h₂ := by
  subst h₁
  rfl

/- The shift of a DG functor. -/
def shiftFunctor : DGFunctor R C D :=
  ⟨EnrichedFunctor.ofDGMap T (fun {x y} p => shiftAction F S x y p)
  (fun {x y} p f => by
    have hn := (S x).add
    rw [shiftAction_apply F S _ (show p + 1 + n' = p + n' + 1 by omega) (by omega),
      shiftAction_apply F S f rfl (by omega), map_zsmul_unit, dgDifferential_dgComp, (S x).d_a,
      zero_dgComp, zero_add, dgDifferential_dgComp, (S y).d_b, dgComp_zero, smul_zero, add_zero,
      F.toEnrichedFunctor.dgMap_dgDifferential, smul_smul, ← Int.negOnePow_add]
    congr 2
    ring_nf)
  (fun x => by
    have hn := (S x).add
    rw [shiftAction_apply F S _ (zero_add n') hn, F.toEnrichedFunctor.dgMap_dgId, dgId_dgComp,
      (S x).a_b, zero_mul, Int.negOnePow_zero, one_smul])
  (fun {x y z p q m} f g h => by
    have hn := (S x).add
    subst h
    rw [shiftAction_apply F S (dgComp R f g rfl) (show p + q + n' = p + (q + n') by omega)
        (by omega),
      shiftAction_apply F S f rfl (by omega), shiftAction_apply F S g rfl (by omega),
      units_smul_dgComp, dgComp_units_smul, smul_smul, ← Int.negOnePow_add, ← add_mul,
      dgComp_assoc R (S x).a _ _ (by omega) (show p + n' + q = p + (q + n') by omega) (by omega),
      dgComp_assoc R (F.toEnrichedFunctor.dgMap p f) (S y).b _ rfl
        (show n' + q = q + n' by omega) (by omega),
      ← dgComp_assoc R (S y).b (S y).a _ (show n' + n = 0 by omega) (by omega) (by omega),
      (S y).b_a, dgId_dgComp, F.toEnrichedFunctor.dgMap_dgComp,
      dgComp_assoc R (F.toEnrichedFunctor.dgMap p f) (F.toEnrichedFunctor.dgMap q g) (S z).b rfl rfl
        (by omega)])⟩

private theorem shiftFunctor_dgMap {x y : C} {p m : ℤ} (f : DGHom R p x y) (h₁ : p + n' = m)
    (h₂ : n + m = p) : (shiftFunctor F S).toEnrichedFunctor.dgMap p f =
      (p * n).negOnePow • dgComp R (S x).a
        (dgComp R (F.toEnrichedFunctor.dgMap p f) (S y).b h₁) h₂ := by
  refine Eq.trans ?_ (shiftAction_apply F S f h₁ h₂)
  unfold shiftFunctor
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

/- The shift of a DG functor is a shift in the DG category of DG functors. -/
def functorShift (hn : n + n' = 0) : ObjShift (R := R) F (shiftFunctor F S) n n' where
  a := homOfNatural (fun x => (S x).a) (by
    rw [DGFunctor.isNatural_iff]
    intro x y p f
    rw [shiftFunctor_dgMap F S f rfl (by omega), units_smul_dgComp,
      dgComp_assoc R (S x).a _ _ (by omega) (show p + n' + n = p by omega) (by omega),
      dgComp_assoc R _ (S y).b (S y).a rfl (show n' + n = 0 by omega) (by omega), (S y).b_a,
      dgComp_dgId])
  b := homOfNatural (fun x => (S x).b) (by
    rw [DGFunctor.isNatural_iff]
    intro x y p f
    rw [shiftFunctor_dgMap F S f rfl (by omega), dgComp_units_smul, smul_smul,
      ← Int.negOnePow_add, ← mul_add, show n' + n = 0 by omega, mul_zero, Int.negOnePow_zero,
      one_smul, ← dgComp_assoc R (S x).b (S x).a _ (show n' + n = 0 by omega) (by omega) (by omega),
      (S x).b_a, dgId_dgComp])
  add := hn
  a_b := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural, DGFunctor.dgApp_dgId]
    exact (S x).a_b
  b_a := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural, DGFunctor.dgApp_dgId]
    exact (S x).b_a
  d_a := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgDifferential, dgApp_homOfNatural, map_zero]
    exact (S x).d_a
  d_b := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgDifferential, dgApp_homOfNatural, map_zero]
    exact (S x).d_b

end Shift

section Assoc

variable {X₀ X₁ X₂ X₃ X₄ X₅ : D}

private theorem dgComp_assoc₅ {a b c d e bc abc de n cd cde bcde : ℤ} (u : DGHom R a X₀ X₁)
    (s : DGHom R b X₁ X₂) (w : DGHom R c X₂ X₃) (v : DGHom R d X₃ X₄) (t : DGHom R e X₄ X₅)
    (h1 : b + c = bc) (h2 : a + bc = abc) (h3 : d + e = de) (h4 : abc + de = n) (h5 : c + d = cd)
    (h6 : cd + e = cde) (h7 : b + cde = bcde) (h8 : a + bcde = n) :
    dgComp R (dgComp R u (dgComp R s w h1) h2) (dgComp R v t h3) h4 =
      dgComp R u (dgComp R s (dgComp R (dgComp R w v h5) t h6) h7) h8 := by
  rw [dgComp_assoc R u (dgComp R s w h1) (dgComp R v t h3) h2 (show bc + de = bcde by omega)
      (by omega), dgComp_assoc R s w (dgComp R v t h3) h1 (show c + de = cde by omega) (by omega),
    ← dgComp_assoc R w v t h5 h3 (by omega)]

end Assoc

section Cone

variable {F G : DGFunctor R C D} (φ : DGHom R 0 F G) {Z : C → D}
  (K : ∀ x, DGCone (DGFunctor.dgApp R 0 x φ) (Z x))

private theorem dgMap_comp_dgApp {x y : C} {p : ℤ} (f : DGHom R p x y) :
    dgComp R (F.toEnrichedFunctor.dgMap p f) (DGFunctor.dgApp R 0 y φ) (add_zero p) =
      dgComp R (DGFunctor.dgApp R 0 x φ) (G.toEnrichedFunctor.dgMap p f) (zero_add p) := by
  have h := DGFunctor.dgComp_dgMap_dgApp R φ f (add_zero p) (zero_add p)
  rwa [mul_zero, Int.negOnePow_zero, one_smul] at h

/- The action of a homogeneous morphism on a pointwise cone. -/
def coneMap (x y : C) (p : ℤ) : DGHom R p x y →ₗ[R] DGHom R p (Z x) (Z y) where
  toFun f := p.negOnePow • dgComp R (K x).p
      (dgComp R (F.toEnrichedFunctor.dgMap p f) (K y).j rfl) (by omega) +
    dgComp R (K x).q (dgComp R (G.toEnrichedFunctor.dgMap p f) (K y).i (add_zero p)) (zero_add p)
  map_add' f g := by
    simp only [map_add, add_dgComp, dgComp_add, smul_add]
    abel
  map_smul' r f := by
    simp only [map_smul, smul_dgComp, dgComp_smul, RingHom.id_apply, smul_add, smul_comm r]

private theorem coneMap_apply {x y : C} {p m : ℤ} (f : DGHom R p x y) (h₁ : p + -1 = m)
    (h₂ : 1 + m = p) :
    coneMap φ K x y p f = p.negOnePow • dgComp R (K x).p
        (dgComp R (F.toEnrichedFunctor.dgMap p f) (K y).j h₁) h₂ +
      dgComp R (K x).q (dgComp R (G.toEnrichedFunctor.dgMap p f) (K y).i (add_zero p))
        (zero_add p) := by
  subst h₁
  rfl

/- The map of cones `coneMap` commutes with the differential. -/
theorem coneMap_d {x y : C} (p : ℤ) (f : DGHom R p x y) :
    coneMap φ K x y (p + 1) (dgDifferential R p f) = dgDifferential R p (coneMap φ K x y p f) := by
  obtain ⟨m, hm⟩ : ∃ m, p + -1 = m := ⟨_, rfl⟩
  have e₁ : dgDifferential R m (dgComp R (F.toEnrichedFunctor.dgMap p f) (K y).j hm) =
      dgComp R (F.toEnrichedFunctor.dgMap (p + 1) (dgDifferential R p f)) (K y).j (by omega) +
        p.negOnePow • dgComp R (F.toEnrichedFunctor.dgMap p f)
          (dgComp R (DGFunctor.dgApp R 0 y φ) (K y).i (add_zero 0)) (by omega) := by
    refine (dgHomComplex_d_dgComp R (rfl : p + 1 = p + 1) (show (-1 : ℤ) + 1 = 0 by omega)
      (rfl : m + 1 = m + 1) _ _ hm).trans ?_
    rw [(K y).d_j, F.toEnrichedFunctor.dgMap_dgDifferential]
  have e₂ : dgDifferential R p (dgComp R (K x).p
      (dgComp R (F.toEnrichedFunctor.dgMap p f) (K y).j hm) (by omega)) =
      -dgComp R (K x).p (dgDifferential R m
        (dgComp R (F.toEnrichedFunctor.dgMap p f) (K y).j hm)) (by omega) := by
    rw [dgDifferential_dgComp, (K x).d_p, zero_dgComp, zero_add, Int.negOnePow_one, Units.neg_smul,
      one_smul]
  have e₃ : dgDifferential R p (dgComp R (K x).q
      (dgComp R (G.toEnrichedFunctor.dgMap p f) (K y).i (add_zero p)) (zero_add p)) =
      dgComp R (K x).p (dgComp R (F.toEnrichedFunctor.dgMap p f)
          (dgComp R (DGFunctor.dgApp R 0 y φ) (K y).i (add_zero 0))
            (show p + 0 = m + 1 by omega)) (by omega) +
        dgComp R (K x).q (dgComp R (G.toEnrichedFunctor.dgMap (p + 1) (dgDifferential R p f))
          (K y).i (add_zero (p + 1))) (zero_add (p + 1)) := by
    rw [dgDifferential_dgComp, (K x).d_q, Int.negOnePow_zero, one_smul, dgDifferential_dgComp,
      (K y).d_i, dgComp_zero, smul_zero, add_zero, G.toEnrichedFunctor.dgMap_dgDifferential,
      dgComp_assoc R (K x).p _ _ (add_zero 1) (show 0 + p = m + 1 by omega) (by omega),
      ← dgComp_assoc R (DGFunctor.dgApp R 0 x φ) _ (K y).i (zero_add p) (add_zero p) (by omega),
      ← dgMap_comp_dgApp φ f,
      dgComp_assoc R _ (DGFunctor.dgApp R 0 y φ) (K y).i (add_zero p) (add_zero 0) (by omega)]
  rw [e₁, dgComp_add, dgComp_units_smul] at e₂
  have e₄ := congrArg₂ (fun s t => p.negOnePow • s + t) e₂ e₃
  have key {M : Type v} [AddCommGroup M] (A B C : M) :
      (p + 1).negOnePow • A + C = p.negOnePow • -(A + p.negOnePow • B) + (B + C) := by
    rw [smul_neg, smul_add, smul_smul, Int.units_mul_self, one_smul, Int.negOnePow_succ,
      Units.neg_smul]
    abel
  rw [coneMap_apply φ K _ (show p + 1 + -1 = m + 1 by omega) (by omega)]
  refine (key _ _ _).trans (e₄.symm.trans ?_)
  rw [coneMap_apply φ K f hm (by omega), map_add, map_zsmul_unit]

/- The map of cones induced by an identity is the identity. -/
theorem coneMap_id (x : C) : coneMap φ K x x 0 (dgId R x) = dgId R (Z x) := by
  rw [coneMap_apply φ K _ (zero_add (-1)) (by omega), F.toEnrichedFunctor.dgMap_dgId,
    G.toEnrichedFunctor.dgMap_dgId, dgId_dgComp, dgId_dgComp, Int.negOnePow_zero, one_smul,
    (K x).sum]

/- The map of cones induced by a composite is the composite of the maps of cones. -/
theorem coneMap_comp {x y z : C} {p q n : ℤ} (f : DGHom R p x y) (g : DGHom R q y z)
    (h : p + q = n) : coneMap φ K x z n (dgComp R f g h) =
      dgComp R (coneMap φ K x y p f) (coneMap φ K y z q g) h := by
  subst h
  rw [coneMap_apply φ K (dgComp R f g rfl) (show p + q + -1 = p + (q + -1) by omega) (by omega),
    coneMap_apply φ K f rfl (by omega), coneMap_apply φ K g rfl (by omega), add_dgComp, dgComp_add,
    dgComp_add]
  simp only [units_smul_dgComp, dgComp_units_smul]
  rw [dgComp_assoc₅ (K x).p _ (K y).j (K y).p _ rfl (by omega) (by omega) rfl
      (show (-1 : ℤ) + 1 = 0 by omega) (zero_add (q + -1)) rfl (by omega),
    dgComp_assoc₅ (K x).p _ (K y).j (K y).q _ rfl (by omega) (zero_add q) rfl (add_zero (-1))
      (show -1 + q = q + -1 by omega) rfl (by omega),
    dgComp_assoc₅ (K x).q _ (K y).i (K y).p _ (add_zero p) (zero_add p) (by omega) rfl
      (zero_add 1) (show 1 + (q + -1) = q by omega) rfl (zero_add _),
    dgComp_assoc₅ (K x).q _ (K y).i (K y).q _ (add_zero p) (zero_add p) (zero_add q) rfl
      (add_zero 0) (zero_add q) rfl (zero_add _), (K y).j_p, (K y).j_q, (K y).i_p, (K y).i_q]
  simp only [zero_dgComp, dgComp_zero, smul_zero, add_zero, zero_add, dgId_dgComp]
  rw [smul_smul, ← Int.negOnePow_add, add_comm q p, F.toEnrichedFunctor.dgMap_dgComp,
    G.toEnrichedFunctor.dgMap_dgComp, dgComp_assoc R _ _ (K z).j rfl rfl (by omega),
    dgComp_assoc R _ _ (K z).i rfl (add_zero q) (by omega)]

private theorem i_comp_coneMap {x y : C} {p : ℤ} (f : DGHom R p x y) :
    dgComp R (K x).i (coneMap φ K x y p f) (zero_add p) =
      dgComp R (G.toEnrichedFunctor.dgMap p f) (K y).i (add_zero p) := by
  rw [coneMap_apply φ K f rfl (by omega), dgComp_add, dgComp_units_smul,
    ← dgComp_assoc R (K x).i (K x).p _ (zero_add 1) (by omega) (by omega), (K x).i_p,
    ← dgComp_assoc R (K x).i (K x).q _ (add_zero 0) (by omega) (by omega), (K x).i_q,
    zero_dgComp, smul_zero, zero_add, dgId_dgComp]

private theorem j_comp_coneMap {x y : C} {p : ℤ} (f : DGHom R p x y) :
    dgComp R (K x).j (coneMap φ K x y p f) (add_comm (-1) p) =
      p.negOnePow • dgComp R (F.toEnrichedFunctor.dgMap p f) (K y).j rfl := by
  rw [coneMap_apply φ K f rfl (by omega), dgComp_add, dgComp_units_smul,
    ← dgComp_assoc R (K x).j (K x).p _ (show (-1 : ℤ) + 1 = 0 by omega) (by omega) (by omega),
    (K x).j_p, ← dgComp_assoc R (K x).j (K x).q _ (add_zero (-1)) (by omega) (by omega),
    (K x).j_q, zero_dgComp, add_zero, dgId_dgComp]

private theorem coneMap_comp_p {x y : C} {p : ℤ} (f : DGHom R p x y) :
    dgComp R (coneMap φ K x y p f) (K y).p rfl =
      p.negOnePow • dgComp R (K x).p (F.toEnrichedFunctor.dgMap p f) (add_comm 1 p) := by
  rw [coneMap_apply φ K f rfl (by omega), add_dgComp, units_smul_dgComp,
    dgComp_assoc R (K x).p _ (K y).p (by omega) (show p + -1 + 1 = p by omega) (by omega),
    dgComp_assoc R _ (K y).j (K y).p rfl (show (-1 : ℤ) + 1 = 0 by omega) (by omega),
    (K y).j_p, dgComp_dgId,
    dgComp_assoc R (K x).q _ (K y).p (zero_add p) rfl (by omega),
    dgComp_assoc R _ (K y).i (K y).p (add_zero p) (zero_add 1) (by omega), (K y).i_p,
    dgComp_zero, dgComp_zero, add_zero]

private theorem coneMap_comp_q {x y : C} {p : ℤ} (f : DGHom R p x y) :
    dgComp R (coneMap φ K x y p f) (K y).q (add_zero p) =
      dgComp R (K x).q (G.toEnrichedFunctor.dgMap p f) (zero_add p) := by
  rw [coneMap_apply φ K f rfl (by omega), add_dgComp, units_smul_dgComp,
    dgComp_assoc R (K x).p _ (K y).q (by omega) (add_zero (p + -1)) (by omega),
    dgComp_assoc R _ (K y).j (K y).q rfl (add_zero (-1)) (by omega), (K y).j_q, dgComp_zero,
    dgComp_zero, smul_zero, zero_add,
    dgComp_assoc R (K x).q _ (K y).q (zero_add p) (add_zero p) (by omega),
    dgComp_assoc R _ (K y).i (K y).q (add_zero p) (add_zero 0) (by omega), (K y).i_q, dgComp_dgId]

/- The pointwise cone of a closed morphism of DG functors. -/
def coneFunctor : DGFunctor R C D :=
  ⟨EnrichedFunctor.ofDGMap Z (fun {x y} p => coneMap φ K x y p) (fun p f => coneMap_d φ K p f)
    (coneMap_id φ K) (fun f g h => coneMap_comp φ K f g h)⟩

private theorem coneFunctor_dgMap {x y : C} {p : ℤ} (f : DGHom R p x y) :
    (coneFunctor φ K).toEnrichedFunctor.dgMap p f = coneMap φ K x y p f :=
  EnrichedFunctor.dgMap_ofDGMap Z (fun {x y} p => coneMap φ K x y p) (fun p f => coneMap_d φ K p f)
    (coneMap_id φ K) (fun f g h => coneMap_comp φ K f g h) p f

/- The pointwise cone is a strict cone in the DG category of DG functors. -/
def functorCone : DGCone φ (coneFunctor φ K) where
  i := homOfNatural (fun x => (K x).i) (DGFunctor.isNatural_def.2 fun x y p m f h₁ h₂ => by
    obtain rfl : p = m := by omega
    refine (i_comp_coneMap φ K f).symm.trans ?_
    rw [mul_zero, Int.negOnePow_zero, one_smul, coneFunctor_dgMap])
  j := homOfNatural (fun x => (K x).j) (DGFunctor.isNatural_iff.2 fun x y p f => by
    have h := congrArg (p.negOnePow • ·) (j_comp_coneMap φ K f)
    simp only [smul_smul, Int.units_mul_self, one_smul] at h
    refine h.symm.trans ?_
    rw [mul_neg_one, Int.negOnePow_neg, coneFunctor_dgMap])
  p := homOfNatural (fun x => (K x).p) (DGFunctor.isNatural_iff.2 fun x y p f => by
    rw [mul_one, coneFunctor_dgMap]
    exact coneMap_comp_p φ K f)
  q := homOfNatural (fun x => (K x).q) (DGFunctor.isNatural_def.2 fun x y p m f h₁ h₂ => by
    obtain rfl : p = m := by omega
    rw [mul_zero, Int.negOnePow_zero, one_smul, coneFunctor_dgMap]
    exact coneMap_comp_q φ K f)
  i_q := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural, DGFunctor.dgApp_dgId]
    exact (K x).i_q
  j_p := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural, DGFunctor.dgApp_dgId]
    exact (K x).j_p
  i_p := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural, map_zero]
    exact (K x).i_p
  j_q := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural, map_zero]
    exact (K x).j_q
  sum := DGFunctor.dgHom_ext R fun x => by
    rw [map_add, DGFunctor.dgApp_dgComp, DGFunctor.dgApp_dgComp, dgApp_homOfNatural,
      dgApp_homOfNatural, dgApp_homOfNatural, dgApp_homOfNatural, DGFunctor.dgApp_dgId]
    exact (K x).sum
  d_i := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgDifferential, dgApp_homOfNatural, map_zero]
    exact (K x).d_i
  d_p := DGFunctor.dgHom_ext R fun x => by
    rw [DGFunctor.dgApp_dgDifferential, dgApp_homOfNatural, map_zero]
    exact (K x).d_p
  d_j := DGFunctor.dgHom_ext R fun x => by
    rw [dgApp_d, DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural]
    exact (K x).d_j
  d_q := DGFunctor.dgHom_ext R fun x => by
    refine (DGFunctor.dgApp_dgDifferential R _ x).trans ?_
    rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural]
    exact (K x).d_q

end Cone

section Coproduct

/- `S` is a direct sum of the family `M` in a DG category: closed inclusions of degree zero,
through which morphisms of every degree out of `S` are families of morphisms. -/
structure DGCoproduct {ι : Type*} (M : ι → D) (S : D) where
  /- The inclusions. -/
  inj : ∀ i, DGHom R 0 (M i) S
  /- The inclusions are closed. -/
  d_inj : ∀ i, dgDifferential R 0 (inj i) = 0
  /- Morphisms out of `S` are families of morphisms out of the `M i`. -/
  bij : ∀ (z : D) (n : ℤ),
    Function.Bijective (fun (x : DGHom R n S z) (i : ι) => dgComp R (inj i) x (zero_add n))

namespace DGCoproduct

variable {ι : Type*} {M : ι → D} {S : D} (K : DGCoproduct (R := R) M S)

/- Morphisms out of a coproduct are equal if they agree on the summands. -/
theorem hom_ext {z : D} {n : ℤ} {x y : DGHom R n S z}
    (h : ∀ i, dgComp R (K.inj i) x (zero_add n) = dgComp R (K.inj i) y (zero_add n)) : x = y :=
  (K.bij z n).1 (funext h)

/- The morphism out of a direct sum with given components. -/
def desc {z : D} {n : ℤ} (y : ∀ i, DGHom R n (M i) z) : DGHom R n S z := ((K.bij z n).2 y).choose

/- The inclusion of a summand followed by `K.desc y` is the component of `y`. -/
theorem inj_desc {z : D} {n : ℤ} (y : ∀ i, DGHom R n (M i) z) (i : ι) :
    dgComp R (K.inj i) (K.desc y) (zero_add n) = y i :=
  congrFun ((K.bij z n).2 y).choose_spec i

/- Restriction to a summand commutes with the differential. -/
theorem inj_d {z : D} {n : ℤ} (x : DGHom R n S z) (i : ι) :
    dgComp R (K.inj i) (dgDifferential R n x) (zero_add (n + 1)) =
      dgDifferential R n (dgComp R (K.inj i) x (zero_add n)) := by
  rw [dgDifferential_dgComp, K.d_inj, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]

/- Classes of closed morphisms out of a direct sum are families of classes. -/
theorem bijective_dgExt (z : D) (n : ℤ) : Function.Bijective
    (fun (x : DGExt R n S z) (i : ι) => (DGExt.mk (K.inj i) (K.d_inj i)).comp x (zero_add n)) := by
  constructor
  · intro x x' h
    rw [← sub_eq_zero]
    obtain ⟨f, hf, hx⟩ := (x - x').exists_rep
    have h' (i : ι) : (DGExt.mk (K.inj i) (K.d_inj i)).comp (DGExt.mk f hf) (zero_add n) = 0 := by
      rw [hx, DGExt.comp_sub, sub_eq_zero]
      exact congrFun h i
    rw [← hx]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    choose w hw using fun i => (DGExt.mk_eq_zero_iff_exists rfl).1 (h' i)
    refine (DGExt.mk_eq_zero_iff_exists rfl).2 ⟨K.desc w, K.hom_ext fun i => ?_⟩
    refine (K.inj_d (K.desc w) i).trans ?_
    rw [K.inj_desc]
    exact hw i
  · intro y
    choose f hf hy using fun i => (y i).exists_rep
    refine ⟨DGExt.mk (K.desc f) (K.hom_ext fun i => ?_), funext fun i => ?_⟩
    · rw [K.inj_d, K.inj_desc, hf, dgComp_zero]
    · change (DGExt.mk (K.inj i) _).comp (DGExt.mk (K.desc f) _) _ = y i
      rw [DGExt.mk_comp_mk, ← hy i]
      congr 1
      exact K.inj_desc f i

end DGCoproduct

variable {ι : Type*} (F : ι → DGFunctor R C D) {S : C → D}
  (K : ∀ x, DGCoproduct (R := R) (fun i => (F i).toEnrichedFunctor.obj x) (S x))

/- The action of a homogeneous morphism on a pointwise direct sum. -/
def sumMap (x y : C) (p : ℤ) : DGHom R p x y →ₗ[R] DGHom R p (S x) (S y) where
  toFun f := (K x).desc fun i =>
    dgComp R ((F i).toEnrichedFunctor.dgMap p f) ((K y).inj i) (add_zero p)
  map_add' f g := (K x).hom_ext fun i => by
    rw [dgComp_add, (K x).inj_desc, (K x).inj_desc, (K x).inj_desc, map_add, add_dgComp]
  map_smul' r f := (K x).hom_ext fun i => by
    rw [RingHom.id_apply, dgComp_smul, (K x).inj_desc, (K x).inj_desc, map_smul, smul_dgComp]

private theorem inj_sumMap {x y : C} {p : ℤ} (f : DGHom R p x y) (i : ι) :
    dgComp R ((K x).inj i) (sumMap F K x y p f) (zero_add p) =
      dgComp R ((F i).toEnrichedFunctor.dgMap p f) ((K y).inj i) (add_zero p) :=
  (K x).inj_desc _ i

/- The pointwise direct sum of a family of DG functors. -/
def sumFunctor : DGFunctor R C D :=
  ⟨EnrichedFunctor.ofDGMap S (fun {x y} p => sumMap F K x y p)
    (fun {x y} p f => (K x).hom_ext fun i => by
      rw [(K x).inj_d, inj_sumMap, inj_sumMap, dgDifferential_dgComp, (K y).d_inj, dgComp_zero,
        smul_zero, add_zero, (F i).toEnrichedFunctor.dgMap_dgDifferential])
    (fun x => (K x).hom_ext fun i => by
      rw [inj_sumMap, (F i).toEnrichedFunctor.dgMap_dgId, dgId_dgComp, dgComp_dgId])
    (fun {x y z p q n} f g h => (K x).hom_ext fun i => by
      rw [inj_sumMap, ← dgComp_assoc R ((K x).inj i) _ _ (zero_add p) h (by omega), inj_sumMap,
        dgComp_assoc R _ ((K y).inj i) _ (add_zero p) (zero_add q) (by omega), inj_sumMap,
        ← dgComp_assoc R _ _ ((K z).inj i) h (add_zero q) (by omega),
        (F i).toEnrichedFunctor.dgMap_dgComp])⟩

private theorem sumFunctor_dgMap {x y : C} {p : ℤ} (f : DGHom R p x y) :
    (sumFunctor F K).toEnrichedFunctor.dgMap p f = sumMap F K x y p f := by
  unfold sumFunctor
  generalize_proofs
  apply EnrichedFunctor.dgMap_ofDGMap <;> assumption

/- The pointwise direct sum is a direct sum in the DG category of DG functors. -/
def functorSum : DGCoproduct (R := R) F (sumFunctor F K) where
  inj i := homOfNatural (fun x => (K x).inj i) (DGFunctor.isNatural_def.2 fun x y p m f h₁ h₂ => by
    obtain rfl : p = m := by omega
    rw [mul_zero, Int.negOnePow_zero, one_smul, sumFunctor_dgMap]
    exact (inj_sumMap F K f i).symm)
  d_inj i := DGFunctor.dgHom_ext R fun x => by
    refine (DGFunctor.dgApp_dgDifferential R _ x).trans ?_
    rw [dgApp_homOfNatural, map_zero]
    exact (K x).d_inj i
  bij G n := by
    constructor
    · intro a b h
      refine DGFunctor.dgHom_ext R fun x => (K x).hom_ext fun i => ?_
      have h' := congrArg (DGFunctor.dgApp R n x) (congrFun h i)
      simpa only [DGFunctor.dgApp_dgComp, dgApp_homOfNatural] using h'
    · intro y
      refine ⟨homOfNatural (fun x => (K x).desc fun i => DGFunctor.dgApp R n x (y i))
        (DGFunctor.isNatural_def.2 fun x z p m f h₁ h₂ => ?_), funext fun i => ?_⟩
      · rw [sumFunctor_dgMap]
        refine (K x).hom_ext fun i => ?_
        change dgComp R ((K x).inj i) (dgComp R (sumMap F K x z p f) _ h₁) _ =
          dgComp R ((K x).inj i) (_ • dgComp R _ _ h₂) _
        rw [← dgComp_assoc R ((K x).inj i) _ _ (zero_add p) h₁ (by omega), inj_sumMap,
          dgComp_assoc R _ ((K z).inj i) _ (add_zero p) (zero_add n) (by omega),
          (K z).inj_desc, dgComp_units_smul,
          ← dgComp_assoc R ((K x).inj i) _ _ (zero_add n) h₂ (by omega), (K x).inj_desc]
        exact DGFunctor.dgComp_dgMap_dgApp R (y i) f h₁ h₂
      · refine DGFunctor.dgHom_ext R fun x => ?_
        rw [DGFunctor.dgApp_dgComp, dgApp_homOfNatural, dgApp_homOfNatural]
        exact (K x).inj_desc _ i

end Coproduct

end Functor

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift

end
