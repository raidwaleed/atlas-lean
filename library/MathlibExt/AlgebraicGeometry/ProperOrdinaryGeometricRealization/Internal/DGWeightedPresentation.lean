/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGWeightedEvaluation

/-!
# Homogeneous generators and relations for complexes

A shifted cone of an identity represents the choice of a homogeneous morphism and its
prescribed differential. A direct sum gives the corresponding construction for a family.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open CochainComplex CochainComplex.HomComplex

universe v u w t

variable {k : Type v} [CommRing k] {C : Type u} [DGCategory k C]

private structure Disk (X : C) (p : ℤ) (V : C) where
  e : DGHom k p X V
  desc : ∀ {Z : C} {n : ℤ} (a : DGHom k (p + n) X Z) (b : DGHom k (p + 1 + n) X Z),
    ∃ f : DGHom k n V Z, dgComp k e f rfl = a ∧ dgComp k (dgDifferential k p e) f rfl = b
  ext : ∀ {Z : C} {n : ℤ} {f g : DGHom k n V Z}, dgComp k e f rfl = dgComp k e g rfl →
    dgComp k (dgDifferential k p e) f rfl = dgComp k (dgDifferential k p e) g rfl → f = g

private theorem disk_of_cone {X U V : C} (p : ℤ) (K : DGCone (dgId k X) U)
    (S : ObjShift (R := k) U V (-(p + 1)) (p + 1)) : Nonempty (Disk (k := k) X p V) := by
  let e := dgComp k K.j S.b (show -1 + (p + 1) = p by omega)
  have de : dgDifferential k p e = dgComp k K.i S.b (zero_add _) := by
    unfold e
    rw [dgHomComplex_d_dgComp k (show (-1 : ℤ) + 1 = 0 by omega) rfl rfl, K.d_j,
      dgId_dgComp, show ((dgHomComplex k U V).d (p + 1) (p + 1 + 1)).hom S.b = 0 from S.d_b,
      dgComp_zero, smul_zero, add_zero]
  refine ⟨⟨e, ?_, ?_⟩⟩
  · intro Z n a b
    let f := dgComp k K.p a (show 1 + (p + n) = p + 1 + n by omega) +
      dgComp k K.q b (zero_add _)
    refine ⟨dgComp k S.a f (show -(p + 1) + (p + 1 + n) = n by omega), ?_, ?_⟩
    · unfold e
      rw [dgComp_assoc k K.j S.b _ _ rfl (by omega),
        ← dgComp_assoc k S.b S.a f (show p + 1 + -(p + 1) = 0 by omega) _ (by omega),
        S.b_a, dgId_dgComp, dgComp_add, ← dgComp_assoc k K.j K.p a (by omega : -1 + 1 = 0) _
          (by omega), K.j_p, dgId_dgComp, ← dgComp_assoc k K.j K.q b (add_zero _) _ (by omega),
        K.j_q, zero_dgComp, add_zero]
    · rw [de, dgComp_assoc k K.i S.b _ _ rfl (by omega),
        ← dgComp_assoc k S.b S.a f (show p + 1 + -(p + 1) = 0 by omega) _ (by omega),
        S.b_a, dgId_dgComp, dgComp_add, ← dgComp_assoc k K.i K.p a (zero_add _) _ (by omega),
        K.i_p, zero_dgComp, zero_add, ← dgComp_assoc k K.i K.q b (add_zero _) _ (by omega),
        K.i_q, dgId_dgComp]
  · intro Z n f g hf hg
    rw [de, dgComp_assoc k K.i S.b f _ rfl (by omega), dgComp_assoc k K.i S.b g _ rfl
      (by omega)] at hg
    unfold e at hf
    rw [dgComp_assoc k K.j S.b f _ rfl (by omega), dgComp_assoc k K.j S.b g _ rfl (by omega)] at hf
    have h : dgComp k S.b f rfl = dgComp k S.b g rfl := by
      rw [← dgId_dgComp k (dgComp k S.b f rfl), ← dgId_dgComp k (dgComp k S.b g rfl),
        ← K.sum, add_dgComp, add_dgComp, dgComp_assoc k K.p K.j _ _
          (show -1 + (p + 1 + n) = p + n by omega) (by omega),
        dgComp_assoc k K.p K.j (dgComp k S.b g rfl) _ (show -1 + (p + 1 + n) = p + n by omega)
          (by omega), hf, dgComp_assoc k K.q K.i _ _ (zero_add _) (by omega),
        dgComp_assoc k K.q K.i (dgComp k S.b g rfl) _ (zero_add _) (by omega), hg]
    rw [← dgId_dgComp k f, ← dgId_dgComp k g, ← S.a_b,
      dgComp_assoc k S.a S.b f _ rfl (by omega), dgComp_assoc k S.a S.b g _ rfl (by omega), h]

/- `V` is free on elements `e i` of degree `p i` at `X i`. -/
structure Free {I : Type t} (X : I → C) (p : I → ℤ) (V : C) where
  /- The basis elements. -/
  e : ∀ i, DGHom k (p i) (X i) V
  /- A map out of `V` can be prescribed on the `e i` and their differentials. -/
  desc : ∀ {Z : C} {n : ℤ} (a : ∀ i, DGHom k (p i + n) (X i) Z)
    (b : ∀ i, DGHom k (p i + 1 + n) (X i) Z), ∃ f : DGHom k n V Z,
      (∀ i, dgComp k (e i) f rfl = a i) ∧
      (∀ i, dgComp k (dgDifferential k (p i) (e i)) f rfl = b i)
  /- Maps out of `V` are equal if they agree on the `e i` and their differentials. -/
  ext : ∀ {Z : C} {n : ℤ} {f g : DGHom k n V Z},
    (∀ i, dgComp k (e i) f rfl = dgComp k (e i) g rfl) →
    (∀ i, dgComp k (dgDifferential k (p i) (e i)) f rfl =
      dgComp k (dgDifferential k (p i) (e i)) g rfl) → f = g

private theorem free_of_sum {I : Type t} {X U : I → C} {p : I → ℤ} {V : C}
    (S : DGCoproduct (R := k) U V) (K : ∀ i, Disk (k := k) (X i) (p i) (U i)) :
    Nonempty (Free (k := k) X p V) := by
  let e (i : I) := dgComp k (K i).e (S.inj i) (add_zero _)
  have de (i : I) : dgDifferential k (p i) (e i) =
      dgComp k (dgDifferential k (p i) (K i).e) (S.inj i) (add_zero _) := by
    rw [show e i = _ from rfl, dgDifferential_dgComp, S.d_inj, dgComp_zero, smul_zero, add_zero]
  refine ⟨⟨e, ?_, ?_⟩⟩
  · intro Z n a b
    choose f ha hb using fun i => (K i).desc (n := n) (a i) (b i)
    obtain ⟨g, hg⟩ := (S.bij Z n).2 f
    have h (i : I) : dgComp k (S.inj i) g (zero_add _) = f i := congrFun hg i
    refine ⟨g, fun i => ?_, fun i => ?_⟩
    · unfold e
      rw [dgComp_assoc k _ _ _ _ (zero_add _) (by omega), h, ha]
    · rw [de, dgComp_assoc k _ _ _ _ (zero_add _) (by omega), h, hb]
  · intro Z n f g hf hg
    refine (S.bij Z n).1 (funext fun i => (K i).ext ?_ ?_)
    · specialize hf i
      unfold e at hf
      rw [dgComp_assoc k _ _ f _ (zero_add _) (by omega),
        dgComp_assoc k _ _ g _ (zero_add _) (by omega)] at hf
      exact hf
    · specialize hg i
      rw [de, dgComp_assoc k _ _ f _ (zero_add _) (by omega),
        dgComp_assoc k _ _ g _ (zero_add _) (by omega)] at hg
      exact hg

section Quotient

variable {I : Type t} {X : I → C} {p : I → ℤ} {V : C} (F : Free (k := k) X p V)

private theorem Free.closed_desc {Z : C} (a : ∀ i, DGHom k (p i) (X i) Z) :
    ∃ f : DGHom k 0 V Z, dgDifferential k 0 f = 0 ∧
      ∀ i, dgComp k (F.e i) f (add_zero _) = a i := by
  let d (i : I) := dgDifferential k (p i) (a i)
  let transport {X' : C} {m : ℤ} (x : DGHom k m X' Z) := dgComp k x (dgId k Z) rfl
  obtain ⟨f, ha, hb⟩ := F.desc (n := 0) (fun i => transport (a i)) (fun i => transport (d i))
  have untrans {X' : C} {m : ℤ} (x : DGHom k m X' V) (y : DGHom k m X' Z)
      (h : dgComp k x f rfl = transport y) : dgComp k x f (add_zero _) = y := by
    suffices ∀ (l : ℤ) (e : m + 0 = l), dgComp k x f e = dgComp k y (dgId k Z) e by
      rw [this, dgComp_dgId]
    rintro _ rfl
    exact h
  have h (i : I) := untrans (F.e i) (a i) (ha i)
  have hd (i : I) := untrans _ (d i) (hb i)
  have hh {X' : C} {m : ℤ} (x : DGHom k m X' V)
      (hx : dgDifferential k m (dgComp k x f (add_zero _)) =
        dgComp k (dgDifferential k m x) f (add_zero _)) :
      dgComp k x (dgDifferential k 0 f) rfl = dgComp k x (0 : DGHom k (0 + 1) V Z) rfl := by
    rw [dgDifferential_dgComp, add_eq_left] at hx
    rw [dgComp_zero]
    rcases Int.units_eq_one_or m.negOnePow with hs | hs <;>
      simp only [hs, Units.neg_smul, one_smul, neg_eq_zero] at hx <;> exact hx
  refine ⟨f, F.ext (fun i => hh _ ?_) (fun i => hh _ ?_), h⟩
  · rw [h, hd]
  · rw [hd, dgDifferential_dgDifferential, dgDifferential_dgDifferential, zero_dgComp]

/- `Z` is the quotient of `V` by the elements `a i`. -/
structure QuotientBy {I : Type t} {X : I → C} {p : I → ℤ} {V : C}
    (a : ∀ i, DGHom k (p i) (X i) V) (Z : C) where
  /- The quotient map. -/
  π : DGHom k 0 V Z
  /- The projection `π` is closed. -/
  closed : dgDifferential k 0 π = 0
  /- The projection kills the `a i`. -/
  zero : ∀ i, dgComp k (a i) π (add_zero _) = 0
  /- A map that kills the `a i` and their differentials factors through `π`. -/
  desc : ∀ {L : C} {n : ℤ} (b : DGHom k n V L),
    (∀ i, dgComp k (a i) b rfl = 0) →
    (∀ i, dgComp k (dgDifferential k (p i) (a i)) b rfl = 0) →
    ∃ f : DGHom k n Z L, dgComp k π f (zero_add _) = b
  /- Maps out of `Z` are equal if they agree after `π`. -/
  ext : ∀ {L : C} {n : ℤ} {f g : DGHom k n Z L},
    dgComp k π f (zero_add _) = dgComp k π g (zero_add _) → f = g

end Quotient

section Cochains

variable (k : Type v) [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    {I : Type t} (X : I → CochainComplex A ℤ) (p : I → ℤ)

private theorem cochain_disk (L : CochainComplex A ℤ) (n : ℤ) :
    ∃ U, Nonempty (Disk (k := k) L n U) := by
  let K := cochainCone k (𝟙 L)
  have h : DGCone (dgId k L) (mappingCone (𝟙 L)) := by rw [dgId_linearHomComplex]; exact K
  exact ⟨_, disk_of_cone n h (cochainShift k _ (-(n + 1)) (n + 1) (neg_add_cancel _))⟩

/- Free complexes on given generators exist. -/
theorem exists_free [HasColimitsOfShape (Discrete I) A] :
    ∃ V, Nonempty (Free (k := k) X p V) := by
  choose U h using fun i => cochain_disk k (X i) (p i)
  exact ⟨_, free_of_sum (cochainCoproduct k U) fun i => (h i).some⟩

private theorem cokernel_desc {U V Z : CochainComplex A ℤ} (f : U ⟶ V) {n : ℤ}
    (b : DGHom k n V Z) (hb : dgComp k (Cochain.ofHom f : DGHom k 0 U V) b (zero_add _) = 0) :
    ∃ g : DGHom k n (cokernel f) Z, dgComp k
      (Cochain.ofHom (cokernel.π f) : DGHom k 0 V (cokernel f)) g (zero_add _) = b := by
  let E (i : ℤ) := HomologicalComplex.eval A (.up ℤ) i
  have h (i j : ℤ) (hij : i + n = j) : f.f i ≫ (b : Cochain _ _ n).v i j hij = 0 := by
    have e := congrArg (fun z : Cochain U Z n => z.v i j hij) hb
    rw [dgComp_v k _ _ _ i i j (add_zero i) hij, zero_mul, Int.negOnePow_zero, one_smul,
      Cochain.ofHom_v, Cochain.zero_v] at e
    exact e
  let a (i j : ℤ) (hij : i + n = j) := CokernelCofork.IsColimit.desc'
    (isColimitOfHasCokernelOfPreservesColimit (E i) f) ((b : Cochain _ _ n).v i j hij) (h i j hij)
  refine ⟨Cochain.mk fun i j hij => (a i j hij).1, Cochain.ext _ _ fun i j hij => ?_⟩
  rw [dgComp_v k _ _ _ i i j (add_zero i) hij, zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.ofHom_v, Cochain.mk_v]
  exact (a i j hij).2

private theorem cokernel_ext {U V Z : CochainComplex A ℤ} (f : U ⟶ V) {n : ℤ}
    (b b' : DGHom k n (cokernel f) Z) (h : dgComp k
      (Cochain.ofHom (cokernel.π f) : DGHom k 0 V (cokernel f)) b (zero_add _) = dgComp k
      (Cochain.ofHom (cokernel.π f) : DGHom k 0 V (cokernel f)) b' (zero_add _)) : b = b' := by
  refine Cochain.ext _ _ fun i j hij => ?_
  have e := congrArg (fun z : Cochain V Z n => z.v i j hij) h
  simp only [dgComp_v k _ _ _ i i j (add_zero i) hij, zero_mul, Int.negOnePow_zero, one_smul,
    Cochain.ofHom_v] at e
  exact (cancel_epi ((HomologicalComplex.eval A (.up ℤ) i).map (cokernel.π f))).1 e

variable {X p}

/- Quotients of a complex by given elements exist. -/
theorem exists_quotient [HasColimitsOfShape (Discrete I) A] {V : CochainComplex A ℤ}
    (a : ∀ i, DGHom k (p i) (X i) V) : ∃ Z, Nonempty (QuotientBy (X := X) (p := p) a Z) := by
  obtain ⟨U, ⟨F⟩⟩ := exists_free k X p
  obtain ⟨f, hf, h⟩ := F.closed_desc a
  let φ : U ⟶ V := (closedCochainCone f hf).1
  have e : (Cochain.ofHom φ : DGHom k 0 U V) = f :=
    Cocycle.cochain_ofHom_homOf_eq_coe (Cocycle.mk f 1 (by omega)
      ((dgDifferential_linearHomComplex k 0 f).symm.trans hf))
  let π := (Cochain.ofHom (cokernel.π φ) : DGHom k 0 V (cokernel φ))
  have he : dgComp k f π (add_zero 0) = 0 := by
    rw [← e, dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero, one_smul]
    change (Cochain.ofHom φ).comp (Cochain.ofHom (cokernel.π φ)) _ = 0
    rw [← Cochain.ofHom_comp, cokernel.condition, Cochain.ofHom_zero]
  refine ⟨_, ⟨⟨π, ?_, ?_, ?_, fun {_ _ b b'} h => cokernel_ext k φ b b' h⟩⟩⟩
  · rw [dgDifferential_linearHomComplex]; exact δ_ofHom _
  · intro i
    rw [← h, dgComp_assoc k _ f π _ (add_zero _) (by omega), he, dgComp_zero]
  · intro L n b hb hb'
    apply cokernel_desc k φ
    rw [e]
    refine F.ext (fun i => ?_) (fun i => ?_)
    · rw [← dgComp_assoc k (F.e i) f b (add_zero _) _ (by omega), h, hb, dgComp_zero]
    · have hd := congrArg (dgDifferential k (p i)) (h i)
      rw [dgDifferential_dgComp, hf, dgComp_zero, smul_zero, add_zero] at hd
      rw [← dgComp_assoc k _ f b (add_zero _) _ (by omega), hd, hb', dgComp_zero]

end Cochains

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
