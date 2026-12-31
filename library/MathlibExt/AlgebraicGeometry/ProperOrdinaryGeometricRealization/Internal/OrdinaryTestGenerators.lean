/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OrdinaryTestAction

/-!
# Evaluation of the test action on homogeneous generators

On a generator of a representable module the map induced by precomposition on test Hom complexes
is the action at that generator, including when it is not closed.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
open CochainComplex.HomComplex

universe v u w t

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {C : Type u} [DGCategory k C] {Q : Type w} [DGCategory k Q]
    (H : EnrichedFunctor (Cochains k) Q C)
    (Y : EnrichedFunctor (Cochains k) Q (RightModule k W))
    (r : I → W) (T : I → C)
    (hv : ∀ (g : Q) (i : I), (Y.obj g).toEnrichedFunctor.obj (op (r i)) =
      dgHomComplex k (T i) (H.obj g))
    (hp : ∀ (g g' : Q) (n : ℤ) (b : DGHom k n g g') (i : I), HEq
      (DGFunctor.dgApp k n (op (r i)) (Y.dgMap n b)) (dgPostcomp k (op (T i)) n (H.dgMap n b)))

private theorem homEquiv_pre {X Z : W} {M : RightModule k W} {p n m : ℤ} (h : p + n = m)
    (a : DGHom k p X Z) (b : DGHom k n (rep Z) M) :
    dgRepresentableHomEquiv k X M.toEnrichedFunctor m (dgComp k
      (dgPostcompHom k X Z p a : DGHom k p (rep X) (rep Z)) b h) =
      ((M.toEnrichedFunctor.dgMap p (X := op Z) (Y := op X) a : Cochain _ _ p).v n m
        (by omega)).hom (dgRepresentableHomEquiv k Z M.toEnrichedFunctor n b) := by
  let y := dgRepresentableHomEquiv k Z M.toEnrichedFunctor n b
  have e : (dgRepresentableHomEquiv k Z M.toEnrichedFunctor n).symm y = b :=
    LinearEquiv.symm_apply_apply _ _
  let f := (dgPostcompHom k X Z p a : DGHom k p (rep X) (rep Z))
  have eh : ((DGFunctor.dgApp k p (op X) f : Cochain _ _ p).v 0 p (zero_add p)).hom
      (dgId k X) = a := (dgRepresentableHomEquiv_apply k X _ f).symm.trans
        (dgRepresentableHomEquiv_dgPostcompHom k a)
  have hb := dgApp_dgRepresentableHomEquiv_symm_v k Z M.toEnrichedFunctor y h a
  rw [e] at hb
  rw [dgRepresentableHomEquiv_apply, DGFunctor.dgApp_dgComp,
    dgComp_v k _ _ h 0 p m (zero_add p) h]
  have E : ∀ {A B : ModuleCat.{v} k} (v : ℤˣ) (g : A ⟶ B) (z : A),
      (v • g).hom z = v • g.hom z := by
    intro A B v g z
    rcases Int.units_eq_one_or v with hv | hv <;>
      simp only [hv, Units.neg_smul, one_smul, ModuleCat.hom_neg, LinearMap.neg_apply]
  rw [E, ModuleCat.hom_comp, LinearMap.comp_apply, eh, hb, smul_smul, Int.units_mul_self,
    one_smul]

private theorem val_formula (g : Q) (i : I) (n : ℤ) (b : DGHom k n (rep (r i)) (Y.obj g)) :
    (testsOfValues H Y r T hv hp).ev i g n b = ((eqToHom (hv g i)).f n).hom
      (dgRepresentableHomEquiv k (r i) (Y.obj g).toEnrichedFunctor n b) := by
  simp only [Tests.ev, testsOfValues, Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp,
    LinearMap.comp_apply, eqToIso.hom]
  rw [dgRepresentableHomIso_hom_f_apply k (r i) (Y.obj g).toEnrichedFunctor b]

/- A criterion for morphisms to be related, in terms of the values of the tests. -/
theorem related_iff (i j : I) {p : ℤ} (a : DGHom k p (r i) (r j)) (v : DGHom k p (T i) (T j)) :
    (testsOfValues H Y r T hv hp).Related (i := i) (j := j) (dgPostcompHom k (r i) (r j) p a) v ↔
      ∀ (g : Q) (n m : ℤ) (h : p + n = m) (z : ((Y.obj g).toEnrichedFunctor.obj (op (r j))).X n),
        ((eqToHom (hv g i)).f m).hom
          ((((Y.obj g).toEnrichedFunctor.dgMap p (X := op (r j)) (Y := op (r i)) a :
            Cochain _ _ p).v n m (by omega)).hom z) =
          dgComp k v (((eqToHom (hv g j)).f n).hom z) h := by
  unfold Tests.Related
  constructor
  · intro h g n m e z
    obtain ⟨b, rfl⟩ := (dgRepresentableHomEquiv k (r j) (Y.obj g).toEnrichedFunctor n).surjective z
    have hh := h g n m e b
    rw [val_formula, val_formula, homEquiv_pre e a b] at hh
    exact hh
  · intro h g n m e b
    rw [val_formula, val_formula, homEquiv_pre e a b]
    exact h g n m e _

private theorem change_value {X Y X' Y' : Cochains k} (u : X = X') (v : Y = Y')
    {p n m : ℤ} (h : n + p = m) (a : Cochain X Y p) (b : Cochain X' Y' p)
    (e : HEq a b) (z : X.X n) :
    ((eqToHom v).f m).hom ((a.v n m h).hom z) = (b.v n m h).hom (((eqToHom u).f n).hom z) := by
  subst X' Y'
  rw [eq_of_heq e]
  rfl

/- The action of `a` is `v` if `a` acts on the values as precomposition with `v`. -/
theorem action_eq (S : DenseTests H T) (i j : I) {p : ℤ} (a : DGHom k p (r i) (r j))
    (v : DGHom k p (T i) (T j))
    (h : ∀ g, HEq ((Y.obj g).toEnrichedFunctor.dgMap p (X := op (r j)) (Y := op (r i)) a)
      (dgPrecomp k (H.obj g) p v)) :
    (testsOfValues H Y r T hv hp).action S i j p (dgPostcompHom k (r i) (r j) p a) = v := by
  refine Tests.related_unique (S.split j) (Tests.related_action _ _ _ _ _ _)
    ((related_iff H Y r T hv hp i j a v).2 fun g n m e z => ?_)
  exact (change_value (hv g j) (hv g i) (p := p) (n := n) (m := m) (by omega) _ _ (h g) z).trans
    (dgPrecomp_v k (H.obj g) v n m (by omega) _)

/- If a sum of composites is closed, so is the sum of the composites of the actions. -/
theorem act_sum_closed (S : DenseTests H T) (i j : I) {p : ℤ} {l : ℕ}
    (a : Fin l → DGHom k p (r i) (r j)) (b : Fin l → DGHom k 0 (r j) (r j))
    (g : Fin l → DGHom k p (T i) (T j)) (t : Fin l → DGHom k 0 (T j) (T j))
    (ha : ∀ z, (testsOfValues H Y r T hv hp).action S i j p (dgPostcompHom k _ _ p (a z)) = g z)
    (hb : ∀ z, (testsOfValues H Y r T hv hp).action S j j 0 (dgPostcompHom k _ _ 0 (b z)) = t z)
    (h : dgDifferential k p (∑ z, dgComp k (a z) (b z) (add_zero p)) = 0) :
    dgDifferential k p (∑ z, dgComp k (g z) (t z) (add_zero p)) = 0 := by
  let D := testsOfValues H Y r T hv hp
  let L := D.repWeighted S j
  let f := ∑ z, dgComp k (a z) (b z) (add_zero p)
  have e : L.legHom i p (dgPostcompHom k (r i) (r j) p f) =
      ∑ z, dgComp k (g z) (t z) (add_zero p) := by
    unfold f
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [dgPostcompHom_dgComp, ← ha, ← hb]
    exact Tests.related_unique (S.split j) (D.related_action S _ _ _ _)
      ((D.related_action S i j p _).comp (D.related_action S j j 0 _) (add_zero p))
  rw [← e]
  change dgDifferential k p (L.leg i p _) = 0
  rw [L.d_leg, ← dgPostcompHom_dgDifferential, show dgDifferential k p f = 0 from h,
    map_zero, L.leg_zero]

section Spanning

variable {r T H Y} (D : Tests H Y r T) (S : DenseTests H T) (i j : I)
    {P : Type*} {A : Type*} {n : ℤ}
    (f : P → DGHom k n (r i) (r j)) (s : A → DGHom k 0 (r j) (r j))
    (g : P → DGHom k n (T i) (T j)) (t : A → DGHom k 0 (T j) (T j))

/- Every class from `T i` to `T j` is a finite sum of products of values of `f` and `s`. -/
def Generated : Prop :=
  ∀ y : DGExt k n (T i) (T j), ∃ (l : ℕ) (a : Fin l → P) (b : Fin l → A),
    dgDifferential k n (∑ z, dgComp k (f (a z)) (s (b z)) (add_zero n)) = 0 ∧
      ∃ h, DGExt.mk (∑ z, dgComp k (g (a z)) (t (b z)) (add_zero n)) h = y

/- If the classes from `T i` to `T j` are generated, `legH i n` is surjective. -/
theorem surjective_of_generated
    (hf : ∀ p, D.action S i j n (dgPostcompHom k _ _ n (f p)) = g p)
    (hs : ∀ a, D.action S j j 0 (dgPostcompHom k _ _ 0 (s a)) = t a)
    (h : Generated i j f s g t) : Function.Surjective ((D.repWeighted S j).legH i n) := by
  intro y
  obtain ⟨l, a, b, h₁, h₂, rfl⟩ := h y
  let u := ∑ z, dgComp k (f (a z)) (s (b z)) (add_zero n)
  have hu : dgDifferential k n (dgPostcompHom k (r i) (r j) n u) = 0 := by
    rw [← dgPostcompHom_dgDifferential, show dgDifferential k n u = 0 from h₁, map_zero]
  refine ⟨DGExt.mk _ hu, DGExt.mk_eq_mk_iff.2 ?_⟩
  change (D.repWeighted S j).legHom i n (dgPostcompHom k _ _ n u) -
    (∑ z, dgComp k (g (a z)) (t (b z)) (add_zero n)) ∈ _
  suffices e : (D.repWeighted S j).legHom i n (dgPostcompHom k _ _ n u) =
      ∑ z, dgComp k (g (a z)) (t (b z)) (add_zero n) by rw [e, sub_self]; exact zero_mem _
  unfold u
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [dgPostcompHom_dgComp, ← hf, ← hs]
  exact Tests.related_unique (S.split j) (D.related_action S _ _ _ _)
    ((D.related_action S i j n _).comp (D.related_action S j j 0 _) (add_zero n))

end Spanning

end MathlibExt.AlgebraicGeometry.OrdinaryRealization.Internal.OrdinaryTestAction
