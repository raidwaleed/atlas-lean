/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.DGModuleDetection
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import MathlibExt.Algebra.Homology.DerivedCategory.AdaptedClass

/-!
# Evaluation from weighted diagrams of DG objects

A family of objects `T i` in a DG category `C` represents the values of a module functor `Y`
on the objects `r i`. A weighted cocone has a leg from `T i` for each homogeneous map from the
representable of `r i` into the weight. A graded universal property gives an evaluation map for
every homogeneous map from the weight to `Y g`, natural in `g` and commuting with differentials.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGConeShift
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGModuleDetection
open MathlibExt.RightDerivedKInjective (quasiIso_iff_acyclic_mappingCone)
open CochainComplex CochainComplex.HomComplex

universe v u w t

section Evaluation

variable {k : Type v} [CommRing k] {I : Type t} {W : DGCat k}
    {C : Type u} [DGCategory k C] {Q : Type w} [DGCategory k Q]
    (H : EnrichedFunctor (Cochains k) Q C)
    (Y : EnrichedFunctor (Cochains k) Q (RightModule k W))
    (r : I → W) (T : I → C)

/- Maps from `rep (r i)` to `Y.obj g` are maps from `T i` to `H.obj g`, naturally in `g`. -/
structure Tests where
  /- The isomorphism of Hom complexes. -/
  val : ∀ (i : I) (g : Q), dgHomComplex k (rep (r i)) (Y.obj g) ≅ dgHomComplex k (T i) (H.obj g)
  /- The identifications `val` are natural in the test object. -/
  post : ∀ (i : I) {g g' : Q} {p n m : ℤ} (h : p + n = m)
      (a : DGHom k p (rep (r i)) (Y.obj g)) (b : DGHom k n g g'),
    (((val i g').hom).f m).hom (dgComp k a (Y.dgMap n b) h) =
      dgComp k (((val i g).hom.f p).hom a) (H.dgMap n b) h

private theorem transport_apply {K L K' L' : Cochains k} (e : K = K') (e' : L = L')
    {p n m : ℤ} (h : p + n = m) {f : Cochain K L n} {g : Cochain K' L' n}
    (hf : HEq f g) (z : K.X p) :
    ((eqToHom e').f m).hom ((p * n).negOnePow • (f.v p m h).hom z) =
      (p * n).negOnePow • (g.v p m h).hom (((eqToHom e).f p).hom z) := by
  subst K' L'
  rw [eq_of_heq hf]
  rfl

private theorem at_identity {w : W} {M N : RightModule k W} {p n m : ℤ}
    (h : p + n = m) (a : DGHom k p (rep w) M) (b : DGHom k n M N) :
    dgRepresentableHomEquiv k w N.toEnrichedFunctor m (dgComp k a b h) =
      (p * n).negOnePow • ((DGFunctor.dgApp k n (op w) b : Cochain _ _ n).v p m h).hom
        (dgRepresentableHomEquiv k w M.toEnrichedFunctor p a) := by
  rw [dgRepresentableHomEquiv_apply, dgRepresentableHomEquiv_apply, DGFunctor.dgApp_dgComp,
    dgComp_v k _ _ h 0 p m (zero_add p) h]
  rcases Int.units_eq_one_or (p * n).negOnePow with hs | hs <;>
    simp only [hs, Units.neg_smul, one_smul, ModuleCat.hom_neg, LinearMap.neg_apply] <;> rfl

/- The test data given by an equality of Hom complexes. -/
def testsOfValues (hv : ∀ (g : Q) (i : I), (Y.obj g).toEnrichedFunctor.obj (op (r i)) =
    dgHomComplex k (T i) (H.obj g))
    (hp : ∀ (g g' : Q) (n : ℤ) (b : DGHom k n g g') (i : I), HEq
      (DGFunctor.dgApp k n (op (r i)) (Y.dgMap n b)) (dgPostcomp k (op (T i)) n (H.dgMap n b))) :
    Tests H Y r T where
  val i g := dgRepresentableHomIso k (r i) (Y.obj g).toEnrichedFunctor ≪≫ eqToIso (hv g i)
  post i g g' p n m h a b := by
    simp only [Iso.trans_hom, HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      eqToIso.hom]
    rw [dgRepresentableHomIso_hom_f_apply k (r i) (Y.obj g').toEnrichedFunctor
      (dgComp k a (Y.dgMap n b) h),
      dgRepresentableHomIso_hom_f_apply k (r i) (Y.obj g).toEnrichedFunctor a]
    rw [at_identity h a (Y.dgMap n b), transport_apply (hv g i) (hv g' i) h (hp g g' n b i)]
    refine (congrArg (fun z : DGHom k m (T i) (H.obj g') => (p * n).negOnePow • z)
      (dgPostcomp_v k (T i) (H.dgMap n b) p m h
        (((eqToHom (hv g i)).f p).hom (dgRepresentableHomEquiv k (r i)
          (Y.obj g).toEnrichedFunctor p a)))).trans ?_
    rw [smul_smul, Int.units_mul_self, one_smul]

variable {H Y r T} (D : Tests H Y r T)

/- The isomorphism `D.val i g`, in degree `p`. -/
abbrev Tests.ev (i : I) (g : Q) (p : ℤ) := ((D.val i g).hom.f p).hom

/- The maps `D.ev i g` commute with the differential. -/
theorem Tests.d_ev (i : I) (g : Q) {p : ℤ} (a : DGHom k p (rep (r i)) (Y.obj g)) :
    dgDifferential k p (D.ev i g p a) = D.ev i g (p + 1) (dgDifferential k p a) :=
  congrArg (fun f => f.hom a) ((D.val i g).hom.comm p (p + 1))

/- Pairs of homogeneous arrows that give the same precomposition on tests. -/
def Tests.Related {i j : I} {p : ℤ} (u : DGHom k p (rep (r i)) (rep (r j)))
    (v : DGHom k p (T i) (T j)) : Prop :=
  ∀ (g : Q) (n m : ℤ) (h : p + n = m) (b : DGHom k n (rep (r j)) (Y.obj g)),
    D.ev i g m (dgComp k u b h) = dgComp k v (D.ev j g n b) h

variable (M : RightModule k W) (Z : C)

/- A family of maps of degree `n` from the values of `M` at the `r i` to maps out of the `T i`. -/
abbrev Family (r : I → W) (T : I → C) (M : RightModule k W) (Z : C) (n : ℤ) :=
  ∀ (i : I) (p m : ℤ), p + n = m → DGHom k p (rep (r i)) M → DGHom k m (T i) Z

/- The family is additive and compatible with related morphisms. -/
structure Balanced {n : ℤ} (b : Family r T M Z n) : Prop where
  /- The family is additive. -/
  add : ∀ i p m h a a', b i p m h (a + a') = b i p m h a + b i p m h a'
  /- The family is compatible with related morphisms. -/
  rel : ∀ {i j : I} {q : ℤ} {u : DGHom k q (rep (r i)) (rep (r j))}
    {v : DGHom k q (T i) (T j)}, D.Related u v →
    ∀ (p s l m : ℤ) (a : DGHom k p (rep (r j)) M) (h : q + p = s) (h' : p + n = l)
      (e : s + n = m), b i s m e (dgComp k u a h) = dgComp k v (b j p l h' a) (by omega)

/- `Z` is the colimit of the `T i` weighted by `M`. -/
structure Weighted where
  /- The maps given by the elements of `M`. -/
  leg : ∀ (i : I) (p : ℤ), DGHom k p (rep (r i)) M → DGHom k p (T i) Z
  /- The maps `leg i p` commute with the differentials. -/
  d_leg : ∀ i p a, dgDifferential k p (leg i p a) = leg i (p + 1) (dgDifferential k p a)
  /- The maps `leg i p` are additive. -/
  add_leg : ∀ i p a b, leg i p (a + b) = leg i p a + leg i p b
  /- The legs are compatible with related morphisms. -/
  rel_leg : ∀ {i j : I} {q : ℤ} {u : DGHom k q (rep (r i)) (rep (r j))}
    {v : DGHom k q (T i) (T j)}, D.Related u v →
    ∀ (p m : ℤ) (h : q + p = m) (b : DGHom k p (rep (r j)) M),
      leg i m (dgComp k u b h) = dgComp k v (leg j p b) h
  /- Every balanced family is induced by a map out of `Z`. -/
  universal : ∀ {g : C} {n : ℤ} (b : Family r T M g n), Balanced D M g b →
    ∃ f : DGHom k n Z g, ∀ i p m h a, dgComp k (leg i p a) f h = b i p m h a
  /- Maps out of `Z` are equal if they agree on all legs. -/
  ext : ∀ {g : C} {n : ℤ} {f f' : DGHom k n Z g},
    (∀ i p m (h : p + n = m) a, dgComp k (leg i p a) f h = dgComp k (leg i p a) f' h) → f = f'

variable {M Z} {g g' : Q} {n : ℤ}

/- The family given by a morphism from `M` to a test object. -/
def Tests.evaluate (a : DGHom k n M (Y.obj g)) : Family r T M (H.obj g) n :=
  fun i _ m h b => D.ev i g m (dgComp k b a h)

/- The family `D.evaluate a` is balanced. -/
theorem Tests.balanced_evaluate (a : DGHom k n M (Y.obj g)) :
    Balanced D M (H.obj g) (D.evaluate a) where
  add i p m h b b' := by simp only [evaluate, add_dgComp, map_add]
  rel {i j q u v} huv p s l m b h h' e := by
    rw [evaluate, dgComp_assoc k u b a h h' (by omega : q + p + n = m)]
    exact huv g l m _ _

variable {D} (K : Weighted D M Z)

/- The morphism out of the weighted colimit given by a morphism from `M` to a test object. -/
def Weighted.eval (a : DGHom k n M (Y.obj g)) : DGHom k n Z (H.obj g) :=
  (K.universal _ (D.balanced_evaluate a)).choose

/- The universal map followed by `K.eval a` is `D.ev` of the composite with `a`. -/
theorem Weighted.leg_eval (a : DGHom k n M (Y.obj g)) (i : I) (p m : ℤ) (h : p + n = m)
    (b : DGHom k p (rep (r i)) M) :
    dgComp k (K.leg i p b) (K.eval a) h = D.ev i g m (dgComp k b a h) :=
  (K.universal _ (D.balanced_evaluate a)).choose_spec i p m h b

private theorem Weighted.eval_d (a : DGHom k n M (Y.obj g)) :
    K.eval (dgDifferential k n a) = dgDifferential k n (K.eval a) := by
  refine K.ext fun i p m h b => ?_
  obtain rfl : m = p + n + 1 := by omega
  have hh := congrArg (dgDifferential k (p + n)) (K.leg_eval a i p (p + n) rfl b)
  rw [dgDifferential_dgComp, K.d_leg, K.leg_eval, D.d_ev, dgDifferential_dgComp,
    map_add] at hh
  rw [K.leg_eval]
  replace hh := (add_left_cancel hh).symm
  rcases Int.units_eq_one_or p.negOnePow with hp | hp <;>
    simp only [hp, Units.neg_smul, one_smul, map_neg, neg_inj] at hh <;> exact hh

private theorem Weighted.eval_comp {p m : ℤ} (a : DGHom k p M (Y.obj g))
    (b : DGHom k n g g') (h : p + n = m) :
    K.eval (dgComp k a (Y.dgMap n b) h) = dgComp k (K.eval a) (H.dgMap n b) h := by
  refine K.ext fun i q l e t => ?_
  rw [K.leg_eval, ← dgComp_assoc k t a _ rfl h (by omega),
    ← dgComp_assoc k _ (K.eval a) _ rfl h (by omega), K.leg_eval]
  exact D.post i _ _ _

private theorem Weighted.eval_zero : K.eval (0 : DGHom k n M (Y.obj g)) = 0 := by
  refine K.ext fun i p m h b => ?_
  rw [K.leg_eval, dgComp_zero, dgComp_zero, map_zero]

/- If `a` is closed, so is `K.eval a`. -/
theorem Weighted.eval_closed {a : DGHom k n M (Y.obj g)} (h : dgDifferential k n a = 0) :
    dgDifferential k n (K.eval a) = 0 := by
  rw [← K.eval_d, h, K.eval_zero]

/- If `a` followed by `z` is a boundary, the class of `K.eval a` is killed by that of `z`. -/
theorem Weighted.eval_boundary {m : ℤ} {a : DGHom k 0 M (Y.obj g)}
    (ha : dgDifferential k 0 a = 0) (z : DGHom k (m + 1) g g')
    (hz : dgDifferential k (m + 1) z = 0) (b : DGHom k m M (Y.obj g'))
    (hb : dgDifferential k m b = dgComp k a (Y.dgMap (m + 1) z) (zero_add _)) :
    (DGExt.mk (K.eval a) (K.eval_closed ha)).comp
      (DGExt.map H (DGExt.mk z hz)) (zero_add _) = 0 := by
  rw [DGExt.map_mk, DGExt.mk_comp_mk, DGExt.mk_eq_zero_iff_exists rfl]
  exact ⟨K.eval b, by rw [← K.eval_d, hb, K.eval_comp]⟩

end Evaluation

section KInjective

variable {k : Type v} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]

/- A quasi-isomorphism cancels on classes into a K-injective complex. -/
theorem cancel_quasiIso {K L G : CochainComplex A ℤ} [G.IsKInjective]
    (a : DGHom k 0 K L) (ha : dgDifferential k 0 a = 0)
    (hq : QuasiIso (closedCochainCone a ha).1) {n : ℤ} (x : DGExt k n L G)
    (hx : (DGExt.mk a ha).comp x (zero_add n) = 0) : x = 0 := by
  let B := (closedCochainCone a ha).2
  obtain ⟨y, rfl⟩ := B.exists_iota_comp_eq x hx
  obtain ⟨f, hf, rfl⟩ := y.exists_rep
  let z : Cocycle (mappingCone (closedCochainCone a ha).1) G n := Cocycle.mk f (n + 1) rfl
    ((dgDifferential_linearHomComplex k n f).symm.trans hf)
  obtain ⟨w, hw⟩ := CochainComplex.IsKInjective.eq_δ_of_cocycle z
    ((quasiIso_iff_acyclic_mappingCone _).mp hq) (n - 1) (by omega)
  have hy : DGExt.mk f hf = 0 := (DGExt.mk_eq_zero_iff_exists (m := n - 1) (by omega)).2
    ⟨w, (CochainComplex.linearHomComplex_d_hom_apply k _ G (n - 1) n w).trans hw⟩
  rw [hy, DGExt.comp_zero]

end KInjective

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGWeightedEvaluation
