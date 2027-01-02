/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGSource.DGFunctorHomComplex
public import MathlibExt.CategoryTheory.DGSource.DGQuasiEquivalence

/-!
# Differential graded categories of homotopies between DG functors

Let `F, G : A ⥤ E` be DG functors.  A homotopy from `F` to `G` consists of closed degree-zero
morphisms `ψ_w : F w ⟶ G w` together with degree `-1` corrections for the naturality squares.
This file packages such homotopies as sections of a DG category over `A`.

The objects of `DGPathData.Obj P` are pairs `(w, ψ)` with `w` an object of `A` and `ψ` a closed
morphism `F w ⟶ G w` satisfying a prescribed predicate.  A morphism of degree `n` from `(w, ψ)` to
`(w', ψ')` is a pair `(b, h)`, where `b : w ⟶ w'` has degree `n` and `h : F w ⟶ G w'` has degree
`n - 1` and lies in a prescribed sub-bimodule.  The differential is
`d (b, h) = (d b, F b ψ' - ψ G b - d h)`, and composition is
`(b, h) (b', h') = (b b', (-1) ^ |b| F b h' + h G b')`.

## Main definitions

* `MathlibExt.DGSource.DGPathData`: two DG functors with a sub-bimodule and a predicate on paths.
* `MathlibExt.DGSource.DGPathData.Obj`: the associated DG category.
* `MathlibExt.DGSource.DGPathData.proj`: its projection to `A`.
* `MathlibExt.DGSource.DGPathData.comap`: base change along a DG functor `A' ⥤ A`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex

namespace MathlibExt.DGSource

universe v u u' w

variable {R : Type v} [CommRing R]

/-- Two DG functors `F, G : A ⥤ E`, a DG sub-bimodule of `E(F -, G -)` and a predicate on closed
degree-zero morphisms `F w ⟶ G w`, such that the naturality defects of the selected morphisms lie
in the sub-bimodule. -/
structure DGPathData (R : Type v) [CommRing R] (A : Type u) (E : Type w)
    [DGCategory R A] [DGCategory R E] where
  /-- The source functor of the homotopies. -/
  F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A E
  /-- The target functor of the homotopies. -/
  G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A E
  /-- The homogeneous parts of the sub-bimodule. -/
  sub (x y : A) (n : ℤ) : Submodule R (DGHom R n (F.obj x) (G.obj y))
  /-- The sub-bimodule is stable under the differential. -/
  sub_d {x y : A} (i j : ℤ) {h : DGHom R i (F.obj x) (G.obj y)} (hh : h ∈ sub x y i) :
    ((dgHomComplex R (F.obj x) (G.obj y)).d i j).hom h ∈ sub x y j
  /-- The sub-bimodule is stable under the left action of `A`. -/
  sub_left {x y z : A} {p q n : ℤ} (e : p + q = n) (b : DGHom R p x y)
    {h : DGHom R q (F.obj y) (G.obj z)} (hh : h ∈ sub y z q) :
    dgComp R (F.dgMap p b) h e ∈ sub x z n
  /-- The sub-bimodule is stable under the right action of `A`. -/
  sub_right {x y z : A} {p q n : ℤ} (e : p + q = n) {h : DGHom R p (F.obj x) (G.obj y)}
    (hh : h ∈ sub x y p) (b : DGHom R q y z) :
    dgComp R h (G.dgMap q b) e ∈ sub x z n
  /-- The predicate selecting the paths. -/
  Good (x : A) (ψ : DGHom R 0 (F.obj x) (G.obj x)) : Prop
  /-- Selected paths are closed. -/
  closed {x : A} {ψ : DGHom R 0 (F.obj x) (G.obj x)} (hψ : Good x ψ) : dgDifferential R 0 ψ = 0
  /-- The naturality defect of two selected paths lies in the sub-bimodule. -/
  defect {x y : A} {ψ : DGHom R 0 (F.obj x) (G.obj x)} {ψ' : DGHom R 0 (F.obj y) (G.obj y)}
    (hψ : Good x ψ) (hψ' : Good y ψ') {n m : ℤ} (e : n + 0 = m) (e' : 0 + n = m)
    (b : DGHom R n x y) :
    dgComp R (F.dgMap n b) ψ' e - dgComp R ψ (G.dgMap n b) e' ∈ sub x y m

namespace DGPathData

variable {A : Type u} {E : Type w} [DGCategory R A] [DGCategory R E] (P : DGPathData R A E)

/-- The objects of the DG category of homotopies: an object of `A` with a selected path. -/
structure Obj where
  /-- The underlying object. -/
  base : A
  /-- The selected closed morphism. -/
  path : DGHom R 0 (P.F.obj base) (P.G.obj base)
  /-- The selected morphism satisfies the predicate. -/
  good : P.Good base path

variable {P}

/-- The path of each object is closed in degree zero. -/
theorem Obj.closed (X : P.Obj) : dgDifferential R 0 X.path = 0 := P.closed X.good

private theorem Obj.d_path (X : P.Obj) (j : ℤ) :
    ((dgHomComplex R (P.F.obj X.base) (P.G.obj X.base)).d 0 j).hom X.path = 0 := by
  by_cases hj : (0 : ℤ) + 1 = j
  · subst hj
    exact X.closed
  · rw [HomologicalComplex.shape _ _ _ hj]
    rfl

/-- The homogeneous morphisms of degree `n`. -/
abbrev HomX (X Y : P.Obj) (n : ℤ) : Type v :=
  DGHom R n X.base Y.base × P.sub X.base Y.base (n - 1)

/-- The differential `(b, h) ↦ (d b, F b ψ' - ψ G b - d h)`. -/
def dMap (X Y : P.Obj) (n : ℤ) : HomX X Y n →ₗ[R] HomX X Y (n + 1) where
  toFun f := (dgDifferential R n f.1,
    ⟨dgComp R (P.F.dgMap n f.1) Y.path (by omega) - dgComp R X.path (P.G.dgMap n f.1) (by omega) -
      ((dgHomComplex R (P.F.obj X.base) (P.G.obj Y.base)).d (n - 1) (n + 1 - 1)).hom f.2.1,
      Submodule.sub_mem _ (P.defect X.good Y.good _ _ f.1) (P.sub_d _ _ f.2.2)⟩)
  map_add' f g := by
    refine Prod.ext (map_add _ _ _) (Subtype.ext ?_)
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, add_dgComp, dgComp_add]
    abel
  map_smul' r f := by
    refine Prod.ext (map_smul _ _ _) (Subtype.ext ?_)
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul, smul_dgComp,
      dgComp_smul, smul_sub, RingHom.id_apply]

/-- On pairs, the first component of `dMap` differentiates the first entry. -/
@[simp]
theorem dMap_fst {X Y : P.Obj} {n : ℤ} (f : HomX X Y n) :
    (dMap X Y n f).1 = dgDifferential R n f.1 := rfl

private theorem dMap_snd {X Y : P.Obj} {n : ℤ} (f : HomX X Y n) :
    ((dMap X Y n f).2 : DGHom R (n + 1 - 1) (P.F.obj X.base) (P.G.obj Y.base)) =
      dgComp R (P.F.dgMap n f.1) Y.path (by omega) -
        dgComp R X.path (P.G.dgMap n f.1) (by omega) -
      ((dgHomComplex R (P.F.obj X.base) (P.G.obj Y.base)).d (n - 1) (n + 1 - 1)).hom f.2.1 := rfl

/-- The differential on pairs of path morphism components squares to zero. -/
theorem dMap_dMap {X Y : P.Obj} (n : ℤ) (f : HomX X Y n) :
    dMap X Y (n + 1) (dMap X Y n f) = 0 := by
  refine Prod.ext (dgDifferential_dgDifferential R f.1) (Subtype.ext ?_)
  rw [dMap_snd, dMap_snd, dMap_fst, map_sub, map_sub,
    dgHomComplex_d_dgComp R (p' := n + 1) (q' := 1) rfl rfl (by omega),
    dgHomComplex_d_dgComp R (p' := 1) (q' := n + 1) rfl rfl (by omega), Y.d_path, X.d_path,
    dgComp_zero, zero_dgComp, ← ModuleCat.comp_apply, d_comp_d, P.F.dgMap_dgDifferential,
    P.G.dgMap_dgDifferential]
  simp

/-- The Hom complex of the DG category of homotopies. -/
def homComplex (X Y : P.Obj) : CochainComplex (ModuleCat.{v} R) ℤ :=
  CochainComplex.of (fun n ↦ ModuleCat.of R (HomX X Y n)) (fun n ↦ ModuleCat.ofHom (dMap X Y n))
    (fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ dMap_dMap n f))

/-- The differential of the path hom-complex in consecutive degrees is `dMap`. -/
theorem homComplex_d (X Y : P.Obj) (n : ℤ) :
    ((homComplex X Y).d n (n + 1)).hom = dMap X Y n := by
  simp only [homComplex, CochainComplex.of_d, ModuleCat.hom_ofHom]

/-- Composition `(b, h) (b', h') = (b b', (-1) ^ |b| F b h' + h G b')`. -/
def comp {X Y Z : P.Obj} (p q n : ℤ) (e : p + q = n) :
    HomX X Y p →ₗ[R] HomX Y Z q →ₗ[R] HomX X Z n :=
  LinearMap.mk₂ R
    (fun f g ↦ (dgComp R f.1 g.1 e,
      ⟨p.negOnePow • dgComp R (P.F.dgMap p f.1) g.2.1 (by omega) +
        dgComp R f.2.1 (P.G.dgMap q g.1) (by omega),
        Submodule.add_mem _ (by
          rw [Units.smul_def]
          exact zsmul_mem (P.sub_left _ _ g.2.2) _) (P.sub_right _ f.2.2 _)⟩))
    (fun f f' g ↦ by
      refine Prod.ext (add_dgComp R _ _ _ _) (Subtype.ext ?_)
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, add_dgComp, smul_add]
      abel)
    (fun r f g ↦ by
      refine Prod.ext (smul_dgComp R _ _ _ _) (Subtype.ext ?_)
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul, smul_dgComp,
        smul_add]
      rw [smul_comm])
    (fun f g g' ↦ by
      refine Prod.ext (dgComp_add R _ _ _ _) (Subtype.ext ?_)
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, dgComp_add, smul_add]
      abel)
    (fun r f g ↦ by
      refine Prod.ext (dgComp_smul R _ _ _ _) (Subtype.ext ?_)
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, map_smul, dgComp_smul,
        smul_add]
      rw [smul_comm])

/-- On pairs, the first component of composition composes the first entries. -/
@[simp]
theorem comp_fst {X Y Z : P.Obj} {p q n : ℤ} (e : p + q = n) (f : HomX X Y p) (g : HomX Y Z q) :
    (comp p q n e f g).1 = dgComp R f.1 g.1 e := rfl

private theorem comp_snd {X Y Z : P.Obj} {p q n : ℤ} (e : p + q = n)
    (f : HomX X Y p) (g : HomX Y Z q) :
    ((comp p q n e f g).2 : DGHom R (n - 1) (P.F.obj X.base) (P.G.obj Z.base)) =
      p.negOnePow • dgComp R (P.F.dgMap p f.1) g.2.1 (by omega) +
        dgComp R f.2.1 (P.G.dgMap q g.1) (by omega) := rfl

attribute [irreducible] comp dMap

/-- The second component of the Leibniz rule, as an identity between homogeneous morphisms. -/
theorem leibniz_aux {x y z x' y' z' : E} {p q n p₀ q₀ n₀ p₁ q₁ n₁ : ℤ} (hp : p₀ + 1 = p₁)
    (hq : q₀ + 1 = q₁) (hn : n₀ + 1 = n₁) (hp' : p₁ = p) (hq' : q₁ = q) (hn' : n₁ = n)
    (e : p + q = n) (a : DGHom R p x y) (c : DGHom R q y z)
    (a' : DGHom R p x' y') (c' : DGHom R q y' z') (ψx : DGHom R 0 x x') (ψy : DGHom R 0 y y')
    (ψz : DGHom R 0 z z') (h : DGHom R p₀ x y') (h' : DGHom R q₀ y z') :
    dgComp R (dgComp R a c e) ψz (by omega : n + 0 = n₁) -
          dgComp R ψx (dgComp R a' c' e) (by omega : 0 + n = n₁) -
        ((dgHomComplex R x z').d n₀ n₁).hom
          (p.negOnePow • dgComp R a h' (by omega) + dgComp R h c' (by omega)) =
      ((p + 1).negOnePow • dgComp R (dgDifferential R p a) h' (by omega) +
        dgComp R (dgComp R a ψy (by omega : p + 0 = p₁) -
          dgComp R ψx a' (by omega : 0 + p = p₁) -
          ((dgHomComplex R x y').d p₀ p₁).hom h) c' (by omega)) +
        p.negOnePow • (p.negOnePow • dgComp R a (dgComp R c ψz (by omega : q + 0 = q₁) -
          dgComp R ψy c' (by omega : 0 + q = q₁) - ((dgHomComplex R y z').d q₀ q₁).hom h')
            (by omega) + dgComp R h (dgDifferential R q c') (by omega)) := by
  subst hp' hq' hn' hp hq hn
  rw [map_add, map_zsmul_unit,
    dgHomComplex_d_dgComp R (p' := p₀ + 1 + 1) (q' := q₀ + 1) rfl rfl rfl,
    dgHomComplex_d_dgComp R (p' := p₀ + 1) (q' := q₀ + 1 + 1) rfl rfl rfl]
  simp only [sub_eq_add_neg, add_dgComp, neg_dgComp, dgComp_add, dgComp_neg, smul_add, smul_neg,
    smul_smul, Int.units_mul_self, one_smul]
  rw [dgComp_assoc R a c ψz e (add_zero _) (by omega),
    dgComp_assoc R ψx a' c' (zero_add _) e (by omega),
    dgComp_assoc R a ψy c' (add_zero _) (zero_add _) (by omega)]
  simp only [Int.negOnePow_succ, Units.neg_smul, neg_neg]
  abel

/-- The homotopy component of composition satisfies the graded Leibniz rule. -/
theorem dMap_comp_snd {X Y Z : P.Obj} {p q n : ℤ} (e : p + q = n) (f : HomX X Y p)
    (g : HomX Y Z q) :
    ((dMap X Z n (comp p q n e f g)).2 : DGHom R (n + 1 - 1) (P.F.obj X.base) (P.G.obj Z.base)) =
      (comp (p + 1) q (n + 1) (by omega) (dMap X Y p f) g).2.1 +
        p.negOnePow • (comp p (q + 1) (n + 1) (by omega) f (dMap Y Z q g)).2.1 := by
  have key := leibniz_aux (R := R) (E := E) (p₀ := p - 1) (q₀ := q - 1) (n₀ := n - 1)
    (p₁ := p + 1 - 1) (q₁ := q + 1 - 1) (n₁ := n + 1 - 1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) e (P.F.dgMap p f.1) (P.F.dgMap q g.1) (P.G.dgMap p f.1)
    (P.G.dgMap q g.1) X.path Y.path Z.path f.2.1 g.2.1
  have h₁ : P.F.dgMap n (comp p q n e f g).1 = dgComp R (P.F.dgMap p f.1) (P.F.dgMap q g.1) e := by
    rw [comp_fst]
    exact P.F.dgMap_dgComp _ _ _
  have h₂ : P.G.dgMap n (comp p q n e f g).1 = dgComp R (P.G.dgMap p f.1) (P.G.dgMap q g.1) e := by
    rw [comp_fst]
    exact P.G.dgMap_dgComp _ _ _
  have h₃ : P.F.dgMap (p + 1) (dMap X Y p f).1 = dgDifferential R p (P.F.dgMap p f.1) := by
    rw [dMap_fst]
    exact P.F.dgMap_dgDifferential _
  have h₄ : P.G.dgMap (q + 1) (dMap Y Z q g).1 = dgDifferential R q (P.G.dgMap q g.1) := by
    rw [dMap_fst]
    exact P.G.dgMap_dgDifferential _
  refine (dMap_snd _).trans (Eq.trans ?_ (key.trans ?_))
  · exact congrArg₂ (· - ·) (congrArg₂ (· - ·) (congrArg (fun t ↦ dgComp R t Z.path _) h₁)
      (congrArg (fun t ↦ dgComp R X.path t _) h₂)) (congrArg _ (comp_snd e f g))
  · refine (congrArg₂ (· + ·) ((comp_snd _ _ _).trans ?_)
      (congrArg (p.negOnePow • ·) ((comp_snd _ _ _).trans ?_))).symm
    · exact congrArg₂ (· + ·) (congrArg (fun t ↦ (p + 1).negOnePow • dgComp R t g.2.1 _) h₃)
        (congrArg (fun t ↦ dgComp R t (P.G.dgMap q g.1) _) (dMap_snd f))
    · exact congrArg₂ (· + ·)
        (congrArg (fun t ↦ p.negOnePow • dgComp R (P.F.dgMap p f.1) t _) (dMap_snd g))
        (congrArg (fun t ↦ dgComp R f.2.1 t _) h₄)

/-- The second component of the associativity law, as an identity between homogeneous
morphisms. -/
theorem assoc_aux {w x y x' y' z' : E} {p q r pq qr n p₀ q₀ r₀ pq₀ qr₀ n₀ : ℤ} (hpq : p + q = pq)
    (hqr : q + r = qr) (hn : p + q + r = n) (hp₀ : p₀ + 1 = p) (hq₀ : q₀ + 1 = q)
    (hr₀ : r₀ + 1 = r) (hpq₀ : pq₀ + 1 = pq) (hqr₀ : qr₀ + 1 = qr) (hn₀ : n₀ + 1 = n)
    (a : DGHom R p w x) (c : DGHom R q x y) (h : DGHom R p₀ w x') (h' : DGHom R q₀ x y')
    (h'' : DGHom R r₀ y z') (c' : DGHom R q x' y') (k' : DGHom R r y' z') :
    pq.negOnePow • dgComp R (dgComp R a c hpq) h'' (by omega : pq + r₀ = n₀) +
        dgComp R (p.negOnePow • dgComp R a h' (by omega : p + q₀ = pq₀) +
          dgComp R h c' (by omega : p₀ + q = pq₀)) k' (by omega : pq₀ + r = n₀) =
      p.negOnePow • dgComp R a (q.negOnePow • dgComp R c h'' (by omega : q + r₀ = qr₀) +
          dgComp R h' k' (by omega : q₀ + r = qr₀)) (by omega : p + qr₀ = n₀) +
        dgComp R h (dgComp R c' k' hqr) (by omega : p₀ + qr = n₀) := by
  rw [add_dgComp, units_smul_dgComp, dgComp_add, dgComp_units_smul, smul_add, smul_smul,
    ← Int.negOnePow_add, hpq, dgComp_assoc R a c h'' hpq (qr := qr₀) (by omega) (by omega),
    dgComp_assoc R a h' k' (pq := pq₀) (qr := qr₀) (by omega) (by omega) (by omega),
    dgComp_assoc R h c' k' (pq := pq₀) (by omega) hqr (by omega)]
  exact (add_assoc (G := DGHom R n₀ w z') _ _ _).symm

/-- Composition of homogeneous morphisms of path objects is associative. -/
theorem comp_comp {W X Y Z : P.Obj} {p q r pq qr n : ℤ} (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : p + q + r = n) (f : HomX W X p) (g : HomX X Y q) (k : HomX Y Z r) :
    comp pq r n (by omega) (comp p q pq hpq f g) k =
      comp p qr n (by omega) f (comp q r qr hqr g k) := by
  have h₁ : P.F.dgMap pq (comp p q pq hpq f g).1 =
      dgComp R (P.F.dgMap p f.1) (P.F.dgMap q g.1) hpq := by
    rw [comp_fst]
    exact P.F.dgMap_dgComp _ _ _
  have h₂ : P.G.dgMap qr (comp q r qr hqr g k).1 =
      dgComp R (P.G.dgMap q g.1) (P.G.dgMap r k.1) hqr := by
    rw [comp_fst]
    exact P.G.dgMap_dgComp _ _ _
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [comp_fst, comp_fst, comp_fst, comp_fst]
    exact dgComp_assoc R f.1 g.1 k.1 hpq hqr hn
  refine Eq.trans ?_ ((assoc_aux (p₀ := p - 1) (q₀ := q - 1) (r₀ := r - 1) (pq₀ := pq - 1)
    (qr₀ := qr - 1) (n₀ := n - 1) hpq hqr hn (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (P.F.dgMap p f.1) (P.F.dgMap q g.1) f.2.1 g.2.1 k.2.1 (P.G.dgMap q g.1)
    (P.G.dgMap r k.1)).trans ?_)
  · exact (comp_snd _ _ _).trans
      (congrArg₂ (· + ·) (congrArg (fun t ↦ pq.negOnePow • dgComp R t k.2.1 _) h₁)
        (congrArg (fun t ↦ dgComp R t (P.G.dgMap r k.1) _) (comp_snd _ _ _)))
  · exact ((comp_snd _ _ _).trans (congrArg₂ (· + ·)
      (congrArg (fun t ↦ p.negOnePow • dgComp R (P.F.dgMap p f.1) t _) (comp_snd _ _ _))
      (congrArg (fun t ↦ dgComp R f.2.1 t _) h₂))).symm

/-- The identity morphism `(1, 0)`. -/
def idHom (X : P.Obj) : HomX X X 0 := (dgId R X.base, 0)

/-- Precomposing a homogeneous path morphism with the identity leaves it unchanged. -/
theorem idHom_comp {X Y : P.Obj} {q : ℤ} (g : HomX X Y q) :
    comp 0 q q (zero_add q) (idHom X) g = g := by
  have h : P.F.dgMap 0 (idHom X).1 = dgId R (P.F.obj X.base) := P.F.dgMap_dgId _
  refine Prod.ext ((comp_fst _ _ _).trans (dgId_dgComp R g.1)) (Subtype.ext ?_)
  rw [comp_snd, h, dgId_dgComp_eq_castDeg, castDeg_self]
  simp [idHom]

/-- Postcomposing a homogeneous path morphism with the identity leaves it unchanged. -/
theorem comp_idHom {X Y : P.Obj} {p : ℤ} (f : HomX X Y p) :
    comp p 0 p (add_zero p) f (idHom Y) = f := by
  have h : P.G.dgMap 0 (idHom Y).1 = dgId R (P.G.obj Y.base) := P.G.dgMap_dgId _
  refine Prod.ext ((comp_fst _ _ _).trans (dgComp_dgId R f.1)) (Subtype.ext ?_)
  rw [comp_snd, h, dgComp_dgId_eq_castDeg, castDeg_self]
  simp [idHom]

/-- The Hom-complex data of the DG category of homotopies. -/
def homComplexData (P : DGPathData R A E) : DGCategoryData R P.Obj where
  hom := homComplex
  comp := comp
  id := idHom
  d_comp {X Y Z p q n} e f g := by
    rw [homComplex_d, homComplex_d, homComplex_d]
    refine Prod.ext ?_ (Subtype.ext (dMap_comp_snd e f g))
    refine (dMap_fst _).trans ((congrArg _ (comp_fst e f g)).trans
      ((dgDifferential_dgComp R f.1 g.1 e).trans ?_))
    exact congrArg₂ (· + ·)
      ((comp_fst _ _ _).trans (congrArg (fun t ↦ dgComp R t g.1 _) (dMap_fst f))).symm
      (congrArg (p.negOnePow • ·)
        ((comp_fst _ _ _).trans (congrArg (fun t ↦ dgComp R f.1 t _) (dMap_fst g))).symm)
  comp_assoc hpq hqr hn f g k := comp_comp hpq hqr hn f g k
  id_comp g := idHom_comp g
  comp_id f := comp_idHom f

/-- The DG category of homotopies. -/
instance Obj.instDGCategory : DGCategory R P.Obj := (homComplexData P).toDGCategory

/-- The first component of a homogeneous morphism. -/
def fst {X Y : P.Obj} {n : ℤ} : DGHom R n X Y →ₗ[R] DGHom R n X.base Y.base :=
  LinearMap.fst R (DGHom R n X.base Y.base) (P.sub X.base Y.base (n - 1))

/-- The second component of a homogeneous morphism. -/
def snd {X Y : P.Obj} {n : ℤ} :
    DGHom R n X Y →ₗ[R] DGHom R (n - 1) (P.F.obj X.base) (P.G.obj Y.base) :=
  (P.sub X.base Y.base (n - 1)).subtype ∘ₗ
    LinearMap.snd R (DGHom R n X.base Y.base) (P.sub X.base Y.base (n - 1))

/-- The second component belongs to the prescribed submodule one degree lower. -/
theorem snd_mem {X Y : P.Obj} {n : ℤ} (f : DGHom R n X Y) :
    snd f ∈ P.sub X.base Y.base (n - 1) := (show HomX X Y n from f).2.2

/-- A homogeneous morphism given by its two components. -/
def homMk (X Y : P.Obj) {n : ℤ} (b : DGHom R n X.base Y.base)
    (h : DGHom R (n - 1) (P.F.obj X.base) (P.G.obj Y.base)) (hh : h ∈ P.sub X.base Y.base (n - 1)) :
    DGHom R n X Y := show HomX X Y n from (b, ⟨h, hh⟩)

/-- The first projection of a morphism built by `homMk` recovers its base morphism. -/
@[simp]
theorem fst_homMk (X Y : P.Obj) {n : ℤ} (b : DGHom R n X.base Y.base) (h) (hh) :
    fst (homMk X Y b h hh) = b := rfl

/-- The second projection of a morphism built by `homMk` recovers its homotopy component. -/
@[simp]
theorem snd_homMk (X Y : P.Obj) {n : ℤ} (b : DGHom R n X.base Y.base) (h) (hh) :
    snd (homMk X Y b h hh) = h := rfl

/-- A homogeneous morphism of path objects is determined by its two components. -/
theorem hom_ext {X Y : P.Obj} {n : ℤ} {f g : DGHom R n X Y} (h₁ : fst f = fst g)
    (h₂ : snd f = snd g) : f = g :=
  Prod.ext h₁ (Subtype.ext h₂)

/-- The first component of the differential is the differential of the base morphism. -/
theorem fst_d {X Y : P.Obj} {n : ℤ} (f : DGHom R n X Y) :
    fst (dgDifferential R n f) = dgDifferential R n (fst f) :=
  (congrArg Prod.fst (LinearMap.congr_fun (homComplex_d X Y n) f)).trans (dMap_fst _)

/-- The second component of the differential is the difference of the two path composites
minus the differential of the homotopy component. -/
theorem snd_d {X Y : P.Obj} {n : ℤ} (f : DGHom R n X Y) :
    snd (dgDifferential R n f) = dgComp R (P.F.dgMap n (fst f)) Y.path (by omega) -
      dgComp R X.path (P.G.dgMap n (fst f)) (by omega) -
      ((dgHomComplex R (P.F.obj X.base) (P.G.obj Y.base)).d (n - 1) (n + 1 - 1)).hom (snd f) :=
  (congrArg (fun t : HomX X Y (n + 1) ↦ t.2.1) (LinearMap.congr_fun (homComplex_d X Y n) f)).trans
    (dMap_snd _)

/-- The first component of a composite is the composite of the base morphisms. -/
theorem fst_comp {X Y Z : P.Obj} {p q n : ℤ} (f : DGHom R p X Y) (g : DGHom R q Y Z)
    (e : p + q = n) : fst (dgComp R f g e) = dgComp R (fst f) (fst g) e :=
  (congrArg Prod.fst ((homComplexData P).dgComp_toDGCategory f g e)).trans (comp_fst e _ _)

/-- In the second component of a composite, the term using the second homotopy carries the
sign given by the degree of the first morphism. The other term uses the first homotopy. -/
theorem snd_comp {X Y Z : P.Obj} {p q n : ℤ} (f : DGHom R p X Y) (g : DGHom R q Y Z)
    (e : p + q = n) : snd (dgComp R f g e) =
      p.negOnePow • dgComp R (P.F.dgMap p (fst f)) (snd g) (by omega) +
        dgComp R (snd f) (P.G.dgMap q (fst g)) (by omega) :=
  (congrArg (fun t : HomX X Z n ↦ t.2.1) ((homComplexData P).dgComp_toDGCategory f g e)).trans
    (comp_snd e _ _)

/-- The base component of an identity is the identity of the base object. -/
theorem fst_dgId (X : P.Obj) : fst (dgId R X) = dgId R X.base :=
  congrArg Prod.fst ((homComplexData P).dgId_toDGCategory X)

/-- The homotopy component of an identity is zero. -/
theorem snd_dgId (X : P.Obj) : snd (dgId R X) = 0 :=
  congrArg (fun t : HomX X X 0 ↦ t.2.1) ((homComplexData P).dgId_toDGCategory X)

variable (P)

/-- The projection of the DG category of homotopies to `A`. -/
def proj : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) P.Obj A :=
  EnrichedFunctor.ofDGMap Obj.base (fun _ ↦ fst) (fun _ f ↦ fst_d f) fst_dgId
    (fun f g e ↦ fst_comp f g e)

@[simp]
private theorem proj_obj (X : P.Obj) : P.proj.obj X = X.base := rfl

/-- The projection to the base takes the first component of each homogeneous morphism. -/
theorem proj_dgMap {X Y : P.Obj} {n : ℤ} (f : DGHom R n X Y) : P.proj.dgMap n f = fst f :=
  EnrichedFunctor.dgMap_ofDGMap _ _ _ _ _ _ _

variable {A' : Type u'} [DGCategory R A']

/-- Base change of the homotopy data along a DG functor. -/
def comap (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A) : DGPathData R A' E where
  F := c.comp _ P.F
  G := c.comp _ P.G
  sub x y n := P.sub (c.obj x) (c.obj y) n
  sub_d i j _ hh := P.sub_d i j hh
  sub_left e b _ hh := by
    rw [EnrichedFunctor.comp_dgMap]
    exact P.sub_left e (c.dgMap _ b) hh
  sub_right e _ hh b := by
    rw [EnrichedFunctor.comp_dgMap]
    exact P.sub_right e hh (c.dgMap _ b)
  Good x ψ := P.Good (c.obj x) ψ
  closed h := P.closed h
  defect hψ hψ' _ _ e e' b := by
    rw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap]
    exact P.defect hψ hψ' e e' (c.dgMap _ b)

/-- The object of the original DG category of homotopies underlying an object of a base change. -/
def comapObj (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    (X : (P.comap c).Obj) : P.Obj := ⟨c.obj X.base, X.path, X.good⟩

/-- The action of the base change functor on homogeneous morphisms. -/
def comapMap (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    {X Y : (P.comap c).Obj} (n : ℤ) :
    DGHom R n X Y →ₗ[R] DGHom R n (P.comapObj c X) (P.comapObj c Y) where
  toFun f := homMk _ _ (c.dgMap n (fst f)) (snd (P := P.comap c) f) (snd_mem (P := P.comap c) f)
  map_add' f g := hom_ext (by simp only [map_add, fst_homMk]) (by simp only [map_add, snd_homMk])
  map_smul' r f := hom_ext (by simp only [map_smul, fst_homMk, RingHom.id_apply])
    (by simp only [map_smul, snd_homMk, RingHom.id_apply])

@[simp]
private theorem fst_comapMap (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    {X Y : (P.comap c).Obj} {n : ℤ} (f : DGHom R n X Y) :
    fst (P.comapMap c n f) = c.dgMap n (fst f) := rfl

@[simp]
private theorem snd_comapMap (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    {X Y : (P.comap c).Obj} {n : ℤ} (f : DGHom R n X Y) :
    snd (P.comapMap c n f) = snd (P := P.comap c) f := rfl

/-- The map from the base change on homogeneous morphisms commutes with the differential. -/
theorem comapMap_d (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    {X Y : (P.comap c).Obj} (n : ℤ) (f : DGHom R n X Y) :
    P.comapMap c (n + 1) (dgDifferential R n f) = dgDifferential R n (P.comapMap c n f) :=
  hom_ext (by rw [fst_comapMap, fst_d, fst_d, fst_comapMap, c.dgMap_dgDifferential]; rfl) (by
    rw [snd_comapMap, snd_d, snd_d, snd_comapMap, fst_comapMap]
    erw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap]
    rfl)

/-- The map from the base change on homogeneous morphisms preserves identities. -/
theorem comapMap_dgId (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    (X : (P.comap c).Obj) : P.comapMap c 0 (dgId R X) = dgId R (P.comapObj c X) :=
  hom_ext (by rw [fst_comapMap, fst_dgId, fst_dgId, c.dgMap_dgId]; rfl)
    (by rw [snd_comapMap, snd_dgId, snd_dgId])

/-- The map from the base change on homogeneous morphisms preserves composition. -/
theorem comapMap_dgComp (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    {X Y Z : (P.comap c).Obj} {p q n : ℤ} (f : DGHom R p X Y) (g : DGHom R q Y Z)
    (e : p + q = n) :
    P.comapMap c n (dgComp R f g e) = dgComp R (P.comapMap c p f) (P.comapMap c q g) e :=
  hom_ext (by rw [fst_comapMap, fst_comp, fst_comp, fst_comapMap, fst_comapMap, c.dgMap_dgComp])
    (by
      rw [snd_comapMap, snd_comp, snd_comp, snd_comapMap, fst_comapMap]
      erw [EnrichedFunctor.comp_dgMap, EnrichedFunctor.comp_dgMap]
      rfl)

/-- The DG functor from the base change to the original DG category of homotopies. -/
def comapFunctor (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) (P.comap c).Obj P.Obj :=
  EnrichedFunctor.ofDGMap (P.comapObj c) (P.comapMap c) (P.comapMap_d c) (P.comapMap_dgId c)
    (P.comapMap_dgComp c)

@[simp]
private theorem comapFunctor_obj (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    (X : (P.comap c).Obj) : (P.comapFunctor c).obj X = P.comapObj c X := rfl

/-- On homogeneous morphisms the base change functor acts by `comapMap`. -/
theorem comapFunctor_dgMap (c : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) A' A)
    {X Y : (P.comap c).Obj} {n : ℤ} (f : DGHom R n X Y) :
    (P.comapFunctor c).dgMap n f = P.comapMap c n f :=
  EnrichedFunctor.dgMap_ofDGMap (P.comapObj c) (P.comapMap c) (P.comapMap_d c) (P.comapMap_dgId c)
    (P.comapMap_dgComp c) n f

end DGPathData

end MathlibExt.DGSource
