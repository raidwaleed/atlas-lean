/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.CosimplicialDGMappingModels
import Mathlib.Algebra.Module.Shrink
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Logic.Small.Set
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.AlgebraicTopology.SimplexCategory.Reedy
import MathlibExt.CategoryTheory.DGFrameMappingKan
import MathlibExt.CategoryTheory.Reedy.BoundaryLifting
import MathlibExt.CategoryTheory.Reedy.FactorizationCorners

/-!
# Cosimplicial resolutions of small DG categories

We factor a DG functor by adding objects and homogeneous morphisms with prescribed images and
compatible differentials. To keep the resulting category small, its morphisms are joint values
of well-typed expressions in all interpretations, rather than arbitrary families of morphisms.
Without the differential-lifting generators, the same construction gives colimits of DG categories.
Reedy factorization then resolves a constant diagram; the direct slice consists of the proper
injective maps into the simplex.

## References

* [B. Toën and M. Vaquié, *Moduli of objects in dg-categories*, §3.1][toenVaquie0503269v5]
-/

noncomputable section

namespace DGCosimplicialResolution

open CategoryTheory Limits MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGFibrations
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels

universe u v

private theorem comp_apply {k : Type u} [CommRing k] {A B C : DGCat k} (f : A ⟶ B) (g : B ⟶ C)
    {x y : A} {n : ℤ} (a : DGHom k n x y) : (f ≫ g).dgMap n a = g.dgMap n (f.dgMap n a) :=
  EnrichedFunctor.comp_dgMap f g a

/-! ## Homogeneous expressions with fixed object labels -/

private inductive Term (k O : Type u) (G B : O → O → ℤ → Type u) : O → O → ℤ → Type u
  | var {x y n} (a : G x y n) : Term k O G B x y n
  | zero {x y n} : Term k O G B x y n
  | add {x y n} (a b : Term k O G B x y n) : Term k O G B x y n
  | smul {x y n} (r : k) (a : Term k O G B x y n) : Term k O G B x y n
  | id (x) : Term k O G B x x 0
  | comp {x y z p q n} (h : p + q = n) (a : Term k O G B x y p) (b : Term k O G B y z q) :
      Term k O G B x z n
  | d {x y p} (q) (a : Term k O G B x y p) : Term k O G B x y q
  | fill {x y n} (b : B x y n) (a : Term k O G B x y (n + 1)) : Term k O G B x y n

private structure Model {k O : Type u} [CommRing k] (G B : O → O → ℤ → Type u) where
  cat : DGCat k
  obj : O → cat
  var {x y n} : G x y n → DGHom k n (obj x) (obj y)
  fill {x y n} : B x y n → DGHom k (n + 1) (obj x) (obj y) → DGHom k n (obj x) (obj y)

namespace Model

variable {k O : Type u} [CommRing k] {G B : O → O → ℤ → Type u}

private def run (s : Model (k := k) G B) : ∀ {x y n}, Term k O G B x y n →
    DGHom k n (s.obj x) (s.obj y)
  | _, _, _, .var a => s.var a
  | _, _, _, .zero => 0
  | _, _, _, .add a b => s.run a + s.run b
  | _, _, _, .smul r a => r • s.run a
  | _, _, _, .id x => dgId k (s.obj x)
  | _, _, _, .comp h a b => dgComp k (s.run a) (s.run b) h
  | _, _, _, .d q a => (dgHomComplex k _ _).d _ q (s.run a)
  | _, _, _, .fill b a => s.fill b (s.run a)

variable {I : Type v} (M : I → Model (k := k) G B)

private def values {x y n} (t : Term k O G B x y n) := fun i => (M i).run t

private def range (x y : O) (n : ℤ) : Submodule k ((i : I) → DGHom k n ((M i).obj x) ((M i).obj y))
    where
  carrier := Set.range (values M (x := x) (y := y) (n := n))
  zero_mem' := ⟨.zero, rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.add a b, ha ▸ hb ▸ rfl⟩
  smul_mem' := fun r _ ⟨a, ha⟩ => ⟨.smul r a, ha ▸ rfl⟩

private instance smallRange (x y : O) (n : ℤ) : Small.{u} (range M x y n) :=
  inferInstanceAs (Small.{u} (Set.range (values M (x := x) (y := y) (n := n))))

private abbrev Piece (x y : O) (n : ℤ) := Shrink.{u} (range M x y n)
private abbrev iso (x y : O) (n : ℤ) : Piece M x y n ≃ₗ[k] range M x y n := Shrink.linearEquiv k _
private def ev (i : I) {x y : O} (n : ℤ) :
    Piece M x y n →ₗ[k] DGHom k n ((M i).obj x) ((M i).obj y) :=
  (LinearMap.proj i).comp ((range M x y n).subtype.comp (iso M x y n).toLinearMap)

private theorem ext_ev {x y n} {a b : Piece M x y n} (h : ∀ i, ev M i n a = ev M i n b) : a = b :=
  (iso M x y n).injective (Subtype.ext (funext h))

private def term {x y n} (t : Term k O G B x y n) : Piece M x y n :=
  (iso M x y n).symm ⟨values M t, t, rfl⟩

@[local simp] private theorem ev_term (i : I) {x y n} (t : Term k O G B x y n) :
    ev M i n (term M t) = (M i).run t := by
  change ((iso M x y n) ((iso M x y n).symm _)).val i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def repr {x y n} (a : Piece M x y n) := ((iso M x y n a).property).choose

@[local simp] private theorem run_repr (i : I) {x y n} (a : Piece M x y n) :
    (M i).run (repr M a) = ev M i n a := congrFun ((iso M x y n a).property.choose_spec) i

private def diff {x y : O} (p q : ℤ) : Piece M x y p →ₗ[k] Piece M x y q where
  toFun a := term M (.d q (repr M a))
  map_add' a b := ext_ev M fun i => by simp [run]
  map_smul' r a := ext_ev M fun i => by simp [run]

@[local simp] private theorem ev_diff (i : I) {x y p q} (a : Piece M x y p) :
    ev M i q (diff M p q a) = (dgHomComplex k _ _).d p q (ev M i p a) := by simp [diff, run]

private abbrev complex (x y : O) : Cochains k where
  X n := ModuleCat.of k (Piece M x y n)
  d p q := ModuleCat.ofHom (diff M p q)
  shape p q h := ModuleCat.hom_ext (LinearMap.ext fun a => ext_ev M fun i => by
    change ev M i q (diff M p q a) = ev M i q 0
    rw [ev_diff, (dgHomComplex k _ _).shape p q h, map_zero]; rfl)
  d_comp_d' p q n _ _ := ModuleCat.hom_ext (LinearMap.ext fun a => ext_ev M fun i => by
    change ev M i n (diff M q n (diff M p q a)) = ev M i n 0
    rw [ev_diff, ev_diff, map_zero]; exact d_d_apply p q n _)

private def product {x y z : O} {p q n : ℤ} (h : p + q = n) :
    Piece M x y p →ₗ[k] Piece M y z q →ₗ[k] Piece M x z n :=
  LinearMap.mk₂ k (fun a b => term M (.comp h (repr M a) (repr M b)))
    (fun a a' b => ext_ev M fun i => by simp [run])
    (fun r a b => ext_ev M fun i => by simp [run])
    (fun a b b' => ext_ev M fun i => by simp [run])
    (fun r a b => ext_ev M fun i => by simp [run])

@[local simp] private theorem ev_product (i : I) {x y z p q n} (h : p + q = n)
    (a : Piece M x y p) (b : Piece M y z q) :
    ev M i n (product M h a b) = dgComp k (ev M i p a) (ev M i q b) h := by simp [product, run]

private def data : DGCategoryData k O where
  hom := complex M
  comp _ _ _ h := product M h
  id x := term M (.id x)
  d_comp h a b := ext_ev M fun i => by
    change ev M i _ (diff M _ _ (product M h a b)) = ev M i _ (_ + _ • _)
    simp only [ev_diff, ev_product, map_add, Units.smul_def, map_zsmul, ModuleCat.hom_ofHom]
    exact dgDifferential_dgComp k _ _ h
  comp_assoc hpq hqr h a b c := ext_ev M fun i => by
    simp only [ev_product]; exact dgComp_assoc k _ _ _ hpq hqr h
  id_comp a := ext_ev M fun i => by simp [run]
  comp_id a := ext_ev M fun i => by simp [run]

private def category : DGCat k where
  carrier := O
  dg := (data M).toDGCategory

private def projection (i : I) : category M ⟶ (M i).cat :=
  EnrichedFunctor.ofDGMap (C := category M) (D := (M i).cat) (M i).obj (fun n => ev M i n)
    (fun _ _ => ev_diff M i _) (fun x =>
      (congrArg (ev M i 0) ((data M).dgId_toDGCategory x)).trans (ev_term M i (.id x)))
    (fun a b h => (congrArg (ev M i _) ((data M).dgComp_toDGCategory a b h)).trans
      (ev_product M i h a b))

private theorem project_apply (i : I) {x y : (category M).carrier} {n} (a : DGHom k n x y) :
    (projection M i).dgMap n a = ev M i n a := EnrichedFunctor.dgMap_apply _ a

private def generic : Model (k := k) G B where
  cat := category M
  obj := id
  var a := term M (.var a)
  fill b a := term M (.fill b (repr M a))

private theorem apply_run (S : Model (k := k) G B) (D : DGCat k) (f : S.cat ⟶ D)
    (o : O → D) (v : ∀ {x y n}, G x y n → DGHom k n (o x) (o y))
    (l : ∀ {x y n}, B x y n → DGHom k (n + 1) (o x) (o y) → DGHom k n (o x) (o y))
    (ho : f.obj ∘ S.obj = o)
    (hv : ∀ {x y n} (a : G x y n), f.dgMap n (S.var a) ≍ v a)
    (hf : ∀ {x y n} (b : B x y n) (a : DGHom k (n + 1) (S.obj x) (S.obj y))
      (a' : DGHom k (n + 1) (o x) (o y)), f.dgMap _ a ≍ a' →
      f.dgMap n (S.fill b a) ≍ l b a') {x y n} (t : Term k O G B x y n) :
    f.dgMap n (S.run t) ≍ (Model.mk D o v l).run t := by
  subst o
  induction t with
  | var a => exact hv a
  | zero => exact heq_of_eq (map_zero _)
  | add a b ha hb => exact heq_of_eq ((map_add _ _ _).trans (congrArg₂ (· + ·) ha.eq hb.eq))
  | smul r a ha => exact heq_of_eq ((map_smul _ r _).trans (congrArg (r • ·) ha.eq))
  | id x => exact heq_of_eq (f.dgMap_dgId _)
  | comp h a b ha hb => exact heq_of_eq ((f.dgMap_dgComp _ _ h).trans
      (congrArg₂ (fun c d => dgComp k c d h) ha.eq hb.eq))
  | @d x y p q a ha => exact heq_of_eq ((f.dgMap_d p q _).trans (congrArg _ ha.eq))
  | fill b a ha => exact hf b _ _ ha

private theorem map_run {S N : Model (k := k) G B} (f : S.cat ⟶ N.cat)
    (ho : f.obj ∘ S.obj = N.obj)
    (hv : ∀ {x y n} (a : G x y n), f.dgMap n (S.var a) ≍ N.var a)
    (hf : ∀ {x y n} (b : B x y n) (a : DGHom k (n + 1) (S.obj x) (S.obj y))
      (a' : DGHom k (n + 1) (N.obj x) (N.obj y)), f.dgMap _ a ≍ a' →
      f.dgMap n (S.fill b a) ≍ N.fill b a') {x y n} (t : Term k O G B x y n) :
    f.dgMap n (S.run t) ≍ N.run t := by
  cases N
  exact apply_run S _ f _ _ _ ho hv hf t

private theorem run_generic {x y n} (t : Term k O G B x y n) : (generic M).run t = term M t :=
  ext_ev M fun i => ((project_apply M i _).symm.trans (eq_of_heq (map_run (S := generic M)
    (N := M i) (projection M i) rfl (fun a => heq_of_eq ((project_apply M i _).trans
      (ev_term M i (.var a)))) (fun b a _ ha => heq_of_eq ((project_apply M i _).trans
      ((ev_term M i (.fill b (repr M a))).trans (congrArg ((M i).fill b)
        ((run_repr M i a).trans ((project_apply M i a).symm.trans ha.eq)))))) t))).trans
    (ev_term M i t).symm

private theorem run_repr_generic {x y n} (a : Piece M x y n) : (generic M).run (repr M a) = a := by
  rw [run_generic]
  exact ext_ev M fun i => (ev_term M i _).trans (run_repr M i a)

private theorem ext_hev {x y x' y' : O} {n : ℤ} (hx : x = x') (hy : y = y')
    {a : Piece M x y n} {b : Piece M x' y' n} (h : ∀ i, ev M i n a ≍ ev M i n b) : a ≍ b := by
  subst x' y'
  exact heq_of_eq (ext_ev M fun i => (h i).eq)

private theorem into_ext {C : DGCat k} {f g : C ⟶ category M} (ho : ∀ x, f.obj x = g.obj x)
    (he : ∀ i, f ≫ projection M i = g ≫ projection M i) : f = g :=
  dgFunctor_ext ho fun x y n a => ext_hev M (ho x) (ho y) fun i => by
    exact (heq_of_eq (((comp_apply f _ a).trans (project_apply M i _)).symm)).trans
      ((dgMap_heq_of_eq (he i) a).trans
        (heq_of_eq ((comp_apply g _ a).trans (project_apply M i _))))

private def fromGenerators {C : DGCat k} (o : C → O)
    (v : ∀ {x y : C} {n}, DGHom k n x y → G (o x) (o y) n)
    (add : ∀ i {x y n} (a b : DGHom k n x y), (M i).var (v (a + b)) = (M i).var (v a) +
      (M i).var (v b)) (smul : ∀ i {x y n} (r : k) (a : DGHom k n x y),
      (M i).var (v (r • a)) = r • (M i).var (v a))
    (d : ∀ i {x y n} (a : DGHom k n x y), (M i).var (v (dgDifferential k n a)) =
      dgDifferential k n ((M i).var (v a)))
    (unit : ∀ i x, (M i).var (v (dgId k x)) = dgId k ((M i).obj (o x)))
    (mul : ∀ i {x y z p q n} (a : DGHom k p x y) (b : DGHom k q y z) (h : p + q = n),
      (M i).var (v (dgComp k a b h)) = dgComp k ((M i).var (v a)) ((M i).var (v b)) h) :
    C ⟶ category M :=
  EnrichedFunctor.ofDGMap (D := category M) o (fun {x y} n => {
    toFun := fun a => term M (.var (v a))
    map_add' := fun a b => ext_ev M fun i => (ev_term M i (.var (v (a + b)))).trans
      ((add i a b).trans ((congrArg₂ (· + ·) (ev_term M i (.var (v a))).symm
        (ev_term M i (.var (v b))).symm).trans ((ev M i n).map_add _ _).symm))
    map_smul' := fun r a => ext_ev M fun i => (ev_term M i (.var (v (r • a)))).trans
      ((smul i r a).trans ((congrArg (r • ·) (ev_term M i (.var (v a))).symm).trans
        ((ev M i n).map_smul r _).symm)) })
    (fun n a => ext_ev M fun i => by
      change ev M i _ (term M (.var (v (dgDifferential k n a)))) = ev M i _ (diff M _ _ _)
      exact (ev_term M i _).trans ((d i a).trans
        ((congrArg (dgDifferential k n) (ev_term M i (.var (v a))).symm).trans
          (ev_diff M i (term M (.var (v a)))).symm)))
    (fun x => (ext_ev M fun i => (ev_term M i (.var (v (dgId k x)))).trans ((unit i x).trans
      (ev_term M i (.id (o x))).symm)).trans ((data M).dgId_toDGCategory _).symm)
    (fun a b h => (ext_ev M fun i => (ev_term M i (.var (v (dgComp k a b h)))).trans
      ((mul i a b h).trans ((congrArg₂ (fun c e => dgComp k c e h) (ev_term M i (.var (v a))).symm
        (ev_term M i (.var (v b))).symm).trans (ev_product M i h _ _).symm))).trans
          ((data M).dgComp_toDGCategory _ _ h).symm)

end Model

/-! ## Colimits: identify object labels and generate Hom complexes in cocones -/

namespace Colimits

variable {k : Type u} [CommRing k] {J : Type} [SmallCategory J] (F : J ⥤ DGCat k)

private inductive Rel : ((j : J) × (F.obj j).carrier) → ((j : J) × (F.obj j).carrier) → Prop
  | map {j l : J} (f : j ⟶ l) (x : F.obj j) : Rel ⟨j, x⟩ ⟨l, (F.map f).obj x⟩

private abbrev Obj := Quot (Rel F)
private abbrev inc (j : J) (x : F.obj j) : Obj F := Quot.mk _ ⟨j, x⟩
private def out (c : Cocone F) : Obj F → c.pt := Quot.lift (fun a => (c.ι.app a.1).obj a.2) (by
  rintro _ _ ⟨f, x⟩
  exact (congrArg (fun g => EnrichedFunctor.obj g x) (c.w f)).symm)

private inductive Gen : Obj F → Obj F → ℤ → Type u
  | hom {j : J} {x y : F.obj j} {n} (a : DGHom k n x y) : Gen (inc F j x) (inc F j y) n

private abbrev EmptySort (_ _ : Obj F) (_ : ℤ) := PEmpty.{u + 1}
private def interpret (c : Cocone F) : Model (k := k) (Gen F) (EmptySort F) where
  cat := c.pt
  obj := out F c
  var := fun | .hom (j := j) a => (c.ι.app j).dgMap _ a
  fill b := nomatch b

private abbrev colim := Model.category (interpret F)
private abbrev proj (c : Cocone F) := Model.projection (interpret F) c
private def ι (j : J) : F.obj j ⟶ colim F :=
  Model.fromGenerators (interpret F) (inc F j) Gen.hom
    (fun c => map_add ((c.ι.app j).dgMap _)) (fun c => map_smul ((c.ι.app j).dgMap _))
    (fun c {_ _ _} a => (c.ι.app j).dgMap_dgDifferential a) (fun c x => (c.ι.app j).dgMap_dgId x)
    (fun c {_ _ _ _ _ _} a b h => (c.ι.app j).dgMap_dgComp a b h)

private theorem inc_apply {j : J} {x y : F.obj j} {n : ℤ} (a : DGHom k n x y) :
    (ι F j).dgMap n a = Model.term (interpret F) (.var (.hom a)) := EnrichedFunctor.dgMap_apply _ a

private theorem inc_proj (c : Cocone F) (j : J) : ι F j ≫ proj F c = c.ι.app j :=
  dgFunctor_ext (fun _ => rfl) fun _ _ _ a => heq_of_eq ((comp_apply _ _ a).trans
    ((Model.project_apply _ c _).trans ((congrArg (Model.ev _ c _) (inc_apply F a)).trans
      (Model.ev_term (interpret F) c (.var (.hom a))))))

private def cocone : Cocone F where
  pt := colim F
  ι.app := ι F
  ι.naturality j l f := by
    change F.map f ≫ ι F l = ι F j ≫ 𝟙 _
    rw [Category.comp_id]
    apply Model.into_ext (interpret F) (fun x => (Quot.sound (Rel.map f x)).symm)
    intro c
    exact (Category.assoc _ _ _).trans ((congrArg (F.map f ≫ ·) (inc_proj F c l)).trans
      ((c.w f).trans (inc_proj F c j).symm))

private def universal : IsColimit (cocone F) where
  desc := proj F
  fac := inc_proj F
  uniq c m hm := by
    have ho : m.obj = out F c := funext fun a => Quot.inductionOn a fun ⟨j, x⟩ =>
      congrArg (fun f : F.obj j ⟶ c.pt => f.obj x) (hm j)
    apply dgFunctor_ext (congrFun ho)
    intro x y n a
    let t := Model.repr (interpret F) a
    have ht : (Model.generic (interpret F)).run t = a := Model.run_repr_generic _ a
    rw [← ht]
    apply (Model.map_run (S := Model.generic (interpret F)) (N := interpret F c) m ho ?_ ?_ t).trans
    · exact heq_of_eq ((Model.ev_term (interpret F) c t).symm.trans
        ((congrArg (Model.ev (interpret F) c n) (Model.run_generic (interpret F) t).symm).trans
          (Model.project_apply _ c _).symm))
    · intro x y n g
      cases g with
      | @hom j x y n a =>
        have he := dgMap_heq_of_eq (x := x) (y := y) (n := n) (hm j) a
        exact (heq_of_eq (((comp_apply (ι F j) m a).trans
          (congrArg (m.dgMap n) (inc_apply F a))).symm)).trans he
    · intro _ _ _ b
      exact b.elim

private theorem finiteColimits (k : Type u) [CommRing k] : HasFiniteColimits (DGCat k) where
  out _ _ _ := ⟨fun F => HasColimit.mk ⟨cocone F, universal F⟩⟩

end Colimits

/-! ## Lifts on objects and in Hom complexes -/

variable {k : Type u} [CommRing k]

private theorem chain_comm {X Y : Cochains k} (f : X ⟶ Y) (p q : ℤ) (x : X.X p) :
    f.f q (X.d p q x) = Y.d p q (f.f p x) :=
  congrArg (fun e : X.X p ⟶ Y.X q => e x) (f.comm p q).symm

private theorem chain_square (X : Cochains k) (p q n : ℤ) (x : X.X p) : X.d q n (X.d p q x) = 0 :=
  congrArg (fun e : X.X p ⟶ X.X n => e x) (X.d_comp_d p q n)

private def DiskLift {X Y : Cochains k} (f : X ⟶ Y) : Prop :=
  ∀ (n j : ℤ), n + 1 = j → ∀ (x : X.X j) (y : Y.X n), X.d j (j + 1) x = 0 →
    f.f j x = Y.d n j y → ∃ z : X.X n, f.f n z = y ∧ X.d n j z = x

private theorem disk_of_triv {X Y : Cochains k} (f : X ⟶ Y)
    (hf : (QuasiIso f ∧ ∀ n, Function.Surjective (f.f n))) : DiskLift f := by
  obtain ⟨hq, hs⟩ := hf
  intro n j h x y hx hxy
  obtain ⟨z, hz⟩ := ((HomologicalComplex.moduleCat_quasiIsoAt_iff f n j (j + 1)
    (by subst j; simp) (by simp)).mp (hq.quasiIsoAt j)).1 x hx y hxy.symm
  have hc : Y.d n j (y - f.f n z) = 0 := by
    rw [map_sub, ← chain_comm, hz, ← hxy, sub_self]
  obtain ⟨v, w, hv, hw⟩ := ((HomologicalComplex.moduleCat_quasiIsoAt_iff f (n - 1) n j
    (by simp) (by simp [← h])).mp (hq.quasiIsoAt n)).2 _ hc
  obtain ⟨t, ht⟩ := hs (n - 1) w
  refine ⟨z + (v + X.d (n - 1) n t), ?_, ?_⟩
  · rw [map_add, map_add, chain_comm, ht, hw]; abel
  · rw [map_add, map_add, hz, hv, chain_square, add_zero, add_zero]

private theorem triv_of_disk {X Y : Cochains k} (f : X ⟶ Y) (hf : DiskLift f) :
    (QuasiIso f ∧ ∀ n, Function.Surjective (f.f n)) := by
  have cycleLift (j : ℤ) (y : Y.X j) (hy : Y.d j (j + 1) y = 0) :=
    hf j (j + 1) rfl 0 y (map_zero _) ((map_zero _).trans hy.symm)
  constructor
  · constructor
    intro j
    apply (HomologicalComplex.moduleCat_quasiIsoAt_iff f (j-1) j (j + 1) (by simp) (by simp)).mpr
    constructor
    · intro x hx y hy
      obtain ⟨z, _, hz⟩ := hf (j-1) j (by omega) x y hx hy.symm
      exact ⟨z, hz⟩
    · intro y hy
      obtain ⟨z, hz, hdz⟩ := cycleLift j y hy
      exact ⟨z, 0, hdz, by rw [hz, map_zero, add_zero]⟩
  · intro n y
    obtain ⟨x, hx, hdx⟩ := cycleLift (n + 1) (Y.d n (n + 1) y) (chain_square _ _ _ _ _)
    obtain ⟨z, hz, _⟩ := hf n (n + 1) rfl x y hdx hx
    exact ⟨z, hz⟩

private theorem prescribedLift {X Y : Cochains k} (v : X ⟶ Y) (hv : DiskLift v) (n : ℤ)
    (y : Y.X n) (x : X.X (n + 1)) : ∃ z : X.X n, v.f n z = y ∧
    (X.d (n + 1) (n + 1 + 1) x = 0 → v.f (n + 1) x = Y.d n (n + 1) y →
      X.d n (n + 1) z = x) := by
  by_cases h : X.d (n + 1) (n + 1 + 1) x = 0 ∧ v.f (n + 1) x = Y.d n (n + 1) y
  · obtain ⟨z, hz, hd⟩ := hv n (n + 1) rfl x y h.1 h.2
    exact ⟨z, hz, fun _ _ => hd⟩
  · obtain ⟨z, hz⟩ := (triv_of_disk v hv).2 n y
    exact ⟨z, hz, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩

private def strong (k : Type u) [CommRing k] : MorphismProperty (DGCat k) := fun _ _ p =>
  Function.Surjective p.obj ∧ ∀ x y, DiskLift (p.map x y)

private theorem trivial_strong {A B : DGCat k} {f : A ⟶ B} (h : IsTrivialFibration f) :
    strong k f := by
  have hw := (isQuasiEquivalence_iff (F := f)).mp h.2
  refine ⟨fun y => ?_, fun x y => disk_of_triv _ ⟨hw.1 x y, h.1.1 x y⟩⟩
  obtain ⟨x, ⟨e⟩⟩ := hw.2 y
  obtain ⟨x', _, he, _⟩ := h.1.2 (DGHomotopyCategory.of k x) (DGHomotopyCategory.of k y) e
  exact ⟨DGHomotopyCategory.underlying k x', congrArg (DGHomotopyCategory.underlying k) he⟩

private def aligned {A B : DGCat k} (p : A ⟶ B) {x y : A} {s t : B}
    (hx : p.obj x = s) (hy : p.obj y = t) : dgHomComplex k x y ⟶ dgHomComplex k s t :=
  hx ▸ hy ▸ p.map x y

private theorem aligned_heq {A B : DGCat k} (p : A ⟶ B) {x y : A} {s t : B}
    (hx : p.obj x = s) (hy : p.obj y = t) {n} (a : DGHom k n x y) :
    (aligned p hx hy).f n a ≍ p.dgMap n a := by
  subst s t
  exact heq_of_eq (p.dgMap_apply a).symm

private theorem aligned_disk {A B : DGCat k} (p : A ⟶ B) (hp : strong k p) {x y : A} {s t : B}
    (hx : p.obj x = s) (hy : p.obj y = t) : DiskLift (aligned p hx hy) := by
  subst s t
  exact hp.2 x y

private abbrev fiber {A B C : DGCat k} (p : A ⟶ C) (b : B ⟶ C) := DGCat.of k (StrictPullback p b)

private theorem strong_snd {A B C : DGCat k} (p : A ⟶ C) (b : B ⟶ C) (hp : strong k p) :
    strong k (show fiber p b ⟶ B from StrictPullback.pr₂ p b) := by
  constructor
  · intro z
    obtain ⟨a, ha⟩ := hp.1 (b.obj z)
    exact ⟨⟨a, z, ha⟩, rfl⟩
  · intro X Y n j hn a y ha he
    let g := aligned p X.condition Y.condition
    have hx := (aligned_heq p X.condition Y.condition a.val.1).trans a.property
    have hd : (dgHomComplex k X.fst Y.fst).d j (j + 1) a.val.1 = 0 :=
      congrArg (fun z : StrictPullback.Hom X Y (j + 1) => z.val.1) ha
    change a.val.2 = (dgHomComplex k X.snd Y.snd).d n j y at he
    have hc : g.f j a.val.1 = (dgHomComplex k _ _).d n j (b.dgMap n y) :=
      hx.eq.trans ((congrArg (b.dgMap j) he).trans (b.dgMap_d n j y))
    obtain ⟨z, hz, hdz⟩ := aligned_disk p hp X.condition Y.condition n j hn _ _ hd hc
    refine ⟨⟨(z, y), (aligned_heq p X.condition Y.condition z).symm.trans (heq_of_eq hz)⟩,
      rfl, Subtype.ext (Prod.ext hdz he.symm)⟩

/-! ## Relative generation of a DG category -/

namespace Factor

variable {A B : DGCat k} (f : A ⟶ B)

private abbrev Obj (A B : DGCat k) := A.carrier ⊕ B.carrier
private inductive Gen (A B : DGCat k) : Obj A B → Obj A B → ℤ → Type u
  | hom {x y : A} {n} (a : DGHom k n x y) : Gen A B (.inl x) (.inl y) n

private abbrev dest : Obj A B → B := Sum.elim f.obj id
private abbrev Label (x y : Obj A B) (n : ℤ) := DGHom k n (dest f x) (dest f y)
private abbrev Expr := Term k (Obj A B) (Gen A B) (Label f)

private structure Raw where
  cat : DGCat k
  i : A ⟶ cat
  point : B → cat
  fill {x y : Obj A B} {n} : Label f x y n →
    DGHom k (n + 1) (Sum.elim i.obj point x) (Sum.elim i.obj point y) →
      DGHom k n (Sum.elim i.obj point x) (Sum.elim i.obj point y)

private def interp (s : Raw f) : Model (k := k) (Gen A B) (Label f) where
  cat := s.cat
  obj := Sum.elim s.i.obj s.point
  var := fun | .hom a => s.i.dgMap _ a
  fill := s.fill

private def target : Raw f where
  cat := B
  i := f
  point := id
  fill b _ := b

-- Only a closed expression whose target value is the prescribed boundary imposes a relation.
-- Testing the same expression in both interpretations avoids putting a map to B in every model.
private def Valid (s : Raw f) : Prop :=
  ∀ {x y : Obj A B} {n} (b : Label f x y n) (t : Expr f x y (n + 1)),
    dgDifferential k _ ((interp f s).run t) = 0 →
    (interp f (target f)).run t = dgDifferential k n b →
    dgDifferential k n (s.fill b ((interp f s).run t)) = (interp f s).run t

private abbrev Test := {s : Raw f // Valid f s}
private def targetTest : Test f := ⟨target f, fun _ _ _ h => h.symm⟩
private abbrev family (s : Test f) := interp f s.val
private abbrev mid := Model.category (family f)
private abbrev generic := Model.generic (family f)
private abbrev pr (s : Test f) := Model.projection (family f) s
private abbrev right : mid f ⟶ B := pr f (targetTest f)

private def left : A ⟶ mid f :=
  Model.fromGenerators (family f) Sum.inl Gen.hom
    (fun s => map_add (s.val.i.dgMap _)) (fun s => map_smul (s.val.i.dgMap _))
    (fun s {_ _ _} a => s.val.i.dgMap_dgDifferential a) (fun s x => s.val.i.dgMap_dgId x)
    (fun s {_ _ _ _ _ _} a b h => s.val.i.dgMap_dgComp a b h)

private theorem left_apply {x y : A} {n} (a : DGHom k n x y) :
    (left f).dgMap n a = (generic f).var (.hom a) := EnrichedFunctor.dgMap_apply _ a

private theorem left_pr (s : Test f) : left f ≫ pr f s = s.val.i :=
  dgFunctor_ext (fun _ => rfl) fun _ _ n a => heq_of_eq ((comp_apply (left f) (pr f s) a).trans
    ((Model.project_apply (family f) s _).trans ((congrArg (Model.ev (family f) s n)
      (left_apply f a)).trans (Model.ev_term (family f) s (.var (.hom a))))))

private theorem pr_run (s : Test f) {x y n} (t : Expr f x y n) :
    (pr f s).dgMap n ((generic f).run t) = (family f s).run t :=
  (Model.project_apply _ s _).trans ((congrArg (Model.ev _ s _) (Model.run_generic _ t)).trans
    (Model.ev_term _ s t))

private theorem pr_fill (s : Test f) {x y n} (b : Label f x y n)
    (a : DGHom k (n + 1) ((generic f).obj x) ((generic f).obj y)) :
    (pr f s).dgMap n ((generic f).fill b a) = s.val.fill b ((pr f s).dgMap _ a) :=
  (Model.project_apply _ s _).trans ((Model.ev_term _ s (.fill b (Model.repr _ a))).trans
    (congrArg (s.val.fill b) ((Model.run_repr _ s a).trans (Model.project_apply _ s a).symm)))

private theorem right_diff {x y n} (b : Label f x y n)
    (a : DGHom k (n + 1) ((generic f).obj x) ((generic f).obj y))
    (ha : dgDifferential k _ a = 0) (he : (right f).dgMap _ a = dgDifferential k n b) :
    dgDifferential k n ((generic f).fill b a) = a := by
  let t := Model.repr (family f) a
  have ht : (generic f).run t = a := Model.run_repr_generic _ a
  apply Model.ext_ev (family f)
  intro s
  have hv (j : Test f) : (pr f j).dgMap _ a = (family f j).run t :=
    (congrArg ((pr f j).dgMap _) ht.symm).trans (pr_run f j t)
  have hc : dgDifferential k _ ((family f s).run t) = 0 :=
    (congrArg (dgDifferential k _) (hv s).symm).trans (((pr f s).dgMap_dgDifferential a).symm.trans
      ((congrArg ((pr f s).dgMap _) ha).trans (map_zero _)))
  exact ((Model.project_apply _ s _).symm.trans ((pr f s).dgMap_dgDifferential _)).trans
    ((congrArg (dgDifferential k n)
      ((pr_fill f s b a).trans (congrArg (s.val.fill b) (hv s)))).trans
      ((s.property b t hc ((hv (targetTest f)).symm.trans he)).trans
        ((hv s).symm.trans (Model.project_apply _ s a))))

private theorem right_strong : strong k (right f) := by
  refine ⟨fun y => ⟨Sum.inr y, rfl⟩, ?_⟩
  rintro x y n _ rfl a b ha he
  exact ⟨(generic f).fill (x := x) (y := y) b a, ((right f).dgMap_apply _).symm.trans
    (pr_fill f (targetTest f) b a), right_diff f b a ha (((right f).dgMap_apply a).trans he)⟩

section Lift

variable {C : DGCat k} (a : A ⟶ C) (v : C ⟶ mid f) (hv : strong k v) (ha : a ≫ v = left f)

private abbrev point (y : B) := (hv.1 (.inr y)).choose
private abbrev objects := Sum.elim a.obj (point f v hv)

include ha in
private theorem objects_map (x : Obj A B) : v.obj (objects f a v hv x) = x := by
  cases x with
  | inl x => exact congrArg (fun e : A ⟶ mid f => e.obj x) ha
  | inr y => exact (hv.1 (.inr y)).choose_spec

private abbrev homMap (x y : Obj A B) :=
  aligned v (objects_map f a v hv ha x) (objects_map f a v hv ha y)

private abbrev liftChoice {x y n} (b : Label f x y n)
    (z : DGHom k (n + 1) (objects f a v hv x) (objects f a v hv y)) :=
  prescribedLift (homMap f a v hv ha x y) (aligned_disk v hv _ _) n
    ((generic f).fill b ((homMap f a v hv ha x y).f _ z)) z

private def liftRaw : Raw f where
  cat := C
  i := a
  point := point f v hv
  fill b z := (liftChoice f a v hv ha b z).choose

private theorem lift_run {x y n} (t : Expr f x y n) :
    v.dgMap n ((interp f (liftRaw f a v hv ha)).run t) ≍ (generic f).run t := by
  apply Model.map_run (S := interp f (liftRaw f a v hv ha)) (N := generic f) v
    (funext (objects_map f a v hv ha)) _ _ t
  · intro x y n g
    cases g with
    | @hom x y n z =>
      exact (heq_of_eq (comp_apply a v z).symm).trans
        ((dgMap_heq_of_eq ha z).trans (heq_of_eq (left_apply f z)))
  · intro x y n b z z' hz
    refine (aligned_heq v (objects_map f a v hv ha x) (objects_map f a v hv ha y) _).symm.trans ?_
    exact heq_of_eq ((liftChoice f a v hv ha b z).choose_spec.1.trans
      (congrArg ((generic f).fill b) (((aligned_heq v _ _ z).trans hz).eq)))

-- Evaluation commutes with v on every term. Hence a cycle upstairs maps to a cycle in the
-- generic category, where right_diff identifies the differential that must be lifted.
private def liftTest : Test f := by
  refine ⟨liftRaw f a v hv ha, ?_⟩
  intro x y n b t hc ht
  let z := (interp f (liftRaw f a v hv ha)).run t
  let g := homMap f a v hv ha x y
  have hz : g.f (n + 1) z = (generic f).run t :=
    ((aligned_heq v _ _ z).trans (lift_run f a v hv ha t)).eq
  apply (liftChoice f a v hv ha b z).choose_spec.2 hc
  apply Eq.symm
  apply right_diff
  · exact (chain_comm g _ _ z).symm.trans ((congrArg (g.f _) hc).trans (map_zero _))
  · exact (congrArg ((right f).dgMap _) hz).trans ((pr_run f (targetTest f) t).trans ht)

private theorem split : pr f (liftTest f a v hv ha) ≫ v = 𝟙 (mid f) := by
  let s := liftTest f a v hv ha
  apply dgFunctor_ext (objects_map f a v hv ha)
  intro x y n z
  let t := Model.repr (family f) z
  have ht : (generic f).run t = z := Model.run_repr_generic _ z
  exact (heq_of_eq ((comp_apply (pr f s) v z).trans (congrArg (v.dgMap n)
    ((congrArg ((pr f s).dgMap n) ht.symm).trans (pr_run f s t))))).trans
    ((lift_run f a v hv ha t).trans (heq_of_eq (ht.trans (EnrichedFunctor.id_dgMap z).symm)))

end Lift

private theorem left_lifts : (strong k).llp (left f) := by
  intro C D p hp
  constructor
  intro a b sq
  let j : A ⟶ fiber p b := StrictPullback.lift a (left f) sq.w
  let v : fiber p b ⟶ mid f := StrictPullback.pr₂ p b
  let u : fiber p b ⟶ C := StrictPullback.pr₁ p b
  have hj : j ≫ v = left f := StrictPullback.lift_comp_pr₂ a (left f) sq.w
  have hv := strong_snd p b hp
  let t : mid f ⟶ fiber p b := pr f (liftTest f j v hv hj)
  have hl : left f ≫ t = j := left_pr f _
  have hr : t ≫ v = 𝟙 _ := split f j v hv hj
  have hw : u ≫ p = v ≫ b := StrictPullback.pr₁_comp p b
  refine CommSq.HasLift.mk' ⟨t ≫ u, ?_, ?_⟩
  · rw [← Category.assoc, hl]
    exact StrictPullback.lift_comp_pr₁ a (left f) sq.w
  · rw [Category.assoc, hw, ← Category.assoc, hr, Category.id_comp]

end Factor

/-! ## The lifting classes and finite limits -/

open MorphismProperty

private abbrev L (k : Type u) [CommRing k] := (strong k).llp
private abbrev R (k : Type u) [CommRing k] := (L k).rlp

private theorem wfs (k : Type u) [CommRing k] : IsWeakFactorizationSystem (L k) (R k) where
  rlp := rfl
  llp := (strong k).llp_rlp_llp
  hasFactorization := ⟨fun f => ⟨⟨Factor.mid f, Factor.left f, Factor.right f,
    Factor.left_pr f (Factor.targetTest f), Factor.left_lifts f,
    fun _ _ _ hi => hi (Factor.right f) (Factor.right_strong f)⟩⟩⟩

private theorem left_cof : L k ≤ dgCofibrations k := by
  intro A B i hi C D p hp a b h
  let s : CommSq a i p b := ⟨h⟩
  have hl : s.HasLift := (hi p (trivial_strong hp)).sq_hasLift s
  exact ⟨s.lift, s.fac_left, s.fac_right⟩

private theorem aligned_fac {A B C : DGCat k} {f : A ⟶ B} {g : B ⟶ C} {e : A ⟶ C}
    (h : f ≫ g = e) {x y : A} {x' y' : B} {s t : C} (hx : f.obj x = x') (hy : f.obj y = y')
    (hs : g.obj x' = s) (ht : g.obj y' = t) (ha : e.obj x = s) (hb : e.obj y = t) :
    aligned f hx hy ≫ aligned g hs ht = aligned e ha hb := by
  subst e x' y' s t
  rfl

-- Against the factorization of p itself, a right lift exhibits each map on Hom complexes
-- as a retract of a surjective quasi-isomorphism. The same lift gives surjectivity on objects.
private theorem right_weak : R k ≤ quasiEquivalences k := by
  intro A B p hp
  let i := Factor.left p
  let q := Factor.right p
  have hq : strong k q := Factor.right_strong p
  have fac : i ≫ q = p := Factor.left_pr p (Factor.targetTest p)
  let sq : CommSq (𝟙 A) i p q := ⟨(Category.id_comp p).trans fac.symm⟩
  have hl : sq.HasLift := (hp i (Factor.left_lifts p)).sq_hasLift sq
  let r := sq.lift
  have hj (x : A) : r.obj (i.obj x) = x := congrArg (fun f : A ⟶ A => f.obj x) sq.fac_left
  have he (x : A) : q.obj (i.obj x) = p.obj x := rfl
  apply (isQuasiEquivalence_iff (F := p)).mpr
  constructor
  · intro x y
    let j := i.map x y
    let v := aligned r (hj x) (hj y)
    let w := aligned q (he x) (he y)
    have hjv : j ≫ v = 𝟙 _ := aligned_fac sq.fac_left rfl rfl (hj x) (hj y) rfl rfl
    have hjw : j ≫ w = p.map x y := aligned_fac fac rfl rfl (he x) (he y) rfl rfl
    have hvp : v ≫ p.map x y = w := aligned_fac sq.fac_right (hj x) (hj y) rfl rfl (he x) (he y)
    have hret : RetractArrow (p.map x y) w := {
      i := Arrow.homMk j (𝟙 _) (by simpa using hjw)
      r := Arrow.homMk v (𝟙 _) (by simpa using hvp)
      retract := by ext <;> simp [hjv] }
    exact of_retract (P := HomologicalComplex.quasiIso (ModuleCat k) (.up ℤ)) hret
      (triv_of_disk w (aligned_disk q hq (he x) (he y))).1
  · intro y
    obtain ⟨z, hz⟩ := hq.1 y
    have hy : p.obj (r.obj z) = y := (congrArg (fun e : Factor.mid p ⟶ B => e.obj z)
      sq.fac_right).trans hz
    exact ⟨r.obj z, ⟨eqToIso (congrArg (DGHomotopyCategory.of k) hy)⟩⟩

private theorem finiteLimits (k : Type u) [CommRing k] : HasFiniteLimits (DGCat k) := by
  let terminal := (isTerminalZeroDGCat k).hasTerminal
  let allPullbacks {A B C : DGCat k} {p : A ⟶ C} {b : B ⟶ C} : HasPullback p b := by
    let u : fiber p b ⟶ A := StrictPullback.pr₁ p b
    let v : fiber p b ⟶ B := StrictPullback.pr₂ p b
    let s := PullbackCone.mk u v (show u ≫ p = v ≫ b from StrictPullback.pr₁_comp p b)
    exact HasLimit.mk ⟨s, PullbackCone.IsLimit.mk _
      (fun c => StrictPullback.lift c.fst c.snd c.condition)
      (fun c => StrictPullback.lift_comp_pr₁ c.fst c.snd c.condition)
      (fun c => StrictPullback.lift_comp_pr₂ c.fst c.snd c.condition)
      (fun c m h₁ h₂ => StrictPullback.functor_ext
        (h₁.trans (StrictPullback.lift_comp_pr₁ _ _ c.condition).symm)
        (h₂.trans (StrictPullback.lift_comp_pr₂ _ _ c.condition).symm))⟩
  let pullbacks : HasPullbacks (DGCat k) := hasPullbacks_of_hasLimit_cospan _
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks


/-! ## Resolving the constant diagram -/

private abbrev r := SimplexCategory.reedy

private theorem component_right {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {P Q : MorphismProperty C} [IsWeakFactorizationSystem P Q]
    {X Y : SimplexCategory ⥤ C} (f : X ⟶ Y) (hf : r.matchingClass Q f) (j : SimplexCategory) :
    Q (f.app j) := by
  let hcomp : Q.IsMultiplicative := rlp_eq_of_wfs P Q ▸ inferInstance
  let hbase : Q.IsStableUnderBaseChange := rlp_eq_of_wfs P Q ▸ inferInstance
  have hlim := r.matchingLimMap_mem f j P Q (fun i _ => hf i)
  have hpull := Q.pullback_snd (limMap (r.matchingTransformation f j)) (r.matchingMap Y j) hlim
  simpa only [ReedyStructure.matchingCorner_snd] using Q.comp_mem _ _ (hf j) hpull

private def directFaces (j : SimplexCategory) : LatchingIndex j ⥤ r.Latching j where
  obj a := r.latchingMk a.obj.hom (SimplexCategory.mono_iff_injective.mpr a.property.2) a.property.1
  map {a b} f := ObjectProperty.homMk (Over.homMk ⟨f.hom.left, by
    have hmono : Mono a.obj.hom := SimplexCategory.mono_iff_injective.mpr a.property.2
    exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hmono (Over.w f.hom)⟩ (by
      ext1
      exact Over.w f.hom))
  map_id _ := rfl
  map_comp _ _ := rfl

private def underlyingFaces (j : SimplexCategory) : r.Latching j ⥤ LatchingIndex j where
  obj a := ⟨Over.mk (r.latchingArrow a), a.property,
    SimplexCategory.mono_iff_injective.mp a.obj.hom.property⟩
  map f := ObjectProperty.homMk (Over.homMk (r.latchingComparison f) (r.latchingComparison_arrow f))
  map_id _ := rfl
  map_comp _ _ := rfl

private def faceEquivalence (j : SimplexCategory) : LatchingIndex j ≌ r.Latching j where
  functor := directFaces j
  inverse := underlyingFaces j
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private def facesColimit {C : Type u} [Category.{v} C] [HasFiniteColimits C]
    (X : SimplexCategory ⥤ C) (j : SimplexCategory) : ColimitCocone (latchingDiagram X j) where
  cocone := (colimit.cocone (r.latchingDiagram X j)).whisker (directFaces j)
  isColimit := (colimit.isColimit (r.latchingDiagram X j)).whiskerEquivalence (faceEquivalence j)

private theorem facesColimit_desc {C : Type u} [Category.{v} C] [HasFiniteColimits C]
    (X : SimplexCategory ⥤ C) (j : SimplexCategory) :
    (facesColimit X j).isColimit.desc (latchingCocone X j) = r.latchingMap X j := by
  apply (facesColimit X j).isColimit.hom_ext
  intro b
  rw [(facesColimit X j).isColimit.fac]
  exact (r.latchingMap_ι X j ((directFaces j).obj b)).symm

private theorem fromInitial_latching {C : Type u} [Category.{v} C] [HasFiniteColimits C]
    (P : MorphismProperty C) [P.IsMultiplicative] [P.RespectsIso]
    {Z : SimplexCategory ⥤ C} (i : (Functor.const SimplexCategory).obj (⊥_ C) ⟶ Z)
    (hi : r.latchingClass P i) (j : SimplexCategory) : P (r.latchingMap Z j) := by
  let B := (Functor.const SimplexCategory).obj (⊥_ C)
  have hsrc : IsInitial (colimit (r.latchingDiagram B j)) :=
    initialIsInitial.ofIso (colimitConstInitial (J := r.Latching j) (C := C)).symm
  have hiso : IsIso (r.latchingMap B j) := isIso_of_isInitial hsrc initialIsInitial _
  let b := pushout.inr (r.latchingMap B j) (colimMap (r.latchingTransformation i j))
  have hb : IsIso b := by dsimp only [b]; infer_instance
  rw [← r.latchingCorner_inr i j]
  exact P.comp_mem _ _ (P.of_isIso b) (hi j)

end DGCosimplicialResolution

open DGCosimplicialResolution CategoryTheory Limits MorphismProperty
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels

public section

universe u

/-- Construct the genuine augmented Reedy-cofibrant DG resolution, including latching maps. -/
noncomputable def dg_cosimplicial_resolution (k : Type u) [CommRing k] (T : DGCat k) :
  DGFrame k T := by
  letI finiteColim := Colimits.finiteColimits k
  letI finiteLim := finiteLimits k
  letI factor := wfs k
  let q := (Functor.const SimplexCategory).map (initial.to T)
  let F := ReedyStructure.DegreeFactorization.classifiedFactor r q (factorizationData (L k) (R k))
  refine ⟨F.Z, F.p, fun j => right_weak _ (component_right (P := L k) F.p F.hp j),
    facesColimit F.Z, fun j => ?_⟩
  rw [facesColimit_desc]
  exact left_cof _ (fromInitial_latching (L k) F.i F.hi j)
