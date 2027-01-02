/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGMoritaCospanModels
import Mathlib.Algebra.Module.Shrink
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.CategoryTheory.DGPathFactorization
import all MathlibExt.CategoryTheory.DGSource.DGFunctor
import all MathlibExt.CategoryTheory.DGSource.DGQuasiEquivalence

/-!
# Resolving the two legs of a DG cospan

We adjoin objects and homogeneous arrows with prescribed boundaries to a DG category under a
fixed source. The arrows are formal expressions identified by evaluation in DG categories.
A cell with boundary word `t` and augmentation `b` is required to have differential `t` when
`t` is closed and maps to the differential of `b`. This both represents target cycles and kills
source cycles whose images bound. To check the boundary equations we use paired evaluations: one
coordinate checks closedness in the constructed category, while the other interprets the
expression above a given trivial fibration.

We use the differential on Hom complexes in the conventions
of [Deriving DG categories][keller1994deriving].
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

open CategoryTheory HomologicalComplex MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGFibrations

universe u

variable {k : Type u} [Field k] {A B : DGCat k} (f : A ⟶ B)

private inductive Vertex where
  | old : A → Vertex
  | fresh : B → Vertex

private def targets {C : DGCat k} (a : A ⟶ C) (b : B → C) : Vertex (A := A) (B := B) → C
  | .old x => a.obj x
  | .fresh x => b x

private abbrev Obj := Vertex (A := A) (B := B)

private inductive Word : Obj (A := A) (B := B) → Obj (A := A) (B := B) → ℤ → Type u where
  | old {x y : A} {n : ℤ} : DGHom k n x y → Word (.old x) (.old y) n
  | unit (x) : Word x x 0
  | zero {x y n} : Word x y n
  | add {x y n} : Word x y n → Word x y n → Word x y n
  | smul {x y n} : k → Word x y n → Word x y n
  | diff {x y i} (j) : Word x y i → Word x y j
  | comp {x y z p q n} : p + q = n → Word x y p → Word y z q → Word x z n
  | cell {x y i j} : i + 1 = j → DGHom k i (targets f id x) (targets f id y) →
      Word x y j → Word x y i

private structure Chart where
  cat : DGCat k
  base : A ⟶ cat
  extra : B → cat

private abbrev Chart.obj (C : Chart (A := A) (B := B)) := targets C.base C.extra

private structure Reading extends Chart (A := A) (B := B) where
  fill {x y i j} : i + 1 = j → DGHom k i (targets f id x) (targets f id y) → Word f x y j →
    DGHom k j (toChart.obj x) (toChart.obj y) → DGHom k i (toChart.obj x) (toChart.obj y)

variable {f}

private def value (R : Reading f) {x y n} : Word f x y n → DGHom k n (R.obj x) (R.obj y)
  | .old a => R.base.dgMap _ a
  | .unit x => dgId k (R.obj x)
  | .zero => 0
  | .add a b => value R a + value R b
  | .smul r a => r • value R a
  | .diff j a => ((dgHomComplex k _ _).d _ j).hom (value R a)
  | .comp h a b => dgComp k (value R a) (value R b) h
  | .cell h b t => R.fill h b t (value R t)

private def ground (f : A ⟶ B) : Reading f where
  cat := B
  base := f
  extra := id
  fill _ b _ _ := b

-- Joint closedness in a pair forces the chosen boundary in both coordinates. In the lifting
-- argument one coordinate is the tautological interpretation in the category being constructed.
private structure TestPair (f : A ⟶ B) where
  read : Bool → Reading f
  boundary {x y i j} (h : i + 1 = j) (b : DGHom k i (targets f id x) (targets f id y))
      (t : Word f x y j) : value (ground f) t = ((dgHomComplex k _ _).d i j).hom b →
    (∀ s, dgDifferential k j (value (read s) t) = 0) →
    ∀ s, ((dgHomComplex k _ _).d i j).hom (value (read s) (.cell h b t)) = value (read s) t

private def groundPair (f : A ⟶ B) : TestPair f where
  read _ := ground f
  boundary _ _ _ hb _ _ := hb.symm

private abbrev Values (f : A ⟶ B) (x y : Obj (A := A) (B := B)) (n : ℤ) :=
  ∀ (P : TestPair f) (s : Bool), DGHom k n ((P.read s).obj x) ((P.read s).obj y)

-- Take the image in the product of all evaluations. Although the product lives one universe
-- higher, its image is small because every element is represented by a finite word.
private def coords {x y n} (t : Word f x y n) : Values f x y n := fun P s => value (P.read s) t

private def words (f : A ⟶ B) (x y) (n : ℤ) : Submodule k (Values f x y n) where
  carrier := Set.range coords
  zero_mem' := ⟨.zero, rfl⟩
  add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨.add a b, rfl⟩
  smul_mem' := by rintro r _ ⟨a, rfl⟩; exact ⟨.smul r a, rfl⟩

private instance smallWords {x y n} : Small.{u} (words f x y n) :=
  small_of_injective_of_exists (@coords _ _ _ _ f x y n) Subtype.val_injective
    (fun a => a.property)

private abbrev H (f : A ⟶ B) (x y) (n : ℤ) := Shrink.{u} (words f x y n)

private def atom {x y n} (a : Word f x y n) : H f x y n :=
  (Shrink.linearEquiv k _).symm ⟨coords a, a, rfl⟩

private def atPoint {x y n} (P : TestPair f) (s : Bool) :
    H f x y n →ₗ[k] DGHom k n ((P.read s).obj x) ((P.read s).obj y) :=
  LinearMap.proj s ∘ₗ LinearMap.proj P ∘ₗ (words f x y n).subtype ∘ₗ
    (Shrink.linearEquiv k _).toLinearMap

private theorem at_atom {x y n} (P : TestPair f) (s : Bool) (a : Word f x y n) :
    atPoint P s (atom a) = value (P.read s) a := by simp [atPoint, atom, coords]

private theorem h_ext {x y n} {a b : H f x y n}
    (h : ∀ P s, atPoint P s a = atPoint P s b) : a = b :=
  (Shrink.linearEquiv k (words f x y n)).injective (Subtype.ext (funext fun P => funext (h P)))

private theorem atom_onto {x y n} (a : H f x y n) : ∃ t, atom t = a := by
  obtain ⟨t, ht⟩ := ((Shrink.linearEquiv k (words f x y n)) a).property
  exact ⟨t, h_ext fun P s => (at_atom P s t).trans (congrFun (congrFun ht P) s)⟩

private def reprWord {x y n} (a : H f x y n) : Word f x y n := (atom_onto a).choose

private theorem at_repr {x y n} (P : TestPair f) (s : Bool) (a : H f x y n) :
    value (P.read s) (reprWord a) = atPoint P s a :=
  (at_atom P s _).symm.trans (congrArg (atPoint P s) (atom_onto a).choose_spec)

private def diff {x y i} (j : ℤ) (a : H f x y i) : H f x y j := atom (.diff j (reprWord a))

private theorem at_diff {x y i j} (P : TestPair f) (s : Bool) (a : H f x y i) :
    atPoint P s (diff j a) = ((dgHomComplex k _ _).d i j).hom (atPoint P s a) := by
  rw [diff, at_atom, value, at_repr]

private abbrev complex (f : A ⟶ B) (x y : Obj (A := A) (B := B)) : Cochains k where
  X n := ModuleCat.of k (H f x y n)
  d i j := ModuleCat.ofHom
    { toFun := diff j
      map_add' a b := h_ext fun P s => by simp only [at_diff, map_add]
      map_smul' r a := h_ext fun P s => by simp only [at_diff, map_smul, RingHom.id_apply] }
  shape i j hij := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    apply h_ext
    intro P s
    change atPoint P s (diff j a) = atPoint P s 0
    rw [at_diff, (dgHomComplex k _ _).shape i j hij, map_zero]
    rfl
  d_comp_d' i j l _ _ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    apply h_ext
    intro P s
    change atPoint P s (diff l (diff j a)) = atPoint P s 0
    rw [at_diff, at_diff, map_zero, d_d_apply]

private def mulH {x y z i j n} (h : i + j = n) (a : H f x y i) (b : H f y z j) : H f x z n :=
  atom (.comp h (reprWord a) (reprWord b))

private theorem at_mul {x y z i j n} (P : TestPair f) (s) (h : i + j = n)
    (a : H f x y i) (b : H f y z j) : atPoint P s (mulH h a b) =
      dgComp k (atPoint P s a) (atPoint P s b) h := by rw [mulH, at_atom, value, at_repr, at_repr]

private def mulLinear {x y z i j n} (h : i + j = n) :
    H f x y i →ₗ[k] H f y z j →ₗ[k] H f x z n :=
  LinearMap.mk₂ k (mulH h)
    (fun a b c => h_ext fun P s => by simp only [at_mul, map_add, add_dgComp])
    (fun r a b => h_ext fun P s => by simp only [at_mul, map_smul, smul_dgComp])
    (fun a b c => h_ext fun P s => by simp only [at_mul, map_add, dgComp_add])
    (fun r a b => h_ext fun P s => by simp only [at_mul, map_smul, dgComp_smul])

private abbrev data (f : A ⟶ B) : DGCategoryData k (Obj (A := A) (B := B)) where
  hom := complex f
  comp _ _ _ h := mulLinear h
  id x := atom (.unit x)
  d_comp {Z₁ Z₂ Z₃ p q n} h a b := h_ext fun P s => by
    change atPoint P s (diff _ (mulH h a b)) = atPoint P s
      (mulH _ (diff (p + 1) a) b + p.negOnePow • mulH _ a (diff (q + 1) b))
    rw [at_diff, at_mul, map_add, map_zsmul_unit, at_mul, at_mul, at_diff, at_diff]
    exact dgDifferential_dgComp k _ _ h
  comp_assoc hl hr hn a b c := h_ext fun P s => by
    change atPoint P s (mulH _ (mulH _ a b) c) = atPoint P s (mulH _ a (mulH _ b c))
    simp only [at_mul]
    exact dgComp_assoc k _ _ _ hl hr hn
  id_comp a := h_ext fun P s => by
    change atPoint P s (mulH _ (atom (.unit _)) a) = atPoint P s a
    rw [at_mul, at_atom, value, dgId_dgComp]
  comp_id a := h_ext fun P s => by
    change atPoint P s (mulH _ a (atom (.unit _))) = atPoint P s a
    rw [at_mul, at_atom, value, dgComp_dgId]

private abbrev resolved (f : A ⟶ B) : DGCat k := @DGCat.mk k _ _ (data f).toDGCategory

private instance resolvedEnrichment (f : A ⟶ B) : DGCategory k (resolved f).carrier :=
  (resolved f).dg

private def readMap (P : TestPair f) (s : Bool) : resolved f ⟶ (P.read s).cat :=
  @EnrichedFunctor.ofDGMap k _ (resolved f).carrier _ (resolvedEnrichment f) _
    (P.read s).obj (fun _ => atPoint P s)
    (fun _ a => at_diff P s a)
    (fun x => (congrArg (atPoint P s) ((data f).dgId_toDGCategory x)).trans (at_atom P s _))
    (fun a b h => (congrArg (atPoint P s) ((data f).dgComp_toDGCategory a b h)).trans
      (at_mul P s h a b))

private def oldLinear (f : A ⟶ B) {x y : A} (n : ℤ) : DGHom k n x y →ₗ[k]
    H f (.old x) (.old y) n where
  toFun a := atom (.old a)
  map_add' a b := h_ext fun P s => by
    simp only [at_atom, value, map_add]
    rfl
  map_smul' r a := h_ext fun P s => by
    simp only [at_atom, value, map_smul, RingHom.id_apply]
    rfl

private def oldMap (f : A ⟶ B) : A ⟶ resolved f :=
  EnrichedFunctor.ofDGMap (D := (resolved f).carrier) Vertex.old (fun n => oldLinear f n)
    (fun n a => h_ext fun P s => by
      change atPoint P s (atom (.old _)) = atPoint P s (diff _ (atom (.old a)))
      rw [at_diff, at_atom, at_atom, value, value, EnrichedFunctor.dgMap_dgDifferential]
      rfl)
    (fun x => Eq.trans (h_ext fun P s => (at_atom P s (.old (dgId k x))).trans
      (((P.read s).base.dgMap_dgId x).trans (at_atom P s (.unit (.old x))).symm))
      ((data f).dgId_toDGCategory (.old x)).symm)
    (fun a b h => Eq.trans (h_ext fun P s => by
      change atPoint P s (atom (.old (dgComp k a b h))) =
        atPoint P s (mulH h (atom (.old a)) (atom (.old b)))
      rw [at_mul, at_atom, at_atom, at_atom, value, value, value, EnrichedFunctor.dgMap_dgComp]
      rfl) ((data f).dgComp_toDGCategory _ _ h).symm)

private theorem old_read (P : TestPair f) (s : Bool) : oldMap f ≫ readMap P s = (P.read s).base :=
  dgFunctor_ext (fun _ => rfl) (fun _ _ _ a => heq_of_eq (at_atom P s (.old a)))

private abbrev aug (f : A ⟶ B) : resolved f ⟶ B := readMap (groundPair f) false

private theorem cell_boundary {x y i j} (h : i + 1 = j)
    (b : DGHom k i (targets f id x) (targets f id y)) (t : Word f x y j)
    (hb : value (ground f) t = ((dgHomComplex k _ _).d i j).hom b)
    (ht : diff (j + 1) (atom t) = 0) : diff j (atom (.cell h b t)) = atom t := by
  apply h_ext
  intro P s
  rw [at_diff, at_atom, at_atom]
  apply P.boundary h b t hb _ s
  intro r
  have eqn := congrArg (atPoint P r) ht
  rw [at_diff, at_atom, map_zero] at eqn
  exact eqn

private theorem aug_weak (f : A ⟶ B) : (aug f).IsQuasiEquivalence := by
  refine ⟨fun x y => ?_, fun y => ⟨Vertex.fresh y, ⟨Iso.refl _⟩⟩⟩
  rw [quasiIso_iff]
  intro j
  let i := j - 1
  have hij : i + 1 = j := by dsimp [i]; omega
  apply (moduleCat_quasiIsoAt_iff _ i j (j + 1) ((ComplexShape.up ℤ).prev_eq' hij)
    ((ComplexShape.up ℤ).next_eq' rfl)).2
  constructor
  · intro a ha b hb
    obtain ⟨t, rfl⟩ := atom_onto (f := f) (x := x) (y := y) (n := j) a
    exact ⟨atom (.cell hij b t), cell_boundary hij b t ((at_atom (groundPair f) false t).symm.trans
      hb.symm) ha⟩
  · intro b hb
    let t : Word f x y (j + 1) := .zero
    have hz : atom t = 0 := h_ext fun P s => (at_atom P s t).trans (map_zero _).symm
    have dh : diff (j + 1 + 1) (atom t) = 0 := by
      rw [hz]
      exact h_ext fun P s => (at_diff P s (0 : H f x y (j + 1))).trans (by simp)
    refine ⟨atom (.cell rfl b t), 0, (cell_boundary rfl b t hb.symm dh).trans hz, ?_⟩
    rw [map_zero, add_zero]
    exact at_atom (groundPair f) false _

-- An enriched functor with a propositionally equal, but prescribed, object function.
private def copyObj {C D : DGCat k} (F : C ⟶ D) (v : C → D) (hv : F.obj = v) : C ⟶ D where
  obj := v
  map := hv ▸ F.map
  map_id := by subst v; exact F.map_id
  map_comp := by subst v; exact F.map_comp

private theorem copyObj_eq {C D : DGCat k} (F : C ⟶ D) (v : C → D) (hv : F.obj = v) :
    copyObj F v hv = F := by subst v; rfl

private structure Comparison (f : A ⟶ B) (C : Chart (A := A) (B := B)) {D : DGCat k}
    (p : C.cat ⟶ D) where
  functor : resolved f ⟶ D
  objects : functor.obj = fun x => p.obj (C.obj x)
  square : oldMap f ≫ functor = C.base ≫ p

private def aligned {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) : resolved f ⟶ D := copyObj S.functor _ S.objects

private theorem aligned_old {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) {x y : A} {n} (a : DGHom k n x y) :
    (aligned S).dgMap (X := Vertex.old x) (Y := Vertex.old y) n (atom (.old a)) =
    p.dgMap n (C.base.dgMap n a) := by
  have eqn : oldMap f ≫ aligned S = C.base ≫ p := by rw [aligned, copyObj_eq, S.square]
  exact eq_of_heq (dgMap_heq_of_eq eqn a)

private theorem atom_zero {x y n} : atom (.zero : Word f x y n) = 0 :=
  h_ext fun P s => (at_atom P s _).trans (map_zero _).symm

private theorem atom_add {x y n} (a b : Word f x y n) : atom (.add a b) = atom a + atom b :=
  h_ext fun P s => by rw [map_add, at_atom, at_atom, at_atom, value]

private theorem atom_smul {x y n} (r : k) (a : Word f x y n) : atom (.smul r a) = r • atom a :=
  h_ext fun P s => by rw [map_smul, at_atom, at_atom, value]

private theorem atom_diff {x y i} (j : ℤ) (a : Word f x y i) :
    atom (.diff j a) = diff j (atom a) :=
  h_ext fun P s => by rw [at_diff, at_atom, at_atom, value]

private theorem atom_comp {x y z i j n} (h : i + j = n) (a : Word f x y i) (b : Word f y z j) :
    atom (.comp h a b) = mulH h (atom a) (atom b) :=
  h_ext fun P s => by rw [at_mul, at_atom, at_atom, at_atom, value]

private def alignedLinear {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) (x y) (n : ℤ) : H f x y n →ₗ[k] DGHom k n (p.obj (C.obj x))
      (p.obj (C.obj y)) := (aligned S).dgMap (X := x) (Y := y) n

private def mapped {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) {x y n} (t : Word f x y n) := alignedLinear S x y n (atom t)

private theorem value_map (R : Reading f) {D : DGCat k} (p : R.cat ⟶ D)
    (S : Comparison f R.toChart p)
    (hc : ∀ {x y i j} (h : i + 1 = j) (b) (t : Word f x y j) (e),
      p.dgMap i (R.fill h b t e) = mapped S (.cell h b t))
    {x y n} (t : Word f x y n) : p.dgMap n (value R t) = mapped S t := by
  induction t with
  | old a => exact (aligned_old S a).symm
  | unit x =>
    exact (p.dgMap_dgId _).trans (((aligned S).dgMap_dgId x).symm.trans
      (congrArg (alignedLinear S x x 0) ((data f).dgId_toDGCategory x)))
  | zero => unfold mapped; rw [atom_zero, map_zero, value, map_zero]
  | add a b ha hb => unfold mapped; rw [atom_add, value, map_add, map_add, ha, hb]; rfl
  | smul r a ha => unfold mapped; rw [atom_smul, value, map_smul, map_smul, ha]; rfl
  | diff j a ha =>
    unfold mapped
    rw [value, p.dgMap_d, ha, atom_diff]
    exact ((aligned S).dgMap_d _ _ (atom a)).symm
  | comp h a b ha hb =>
    unfold mapped
    rw [value, p.dgMap_dgComp, ha, hb, atom_comp]
    exact ((aligned S).dgMap_dgComp (atom a) (atom b) h).symm.trans
      (congrArg ((aligned S).dgMap _) (congrArg id ((data f).dgComp_toDGCategory _ _ h)))
  | cell h b t _ => exact hc h b t _

-- Reinterpret each word in the resolved category itself, with the same object function
-- on both kinds of vertices. This detects closedness without enlarging its Hom spaces.
private def selfChart (f : A ⟶ B) : Chart (A := A) (B := B) :=
  ⟨resolved f, oldMap f, Vertex.fresh⟩

private def selfComparison (f : A ⟶ B) : Comparison f (selfChart f) (𝟙 (resolved f)) where
  functor := 𝟙 _
  objects := funext fun x => by cases x <;> rfl
  square := rfl

private def selfReading (f : A ⟶ B) : Reading f where
  toChart := selfChart f
  fill h b t _ := mapped (selfComparison f) (.cell h b t)

private theorem self_value {x y n} (t : Word f x y n) :
    value (selfReading f) t = mapped (selfComparison f) t :=
  value_map (selfReading f) (𝟙 _) (selfComparison f) (fun _ _ _ _ => rfl) t

private theorem fillOfSurjectiveQuasiIso {K L : Cochains k}
    (p : K ⟶ L) (hp : QuasiIso p) (onto : ∀ n, Function.Surjective (p.f n))
    {i j : ℤ} (h : i + 1 = j) (e : K.X j) (b : L.X i) (de : K.d j (j + 1) e = 0)
    (pb : p.f j e = L.d i j b) : ∃ a : K.X i, p.f i a = b ∧ K.d i j a = e := by
  obtain ⟨v, hv⟩ := ((moduleCat_quasiIsoAt_iff p i j (j + 1)
    ((ComplexShape.up ℤ).prev_eq' h) ((ComplexShape.up ℤ).next_eq' rfl)).mp
    (hp.quasiIsoAt j)).1 e de b pb.symm
  have chain (m n : ℤ) (x : K.X m) : p.f n (K.d m n x) = L.d m n (p.f m x) :=
    ConcreteCategory.congr_hom (p.comm m n).symm x
  have hz : L.d i j (b - p.f i v) = 0 := by rw [map_sub, ← chain, hv, pb, sub_self]
  let l := i - 1
  have hl : l + 1 = i := by dsimp [l]; omega
  obtain ⟨z, w, dz, hw⟩ := ((moduleCat_quasiIsoAt_iff p l i j
    ((ComplexShape.up ℤ).prev_eq' hl) ((ComplexShape.up ℤ).next_eq' h)).mp
    (hp.quasiIsoAt i)).2 (b - p.f i v) hz
  obtain ⟨w', rfl⟩ := onto l w
  refine ⟨v + (z + K.d l i w'), ?_, ?_⟩
  · rw [map_add, map_add, chain, hw]
    abel
  · rw [map_add, map_add, hv, dz, ← ConcreteCategory.comp_apply, K.d_comp_d]
    change e + (0 + 0) = e
    simp

private theorem mapped_boundary {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) {x y i j} (h : i + 1 = j) (b) (t : Word f x y j)
    (hb : value (ground f) t = ((dgHomComplex k _ _).d i j).hom b)
    (ht : diff (j + 1) (atom t) = 0) :
    ((dgHomComplex k _ _).d i j).hom (mapped S (.cell h b t)) = mapped S t :=
  ((aligned S).dgMap_d i j (atom (.cell h b t))).symm.trans
    (congrArg (alignedLinear S x y j) (cell_boundary h b t hb ht))

private theorem self_closed {x y j} (t : Word f x y j)
    (ht : dgDifferential k j (value (selfReading f) t) = 0) : diff (j + 1) (atom t) = 0 := by
  have hmap : alignedLinear (selfComparison f) x y (j + 1) (diff (j + 1) (atom t)) = 0 :=
    ((aligned (selfComparison f)).dgMap_d j (j + 1) (atom t)).trans
      ((congrArg (dgDifferential k j) (self_value t).symm).trans ht)
  have faithful (F : resolved f ⟶ resolved f) (hF : F = 𝟙 _) :
      Function.Injective (F.dgMap (X := x) (Y := y) (j + 1)) := by
    subst F
    exact fun _ _ eqn => eqn
  exact faithful _ (copyObj_eq _ _ _) (hmap.trans (map_zero _).symm)

private theorem obj_onto {E F : DGCat k} {p : E ⟶ F} (hp : IsTrivialFibration p) :
    Function.Surjective p.obj := by
  intro y
  obtain ⟨x, ⟨e⟩⟩ := hp.2.2 y
  obtain ⟨x', e', hx', _⟩ := hp.1.2 (DGHomotopyCategory.of k x) (DGHomotopyCategory.of k y) e
  exact ⟨DGHomotopyCategory.underlying k x', congrArg (DGHomotopyCategory.underlying k) hx'⟩

private theorem liftSpec {C D : DGCat k} (p : C ⟶ D) (hp : IsTrivialFibration p)
    {x y : C} {i j : ℤ} (h : i + 1 = j) (e : DGHom k j x y)
    (b : DGHom k i (p.obj x) (p.obj y)) : ∃ a : DGHom k i x y, p.dgMap i a = b ∧
    (dgDifferential k j e = 0 → p.dgMap j e = ((dgHomComplex k _ _).d i j).hom b →
      ((dgHomComplex k _ _).d i j).hom a = e) := by
  by_cases he : dgDifferential k j e = 0 ∧ p.dgMap j e = ((dgHomComplex k _ _).d i j).hom b
  · obtain ⟨a, ha, da⟩ := fillOfSurjectiveQuasiIso (p.map x y) (hp.2.1 x y) (hp.1.1 x y) h e b
      he.1 he.2
    exact ⟨a, ha, fun _ _ => da⟩
  · obtain ⟨a, ha⟩ := hp.1.1 x y i b
    exact ⟨a, ha, fun hd hb => (he ⟨hd, hb⟩).elim⟩

-- For a cell choose a preimage with the required differential whenever compatible;
-- an unrestricted preimage suffices when no boundary equation is imposed.
private def liftedReading {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) (hp : IsTrivialFibration p) : Reading f where
  toChart := C
  fill h b t e := (liftSpec p hp h e (mapped S (.cell h b t))).choose

private theorem lifted_value {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) (hp : IsTrivialFibration p) {x y n} (t : Word f x y n) :
    p.dgMap n (value (liftedReading S hp) t) = mapped S t :=
  value_map (liftedReading S hp) p S
    (fun h b t e => (liftSpec p hp h e (mapped S (.cell h b t))).choose_spec.1) t

-- The tautological coordinate converts joint closedness into closedness of the word.
-- Its boundary then has the right image under the bottom functor of the lifting square.
private def liftPair {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) (hp : IsTrivialFibration p) : TestPair f where
  read s := if s then liftedReading S hp else selfReading f
  boundary h b t hb hd s := by
    have ht := self_closed t (hd false)
    cases s with
    | false =>
      exact ((congrArg (fun a => ((dgHomComplex k _ _).d _ _).hom a)
        (self_value (.cell h b t))).trans (mapped_boundary (selfComparison f) h b t hb ht)).trans
          (self_value t).symm
    | true =>
      exact (liftSpec p hp h (value (liftedReading S hp) t) (mapped S (.cell h b t))).choose_spec.2
        (hd true) ((lifted_value S hp t).trans (mapped_boundary S h b t hb ht).symm)

private theorem lift_square {C : Chart (A := A) (B := B)} {D : DGCat k} {p : C.cat ⟶ D}
    (S : Comparison f C p) (hp : IsTrivialFibration p) :
    readMap (liftPair S hp) true ≫ p = S.functor := by
  refine Eq.trans ?_ (copyObj_eq S.functor _ S.objects)
  refine dgFunctor_ext (F := readMap (liftPair S hp) true ≫ p) (G := aligned S) (fun _ => rfl) ?_
  intro x y n a
  obtain ⟨t, rfl⟩ := atom_onto (f := f) (x := x) (y := y) (n := n) a
  exact heq_of_eq ((congrArg (p.dgMap n) (at_atom (liftPair S hp) true t)).trans
    (lifted_value S hp t))

open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
open MathlibExt.CategoryTheory.DGMoritaCospanModels

private theorem old_cofibration (f : A ⟶ B) : dgCofibrations k (oldMap f) := by
  intro E F p hp a b comm
  let C : Chart (A := A) (B := B) := ⟨E, a, fun y => (obj_onto hp (b.obj (.fresh y))).choose⟩
  let S : Comparison f C p := {
    functor := b
    objects := funext fun x => by
      cases x with
      | old x => exact (congrArg (fun q : A ⟶ F => q.obj x) comm).symm
      | fresh y => exact (obj_onto hp (b.obj (.fresh y))).choose_spec.symm
    square := comm.symm }
  exact ⟨readMap (liftPair S hp) true, old_read _ _, lift_square S hp⟩

private def emptyDG (k : Type u) [Field k] : DGCat k where
  carrier := PEmpty.{u + 1}
  dg := {
    Hom x := nomatch x
    id x := nomatch x
    comp x := nomatch x
    id_comp x := nomatch x
    comp_id x := nomatch x
    assoc x := nomatch x }

private def initialMap (C : DGCat k) : emptyDG k ⟶ C where
  obj x := nomatch x
  map x := nomatch x
  map_id x := nomatch x
  map_comp x := nomatch x

private theorem initial_unique {C : DGCat k} (a b : emptyDG k ⟶ C) : a = b :=
  dgFunctor_ext (fun x => nomatch x) (fun x => nomatch x)

private theorem resolved_cofibrant (C : DGCat k) : IsCofibrant (resolved (initialMap C)) := by
  intro D E p hp b
  obtain ⟨l, _, hl⟩ := old_cofibration (initialMap C) D E p hp (initialMap D) b (initial_unique _ _)
  exact ⟨l, hl⟩

public section

/-- Rectify the general cospan through all three actual augmented source objects and maps. -/
noncomputable def dg_cospan_resolution (k : Type u) [Field k] (B X Y : DGCat k)
    (f : B ⟶ X) (g : B ⟶ Y) : CospanResolution f g :=
  let q := aug (initialMap B)
  { base := resolved (initialMap B)
    left := resolved (q ≫ f)
    right := resolved (q ≫ g)
    resolvedF := oldMap (q ≫ f)
    resolvedG := oldMap (q ≫ g)
    baseAugmentation := q
    leftAugmentation := aug (q ≫ f)
    rightAugmentation := aug (q ≫ g)
    base_weak := aug_weak _
    left_weak := aug_weak _
    right_weak := aug_weak _
    f_eq := old_read (groundPair (q ≫ f)) false
    g_eq := old_read (groundPair (q ≫ g)) false
    base_cofibrant := resolved_cofibrant B
    f_cofibration := old_cofibration _
    g_cofibration := old_cofibration _ }

end

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
