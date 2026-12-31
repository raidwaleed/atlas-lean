/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGSource.DGFunctor

/-!
# Geometric leg of an ordinary realization, part 1 of 3: evaluation and coefficients

The geometric leg of an ordinary realization is a quasi-isomorphism on Hom complexes
(`native_ordinary_geometric_realization_rHom_quasiIso`). The map of the proof, in 11 steps, is at
the top of the module that proves it,
`MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization`, which comes with part 3. The
other files form three parts, and this is the first file of part 1.

* **Part 1** (steps 1 to 4) takes nothing from the other parts. The leg is a quasi-isomorphism if
  and only if the frame detects the classes between realized objects (`quasiIso_iff_detect`). The
  frame gives *tests*, complexes on the base change to the coefficients, and it detects these
  classes if the evaluation from a colimit of the tests, weighted by a cofibrant module, has a
  derived section (`cancel_split`). The tests have no map to the cone of the evaluation if their
  derived maps to the shifts of the colimit all come from the weight (`Weighted.cone_orthogonal`).
  If the tests are compact for sums of complexes built from them (`CompactOnBuilt`, by parts 2 and
  3), this reduces to representable weights (`exact_of_cellular`), so to pairs of tests, and then to
  a change of coefficients, which part 1 reduces to perfect complexes on affine schemes flat over
  the base (`Restriction.on_spectrum`, from `AffineFormula`).
* **Part 2** (steps 4 to 8, from `CoveringComplex`) proves the statements on affine schemes that
  part 1 leaves open, and builds complexes from the charts of an atlas.
* **Part 3** (steps 9 to 11, from `CentralCone`) shows, by descent along the atlas, that the cone of
  the evaluation vanishes, and proves the theorem.
-/

/-!
# Cohomology of the Hom complexes of a DG category

For objects `X`, `Y` of a DG category and an integer `n`, `DGExt R n X Y` is the module of closed
morphisms of degree `n` modulo boundaries. Composition of homogeneous morphisms descends to a
bilinear, associative and unital composition of these classes, and a DG functor acts on them.

`DGCone f c` records a strict cone `c` of a closed morphism `f : X ⟶ Y` of degree zero: the
inclusion and projection of the two blocks, with their differentials. Both long exact sequences
of a cone are proved here in elementwise form, one for maps into it and one for maps out of it.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology

open _root_.CategoryTheory
open MathlibExt.DGSource

universe v u u'

variable (R : Type v) [CommRing R] {C : Type u} [DGCategory R C]

/- The boundaries of degree `n`: differentials of morphisms of degree `n - 1`. -/
def boundaries (n : ℤ) (X Y : C) : Submodule R (DGHom R n X Y) :=
  LinearMap.range ((dgHomComplex R X Y).d (n - 1) n).hom

/- The closed morphisms of degree `n`. -/
def cycles (n : ℤ) (X Y : C) : Submodule R (DGHom R n X Y) :=
  LinearMap.ker (dgDifferential R n)

variable {R}

private theorem mem_cycles {n : ℤ} {X Y : C} {f : DGHom R n X Y} :
    f ∈ cycles R n X Y ↔ dgDifferential R n f = 0 := Iff.rfl

/- An element of degree `n` is a boundary iff it is `d g` for some `g` of degree `m`. -/
theorem mem_boundaries {m n : ℤ} (h : m + 1 = n) {X Y : C} {f : DGHom R n X Y} :
    f ∈ boundaries R n X Y ↔ ∃ g : DGHom R m X Y, ((dgHomComplex R X Y).d m n).hom g = f := by
  obtain rfl : m = n - 1 := by omega
  exact Iff.rfl

/- An element of degree `n + 1` is a boundary iff it is the differential of some `g`. -/
theorem mem_boundaries_succ {n : ℤ} {X Y : C} {f : DGHom R (n + 1) X Y} :
    f ∈ boundaries R (n + 1) X Y ↔ ∃ g : DGHom R n X Y, dgDifferential R n g = f :=
  mem_boundaries rfl

variable (R)

/- The degree-`n` cohomology of the Hom complex from `X` to `Y`: closed morphisms of degree `n`
modulo boundaries. -/
def DGExt (n : ℤ) (X Y : C) : Type v :=
  cycles R n X Y ⧸ (boundaries R n X Y).comap (cycles R n X Y).subtype

/- The cohomology classes of degree `n` form an additive group. -/
instance dgExtAddCommGroup (n : ℤ) (X Y : C) : AddCommGroup (DGExt R n X Y) :=
  inferInstanceAs (AddCommGroup (cycles R n X Y ⧸ (boundaries R n X Y).comap _))

private instance dgExtModule (n : ℤ) (X Y : C) : Module R (DGExt R n X Y) :=
  inferInstanceAs (Module R (cycles R n X Y ⧸ (boundaries R n X Y).comap _))

variable {R}

namespace DGExt

/- The class of a closed morphism. -/
def mk {n : ℤ} {X Y : C} (f : DGHom R n X Y) (hf : dgDifferential R n f = 0) : DGExt R n X Y :=
  Submodule.Quotient.mk (⟨f, hf⟩ : cycles R n X Y)

/- Every class is represented by a closed morphism. -/
theorem exists_rep {n : ℤ} {X Y : C} (x : DGExt R n X Y) :
    ∃ (f : DGHom R n X Y) (hf : dgDifferential R n f = 0), mk f hf = x := by
  obtain ⟨⟨f, hf⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨f, hf, rfl⟩

private theorem mk_eq_zero_iff {n : ℤ} {X Y : C} {f : DGHom R n X Y}
    {hf : dgDifferential R n f = 0} :
    mk f hf = 0 ↔ f ∈ boundaries R n X Y :=
  (Submodule.Quotient.mk_eq_zero _).trans Iff.rfl

/- The class of `f` is zero iff `f` is the differential of some `g`. -/
theorem mk_eq_zero_iff_exists {m n : ℤ} (h : m + 1 = n) {X Y : C} {f : DGHom R n X Y}
    {hf : dgDifferential R n f = 0} :
    mk f hf = 0 ↔ ∃ g : DGHom R m X Y, ((dgHomComplex R X Y).d m n).hom g = f :=
  mk_eq_zero_iff.trans (mem_boundaries h)

/- Two closed morphisms have the same class iff their difference is a boundary. -/
theorem mk_eq_mk_iff {n : ℤ} {X Y : C} {f g : DGHom R n X Y} {hf : dgDifferential R n f = 0}
    {hg : dgDifferential R n g = 0} :
    mk f hf = mk g hg ↔ f - g ∈ boundaries R n X Y :=
  (Submodule.Quotient.eq _).trans Iff.rfl

/- The class of a sum is the sum of the classes. -/
theorem mk_add {n : ℤ} {X Y : C} {f g : DGHom R n X Y} (hf : dgDifferential R n f = 0)
    (hg : dgDifferential R n g = 0) :
    mk f hf + mk g hg = mk (f + g) (by rw [map_add, hf, hg, add_zero]) := rfl

/- The class of `-f` is minus the class of `f`. -/
theorem mk_neg {n : ℤ} {X Y : C} {f : DGHom R n X Y} (hf : dgDifferential R n f = 0) :
    -mk f hf = mk (-f) (by rw [map_neg, hf, neg_zero]) := rfl

/- The composite of closed morphisms is closed. -/
theorem dgComp_closed {X Y Z : C} {p q n : ℤ} {f : DGHom R p X Y} {g : DGHom R q Y Z}
    (hf : dgDifferential R p f = 0) (hg : dgDifferential R q g = 0) (h : p + q = n) :
    dgDifferential R n (dgComp R f g h) = 0 := by
  rw [dgDifferential_dgComp, hf, hg, zero_dgComp, dgComp_zero, smul_zero, add_zero]

private theorem dgComp_mem_boundaries_left {X Y Z : C} {p q n : ℤ} {f : DGHom R p X Y}
    {g : DGHom R q Y Z} (hf : f ∈ boundaries R p X Y) (hg : dgDifferential R q g = 0)
    (h : p + q = n) : dgComp R f g h ∈ boundaries R n X Z := by
  obtain ⟨w, rfl⟩ := (mem_boundaries (m := p - 1) (by omega)).1 hf
  refine (mem_boundaries (m := n - 1) (by omega)).2 ⟨dgComp R w g (by omega), ?_⟩
  rw [dgHomComplex_d_dgComp R (by omega : p - 1 + 1 = p) (rfl : q + 1 = q + 1) (by omega) w g]
  have : ((dgHomComplex R Y Z).d q (q + 1)).hom g = 0 := hg
  rw [this, dgComp_zero, smul_zero, add_zero]

private theorem dgComp_mem_boundaries_right {X Y Z : C} {p q n : ℤ} {f : DGHom R p X Y}
    {g : DGHom R q Y Z} (hf : dgDifferential R p f = 0) (hg : g ∈ boundaries R q Y Z)
    (h : p + q = n) : dgComp R f g h ∈ boundaries R n X Z := by
  obtain ⟨w, rfl⟩ := (mem_boundaries (m := q - 1) (by omega)).1 hg
  refine (mem_boundaries (m := n - 1) (by omega)).2 ⟨p.negOnePow • dgComp R f w (by omega), ?_⟩
  rw [map_zsmul_unit, dgHomComplex_d_dgComp R (rfl : p + 1 = p + 1) (by omega : q - 1 + 1 = q)
    (by omega) f w]
  have : ((dgHomComplex R X Y).d p (p + 1)).hom f = 0 := hf
  rw [this, zero_dgComp, zero_add, smul_smul, Int.units_mul_self, one_smul]

/- Composition of classes of closed morphisms: `x.comp y h` is `x` followed by `y`. -/
def comp {X Y Z : C} {p q n : ℤ} (x : DGExt R p X Y) (y : DGExt R q Y Z) (h : p + q = n) :
    DGExt R n X Z :=
  Quotient.liftOn₂' x y (fun f g => mk (dgComp R f.1 g.1 h) (dgComp_closed f.2 g.2 h)) (by
    rintro ⟨f, hf⟩ ⟨g, hg⟩ ⟨f', hf'⟩ ⟨g', hg'⟩ h₁ h₂
    rw [Submodule.quotientRel_def] at h₁ h₂
    refine mk_eq_mk_iff.2 ?_
    have e : dgComp R f g h - dgComp R f' g' h =
        dgComp R (f - f') g h + dgComp R f' (g - g') h := by
      simp only [sub_eq_add_neg, add_dgComp, dgComp_add, neg_dgComp, dgComp_neg]
      abel
    rw [e]
    exact add_mem (dgComp_mem_boundaries_left h₁ hg h) (dgComp_mem_boundaries_right hf' h₂ h))

/- The composite of classes is the class of the composite. -/
theorem mk_comp_mk {X Y Z : C} {p q n : ℤ} {f : DGHom R p X Y} {g : DGHom R q Y Z}
    (hf : dgDifferential R p f = 0) (hg : dgDifferential R q g = 0) (h : p + q = n) :
    (mk f hf).comp (mk g hg) h = mk (dgComp R f g h) (dgComp_closed hf hg h) := rfl

/- Composition of classes is additive on the left. -/
@[simp]
theorem add_comp {X Y Z : C} {p q n : ℤ} (x x' : DGExt R p X Y) (y : DGExt R q Y Z)
    (h : p + q = n) : (x + x').comp y h = x.comp y h + x'.comp y h := by
  obtain ⟨f, hf, rfl⟩ := x.exists_rep
  obtain ⟨f', hf', rfl⟩ := x'.exists_rep
  obtain ⟨g, hg, rfl⟩ := y.exists_rep
  simp only [mk_add, mk_comp_mk, add_dgComp]

/- Composition of classes is additive on the right. -/
@[simp]
theorem comp_add {X Y Z : C} {p q n : ℤ} (x : DGExt R p X Y) (y y' : DGExt R q Y Z)
    (h : p + q = n) : x.comp (y + y') h = x.comp y h + x.comp y' h := by
  obtain ⟨f, hf, rfl⟩ := x.exists_rep
  obtain ⟨g, hg, rfl⟩ := y.exists_rep
  obtain ⟨g', hg', rfl⟩ := y'.exists_rep
  simp only [mk_add, mk_comp_mk, dgComp_add]

/- Composition with a fixed class on the right, as an additive map. -/
def compRight {X Y Z : C} {p q n : ℤ} (y : DGExt R q Y Z) (h : p + q = n) :
    DGExt R p X Y →+ DGExt R n X Z :=
  AddMonoidHom.mk' (fun x => x.comp y h) (fun _ _ => add_comp _ _ _ _)

/- Composition with a fixed class on the left, as an additive map. -/
def compLeft {X Y Z : C} {p q n : ℤ} (x : DGExt R p X Y) (h : p + q = n) :
    DGExt R q Y Z →+ DGExt R n X Z :=
  AddMonoidHom.mk' (fun y => x.comp y h) (fun _ _ => comp_add _ _ _ _)

/- The value of `compRight y h` at `x` is `x.comp y h`. -/
@[simp]
theorem compRight_apply {X Y Z : C} {p q n : ℤ} (x : DGExt R p X Y) (y : DGExt R q Y Z)
    (h : p + q = n) : compRight y h x = x.comp y h := rfl

/- The value of `compLeft x h` at `y` is `x.comp y h`. -/
@[simp]
theorem compLeft_apply {X Y Z : C} {p q n : ℤ} (x : DGExt R p X Y) (y : DGExt R q Y Z)
    (h : p + q = n) : compLeft x h y = x.comp y h := rfl

/- Composition with a zero class on the left is zero. -/
@[simp]
theorem zero_comp {X Y Z : C} {p q n : ℤ} (y : DGExt R q Y Z) (h : p + q = n) :
    (0 : DGExt R p X Y).comp y h = 0 := (compRight y h).map_zero

/- Composition with a zero class on the right is zero. -/
@[simp]
theorem comp_zero {X Y Z : C} {p q n : ℤ} (x : DGExt R p X Y) (h : p + q = n) :
    x.comp (0 : DGExt R q Y Z) h = 0 := (compLeft x h).map_zero

/- Composition of classes commutes with subtraction on the left. -/
@[simp]
theorem sub_comp {X Y Z : C} {p q n : ℤ} (x x' : DGExt R p X Y) (y : DGExt R q Y Z)
    (h : p + q = n) : (x - x').comp y h = x.comp y h - x'.comp y h := (compRight y h).map_sub x x'

/- Composition of classes commutes with subtraction on the right. -/
@[simp]
theorem comp_sub {X Y Z : C} {p q n : ℤ} (x : DGExt R p X Y) (y y' : DGExt R q Y Z)
    (h : p + q = n) : x.comp (y - y') h = x.comp y h - x.comp y' h := (compLeft x h).map_sub y y'

/- Composition of classes commutes with finite sums on the left. -/
theorem sum_comp {ι : Type*} (s : Finset ι) {X Y Z : C} {p q n : ℤ} (x : ι → DGExt R p X Y)
    (y : DGExt R q Y Z) (h : p + q = n) :
    (∑ i ∈ s, x i).comp y h = ∑ i ∈ s, (x i).comp y h := map_sum (compRight y h) x s

/- Composition of classes is associative. -/
theorem comp_assoc {W X Y Z : C} {p q r pq qr n : ℤ} (x : DGExt R p W X) (y : DGExt R q X Y)
    (z : DGExt R r Y Z) (hpq : p + q = pq) (hqr : q + r = qr) (hn : p + q + r = n) :
    (x.comp y hpq).comp z (by omega : pq + r = n) = x.comp (y.comp z hqr) (by omega) := by
  obtain ⟨f, hf, rfl⟩ := x.exists_rep
  obtain ⟨g, hg, rfl⟩ := y.exists_rep
  obtain ⟨k, hk, rfl⟩ := z.exists_rep
  simp only [mk_comp_mk, dgComp_assoc R f g k hpq hqr hn]

variable (R) in
/- The class of the identity. -/
def id (X : C) : DGExt R 0 X X := mk (dgId R X) (dgDifferential_dgId R X)

/- The identity class is a left unit for composition. -/
@[simp]
theorem id_comp {X Y : C} {n : ℤ} (x : DGExt R n X Y) : (id R X).comp x (zero_add n) = x := by
  obtain ⟨f, hf, rfl⟩ := x.exists_rep
  simp only [id, mk_comp_mk, dgId_dgComp]

/- The identity class is a right unit for composition. -/
@[simp]
theorem comp_id {X Y : C} {n : ℤ} (x : DGExt R n X Y) : x.comp (id R Y) (add_zero n) = x := by
  obtain ⟨f, hf, rfl⟩ := x.exists_rep
  simp only [id, mk_comp_mk, dgComp_dgId]

/-! ### The action of a DG functor -/

section Functor

variable {D : Type u'} [DGCategory R D]
  (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)

private theorem dgMap_mem_boundaries {n : ℤ} {X Y : C} {f : DGHom R n X Y}
    (hf : f ∈ boundaries R n X Y) : F.dgMap n f ∈ boundaries R n (F.obj X) (F.obj Y) := by
  obtain ⟨w, rfl⟩ := (mem_boundaries (m := n - 1) (by omega)).1 hf
  exact (mem_boundaries (m := n - 1) (by omega)).2 ⟨F.dgMap (n - 1) w, (F.dgMap_d (n - 1) n w).symm⟩

/- A DG functor acts on classes of closed morphisms. -/
def map {n : ℤ} {X Y : C} : DGExt R n X Y →+ DGExt R n (F.obj X) (F.obj Y) :=
  AddMonoidHom.mk' (fun x => Quotient.liftOn' x
    (fun f => mk (F.dgMap n f.1) (F.dgDifferential_dgMap_eq_zero f.2)) (by
      rintro ⟨f, hf⟩ ⟨g, hg⟩ h
      rw [Submodule.quotientRel_def] at h
      refine mk_eq_mk_iff.2 ?_
      rw [← map_sub]
      exact dgMap_mem_boundaries F h)) (by
    intro x y
    obtain ⟨f, hf, rfl⟩ := x.exists_rep
    obtain ⟨g, hg, rfl⟩ := y.exists_rep
    refine mk_eq_mk_iff.2 ?_
    have e : F.dgMap n (f + g) - (F.dgMap n f + F.dgMap n g) = 0 := by rw [map_add, sub_self]
    exact e ▸ zero_mem _)

/- A DG functor sends the class of `f` to the class of its image. -/
theorem map_mk {n : ℤ} {X Y : C} {f : DGHom R n X Y} (hf : dgDifferential R n f = 0) :
    map F (mk f hf) = mk (F.dgMap n f) (F.dgDifferential_dgMap_eq_zero hf) := rfl

end Functor

end DGExt

/-! ### Strict cones -/

/- A strict cone `c` of a closed morphism `f : a ⟶ b` of degree zero in a DG category: a
decomposition of `c` into `b` and the shift of `a`, whose only differential off the diagonal
is `f`. -/
structure DGCone {a b : C} (f : DGHom R 0 a b) (c : C) where
  /- The inclusion of the target. -/
  i : DGHom R 0 b c
  /- The inclusion of the source, of degree `-1`. -/
  j : DGHom R (-1) a c
  /- The projection onto the source, of degree `1`. -/
  p : DGHom R 1 c a
  /- The projection onto the target. -/
  q : DGHom R 0 c b
  /- The inclusion of the target followed by its projection is the identity. -/
  i_q : dgComp R i q (add_zero 0) = dgId R b
  /- The inclusion of the source followed by its projection is the identity. -/
  j_p : dgComp R j p (by omega) = dgId R a
  /- The target inclusion followed by the source projection is zero. -/
  i_p : dgComp R i p (zero_add 1) = 0
  /- The source inclusion followed by the target projection is zero. -/
  j_q : dgComp R j q (add_zero (-1)) = 0
  /- The two projections followed by their inclusions add up to the identity. -/
  sum : dgComp R p j (by omega) + dgComp R q i (add_zero 0) = dgId R c
  /- The inclusion of the target is closed. -/
  d_i : dgDifferential R 0 i = 0
  /- The projection onto the source is closed. -/
  d_p : dgDifferential R 1 p = 0
  /- The differential of `j` is `f` followed by `i`. -/
  d_j : ((dgHomComplex R a c).d (-1) 0).hom j = dgComp R f i (add_zero 0)
  /- The differential of `q` is `p` followed by `f`. -/
  d_q : dgDifferential R 0 q = dgComp R p f (add_zero 1)

namespace DGCone

variable {a b c : C} {f : DGHom R 0 a b} (K : DGCone f c)

include K in
/- The morphism of a strict cone is closed. -/
theorem closed : dgDifferential R 0 f = 0 := by
  have h : dgDifferential R 0 (dgComp R f K.i (add_zero 0)) = 0 := by
    rw [← K.d_j]
    exact congrArg (fun φ => φ.hom K.j) ((dgHomComplex R a c).d_comp_d (-1) 0 1)
  rw [dgDifferential_dgComp, K.d_i, dgComp_zero, smul_zero, add_zero] at h
  have h' := congrArg (fun t => dgComp R t K.q (add_zero (0 + 1))) h
  simpa only [zero_dgComp, dgComp_assoc R _ K.i K.q (add_zero _) (add_zero 0) (add_zero _), K.i_q,
    dgComp_dgId] using h'

/- The class of the morphism of a strict cone. -/
def cls : DGExt R 0 a b := DGExt.mk f K.closed

/- The class of the inclusion of the target into a cone. -/
def iota : DGExt R 0 b c := DGExt.mk K.i K.d_i

/- The class of the projection of a cone onto the shifted source. -/
def pi : DGExt R 1 c a := DGExt.mk K.p K.d_p

/- The class of `f` followed by the inclusion `K.iota` is zero. -/
theorem comp_iota : K.cls.comp K.iota (add_zero 0) = 0 := by
  rw [cls, iota, DGExt.mk_comp_mk, DGExt.mk_eq_zero_iff_exists (m := -1) (by omega)]
  exact ⟨K.j, K.d_j⟩

/- The projection `K.pi` followed by the class of `f` is zero. -/
theorem pi_comp : K.pi.comp K.cls (add_zero 1) = 0 := by
  rw [cls, pi, DGExt.mk_comp_mk, DGExt.mk_eq_zero_iff_exists (m := 0) (by omega)]
  exact ⟨K.q, K.d_q⟩

private theorem mk_eq_zero_succ {n : ℤ} {X Y : C} {g : DGHom R (n + 1) X Y}
    {hg : dgDifferential R (n + 1) g = 0} :
    DGExt.mk g hg = 0 ↔ ∃ w : DGHom R n X Y, dgDifferential R n w = g :=
  DGExt.mk_eq_zero_iff_exists rfl

/- Exactness at the target of `f`, for maps into the terms of a cone. -/
theorem exists_comp_eq {z : C} {n : ℤ} (x : DGExt R n z b)
    (hx : x.comp K.iota (add_zero n) = 0) :
    ∃ y : DGExt R n z a, y.comp K.cls (add_zero n) = x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, hg, rfl⟩ := x.exists_rep
  rw [iota, DGExt.mk_comp_mk, mk_eq_zero_succ] at hx
  obtain ⟨w, hw⟩ := hx
  have h₁ : dgDifferential R (m + 1) (dgComp R w K.p rfl) = 0 := by
    rw [dgDifferential_dgComp, K.d_p, dgComp_zero, smul_zero, add_zero, hw,
      dgComp_assoc R g K.i K.p (add_zero _) (zero_add 1) (by omega), K.i_p, dgComp_zero]
  have h₂ : dgDifferential R m (dgComp R w K.q (add_zero m)) =
      g + m.negOnePow • dgComp R (dgComp R w K.p rfl) f (add_zero (m + 1)) := by
    rw [dgDifferential_dgComp, K.d_q, hw,
      dgComp_assoc R g K.i K.q (add_zero _) (add_zero 0) (by omega), K.i_q, dgComp_dgId,
      dgComp_assoc R w K.p f rfl (add_zero 1) (by omega)]
  refine ⟨DGExt.mk ((m + 1).negOnePow • dgComp R w K.p rfl) (by
    rw [map_zsmul_unit, h₁, smul_zero]), ?_⟩
  rw [cls, DGExt.mk_comp_mk, DGExt.mk_eq_mk_iff, mem_boundaries_succ]
  refine ⟨-dgComp R w K.q (add_zero m), ?_⟩
  rw [map_neg, h₂, units_smul_dgComp, Int.negOnePow_succ, Units.neg_smul]
  abel

/- Exactness at the cone, for maps into the terms of a cone. -/
theorem exists_comp_iota_eq {z : C} {n m : ℤ} (h : n + 1 = m) (x : DGExt R n z c)
    (hx : x.comp K.pi h = 0) :
    ∃ y : DGExt R n z b, y.comp K.iota (add_zero n) = x := by
  subst h
  obtain ⟨g, hg, rfl⟩ := x.exists_rep
  rw [pi, DGExt.mk_comp_mk, mk_eq_zero_succ] at hx
  obtain ⟨w, hw⟩ := hx
  have h₁ : dgDifferential R n (dgComp R g K.q (add_zero n) - n.negOnePow •
      dgComp R w f (add_zero n)) = 0 := by
    rw [map_sub, map_zsmul_unit, dgDifferential_dgComp, dgDifferential_dgComp, hg, zero_dgComp,
      zero_add, K.d_q, K.closed, dgComp_zero, smul_zero, add_zero, hw,
      dgComp_assoc R g K.p f rfl (add_zero 1) (by omega), sub_self]
  refine ⟨DGExt.mk _ h₁, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [iota, DGExt.mk_comp_mk, DGExt.mk_eq_mk_iff, mem_boundaries_succ]
  refine ⟨-dgComp R w K.j (by omega), ?_⟩
  have h₂ := dgHomComplex_d_dgComp R (X := z) (Y := a) (Z := c) (p := m + 1) (q := -1)
    (n := m) (p' := m + 1 + 1) (q' := 0) (n' := m + 1) rfl (by omega) rfl w K.j (by omega)
  have h₃ := congrArg (fun t => dgComp R g t (add_zero (m + 1))) K.sum
  simp only [dgComp_add, dgComp_dgId] at h₃
  rw [map_neg]
  refine (congrArg Neg.neg h₂).trans ?_
  rw [K.d_j]
  have h₄ : ((dgHomComplex R z a).d (m + 1) (m + 1 + 1)).hom w = dgComp R g K.p rfl := hw
  rw [h₄, dgComp_assoc R g K.p K.j rfl (by omega : (1 : ℤ) + -1 = 0) (by omega),
    sub_eq_add_neg (dgComp R g K.q _), add_dgComp, neg_dgComp, units_smul_dgComp,
    dgComp_assoc R w f K.i (add_zero _) (add_zero 0) (by omega),
    dgComp_assoc R g K.q K.i (add_zero _) (add_zero 0) (by omega)]
  generalize dgComp R g (dgComp R K.p K.j _) _ = A at *
  generalize dgComp R g (dgComp R K.q K.i _) _ = B at *
  rw [← h₃]
  abel

/- Exactness at the source of `f`, for maps into the terms of a cone. -/
theorem exists_comp_pi_eq {z : C} {n m : ℤ} (h : n + 1 = m) (x : DGExt R m z a)
    (hx : x.comp K.cls (add_zero m) = 0) :
    ∃ y : DGExt R n z c, y.comp K.pi h = x := by
  subst h
  obtain ⟨g, hg, rfl⟩ := x.exists_rep
  rw [cls, DGExt.mk_comp_mk, mk_eq_zero_succ] at hx
  obtain ⟨w, hw⟩ := hx
  have h₂ := dgHomComplex_d_dgComp R (X := z) (Y := a) (Z := c) (p := n + 1) (q := -1)
    (n := n) (p' := n + 1 + 1) (q' := 0) (n' := n + 1) rfl (by omega) rfl g K.j (by omega)
  have h₄ : ((dgHomComplex R z a).d (n + 1) (n + 1 + 1)).hom g = 0 := hg
  rw [h₄, zero_dgComp, zero_add, K.d_j] at h₂
  have h₂' : dgDifferential R n (dgComp R g K.j (by omega)) =
    (n + 1).negOnePow • dgComp R g (dgComp R f K.i (add_zero 0)) (add_zero (n + 1)) := h₂
  have h₁ : dgDifferential R n (dgComp R g K.j (by omega) + n.negOnePow •
      dgComp R w K.i (add_zero n)) = 0 := by
    rw [map_add, map_zsmul_unit, h₂', dgDifferential_dgComp, K.d_i, dgComp_zero, smul_zero,
      add_zero, hw, dgComp_assoc R g f K.i (add_zero _) (add_zero 0) (by omega),
      Int.negOnePow_succ, Units.neg_smul, neg_add_cancel]
  refine ⟨DGExt.mk _ h₁, ?_⟩
  rw [pi, DGExt.mk_comp_mk]
  congr 1
  rw [add_dgComp, units_smul_dgComp,
    dgComp_assoc R g K.j K.p (by omega) (by omega : (-1 : ℤ) + 1 = 0) (by omega), K.j_p,
      dgComp_dgId, dgComp_assoc R w K.i K.p (add_zero _) (zero_add 1) (by omega), K.i_p,
    dgComp_zero, smul_zero, add_zero]

/- Exactness at the target of `f`, for maps out of the terms of a cone. -/
theorem exists_iota_comp_eq {z : C} {n : ℤ} (x : DGExt R n b z)
    (hx : K.cls.comp x (zero_add n) = 0) :
    ∃ y : DGExt R n c z, K.iota.comp y (zero_add n) = x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨g, hg, rfl⟩ := x.exists_rep
  rw [cls, DGExt.mk_comp_mk, mk_eq_zero_succ] at hx
  obtain ⟨w, hw⟩ := hx
  have h₁ : dgDifferential R (m + 1) (dgComp R K.q g (zero_add _) +
      dgComp R K.p w (add_comm 1 m)) = 0 := by
    have e₁ : dgDifferential R (m + 1) (dgComp R K.q g (zero_add _)) =
        dgComp R K.p (dgComp R f g (zero_add _)) (by omega) := by
      rw [dgDifferential_dgComp, hg, dgComp_zero, smul_zero, add_zero, K.d_q,
        ← dgComp_assoc R K.p f g (add_zero 1) (zero_add _) (by omega)]
    have e₂ : dgDifferential R (m + 1) (dgComp R K.p w (add_comm 1 m)) =
        -dgComp R K.p (dgComp R f g (zero_add _)) (by omega) := by
      rw [dgDifferential_dgComp, K.d_p, zero_dgComp, hw, Int.negOnePow_one, Units.neg_smul,
        one_smul]
      exact zero_add _
    rw [map_add, e₁, e₂, add_neg_cancel]
  refine ⟨DGExt.mk _ h₁, ?_⟩
  rw [iota, DGExt.mk_comp_mk]
  congr 1
  rw [dgComp_add, ← dgComp_assoc R K.i K.q g (add_zero 0) (zero_add _) (by omega), K.i_q,
    dgId_dgComp, ← dgComp_assoc R K.i K.p w (zero_add 1) (add_comm 1 m) (by omega), K.i_p,
    zero_dgComp, add_zero]

/- Exactness at the cone, for maps out of the terms of a cone. -/
theorem exists_pi_comp_eq {z : C} {n m : ℤ} (h : 1 + n = m) (x : DGExt R m c z)
    (hx : K.iota.comp x (zero_add m) = 0) :
    ∃ y : DGExt R n a z, K.pi.comp y h = x := by
  obtain rfl : m = n + 1 := by omega
  obtain ⟨g, hg, rfl⟩ := x.exists_rep
  rw [iota, DGExt.mk_comp_mk, mk_eq_zero_succ] at hx
  obtain ⟨w, hw⟩ := hx
  have h₂ := dgHomComplex_d_dgComp R (X := a) (Y := c) (Z := z) (p := -1) (q := n + 1)
    (n := n) (p' := 0) (q' := n + 1 + 1) (n' := n + 1) (by omega) rfl rfl K.j g (by omega)
  have h₄ : ((dgHomComplex R c z).d (n + 1) (n + 1 + 1)).hom g = 0 := hg
  rw [h₄, dgComp_zero, smul_zero, add_zero, K.d_j] at h₂
  have h₂' : dgDifferential R n (dgComp R K.j g (by omega)) =
    dgComp R (dgComp R f K.i (add_zero 0)) g (zero_add (n + 1)) := h₂
  have h₁ : dgDifferential R n (dgComp R K.j g (by omega) - dgComp R f w (zero_add n)) = 0 := by
    rw [map_sub, h₂', dgDifferential_dgComp, K.closed, zero_dgComp, zero_add, hw,
      Int.negOnePow_zero, one_smul,
      dgComp_assoc R f K.i g (add_zero 0) (zero_add _) (by omega), sub_self]
  refine ⟨DGExt.mk _ h₁, ?_⟩
  rw [pi, DGExt.mk_comp_mk, DGExt.mk_eq_mk_iff, mem_boundaries_succ]
  refine ⟨-dgComp R K.q w (zero_add n), ?_⟩
  have h₃ := congrArg (fun t => dgComp R t g (zero_add (n + 1))) K.sum
  simp only [add_dgComp, dgId_dgComp] at h₃
  rw [map_neg, dgDifferential_dgComp, K.d_q, hw, Int.negOnePow_zero, one_smul,
    sub_eq_add_neg (dgComp R K.j g _), dgComp_add, dgComp_neg,
    ← dgComp_assoc R K.p K.j g (by omega : (1 : ℤ) + -1 = 0) (by omega) (by omega),
    ← dgComp_assoc R K.p f w (add_zero 1) (zero_add n) (by omega),
    ← dgComp_assoc R K.q K.i g (add_zero 0) (zero_add _) (by omega)]
  generalize dgComp R (dgComp R K.p K.j _) g _ = A at *
  generalize dgComp R (dgComp R K.q K.i _) g _ = B at *
  rw [← h₃]
  abel

/- Exactness at the source of `f`, for maps out of the terms of a cone. -/
theorem exists_cls_comp_eq {z : C} {n m : ℤ} (h : 1 + n = m) (x : DGExt R n a z)
    (hx : K.pi.comp x h = 0) :
    ∃ y : DGExt R n b z, K.cls.comp y (zero_add n) = x := by
  obtain rfl : m = n + 1 := by omega
  obtain ⟨g, hg, rfl⟩ := x.exists_rep
  rw [pi, DGExt.mk_comp_mk, mk_eq_zero_succ] at hx
  obtain ⟨w, hw⟩ := hx
  have h₁ : dgDifferential R n (dgComp R K.i w (zero_add n)) = 0 := by
    rw [dgDifferential_dgComp, K.d_i, zero_dgComp, zero_add, hw,
      ← dgComp_assoc R K.i K.p g (zero_add 1) h (by omega), K.i_p, zero_dgComp, smul_zero]
  refine ⟨DGExt.mk _ h₁, ?_⟩
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
  rw [cls, DGExt.mk_comp_mk, DGExt.mk_eq_mk_iff, mem_boundaries_succ]
  refine ⟨dgComp R K.j w (by omega), ?_⟩
  have h₂ := dgHomComplex_d_dgComp R (X := a) (Y := c) (Z := z) (p := -1) (q := l + 1)
    (n := l) (p' := 0) (q' := l + 1 + 1) (n' := l + 1) (by omega) rfl rfl K.j w (by omega)
  have h₄ : ((dgHomComplex R c z).d (l + 1) (l + 1 + 1)).hom w = dgComp R K.p g h := hw
  refine h₂.trans ?_
  rw [h₄, K.d_j, dgComp_assoc R f K.i w (add_zero 0) (zero_add _) (by omega),
    ← dgComp_assoc R K.j K.p g (by omega : (-1 : ℤ) + 1 = 0) h (by omega), K.j_p, dgId_dgComp]
  simp [sub_eq_add_neg]

end DGCone

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.DGHomCohomology

end
