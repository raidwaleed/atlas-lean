/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
public import MathlibExt.RingTheory.UniformTatePair
import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Topology.Algebra.IsUniformGroup.Constructions
import MathlibExt.AlgebraicGeometry.PerfectoidFieldPairs
import MathlibExt.AlgebraicGeometry.PerfectoidPointSections
import MathlibExt.AlgebraicGeometry.PerfectoidRationalLocalization
import MathlibExt.AlgebraicGeometry.PerfectoidRationalSubsets

/-!
# Clopen parts and disjoint unions of affine perfectoids

Let `e` be a nonzero idempotent of the ring of an affine perfectoid of characteristic `p`. The
quotient of the ring by `1 - e`, with the image of the plus ring, is again an affine perfectoid: the
part on which `e` is one. A map from a disjoint union of two affine perfectoids is étale when it is
étale on both parts.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.PerfectoidLocalModels

open CategoryTheory
open AffinePerfectoidVSite MathlibExt.RingTheory.CompleteHuberPairModels
open PerfectoidSiteComparison (existsUnique_rational_factor)

variable {p : ℕ} [Fact p.Prime]

/-- The whole space as a rational subset. -/
@[expose] def RationalModel.self (T : Affine p) : RationalModel p T where
  numerators := {1}
  denominator := 1
  open_ideal := by simp
  affine := T
  map := 𝟙 T
  fractions := ⟨1, by simp, fun t ht ↦ by
    rw [Finset.mem_singleton.mp ht]
    simp⟩
  universal C f _ := ⟨f, RingHom.comp_id _, fun k hk ↦ RingMap.ext _ _
    ((RingHom.comp_id _).symm.trans hk)⟩
  embedding := Topology.IsOpenEmbedding.id
  range := by
    change Set.range id = _
    rw [Set.range_id]
    refine (Set.eq_univ_of_forall fun v ↦ ?_).symm
    refine show _ ∧ _ from ⟨v.1.relation.not_vle_one_zero, fun t ht ↦ ?_⟩
    rw [Finset.mem_singleton.mp ht]
    exact (v.1.relation.vle_total 1 1).elim id id

/-- The map `i` is the inclusion of the part of `U` on which the idempotent `e` is one: the ring of
`A` is the quotient of the ring of `U` by `1 - e`, with the image of the plus ring. -/
structure IsClopenPart {A U : Affine p} (i : A ⟶ U) (e : U.ring) : Prop where
  idem : e * e = e
  map_idem : i.hom e = 1
  surjective : Function.Surjective i.hom
  mul_eq_zero : ∀ x, i.hom x = 0 → e * x = 0
  mul_mem : ∀ x, i.hom x ∈ A.plus → e * x ∈ U.plus

namespace IsClopenPart

variable {A U : Affine p} {i : A ⟶ U} {e : U.ring} (h : IsClopenPart i e)

/-- Extension by zero of functions from a clopen part. -/
def extend : A.ring →ₙ+* U.ring :=
  have key (x : U.ring) : e * Function.surjInv h.surjective (i.hom x) = e * x := by
    rw [← sub_eq_zero, ← mul_sub]
    exact h.mul_eq_zero _ (by
      rw [map_sub, sub_eq_zero]
      exact Function.surjInv_eq h.surjective _)
  { toFun a := e * Function.surjInv h.surjective a
    map_mul' a b := by
      obtain ⟨x, rfl⟩ := h.surjective a
      obtain ⟨y, rfl⟩ := h.surjective b
      rw [← map_mul, key, key, key, mul_mul_mul_comm, h.idem]
    map_zero' := by rw [← map_zero i.hom, key, mul_zero]
    map_add' a b := by
      obtain ⟨x, rfl⟩ := h.surjective a
      obtain ⟨y, rfl⟩ := h.surjective b
      rw [← map_add, key, key, key, mul_add] }

/-- Extending the restriction of `x` by zero gives `e * x`. -/
theorem extend_hom (x : U.ring) : h.extend (i.hom x) = e * x := by
  rw [← sub_eq_zero]
  change e * _ - e * x = 0
  rw [← mul_sub]
  exact h.mul_eq_zero _ (by
    rw [map_sub, sub_eq_zero]
    exact Function.surjInv_eq h.surjective _)

/-- The extension by zero of the function `1` is the idempotent `e`. -/
theorem extend_one : h.extend 1 = e := by
  rw [← map_one i.hom, extend_hom, mul_one]

/-- Extension by zero maps the plus ring of the clopen part into the plus ring of `U`. -/
theorem extend_mem {a : A.ring} (ha : a ∈ A.plus) : h.extend a ∈ U.plus := by
  obtain ⟨x, rfl⟩ := h.surjective a
  rw [extend_hom]
  exact h.mul_mem x ha

/-- Extension by zero from a clopen part is continuous. -/
theorem continuous_extend : Continuous h.extend := by
  refine continuous_of_tendsto_nhds_zero h.extend
    ((U.hasBasis_nhds_zero U.parameter_nilpotent).tendsto_right_iff.2 fun n _ ↦ ?_)
  filter_upwards [(A.plus_open.preimage
    (continuous_const_mul (i.hom ↑(U.parameter ^ n)⁻¹))).mem_nhds (by simp)] with a ha
  obtain ⟨x, rfl⟩ := h.surjective a
  rw [extend_hom, mul_left_comm, ← h.extend_hom, map_mul]
  exact h.extend_mem ha

include h in
/-- A map of pairs that sends `e` to one factors uniquely through the clopen part. -/
private theorem existsUnique_ringMap (C : HuberPair) (f : RingMap U.toHuberPair C)
    (hf : f.hom e = 1) : ∃! g : RingMap A.toHuberPair C, g.hom.comp i.hom = f.hom := by
  have he (x : U.ring) : f.hom (e * x) = f.hom x := by rw [map_mul, hf, one_mul]
  let g : A.ring →+* C.ring := i.hom.liftOfSurjective h.surjective ⟨f.hom, fun x hx ↦ by
    rw [RingHom.mem_ker, ← he, h.mul_eq_zero x hx, map_zero]⟩
  have hg (x : U.ring) : g (i.hom x) = f.hom x := RingHom.liftOfRightInverse_comp_apply ..
  have hp : ∀ a ∈ A.plus, g a ∈ C.plus := by
    intro a ha
    obtain ⟨x, rfl⟩ := h.surjective a
    rw [hg, ← he]
    exact f.plus _ (h.mul_mem x ha)
  refine ⟨⟨g, HuberPair.continuous_of_map_plus g hp (Units.map i.hom.toMonoidHom U.parameter) ?_,
    hp⟩, RingHom.ext hg, fun k hk ↦ RingMap.ext _ _ ((RingHom.cancel_right h.surjective).1
      (hk.trans (RingHom.ext hg).symm))⟩
  change IsTopologicallyNilpotent (g (i.hom U.parameter))
  rw [hg]
  exact U.parameter_nilpotent.map f.continuous

include h in
/-- If `i` is the inclusion of the clopen part of the idempotent `e` and `i ≫ u` is étale, then `u`
has an étale chart around every point at which `e` is nonzero. -/
private lemma exists_chart {P : Affine p} {u : U ⟶ P} (hu : IsEtale p (i ≫ u)) (x : Space p U)
    (hx : ¬x.1.relation.vle e 0) : Nonempty (EtaleChart p u x) := by
  have hx' : x ∈ rationalSet p U {1} e := ⟨hx, fun t ht ↦ x.1.relation.vle_mul_cancel hx (by
    rw [Finset.mem_singleton.1 ht, one_mul, h.idem]
    exact (x.1.relation.vle_total e e).elim id id)⟩
  obtain ⟨D, hT, hs⟩ := exists_rationalModel U {1} e (by simp) ⟨x, hx'⟩
  obtain ⟨j, hj⟩ := D.exists_iso (m := i)
    (by rw [hT, hs]; exact ⟨1, h.map_idem.symm, by simp [A.plus.one_mem]⟩) fun C f ⟨v, hv, _⟩ ↦
      h.existsUnique_ringMap C f (v.isUnit.mul_right_cancel (by
        rw [hv, hs, ← map_mul, h.idem, one_mul]))
  rw [← hT, ← hs, ← D.range] at hx'
  obtain ⟨w, rfl⟩ := hx'
  obtain ⟨C⟩ := hu (spaceMap p j.inv w)
  obtain ⟨E, hE⟩ := C.source.preimage j.inv ⟨w, C.point⟩
  obtain ⟨F, hF⟩ := D.trans E
  rw [hE] at hF
  let s : C.source.affine ⟶ A := C.source.map
  let d : D.affine ⟶ U := D.map
  let t : F.affine ⟶ U := F.map
  -- The models `F` and `C.source` of the same rational subset are isomorphic.
  obtain ⟨k, hk, -⟩ := existsUnique_rational_factor F (s ≫ i) fun v ↦ hF ▸
    ⟨spaceMap p (s ≫ j.hom) v, ⟨v, by
      change spaceMap p s v = spaceMap p ((s ≫ j.hom) ≫ j.inv) v
      rw [Category.assoc, j.hom_inv_id, Category.comp_id]⟩, by
      change spaceMap p ((s ≫ j.hom) ≫ d) v = _
      rw [Category.assoc, hj]⟩
  have hr (v) : F.map.spa v ∈ D.map.spa '' (spaceMap p j.inv ⁻¹' Set.range C.source.map.spa) :=
    hF ▸ Set.mem_range_self v
  obtain ⟨l, hl, -⟩ := existsUnique_rational_factor D t fun v ↦ Set.image_subset_range _ _ (hr v)
  obtain ⟨m, hm, -⟩ := existsUnique_rational_factor C.source (l ≫ j.inv) fun v ↦ by
    obtain ⟨z, hz, he⟩ := hr v
    rw [← D.embedding.injective (a₁ := spaceMap p l v) (a₂ := z) ?_] at hz
    · exact hz
    · exact (congrArg (fun q : F.affine ⟶ U ↦ spaceMap p q v) hl).trans he.symm
  have hmt : m ≫ s ≫ i = t := by
    rw [← Category.assoc, hm, Category.assoc, ← hj, j.inv_hom_id_assoc, hl]
  have hkm : k ≫ m = 𝟙 _ := by
    refine (existsUnique_rational_factor C.source s fun v ↦ ⟨v, rfl⟩).unique
      (RingMap.ext _ _ ((RingHom.cancel_right h.surjective).1 ?_)) (Category.id_comp _)
    change (((k ≫ m) ≫ s) ≫ i).hom = (s ≫ i).hom
    rw [Category.assoc, Category.assoc, hmt, hk]
  have hmk : m ≫ k = 𝟙 _ := (existsUnique_rational_factor F t fun v ↦ ⟨v, rfl⟩).unique
    (by rw [Category.assoc, hk, hmt]) (Category.id_comp _)
  exact ⟨{
    source := F
    point := hF ▸ ⟨w, C.point, rfl⟩
    target := C.target
    cover := C.cover
    coverMap := C.coverMap
    finite_etale := C.finite_etale
    opening := C.opening
    identification := ⟨m, k, hmk, hkm⟩ ≪≫ C.identification
    square := (congrArg (fun q : F.affine ⟶ U ↦ q.hom.comp u.hom) hmt).symm.trans
      (congrArg m.hom.comp C.square) }⟩

end IsClopenPart

/-- A map is étale if its restrictions to the two parts given by an idempotent are étale. -/
private theorem IsEtale.of_isClopenPart {A B U P : Affine p} {i : A ⟶ U} {j : B ⟶ U} {e : U.ring}
    (hi : IsClopenPart i e) (hj : IsClopenPart j (1 - e)) {u : U ⟶ P} (ha : IsEtale p (i ≫ u))
    (hb : IsEtale p (j ≫ u)) : IsEtale p u := by
  intro x
  by_cases hx : x.1.relation.vle e 0
  · refine hj.exists_chart hb x fun hx' ↦ x.1.relation.not_vle_one_zero ?_
    simpa using x.1.relation.vle_add hx hx'
  · exact hi.exists_chart ha x hx

/-- Every nonzero idempotent has a clopen part. -/
theorem exists_isClopenPart (Q : Affine p) {e : Q.ring} (he : e * e = e) (hne : e ≠ 0) :
    ∃ (A : Affine p) (i : A ⟶ Q), IsClopenPart i e := by
  have hm : e ∈ Q.plus := Q.mem_plus_of_mul_self he
  let I : Ideal Q.ring := Ideal.span {1 - e}
  have hI (x : Q.ring) : x ∈ I ↔ e * x = 0 := by
    rw [Ideal.mem_span_singleton]
    refine ⟨?_, fun hx ↦ ⟨x, by rw [sub_mul, hx, one_mul, sub_zero]⟩⟩
    rintro ⟨y, rfl⟩
    linear_combination (-y) * he
  have hc : IsClosed (I : Set Q.ring) := by
    have : (I : Set Q.ring) = (e * ·) ⁻¹' {0} := Set.ext hI
    rw [this]
    exact isClosed_singleton.preimage (continuous_const_mul e)
  have hi : IsIntegrallyClosedIn (Q.plus.map (Ideal.Quotient.mk I)) (Q.ring ⧸ I) := by
    refine Subring.isIntegrallyClosedIn_iff.2 fun y hy ↦ ?_
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx, hy'⟩ : ∃ x, e * x = x ∧ Ideal.Quotient.mk I x = Ideal.Quotient.mk I z :=
      ⟨e * z, by rw [← mul_assoc, he], by
        rw [Ideal.Quotient.eq, hI, mul_sub, ← mul_assoc, he, sub_self]⟩
    rw [← hy'] at hy ⊢
    obtain ⟨f, hf, h₀⟩ := hy
    let ψ : Q.plus →+* Q.plus.map (Ideal.Quotient.mk I) :=
      ((Ideal.Quotient.mk I).comp Q.plus.subtype).codRestrict _ fun z ↦ ⟨z, z.2, rfl⟩
    have hψ : Function.Surjective ψ := by
      rintro ⟨_, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    obtain ⟨g, rfl, -, hg⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective ψ hψ f)) hf
    rw [Polynomial.eval₂_map] at h₀
    have h₁ : e * Polynomial.eval₂ (algebraMap Q.plus Q.ring) x g = 0 := by
      rw [← hI, ← Ideal.Quotient.eq_zero_iff_mem, ← h₀]
      exact Polynomial.hom_eval₂ g _ (Ideal.Quotient.mk I) x
    refine ⟨x, Subring.isIntegrallyClosedIn_iff.1 Q.plus_integral
      ⟨.X * g, Polynomial.monic_X.mul hg, ?_⟩, rfl⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, ← hx, mul_right_comm, hx, h₁, zero_mul]
  obtain ⟨A, i, hs, hk, hp, -⟩ := PerfectoidSiteComparison.exists_quotient Q I hc
    (fun h ↦ hne (by simpa using (hI 1).1 (h ▸ trivial))) hi
  refine ⟨A, i, he, ?_, hs, fun x hx ↦ (hI x).1 ((hk x).1 hx), fun x hx ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_one i.hom, ← map_sub, hk, hI, mul_sub, mul_one, he, sub_self]
  · obtain ⟨a, ha, h⟩ := (hp _).1 hx
    have := (hI _).1 ((hk (x - a)).1 (by rw [map_sub, h, sub_self]))
    rw [mul_sub, sub_eq_zero] at this
    rw [this]
    exact Q.plus.mul_mem hm ha

section DisjointUnion

variable (A B : Affine p)

private lemma isIntegrallyClosedIn_prod :
    IsIntegrallyClosedIn (A.plus.prod B.plus) (A.ring × B.ring) := by
  let S := A.plus.prod B.plus
  exact Subring.isIntegrallyClosedIn_iff.2 fun _ hx ↦
    ⟨map_mem_of_isIntegral (.fst _ _) (S := S) A.plus_integral (fun _ h ↦ h.1) hx,
      map_mem_of_isIntegral (.snd _ _) (S := S) B.plus_integral (fun _ h ↦ h.2) hx⟩

private lemma isBoundedSet_prod :
    IsBoundedSet (A.ring × B.ring) (A.plus.prod B.plus : Set (A.ring × B.ring)) := by
  intro U hU
  obtain ⟨U₁, h₁, U₂, h₂, hU⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨V₁, hV₁, h₁⟩ := A.uniform U₁ h₁
  obtain ⟨V₂, hV₂, h₂⟩ := B.uniform U₂ h₂
  exact ⟨V₁ ×ˢ V₂, prod_mem_nhds hV₁ hV₂, fun v hv x hx ↦
    hU ⟨h₁ _ hv.1 _ (A.plus_bound hx.1), h₂ _ hv.2 _ (B.plus_bound hx.2)⟩⟩

private lemma charP_prod : CharP (A.ring × B.ring) p := Prod.charP A.ring B.ring p

/-- The disjoint union of two affine perfectoids: the product of their rings with the product of
their plus rings. -/
@[expose] def disjointUnion : Affine p :=
  have : CharP (A.ring × B.ring) p := by exact charP_prod A B
  CharPPerfectoidPair.ofBounded (R := A.ring × B.ring) (A.plus.prod B.plus)
    (MulEquiv.prodUnits.symm (A.parameter, B.parameter)) (by exact A.plus_open.prod B.plus_open)
    (by exact isIntegrallyClosedIn_prod A B) (by exact isBoundedSet_prod A B)
    (by exact A.parameter_nilpotent.prodMk_nhds B.parameter_nilpotent) p (by
      intro x
      obtain ⟨a, ha⟩ := PerfectoidSiteComparison.exists_frobenius_root A x.1
      obtain ⟨b, hb⟩ := PerfectoidSiteComparison.exists_frobenius_root B x.2
      exact ⟨(a, b), Prod.ext ha hb⟩)

namespace disjointUnion

/-- The inclusion of the first part of a disjoint union. -/
@[expose] def inl : A ⟶ disjointUnion A B :=
  ⟨RingHom.fst A.ring B.ring, continuous_fst, fun _ h ↦ h.1⟩

/-- The inclusion of the second part of a disjoint union. -/
@[expose] def inr : B ⟶ disjointUnion A B :=
  ⟨RingHom.snd A.ring B.ring, continuous_snd, fun _ h ↦ h.2⟩

/-- The function that is one on the first part of a disjoint union and zero on the second. -/
@[expose] def idem : (disjointUnion A B).ring := ((1, 0) : A.ring × B.ring)

variable {A B}

/-- The map from a disjoint union given by maps on both parts. -/
@[expose] def desc {P : Affine p} (a : A ⟶ P) (b : B ⟶ P) : disjointUnion A B ⟶ P :=
  ⟨a.hom.prod b.hom, a.continuous.prodMk b.continuous, fun x h ↦ ⟨a.plus x h, b.plus x h⟩⟩

variable (A B)

/-- The first part of a disjoint union is the clopen part of the idempotent `(1, 0)`. -/
theorem isClopenPart_inl : IsClopenPart (inl A B) (idem A B) where
  idem := Prod.ext (mul_one (1 : A.ring)) (mul_zero (0 : B.ring))
  map_idem := rfl
  surjective a := ⟨((a, 0) : A.ring × B.ring), rfl⟩
  mul_eq_zero x hx := Prod.ext ((one_mul (Prod.fst x)).trans hx) (zero_mul (Prod.snd x))
  mul_mem x hx := ⟨show 1 * Prod.fst x ∈ A.plus by rw [one_mul]; exact hx,
    show 0 * Prod.snd x ∈ B.plus by rw [zero_mul]; exact B.plus.zero_mem⟩

private lemma one_sub_idem : 1 - idem A B = ((0, 1) : A.ring × B.ring) :=
  Prod.ext (sub_self (1 : A.ring)) (sub_zero (1 : B.ring))

private theorem isClopenPart_inr : IsClopenPart (inr A B) (1 - idem A B) := by
  rw [one_sub_idem]
  exact
    { idem := Prod.ext (mul_zero (0 : A.ring)) (mul_one (1 : B.ring))
      map_idem := rfl
      surjective a := ⟨((0, a) : A.ring × B.ring), rfl⟩
      mul_eq_zero x hx := Prod.ext (zero_mul (Prod.fst x)) ((one_mul (Prod.snd x)).trans hx)
      mul_mem x hx := ⟨show 0 * Prod.fst x ∈ A.plus by rw [zero_mul]; exact A.plus.zero_mem,
        show 1 * Prod.snd x ∈ B.plus by rw [one_mul]; exact hx⟩ }

end disjointUnion

variable {A B}

/-- A map from a disjoint union is étale if its restrictions to both parts are étale. -/
theorem IsEtale.desc {P : Affine p} {a : A ⟶ P} {b : B ⟶ P} (ha : IsEtale p a)
    (hb : IsEtale p b) : IsEtale p (disjointUnion.desc a b) :=
  .of_isClopenPart (disjointUnion.isClopenPart_inl A B) (disjointUnion.isClopenPart_inr A B) ha hb

-- A map to a disjoint union from a map on the part where the idempotent `e` is one, given by its
-- extension by zero `k`, and a map `g` to the second part.
/-- A map on the part where `e` is one and a map to `B` glue to a map to the disjoint union. -/
theorem disjointUnion.exists_hom {Q : Affine p} {e : Q.ring} (he : e * e = e)
    (k : A.ring →ₙ+* Q.ring) (hk : Continuous k) (h₁ : k 1 = e) (hp : ∀ a ∈ A.plus, k a ∈ Q.plus)
    (g : Q ⟶ B) : ∃ f : Q ⟶ disjointUnion A B, ∀ x : A.ring × B.ring,
      f.hom x = k x.1 + (1 - e) * g.hom x.2 := by
  have hk₁ (a : A.ring) : k a * e = k a := by rw [← h₁, ← map_mul, mul_one]
  let φ : A.ring × B.ring →+* Q.ring :=
    { toFun x := k x.1 + (1 - e) * g.hom x.2
      map_one' := by rw [Prod.fst_one, Prod.snd_one, h₁, map_one, mul_one, add_sub_cancel]
      map_mul' x y := by
        rw [Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
        linear_combination -(g.hom x.2 * g.hom y.2) * he + g.hom y.2 * hk₁ x.1 +
          g.hom x.2 * hk₁ y.1
      map_zero' := by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, mul_zero, add_zero]
      map_add' x y := by
        rw [Prod.fst_add, Prod.snd_add, map_add, map_add]
        ring }
  have hφ : Continuous φ := (hk.comp continuous_fst).add
    (continuous_const.mul (g.continuous.comp continuous_snd))
  refine ⟨⟨φ, hφ, fun x hx ↦ Q.plus.add_mem (hp _ hx.1) (Q.plus.mul_mem
    (Q.plus.sub_mem Q.plus.one_mem ?_) (g.plus _ hx.2))⟩, fun _ ↦ rfl⟩
  exact h₁ ▸ hp 1 A.plus.one_mem

end DisjointUnion

/-- A finite étale map to a rational subset of `P` is étale over `P`. -/
theorem IsFiniteEtale.isEtale {P C : Affine p} (D : RationalModel p P) {c : C ⟶ D.affine}
    (hc : IsFiniteEtale c) : IsEtale p (show C ⟶ P from c ≫ (D.map : D.affine ⟶ P)) :=
  fun x ↦ ⟨{
    source := .self C
    point := ⟨x, rfl⟩
    target := D
    cover := C
    coverMap := c
    finite_etale := hc
    opening := .self C
    identification := Iso.refl C
    square := rfl }⟩

/-- The identity of an affine perfectoid is étale. -/
theorem isEtale_id (P : Affine p) : IsEtale p (𝟙 P) := by
  have h : (algebraMap P.ring P.ring).Etale := RingHom.etale_algebraMap.2 inferInstance
  refine IsFiniteEtale.isEtale (.self P) (c := 𝟙 P)
    ⟨RingHom.Finite.id P.ring, h, fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩⟩
  · exact RingHom.isIntegralElem_map _ (x := (⟨s, hs⟩ : P.plus))
  · exact Subring.isIntegrallyClosedIn_iff.1 P.plus_integral hs

end MathlibExt.AlgebraicGeometry.PerfectoidLocalModels
