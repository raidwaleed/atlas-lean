/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingTree
public import MathlibExt.GroupTheory.Kourovka13Problem12.Lifts
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Orbits and automorphisms of the tree of a compatible family
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem

open SimpleGraph MulAction Subgroup
open scoped Pointwise

universe u

variable {G : Type u} [Group G] (S : SplittingSystem G)

attribute [local instance] normalConj

/- The sides form finitely many orbits, at most two for each splitting. -/
instance finiteSideOrbits : Finite (orbitRel.Quotient G S.sides) := by
  have := S.finite.to_subtype
  choose a ha using fun s : S.cells => s.val.exists_mem
  let r (s : S.cells) : S.sides := ⟨a s, s.val, s.property, ha s⟩
  let q := Quotient.mk (orbitRel G S.sides)
  let f (p : S.cells × Bool) := q (if p.2 then r p.1 else S.flip (r p.1))
  apply Finite.of_surjective f
  intro x
  obtain ⟨b, rfl⟩ := Quotient.exists_rep x
  obtain ⟨s, hs, hb⟩ := b.property
  let i : S.cells := ⟨s, hs⟩
  change b.val ∈ i.val.val at hb
  rw [FinSplitting.eq_family (ha i)] at hb
  obtain ⟨g, hg | hg⟩ := hb
  · refine ⟨(i, true), Eq.symm (Quotient.sound ?_)⟩
    exact ⟨g, Subtype.ext hg.symm⟩
  · refine ⟨(i, false), Eq.symm (Quotient.sound ?_)⟩
    exact ⟨g, Subtype.ext hg.symm⟩

/- The subdivided tree has finitely many vertex orbits. -/
instance finitePointOrbits : Finite (orbitRel.Quotient G S.Point) := by
  let f (p : orbitRel.Quotient G S.sides × Bool) := Quotient.mk (orbitRel G S.Point)
    (if p.2 then S.tip p.1.out else S.mid p.1.out)
  apply Finite.of_surjective f
  intro x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  obtain ⟨a, ha⟩ := S.cases_point y
  let k := Quotient.mk (orbitRel G S.sides) a
  obtain ⟨g, hg⟩ : ∃ g : G, g • a = k.out := Quotient.mk_out (s := orbitRel G S.sides) a
  rcases ha with rfl | rfl
  · refine ⟨(k, true), Quotient.sound ?_⟩
    exact ⟨g, (S.smul_tip g a).trans (congrArg S.tip hg)⟩
  · refine ⟨(k, false), Quotient.sound ?_⟩
    exact ⟨g, (S.smul_mid g a).trans (congrArg S.mid hg)⟩

private theorem mem_smul_iff {p : Outer G} (hp : p ∈ stabilizer (Outer G) S.cells)
    (s : FinSplitting G) : p • s ∈ S.cells ↔ s ∈ S.cells := by
  have h : p • S.cells = S.cells := hp
  conv_lhs => rw [← h]
  rw [Set.mem_smul_set_iff_inv_smul_mem, inv_smul_smul]

/- Preserving the finite family of splittings is equivalent to preserving the union of
all its oriented sides. -/
theorem preserves_iff (φ : MulAut G) :
    (QuotientGroup.mk φ : Outer G) ∈ stabilizer (Outer G) S.cells ↔
      ∀ a : EndAlg G, φ • a ∈ S.sides ↔ a ∈ S.sides := by
  constructor
  · intro hp a
    constructor
    · rintro ⟨s, hs, ha⟩
      refine ⟨φ⁻¹ • s, ?_, ?_⟩
      · apply (S.mem_smul_iff hp _).mp
        rw [FinSplitting.outer_mk_smul, smul_inv_smul]; exact hs
      · simpa using (FinSplitting.aut_smul_mem (φ := φ⁻¹) ha)
    · rintro ⟨s, hs, ha⟩
      exact ⟨φ • s, (S.mem_smul_iff hp s).mpr hs, FinSplitting.aut_smul_mem ha⟩
  intro h
  have mem (s : FinSplitting G) : φ • s ∈ S.cells ↔ s ∈ S.cells := by
    obtain ⟨a, ha⟩ := s.exists_mem
    have hb := FinSplitting.aut_smul_mem (φ := φ) ha
    constructor
    · intro hs
      obtain ⟨t, ht, hat⟩ := (h a).mp ⟨_, hs, hb⟩
      rwa [FinSplitting.eq_of_mem ha hat]
    · intro hs
      obtain ⟨t, ht, hat⟩ := (h a).mpr ⟨_, hs, ha⟩
      rwa [FinSplitting.eq_of_mem hb hat]
  rw [mem_stabilizer_iff]
  ext s
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have he := mem ((QuotientGroup.mk φ : Outer G)⁻¹ • s)
  rw [← FinSplitting.outer_mk_smul, smul_inv_smul] at he
  exact he.symm

/- A representative preserving the sides admits an equivariant lift to the graph. -/
theorem lift_graph (φ : MulAut G) (h : ∀ a : EndAlg G, φ • a ∈ S.sides ↔ a ∈ S.sides) :
    ∃ f : S.Point → S.Point, Function.Bijective f ∧
      (∀ (g : G) x, f (g • x) = φ g • f x) ∧ ∀ x y, S.graph.Adj x y → S.graph.Adj (f x) (f y) := by
  let e : S.sides ≃o S.sides :=
    { toFun := fun a => ⟨φ • a.val, (h _).mpr a.property⟩
      invFun := fun a => ⟨φ⁻¹ • a.val, (h _).mp (by rw [smul_inv_smul]; exact a.property)⟩
      left_inv := fun a => Subtype.ext (inv_smul_smul φ a.val)
      right_inv := fun a => Subtype.ext (smul_inv_smul φ a.val)
      map_rel_iff' := fun {a b} => EndAlg.aut_smul_le_smul_iff (φ := φ) (a := a.val) (b := b.val) }
  have he (a) : e (S.flip a) = S.flip (e a) := Subtype.ext (EndAlg.aut_smul_compl φ a.val)
  have act (g : G) (a : S.sides) : e (g • a) = φ g • e a :=
    Subtype.ext (EndAlg.aut_smul_smul φ g a.val)
  refine ⟨S.transport e he, S.transport_bijective e he, ?_, fun _ _ => S.transport_adj e he⟩
  intro g x
  obtain ⟨a, rfl | rfl⟩ := S.cases_point x
  · rw [smul_tip, transport_tip, act, transport_tip, smul_tip]
  · rw [smul_mid, transport_mid, act, transport_mid, smul_mid]

/- Setwise stabilizers lift to every realization whose unit steps are the edges of the
subdivided graph. -/
theorem lifts {T : Diagram G} (R : T.Realization S.Point)
    (hr : ∀ x y, R.d x y = 1 ↔ S.graph.Adj x y) (p : Outer G)
    (hp : p ∈ stabilizer (Outer G) S.cells) : R.Lifts p := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective p
  obtain ⟨f, hf, hact, hadj⟩ := S.lift_graph φ ((S.preserves_iff φ).mp hp)
  exact ⟨φ, f, rfl, hf, hact, fun x y h => (hr _ _).mpr (hadj _ _ ((hr x y).mp h))⟩

private theorem fp_pointwise_of_setwise
    (h : Group.IsFinitelyPresented (stabilizer (Outer G) S.cells)) :
    Group.IsFinitelyPresented (fixingSubgroup (Outer G) S.cells) := by
  let H := stabilizer (Outer G) S.cells
  let K := fixingSubgroup (Outer G) S.cells
  have hk : K ≤ H := by
    intro g hg
    have hf := (mem_fixingSubgroup_iff _).mp hg
    have hi := (mem_fixingSubgroup_iff _).mp (K.inv_mem hg)
    rw [mem_stabilizer_iff]
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro hx
      simpa using (show g • (g⁻¹ • x) ∈ S.cells from (hf _ hx).symm ▸ hx)
    · intro hx; rwa [hi _ hx]
  have := S.finite.to_subtype
  let Q := H ⧸ K.subgroupOf H
  let code (q : Q) (s : S.cells) : S.cells :=
    ⟨q.out.val • s.val, (S.mem_smul_iff q.out.property _).mpr s.property⟩
  have hfin : (K.subgroupOf H).FiniteIndex := by
    apply finiteIndex_iff_finite_quotient.mpr
    apply Finite.of_injective code
    intro q r he
    have hm : q.out⁻¹ * r.out ∈ K.subgroupOf H := by
      apply (mem_fixingSubgroup_iff (Outer G)).mpr
      intro s hs
      change (q.out.val⁻¹ * r.out.val) • s = s
      rw [mul_smul, inv_smul_eq_iff]
      exact congrArg Subtype.val (congrFun he ⟨s, hs⟩).symm
    have eq : (QuotientGroup.mk q.out : Q) = QuotientGroup.mk r.out := QuotientGroup.eq.mpr hm
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at eq
  have := finiteIndex_down (K.subgroupOf H) h
  exact .equiv (subgroupOfEquivOfLe hk)

/- For a realization of the subdivided tree with finite edge groups, hyperbolic vertex
stabilizers with finitely presented outer groups give a finitely presented pointwise
stabilizer of the family, provided every lift preserves the family. -/
theorem fp_pointwise {T : Diagram G} (R : T.Realization S.Point)
    (hr : ∀ x y, R.d x y = 1 ↔ S.graph.Adj x y) (hn : ∀ d, T.rev d ≠ d)
    (he : ∀ d, Finite (T.edge d)) (hv : ∀ i, Group.IsHyperbolic (T.V i))
    (hfp : ∀ i, Group.IsFinitelyPresented (Outer (T.V i)))
    (back : ∀ p, R.Lifts p → p ∈ stabilizer (Outer G) S.cells) :
    Group.IsFinitelyPresented (fixingSubgroup (Outer G) S.cells) :=
  S.fp_pointwise_of_setwise (R.fp_lifts_finite hn he hv hfp _ fun p =>
    ⟨S.lifts R hr p, back p⟩)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem
