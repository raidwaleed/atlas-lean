/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Diagram
import Mathlib.Tactic.Group

/-!
# Passing to the subgroup preserving edge markings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram

open Subgroup

universe u

variable {G : Type u} [Group G] (T : Diagram G)

attribute [local instance] normalConj

/- Coordinates of an automorphism preserving each vertex and oriented edge orbit. -/
structure Chart where
  φ : MulAut G
  v : T.I → G
  α : ∀ i, MulAut (T.V i)
  p : ∀ d, T.V (T.o d)
  vert : ∀ i (x : T.V i), φ x.val = v i * (α i x).val * (v i)⁻¹
  transport : ∀ d, φ (T.t d) = v (T.o d) *
    ((p d).val⁻¹ * T.t d * (p (T.rev d)).val) * (v (T.o (T.rev d)))⁻¹

namespace Chart

variable {T} (a : T.Chart)

/- The conjugate of the image of an element of a vertex group by the chosen lift lies in the vertex
group. -/
theorem conjugate_mem (i : T.I) (x : G) (hx : x ∈ T.V i) :
    (a.v i)⁻¹ * a.φ x * a.v i ∈ T.V i := by
  rw [a.vert i ⟨x, hx⟩]
  simp [mul_assoc]

/- Conjugating the vertex automorphism by the edge label preserves the edge group. -/
private theorem acts_on_edge (d) (x : T.edge d) :
    a.p d * a.α (T.o d) x.val * (a.p d)⁻¹ ∈ T.edge d := by
  let i := T.o d
  let j := T.o (T.rev d)
  let y : G := (T.t d)⁻¹ * x.val.val * T.t d
  have hy : y ∈ T.V j := by
    have hh : MulAut.conj (T.t d)⁻¹ x.val.val ∈ T.V j := x.property
    rwa [MulAut.conj_apply, inv_inv] at hh
  have hv := a.conjugate_mem j y hy
  have hs := (T.V j).mul_mem ((T.V j).mul_mem (a.p (T.rev d)).property hv)
    (inv_mem (a.p (T.rev d)).property)
  change MulAut.conj (T.t d)⁻¹ (↑(a.p d * a.α (T.o d) x.val * (a.p d)⁻¹) : G) ∈ T.V j
  suffices he : MulAut.conj (T.t d)⁻¹ (↑(a.p d * a.α (T.o d) x.val * (a.p d)⁻¹) : G) =
      (a.p (T.rev d)).val * ((a.v j)⁻¹ * a.φ y * a.v j) * (a.p (T.rev d)).val⁻¹ by
    rwa [he]
  unfold y j
  rw [MulAut.conj_apply, inv_inv, coe_mul, coe_mul, coe_inv, map_mul, map_mul, map_inv,
    a.transport, a.vert]
  group

/- The automorphism of an edge group given by a chart. -/
def signal (d : T.D) (x : T.edge d) : T.edge d :=
  ⟨a.p d * a.α (T.o d) x.val * (a.p d)⁻¹, by exact a.acts_on_edge d x⟩

/- The label of an incident edge at its initial vertex. -/
private def atIncidence (i : T.I) (j : {d : T.D // T.o d = i}) : T.V i :=
  j.property ▸ a.p j.val

variable (b : T.Chart)

/- The marking comparing two charts with the same edge automorphisms. -/
private def changeMark (he : a.signal = b.signal) : T.Marks := fun i =>
  ⟨⟨fun j => (a.α i)⁻¹ ((a.atIncidence i j)⁻¹ * b.atIncidence i j), (a.α i)⁻¹ * b.α i⟩, by
    intro j x hx
    obtain ⟨d, rfl⟩ := j
    change (a.α _)⁻¹ ((a.p d)⁻¹ * b.p d) * (a.α _)⁻¹ (b.α _ x) =
      x * (a.α _)⁻¹ ((a.p d)⁻¹ * b.p d)
    have eq : a.p d * a.α _ x * (a.p d)⁻¹ = b.p d * b.α _ x * (b.p d)⁻¹ :=
      congrArg (fun y : T.edge d => y.val) (congrFun (congrFun he d) ⟨x, hx⟩)
    apply (a.α _).injective
    simp only [map_mul, MulAut.apply_inv_self]
    calc
      _ = (a.p d)⁻¹ * (b.p d * b.α _ x * (b.p d)⁻¹) * b.p d := by group
      _ = _ := by rw [← eq]; group⟩

/- The change of the chosen lifts of the vertices between two charts. -/
private def change (i : T.I) := a.v i * (b.v i)⁻¹

/- The transition between two charts on the arrows. -/
private def transition (i j : T.I) (x : G) :=
  a.φ⁻¹ (a.change b i * b.φ x * (a.change b j)⁻¹)

/- The transition between two charts with the same edge automorphisms extends their comparison
marking. -/
private theorem extends_transition (he : a.signal = b.signal) :
    T.Extends (a.changeMark b he) (a.transition b) := by
  constructor
  · intro i j k x y
    apply a.φ.injective
    simp only [transition, map_mul, MulAut.apply_inv_self]
    group
  · intro i x
    apply a.φ.injective
    rw [transition, MulAut.apply_inv_self, b.vert, a.vert]
    have h : a.α i (T.localAut (a.changeMark b he) i x) = b.α i x :=
      MulAut.apply_inv_self _ _ _
    rw [h]
    unfold change
    group
  · intro d
    have hl (k) : a.α (T.o k) (T.label (a.changeMark b he) k) = (a.p k)⁻¹ * b.p k :=
      MulAut.apply_inv_self _ _ _
    apply a.φ.injective
    rw [transition, MulAut.apply_inv_self, b.transport, map_mul, map_mul, map_inv,
      a.transport, a.vert, a.vert, hl, hl, coe_mul, coe_mul, coe_inv, coe_inv]
    unfold change
    group

/- Two charts with the same edge automorphisms of a free diagram differ by a class induced by a
marking. -/
theorem transition_mem (h : T.Free) (he : a.signal = b.signal) :
    (QuotientGroup.mk a.φ : Outer G)⁻¹ * QuotientGroup.mk b.φ ∈ h.outer.range := by
  let m := a.changeMark b he
  have eq := h.unique _ _ (a.extends_transition b he)
  let k := a.φ⁻¹ (a.change b T.base)
  have hφ : h.based m = MulAut.conj k * (a.φ⁻¹ * b.φ) := by
    apply MulEquiv.ext
    intro x
    change h.F (a.changeMark b he) T.base T.base x = _
    rw [eq, transition, map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.conj_apply]
    rfl
  let π := QuotientGroup.mk' (MulAut.conj (G := G)).range
  refine ⟨m, ?_⟩
  change π (h.based m) = (π a.φ)⁻¹ * π b.φ
  rw [hφ, map_mul, map_mul, map_inv, show π (MulAut.conj k) = 1 from
    (QuotientGroup.eq_one_iff _).mpr ⟨k, rfl⟩, one_mul]

end Chart

/- A group preserving every labelled vertex and edge in the quotient contains the marked
image with finite index, provided all edge groups are finite and it contains that image. -/
private theorem Free.finiteIndex (h : T.Free) (he : ∀ d, Finite (T.edge d))
    (H : Subgroup (Outer G))
    (hl : ∀ x : H, ∃ a : T.Chart, (QuotientGroup.mk a.φ : Outer G) = x.val) :
    (h.outer.range.subgroupOf H).FiniteIndex := by
  classical
  let K := h.outer.range.subgroupOf H
  let Q := H ⧸ K
  choose a ha using hl
  let f (q : Q) := a (Quotient.out q)
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_injective (fun q : Q => (f q).signal)
  intro q r hqr
  have hmem := (f q).transition_mem (f r) h hqr
  unfold f at hmem
  rw [ha, ha] at hmem
  have eq : (QuotientGroup.mk (Quotient.out q) : Q) = QuotientGroup.mk (Quotient.out r) :=
    QuotientGroup.eq.mpr hmem
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at eq

/- Consider a rigid free diagram with finite edge groups and hyperbolic vertex groups whose outer
automorphism groups are finitely presented. A group of outer classes is finitely presented if it has
a subgroup of finite index which consists of classes of charts and contains all classes induced by
markings. -/
theorem fp_stabilizer (h : T.Free) (hr : T.Rigid) (he : ∀ d, Finite (T.edge d))
    (hv : ∀ i, Group.IsHyperbolic (T.V i))
    (hfp : ∀ i, Group.IsFinitelyPresented (Outer (T.V i)))
    (S : Subgroup (Outer G)) (H : Subgroup (Outer G)) (hle : H ≤ S)
    (hi : (H.subgroupOf S).FiniteIndex) (hin : h.outer.range ≤ H)
    (hl : ∀ x : H, ∃ a : T.Chart, (QuotientGroup.mk a.φ : Outer G) = x.val) :
    Group.IsFinitelyPresented S := by
  have := h.fp_range hr he hv hfp
  have := Free.finiteIndex T h he H hl
  have := finiteIndex_up (h.outer.range.subgroupOf H)
    (Group.IsFinitelyPresented.equiv (subgroupOfEquivOfLe hin).symm)
  exact finiteIndex_up (H.subgroupOf S) (.equiv (subgroupOfEquivOfLe hle).symm)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram
