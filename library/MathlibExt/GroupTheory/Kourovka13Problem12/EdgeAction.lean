/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Coordinates
import Mathlib.Tactic.Group

/-!
# Incidence actions modulo inner automorphisms of the edge groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram

open Subgroup

universe u

variable {G : Type u} [Group G] {T : Diagram G}

attribute [local instance] normalConj

/- Conjugating an element of a reverse edge into the positive orientation. -/
private theorem reverse_mem (d : T.D) (x : T.edge (T.rev d)) :
    T.t d * x.val.val * (T.t d)⁻¹ ∈ T.V (T.o d) := by
  have h : MulAut.conj (T.t (T.rev d))⁻¹ x.val.val ∈ T.V (T.o (T.rev (T.rev d))) := x.property
  rw [T.invol, T.rev_t, inv_inv, MulAut.conj_apply] at h
  exact h

/- The same element in the other edge group. -/
private def reverseElement (d : T.D) (x : T.edge (T.rev d)) : T.edge d :=
  ⟨⟨_, reverse_mem d x⟩, by
    change MulAut.conj (T.t d)⁻¹ (T.t d * x.val.val * (T.t d)⁻¹) ∈ T.V (T.o (T.rev d))
    rw [MulAut.conj_apply, inv_inv]
    simp [mul_assoc]⟩

namespace Chart

variable (a : T.Chart)

/- The element comparing the edge label and the lift of the initial vertex of a chart. -/
private def shift (d : T.D) := (a.p d).val * (a.v (T.o d))⁻¹

/- The shifts at the two ends of an edge are related by the transporter. -/
private theorem shift_edge (d) : a.shift d * a.φ (T.t d) = T.t d * a.shift (T.rev d) := by
  rw [shift, shift, a.transport]; group

/- Conjugating by the shift preserves the vertex group. -/
private theorem shift_mem (d) (x : G) : a.shift d * a.φ x * (a.shift d)⁻¹ ∈ T.V (T.o d) ↔
    x ∈ T.V (T.o d) := by
  let i := T.o d
  have eq : a.shift d * a.φ x * (a.shift d)⁻¹ =
      (a.p d).val * ((a.v i)⁻¹ * a.φ x * a.v i) * (a.p d).val⁻¹ := by
    unfold shift i; group
  rw [eq]
  constructor
  · intro h
    let H := T.V i
    have hp : (a.p d).val ∈ H := (a.p d).property
    have hm : (a.v i)⁻¹ * a.φ x * a.v i ∈ H := by
      simpa only [inv_mul_cancel_right, inv_mul_cancel_left] using
        H.mul_mem (H.inv_mem hp) (H.mul_mem h hp)
    obtain ⟨y, hy⟩ := (a.α i).surjective ⟨_, hm⟩
    have hxy : y.val = x := by
      apply a.φ.injective
      rw [a.vert, hy]
      change a.v i * ((a.v i)⁻¹ * a.φ x * a.v i) * (a.v i)⁻¹ = _
      group
    exact hxy ▸ y.property
  intro hx
  exact mul_mem (mul_mem (a.p d).property (a.conjugate_mem i x hx)) (inv_mem (a.p d).property)

/- The edge automorphism of a chart is conjugation by the shift after the automorphism. -/
private theorem signal_eq (d) (x : T.edge d) :
    (a.signal d x).val.val = a.shift d * a.φ x.val.val * (a.shift d)⁻¹ := by
  change (↑(a.p d * a.α _ x.val * (a.p d)⁻¹) : G) = _
  rw [a.vert, coe_mul, coe_mul, coe_inv, shift]; group

/- The edge automorphisms of a chart at the two orientations of an edge agree up to the
transporter. -/
private theorem signal_reverse (d) (x : T.edge (T.rev d)) :
    (a.signal d (reverseElement d x)).val.val =
      T.t d * (a.signal (T.rev d) x).val.val * (T.t d)⁻¹ := by
  rw [a.signal_eq, a.signal_eq]
  change a.shift d * a.φ (T.t d * x.val.val * (T.t d)⁻¹) * _ = _
  rw [map_mul, map_mul, map_inv]
  calc
    _ = (a.shift d * a.φ (T.t d)) * a.φ x.val.val * (a.shift d * a.φ (T.t d))⁻¹ := by group
    _ = _ := by rw [a.shift_edge]; group

/- The induced automorphism on an edge group. -/
private noncomputable def signalAut (d) : MulAut (T.edge d) := by
  let f : T.edge d →* T.edge d :=
    { toFun := a.signal d
      map_one' := by
        apply Subtype.ext; apply Subtype.ext
        change (a.signal d 1).val.val = 1
        rw [a.signal_eq]; simp
      map_mul' x y := by
        apply Subtype.ext; apply Subtype.ext
        change (a.signal d (x * y)).val.val = (a.signal d x).val.val * (a.signal d y).val.val
        rw [a.signal_eq, a.signal_eq, a.signal_eq, coe_mul, coe_mul, map_mul]; group }
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    have h' : (a.signal d x).val.val = (a.signal d y).val.val :=
      congrArg (fun v : T.edge d => v.val.val) h
    rw [a.signal_eq, a.signal_eq] at h'
    exact Subtype.ext (Subtype.ext (a.φ.injective (mul_left_cancel (mul_right_cancel h'))))
  intro y
  let x := a.φ⁻¹ ((a.shift d)⁻¹ * y.val.val * a.shift d)
  have hx : a.shift d * a.φ x * (a.shift d)⁻¹ = y.val.val := by
    unfold x
    rw [MulAut.apply_inv_self]; group
  have hv : x ∈ T.V (T.o d) := (a.shift_mem d x).mp (by rw [hx]; exact y.val.property)
  have he : (⟨x, hv⟩ : T.V (T.o d)) ∈ T.edge d := by
    change MulAut.conj (T.t d)⁻¹ x ∈ T.V (T.o (T.rev d))
    rw [← a.shift_mem (T.rev d), MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv]
    have h' : MulAut.conj (T.t d)⁻¹ y.val.val ∈ T.V (T.o (T.rev d)) := y.property
    rw [MulAut.conj_apply, inv_inv] at h'
    suffices h : a.shift (T.rev d) * ((a.φ (T.t d))⁻¹ * a.φ x * a.φ (T.t d)) *
        (a.shift (T.rev d))⁻¹ = (T.t d)⁻¹ * y.val.val * T.t d by rwa [h]
    have e : a.shift (T.rev d) = (T.t d)⁻¹ * (a.shift d * a.φ (T.t d)) := by
      rw [a.shift_edge, inv_mul_cancel_left]
    rw [e, ← hx]; group
  refine ⟨⟨⟨x, hv⟩, he⟩, ?_⟩
  apply Subtype.ext; apply Subtype.ext
  exact (a.signal_eq d ⟨⟨x, hv⟩, he⟩).trans hx

/- The outer class of the edge automorphism of a chart. -/
private noncomputable def outerSignal (d) : Outer (T.edge d) := QuotientGroup.mk (a.signalAut d)

variable (b : T.Chart)

/- Two charts with the same automorphism of an edge group have the same automorphism of the
reversed edge group. -/
private theorem same_reversed (d) (he : a.signal d = b.signal d) :
    a.signal (T.rev d) = b.signal (T.rev d) := by
  funext x
  have h := congrArg (fun y : T.edge d => y.val.val) (congrFun he (reverseElement d x))
  change (a.signal d (reverseElement d x)).val.val = (b.signal d (reverseElement d x)).val.val at h
  rw [a.signal_reverse, b.signal_reverse] at h
  exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel h)))

/- Equal outer edge actions can be made identical by changing parameters in opposite pairs. -/
private theorem adjust (hn : ∀ d, T.rev d ≠ d) (he : a.outerSignal = b.outerSignal) :
    ∃ a' : T.Chart, a'.φ = a.φ ∧ a'.signal = b.signal := by
  classical
  have hconj (d : T.D) : ∃ z : T.edge d, ∀ x : T.edge d,
      z * a.signal d x * z⁻¹ = b.signal d x := by
    let π := QuotientGroup.mk' (MulAut.conj (G := T.edge d)).range
    have eq : π (a.signalAut d) = π (b.signalAut d) := congrFun he d
    have hm : π (b.signalAut d * (a.signalAut d)⁻¹) = 1 := by
      rw [map_mul, map_inv, eq, mul_inv_cancel]
    obtain ⟨z, hz⟩ := (QuotientGroup.eq_one_iff _).mp hm
    refine ⟨z, fun x => ?_⟩
    change MulAut.conj z (a.signalAut d x) = b.signalAut d x
    rw [hz, MulAut.mul_apply, MulAut.inv_apply_self]
  choose z hz using hconj
  let _ := Fintype.ofFinite T.D
  let f := Fintype.equivFin T.D
  let pos (d) := f d < f (T.rev d)
  have flip (d) : pos (T.rev d) ↔ ¬ pos d := by
    unfold pos
    rw [T.invol, not_lt]
    exact (lt_iff_le_and_ne.trans (and_iff_left (fun h => hn d (f.injective h))))
  let c (d : T.D) : T.V (T.o d) := if pos d then (z d).val else (reverseElement d (z (T.rev d))).val
  have ce (d) : (c d).val * T.t d = T.t d * (c (T.rev d)).val := by
    by_cases hp : pos d
    · have hp' : ¬ pos (T.rev d) := fun h => (flip _).mp h hp
      simp only [c, hp, hp', ↓reduceIte, reverseElement, T.rev_t]
      rw [T.invol d]; group
    · have hp' := (flip d).mpr hp
      simp only [c, hp, hp', ↓reduceIte, reverseElement]
      group
  let a' : T.Chart := { a with
    p := fun d => c d * a.p d
    transport := by
      intro d
      rw [a.transport, coe_mul, coe_mul]
      have h : (c d).val⁻¹ * T.t d * (c (T.rev d)).val = T.t d := by
        rw [mul_assoc, ← ce, inv_mul_cancel_left]
      have e : ((a.p d).val)⁻¹ * T.t d * (a.p (T.rev d)).val =
          ((c d).val * (a.p d).val)⁻¹ * T.t d * ((c (T.rev d)).val * (a.p (T.rev d)).val) := by
        calc
          _ = (a.p d).val⁻¹ * ((c d).val⁻¹ * T.t d * (c (T.rev d)).val) *
              (a.p (T.rev d)).val := by rw [h]
          _ = _ := by group
      rw [e] }
  have hpos (d) (hd : pos d) : a'.signal d = b.signal d := by
    funext x
    apply Subtype.ext
    have h' := congrArg (fun t : T.edge d => t.val) (hz d x)
    change (c d * a.p d) * a.α _ x.val * (c d * a.p d)⁻¹ = (b.signal d x).val
    change (z d).val * (a.p d * a.α _ x.val * (a.p d)⁻¹) * (z d).val⁻¹ = _ at h'
    rw [← h', show c d = (z d).val by simp [c, hd]]
    group
  refine ⟨a', rfl, funext fun d => ?_⟩
  by_cases hd : pos d
  · exact hpos d hd
  have h := a'.same_reversed b _ (hpos (T.rev d) ((flip d).mpr hd))
  rwa [T.invol d] at h

end Chart

/- Suppose that the markings of a diagram extend uniquely (`Free`), its edge groups are virtually
cyclic and reversal fixes no oriented edge. In every group of outer automorphisms represented by
automorphisms which preserve each vertex orbit and each oriented edge orbit (`Chart`), the classes
induced by markings form a subgroup of finite index. -/
theorem Free.vc_finiteIndex (h : T.Free) (hn : ∀ d, T.rev d ≠ d)
    (he : ∀ d, Group.IsVirtuallyCyclic (T.edge d)) (H : Subgroup (Outer G))
    (hl : ∀ x : H, ∃ a : T.Chart, (QuotientGroup.mk a.φ : Outer G) = x.val) :
    (h.outer.range.subgroupOf H).FiniteIndex := by
  classical
  have ho (d : T.D) : Finite (Outer (T.edge d)) := by
    obtain ⟨S, hc, hi⟩ := (he d).exists_isCyclic_and_finiteIndex
    obtain ⟨x, hx⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq S).mp hc
    exact finite_outerAut_of_finiteIndex_zpowers x (hx.symm ▸ hi)
  let K := h.outer.range.subgroupOf H
  let Q := H ⧸ K
  choose a ha using hl
  let f (q : Q) := a (Quotient.out q)
  apply finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_injective (fun q : Q => (f q).outerSignal)
  intro q r hqr
  obtain ⟨a', he', hsig⟩ := (f q).adjust (f r) hn hqr
  have hmem := a'.transition_mem (f r) h hsig
  rw [he'] at hmem
  unfold f at hmem
  rw [ha, ha] at hmem
  have eq : (QuotientGroup.mk (Quotient.out q) : Q) = QuotientGroup.mk (Quotient.out r) :=
    QuotientGroup.eq.mpr hmem
  rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at eq

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram
