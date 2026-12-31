/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Marked
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.HyperbolicGroupFinitelyPresented

/-!
# Transport along edges of a graph of groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup

universe u

/- A choice of vertex groups and transporters across the oriented edges. -/
structure Diagram (G : Type u) [Group G] where
  I : Type
  D : Type
  [vertices : Finite I]
  [edges : Finite D]
  base : I
  V : I → Subgroup G
  o : D → I
  rev : D → D
  invol : Function.Involutive rev
  t : D → G
  rev_t : ∀ d, t (rev d) = (t d)⁻¹

attribute [instance] Diagram.vertices Diagram.edges

namespace Diagram

variable {G : Type u} [Group G] (T : Diagram G)

/- The stabilizer of an oriented edge inside its initial vertex group. -/
def edge (d : T.D) : Subgroup (T.V (T.o d)) :=
  (T.V (T.o (T.rev d))).comap
    ((MulAut.conj (T.t d)⁻¹).toMonoidHom.comp (T.V (T.o d)).subtype)

/- The incident edge subgroup at a marked vertex. -/
def incident (i : T.I) (j : {d // T.o d = i}) : Subgroup (T.V i) :=
  (T.V (T.o (T.rev j.val))).comap
    ((MulAut.conj (T.t j.val)⁻¹).toMonoidHom.comp (T.V i).subtype)

/- Markings of all vertex groups by their incident edge groups. -/
abbrev Marks := ∀ i, marked (T.incident i)

/- The automorphism of a vertex group given by a marking. -/
def localAut (a : T.Marks) (i : T.I) : MulAut (T.V i) := marked.aut (T.incident i) (a i)

/- The element attached by a marking to an oriented edge at its initial vertex. -/
def label (a : T.Marks) (d : T.D) : T.V (T.o d) := marked.param (a (T.o d)) ⟨d, rfl⟩

/- Labels of a product of markings. -/
private theorem label_mul (a b : T.Marks) (d : T.D) :
    T.label (a * b) d = T.label a d * T.localAut a (T.o d) (T.label b d) := rfl

/- On an edge group, the automorphism of a marking is conjugation by its label. -/
theorem label_conj (a : T.Marks) (d : T.D) (x : T.V (T.o d)) (hx : x ∈ T.edge d) :
    T.localAut a (T.o d) x = (T.label a d)⁻¹ * x * T.label a d :=
  marked.apply_of_mem (a (T.o d)) ⟨d, rfl⟩ x hx

/- Vertex changes of basepoint in the product of marked groups. -/
def diagonal : (∀ i, T.V i) →* T.Marks where
  toFun a i := marked.diagonal (T.incident i) (a i)
  map_one' := by funext i; exact map_one (marked.diagonal _)
  map_mul' a b := by funext i; exact map_mul (marked.diagonal _) (a i) (b i)

/- A family on all arrows that preserves composition, the vertex markings and the specified
transport across every edge. -/
structure Extends (a : T.Marks) (F : T.I → T.I → G → G) : Prop where
  mul : ∀ (i j k : T.I) (x y : G), F i k (x * y) = F i j x * F j k y
  vertex : ∀ (i : T.I) (x : T.V i), F i i x.val = T.localAut a i x
  transporter : ∀ d, F (T.o d) (T.o (T.rev d)) (T.t d) =
    (T.label a d).val⁻¹ * T.t d * (T.label a (T.rev d)).val

/- Extension and uniqueness for vertex automorphisms with marked edge maps. -/
def Free : Prop := ∀ a : T.Marks, ∃! F, T.Extends a F

/- Rigidity under equivariant changes of the chosen lifts of vertices conserving every
edge orbit. -/
def Rigid : Prop :=
  ∀ w : T.I → G, (∀ i, ∀ x : G, w i * x * (w i)⁻¹ ∈ T.V i ↔ x ∈ T.V i) →
    (∀ d, ∃ x ∈ T.V (T.o d), ∃ y ∈ T.V (T.o (T.rev d)),
      w (T.o d) * T.t d * (w (T.o (T.rev d)))⁻¹ = x * T.t d * y) →
    ∀ i, w i ∈ T.V i

namespace Free

variable {T} (h : T.Free)

/- The extension of a marking to all arrows. -/
noncomputable def F (a : T.Marks) := (h a).choose

/- The extension of a marking has the extension property. -/
theorem spec (a : T.Marks) : T.Extends a (h.F a) := (h a).choose_spec.1

/- The extension of a marking is unique. -/
theorem unique (a : T.Marks) (f : T.I → T.I → G → G) (hf : T.Extends a f) : h.F a = f :=
  ((h a).choose_spec.2 f hf).symm

/- The identity marking extends to the identity. -/
private theorem one (i j : T.I) (x : G) : h.F 1 i j x = x := by
  have hh : h.F 1 = fun _ _ x => x := by
    apply h.unique
    refine ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro d
    change T.t d = (1 : G)⁻¹ * T.t d * 1
    simp
  rw [hh]

/- Extensions of markings are multiplicative. -/
private theorem comp (a b : T.Marks) (i j : T.I) (x : G) :
    h.F (a * b) i j x = h.F a i j (h.F b i j x) := by
  have hh : h.F (a * b) = fun i j x => h.F a i j (h.F b i j x) := by
    apply h.unique
    constructor
    · intro i j k x y
      rw [(h.spec b).mul i j k, (h.spec a).mul i j k]
    · intro i x
      rw [(h.spec b).vertex, (h.spec a).vertex]
      rfl
    · intro d
      rw [(h.spec b).transporter]
      let i := T.o d
      let j := T.o (T.rev d)
      have L := (h.spec a).vertex i (T.label b d)⁻¹
      rw [coe_inv, map_inv, coe_inv] at L
      rw [(h.spec a).mul i j j, (h.spec a).mul i i j, L, (h.spec a).transporter,
        (h.spec a).vertex, T.label_mul, T.label_mul, coe_mul, coe_mul]
      unfold i j
      group
  rw [hh]

/- The induced automorphism of the loop group at the base vertex. -/
noncomputable def based (h : T.Free) : T.Marks →* MulAut G where
  toFun a :=
    { toFun := h.F a T.base T.base
      invFun := h.F a⁻¹ T.base T.base
      left_inv := fun x => by rw [← h.comp, inv_mul_cancel, h.one]
      right_inv := fun x => by rw [← h.comp, mul_inv_cancel, h.one]
      map_mul' := (h.spec a).mul _ _ _ }
  map_one' := by exact MulEquiv.ext fun x => h.one _ _ x
  map_mul' a b := by exact MulEquiv.ext fun x => h.comp a b _ _ x

attribute [local instance] normalConj

/- Forgetting the base vertex gives a homomorphism to the outer automorphism group. -/
noncomputable def outer (h : T.Free) : T.Marks →* Outer G :=
  (QuotientGroup.mk' (MulAut.conj (G := G)).range).comp h.based

/- Changes of basepoint extend to conjugations. -/
private theorem F_diagonal (v : ∀ i, T.V i) :
    h.F (T.diagonal v) = fun i j x => (v i).val * x * (v j).val⁻¹ := by
  apply h.unique
  constructor
  · intro i j k x y; group
  · intro i x; rfl
  · intro d
    change _ = ((v (T.o d)).val⁻¹)⁻¹ * _ * (v (T.o (T.rev d))).val⁻¹
    rw [inv_inv]

/- Changes of basepoint induce inner classes. -/
theorem diagonal (v : ∀ i, T.V i) : T.diagonal v ∈ h.outer.ker := by
  have hh := h.F_diagonal v
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨(v T.base).val, MulEquiv.ext fun x => ?_⟩
  change MulAut.conj _ x = h.F (T.diagonal v) T.base T.base x
  rw [hh, MulAut.conj_apply]

/- For a rigid diagram, a marking inducing an inner class extends like a change of basepoint. -/
private theorem inner_form (hr : T.Rigid) (a : T.Marks) (ha : a ∈ h.outer.ker) :
    ∃ v : ∀ i, T.V i, h.F a = h.F (T.diagonal v) := by
  obtain ⟨g, hg⟩ := (QuotientGroup.eq_one_iff (N := (MulAut.conj (G := G)).range)
    (h.based a)).mp ha
  have hb (x : G) : h.F a T.base T.base x = g * x * g⁻¹ := by
    change h.based a x = _
    rw [← hg, MulAut.conj_apply]
  let w (i : T.I) := h.F a i T.base 1 * g
  have form (i j) (x) : h.F a i j x = w i * x * (w j)⁻¹ := by
    apply mul_right_cancel (b := h.F a j T.base 1)
    rw [← (h.spec a).mul, mul_one]
    have eq := (h.spec a).mul i T.base T.base 1 x
    rw [one_mul, hb] at eq
    rw [eq]; unfold w; group
  have norm (i : T.I) (x : G) : w i * x * (w i)⁻¹ ∈ T.V i ↔ x ∈ T.V i := by
    rw [← form]
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (T.localAut a i).surjective ⟨_, hx⟩
      have e : h.F a i i y.val = h.F a i i x :=
        ((h.spec a).vertex i y).trans (congrArg Subtype.val hy)
      rw [form, form] at e
      exact (mul_left_cancel (mul_right_cancel e) : y.val = x) ▸ y.property
    · intro hx
      rw [(h.spec a).vertex i ⟨x, hx⟩]
      exact Subtype.property _
  have hw : ∀ i, w i ∈ T.V i := by
    apply hr w norm
    intro d
    exact ⟨_, inv_mem (T.label a d).property, _, (T.label a (T.rev d)).property,
      (form _ _ _).symm.trans ((h.spec a).transporter d)⟩
  refine ⟨fun i => ⟨w i, hw i⟩, ?_⟩
  rw [h.F_diagonal]
  exact funext fun i => funext fun j => funext (form i j)

/- The subgroup acting trivially on *all* arrows. -/
private noncomputable def fixed (h : T.Free) : Subgroup T.Marks where
  carrier := {a : T.Marks | ∀ i j x, h.F a i j x = x}
  one_mem' := h.one
  mul_mem' {a b} ha hb i j x := by rw [h.comp, hb i j, ha i j]
  inv_mem' {a} ha i j x := by
    have eq := h.comp a⁻¹ a i j x
    rwa [inv_mul_cancel, h.one, ha i j, eq_comm] at eq

/- For virtually cyclic edge groups, the markings acting trivially on all arrows form a finitely
presented group. -/
private theorem fp_fixed (he : ∀ d, Group.IsVirtuallyCyclic (T.edge d)) :
    Group.IsFinitelyPresented h.fixed := by
  let S := h.fixed
  have triv (a : S) : ∀ i j x, h.F a.val i j x = x := a.property
  have ident (a : S) (i : T.I) (x : T.V i) : T.localAut a.val i x = x :=
    Subtype.ext (((h.spec a.val).vertex i x).symm.trans (triv a i i x.val))
  have hp (a : S) (d : T.D) : T.label a.val d ∈ T.edge d := by
    have eq := (h.spec a.val).transporter d
    rw [triv] at eq
    change T.t d = (T.label a.val d).val⁻¹ * T.t d * (T.label a.val (T.rev d)).val at eq
    have e : (T.t d)⁻¹ * (T.label a.val d).val * T.t d = (T.label a.val (T.rev d)).val := by
      rw [mul_assoc ((T.label a.val d).val)⁻¹, eq_inv_mul_iff_mul_eq] at eq
      rw [mul_assoc, eq, inv_mul_cancel_left]
    change MulAut.conj (T.t d)⁻¹ (T.label a.val d).val ∈ T.V (T.o (T.rev d))
    rw [MulAut.conj_apply, inv_inv, e]
    exact Subtype.property _
  let code (d : T.D) : S →* T.edge d :=
    { toFun a := ⟨_, hp a d⟩
      map_one' := rfl
      map_mul' a b := by
        apply Subtype.ext
        change T.label (a.val * b.val) d = T.label a.val d * T.label b.val d
        rw [T.label_mul, ident] }
  apply fp_of_vc_coordinates code
  intro a ha
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext j
    obtain ⟨d, rfl⟩ := j
    exact congrArg (fun t : T.edge d => t.val) (ha d)
  · exact MulEquiv.ext (ident a i)

/- For a rigid free diagram with virtually cyclic edge groups and word-hyperbolic vertex groups,
the markings inducing inner classes form a finitely generated group. -/
private theorem fg_ker (hr : T.Rigid) (he : ∀ d, Group.IsVirtuallyCyclic (T.edge d))
    (hv : ∀ i, Group.IsHyperbolic (T.V i)) : h.outer.ker.FG := by
  have hfp := fp_pi (fun i => HyperbolicGroupWanted.isFinitelyPresented_of_isHyperbolic (hv i))
  obtain ⟨_, _, hπ, _⟩ := hfp.out
  have : Group.FG (∀ i, T.V i) := Group.fg_of_surjective hπ
  have hfg : Group.FG T.diagonal.range := Group.fg_of_surjective T.diagonal.rangeRestrict_surjective
  obtain ⟨_, _, hq, _⟩ := (h.fp_fixed he).out
  have hfix : Group.FG h.fixed := Group.fg_of_surjective hq
  have heq : T.diagonal.range ⊔ h.fixed = h.outer.ker := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨v, rfl⟩
      exact h.diagonal v
    · intro a ha
      have ha' : h.based a = 1 := MulEquiv.ext (ha T.base T.base)
      change (QuotientGroup.mk (h.based a) : Outer G) = 1
      rw [ha']; rfl
    intro a ha
    obtain ⟨v, hv⟩ := h.inner_form hr a ha
    have hmem : (T.diagonal v)⁻¹ * a ∈ h.fixed := by
      intro i j x
      rw [h.comp, hv, ← h.comp, inv_mul_cancel, h.one]
    have H := mul_mem (mem_sup_left (show T.diagonal v ∈ T.diagonal.range from ⟨v, rfl⟩))
      (mem_sup_right hmem)
    simpa using H
  rw [← heq]
  exact ((Group.fg_iff_subgroup_fg _).mp hfg).sup ((Group.fg_iff_subgroup_fg _).mp hfix)

/- For a rigid free diagram with finite edge groups and hyperbolic vertex groups whose outer
automorphism groups are finitely presented, the outer classes induced by markings form a finitely
presented group. -/
theorem fp_range (hr : T.Rigid) (he : ∀ d, Finite (T.edge d))
    (hv : ∀ i, Group.IsHyperbolic (T.V i))
    (hfp : ∀ i, Group.IsFinitelyPresented (Outer (T.V i))) :
    Group.IsFinitelyPresented h.outer.range := by
  have hf (i) : Group.IsFinitelyPresented (marked (T.incident i)) := by
    refine marked.finitelyPresented (hv i) ?_
      (isFinitelyPresented_of_normal _ (isFinitelyPresented_range_conj (hv i)) (hfp i))
    rintro ⟨d, rfl⟩
    exact he d
  have := fp_pi hf
  have := (Group.fg_iff_subgroup_fg _).mpr
    (h.fg_ker hr (fun d => by have := he d; infer_instance) hv)
  have := Group.IsFinitelyPresented.quotient h.outer.ker (IsFinitelyNormallyGenerated.of_FG _)
  exact .equiv (QuotientGroup.quotientKerEquivRange h.outer)

/- For a rigid free diagram with virtually cyclic edge groups and hyperbolic vertex groups whose
relative outer groups are finitely presented, the outer classes induced by markings form a finitely
presented group. -/
theorem fp_relative_range (hr : T.Rigid) (he : ∀ d, Group.IsVirtuallyCyclic (T.edge d))
    (hv : ∀ i, Group.IsHyperbolic (T.V i))
    (hfp : ∀ i, Group.IsFinitelyPresented (marked.relative (T.incident i))) :
    Group.IsFinitelyPresented h.outer.range := by
  have hf (i) : Group.IsFinitelyPresented (marked (T.incident i)) := by
    refine marked.fp_relative (hv i) ?_ (hfp i)
    rintro ⟨d, rfl⟩
    have := he d
    obtain ⟨_, _, hπ, _⟩ := (fp_virtuallyCyclic (A := T.edge d)).out
    exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective hπ)
  have := fp_pi hf
  have := (Group.fg_iff_subgroup_fg _).mpr (h.fg_ker hr he hv)
  have := Group.IsFinitelyPresented.quotient h.outer.ker (IsFinitelyNormallyGenerated.of_FG _)
  exact .equiv (QuotientGroup.quotientKerEquivRange h.outer)

end Free

end Diagram

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
