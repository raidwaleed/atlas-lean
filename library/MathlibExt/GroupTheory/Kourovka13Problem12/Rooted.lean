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
# The extension property for a rooted tree of cosets
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram

open Subgroup

universe u

variable {G : Type u} [Group G] (T : Diagram G)

/- Levels rooted at the base coset. Every edge joins different levels and each positive-level
coset has a unique edge to a strictly lower level. The vertices are the cosets `g Vᵢ`; an edge
`(g,d)` goes from `g Vₒ₍d₎` to `g t(d) Vₒ₍rev d₎`. -/
structure Rooted where
  level : T.I → G → ℕ
  zero : ∀ i g, level i g = 0 ↔ i = T.base ∧ g ∈ T.V i
  same : ∀ i g (x : T.V i), level i (g * x.val) = level i g
  step : ∀ d g, level (T.o (T.rev d)) (g * T.t d) ≠ level (T.o d) g
  parent : ∀ i g, level i g ≠ 0 → ∃ (d : T.D) (r : G), T.o d = i ∧ r⁻¹ * g ∈ T.V i ∧
    level (T.o (T.rev d)) (r * T.t d) < level i g
  unique : ∀ d e r s, T.o d = T.o e → r⁻¹ * s ∈ T.V (T.o d) →
    level (T.o (T.rev d)) (r * T.t d) < level (T.o d) r →
    level (T.o (T.rev e)) (s * T.t e) < level (T.o e) s →
    d = e ∧ (r * T.t d)⁻¹ * (s * T.t e) ∈ T.V (T.o (T.rev d))

/- Transporter prescribed by the two end markings. -/
private def transport (a : T.Marks) (d : T.D) : G :=
  (T.label a d).val⁻¹ * T.t d * (T.label a (T.rev d)).val

/- The transporter of the reversed edge is the inverse. -/
private theorem transport_rev (a : T.Marks) (d : T.D) : T.transport a (T.rev d) =
    (T.transport a d)⁻¹ := by
  unfold transport
  rw [T.invol d, T.rev_t]; group

/- Transporters intertwine the vertex automorphisms on the edge groups. -/
private theorem transport_slide (a : T.Marks) (d : T.D) (x : T.V (T.o d))
    (y : T.V (T.o (T.rev d))) (he : x.val * T.t d = T.t d * y.val) :
    (T.localAut a _ x).val * T.transport a d = T.transport a d * (T.localAut a _ y).val := by
  have hx : x ∈ T.edge d := by
    change MulAut.conj (T.t d)⁻¹ x.val ∈ T.V (T.o (T.rev d))
    rw [MulAut.conj_apply, inv_inv, mul_assoc, he, inv_mul_cancel_left]
    exact y.property
  have hy : y ∈ T.edge (T.rev d) := by
    change MulAut.conj (T.t (T.rev d))⁻¹ y.val ∈ T.V (T.o (T.rev (T.rev d)))
    rw [T.invol d, T.rev_t, inv_inv, MulAut.conj_apply, ← he, mul_inv_cancel_right]
    exact x.property
  rw [T.label_conj _ _ _ hx, T.label_conj _ _ _ hy]
  simp only [coe_mul, coe_inv, transport]
  simp only [mul_assoc, mul_inv_cancel_left]
  rw [← mul_assoc x.val, he, mul_assoc]

namespace Rooted

variable {T} (R : T.Rooted) (a : T.Marks)

/- The potential of a marking, computed along parent edges. -/
private noncomputable def value (i : T.I) (g : G) : G := by
  classical
  exact if h : R.level i g = 0 then (T.localAut a i ⟨g, ((R.zero i g).mp h).2⟩).val
    else
      let d := (R.parent i g h).choose
      let r := (R.parent i g h).choose_spec.choose
      let spec := (R.parent i g h).choose_spec.choose_spec
      value (T.o (T.rev d)) (r * T.t d) * (T.transport a d)⁻¹ *
        (T.localAut a i ⟨r⁻¹ * g, spec.2.1⟩).val
termination_by R.level i g
decreasing_by exact spec.2.2

/- Levels are constant on cosets of vertex groups. -/
theorem same_coset {i : T.I} {r g : G} (h : r⁻¹ * g ∈ T.V i) : R.level i g = R.level i r := by
  simpa using R.same i r ⟨_, h⟩

/- Computing the potential via any parent edge is independent of its representative. -/
private theorem any_parent (d : T.D) (r g : G) (h : r⁻¹ * g ∈ T.V (T.o d))
    (hl : R.level (T.o (T.rev d)) (r * T.t d) < R.level (T.o d) g)
    (ih : ∀ i x, R.level i x < R.level (T.o d) g → ∀ y : T.V i,
      R.value a i (x * y.val) = R.value a i x * (T.localAut a i y).val) :
    R.value a (T.o d) g = R.value a (T.o (T.rev d)) (r * T.t d) *
      (T.transport a d)⁻¹ * (T.localAut a _ ⟨_, h⟩).val := by
  classical
  have hn : R.level (T.o d) g ≠ 0 := by omega
  conv_lhs => rw [value, dite_eq_right hn]
  generalize hp : R.parent (T.o d) g hn = p
  let e := p.choose
  let s := p.choose_spec.choose
  have h' : s⁻¹ * g ∈ T.V (T.o d) := p.choose_spec.choose_spec.2.1
  have hl' : R.level (T.o (T.rev e)) (s * T.t e) < R.level (T.o d) g :=
    p.choose_spec.choose_spec.2.2
  have he : T.o e = T.o d := p.choose_spec.choose_spec.1
  have hrs : r⁻¹ * s ∈ T.V (T.o d) := by simpa using mul_mem h (inv_mem h')
  have key := R.unique d e r s he.symm hrs
    (by rwa [← R.same_coset h]) (by rwa [he, ← R.same_coset h'])
  have ee := key.1
  have hs := key.2
  change R.value a (T.o (T.rev e)) (s * T.t e) * (T.transport a e)⁻¹ *
    (T.localAut a (T.o d) ⟨_, h'⟩).val = _
  rw [← ee] at hs ⊢
  let x : T.V (T.o d) := ⟨_, hrs⟩
  let y : T.V (T.o (T.rev d)) := ⟨_, hs⟩
  have hxy : x.val * T.t d = T.t d * y.val := by
    change r⁻¹ * s * T.t d = T.t d * ((r * T.t d)⁻¹ * (s * T.t d))
    group
  have eq := ih _ _ hl y
  rw [show r * T.t d * y.val = s * T.t d from mul_inv_cancel_left _ _] at eq
  have hs' : (⟨_, h⟩ : T.V (T.o d)) = x * ⟨_, h'⟩ := by
    apply Subtype.ext
    change r⁻¹ * g = r⁻¹ * s * (s⁻¹ * g)
    group
  have hsli := T.transport_slide a d x y hxy
  have heq : (T.localAut a _ y).val * (T.transport a d)⁻¹ =
      (T.transport a d)⁻¹ * (T.localAut a _ x).val := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, hsli, inv_mul_cancel_left]
  rw [eq, hs', map_mul, coe_mul, mul_assoc (R.value a _ _) _ (T.transport a d)⁻¹, heq]
  simp only [mul_assoc]

/- The potential is equivariant for the vertex automorphisms. -/
private theorem value_vertex (i : T.I) (g : G) (x : T.V i) :
    R.value a i (g * x.val) = R.value a i g * (T.localAut a i x).val := by
  classical
  have aux (n : ℕ) : ∀ i g, R.level i g = n → ∀ x : T.V i,
      R.value a i (g * x.val) = R.value a i g * (T.localAut a i x).val := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i g hg x
      by_cases hz : R.level i g = 0
      · have hz' := (R.same i g x).trans hz
        have he : (⟨g * x.val, ((R.zero _ _).mp hz').2⟩ : T.V i) =
            ⟨g, ((R.zero _ _).mp hz).2⟩ * x := rfl
        rw [value, dite_eq_left hz', value, dite_eq_left hz, he, map_mul, coe_mul]
      obtain ⟨d, r, rfl, hr, hl⟩ := R.parent i g hz
      have hr' : r⁻¹ * (g * x.val) ∈ T.V (T.o d) := by
        rw [← mul_assoc]; exact mul_mem hr x.property
      have hl' : R.level (T.o (T.rev d)) (r * T.t d) < R.level (T.o d) (g * x.val) := by
        rwa [R.same]
      have he : (⟨_, hr'⟩ : T.V (T.o d)) = ⟨_, hr⟩ * x :=
        Subtype.ext (mul_assoc _ _ _).symm
      rw [R.any_parent a d _ _ hr' hl' (fun j y h => ih _ (by rwa [R.same, hg] at h) j y rfl),
        R.any_parent a d _ _ hr hl (fun j y h => ih _ (by rwa [hg] at h) j y rfl),
        he, map_mul, coe_mul]
      simp only [mul_assoc]
  exact aux _ i g rfl x

/- The potential is multiplied by the transporter along edges. -/
private theorem value_edge (d) (g : G) : R.value a (T.o (T.rev d)) (g * T.t d) =
    R.value a (T.o d) g * T.transport a d := by
  have down (d) (g : G) (hl : R.level (T.o (T.rev d)) (g * T.t d) < R.level (T.o d) g) :
      R.value a (T.o (T.rev d)) (g * T.t d) = R.value a (T.o d) g * T.transport a d := by
    have hm : g⁻¹ * g ∈ T.V (T.o d) := by simp
    have eq := R.any_parent a d _ _ hm hl fun i x _ => R.value_vertex a i x
    rw [show (⟨_, hm⟩ : T.V (T.o d)) = 1 by ext; simp, map_one, coe_one, mul_one] at eq
    rw [eq, inv_mul_cancel_right]
  rcases (R.step d g).lt_or_gt with hl | hl
  · exact down d g hl
  have he := down (T.rev d) (g * T.t d) (by rw [T.invol, T.rev_t, mul_inv_cancel_right]; exact hl)
  rw [T.invol, T.rev_t, mul_inv_cancel_right, T.transport_rev] at he
  rw [he, inv_mul_cancel_right]

include R in
/- A property of the base vertex which propagates along vertex groups and edges holds
everywhere. -/
theorem propagate {p : T.I → G → Prop} (h₁ : p T.base 1)
    (hv : ∀ i g, p i g → ∀ x : T.V i, p i (g * x.val))
    (he : ∀ d g, p (T.o d) g → p (T.o (T.rev d)) (g * T.t d)) : ∀ i g, p i g := by
  have aux (n : ℕ) : ∀ i g, R.level i g = n → p i g := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i g h
      by_cases hz : R.level i g = 0
      · obtain ⟨rfl, hg⟩ := (R.zero _ _).mp hz
        simpa using hv _ _ h₁ ⟨_, hg⟩
      obtain ⟨d, r, rfl, hr, hl⟩ := R.parent i g hz
      have hp := ih _ (hl.trans_eq h) _ _ rfl
      have hs := he (T.rev d) _ hp
      rw [T.invol, T.rev_t, mul_inv_cancel_right] at hs
      simpa using hv _ _ hs ⟨_, hr⟩
  exact fun i g => aux _ i g rfl

/- The potential is determined by its values at the base vertex. -/
private theorem translates (g : G) (i : T.I) (x : G) : R.value a i (g * x) =
    R.value a T.base g * (R.value a T.base 1)⁻¹ * R.value a i x := by
  revert i x
  refine R.propagate ?_ ?_ ?_
  · simp
  · intro i y hy z
    rw [← mul_assoc, R.value_vertex, R.value_vertex, hy, mul_assoc]
  intro d y hy
  rw [← mul_assoc, R.value_edge, R.value_edge, hy, mul_assoc]

/- The normal-form extension property follows from the rooted tree of cosets. -/
theorem free (R : T.Rooted) : T.Free := by
  intro a
  let F (i j) (x : G) := (R.value a i 1)⁻¹ * R.value a j x
  have hf : T.Extends a F := by
    constructor
    · intro i j k x y
      unfold F
      have eq := R.translates a x j 1
      rw [mul_one] at eq
      rw [R.translates a x k y, eq]; group
    · intro i x
      have h := R.value_vertex a i 1 x
      rw [one_mul] at h
      unfold F
      rw [h, inv_mul_cancel_left]
    · intro d
      have h := R.value_edge a d 1
      rw [one_mul] at h
      unfold F
      rw [h, inv_mul_cancel_left]; rfl
  refine ⟨F, hf, fun f h => ?_⟩
  have eq : ∀ j x, f T.base j x = F T.base j x := by
    refine R.propagate ?_ ?_ ?_
    · exact (h.vertex T.base 1).trans (hf.vertex T.base 1).symm
    · intro i g hg x
      rw [h.mul _ i i, hf.mul _ i i, hg, h.vertex, hf.vertex]
    · intro d g hg
      rw [h.mul _ (T.o d) _, hf.mul _ (T.o d) _, hg, h.transporter, hf.transporter]
  funext i j x
  apply mul_left_cancel (a := f T.base i 1)
  rw [← h.mul, eq, eq i, ← hf.mul]

end Rooted

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.Diagram
