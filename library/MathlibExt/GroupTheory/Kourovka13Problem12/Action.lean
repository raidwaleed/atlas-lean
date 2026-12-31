/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Gallery
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group

/-!
# Finite presentation from a group action

A variant of Theorem 4 of K. S. Brown, *Presentations for groups acting on simply-connected
complexes*, J. Pure Appl. Algebra 32 (1984). Simple connectivity is replaced by the existence of
vertex potentials for flat labellings of the edges.
-/

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Subgroup MulAction

universe u v

variable {A : Type u} [Group A] {X : Type v} [MulAction A X]

/- A connected invariant graph with finitely many orbits of triangles, including degenerate
triangles. The endpoints of each edge have finitely generated common stabilizer. -/
public structure ActionComplex (A : Type u) [Group A] (X : Type v) [MulAction A X] where
  R : X → X → Prop
  refl : ∀ x, R x x
  symm : ∀ x y, R x y → R y x
  invariant : ∀ (g : A) (x y : X), R x y → R (g • x) (g • y)
  connected : ∀ x y, Relation.ReflTransGen R x y
  finite : ∃ S : Set X, S.Finite ∧ ∀ x y z, R x y → R y z → R x z →
    ∃ g : A, g • x ∈ S ∧ g • y ∈ S ∧ g • z ∈ S
  edge : ∀ x y, R x y → Group.FG (stabilizer A x ⊓ stabilizer A y : Subgroup A)

namespace ActionComplex

variable (C : ActionComplex A X)

/- Integrability of flat edge labellings, a combinatorial simple connectivity condition. -/
@[expose] public def Integrable : Prop :=
  ∀ (B : Type u) [Group B] (w : X → X → B),
    (∀ x y z, C.R x y → C.R y z → C.R x z → w x y * w y z = w x z) →
      ∃ v : X → B, ∀ x y, C.R x y → v x * w x y = v y

/- A finite connected family covering the orbits of triangles. -/
private structure Patch where
  S : Set X
  finite : S.Finite
  base : S
  joined : ∀ i j : S, Relation.ReflTransGen (fun a b : S => C.R a.val b.val) i j
  covers : ∀ x y z, C.R x y → C.R y z → C.R x z → ∃ g : A,
    g • x ∈ S ∧ g • y ∈ S ∧ g • z ∈ S

/- A nonempty connected invariant complex with finitely many orbits of triangles has a finite
connected patch whose translates cover every triangle. -/
private theorem hasPatch [Nonempty X] : Nonempty (Patch C) := by
  classical
  let p := Classical.arbitrary X
  let step (S : Set X) (a b : X) := C.R a b ∧ b ∈ S
  have path (y : X) : ∃ S : Set X, S.Finite ∧ p ∈ S ∧ y ∈ S ∧
      ∀ x ∈ S, Relation.ReflTransGen (step S) p x := by
    induction C.connected p y with
    | refl => exact ⟨{p}, Set.finite_singleton _, rfl, rfl, fun _ hx => by
        obtain rfl := Set.mem_singleton_iff.mp hx; exact .refl⟩
    | @tail y z _ hy ih =>
      obtain ⟨S, hS, hp, hym, h⟩ := ih
      have h' (x) (hx : x ∈ S) : Relation.ReflTransGen (step (insert z S)) p x := by
        exact Relation.ReflTransGen.mono (r := step S) (fun _ _ he =>
          ⟨he.1, Or.inr he.2⟩) _ _ (h x hx)
      refine ⟨insert z S, hS.insert _, Or.inr hp, Or.inl rfl, ?_⟩
      rintro x (rfl | hx)
      · exact (h' y hym).tail ⟨hy, Or.inl rfl⟩
      exact h' x hx
  obtain ⟨S, hS, hcov⟩ := C.finite
  choose B hb hbp hby hbc using path
  let U := insert p (⋃ i ∈ S, B i)
  have hu : U.Finite := (hS.biUnion (fun i _ => hb i)).insert _
  have hsub (i) (hi : i ∈ S) : B i ⊆ U := fun x hx =>
    Or.inr (Set.mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  have hsub' : S ⊆ U := fun i hi => hsub i hi (hby i)
  have hp : p ∈ U := Or.inl rfl
  have hc (x : X) (hx : x ∈ U) : Relation.ReflTransGen (step U) p x := by
    rcases hx with rfl | hx
    · exact .refl
    obtain ⟨i, hi, hx⟩ := Set.mem_iUnion₂.mp hx
    exact Relation.ReflTransGen.mono (r := step (B i)) (fun _ _ he =>
      ⟨he.1, hsub i hi he.2⟩) _ _ (hbc i x hx)
  let R (a b : U) := C.R a.val b.val
  have reach (x : X) (h : Relation.ReflTransGen (step U) p x) :
      ∃ u : U, u.val = x ∧ Relation.ReflTransGen R ⟨p, hp⟩ u := by
    induction h with
    | refl => exact ⟨_, rfl, .refl⟩
    | tail _ h ih =>
      obtain ⟨u, rfl, hu⟩ := ih
      exact ⟨⟨_, h.2⟩, rfl, hu.tail h.1⟩
  have reach' (i : U) : Relation.ReflTransGen R ⟨p, hp⟩ i := by
    obtain ⟨u, hu, h⟩ := reach _ (hc i i.property)
    exact Subtype.ext hu ▸ h
  refine ⟨⟨U, hu, ⟨p, hp⟩, ?_, ?_⟩⟩
  · intro i j
    have hi : Relation.ReflTransGen R i ⟨p, hp⟩ := by
      have h : Relation.ReflTransGen (Function.swap R) i ⟨p, hp⟩ :=
        Relation.reflTransGen_swap.mpr (reach' i)
      exact Relation.ReflTransGen.mono (r := Function.swap R)
        (fun a b => C.symm b.val a.val) _ _ h
    exact hi.trans (reach' j)
  · intro x y z hxy hyz hxz
    obtain ⟨g, h₁, h₂, h₃⟩ := hcov x y z hxy hyz hxz
    exact ⟨g, hsub' h₁, hsub' h₂, hsub' h₃⟩

/- The pairs of stabilizer elements intertwined by `g` along an edge from `x` to `g • y` form a
finitely generated group. -/
private theorem fg_twins (x y : X) (g : A) (he : C.R x (g • y)) :
    (twins (stabilizer A x).subtype (stabilizer A y).subtype g).FG := by
  let H := stabilizer A x
  let K := stabilizer A y
  let S := H ⊓ stabilizer A (g • y)
  let D := twins H.subtype K.subtype g
  have : Group.FG S := C.edge _ _ he
  let f : S →* D :=
    { toFun a := ⟨(⟨a, a.property.1⟩, ⟨g⁻¹ * a.val * g, by
        have h : a.val • (g • y) = g • y := a.property.2
        rw [mem_stabilizer_iff, mul_smul, mul_smul, h, inv_smul_smul]⟩), by
        change a.val * g = g * (g⁻¹ * a.val * g)
        group⟩
      map_one' := by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext; change g⁻¹ * 1 * g = 1; group
      map_mul' a b := by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply Subtype.ext
          change g⁻¹ * (a.val * b.val) * g = g⁻¹ * a.val * g * (g⁻¹ * b.val * g)
          group }
  have hf : Function.Surjective f := by
    rintro ⟨⟨a, b⟩, he⟩
    change a.val * g = g * b.val at he
    have hb : b.val • y = y := b.property
    refine ⟨⟨a, a.property, ?_⟩, ?_⟩
    · change a.val • (g • y) = g • y
      rw [← mul_smul, he, mul_smul, hb]
    apply Subtype.ext; apply Prod.ext
    · rfl
    · apply Subtype.ext
      change g⁻¹ * a.val * g = b.val
      rw [mul_assoc, he, inv_mul_cancel_left]
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective hf)

namespace Patch

variable {C} (P : ActionComplex.Patch C)

/- The elements carrying the second vertex of the patch to a neighbour of the first one. -/
private def E (i j : P.S) := {g : A | C.R i.val (g • j.val)}

/- Finitely many pairs represent all triangles through vertices of the patch, up to the
stabilizers of their vertices. -/
private theorem face_cover (i j k : P.S) : ∃ R : Set (A × A), R.Finite ∧
    ∀ a b, Triangle P.E i j k a b → ∃ t ∈ R, Triangle P.E i j k t.1 t.2 ∧
      ∃ (l : stabilizer A i.val) (m : stabilizer A j.val) (r : stabilizer A k.val),
        a = l.val * t.1 * m.val⁻¹ ∧ b = m.val * t.2 * r.val⁻¹ := by
  classical
  have : Finite P.S := P.finite.to_subtype
  have ht (x y : X) : ∃ t : A, (∃ a : A, a • x = y) → t • x = y := by
    by_cases h : ∃ a : A, a • x = y
    · exact ⟨_, fun _ => h.choose_spec⟩
    · exact ⟨1, fun hh => (h hh).elim⟩
  choose t ht using ht
  let pairs (s : P.S × P.S × P.S) :=
    ((t i.val s.1.val)⁻¹ * t j.val s.2.1.val, (t j.val s.2.1.val)⁻¹ * t k.val s.2.2.val)
  refine ⟨Set.range pairs, Set.finite_range _, ?_⟩
  intro a b h
  have hab : C.R (a • j.val) ((a * b) • k.val) := by
    rw [mul_smul]
    exact C.invariant a _ _ h.2.1
  obtain ⟨g, gx, gy, gz⟩ := P.covers _ _ _ h.1 hab h.2.2
  let x := t i.val (g • i.val)
  let y := t j.val (g • (a • j.val))
  let z := t k.val (g • ((a * b) • k.val))
  have hx : x • i.val = g • i.val := ht _ _ ⟨g, rfl⟩
  have hy : y • j.val = g • (a • j.val) := ht _ _ ⟨g * a, mul_smul _ _ _⟩
  have hz : z • k.val = g • ((a * b) • k.val) := ht _ _ ⟨g * (a * b), mul_smul _ _ _⟩
  refine ⟨(x⁻¹ * y, y⁻¹ * z), ⟨(⟨_, gx⟩, ⟨_, gy⟩, ⟨_, gz⟩), rfl⟩, ?_, ?_⟩
  · have aux (p q : X) (u v : A) (h : C.R (u • p) (v • q)) : C.R p ((u⁻¹ * v) • q) := by
      rw [mul_smul]
      simpa only [inv_smul_smul] using C.invariant u⁻¹ _ _ h
    refine ⟨aux _ _ x y ?_, aux _ _ y z ?_, ?_⟩
    · rw [hx, hy]; exact C.invariant g _ _ h.1
    · rw [hy, hz]; exact C.invariant g _ _ hab
    · change C.R i.val ((x⁻¹ * y * (y⁻¹ * z)) • k.val)
      rw [show x⁻¹ * y * (y⁻¹ * z) = x⁻¹ * z by group]
      exact aux _ _ _ _ (by rw [hx, hz]; exact C.invariant g _ _ h.2.2)
  · refine ⟨⟨g⁻¹ * x, ?_⟩, ⟨(g * a)⁻¹ * y, ?_⟩, ⟨(g * (a * b))⁻¹ * z, ?_⟩, ?_, ?_⟩
    · rw [mem_stabilizer_iff, mul_smul, hx, inv_smul_smul]
    · rw [mem_stabilizer_iff, mul_smul, hy, ← mul_smul g a, inv_smul_smul]
    · rw [mem_stabilizer_iff, mul_smul, hz, ← mul_smul g (a * b), inv_smul_smul]
    · dsimp; group
    · dsimp; group

/- Double coset representatives with finitely generated twin groups for the edges of the patch. -/
private theorem charts (i j : P.S) :
    Nonempty (Charts (stabilizer A i.val) (stabilizer A j.val) (P.E i j)) := by
  let H := stabilizer A i.val
  let K := stabilizer A j.val
  let π := DoubleCoset.mk H K
  obtain ⟨R, hR, hcov⟩ := P.face_cover i j j
  have hπ : (π '' P.E i j).Finite := by
    apply (hR.image (fun t => π t.1)).subset
    rintro _ ⟨a, ha, rfl⟩
    have hb : 1 ∈ P.E j j := by simpa [E] using C.refl j.val
    obtain ⟨t, ht, _, l, m, _, he, _⟩ := hcov a 1 ⟨ha, hb, by rwa [mul_one]⟩
    exact ⟨t, ht, DoubleCoset.eq.mpr ⟨l.val, l.property, m.val⁻¹, K.inv_mem m.property, he⟩⟩
  obtain ⟨S, hS, hinj, he⟩ := (Set.surjOn_image π (P.E i j)).exists_subset_injOn_image_eq
  have hfin : S.Finite := (show (π '' S).Finite from he.symm ▸ hπ).of_finite_image hinj
  refine ⟨⟨S, hfin, ?_, ?_, fun r hr => C.fg_twins _ _ r (hS hr)⟩⟩
  · intro a ha
    have : π a ∈ π '' S := he.symm ▸ Set.mem_image_of_mem _ ha
    obtain ⟨r, hr, heq⟩ := this
    obtain ⟨l, hl, m, hm, eq⟩ := DoubleCoset.eq.mp heq
    exact ⟨r, hr, ⟨l, hl⟩, ⟨m⁻¹, K.inv_mem hm⟩, by simpa using eq⟩
  intro r hr s hs a b hab
  apply hinj hr hs
  exact DoubleCoset.eq.mpr ⟨a, a.property, b.val⁻¹, K.inv_mem b.property, by
    rw [hab, mul_inv_cancel_right]⟩

/- Every vertex is a translate of a vertex of the patch. -/
private theorem cover_vertex (x : X) : ∃ (g : A) (i : P.S), g • i.val = x := by
  obtain ⟨g, hg, -⟩ := P.covers _ _ _ (C.refl x) (C.refl x) (C.refl x)
  exact ⟨g⁻¹, ⟨_, hg⟩, inv_smul_smul g x⟩

/- The elements carrying vertices of the patch to neighbours generate the group. -/
private theorem spans : closure {a | ∃ i j : P.S, a ∈ P.E i j} = ⊤ := by
  let K := closure {a | ∃ i j : P.S, a ∈ P.E i j}
  have hstep (x y : X) (h : C.R x y) (g k : A) (i j : P.S) (hg : g • i.val = x)
      (hk : k • j.val = y) : g⁻¹ * k ∈ K := by
    apply subset_closure
    refine ⟨i, j, ?_⟩
    change C.R i.val ((g⁻¹ * k) • j.val)
    rw [mul_smul, hk]
    simpa only [← hg, inv_smul_smul] using C.invariant g⁻¹ x y h
  have hreach (x : X) (h : Relation.ReflTransGen C.R P.base.val x) :
      ∀ (g : A) (i : P.S), g • i.val = x → g ∈ K := by
    induction h with
    | refl =>
      intro g i he
      exact subset_closure (show g ∈ {a | ∃ i j : P.S, a ∈ P.E i j} from
        ⟨P.base, i, show C.R P.base.val (g • i.val) by rw [he]; exact C.refl _⟩)
    | @tail y z _ hy ih =>
      intro k j hk
      obtain ⟨g, i, hg⟩ := P.cover_vertex y
      simpa using K.mul_mem (ih g i hg) (hstep y z hy g k i j hg hk)
  rw [eq_top_iff]
  exact fun g _ => hreach _ (C.connected _ (g • P.base.val)) g P.base rfl

/- The gallery of a patch: the stabilizers of its vertices, with the elements carrying vertices of
the patch to neighbours as transitions. -/
private noncomputable def gallery : Gallery A P.S where
  V i := stabilizer A i.val
  E := P.E
  connected i j := by simpa [E] using P.joined i j
  spans := P.spans
  edges i j := (P.charts i j).some
  faces := P.face_cover

/- Integrability of the complex gives integrability of the gallery of a patch. -/
private theorem integrable (hC : C.Integrable) : P.gallery.Integrable := by
  classical
  let π (x : A × P.S) := x.1 • x.2.val
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨g, i, h⟩ := P.cover_vertex x
    exact ⟨(g, i), h⟩
  let s := Function.surjInv hπ
  have hs (x) : π (s x) = x := Function.surjInv_eq hπ x
  have adj (x y) : P.gallery.Adj x y ↔ C.R (π x) (π y) := by
    change C.R x.2.val ((x.1⁻¹ * y.1) • y.2.val) ↔ C.R (x.1 • x.2.val) (y.1 • y.2.val)
    rw [mul_smul]
    exact ⟨fun h => by simpa using C.invariant x.1 _ _ h,
      fun h => by simpa using C.invariant x.1⁻¹ _ _ h⟩
  have lift (x y) (h : C.R x y) : P.gallery.Adj (s x) (s y) := by rwa [adj, hs, hs]
  intro B _ w hw
  obtain ⟨v, hv⟩ := hC B (fun x y => w (s x) (s y))
    (fun x y z h₁ h₂ h₃ => hw _ _ _ (lift x y h₁) (lift y z h₂) (lift x z h₃))
  have same (x) : P.gallery.Adj (s (π x)) x := by rw [adj, hs]; exact C.refl _
  refine ⟨fun x => v (π x) * w (s (π x)) x, ?_⟩
  intro x y h
  have hxy := (adj x y).mp h
  have h' : P.gallery.Adj (s (π x)) y := by rwa [adj, hs]
  rw [mul_assoc, hw _ _ _ (same x) h h', ← hw _ _ _ (lift _ _ hxy) (same y) h',
    ← mul_assoc, hv _ _ hxy]

end Patch

/- A group acting on a nonempty connected graph is finitely presented if flat edge labellings have
vertex potentials, vertex stabilizers are finitely presented, common edge stabilizers are
finitely generated and there are finitely many orbits of triangles, including degenerate ones. -/
public theorem finitelyPresented [Nonempty X] (hC : C.Integrable)
    (hV : ∀ x : X, Group.IsFinitelyPresented (stabilizer A x)) : Group.IsFinitelyPresented A := by
  obtain ⟨P⟩ := C.hasPatch
  have : Finite P.S := P.finite.to_subtype
  exact P.gallery.finitelyPresented (P.integrable hC) (fun i => hV i.val)

end ActionComplex

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
