/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GraphAction
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# Half-trees and the four-point condition for simplicial trees
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.TreeSides

open SimpleGraph CerednikDrinfeld.Mumford

variable {X : Type*} {T : SimpleGraph X} (ht : T.IsTree)

/- Distance from the first vertex is strictly smaller at a neighbour of any other vertex. -/
theorem parent (ht : T.IsTree) (x y : X) (hne : x ≠ y) :
    ∃ z, T.Adj y z ∧ T.dist x z < T.dist x y :=
  (exists_parent ht.connected hne.symm).imp fun _ h => ⟨h.1, Nat.lt_of_succ_le h.2.le⟩

include ht

private theorem on_path {x y z : X} (p : T.Walk x y) (hp : p.IsPath)
    (hl : p.length = T.dist x y) (h : T.Adj y z) (hz : T.dist x z < T.dist x y) :
    z = p.penultimate := by
  apply ht.isAcyclic.eq_penultimate_of_adj_end hp h
  by_contra he
  obtain ⟨q, hq, heq⟩ := ht.connected.exists_path_of_dist x z
  have hy := ht.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp h.symm he
  rw [ht.isAcyclic.path_concat hp hq h hy, Walk.length_concat, hl] at heq
  omega

/- A vertex has at most one neighbour closer to a given basepoint. -/
theorem unique_lower {x y z w : X} (hz : T.Adj y z) (hw : T.Adj y w)
    (hl : T.dist x z < T.dist x y) (hl' : T.dist x w < T.dist x y) : z = w := by
  obtain ⟨p, hp, h⟩ := ht.connected.exists_path_of_dist x y
  exact (on_path ht p hp h hz hl).trans (on_path ht p hp h hw hl').symm

/- The oriented edge from `a` to `b` is the only edge crossing from the half-tree
containing `a` to the other half-tree. -/
theorem cross {a b x y : X} (e : T.Adj a b) (f : T.Adj x y)
    (hx : T.dist a x < T.dist b x) (hy : T.dist b y < T.dist a y) : x = a ∧ y = b := by
  have h₁ := ht.dist_eq_dist_add_one_of_adj a f
  have h₂ := ht.dist_eq_dist_add_one_of_adj b f
  have he : x = a := by
    by_contra hn
    obtain ⟨z, hz, hl⟩ := parent ht a x (Ne.symm hn)
    have hs := ht.connected.dist_triangle (u := b) (v := a) (w := z)
    rw [dist_eq_one_iff_adj.mpr e.symm] at hs
    have h := unique_lower ht hz f (x := b) (by omega) (by omega)
    subst z
    omega
  subst x
  exact ⟨rfl, unique_lower ht f e (x := b) (by omega) (by
    rw [dist_self, dist_eq_one_iff_adj.mpr e.symm]; decide)⟩

/- A path between opposite sides of an edge passes through its first endpoint. -/
theorem through {a b x y : X} (e : T.Adj a b)
    (hx : T.dist a x < T.dist b x) (hy : T.dist b y < T.dist a y) :
    T.dist x y = T.dist x a + T.dist a y := by
  induction x using (measure (T.dist y)).wf.induction with
  | h x ih =>
    have hn : y ≠ x := by rintro rfl; omega
    obtain ⟨z, hz, hl⟩ := parent ht y x hn
    rcases (ht.dist_ne_of_adj z e).lt_or_gt with h | h
    · rw [T.dist_comm (u := z), T.dist_comm (u := z)] at h
      have eq := ih z hl h
      have h₁ := ht.connected.dist_triangle (u := x) (v := z) (w := a)
      rw [dist_eq_one_iff_adj.mpr hz] at h₁
      have h₂ := ht.connected.dist_triangle (u := x) (v := a) (w := y)
      rw [T.dist_comm (u := y), T.dist_comm (u := y)] at hl
      omega
    · rw [T.dist_comm (u := z), T.dist_comm (u := z)] at h
      rw [(cross ht e hz hx h).1, dist_self, zero_add]

/- The vertex distance of a tree satisfies the four-point inequality, also for infinite
trees and with no local finiteness assumption. -/
theorem four (x y z w : X) : T.dist x z + T.dist y w ≤
    max (T.dist x y + T.dist z w) (T.dist x w + T.dist y z) := by
  induction x using (measure (T.dist z)).wf.induction with
  | h x ih =>
    by_cases hx : z = x
    · subst z
      rw [dist_self, zero_add, T.dist_comm (u := x) (v := y)]
      exact le_max_of_le_left ht.connected.dist_triangle
    obtain ⟨a, e, h⟩ := parent ht z x hx
    have hrec := ih a h
    rw [T.dist_comm (u := z), T.dist_comm (u := z)] at h
    have hy := ht.dist_eq_dist_add_one_of_adj y e
    have hw := ht.dist_eq_dist_add_one_of_adj w e
    rw [T.dist_comm (u := y), T.dist_comm (u := y)] at hy
    rw [T.dist_comm (u := w), T.dist_comm (u := w)] at hw
    rcases hy with hy | hy
    · rcases hw with hw | hw
      · have hz := ht.dist_eq_dist_add_one_of_adj z e
        rw [T.dist_comm (u := z), T.dist_comm (u := z)] at hz
        omega
      · have he := through ht e (x := w) (by omega) h
        have hu := ht.connected.dist_triangle (u := y) (v := x) (w := w)
        rw [T.dist_comm (u := w), T.dist_comm (u := w)] at he
        rw [T.dist_comm (u := y) (v := x)] at hu
        omega
    · have he := through ht e (x := y) (by omega) h
      have hu := ht.connected.dist_triangle (u := y) (v := x) (w := w)
      omega

omit ht in
/- A graph action preserves the vertex distance. -/
theorem dist_smul {G : Type*} [Group G] [MulAction G X] [GraphAction G T]
    (g : G) (x y : X) : T.dist (g • x) (g • y) = T.dist x y := by
  let e : T ≃g T :=
    { toEquiv := MulAction.toPerm g
      map_rel_iff' := by
        intro a b
        change T.Adj (g • a) (g • b) ↔ T.Adj a b
        exact ⟨fun h => by simpa using GraphAction.smul_adj g⁻¹ h, GraphAction.smul_adj g⟩ }
  exact e.dist_eq x y

omit ht in
/- An action without inversions has an invariant orientation. -/
theorem exists_orientation {G : Type*} [Group G] [MulAction G X] [GraphAction G T]
    (hinv : ∀ x y : X, T.Adj x y → ∀ g : G, g • x = y → g • y ≠ x) :
    ∃ o : T.Dart → Prop, (∀ (g : G) d, o (g • d) ↔ o d) ∧ ∀ d, o d.symm ↔ ¬ o d := by
  classical
  let _ : LinearOrder (QuotEdge G T) := linearOrderOfSTO WellOrderingRel
  have hn (d : T.Dart) : quotientReversal G T (Quotient.mk'' d) ≠ Quotient.mk'' d := by
    rw [Ne, quotientReversal_mk_eq_self_iff]
    rintro ⟨g, hg⟩
    exact hinv d.fst d.snd d.adj g (congrArg (fun e : T.Dart => e.fst) hg)
      (congrArg (fun e : T.Dart => e.snd) hg)
  refine ⟨fun d => (Quotient.mk'' d : QuotEdge G T) < quotientReversal G T (Quotient.mk'' d),
    fun g d => ?_, fun d => ?_⟩
  · have h : (Quotient.mk'' (g • d) : QuotEdge G T) = Quotient.mk'' d :=
      Quotient.sound ⟨g, rfl⟩
    beta_reduce
    rw [h]
  · beta_reduce
    rw [quotientReversal_mk, quotientReversal_mk, Dart.symm_symm, not_lt]
    have h := hn d
    rw [quotientReversal_mk] at h
    exact ⟨le_of_lt, fun h' => lt_of_le_of_ne h' h⟩

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.TreeSides
