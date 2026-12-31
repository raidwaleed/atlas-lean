/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SkeletonCases

/-!
# Incidence graphs of transverse coverings

V. Guirardel, *Actions of finitely generated groups on R-trees*, arXiv:math/0607295v3, §1.3.
-/

@[expose] public section

open Set Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {I J T : Type*} [MetricSpace T]

-- Distinct subtrees in the family have at most one point in common.
def Transverse (Y : I → Set T) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ Y i, x ∈ Y j → ∀ y ∈ Y i, y ∈ Y j → x = y

-- The distance identity for `p` to be a gate from `x` to `A`, without requiring `p ∈ A`.
def AtGate (A : Set T) (p x : T) : Prop :=
  ∀ z ∈ A, dist x p + dist p z = dist x z

private theorem gate_self (A : Set T) (p : T) : AtGate A p p := fun _ _ => by simp

-- A point in a subtree coincides with its gate.
theorem gate_eq {A : Set T} {p x : T} (h : AtGate A p x) (hx : x ∈ A) : x = p := by
  have hh := h x hx
  rw [dist_self, dist_comm p x] at hh
  exact dist_eq_zero.mp (by linarith)

-- In a real tree, suppose `AtGate A p x` holds but `AtGate A p y` does not. Then `p` lies
-- between `x` and `y`, and the segments from `p` to `y` and to some point of `A` share a
-- nondegenerate initial part. Membership of `p` in `A` is not required.
theorem gate_across (hT : IsRealTree T) {A : Set T} {p x y : T}
    (h : AtGate A p x) (hn : ¬ AtGate A p y) :
    dist x p + dist p y = dist x y ∧
    ∃ z ∈ A, ∃ w ≠ p, dist p w + dist w z = dist p z ∧ dist p w + dist w y = dist p y := by
  unfold AtGate at hn
  push Not at hn
  obtain ⟨z, hz, hne⟩ := hn
  obtain ⟨w, hw, hwz, hwy, hzy⟩ := hT.2.exists_median hT.1 p z y
  have hwp : w ≠ p := by
    intro he
    rw [he, dist_comm z p, dist_comm p y, dist_comm z y] at hzy
    exact hne (by linarith)
  refine ⟨?_, z, hz, w, hwp, hwz, hwy⟩
  have hh := hT.2.four_point p x y z
  have h₀ : gromovProduct p x z = 0 := by
    rw [gromovProduct_eq, dist_comm p x, ← h z hz]; ring
  have h₁ : 0 < gromovProduct p y z := by
    rw [gromovProduct_comm, ← hw]; exact dist_pos.mpr hwp.symm
  have h₂ : gromovProduct p x y ≤ 0 := by
    by_contra! ht
    linarith [lt_min ht h₁]
  rw [gromovProduct_eq, dist_comm p x] at h₂
  exact le_antisymm (by linarith) (dist_triangle _ _ _)

private theorem gate_constant (hT : IsRealTree T) {Y : I → Set T} (ht : Transverse Y)
    (hc : ∀ i, IsConvexSubtree (Y i)) {i j : I} (hij : i ≠ j) {p x y : T} (hp : p ∈ Y i)
    (hx : x ∈ Y j) (hy : y ∈ Y j) (h : AtGate (Y i) p x) : AtGate (Y i) p y := by
  by_contra hn
  obtain ⟨hxy, z, hz, w, hw, hwz, hwy⟩ := gate_across hT h hn
  have hpj := hc j hx hy hxy
  exact hw (ht i j hij w (hc i hp hz hwz) (hc j hpj hy hwy) p hp hpj)

-- The bipartite graph of subtrees and their marked junctions.
def incidence (Y : I → Set T) (r : J → T) : SimpleGraph (I ⊕ J) where
  Adj x y := match x, y with
    | .inl i, .inr j => r j ∈ Y i
    | .inr j, .inl i => r j ∈ Y i
    | _, _ => False
  symm := ⟨by rintro (i | j) (k | l) h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

private theorem bridge_of_cut {X : Type*} {A : SimpleGraph X} {u v : X} (P : X → Prop)
    (hu : ¬ P u) (hv : P v) (hc : ∀ x y, A.Adj x y → ¬ P x → P y → s(x, y) = s(u, v)) :
    A.IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff_forall_walk_mem_edges]
  have h : ∀ x y, ∀ w : A.Walk x y, ¬ P x → P y → s(u, v) ∈ w.edges := by
    intro x y w
    induction w with
    | nil => exact fun hn hx => (hn hx).elim
    | @cons x z y hxz w ih =>
      intro hx hy
      rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
      by_cases hz : P z
      · exact Or.inl (hc x z hxz hx hz).symm
      · exact Or.inr (ih hz hy)
  exact fun w => h u v w hu hv

omit [MetricSpace T] in
-- A marked point in a subtree yields an incidence edge.
theorem incidence_adj {Y : I → Set T} {r : J → T} {i : I} {j : J} (hm : r j ∈ Y i) :
    (incidence Y r).Adj (.inl i) (.inr j) := hm

private theorem incidence_bridge (hT : IsRealTree T) {Y : I → Set T} (ht : Transverse Y)
    (hc : ∀ i, IsConvexSubtree (Y i)) {r : J → T} (hr : Function.Injective r)
    {i : I} {j : J} (hij : r j ∈ Y i) :
    (incidence Y r).IsBridge s(Sum.inl i, Sum.inr j) := by
  let P : I ⊕ J → Prop := Sum.elim
    (fun k => i ≠ k ∧ ∃ x ∈ Y k, AtGate (Y i) (r j) x)
    (fun l => AtGate (Y i) (r j) (r l))
  refine bridge_of_cut P (fun h => h.1 rfl) (gate_self _ _) ?_
  rintro (k | l) (m | n) hxy hx hy
  · exact False.elim hxy
  · have hkn : r n ∈ Y k := hxy
    have he : i = k := by
      by_contra hn
      exact hx ⟨hn, r n, hkn, hy⟩
    subst k
    have hn : n = j := hr (gate_eq hy hkn)
    rw [hn]
  · obtain ⟨hne, x, hxm, hg⟩ := hy
    exact (hx (gate_constant hT ht hc hne hij hxm hxy hg)).elim
  · exact False.elim hxy

-- The incidence graph of the transverse family has no cycle.
theorem incidence_acyclic (hT : IsRealTree T) {Y : I → Set T} (ht : Transverse Y)
    (hc : ∀ i, IsConvexSubtree (Y i)) {r : J → T} (hr : Function.Injective r) :
    (incidence Y r).IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  rintro (i | j) (k | l) h
  · exact False.elim h
  · exact incidence_bridge hT ht hc hr h
  · rw [Sym2.eq_swap]; exact incidence_bridge hT ht hc hr h
  · exact False.elim h

end MathlibExt.GroupTheory.Shortening.Internal
