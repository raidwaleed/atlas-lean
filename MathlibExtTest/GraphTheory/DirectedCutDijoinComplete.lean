/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.DirectedCutDijoinComplete

/-!
# Tests for `MathlibExt.GraphTheory.DirectedCutDijoinComplete`

Positive nonzero tests for `dijoin_iff_stronglyConnected_addReverse_contract` on the 3-vertex
directed path $0 \to 1 \to 2$ (both for a full dijoin and a proper non-dijoin), plus a genuine
negative boundary test showing the characterization fails on a disconnected 2-vertex digraph when
`IsWeaklyConnected` is dropped while `J ⊆ arcSet D` still holds.
-/

open MathlibExt.GraphTheory.DirectedCutDijoinWanted

namespace MathlibExtTest.GraphTheory.DirectedCutDijoinComplete

section PositiveTests

/-- The 3-vertex directed path `0 → 1 → 2` on `Fin 3`. -/
private def path3 : Digraph (Fin 3) :=
  ⟨fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩

private lemma path3_weaklyConnected : IsWeaklyConnected path3 := by
  have h01 : Relation.ReflTransGen (fun x y => path3.Adj x y ∨ path3.Adj y x) 0 1 :=
    Relation.ReflTransGen.single (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have h10 : Relation.ReflTransGen (fun x y => path3.Adj x y ∨ path3.Adj y x) 1 0 :=
    Relation.ReflTransGen.single (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h12 : Relation.ReflTransGen (fun x y => path3.Adj x y ∨ path3.Adj y x) 1 2 :=
    Relation.ReflTransGen.single (Or.inl (Or.inr ⟨rfl, rfl⟩))
  have h21 : Relation.ReflTransGen (fun x y => path3.Adj x y ∨ path3.Adj y x) 2 1 :=
    Relation.ReflTransGen.single (Or.inr (Or.inr ⟨rfl, rfl⟩))
  intro u v
  match u, v with
  | ⟨0, _⟩, ⟨0, _⟩ => exact Relation.ReflTransGen.refl
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨0, _⟩, ⟨2, _⟩ => exact h01.trans h12
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact Relation.ReflTransGen.refl
  | ⟨1, _⟩, ⟨2, _⟩ => exact h12
  | ⟨2, _⟩, ⟨0, _⟩ => exact h21.trans h10
  | ⟨2, _⟩, ⟨1, _⟩ => exact h21
  | ⟨2, _⟩, ⟨2, _⟩ => exact Relation.ReflTransGen.refl

/-- Positive nonzero test: on `0 → 1 → 2`, `J = arcSet path3` is a nonempty dijoin, so both
`addReverse path3 J` and `contract path3 J` are strongly connected. -/
example :
    (arcSet path3).Nonempty ∧
      IsStronglyConnected (addReverse path3 (arcSet path3)) ∧
      IsStronglyConnected (contract path3 (arcSet path3)) := by
  have hne : (arcSet path3).Nonempty := ⟨(0, 1), Or.inl ⟨rfl, rfl⟩⟩
  have hdij : IsDijoin path3 (arcSet path3) := by
    refine ⟨Set.Subset.rfl, fun U hU => ?_⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hU.2.2.2
    exact ⟨(x, y), hxy, hx, hy, hxy⟩
  have hchar := dijoin_iff_stronglyConnected_addReverse_contract path3 (arcSet path3)
    Set.Subset.rfl path3_weaklyConnected
  exact ⟨hne, hchar.1.mp hdij, hchar.2.mp hdij⟩

/-- Positive test for the negative direction: on `0 → 1 → 2`, `J' = {(0, 1)}` is a nonempty
subset of `arcSet path3` that misses the dicut entering `{2}`, so neither `addReverse path3 J'`
nor `contract path3 J'` is strongly connected. -/
example :
    let J' : Set (Fin 3 × Fin 3) := {(0, 1)}
    J'.Nonempty ∧
      ¬ IsStronglyConnected (addReverse path3 J') ∧
      ¬ IsStronglyConnected (contract path3 J') := by
  intro J'
  have hsub : J' ⊆ arcSet path3 := by
    rintro ⟨u, v⟩ huv
    rcases Set.mem_singleton_iff.mp huv with ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩
  have hnot_dij : ¬ IsDijoin path3 J' := by
    intro hdij
    have hshore : IsDicutShore path3 {2} := by
      refine ⟨⟨2, Finset.mem_singleton_self 2⟩, ?_, ?_, ⟨1, ?_, 2, Finset.mem_singleton_self 2,
        Or.inr ⟨rfl, rfl⟩⟩⟩
      · intro h
        have : (0 : Fin 3) ∈ ({2} : Finset (Fin 3)) := h ▸ Finset.mem_univ 0
        simp at this
      · intro u hu v hv huv
        rw [Finset.mem_singleton] at hu
        rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp_all
      · simp
    obtain ⟨⟨x, y⟩, hxyJ', hx, hy, _⟩ := hdij.2 {2} hshore
    rcases Set.mem_singleton_iff.mp hxyJ' with ⟨rfl, rfl⟩
    simp at hy
  have hchar := dijoin_iff_stronglyConnected_addReverse_contract path3 J' hsub path3_weaklyConnected
  exact ⟨⟨(0, 1), Set.mem_singleton _⟩, fun h => hnot_dij (hchar.1.mpr h),
    fun h => hnot_dij (hchar.2.mpr h)⟩

end PositiveTests

section NegativeBoundaryTest

/-- Genuine negative boundary test: on the empty digraph on `Bool` (`D.Adj _ _ = False`) with
`J = ∅`, the hypothesis `J ⊆ arcSet D` holds while `IsWeaklyConnected D` fails. Because `D` has
no arcs, `D` has no dicut shores and `∅` is vacuously a dijoin, yet neither `addReverse D ∅` nor
`contract D ∅` is strongly connected, so both equivalences in the theorem fail. -/
example :
    let D : Digraph Bool := ⟨fun _ _ => False⟩
    let J : Set (Bool × Bool) := ∅
    J ⊆ arcSet D ∧
      ¬ IsWeaklyConnected D ∧
      ¬ (IsDijoin D J ↔ IsStronglyConnected (addReverse D J)) ∧
      ¬ (IsDijoin D J ↔ IsStronglyConnected (contract D J)) := by
  intro D J
  have hJ : J ⊆ arcSet D := Set.empty_subset _
  have hnot_weak : ¬ IsWeaklyConnected D := by
    intro hconn
    have hpath := hconn false true
    have hfalse : ∀ b : Bool, Relation.ReflTransGen (fun x y => D.Adj x y ∨ D.Adj y x) false b →
        b = false := by
      intro b hp
      induction hp with
      | refl => rfl
      | tail _ hstep => rcases hstep with h | h <;> exact h.elim
    exact Bool.noConfusion (hfalse true hpath)
  have hdij : IsDijoin D J := by
    refine ⟨hJ, fun U hU => ?_⟩
    obtain ⟨_, _, _, _, hxy⟩ := hU.2.2.2
    exact hxy.elim
  have hnot_add : ¬ IsStronglyConnected (addReverse D J) := by
    intro hsc
    have hfalse : ∀ b : Bool, Relation.ReflTransGen (addReverse D J).Adj false b → b = false := by
      intro b hp
      induction hp with
      | refl => rfl
      | tail _ hstep =>
        rcases hstep with h | h
        · exact h.elim
        · exact h.elim
    exact Bool.noConfusion (hfalse true (hsc false true))
  have hnot_con : ¬ IsStronglyConnected (contract D J) := by
    intro hsc
    have hfalse : ∀ q : Quot (fun u v : Bool => (u, v) ∈ J),
        Relation.ReflTransGen (contract D J).Adj (Quot.mk _ false) q → q = Quot.mk _ false := by
      intro q hp
      induction hp with
      | refl => rfl
      | tail _ hstep =>
        obtain ⟨_, _, _, _, h⟩ := hstep
        exact h.elim
    have hq : Quot.mk (fun u v : Bool => (u, v) ∈ J) true = Quot.mk _ false :=
      hfalse _ (hsc _ _)
    let f : Quot (fun u v : Bool => (u, v) ∈ J) → Bool :=
      Quot.lift id (fun _ _ h => h.elim)
    have hf : f (Quot.mk _ true) = f (Quot.mk _ false) := congrArg f hq
    exact Bool.noConfusion hf
  exact ⟨hJ, hnot_weak, fun h => hnot_add (h.mp hdij), fun h => hnot_con (h.mp hdij)⟩

end NegativeBoundaryTest

end MathlibExtTest.GraphTheory.DirectedCutDijoinComplete
