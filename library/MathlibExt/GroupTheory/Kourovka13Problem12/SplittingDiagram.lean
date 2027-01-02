/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.SplittingRecovery
public import MathlibExt.GroupTheory.Kourovka13Problem12.TreeSides
public import MathlibExt.GroupTheory.Kourovka13Problem12.VertexHyperbolic
import Mathlib.Data.Fintype.EquivFin

/-!
# A finite quotient diagram for the tree of a family of splittings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem

open SimpleGraph MulAction Subgroup CerednikDrinfeld.Mumford

universe u

variable {G : Type u} [Group G] (S : SplittingSystem G)

attribute [local instance] normalConj

private theorem representatives (G X : Type*) [Group G] [MulAction G X]
    [Finite (orbitRel.Quotient G X)] :
    ∃ (n : ℕ) (q : Fin n → X), (∀ x, ∃ (i : Fin n) (g : G), x = g • q i) ∧
      ∀ i j (g : G), g • q i = q j → i = j := by
  let Q := orbitRel.Quotient G X
  let _ := Fintype.ofFinite Q
  let e := (Fintype.equivFin Q).symm
  let π := Quotient.mk (orbitRel G X)
  refine ⟨_, fun i => (e i).out, ?_, ?_⟩
  · intro x
    obtain ⟨i, hi⟩ := e.surjective (π x)
    refine ⟨i, ?_⟩
    have h : π x = π (e i).out := by rw [← hi]; exact (Quotient.out_eq _).symm
    obtain ⟨g, hg⟩ : ∃ g : G, g • (e i).out = x := Quotient.exact h
    exact ⟨g, hg.symm⟩
  intro i j g h
  apply e.injective
  have hh : π (e j).out = π (e i).out := Quotient.sound (show (orbitRel G X) _ _ from ⟨g, h⟩)
  unfold π at hh
  rwa [Quotient.out_eq, Quotient.out_eq, eq_comm] at hh

private def swapEnd {n : ℕ} (d : Fin n × Bool) := (d.1, !d.2)

private theorem swapEnd_twice {n : ℕ} : Function.Involutive (swapEnd (n := n)) := by
  rintro ⟨i, _ | _⟩ <;> rfl

private theorem swapEnd_ne {n : ℕ} (d : Fin n × Bool) : swapEnd d ≠ d := by
  rcases d with ⟨i, _ | _⟩ <;> simp [swapEnd]

private theorem edge_representatives :
    ∃ (n : ℕ) (r : Fin n × Bool → S.Point),
      (∀ d, S.graph.Adj (r d) (r (swapEnd d))) ∧
      ∀ x y, S.graph.Adj x y → ∃! d, ∃ g : G, x = g • r d ∧ y = g • r (swapEnd d) := by
  obtain ⟨n, q, hq, hu⟩ := representatives G S.sides
  let r (d : Fin n × Bool) := if d.2 then S.tip (q d.1) else S.mid (q d.1)
  have uniq (d e : Fin n × Bool) (g : G) (h : g • r d = r e)
      (h' : g • r (swapEnd d) = r (swapEnd e)) : d = e := by
    rcases d with ⟨i, _ | _⟩ <;> rcases e with ⟨j, _ | _⟩ <;>
      simp only [r, swapEnd, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        smul_mid, smul_tip] at h h'
    · rw [hu i j g (S.side_unique h' h)]
    · exact (S.tip_ne_mid _ _ h.symm).elim
    · exact (S.tip_ne_mid _ _ h).elim
    · rw [hu i j g (S.side_unique h h')]
  refine ⟨n, r, ?_, ?_⟩
  · rintro ⟨i, _ | _⟩
    · exact (S.adjacent _).symm
    · exact S.adjacent _
  intro x y h
  have ex : ∃ d, ∃ g : G, x = g • r d ∧ y = g • r (swapEnd d) := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨i, g, rfl⟩ := hq a
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(i, true), g, (S.smul_tip _ _).symm, (S.smul_mid _ _).symm⟩
    · exact ⟨(i, false), g, (S.smul_mid _ _).symm, (S.smul_tip _ _).symm⟩
  obtain ⟨d, g, rfl, rfl⟩ := ex
  refine ⟨d, ⟨g, rfl, rfl⟩, ?_⟩
  rintro e ⟨k, h₁, h₂⟩
  exact uniq e d (g⁻¹ * k) (by rw [mul_smul, ← h₁, inv_smul_smul])
    (by rw [mul_smul, ← h₂, inv_smul_smul])

/- Some vertex has degree at least three. -/
def Branching : Prop := ∃ x, ∀ a b, ∃ y, S.graph.Adj x y ∧ y ≠ a ∧ y ≠ b

private theorem edge_group_finite (hp : S.Proper) {T : Diagram G} (R : T.Realization S.Point)
    (h : ∀ x y, R.d x y = 1 ↔ S.graph.Adj x y) (d : T.D) : Finite (T.edge d) := by
  let x := R.q (T.o d)
  let y := T.t d • R.q (T.o (T.rev d))
  let H := stabilizer G x ⊓ stabilizer G y
  have : Finite H := S.edge_finite hp x y ((h x y).mp (R.edge d))
  have mem (a : T.edge d) : a.val.val ∈ H := by
    constructor
    · unfold x; rw [R.stab]; exact a.val.property
    · have ha : MulAut.conj (T.t d)⁻¹ a.val.val ∈ T.V (T.o (T.rev d)) := a.property
      rw [← R.stab, mem_stabilizer_iff, MulAut.conj_apply, inv_inv, mul_smul, mul_smul,
        inv_smul_eq_iff] at ha
      exact ha
  exact Finite.of_injective (fun a : T.edge d => (⟨_, mem a⟩ : H)) fun a b he =>
    Subtype.ext (Subtype.ext (congrArg (fun z : H => z.val) he))

/- A discrete system with finite side stabilizers and recovered sides, with a branching
vertex, has a finite quotient diagram with finite edge groups and no self-reversing arcs. -/
private theorem exists_diagram (hd : S.Discrete) (hp : S.Proper) (hr : S.Recovers)
    (hb : S.Branching) :
    ∃ (T : Diagram G) (R : T.Realization S.Point), (∀ x y, R.d x y = 1 ↔ S.graph.Adj x y) ∧
      (∀ d, T.rev d ≠ d) ∧ ∀ d, Finite (T.edge d) := by
  obtain ⟨m, q, hq, huniq⟩ := representatives G S.Point
  obtain ⟨n, r, hstep, hc⟩ := S.edge_representatives
  choose o k hk using fun d => hq (r d)
  obtain ⟨x₀, hx₀⟩ := hb
  obtain ⟨i₀, -⟩ := hq x₀
  let T : Diagram G :=
    { I := Fin m
      D := Fin n × Bool
      base := i₀
      V i := stabilizer G (q i)
      o := o
      rev := swapEnd
      invol := swapEnd_twice
      t d := (k d)⁻¹ * k (swapEnd d)
      rev_t := by intro d; rw [swapEnd_twice d, mul_inv_rev, inv_inv] }
  have ht := S.isTree hd
  have move (d : T.D) : T.t d • q (T.o (T.rev d)) = (k d)⁻¹ • r (swapEnd d) := by
    rw [hk (swapEnd d), ← mul_smul]
  have start (d : T.D) : q (T.o d) = (k d)⁻¹ • r d := by rw [hk, inv_smul_smul]
  have orbit (x y : S.Point) (d : T.D) :
      (∃ g : G, x = g • q (T.o d) ∧ y = (g * T.t d) • q (T.o (T.rev d))) ↔
        ∃ g : G, x = g • r d ∧ y = g • r (swapEnd d) := by
    constructor
    · rintro ⟨g, rfl, rfl⟩
      exact ⟨g * (k d)⁻¹, by rw [start, mul_smul], by rw [mul_smul, move, mul_smul]⟩
    · rintro ⟨g, rfl, rfl⟩
      refine ⟨g * k d, ?_, ?_⟩
      · rw [start, mul_smul, smul_inv_smul]
      · rw [mul_smul, move, mul_smul, smul_inv_smul]
  let R : T.Realization S.Point :=
    { d := S.graph.dist
      zero _ _ := ht.connected.dist_eq_zero_iff
      symm _ _ := dist_comm
      triangle _ _ _ := ht.connected.dist_triangle
      four := TreeSides.four ht
      step x _ _ h := ht.dist_ne_of_adj x (dist_eq_one_iff_adj.mp h)
      parent x y h := by
        obtain ⟨z, hz, hl⟩ := TreeSides.parent ht x y h
        exact ⟨z, dist_eq_one_iff_adj.mpr hz, hl⟩
      noLeaves x a := by
        obtain ⟨y, hy, hne⟩ := S.noLeaves hd hp hr x a
        exact ⟨y, dist_eq_one_iff_adj.mpr hy, hne⟩
      branch := by
        refine ⟨x₀, fun a b => ?_⟩
        obtain ⟨y, hy, hne⟩ := hx₀ a b
        exact ⟨y, dist_eq_one_iff_adj.mpr hy, hne⟩
      inv := TreeSides.dist_smul
      q := q
      vertex := hq
      distinct := huniq
      stab _ := rfl
      edge d := by
        rw [start d, move d, TreeSides.dist_smul]
        exact dist_eq_one_iff_adj.mpr (hstep d)
      cover x y h := by
        obtain ⟨d, hd', hu⟩ := hc x y (dist_eq_one_iff_adj.mp h)
        exact ⟨d, (orbit x y d).mpr hd', fun e he => hu e ((orbit x y e).mp he)⟩ }
  have he (x y) : R.d x y = 1 ↔ S.graph.Adj x y := dist_eq_one_iff_adj
  exact ⟨T, R, he, swapEnd_ne, S.edge_group_finite hp R he⟩

/- For a discrete branching system with recovered sides and finite side stabilizers in
a hyperbolic group, finite presentation of each vertex stabilizer's outer group suffices
for finite presentation of the pointwise stabilizer of the family. -/
theorem fp_of_branching (hG : Group.IsHyperbolic G) (hd : S.Discrete) (hp : S.Proper)
    (hr : S.Recovers) (hb : S.Branching)
    (hf : ∀ x : S.Point, Group.IsFinitelyPresented (Outer (stabilizer G x))) :
    Group.IsFinitelyPresented (fixingSubgroup (Outer G) S.cells) := by
  obtain ⟨T, R, he, hn, hfin⟩ := S.exists_diagram hd hp hr hb
  apply S.fp_fixingSubgroup hd hr R he hn hfin
  · intro i
    rw [← R.stab]
    exact hyperbolic_vertex_stabilizer hG (S.isTree hd)
      (fun x y h => by have := S.edge_finite hp x y h; infer_instance) _
  · intro i; rw [← R.stab]; exact hf _

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal.SplittingSystem
