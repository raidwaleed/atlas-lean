/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of expander decompositions

Recursively split a poorly expanding induced subgraph. As an additive upper bound on its volume
use the number of original edge ends in the part, including both ends of a loop. If the two
children have masses $a,b$, the potential $x\lfloor\log_2 x\rfloor$ pays for the smaller mass.
The boundary sum counts each newly separated edge twice.
-/

public section

namespace EndpointMapMultigraph.FiniteMultigraph

open Finset

variable (G : FiniteMultigraph)

/-- The mass of a vertex set `S` of `G`: the number of edge ends of `G` in `S`, so that a loop at a
vertex of `S` counts twice. -/
private def mass (S : Finset G.Vertex) : ℕ :=
  ∑ v ∈ S, (#{e | G.end₁ e = v} + #{e | G.end₂ e = v})

/-- For a vertex set `A` of `G`, the inclusion of the vertices of `G.induce A` into those of `G`. -/
private def incl (A : Finset G.Vertex) : (G.induce A).Vertex ↪ G.Vertex :=
  Function.Embedding.subtype (· ∈ A)

/-- For vertex sets `A` of `G` and `S` of `G.induce A`, the image in `G` of the complement of `S`
is the complement in `A` of the image of `S`. -/
private theorem map_compl {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) :
    (univ \ S).map (incl G A) = A \ S.map (incl G A) := by
  rw [map_sdiff]
  exact congrArg (· \ _) attach_map_val

/-- For vertex sets `A` of `G` and `S` of `G.induce A`, the volume of `S` in `G.induce A` is at
most the mass in `G` of the image of `S`. -/
private theorem induced_volume_le {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) :
    (G.induce A).volume S ≤ mass G (S.map (incl G A)) := by
  rw [mass, sum_map, Nat.cast_sum]
  refine sum_le_sum fun a _ ↦ ?_
  let f (e : G.Edge) : ℝ := (if G.end₁ e = a.val then 1 else 0) + if G.end₂ e = a.val then 1 else 0
  have hf (e : G.Edge) : 0 ≤ f e := by positivity
  trans ∑ e, f e
  · rw [← Fintype.sum_subtype_add_sum_subtype (fun e ↦ G.end₁ e ∈ A ∧ G.end₂ e ∈ A) f]
    refine le_add_of_le_of_nonneg (sum_le_sum fun e _ ↦ ?_) (sum_nonneg fun e _ ↦ hf e)
    have hw : (G.induce A).loopOnceWeight e ≤ 1 := by unfold loopOnceWeight; split <;> norm_num
    have h₁ : (G.induce A).end₁ e = a ↔ G.end₁ e.val = a.val := Subtype.ext_iff
    have h₂ : (G.induce A).end₂ e = a ↔ G.end₂ e.val = a.val := Subtype.ext_iff
    simpa only [h₁, h₂, one_mul] using mul_le_mul_of_nonneg_right hw (hf e.val)
  · simp only [f, sum_add_distrib, sum_boole, Nat.cast_add]; rfl

/-- For vertex sets `A` of `G` and `S` of `G.induce A`, the cut sizes in `G` of the image of `S`
and of its complement in `A` sum to at most the cut size of `A` in `G` plus twice the cut size of
`S` in `G.induce A`. -/
private theorem cut_split {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) :
    G.cutSize (S.map (incl G A)) + G.cutSize (A \ S.map (incl G A)) ≤
      G.cutSize A + 2 * (G.induce A).cutSize S := by
  classical
  let B := S.map (incl G A)
  let T := (cut (G.induce A).end₁ (G.induce A).end₂ S).map (Function.Embedding.subtype _)
  have hT : #T = (G.induce A).cutSize S := card_map _
  have hB (a : (G.induce A).Vertex) : a.val ∈ B ↔ a ∈ S := mem_map' (incl G A)
  have hBA {v : G.Vertex} (h : v ∈ B) : v ∈ A := S.property_of_mem_map_subtype h
  have mem_T (e : G.Edge) (h : G.end₁ e ∈ A ∧ G.end₂ e ∈ A)
      (h' : (G.end₁ e ∈ B) ≠ (G.end₂ e ∈ B)) : e ∈ T := by
    refine mem_map_of_mem _ (a := (⟨e, h⟩ : (G.induce A).Edge)) ((mem_cut ..).mpr ?_)
    rwa [← hB, ← hB]
  have union : cut G.end₁ G.end₂ B ∪ cut G.end₁ G.end₂ (A \ B) ⊆ cut G.end₁ G.end₂ A ∪ T := by
    intro e; simp only [mem_union, mem_cut, mem_sdiff]; grind
  have inter : cut G.end₁ G.end₂ B ∩ cut G.end₁ G.end₂ (A \ B) ⊆ T := by
    intro e; simp only [mem_inter, mem_cut, mem_sdiff]; grind
  have := (card_le_card union).trans (card_union_le _ _)
  have := card_le_card inter
  have := card_union_add_card_inter (cut G.end₁ G.end₂ B) (cut G.end₁ G.end₂ (A \ B))
  unfold cutSize at *
  change #(cut _ _ B) + #(cut _ _ (A \ B)) ≤ _
  omega

private theorem sparse_cut {φ : ℝ} (hφ : φ ≤ 1) (h : G.conductance < φ) :
    ∃ S : Finset G.Vertex, G.IsAdmissibleCut S ∧ (G.cutSize S : ℝ) <
      φ * min (G.volume S) (G.volume (univ \ S)) := by
  classical
  dsimp only [conductance] at h
  split at h
  · obtain ⟨S, _, he⟩ := mem_image.mp (min'_mem _ ‹_›)
    have had := (mem_filter.mp S.prop).2
    exact ⟨S.val, had, (div_lt_iff₀ (lt_min had.1 had.2)).mp (he.trans_lt h)⟩
  · exact (hφ.not_gt h).elim

private def budget (x : ℕ) := x * Nat.log 2 x

private theorem budget_split (a b : ℕ) : budget a + budget b + min a b ≤ budget (a + b) := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [add_comm, min_comm] using this b a (by omega)
  rw [min_eq_left hab]
  obtain rfl | ha := eq_or_ne a 0
  · simp [budget]
  have grow : Nat.log 2 a + 1 ≤ Nat.log 2 (a + b) := by
    rw [← Nat.log_mul_base one_lt_two ha]; exact Nat.log_mono_right (by omega)
  have mono := Nat.log_mono_right (b := 2) (show b ≤ a + b by omega)
  unfold budget
  linarith only [Nat.mul_le_mul_left a grow, Nat.mul_le_mul_left b mono]

private theorem partition_piece {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 1) (A : Finset G.Vertex)
    (hA : A.Nonempty) : ∃ P : Finpartition A, (∀ X ∈ P.parts, φ ≤ (G.induce X).conductance) ∧
      (∑ X ∈ P.parts, (G.cutSize X : ℝ)) ≤ G.cutSize A + 2 * φ * (budget (mass G A) : ℝ) := by
  classical
  by_cases good : φ ≤ (G.induce A).conductance
  · refine ⟨Finpartition.indiscrete hA.ne_empty, by simpa using good, ?_⟩
    simp only [Finpartition.indiscrete_parts, sum_singleton, le_add_iff_nonneg_right]
    positivity
  obtain ⟨S, had, hcut⟩ := sparse_cut (G.induce A) hφ' (lt_of_not_ge good)
  let B := S.map (incl G A)
  have hS := induced_volume_le G S
  have hS' := induced_volume_le G (univ \ S)
  rw [map_compl] at hS'
  have hB : B.Nonempty := map_nonempty.mpr (nonempty_of_sum_ne_zero had.1.ne')
  have hC : (A \ B).Nonempty := by
    rw [← map_compl]; exact map_nonempty.mpr (nonempty_of_sum_ne_zero had.2.ne')
  have hd : Disjoint B (A \ B) := disjoint_sdiff_self_right
  have hu : B ∪ A \ B = A := union_sdiff_of_subset fun _ h ↦ S.property_of_mem_map_subtype h
  have sz := (card_union_of_disjoint hd).symm.trans (congrArg card hu)
  have hB' : #B < #A := by have := hC.card_pos; omega
  have hC' : #(A \ B) < #A := by have := hB.card_pos; omega
  obtain ⟨P, hp, hweight⟩ := partition_piece hφ hφ' B hB
  obtain ⟨Q, hq, hweight'⟩ := partition_piece hφ hφ' (A \ B) hC
  have dis : Disjoint P.parts Q.parts := disjoint_left.mpr fun x hx hy ↦
    P.ne_bot hx (disjoint_self.mp (hd.mono (P.le hx) (Q.le hy)))
  refine ⟨{
    parts := P.parts ∪ Q.parts
    supIndep := P.supIndep.union Q.supIndep (by simpa only [P.sup_parts, Q.sup_parts] using hd)
    sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts]; exact hu
    bot_notMem := fun h ↦ (mem_union.mp h).elim P.bot_notMem Q.bot_notMem },
    fun X hX ↦ (mem_union.mp hX).elim (hp X) (hq X), ?_⟩
  rw [sum_union dis]
  have pay := budget_split (mass G B) (mass G (A \ B))
  rw [show mass G B + mass G (A \ B) = mass G A by rw [mass, mass, ← sum_union hd, hu, mass]] at pay
  have allowance := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr pay) hφ.le
  have cutle := hcut.le.trans (mul_le_mul_of_nonneg_left (min_le_min hS hS') hφ.le)
  have split := Nat.cast_le (α := ℝ).mpr (cut_split G S)
  push_cast at allowance split
  linarith only [hweight, hweight', cutle, allowance, split]
termination_by A.card
decreasing_by exacts [hB', hC']

/-- **Existence of sparse expander decompositions.**
For every finite undirected multigraph with $m\ge 2$ labelled edges and every $0<\varphi<1$,
there is a partition of all vertices into nonempty parts whose ordinary induced subgraphs have
conductance at least $\varphi$. The sum of the part boundary sizes is at most
$8\varphi m\log_2 m$, counting each inter-part edge twice. Parallel edges count separately,
a self-loop contributes one to the degree, and conductance is one when no cut has positive
volume on both sides.

Source: T. Saranurak and D. Wang, *Expander Decomposition and Pruning: Faster, Stronger, and
Simpler*, [§1, Observation 1.1 and its proof, pp. 1–2](https://arxiv.org/pdf/1812.08958v2#page=2).
The observation is stated with $\log n$; its charging argument bounds crossing edges using
$\log m$. The explicit constant for the boundary sum is proved here. -/
theorem exists_expander_decomposition (hm : 2 ≤ Fintype.card G.Edge) {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ < 1) :
    ∃ P : Finpartition (univ : Finset G.Vertex),
      (∀ X ∈ P.parts, φ ≤ (G.induce X).conductance) ∧
      (∑ X ∈ P.parts, (G.cutSize X : ℝ)) ≤
        8 * φ * Fintype.card G.Edge * Real.logb 2 (Fintype.card G.Edge) := by
  classical
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G.Edge by omega)
  obtain ⟨P, good, cutle⟩ := partition_piece G hφ hφ'.le univ ⟨G.end₁ e, mem_univ _⟩
  refine ⟨P, good, cutle.trans ?_⟩
  have emptyCut : G.cutSize univ = 0 := by simp [cutSize, cut]
  have mass_univ : mass G univ = Fintype.card G.Edge * 2 := by
    simp [mass, sum_add_distrib, sum_card_fiberwise_eq_card_filter, mul_two]
  rw [emptyCut, Nat.cast_zero, zero_add, mass_univ, budget,
    Nat.log_mul_base one_lt_two (by omega)]
  have one : (1 : ℝ) ≤ Nat.log 2 (Fintype.card G.Edge) := by
    exact_mod_cast Nat.log_pos one_lt_two hm
  have logle := Real.natLog_le_logb (Fintype.card G.Edge) 2
  push_cast at logle ⊢
  nlinarith only [mul_le_mul_of_nonneg_left (show (Nat.log 2 (Fintype.card G.Edge) : ℝ) + 1 ≤
    2 * Real.logb 2 (Fintype.card G.Edge) by linarith only [logle, one])
    (show 0 ≤ 4 * φ * Fintype.card G.Edge by positivity)]

end EndpointMapMultigraph.FiniteMultigraph
