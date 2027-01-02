/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PlanarThreeSatDefs
public import CSLibExt.Computability.Complexity.Defs
import all CSLibExt.Complexity.NPComplete.PlanarThreeDimensionalMatchingNPComplete
import all CSLibExt.Complexity.NPComplete.PlanarThreeSatVariableCycleNPComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith

/-!
# PLANAR 3SAT is NP-complete

Hardness reuses the reduction from monotone 3SAT of
`CSLibExt.Complexity.NPComplete.PlanarThreeSatVariableCycleNPComplete`. When the input is a
well-formed monotone instance, its output is a satisfiable instance of PLANAR 3SAT exactly when it
is one of PLANAR 3SAT WITH VARIABLE CYCLE, because the grid layout of that module draws the
incidence graph together with the variable cycle for every satisfiable output. Every other input is
sent to a fixed unsatisfiable instance, one variable and the empty clause, instead of the instance
without variables, which PLANAR 3SAT accepts.

For membership, the declared number of variables is given in binary, so a certificate cannot list
all variables. It names, by positions in the list of literals, the variables that occur, and
the verifier recomputes the incidence graph on these variables and on the clauses. Planarity of this
graph is certified with the layout of
`CSLibExt.Complexity.NPComplete.PlanarThreeDimensionalMatchingNPComplete`: a horizontal order, ranks
and the oriented faces of a triangulation inside an auxiliary triangle. The statement
`layout_bridge` below is adapted from that module's statement of the same name, and the
polynomial-time checks reuse its combinators and those of the variable-cycle module. A variable
that occurs in no clause is an isolated vertex, and isolated vertices can be added to a
straight-line drawing on a horizontal line to the right of it (`planar_of_map`). A satisfying
assignment is given on the positions of the literals, as in the variable-cycle module.

## References

The problem and its attribution follow `PlanarThreeSatDefs`.

* M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
  NP-Completeness*, W. H. Freeman (1979), problem [LO1], comment (not read; unverified).
* D. Lichtenstein, "Planar formulae and their uses", SIAM Journal on Computing 11(2) (1982),
  329-343, doi:10.1137/0211025 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PlanarThreeSat

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Logic.LegacyPL

noncomputable section

/-! ### Isolated vertices in straight-line drawings -/

/-- A straight-line drawing as in `SimpleGraph.IsPlanar`, with an arbitrary map on an empty
vertex type. -/
private theorem exists_drawing {W : Type*} {H : SimpleGraph W} (h : H.IsPlanar) :
    ∃ f : W → ℝ × ℝ, Function.Injective f ∧ (∀ ⦃v w⦄, H.Adj v w → f v ≠ f w) ∧
      ∀ ⦃v w x y⦄, H.Adj v w → H.Adj x y → ({v, w} : Set W) ≠ {x, y} →
        SimpleGraph.Segment (f v) (f w) ∩ SimpleGraph.Segment (f x) (f y) ⊆
          ({f v, f w} : Set (ℝ × ℝ)) ∩ {f x, f y} := by
  rcases h with he | h
  · refine ⟨fun w => (he ⟨w⟩).elim, ?_, ?_, ?_⟩
    · intro a
      exact (he ⟨a⟩).elim
    · intro a
      exact (he ⟨a⟩).elim
    · intro a
      exact (he ⟨a⟩).elim
  · exact h

/-- A graph without edges on a finite vertex type is straight-line planar. -/
private theorem planar_of_forall_not_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (h : ∀ v w, ¬ G.Adj v w) : G.IsPlanar := by
  have : Fintype V := Fintype.ofFinite V
  refine Or.inr ⟨fun v => (((Fintype.equivFin V v : ℕ) : ℝ), 0), ?_, ?_, ?_⟩
  · intro v w hvw
    have h' := congrArg Prod.fst hvw
    simp only [Nat.cast_inj] at h'
    exact (Fintype.equivFin V).injective (Fin.ext h')
  · intro v w hvw
    exact (h v w hvw).elim
  · intro v w x y hvw
    exact (h v w hvw).elim

/-- **Drawings along maps that are injective on the vertices with an edge.** Let `g` send the
vertices of `G` to those of a straight-line planar graph `H`, edges to edges, and be injective on
the vertices of `G` that have an edge. Then `G` is straight-line planar: the vertices with an edge
are drawn at the points of their images, and the other vertices far to the right. -/
private theorem planar_of_map {V W : Type*} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.IsPlanar) (g : V → W) (hadj : ∀ ⦃v w⦄, G.Adj v w → H.Adj (g v) (g w))
    (hinj : ∀ v w, (∃ x, G.Adj v x) → (∃ y, G.Adj w y) → g v = g w → v = w) :
    G.IsPlanar := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨f, hf, hne, hcr⟩ := exists_drawing hH
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ v, (f (g v)).1 < R := by
    refine ⟨1 + ∑ v, |(f (g v)).1|, fun v => ?_⟩
    have h1 : |(f (g v)).1| ≤ ∑ u, |(f (g u)).1| :=
      Finset.single_le_sum (f := fun u => |(f (g u)).1|) (fun u _ => abs_nonneg _)
        (Finset.mem_univ v)
    have h2 := le_abs_self (f (g v)).1
    linarith
  obtain ⟨F, hF, hF'⟩ : ∃ F : V → ℝ × ℝ, (∀ v, (∃ x, G.Adj v x) → F v = f (g v)) ∧
      ∀ v, ¬ (∃ x, G.Adj v x) → F v = (R + (Fintype.equivFin V v : ℕ), 0) :=
    ⟨fun v => if ∃ x, G.Adj v x then f (g v) else (R + (Fintype.equivFin V v : ℕ), 0),
      fun _ h => ite_eq_left h, fun _ h => ite_eq_right h⟩
  have hT {v w : V} (h : G.Adj v w) : ∃ x, G.Adj v x := ⟨w, h⟩
  refine Or.inr ⟨F, ?_, ?_, ?_⟩
  · intro v w h
    by_cases hv : ∃ x, G.Adj v x <;> by_cases hw : ∃ y, G.Adj w y
    · rw [hF v hv, hF w hw] at h
      exact hinj v w hv hw (hf h)
    · exfalso
      rw [hF v hv, hF' w hw] at h
      have h' : (f (g v)).1 = R + ((Fintype.equivFin V w : ℕ) : ℝ) := congrArg Prod.fst h
      have := hR v
      have : (0 : ℝ) ≤ ((Fintype.equivFin V w : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · exfalso
      rw [hF' v hv, hF w hw] at h
      have h' : R + ((Fintype.equivFin V v : ℕ) : ℝ) = (f (g w)).1 := congrArg Prod.fst h
      have := hR w
      have : (0 : ℝ) ≤ ((Fintype.equivFin V v : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [hF' v hv, hF' w hw] at h
      have h' : R + ((Fintype.equivFin V v : ℕ) : ℝ) = R + ((Fintype.equivFin V w : ℕ) : ℝ) :=
        congrArg Prod.fst h
      simp only [add_right_inj, Nat.cast_inj] at h'
      exact (Fintype.equivFin V).injective (Fin.ext h')
  · intro v w h
    rw [hF _ (hT h), hF _ (hT h.symm)]
    exact hne (hadj h)
  · intro v w x y h₁ h₂ hne'
    rw [hF _ (hT h₁), hF _ (hT h₁.symm), hF _ (hT h₂), hF _ (hT h₂.symm)]
    apply hcr (hadj h₁) (hadj h₂)
    intro he
    apply hne'
    have key : ∀ {a b c d : V}, (∃ z, G.Adj a z) → (∃ z, G.Adj b z) → (∃ z, G.Adj c z) →
        (∃ z, G.Adj d z) → ({g a, g b} : Set W) = {g c, g d} →
          ∀ i, i = a ∨ i = b → i = c ∨ i = d := by
      intro a b c d ha hb hc hd hs i hi
      have hTi : ∃ z, G.Adj i z := by
        rcases hi with rfl | rfl
        · exact ha
        · exact hb
      have hm : g i ∈ ({g c, g d} : Set W) := by
        rw [← hs]
        rcases hi with rfl | rfl <;> simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      rcases hm with hm | hm
      · exact Or.inl (hinj i c hTi hc hm)
      · exact Or.inr (hinj i d hTi hd hm)
    ext i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨key (hT h₁) (hT h₁.symm) (hT h₂) (hT h₂.symm) he i,
      key (hT h₂) (hT h₂.symm) (hT h₁) (hT h₁.symm) he.symm i⟩

/-- Adjacency in the incidence graph: a variable and a clause containing a literal of it. -/
private theorem incidence_adj {I : PlanarThreeSatInstance} {a b : Fin I.1 ⊕ Fin I.2.length} :
    (IncidenceGraph I).Adj a b ↔
      (∃ (u : Fin I.1) (c : Fin I.2.length), a = .inl u ∧ b = .inr c ∧
        ∃ l ∈ I.2[c], l.1 = (u : ℕ)) ∨
      (∃ (u : Fin I.1) (c : Fin I.2.length), b = .inl u ∧ a = .inr c ∧
        ∃ l ∈ I.2[c], l.1 = (u : ℕ)) := by
  rw [IncidenceGraph, SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with ⟨u, c, rfl, rfl, -⟩ | ⟨u, c, rfl, rfl, -⟩ <;> simp

/-! ### The graph on the occurring variables and the clauses -/

private abbrev Triple := ℕ × ℕ × ℕ
private abbrev Layout := List ℕ × List ℕ × List Triple
private abbrev Cert := List Bool × List ℕ × Layout

/-- The variables of the literals of the formula, read clause by clause. -/
private def vars (I : PlanarThreeSatInstance) : List ℕ := I.2.flatten.map Prod.fst

/-- The variable of the literal at position `j` of `vars I`. -/
private def var (I : PlanarThreeSatInstance) (j : ℕ) : ℕ := (vars I).getD j 0

/-- Vertex `a` is the clause `a - |S|`, vertex `b < |S|` is the variable `var I S[b]`, and the
clause contains a literal of that variable. -/
private def rel (I : PlanarThreeSatInstance) (S : List ℕ) (a b : ℕ) : Prop :=
  ∃ t ∈ I.2.zipIdx, a = S.length + t.2 ∧ b < S.length ∧ ∃ l ∈ t.1, l.1 = var I (S.getD b 0)

private def linked (I : PlanarThreeSatInstance) (S : List ℕ) (a b : ℕ) : Prop :=
  a ≠ b ∧ (rel I S a b ∨ rel I S b a)

/-- The incidence graph on the variables named by `S` and on the clauses. -/
private def HS (I : PlanarThreeSatInstance) (S : List ℕ) :
    SimpleGraph (Fin (S.length + I.2.length)) where
  Adj a b := linked I S a.val b.val
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `S` names every variable that occurs, each exactly once. -/
private def coverOK (I : PlanarThreeSatInstance) (S : List ℕ) : Prop :=
  (∀ c ∈ I.2, ∀ l ∈ c, ∃ j ∈ S, var I j = l.1) ∧ (S.map fun j => var I j).Nodup

/-! ### From a drawing of `HS` to a drawing of the incidence graph -/

/-- Variables go to their positions in `S`, clauses after them. -/
private def index (I : PlanarThreeSatInstance) (S : List ℕ) (hk : 0 < S.length + I.2.length) :
    Fin I.1 ⊕ Fin I.2.length → Fin (S.length + I.2.length)
  | .inl u => ⟨(S.map fun j => var I j).idxOf u.val % (S.length + I.2.length), Nat.mod_lt _ hk⟩
  | .inr c => ⟨S.length + c.val, Nat.add_lt_add_left c.isLt _⟩

private theorem index_inl {I : PlanarThreeSatInstance} {S : List ℕ}
    (hk : 0 < S.length + I.2.length) {u : Fin I.1} (hu : (u : ℕ) ∈ S.map fun j => var I j) :
    (index I S hk (.inl u)).val < S.length ∧
      var I (S.getD (index I S hk (.inl u)).val 0) = u := by
  have h := List.idxOf_lt_length_of_mem hu
  have hl : (S.map fun j => var I j).length = S.length := by simp only [List.length_map]
  have hm : (S.map fun j => var I j).idxOf u.val % (S.length + I.2.length) =
      (S.map fun j => var I j).idxOf u.val := Nat.mod_eq_of_lt (by omega)
  have hv : (index I S hk (.inl u)).val = (S.map fun j => var I j).idxOf u.val := hm
  rw [hv]
  refine ⟨by omega, ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega)]
  have e := List.getElem_idxOf h
  rw [List.getElem_map] at e
  exact e

private theorem index_inr {I : PlanarThreeSatInstance} {S : List ℕ}
    (hk : 0 < S.length + I.2.length) (c : Fin I.2.length) :
    (index I S hk (.inr c)).val = S.length + c.val := rfl

private theorem mem_of_adj {I : PlanarThreeSatInstance} {S : List ℕ} (hc : coverOK I S)
    {u : Fin I.1} {x : Fin I.1 ⊕ Fin I.2.length} (h : (IncidenceGraph I).Adj (.inl u) x) :
    (u : ℕ) ∈ S.map fun j => var I j := by
  rcases incidence_adj.mp h with ⟨u', c, hu, -, l, hl, e⟩ | ⟨u', c, -, hc', -⟩
  · cases hu
    obtain ⟨j, hj, ej⟩ := hc.1 _ (List.getElem_mem c.isLt) l hl
    exact List.mem_map.mpr ⟨j, hj, ej.trans e⟩
  · cases hc'

private theorem adj_index {I : PlanarThreeSatInstance} {S : List ℕ} (hc : coverOK I S)
    (hk : 0 < S.length + I.2.length) {u : Fin I.1} {c : Fin I.2.length} {l : ℕ × Bool}
    (hl : l ∈ I.2[c]) (e : l.1 = u) :
    (HS I S).Adj (index I S hk (.inr c)) (index I S hk (.inl u)) := by
  have hu : (u : ℕ) ∈ S.map fun j => var I j := by
    obtain ⟨j, hj, ej⟩ := hc.1 _ (List.getElem_mem c.isLt) l hl
    exact List.mem_map.mpr ⟨j, hj, ej.trans e⟩
  obtain ⟨hlt, hv⟩ := index_inl hk hu
  change linked I S (index I S hk (.inr c)).val (index I S hk (.inl u)).val
  refine ⟨?_, Or.inl ⟨(I.2[c], c.val), ?_, index_inr hk c, hlt, l, hl, e.trans hv.symm⟩⟩
  · rw [index_inr]
    omega
  · exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem c.isLt)

/-- A straight-line drawing of `HS I S` gives one of the incidence graph. -/
private theorem incidence_planar {I : PlanarThreeSatInstance} {S : List ℕ} (hc : coverOK I S)
    (hp : (HS I S).IsPlanar) : (IncidenceGraph I).IsPlanar := by
  by_cases hk : 0 < S.length + I.2.length
  swap
  · apply planar_of_forall_not_adj
    intro a b h
    rcases incidence_adj.mp h with ⟨_, c, -, -, -⟩ | ⟨_, c, -, -, -⟩
    · have := c.isLt
      omega
    · have := c.isLt
      omega
  refine planar_of_map hp (index I S hk) ?_ ?_
  · intro a b h
    rcases incidence_adj.mp h with ⟨u, c, rfl, rfl, l, hl, e⟩ | ⟨u, c, rfl, rfl, l, hl, e⟩
    · exact (adj_index hc hk hl e).symm
    · exact adj_index hc hk hl e
  · intro a b ha hb h
    obtain ⟨x, ha⟩ := ha
    obtain ⟨y, hb⟩ := hb
    rcases a with u | c <;> rcases b with u' | c'
    · have h₁ := (index_inl hk (mem_of_adj hc ha)).2
      have h₂ := (index_inl hk (mem_of_adj hc hb)).2
      rw [h] at h₁
      exact congrArg Sum.inl (Fin.ext (h₁.symm.trans h₂))
    · have h₁ := (index_inl hk (mem_of_adj hc ha)).1
      have h₂ := congrArg Fin.val h
      rw [index_inr] at h₂
      exfalso
      omega
    · have h₁ := (index_inl hk (mem_of_adj hc hb)).1
      have h₂ := congrArg Fin.val h
      rw [index_inr] at h₂
      exfalso
      omega
    · have h₂ := congrArg Fin.val h
      rw [index_inr, index_inr] at h₂
      exact congrArg Sum.inr (Fin.ext (by omega))

/-! ### From a drawing of the incidence graph to a drawing of `HS` -/

private theorem getD_mem_of_lt {S : List ℕ} {a : ℕ} (h : a < S.length) : S.getD a 0 ∈ S := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

/-- Vertex `a < |S|` is the variable `var I S[a]`, vertex `|S| + c` the clause `c`. -/
private def embed (I : PlanarThreeSatInstance) (S : List ℕ) (hvar : ∀ j ∈ S, var I j < I.1)
    (a : Fin (S.length + I.2.length)) : Fin I.1 ⊕ Fin I.2.length :=
  if h : a.val < S.length then .inl ⟨var I (S.getD a 0), hvar _ (getD_mem_of_lt h)⟩
  else .inr ⟨a.val - S.length, by have := a.isLt; omega⟩

private theorem embed_adj_of_rel {I : PlanarThreeSatInstance} {S : List ℕ}
    (hvar : ∀ j ∈ S, var I j < I.1) {a b : Fin (S.length + I.2.length)}
    (h : rel I S a.val b.val) : (IncidenceGraph I).Adj (embed I S hvar a) (embed I S hvar b) := by
  obtain ⟨t, ht, ha, hb, l, hl, e⟩ := h
  have hti : I.2[t.2]? = some t.1 := List.mem_zipIdx_iff_getElem?.mp ht
  obtain ⟨hlt, htl⟩ := List.getElem?_eq_some_iff.mp hti
  have hna : ¬ a.val < S.length := by omega
  rw [incidence_adj]
  right
  refine ⟨⟨var I (S.getD b 0), hvar _ (getD_mem_of_lt hb)⟩, ⟨t.2, hlt⟩, ?_, ?_, l, ?_, e⟩
  · simp only [embed, dite_eq_left hb]
  · simp only [embed, dite_eq_right hna, Sum.inr.injEq, Fin.mk.injEq]
    omega
  · change l ∈ I.2[t.2]
    rw [htl]
    exact hl

private def embedHom (I : PlanarThreeSatInstance) (S : List ℕ)
    (hvar : ∀ j ∈ S, var I j < I.1) : HS I S →g IncidenceGraph I where
  toFun := embed I S hvar
  map_rel' := by
    intro a b h
    have h' : linked I S a.val b.val := h
    rcases h'.2 with h | h
    · exact embed_adj_of_rel hvar h
    · exact (embed_adj_of_rel hvar h).symm

private theorem embed_injective {I : PlanarThreeSatInstance} {S : List ℕ}
    (hvar : ∀ j ∈ S, var I j < I.1) (hnd : (S.map fun j => var I j).Nodup) :
    Function.Injective (embed I S hvar) := by
  intro a b h
  apply Fin.ext
  by_cases ha : a.val < S.length <;> by_cases hb : b.val < S.length
  · simp only [embed, dite_eq_left ha, dite_eq_left hb, Sum.inl.injEq, Fin.mk.injEq] at h
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at h
    have e : (S.map fun j => var I j)[a.val]'(by simpa using ha) =
        (S.map fun j => var I j)[b.val]'(by simpa using hb) := by
      simpa only [List.getElem_map] using h
    exact (List.Nodup.getElem_inj_iff hnd).mp e
  · simp [embed, dite_eq_left ha, dite_eq_right hb] at h
  · simp [embed, dite_eq_right ha, dite_eq_left hb] at h
  · simp only [embed, dite_eq_right ha, dite_eq_right hb, Sum.inr.injEq, Fin.mk.injEq] at h
    omega

/-- In a formula whose clauses are nonempty, with `S` naming exactly the variables that occur,
`HS` has no isolated vertex. -/
private theorem nonisolated {I : PlanarThreeSatInstance} {S : List ℕ} (hc : coverOK I S)
    (hocc : ∀ j ∈ S, ∃ c ∈ I.2, ∃ l ∈ c, l.1 = var I j) (hne : ∀ c ∈ I.2, ∃ l, l ∈ c)
    (a : Fin (S.length + I.2.length)) : ∃ b, (HS I S).Adj a b := by
  by_cases ha : a.val < S.length
  · obtain ⟨c, hcI, l, hl, e⟩ := hocc _ (getD_mem_of_lt ha)
    obtain ⟨ci, hci, hce⟩ := List.mem_iff_getElem.mp hcI
    refine ⟨⟨S.length + ci, by omega⟩, ?_⟩
    change linked I S a.val (S.length + ci)
    refine ⟨by omega, Or.inr ⟨(c, ci), ?_, rfl, ha, l, hl, e⟩⟩
    exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hci, hce⟩)
  · have hci : a.val - S.length < I.2.length := by have := a.isLt; omega
    obtain ⟨l, hl⟩ := hne _ (List.getElem_mem hci)
    obtain ⟨j, hj, ej⟩ := hc.1 _ (List.getElem_mem hci) l hl
    have hu : l.1 ∈ S.map fun j => var I j := List.mem_map.mpr ⟨j, hj, ej⟩
    have h := List.idxOf_lt_length_of_mem hu
    have hlen : (S.map fun j => var I j).length = S.length := by simp only [List.length_map]
    have hb : (S.map fun j => var I j).idxOf l.1 < S.length := by omega
    refine ⟨⟨(S.map fun j => var I j).idxOf l.1, by omega⟩, ?_⟩
    change linked I S a.val ((S.map fun j => var I j).idxOf l.1)
    refine ⟨by omega, Or.inl ⟨(I.2[a.val - S.length], a.val - S.length), ?_,
      (by change a.val = S.length + (a.val - S.length); omega), hb, l, hl, ?_⟩⟩
    · exact List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hci)
    · rw [List.getD_eq_getElem _ _ hb]
      have e := List.getElem_idxOf h
      rw [List.getElem_map] at e
      exact e.symm

/-! ### The variables that occur -/

private theorem var_idxOf {I : PlanarThreeSatInstance} {u : ℕ} (hu : u ∈ vars I) :
    var I ((vars I).idxOf u) = u := by
  rw [var, List.getD_eq_getElem?_getD, List.getElem?_idxOf hu, Option.getD_some]

/-- The positions of the first occurrences of the variables that occur. -/
private def supp (I : PlanarThreeSatInstance) : List ℕ := (vars I).dedup.map (vars I).idxOf

private theorem mem_supp {I : PlanarThreeSatInstance} {j : ℕ} (h : j ∈ supp I) :
    ∃ u ∈ vars I, j = (vars I).idxOf u := by
  unfold supp at h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
  exact ⟨u, List.mem_dedup.mp hu, rfl⟩

private theorem mem_vars {I : PlanarThreeSatInstance} {u : ℕ} (h : u ∈ vars I) :
    ∃ c ∈ I.2, ∃ l ∈ c, l.1 = u := by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
  obtain ⟨c, hc, hlc⟩ := List.mem_flatten.mp hl
  exact ⟨c, hc, l, hlc, rfl⟩

private theorem map_supp (I : PlanarThreeSatInstance) :
    (supp I).map (fun j => var I j) = (vars I).dedup := by
  rw [supp, List.map_map]
  conv_rhs => rw [← List.map_id (vars I).dedup]
  refine List.map_congr_left fun u hu => ?_
  exact var_idxOf (List.mem_dedup.mp hu)

private theorem cover_supp (I : PlanarThreeSatInstance) : coverOK I (supp I) := by
  refine ⟨fun c hc l hl => ?_, ?_⟩
  · have hu : l.1 ∈ vars I :=
      List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
    exact ⟨(vars I).idxOf l.1, List.mem_map.mpr ⟨l.1, List.mem_dedup.mpr hu, rfl⟩,
      var_idxOf hu⟩
  · rw [map_supp]
    exact List.nodup_dedup _

private theorem occurs_supp (I : PlanarThreeSatInstance) :
    ∀ j ∈ supp I, ∃ c ∈ I.2, ∃ l ∈ c, l.1 = var I j := by
  intro j hj
  obtain ⟨u, hu, rfl⟩ := mem_supp hj
  rw [var_idxOf hu]
  exact mem_vars hu

private theorem var_lt_supp {I : PlanarThreeSatInstance}
    (bd : ∀ c ∈ I.2, c.length ≤ 3 ∧ ∀ l ∈ c, l.1 < I.1) : ∀ j ∈ supp I, var I j < I.1 := by
  intro j hj
  obtain ⟨u, hu, rfl⟩ := mem_supp hj
  rw [var_idxOf hu]
  obtain ⟨c, hc, l, hl, rfl⟩ := mem_vars hu
  exact (bd c hc).2 l hl

private theorem supp_lt {I : PlanarThreeSatInstance} {j : ℕ} (h : j ∈ supp I) :
    j < (vars I).length := by
  obtain ⟨u, hu, rfl⟩ := mem_supp h
  exact List.idxOf_lt_length_of_mem hu

private theorem length_supp (I : PlanarThreeSatInstance) :
    (supp I).length ≤ (vars I).length := by
  rw [supp, List.length_map]
  exact (List.dedup_sublist _).length_le

/-! ### The layout certificate -/

/-- The layout of `PlanarThreeDimensionalMatchingNPComplete` for the graph `HS I S`. -/
private def layoutOK (I : PlanarThreeSatInstance) (S : List ℕ) (L : Layout) : Prop :=
  PlanarThreeDimensionalMatching.validFaces (S.length + I.2.length) L.1 L.2.1 L.2.2 ∧
    ∀ i ∈ List.range L.1.length, i < S.length + I.2.length →
      ∀ j ∈ List.range L.1.length, j < S.length + I.2.length →
        linked I S i j → (i, j) ∈ L.2.2.flatMap PlanarThreeDimensionalMatching.darts

/-- Adapted from `layout_bridge` in `PlanarThreeDimensionalMatchingNPComplete`, with `HS I S` in
place of the incidence graph of a matching instance. -/
private theorem layout_bridge (I : PlanarThreeSatInstance) (S X R : List ℕ)
    (fs : List (PlanarThreeDimensionalMatching.Face (Fin (S.length + I.2.length + 3))))
    (hlen : X.length = S.length + I.2.length + 3) :
    layoutOK I S (X, R, fs.map PlanarThreeDimensionalMatching.codes) ↔
      PlanarThreeDimensionalMatching.Record (HS I S)
        (fun v => X.getD v.val 0) (fun v => R.getD v.val 0) fs := by
  let x (i : ℕ) := X.getD i 0
  let x' (v : Fin (S.length + I.2.length + 3)) := (x v.val : ℝ)
  let b (t : Triple) := if x t.2.1 < x t.2.2 then t.2.1 else t.2.2
  let c (t : Triple) := if x t.2.1 < x t.2.2 then t.2.2 else t.2.1
  have hmid (t : PlanarThreeDimensionalMatching.Face (Fin (S.length + I.2.length + 3))) :
      b (PlanarThreeDimensionalMatching.codes t) =
        (PlanarThreeDimensionalMatching.mid x' t).val := by
    simp [PlanarThreeDimensionalMatching.mid, b, PlanarThreeDimensionalMatching.turnUp, x',
      PlanarThreeDimensionalMatching.codes, apply_ite Fin.val]
  have hlast (t : PlanarThreeDimensionalMatching.Face (Fin (S.length + I.2.length + 3))) :
      c (PlanarThreeDimensionalMatching.codes t) =
        (PlanarThreeDimensionalMatching.last x' t).val := by
    simp [PlanarThreeDimensionalMatching.last, c, PlanarThreeDimensionalMatching.turnUp, x',
      PlanarThreeDimensionalMatching.codes, apply_ite Fin.val]
  have canon (t : PlanarThreeDimensionalMatching.Face (Fin (S.length + I.2.length + 3))) :
      (x (PlanarThreeDimensionalMatching.codes t).1 <
          x (PlanarThreeDimensionalMatching.codes t).2.1 ∧
        x (PlanarThreeDimensionalMatching.codes t).1 <
          x (PlanarThreeDimensionalMatching.codes t).2.2 ∧
        x (PlanarThreeDimensionalMatching.codes t).2.1 ≠
          x (PlanarThreeDimensionalMatching.codes t).2.2) ↔
        PlanarThreeDimensionalMatching.canonical x' t := by
    simp [PlanarThreeDimensionalMatching.canonical, x', PlanarThreeDimensionalMatching.codes]
  have edge (i j : Fin (S.length + I.2.length)) :
      (i.val, j.val) ∈ (fs.map PlanarThreeDimensionalMatching.codes).flatMap
          PlanarThreeDimensionalMatching.darts ↔
        (PlanarThreeDimensionalMatching.old i, PlanarThreeDimensionalMatching.old j) ∈
          fs.flatMap PlanarThreeDimensionalMatching.darts := by
    rw [PlanarThreeDimensionalMatching.map_darts]
    exact List.mem_map_of_injective (f := PlanarThreeDimensionalMatching.ends)
      (a := (PlanarThreeDimensionalMatching.old i, PlanarThreeDimensionalMatching.old j))
      PlanarThreeDimensionalMatching.ends_inj
  have bound (i : Fin (S.length + I.2.length + 3)) : i.val ∈ List.range X.length :=
    List.mem_range.mpr (hlen.symm ▸ i.isLt)
  constructor
  · rintro ⟨⟨_, hinj, hl, hr, hf, hb, hs, hm, ht⟩, he⟩
    refine ⟨?_, Nat.cast_lt.mpr hl, Nat.cast_lt.mpr hr, ?_,
      (PlanarThreeDimensionalMatching.map_balanced _).mp hb,
      by simpa only [List.length_map] using hs, ?_, ?_, ?_⟩
    · intro i j h
      exact Fin.ext (hinj _ (bound i) _ (bound j) (Nat.cast_injective (R := ℝ) h))
    · intro f h
      exact (canon f).mp (hf _ (List.mem_map_of_mem h)).2.2.2
    · intro v hv hv'
      obtain ⟨t, hmem, h⟩ := hm _ (bound v) (fun h => hv (Fin.ext h)) (fun h => hv' (Fin.ext h))
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hmem
      exact ⟨f, hf', Fin.ext ((hmid f).symm.trans h)⟩
    · intro v h₁ h₂ h₃
      obtain ⟨t, hmem, h, hh⟩ := ht _ (bound v) (fun h => h₁ (Fin.ext h))
        (fun h => h₂ (Fin.ext h)) (fun h => h₃ (Fin.ext h))
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hmem
      refine ⟨f, hf', h.imp Fin.ext (fun e => Fin.ext ((hlast f).symm.trans e)), ?_⟩
      change R.getD (b (PlanarThreeDimensionalMatching.codes f)) 0 < R.getD v.val 0 at hh
      rw [hmid] at hh
      exact hh
    · intro i j h
      exact (edge i j).mp (he i.val (bound (PlanarThreeDimensionalMatching.old i)) i.isLt j.val
        (bound (PlanarThreeDimensionalMatching.old j)) j.isLt h)
  · intro h
    refine ⟨⟨hlen, ?_, Nat.cast_lt.mp h.lm, Nat.cast_lt.mp h.mr, ?_,
      (PlanarThreeDimensionalMatching.map_balanced _).mpr h.balanced,
      by rw [List.length_map]; exact h.size, ?_, ?_⟩, ?_⟩
    · intro i hi j hj hij
      rw [List.mem_range, hlen] at hi hj
      exact congrArg Fin.val (h.distinct (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (congrArg Nat.cast hij))
    · rintro t hmem
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
      exact ⟨f.1.isLt, f.2.1.isLt, f.2.2.isLt, (canon f).mpr (h.canon f hf)⟩
    · intro v hv h₁ h₂
      rw [List.mem_range, hlen] at hv
      obtain ⟨t, ht, he⟩ := h.centers ⟨v, hv⟩ (fun e => h₁ (congrArg Fin.val e))
        (fun e => h₂ (congrArg Fin.val e))
      exact ⟨_, List.mem_map_of_mem ht, (hmid t).trans (congrArg Fin.val he)⟩
    · intro v hv h₁ h₂ h₃
      rw [List.mem_range, hlen] at hv
      obtain ⟨t, ht, he, hr⟩ := h.reach ⟨v, hv⟩ (fun e => h₁ (congrArg Fin.val e))
        (fun e => h₂ (congrArg Fin.val e)) (fun e => h₃ (congrArg Fin.val e))
      refine ⟨_, List.mem_map_of_mem ht, he.imp (congrArg Fin.val)
        (fun e => (hlast t).trans (congrArg Fin.val e)), ?_⟩
      change R.getD (b (PlanarThreeDimensionalMatching.codes t)) 0 < R.getD v 0
      rw [hmid]
      exact hr
    · intro i _ hi j _ hj e
      exact (edge ⟨i, hi⟩ ⟨j, hj⟩).mpr (h.edges _ _ e)

/-! ### Polynomial-time checks -/

attribute [local fun_prop] PlanarThreeDimensionalMatching.rawNodup PolyRaw.le

-- Write a test with connectives and bounded quantifiers as a Boolean program for `fun_prop`.
local macro "raw_test" : tactic => `(tactic| (
  simp only [List.decide_forall_mem, List.decide_exists_mem, Bool.decide_and, Bool.decide_or,
    decide_not, PlanarThreeDimensionalMatching.decide_imp, ne_eq]
  fun_prop))

-- List quantifiers extend their context by pairing it with the current element.
local macro "bool_check" : tactic => `(tactic|
  with_reducible repeat' first
    | exact PolyRaw.id
    | apply PolyRaw.const
    | apply PlanarThreeSatVariableCycle.rawFst
    | apply PlanarThreeSatVariableCycle.rawSnd
    | apply PlanarThreeSatVariableCycle.rawLen
    | apply PlanarThreeSatVariableCycle.rawZip
    | apply PlanarThreeSatVariableCycle.rawFlat
    | apply PlanarThreeSatVariableCycle.rawRange
    | apply PlanarThreeSatVariableCycle.rawLt
    | apply PlanarThreeSatVariableCycle.rawLe
    | apply PlanarThreeSatVariableCycle.rawEq
    | apply PlanarThreeSatVariableCycle.rawNot
    | apply PolyRaw.boolOp Bool.and
    | apply PolyRaw.boolOp Bool.or
    | apply PolyRaw.boolOp (fun x y : Bool => x == y)
    | apply PolyRaw.ite
    | apply PlanarThreeSatVariableCycle.rawAll
    | apply PlanarThreeSatVariableCycle.rawAny
    | apply PolyRaw.listMap
    | apply PolyRaw.listFlatMap
    | apply PolyRaw.pair
    | apply PolyRaw.natAdd
    | apply PolyRaw.natSub
    | apply PolyRaw.natMul
    | apply PolyRaw.append
    | apply PolyRaw.cons)

open Classical in
private theorem rawLayout : PolyRaw
    fun a : (PlanarThreeSatInstance × List ℕ) × Layout => decide (layoutOK a.1.1 a.1.2 a.2) := by
  unfold layoutOK linked rel var vars PlanarThreeDimensionalMatching.validFaces
    PlanarThreeDimensionalMatching.balanced PlanarThreeDimensionalMatching.ledger
    PlanarThreeDimensionalMatching.darts Prod.swap
  raw_test

open Classical in
private theorem rawCover : PolyRaw
    fun a : PlanarThreeSatInstance × List ℕ => decide (coverOK a.1 a.2) := by
  unfold coverOK var vars
  raw_test

/-- Clause sizes and variable bounds, and the assignment read off the literal positions. -/
private def satB (z : PlanarThreeSatInstance × List Bool) : Bool :=
  (z.1.2.all fun c => decide (c.length ≤ 3) && c.all fun l => decide (l.1 < z.1.1)) &&
    z.1.2.all fun c => c.any fun l => PlanarThreeSatVariableCycle.valuation z.1.2 z.2 l.1 == l.2

set_option maxHeartbeats 1500000 in
-- The nested scans produce a large composition of raw polynomial-time maps.
private theorem rawSat : PolyRaw satB := by
  unfold satB PlanarThreeSatVariableCycle.valuation PlanarThreeSatVariableCycle.bit
  bool_check

private theorem satB_iff (n : ℕ) (φ : CNF) (w : List Bool) : satB ((n, φ), w) = true ↔
    PlanarThreeSatVariableCycle.Bounds n φ ∧
      CNF.Satisfies (PlanarThreeSatVariableCycle.valuation φ w) φ := by
  simp only [satB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    PlanarThreeSatVariableCycle.Bounds, CNF.satisfies_def, CNFClause.satisfies_def, beq_iff_eq]

private def accepts (I : PlanarThreeSatInstance) (c : Cert) : Prop :=
  satB (I, c.1) = true ∧ coverOK I c.2.1 ∧ layoutOK I c.2.1 c.2.2

open Classical in
private theorem checksAccepts : ∃ b : PlanarThreeSatInstance × Cert → Bool,
    PolyRaw b ∧ ∀ p, b p = true ↔ accepts p.1 p.2 := by
  have hw : PolyRaw fun p : PlanarThreeSatInstance × Cert => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have hS : PolyRaw fun p : PlanarThreeSatInstance × Cert => p.2.2.1 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.fst)
  have hL : PolyRaw fun p : PlanarThreeSatInstance × Cert => p.2.2.2 :=
    PolyRaw.snd.comp (PolyRaw.snd.comp PolyRaw.snd)
  refine ⟨_, PolyRaw.boolOp Bool.and ((PolyRaw.fst.pair hw).comp rawSat)
    (PolyRaw.boolOp Bool.and ((PolyRaw.fst.pair hS).comp rawCover)
      (((PolyRaw.fst.pair hS).pair hL).comp rawLayout)), fun p => ?_⟩
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq]

/-! ### Soundness and completeness of the certificate -/

private theorem accepts_sound (I : PlanarThreeSatInstance) (c : Cert) (h : accepts I c) :
    WellFormed I ∧ PlanarThreeSatFeasible I := by
  obtain ⟨n, φ⟩ := I
  obtain ⟨w, S, X, R, fs⟩ := c
  obtain ⟨hs, hc, hl⟩ := h
  obtain ⟨bd, sat⟩ := (satB_iff n φ w).mp hs
  refine ⟨⟨bd, ?_⟩, (PlanarThreeSatVariableCycle.feasible_iff bd).mpr ⟨_, sat⟩⟩
  obtain ⟨ts, rfl⟩ := PlanarThreeDimensionalMatching.lift_faces
    (m := S.length + φ.length + 3) fs (fun t ht =>
      let a := hl.1.2.2.2.2.1 t ht
      ⟨a.1, a.2.1, a.2.2.1⟩)
  exact incidence_planar hc ((layout_bridge (n, φ) S X R ts hl.1.1).mp hl).planar

private noncomputable def witnessBound : Polynomial ℕ :=
  let B := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  Polynomial.C 10 * (Polynomial.C 2 * B * (Polynomial.C 10 * B + Polynomial.C 5) + 1)

private theorem cert_length {k : ℕ} {w : List Bool} {S X R : List ℕ} {fs : List Triple}
    (hw : w.length ≤ 2 * k + 3)
    (hs : S.length ≤ 2 * k + 3) (hd : ∀ a ∈ S, a ≤ 2 * k + 3)
    (hx : X.length ≤ 2 * k + 3) (hc : ∀ a ∈ X, a ≤ 2 * k + 3)
    (hr : R.length ≤ 2 * k + 3) (he : ∀ a ∈ R, a ≤ 2 * k + 3)
    (hf : fs.length ≤ 2 * (2 * k + 3))
    (ht : ∀ t ∈ fs, t.1 ≤ 2 * k + 3 ∧ t.2.1 ≤ 2 * k + 3 ∧ t.2.2 ≤ 2 * k + 3) :
    (bitEncode (w, S, X, R, fs)).length ≤ witnessBound.eval k := by
  let B := 2 * k + 3
  let K := 2 * B * (10 * B + 5)
  have nat (a : ℕ) (ha : a ≤ B) : (bitEncode a).length ≤ B := by
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact ha.trans_lt Nat.lt_two_pow_self
  have ns (L : List ℕ) (hl : L.length ≤ B) (hu : ∀ a ∈ L, a ≤ B) :
      (bitEncode L).length ≤ K :=
    (MinimumEquivalentDigraph.length_encode_list_le L B (fun a h => nat a (hu a h))).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have bs : (bitEncode w).length ≤ K :=
    (MinimumEquivalentDigraph.length_encode_list_le w 1 (fun _ _ => le_rfl)).trans
      (Nat.mul_le_mul (by omega) (by omega))
  have ts (L : List Triple) (hl : L.length ≤ 2 * B)
      (hu : ∀ t ∈ L, t.1 ≤ B ∧ t.2.1 ≤ B ∧ t.2.2 ≤ B) : (bitEncode L).length ≤ K := by
    apply le_trans (MinimumEquivalentDigraph.length_encode_list_le L (5 * B + 2) ?_)
    · exact Nat.mul_le_mul hl (by omega)
    · rintro ⟨a, b, c⟩ ht
      obtain ⟨ha, hb', hc'⟩ := hu _ ht
      have := nat a ha
      have := nat b hb'
      have := nat c hc'
      simp only [PolyRaw.encode_pair, List.length_append, length_delimit]
      omega
  have hS := ns S hs hd
  have hX := ns X hx hc
  have hR := ns R hr he
  have hF := ts fs hf ht
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, witnessBound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one]
  change _ ≤ 10 * (K + 1)
  omega

private theorem accepts_complete (x : List Bool) (I : PlanarThreeSatInstance)
    (hx : bitDecode x = some I) (h : WellFormed I ∧ PlanarThreeSatFeasible I) :
    ∃ c, accepts I c ∧ (bitEncode c).length ≤ witnessBound.eval x.length := by
  obtain ⟨n, φ⟩ := I
  obtain ⟨⟨bd, hp⟩, sat⟩ := h
  obtain ⟨v, hv⟩ := (PlanarThreeSatVariableCycle.feasible_iff bd).mp sat
  let S := supp (n, φ)
  let N := S.length + φ.length
  have hcov : coverOK (n, φ) S := cover_supp _
  have hvar : ∀ j ∈ S, var (n, φ) j < n := var_lt_supp bd
  have hHp : (HS (n, φ) S).IsPlanar :=
    FiveColor.planar_of_injective_hom hp (embedHom (n, φ) S hvar) (embed_injective hvar hcov.2)
  have hne : ∀ c ∈ φ, ∃ l, l ∈ c := by
    intro c hc
    obtain ⟨l, hl, -⟩ := hv c hc
    exact ⟨l, hl⟩
  obtain ⟨X, R, fs, hX, hR, hr⟩ := (PlanarThreeDimensionalMatching.planar_iff_record _
    (nonisolated hcov (occurs_supp (n, φ)) hne)).mp hHp
  -- size bounds from the decoded input
  obtain ⟨p, r, hxe, _, hr'⟩ := decoded_pair_parts hx
  have lr : r.length ≤ x.length := by
    rw [hxe]
    simp only [List.length_append, length_delimit]
    omega
  have lf : φ.flatten.length ≤ r.length := by
    rw [List.length_flatten]
    exact sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hr'
  have lc : φ.length ≤ r.length := decoded_list_length_le hr'
  have lv : (vars (n, φ)).length = φ.flatten.length := by simp only [vars, List.length_map]
  have ls : S.length ≤ φ.flatten.length := by
    rw [← lv]
    exact length_supp (n, φ)
  have hsize : N + 3 ≤ 2 * x.length + 3 := by
    change S.length + φ.length + 3 ≤ _
    omega
  let wt := φ.flatten.map fun l => v l.1
  refine ⟨(wt, S, List.ofFn X, List.ofFn R, fs.map PlanarThreeDimensionalMatching.codes),
    ⟨?_, hcov, ?_⟩, ?_⟩
  · refine (satB_iff n φ wt).mpr ⟨bd, ?_⟩
    intro c hc
    obtain ⟨l, hl, e⟩ := hv c hc
    exact ⟨l, hl, (PlanarThreeSatVariableCycle.val_map φ v
      (List.mem_flatten.mpr ⟨c, hc, hl⟩)).trans e⟩
  · apply (layout_bridge (n, φ) S _ _ fs (by simp)).mpr
    have eq (f : Fin (N + 3) → ℕ) (i : Fin (N + 3)) : (List.ofFn f).getD i.val 0 = f i := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
        Option.getD_some, List.getElem_ofFn]
    simpa only [eq] using hr
  · have bound (g : Fin (N + 3) → ℕ) (hg : ∀ v, g v ≤ N + 3) :
        ∀ a ∈ List.ofFn g, a ≤ 2 * x.length + 3 := by
      intro a ha
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
      exact (hg v).trans hsize
    refine cert_length ?_ (by omega) ?_ (by rw [List.length_ofFn]; exact hsize) (bound X hX)
      (by rw [List.length_ofFn]; exact hsize) (bound R hR) ?_ ?_
    · simp only [wt, List.length_map]
      omega
    · intro a ha
      have := supp_lt ha
      omega
    · rw [List.length_map]
      have hh : fs.length + 5 ≤ 2 * (N + 3) := hr.size
      omega
    · intro t ht
      obtain ⟨f, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨f.1.isLt.le.trans hsize, f.2.1.isLt.le.trans hsize, f.2.2.isLt.le.trans hsize⟩

private theorem membership : planarThreeSatDec ∈ NP := by
  obtain ⟨b, hb, he⟩ := checksAccepts
  have hcC : PolyCanonical Cert :=
    polyCanonical_prod (polyCanonical_list polyCanonical_bool)
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
        (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
          (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
            (polyCanonical_list (polyCanonical_prod polyCanonical_nat
              (polyCanonical_prod polyCanonical_nat polyCanonical_nat))))))
  have hC : PolyDecodable Cert :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
          (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
            (polyDecodable_list (polyDecodable_prod polyDecodable_nat
              (polyDecodable_prod polyDecodable_nat polyDecodable_nat))))))
  have hc : PolyCanonical (PlanarThreeSatInstance × Cert) :=
    polyCanonical_prod PlanarThreeSatVariableCycle.canon hcC
  have hI : PolyDecodable PlanarThreeSatInstance := PlanarThreeSatVariableCycle.decodes
  let R (x w : List Bool) :=
    (bitDecode (α := PlanarThreeSatInstance × Cert) (delimit x ++ w)).elim false b
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun I => WellFormed I ∧ PlanarThreeSatFeasible I)
    (check := fun I c => b (I, c)) (R := R) ?_ ?_ hI hC ?_ witnessBound ?_ ?_
  · intro x
    simp only [planarThreeSatDec]
    cases hx : bitDecode (α := PlanarThreeSatInstance) x <;> simp
  · intro x w I c hx hw
    unfold R
    rw [Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq, undelimit_delimit]
    simp [hx, hw]
  · intro X W hX hW
    exact (polyPack hX hW).comp (PolyRaw.decodeElim hc (polyDecodable_prod hI hC) hb false)
  · exact fun I c h => accepts_sound I c ((he _).mp h)
  · intro x I hx h
    obtain ⟨c, h₁, h₂⟩ := accepts_complete x I hx h
    exact ⟨c, (he _).mpr h₁, h₂⟩

/-! ### Hardness -/

/-- One variable and the empty clause: a well-formed instance that no assignment satisfies. -/
private def reject : PlanarThreeSatInstance := (1, [[]])

private theorem not_feasible_reject : ¬ PlanarThreeSatFeasible reject := by
  rintro ⟨_, _, h⟩
  exact (CNFClause.satisfies_nil _).mp (h [] (List.mem_singleton_self _))

/-- The reduction of the variable-cycle module on well-formed monotone instances, `reject`
otherwise. -/
private def emit (z : PlanarThreeSatInstance) : PlanarThreeSatInstance :=
  if PlanarThreeSatVariableCycle.monotoneB z then PlanarThreeSatVariableCycle.emit z else reject

private theorem rawMonotone : PolyRaw PlanarThreeSatVariableCycle.monotoneB := by
  unfold PlanarThreeSatVariableCycle.monotoneB
  bool_check

private theorem rawEmit : PolyRaw emit :=
  PolyRaw.ite rawMonotone PlanarThreeSatVariableCycle.rawEmit (PolyRaw.const reject)

/-- On the output of the grid reduction, satisfiable planar instances are satisfiable instances
with a variable cycle. -/
private theorem result_iff {n : ℕ} {φ : CNF} (wf : MonotoneThreeSat.WellFormed (n, φ)) :
    WellFormed (PlanarThreeSatVariableCycle.result φ) ∧
        PlanarThreeSatFeasible (PlanarThreeSatVariableCycle.result φ) ↔
      MonotoneThreeSat.MonotoneThreeSatFeasible (n, φ) := by
  rw [← PlanarThreeSatVariableCycle.result_iff wf]
  constructor
  · rintro ⟨-, sat⟩
    have hn : 3 ≤ (PlanarThreeSatVariableCycle.result φ).1 := by
      simp [PlanarThreeSatVariableCycle.result, PlanarThreeSatVariableCycle.capacity]
    exact ⟨PlanarThreeSatVariableCycle.planar_of_pages (PlanarThreeSatVariableCycle.grid_bounds φ)
      hn (PlanarThreeSatVariableCycle.grid_pages φ) sat, sat⟩
  · rintro ⟨wf', sat⟩
    exact ⟨wf'.1, sat⟩

private theorem hardness : Cslib.Complexity.PolyManyOneRed
    MonotoneThreeSat.monotoneThreeSatDec planarThreeSatDec := by
  refine ⟨fun x => bitEncode ((bitDecode (α := PlanarThreeSatInstance) x).elim reject emit),
    (PolyRaw.decodeElim PlanarThreeSatVariableCycle.canon PlanarThreeSatVariableCycle.decodes
      rawEmit reject).comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, ?_⟩
  intro x
  unfold MonotoneThreeSat.monotoneThreeSatDec planarThreeSatDec
  rw [bitDecode_bitEncode]
  cases hx : bitDecode (α := PlanarThreeSatInstance) x with
  | none => simp [not_feasible_reject]
  | some z =>
    obtain ⟨n, φ⟩ := z
    by_cases h : MonotoneThreeSat.WellFormed (n, φ)
    · have yes : PlanarThreeSatVariableCycle.monotoneB (n, φ) = true :=
        (PlanarThreeSatVariableCycle.monotoneB_eq (n, φ)).mpr h
      have out : emit (n, φ) = PlanarThreeSatVariableCycle.result φ := by
        simp [emit, PlanarThreeSatVariableCycle.emit, yes]
      simp only [Option.elim_some]
      apply decide_eq_decide.mpr
      rw [out]
      exact (and_iff_right h).trans (result_iff h).symm
    · have no : PlanarThreeSatVariableCycle.monotoneB (n, φ) ≠ true :=
        mt (PlanarThreeSatVariableCycle.monotoneB_eq _).mp h
      simp [emit, no, h, not_feasible_reject]

/-- **PLANAR 3SAT is NP-complete.** Source: Garey and Johnson (1979), [LO1], comment;
Lichtenstein (1982). -/
public theorem planarThreeSat_npComplete :
    planarThreeSatDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L planarThreeSatDec :=
  ⟨membership, fun L h => (MonotoneThreeSat.monotoneThreeSat_npComplete.2 L h).trans hardness⟩

end

end MetaMathlibExt.Complexity.NPComplete.PlanarThreeSat
