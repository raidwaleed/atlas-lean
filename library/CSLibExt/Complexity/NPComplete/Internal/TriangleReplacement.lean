/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChromaticNumberLineGraphsHardness
public import CSLibExt.Complexity.NPComplete.EdgeColoring
public import MathlibExt.Combinatorics.SimpleGraph.PerfectGraph
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.SimpleGraph.EdgeColoring

/-!
# Replacing the vertices of a cubic graph by triangles

Internal helpers shared by reductions from CHROMATIC INDEX of cubic graphs to restrictions of EDGE
COLORING. For a cubic graph given by an edge list, `expand` is the EDGE COLORING instance with the
bound three whose graph is the cubic graph with a triangle in place of every vertex, written as the
line graph of the cubic graph with every edge subdivided:

* `polyRaw_expand`: it is computable in polynomial time;
* `expand_wellFormed`: its edge list is simple;
* `expand_feasible_iff`: it is feasible exactly when the edges of the cubic graph can be colored
  with three colors;
* `expand_isPerfect`: its graph is perfect.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Internal.TriangleReplacement

open EdgeColoring (EdgeColoringInstance EdgeColoringFeasible)
open ChromaticNumberLineGraphs (linePairs linePairs_adj linePairs_feasible_iff linePairs_wellFormed
  polyRaw_linePairs)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding (PolyRaw)
open MathlibExt.Combinatorics.SimpleGraph.EdgeColoringWanted (multigraph_bounded_color)
open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted (IsPerfect)

/-! ### Edge colorings of an edge list -/

-- A simple edge list has an edge coloring with `K` colors exactly when the line graph of its graph
-- has a vertex coloring with `K` colors.
private theorem feasible_iff {n K : ℕ} {es : List (ℕ × ℕ)}
    (h : EdgeColoring.WellFormed (n, es, K)) :
    EdgeColoringFeasible (n, es, K) ↔ (edgeGraph n es).lineGraph.Colorable K := by
  rw [← linePairs_feasible_iff h]
  change _ ↔ (edgeGraph es.length (linePairs es)).Colorable K
  constructor
  · rintro ⟨c, hl, hb, hc⟩
    dsimp only at hl hb hc
    refine ⟨.mk (fun i => ⟨c[i]'(by omega), hb _ (List.getElem_mem _)⟩) fun {i j} hij he => ?_⟩
    obtain ⟨hne, hs⟩ := (linePairs_adj es i j).mp hij
    refine hc i i.isLt j j.isLt (Fin.val_ne_of_ne hne) ?_ ?_
    · simpa using hs
    · simpa [hl] using he
  · rintro ⟨C⟩
    refine ⟨List.ofFn fun i => (C i).val, by simp, by simp [List.mem_ofFn],
      fun a ha b hb hne hs => ?_⟩
    dsimp only at ha hb hs
    have := C.valid ((linePairs_adj es ⟨a, ha⟩ ⟨b, hb⟩).mpr
      ⟨fun h => hne (congrArg Fin.val h), by simpa [ha, hb] using hs⟩)
    simpa [ha, hb, Fin.ext_iff] using this

/-! ### Line graphs of bipartite multigraphs -/

-- The graph whose vertices are the edges `e` of a finite bipartite multigraph, with ends `l e` and
-- `r e`, and which joins the edges with a common end, is perfect.
private theorem isPerfect_of_adj_iff {V A B : Type} [Fintype V] {G : SimpleGraph V} {l : V → A}
    {r : V → B} (h : ∀ u v, G.Adj u v ↔ u ≠ v ∧ (l u = l v ∨ r u = r v)) : IsPerfect G := by
  classical
  intro s
  refine le_antisymm ?_ SimpleGraph.cliqueNum_le_chromaticNumber
  -- The edges at one end form a clique.
  have hd {D : Type} (f : V → D) (hf : ∀ u v, f u = f v → l u = l v ∨ r u = r v)
      (d : Set.range fun v : s => f v) : (Finset.univ.filter fun v =>
        Set.rangeFactorization (fun v : s => f v) v = d).card ≤ (G.induce s).cliqueNum :=
    SimpleGraph.IsClique.card_le_cliqueNum fun u hu v hv hne =>
      (h u v).mpr ⟨Subtype.coe_ne_coe.mpr hne, hf u v (congrArg Subtype.val
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm))⟩
  obtain ⟨C, hl, hr⟩ := multigraph_bounded_color _ _ _ s _ _ (hd l fun _ _ => .inl)
    (hd r fun _ _ => .inr)
  refine SimpleGraph.Colorable.chromaticNumber_le ⟨.mk C fun {u v} huv hc => ?_⟩
  obtain ⟨hne, h' | h'⟩ := (h u v).mp huv
  · exact hne (congrArg Subtype.val (hl u v (Subtype.ext h') hc))
  · exact hne (congrArg Subtype.val (hr u v (Subtype.ext h') hc))

/-! ### Replacing the vertices of a cubic graph by triangles -/

variable {n : ℕ} {es : List (ℕ × ℕ)}

-- The vertex at the end `p` of an entry of `es`: at its first end if `p.2` is `false`, and at its
-- second end if `p.2` is `true`.
private def tip (es : List (ℕ × ℕ)) (p : Fin es.length × Bool) : ℕ :=
  if p.2 then es[p.1].2 else es[p.1].1

private theorem tip_lt (hw : CubicChromaticIndex.WellFormed (n, es)) (p : Fin es.length × Bool) :
    tip es p < n := by
  have := hw.1.2 _ (List.getElem_mem p.1.isLt)
  unfold tip
  split
  · exact this.2.1
  · exact this.1

-- The graph on the ends of the entries of `es` that joins the two ends of an entry and any two ends
-- at the same vertex. A cubic graph becomes the graph with a triangle in place of every vertex.
private def truncation (es : List (ℕ × ℕ)) : SimpleGraph (Fin es.length × Bool) where
  Adj p q := p ≠ q ∧ (tip es p = tip es q ∨ p.1 = q.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

-- In a cubic graph, some end other than `p` and `q` is at the vertex of `p`.
private theorem exists_third (hw : CubicChromaticIndex.WellFormed (n, es))
    (p q : Fin es.length × Bool) : ∃ t, tip es t = tip es p ∧ t ≠ p ∧ t ≠ q := by
  classical
  obtain ⟨y, hy, hn⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := {⟨tip es (p.1, !p.2), tip_lt hw _⟩, ⟨tip es (q.1, !q.2), tip_lt hw _⟩})
    (t := (edgeGraph n es).neighborSet ⟨tip es p, tip_lt hw p⟩) (by
      rw [SimpleGraph.ncard_neighborSet, show (edgeGraph n es).degree _ = 3 from hw.2 _]
      exact (Set.ncard_insert_le _ _).trans_lt (by simp))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hn
  obtain ⟨-, hy | hy⟩ := hy <;> obtain ⟨i, hi, he⟩ := List.getElem_of_mem hy
  · refine ⟨(⟨i, hi⟩, false), congrArg Prod.fst he, ?_, ?_⟩ <;> rintro rfl
    · exact hn.1 (Fin.ext (congrArg Prod.snd he).symm)
    · exact hn.2 (Fin.ext (congrArg Prod.snd he).symm)
  · refine ⟨(⟨i, hi⟩, true), congrArg Prod.snd he, ?_, ?_⟩ <;> rintro rfl
    · exact hn.1 (Fin.ext (congrArg Prod.fst he).symm)
    · exact hn.2 (Fin.ext (congrArg Prod.fst he).symm)

-- The colors `a`, `b` and `c` of the sides of a triangle, and the colors `x` and `y` of the edges
-- that leave it at the two ends of the side with the color `a`.
private theorem ne_of_triangle : ∀ a b : Fin 3, a ≠ b → ∀ c : Fin 3, a ≠ c → b ≠ c → ∀ x : Fin 3,
    x ≠ a → x ≠ b → ∀ y : Fin 3, y ≠ a → y ≠ c → x ≠ y := by
  decide

-- A cubic graph has an edge coloring with three colors exactly when the graph with triangles in
-- place of its vertices has one.
private theorem colorable_truncation_iff (hw : CubicChromaticIndex.WellFormed (n, es)) :
    (truncation es).lineGraph.Colorable 3 ↔ (edgeGraph n es).lineGraph.Colorable 3 := by
  rw [← linePairs_feasible_iff (K := 3) hw.1]
  change _ ↔ (edgeGraph es.length (linePairs es)).Colorable 3
  have hadj (i j : Fin es.length) : (edgeGraph es.length (linePairs es)).Adj i j ↔
      i ≠ j ∧ ∃ a b, tip es (i, a) = tip es (j, b) := by
    simp [linePairs_adj, tip, or_assoc]
  -- Two ends at the same vertex belong to different edges.
  have hloop {p q : Fin es.length × Bool} (hne : p ≠ q) (h : tip es p = tip es q) :
      p.1 ≠ q.1 := by
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    rintro rfl
    have := (hw.1.2 _ (List.getElem_mem i.isLt)).2.2.1
    cases a <;> cases b <;> simp_all [tip]
  constructor
  · rintro ⟨C⟩
    let c (u v) (h : (truncation es).Adj u v) := C ⟨s(u, v), h⟩
    have hs {u v} (h : (truncation es).Adj u v) : c u v h = c v u h.symm :=
      congrArg C (Subtype.ext Sym2.eq_swap)
    have hc {u v w} (hv : (truncation es).Adj u v) (hw : (truncation es).Adj u w) (hne : v ≠ w) :
        c u v hv ≠ c u w hw :=
      C.valid (SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h => hne (Sym2.congr_right.mp (congrArg Subtype.val h)), u, Sym2.mem_mk_left _ _,
          Sym2.mem_mk_left _ _⟩)
    -- An edge outside the triangles, read at either end.
    have hm (i : Fin es.length) (a : Bool) : (truncation es).Adj (i, a) (i, !a) :=
      ⟨by simp, .inr rfl⟩
    have hm' (i : Fin es.length) (a : Bool) : c _ _ (hm i false) = c _ _ (hm i a) := by
      cases a
      · rfl
      · exact hs _
    refine ⟨.mk (fun i => c _ _ (hm i false)) fun {i j} hij => ?_⟩
    obtain ⟨hne, a, b, hab⟩ := (hadj i j).mp hij
    obtain ⟨t, ht, hta, htb⟩ := exists_third hw (i, a) (j, b)
    have hpq : (truncation es).Adj (i, a) (j, b) := ⟨by simp [hne], .inl hab⟩
    have hpt : (truncation es).Adj (i, a) t := ⟨hta.symm, .inl ht.symm⟩
    have hqt : (truncation es).Adj (j, b) t := ⟨htb.symm, .inl (ht.trans hab).symm⟩
    have hi : i ≠ t.1 := hloop hta.symm ht.symm
    have hj : j ≠ t.1 := hloop htb.symm (ht.trans hab).symm
    rw [hm' i a, hm' j b]
    refine ne_of_triangle (c _ _ hpq) (c _ _ hpt) (hc _ _ htb.symm) (c _ _ hqt) ?_ ?_ _
      (hc _ _ fun h => hne (congrArg Prod.fst h)) (hc _ _ fun h => hi (congrArg Prod.fst h)) _ ?_
      (hc _ _ fun h => hj (congrArg Prod.fst h))
    · rw [hs hpq]
      exact hc _ _ hta.symm
    · rw [hs hpt, hs hqt]
      exact hc _ _ hpq.1
    · rw [hs hpq]
      exact hc _ _ fun h => hne (congrArg Prod.fst h).symm
  · rintro ⟨D⟩
    have hD {p q : Fin es.length × Bool} (hne : p.1 ≠ q.1) (h : tip es p = tip es q) :
        D p.1 ≠ D q.1 := D.valid ((hadj _ _).mpr ⟨hne, p.2, q.2, h⟩)
    -- A side of a triangle gets the color that neither of the edges at its ends has.
    let f (p q : Fin es.length × Bool) : Fin 3 :=
      if p.1 = q.1 then D p.1 else -(D p.1 + D q.1)
    have hf (p q) : f p q = f q p := by
      by_cases h : p.1 = q.1
      · simp [f, h]
      · simp [f, h, Ne.symm h, add_comm]
    have hf₁ {p q} (h : p.1 = q.1) : f p q = D p.1 := ite_eq_left h
    have hf₂ {p q} (h : p.1 ≠ q.1) : f p q = -(D p.1 + D q.1) := ite_eq_right h
    have hneg : ∀ x y : Fin 3, x ≠ y → x ≠ -(x + y) := by decide
    refine ⟨.mk (fun e => Sym2.lift ⟨f, hf⟩ e.val) fun {e e'} h => ?_⟩
    obtain ⟨hne, u, hu, hu'⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp h
    obtain ⟨e, he⟩ := e
    obtain ⟨e', he'⟩ := e'
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hu
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hu'
    have hvw : v ≠ w := by
      rintro rfl
      exact hne rfl
    change f u v ≠ f u w
    obtain ⟨huv, hv⟩ := he
    obtain ⟨huw, hw⟩ := he'
    by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : u.1 = w.1
    · have hb {x} (h : u.1 = x.1) (hx : u ≠ x) : x.2 = !u.2 :=
        Bool.eq_not_of_ne fun h' => hx (Prod.ext h h'.symm)
      exact absurd (Prod.ext (h₁.symm.trans h₂) ((hb h₁ huv).trans (hb h₂ huw).symm)) hvw
    · rw [hf₁ h₁, hf₂ h₂]
      exact hneg _ _ (hD h₂ (hw.resolve_right h₂))
    · rw [hf₂ h₁, hf₁ h₂]
      exact (hneg _ _ (hD h₁ (hv.resolve_right h₁))).symm
    · have ht := (hv.resolve_right h₁).symm.trans (hw.resolve_right h₂)
      rw [hf₂ h₁, hf₂ h₂]
      exact fun h => hD (hloop hvw ht) ht (add_left_cancel (neg_injective h))

/-! ### The new graph as an edge list -/

-- The edge list `es` on `n` vertices with every edge subdivided: entry number `i` gets the new
-- vertex `n + i`.
@[expose] public def subdivision (n : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  es.zipIdx.map (fun p => (p.1.1, n + p.2)) ++ es.zipIdx.map fun p => (p.1.2, n + p.2)

private theorem nonempty_iso (hw : CubicChromaticIndex.WellFormed (n, es)) :
    Nonempty (truncation es ≃g
      edgeGraph (subdivision n es).length (linePairs (subdivision n es))) := by
  have hl : (subdivision n es).length = es.length + es.length := by simp [subdivision]
  let f (p : Fin es.length × Bool) : Fin (subdivision n es).length :=
    ⟨if p.2 then es.length + p.1 else p.1, by split <;> omega⟩
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, by simp [hl]; omega⟩
    rintro ⟨i, _ | _⟩ ⟨j, _ | _⟩ h <;> simp [f, Fin.ext_iff] at h ⊢ <;> omega
  have he (p) : (subdivision n es)[f p] = (tip es p, n + p.1) := by
    obtain ⟨i, _ | _⟩ := p <;> simp [f, subdivision, tip]
  refine ⟨⟨.ofBijective f hf, fun {p q} => ?_⟩⟩
  change (edgeGraph _ _).Adj (f p) (f q) ↔ _
  rw [linePairs_adj, he, he, hf.1.ne_iff]
  have := tip_lt hw p
  have := tip_lt hw q
  refine and_congr_right fun _ => ?_
  simp only [Fin.ext_iff]
  omega

-- The EDGE COLORING instance for the cubic graph of the edge list `i.2` on `i.1` vertices: the edge
-- list of the graph with a triangle in place of every vertex, and the bound three.
@[expose] public def expand (i : ℕ × List (ℕ × ℕ)) : EdgeColoringInstance :=
  ((subdivision i.1 i.2).length, linePairs (subdivision i.1 i.2), 3)

-- The new instance is computable in polynomial time.
public theorem polyRaw_expand : PolyRaw expand := by
  have := polyRaw_linePairs
  unfold expand subdivision
  fun_prop

-- The new edge list is simple.
public theorem expand_wellFormed (i : ℕ × List (ℕ × ℕ)) : EdgeColoring.WellFormed (expand i) :=
  linePairs_wellFormed _ 3

-- The new graph has an edge coloring with three colors exactly when the cubic graph has one.
public theorem expand_feasible_iff (hw : CubicChromaticIndex.WellFormed (n, es)) :
    EdgeColoringFeasible (expand (n, es)) ↔ (edgeGraph n es).lineGraph.Colorable 3 := by
  obtain ⟨φ⟩ := nonempty_iso hw
  exact (feasible_iff (linePairs_wellFormed _ 3)).trans
    ((SimpleGraph.colorable_congr φ.lineGraph).symm.trans (colorable_truncation_iff hw))

-- The new graph is perfect.
public theorem expand_isPerfect (hw : CubicChromaticIndex.WellFormed (n, es)) :
    IsPerfect (edgeGraph (expand (n, es)).1 (expand (n, es)).2.1) := by
  obtain ⟨φ⟩ := nonempty_iso hw
  exact isPerfect_of_adj_iff (l := fun v => tip es (φ.symm v)) (r := fun v => (φ.symm v).1)
    fun u v => φ.symm.map_adj_iff.symm.trans (and_congr_left' φ.symm.injective.ne_iff)

end MetaMathlibExt.Complexity.NPComplete.Internal.TriangleReplacement
