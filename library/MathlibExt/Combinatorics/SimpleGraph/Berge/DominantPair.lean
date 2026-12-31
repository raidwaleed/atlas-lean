/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import MathlibExt.Combinatorics.SimpleGraph.Berge.Cycle
public import MathlibExt.Combinatorics.SimpleGraph.Berge.TightColoring
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-! # Dominant pairs in Berge graphs

A dominant pair consists of two nonadjacent vertices whose neighbourhoods together contain all other
vertices. It is one of the structures that remain when all configurations are excluded that occur on
the way to the strong perfect graph theorem. We show that a finite Berge graph with a dominant pair
is tight, if its proper induced subgraphs are perfect and the graph that arises from it by adding
the missing edge is perfect. The new graph is again Berge. It has as many vertices as the old one,
but fewer missing edges, so that an induction can use it. The proof recolours the complement.

## References

* M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, §1, proof of 1.1 (2009; numbering of
  the revision of 27 April 2007)
-/

@[expose] public section

universe u

namespace SimpleGraph.Berge

open SimpleGraph.Berge.Internal

open MathlibExt.Combinatorics.SimpleGraph.PerfectGraphWanted
  (IsPerfect lovasz_weak_perfect_graph_general)

variable {V : Type*} {G : SimpleGraph V} {x y : V}

/-- A dominant pair: distinct vertices `x` and `y`, not adjacent, whose neighbourhoods together
cover all the other vertices. -/
structure DominantPair (G : SimpleGraph V) (x y : V) : Prop where
  ne : x ≠ y
  nadj : ¬G.Adj x y
  dom : ∀ z, z ≠ x → z ≠ y → G.Adj z x ∨ G.Adj z y

/-- Some two vertices form a dominant pair. -/
def HasDominantPair (G : SimpleGraph V) : Prop := ∃ x y, DominantPair G x y

/-- Adjacency after adding the edge `xy`. -/
private theorem adj_sup_edge (ne : x ≠ y) (u v : V) :
    (G ⊔ edge x y).Adj u v ↔ G.Adj u v ∨ (u = x ∧ v = y ∨ u = y ∧ v = x) := by
  rw [sup_adj, edge_adj]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; exact ne
      · rw [hu, hv]; exact ne.symm

/-- No third vertex is nonadjacent to both vertices of a dominant pair. -/
private theorem DominantPair.no_third (h : DominantPair G x y) {w : V} (wx : Gᶜ.Adj w x)
    (wy : Gᶜ.Adj w y) : False := by
  rw [compl_adj] at wx wy
  exact (h.dom w wx.1 wy.1).elim wx.2 wy.2

/-- A vertex of a long cycle at distance at least two from both ends of an edge. -/
private theorem exists_far {k : ℕ} (hk : 5 ≤ k) {p q : Fin k}
    (pq : (cycleGraph k).Adj p q) : ∃ r : Fin k, r ≠ p ∧ r ≠ q ∧
      ¬(cycleGraph k).Adj r p ∧ ¬(cycleGraph k).Adj r q := by
  have main (p q : Fin k) (n : q.val = p.val + 1 ∨ p.val + 1 = k ∧ q.val = 0) :
      ∃ r : Fin k, r ≠ p ∧ r ≠ q ∧ ¬(cycleGraph k).Adj r p ∧
        ¬(cycleGraph k).Adj r q := by
    obtain ⟨s, hs⟩ := exists_after q
    obtain ⟨r, hr⟩ := exists_after s
    have lp := p.isLt
    have lq := q.isLt
    have ls := s.isLt
    have lr := r.isLt
    refine ⟨r, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have := congrArg Fin.val e; omega
    · have := congrArg Fin.val e; omega
    · have := (cycleGraph_adj_iff_val (by omega) r p).mp e; omega
    · have := (cycleGraph_adj_iff_val (by omega) r q).mp e; omega
  rcases (cycleGraph_adj_iff_val (by omega) p q).mp pq with n | n
  · exact main p q n
  · obtain ⟨r, a, b, c, d⟩ := main q p n
    exact ⟨r, b, a, d, c⟩

/- **Adding the edge of a dominant pair preserves the Berge property.** This follows the argument
for part (1) of the proof of 1.1 in the reference.

Source: M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, 1.1 (2009; numbering of the
revision of 27 April 2007). -/
theorem DominantPair.berge (h : DominantPair G x y) (hG : IsBerge G) :
    IsBerge (G ⊔ edge x y) := by
  classical
  intro k hk ho
  have adj := adj_sup_edge (G := G) h.ne
  refine ⟨⟨fun f => ?_⟩, ⟨fun f => ?_⟩⟩
  · -- a hole uses the new edge, and one of its vertices sees neither end
    have both : ∃ p q, f p = x ∧ f q = y := by
      by_contra no
      refine (hG k hk ho).1.false ⟨f.toEmbedding, ?_⟩
      intro u v
      refine Iff.trans ?_ (f.map_adj_iff (v := u) (w := v))
      change G.Adj (f u) (f v) ↔ (G ⊔ edge x y).Adj (f u) (f v)
      rw [adj]
      refine ⟨Or.inl, ?_⟩
      rintro (e | ⟨e, e'⟩ | ⟨e, e'⟩)
      · exact e
      · exact (no ⟨u, v, e, e'⟩).elim
      · exact (no ⟨v, u, e', e⟩).elim
    obtain ⟨p, q, hp, hq⟩ := both
    have pq : (cycleGraph k).Adj p q :=
      f.map_adj_iff.mp ((adj _ _).mpr (Or.inr (Or.inl ⟨hp, hq⟩)))
    obtain ⟨r, rp, rq, np, nq⟩ := exists_far hk pq
    have far (s : Fin k) (n : ¬(cycleGraph k).Adj r s) : ¬G.Adj (f r) (f s) :=
      fun e => n (f.map_adj_iff.mp ((adj _ _).mpr (Or.inl e)))
    have rx : f r ≠ x := fun e => rp (f.injective (e.trans hp.symm))
    have ry : f r ≠ y := fun e => rq (f.injective (e.trans hq.symm))
    rcases h.dom (f r) rx ry with e | e
    · exact far p np (by rw [hp]; exact e)
    · exact far q nq (by rw [hq]; exact e)
  · -- in the complement the odd cycle together with the pair is Berge, so it has a triangle, and
    -- the triangle uses the pair
    let H : SimpleGraph (Fin k) := Gᶜ.comap f
    have hH : IsBerge H := hG.compl.of_embedding (SimpleGraph.Embedding.comap f.toEmbedding Gᶜ)
    have le : cycleGraph k ≤ H := by
      intro u v e
      have e' : (G ⊔ edge x y)ᶜ.Adj (f u) (f v) := f.map_adj_iff.mpr e
      rw [compl_adj] at e'
      exact ⟨e'.1, fun e'' => e'.2 ((adj _ _).mpr (Or.inl e''))⟩
    have cls (u v : Fin k) (e : H.Adj u v) : (cycleGraph k).Adj u v ∨
        (f u = x ∧ f v = y ∨ f u = y ∧ f v = x) := by
      by_cases c : f u = x ∧ f v = y ∨ f u = y ∧ f v = x
      · exact Or.inr c
      · have e₀ : f u ≠ f v ∧ ¬G.Adj (f u) (f v) := e
        refine Or.inl (f.map_adj_iff.mp ?_)
        rw [compl_adj]
        exact ⟨e₀.1, fun q => ((adj _ _).mp q).elim e₀.2 c⟩
    have third (u v w : Fin k) (uw : H.Adj u w) (vw : H.Adj v w) :
        ¬(f u = x ∧ f v = y ∨ f u = y ∧ f v = x) := by
      have wu : Gᶜ.Adj (f w) (f u) := uw.symm
      have wv : Gᶜ.Adj (f w) (f v) := vw.symm
      rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · rw [hu] at wu; rw [hv] at wv; exact h.no_third wu wv
      · rw [hu] at wu; rw [hv] at wv; exact h.no_third wv wu
    rcases hH.bipartite_or_triangle with b | t
    · have two : (cycleGraph k).Colorable 2 := Colorable.mono_left le b
      have := two.chromaticNumber_le
      rw [chromaticNumber_cycleGraph_of_odd k (by omega) ho] at this
      exact absurd this (by decide)
    · obtain ⟨Q, hQ⟩ := H.exists_isNClique_cliqueNum
      obtain ⟨u, hu, v, hv, w, hw, uv, uw, vw⟩ :=
        Finset.two_lt_card.mp (show 2 < Q.card by rw [hQ.card_eq]; omega)
      have euv := hQ.isClique hu hv uv
      have euw := hQ.isClique hu hw uw
      have evw := hQ.isClique hv hw vw
      have a := (cls u v euv).resolve_right (third u v w euw evw)
      have b := (cls u w euw).resolve_right (third u w v euv evw.symm)
      have c := (cls v w evw).resolve_right (third v w u euv.symm euw.symm)
      have a' := (cycleGraph_adj_iff_val (by omega) u v).mp a
      have b' := (cycleGraph_adj_iff_val (by omega) u w).mp b
      have c' := (cycleGraph_adj_iff_val (by omega) v w).mp c
      have lu := u.isLt
      have lv := v.isLt
      have lw := w.isLt
      omega

/- **Recolouring after joining a dominant pair.** In a finite Berge graph, if adding the missing
edge of a dominant pair gives a perfect graph, the original complement is tight. The argument
follows part (2) of the proof of 1.1 in the reference.

Source: M. Chudnovsky and P. Seymour, *Even pairs in Berge graphs*, 1.1 (2009; numbering of the
revision of 27 April 2007). -/
theorem DominantPair.tight_compl [Fintype V] (h : DominantPair G x y) (hG : IsBerge G)
    (hG' : IsPerfect (G ⊔ edge x y)) : Tight Gᶜ := by
  classical
  have adj := adj_sup_edge (G := G) h.ne
  obtain ⟨Q, hQ, ⟨C⟩⟩ :=
    tight_of_perfect ((lovasz_weak_perfect_graph_general (G ⊔ edge x y)).mp hG')
  -- the complement of the larger graph loses exactly the pair
  have keep (u v : V) (e : Gᶜ.Adj u v) (n : ¬(u = x ∧ v = y ∨ u = y ∧ v = x)) : C u ≠ C v := by
    rw [compl_adj] at e
    refine C.valid ?_
    rw [compl_adj]
    exact ⟨e.1, fun q => ((adj _ _).mp q).elim e.2 n⟩
  have hQ' : Gᶜ.IsClique (Q : Set V) := by
    intro u hu v hv ne
    have e := hQ hu hv ne
    rw [compl_adj] at e ⊢
    exact ⟨e.1, fun q => e.2 ((adj _ _).mpr (Or.inl q))⟩
  by_cases same : C x = C y
  swap
  · refine ⟨Q, hQ', ⟨Coloring.mk C fun {u v} e => ?_⟩⟩
    by_cases n : u = x ∧ v = y ∨ u = y ∧ v = x
    · rcases n with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; exact same
      · rw [hu, hv]; exact fun q => same q.symm
    · exact keep u v e n
  by_cases one : ∃ j, j ≠ C x
  · -- two colour classes covering `x` and `y` induce a bipartite graph in the complement
    obtain ⟨j, hj⟩ := one
    let S : Set V := {v | C v = C x ∨ C v = j}
    have hS : IsBerge (Gᶜ.induce S) := hG.compl.of_embedding (SimpleGraph.Embedding.induce S)
    have bip : (Gᶜ.induce S).IsBipartite := by
      refine hS.bipartite_or_triangle.resolve_right fun t => ?_
      obtain ⟨K, hK⟩ := (Gᶜ.induce S).exists_isNClique_cliqueNum
      obtain ⟨u, hu, v, hv, w, hw, uv, uw, vw⟩ :=
        Finset.two_lt_card.mp (show 2 < K.card by rw [hK.card_eq]; omega)
      have euv : Gᶜ.Adj u.1 v.1 := hK.isClique hu hv uv
      have euw : Gᶜ.Adj u.1 w.1 := hK.isClique hu hw uw
      have evw : Gᶜ.Adj v.1 w.1 := hK.isClique hv hw vw
      have third (a b c : V) (ac : Gᶜ.Adj a c) (bc : Gᶜ.Adj b c) :
          ¬(a = x ∧ b = y ∨ a = y ∧ b = x) := by
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · rw [ha] at ac; rw [hb] at bc; exact h.no_third ac.symm bc.symm
        · rw [ha] at ac; rw [hb] at bc; exact h.no_third bc.symm ac.symm
      have a := keep _ _ euv (third _ _ _ euw evw)
      have b := keep _ _ euw (third _ _ _ euv evw.symm)
      have c := keep _ _ evw (third _ _ _ euv.symm euw.symm)
      have hu' : C u.1 = C x ∨ C u.1 = j := u.2
      have hv' : C v.1 = C x ∨ C v.1 = j := v.2
      have hw' : C w.1 = C x ∨ C w.1 = j := w.2
      grind
    obtain ⟨D⟩ := bip
    refine ⟨Q, hQ', ⟨Coloring.mk
      (fun v => if hv : v ∈ S then (if D ⟨v, hv⟩ = 0 then C x else j) else C v)
      fun {u v} e => ?_⟩⟩
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
    · have d : D ⟨u, hu⟩ ≠ D ⟨v, hv⟩ := D.valid (show (Gᶜ.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ from e)
      simp only [hu, hv, dite_true]
      split_ifs with p q q
      · exact (d (p.trans q.symm)).elim
      · exact hj.symm
      · exact hj
      · exact (d (by omega)).elim
    · have hv' : ¬(C v = C x ∨ C v = j) := hv
      simp only [hu, hv, dite_true, dite_false]
      split_ifs with p
      · exact fun q => hv' (Or.inl q.symm)
      · exact fun q => hv' (Or.inr q.symm)
    · have hu' : ¬(C u = C x ∨ C u = j) := hu
      simp only [hu, hv, dite_true, dite_false]
      split_ifs with p
      · exact fun q => hu' (Or.inl q)
      · exact fun q => hu' (Or.inr q)
    · simp only [hu, hv, dite_false]
      refine keep u v e ?_
      rintro (⟨a, -⟩ | ⟨-, b⟩)
      · exact hu (Or.inl (by rw [a]))
      · exact hv (Or.inl (by rw [b]))
  · -- a single colour: the pair is the only edge of the complement
    push Not at one
    have only (u v : V) (e : Gᶜ.Adj u v) : u = x ∧ v = y ∨ u = y ∧ v = x := by
      by_contra n
      exact keep u v e n ((one _).trans (one _).symm)
    refine ⟨{x, y}, ?_, ?_⟩
    · intro u hu v hv ne
      have xy : Gᶜ.Adj x y := (compl_adj _ _ _).mpr ⟨h.ne, h.nadj⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact (ne rfl).elim
      · exact xy
      · exact xy.symm
      · exact (ne rfl).elim
    · rw [Finset.card_pair h.ne]
      refine ⟨Coloring.mk (fun v => if v = x then (0 : Fin 2) else 1)
        fun {u v} e => ?_⟩
      rcases only u v e with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]; simp [h.ne.symm]
      · rw [hu, hv]; simp [h.ne.symm]

/-- **Lifting tightness across a dominant pair.** Let a finite Berge graph have perfect proper
induced subgraphs. If adding the edge of a dominant pair gives a perfect graph, the original graph
is tight. -/
theorem DominantPair.tight [Fintype V] (h : DominantPair G x y) (hG : IsBerge G)
    (hp : ProperPerfect G) (hG' : IsPerfect (G ⊔ edge x y)) : Tight G :=
  tight_of_perfect ((lovasz_weak_perfect_graph_general G).mpr
    (hp.compl.perfect_of_tight (h.tight_compl hG hG')))

end SimpleGraph.Berge
