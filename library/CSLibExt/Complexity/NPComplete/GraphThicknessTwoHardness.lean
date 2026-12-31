/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphThicknessTwoDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphThicknessSatDecPolyManyOneRedGraphThickness
import CSLibExt.Complexity.NPComplete.NaeThreeSatReduction
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Combinatorics.Graph.FiveColorDrawing
import MathlibExt.Combinatorics.SimpleGraph.PlanarDegreeSum
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.GraphTheory.HamiltonianBook.Drawing
import Mathlib.Order.Prod.Lex.Basic

/-!
# SAT reduces to GRAPH THICKNESS 2

This module proves
`MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo.satDec_polyManyOneRed_graphThicknessTwo`:
SAT has a polynomial-time many-one reduction to the question whether the edges of a graph can be
split into two planar layers. The reduction preserves the decision on every bit string.

## Proof

We compose the reduction from SAT to NOT-ALL-EQUAL 3-SAT
(`MetaMathlibExt.Complexity.NPComplete.NaeThreeSat.satDec_polyManyOneRed_naeThreeSat`) with the
following one, which sends a well-formed formula with `m` clauses to a graph on `13 + 7 * m`
vertices.

* **The core.** The vertices `0, …, 12` carry a fixed graph, the union of two edge-disjoint
  triangulations with `3 · 13 - 6 = 33` edges each. Each triangulation has an explicit drawing on
  two pages of a book, which `decide` checks. The vertices `0, 1, 2, 3` are the *labels*; no two of
  them are adjacent.
* **Labels in a layer.** By the planar edge bound, each of two planar layers has exactly `33` edges
  inside the core. In such a layer, no walk outside the core joins two labels. Say that a vertex
  outside the core *has* a label in a layer when a walk of that layer leads from the vertex to the
  label and meets the core only there. So a vertex has at most one label in each layer, and two
  vertices outside the core that are joined by an edge have the same label, if any, in its layer.
* **The gadget.** Each clause has a *centre*, and each occurrence of a literal has a *link* and a
  *port*. For the occurrence at place `k` of its clause, with `k` equal to `0`, `1` or `2`, the port
  is joined to the labels `k` and `k + 1` (modulo `3`), to the centre and to the link. The link is
  joined to the label `3`, to the label `k + 1` (modulo `3`) if the literal is positive and `k` if
  it is negative, and, unless the occurrence is itself the first one of its variable, to the link of
  the first occurrence of the same variable.
* **Two layers give an assignment.** The layers are numbered `false` and `true`. A vertex outside
  the core joined to two labels has one of them in each layer. A variable gets the value `c` when
  its links have the label `3` in layer `c`. All its links give the same value, because two links
  joined by an edge have the same label in the layer of that edge. The same argument for the edge
  from a port to its link shows that the port has the label `k` in the layer given by the truth
  value of its literal, and `k + 1` in the other layer. If the three truth values of a clause were
  equal, its three ports would have three different labels in each layer. But two of the three edges
  at the centre lie in one layer, and there two ports have the label of the centre.
* **A not-all-equal satisfying assignment gives two layers.** Links and ports get the labels just
  described, a centre gets those of the port at the place whose truth value differs from the other
  two, and a vertex of the core counts as its own label. Then the two ends of every edge outside the
  core have the same label in some layer, and the edge goes to such a layer. In each layer, the
  edges between vertices outside the core form paths inside the clauses and one star for each
  occurring variable assigned to that layer. These vertices are drawn right after their label on the
  spine of the core, with the edges to the label on one page and the paths and the stars on the
  other. So both layers are planar.
* **Polynomial time.** List operations on the formula give the edge list. A formula that is not
  well-formed, and a bit string that encodes no formula, go to an edge list with a loop, which is
  not a well-formed instance.

## Sources

NP-hardness of deciding whether a graph has thickness two is due to A. Mansfield, "Determining the
thickness of graphs is NP-hard", Mathematical Proceedings of the Cambridge Philosophical Society 93
(1983), 9-23, doi:10.1017/S030500410006028X (not read; unverified). The idea of a saturated core and
the lemma on walks outside it, `MetaMathlibExt.Complexity.NPComplete.GraphThickness.lemmaX`, come
from the reduction for thickness three in
`CSLibExt.Complexity.NPComplete.GraphThicknessSatDecPolyManyOneRedGraphThickness`, which follows
arXiv:2602.07607 (Lee, Liu and Tsai) (not read; unverified). The core used here was found by a
computer search, and the gadget was derived here without consulting these papers. This module makes
no claim of independence or priority.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo

open Cslib.Complexity.Karp (edgeGraph)
open GraphThickness (edgeClass GraphThicknessFeasible)

/-! ### Two pages of a book -/

section Book

/- A finite graph is planar when its vertices have distinct keys in a linear order and its edges
lie on two pages, so that no two edges of a page interleave. -/
private theorem planar_of_key {V K : Type} [Finite V] [LinearOrder K] {G : SimpleGraph V}
    {κ : V → K} (hκ : Function.Injective κ) (R : Bool → V → V → Prop)
    (hR : ∀ x y, G.Adj x y → ∃ p, R p x y) (hs : ∀ p x y, R p x y → R p y x)
    (hc : ∀ p a b c d, R p a b → R p c d → κ a < κ c → κ c < κ b → κ b < κ d → False) :
    G.IsPlanar := by
  classical
  have := Fintype.ofFinite V
  -- The position of a vertex on the spine is the number of smaller keys.
  let pos : V → ℕ := fun v => (Finset.univ.filter fun u => κ u < κ v).card
  have mono : ∀ a b, κ a < κ b → pos a < pos b := fun a b h => by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun u hu => ?_).mpr ⟨a, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact hu.trans h
    · simpa using h
    · simp
  have refl : ∀ a b, pos a < pos b → κ a < κ b := fun a b h => by
    rcases lt_trichotomy (κ a) (κ b) with h' | h' | h'
    · exact h'
    · exact absurd h (by rw [hκ h']; exact lt_irrefl _)
    · exact absurd h (mono _ _ h').asymm
  have inj : Function.Injective pos := fun a b h => by
    by_contra hn
    rcases lt_or_gt_of_ne (hκ.ne hn) with h' | h'
    · exact absurd h (mono _ _ h').ne
    · exact absurd h (mono _ _ h').ne'
  let C : Sym2 V → Prop := fun e => ∃ x y, e = s(x, y) ∧ R true x y
  have hC : ∀ x y, G.Adj x y → R (decide (C s(x, y))) x y := by
    intro x y h
    by_cases hxy : C s(x, y)
    · obtain ⟨x', y', he, h'⟩ := id hxy
      simp only [hxy, decide_true]
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h'
      · exact hs _ _ _ h'
    · simp only [hxy, decide_false]
      obtain ⟨_ | _, hp⟩ := hR x y h
      · exact hp
      · exact absurd ⟨x, y, rfl, hp⟩ hxy
  apply MathlibExt.GraphTheory.HamiltonianBook.planar_of_book
  refine ⟨pos, inj, fun e => if C e.1 then 1 else 0, ?_⟩
  rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ ⟨v, w, x, y, hv, hw, hvw, hx, hy, hxy, hpat⟩ hcol
  obtain rfl := (Sym2.mem_and_mem_iff hvw).1 ⟨hv, hw⟩
  obtain rfl := (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩
  have p₁ := hC v w h₁
  have p₂ := hC x y h₂
  have hp : decide (C s(v, w)) = decide (C s(x, y)) := by
    by_cases c₁ : C s(v, w) <;> by_cases c₂ : C s(x, y) <;> simp [c₁, c₂] at hcol ⊢
  rw [← hp] at p₂
  rcases hpat with ⟨a, b, d⟩ | ⟨a, b, d⟩
  · exact hc _ _ _ _ _ p₁ p₂ (refl _ _ a) (refl _ _ b) (refl _ _ d)
  · exact hc _ _ _ _ _ p₂ p₁ (refl _ _ a) (refl _ _ b) (refl _ _ d)

/- The keys of the vertices in a layer. The key of a vertex of the core is its position on the spine
of the core. A vertex outside the core comes right after a vertex of the core, its anchor. The
vertices with the same anchor are sorted by the number of their group and their rank in it. -/
private abbrev Key := ℕ ×ₗ ℕ ×ₗ ℕ

private def mk (u b i : ℕ) : Key := toLex (u, toLex (b, i))

private theorem mk_lt {u b i u' b' i' : ℕ} :
    mk u b i < mk u' b' i' ↔ u < u' ∨ u = u' ∧ (b < b' ∨ b = b' ∧ i < i') := by
  simp [mk, Prod.Lex.toLex_lt_toLex]

private theorem mk_inj {u b i u' b' i' : ℕ} :
    mk u b i = mk u' b' i' ↔ u = u' ∧ b = b' ∧ i = i' := by
  simp [mk]

/- The keys of the ends of an edge of a layer, by page. Both pages hold edges of the core. Page
`false` also holds edges from the vertices of a group to their anchor. Page `true` also holds edges
inside a group: between consecutive ranks, between the ranks `3` and `6` of a group with an even
number, and between any rank and the rank `b` in the group with the odd number `2 * b + 1`. -/
private inductive Fits (T : Bool → ℕ → ℕ → Prop) : Bool → Key → Key → Prop
  | core {p u w} (h : T p u w) : Fits T p (mk u 0 0) (mk w 0 0)
  | anchor {u b i} : Fits T false (mk u (b + 1) i) (mk u 0 0)
  | next {u b i} : Fits T true (mk u b i) (mk u b (i + 1))
  | skip {u b} : Fits T true (mk u (2 * b + 2) 3) (mk u (2 * b + 2) 6)
  | star {u b i} (h : b < i) : Fits T true (mk u (2 * b + 1) i) (mk u (2 * b + 1) b)

private theorem Fits.not_cross {T : Bool → ℕ → ℕ → Prop}
    (hT : ∀ p a b c d, T p a b ∨ T p b a → T p c d ∨ T p d c → a < c → c < b → b < d → False)
    {p : Bool} {a b c d : Key} (h₁ : Fits T p a b ∨ Fits T p b a)
    (h₂ : Fits T p c d ∨ Fits T p d c) (hac : a < c) (hcb : c < b) (hbd : b < d) : False := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> cases h₁ <;> cases h₂ <;>
    simp only [mk_lt] at hac hcb hbd
  all_goals first
    | omega
    | (rename_i h₁ _ _ h₂
       simp only [lt_irrefl, and_false, or_false] at hac hcb hbd
       exact hT _ _ _ _ _ (by first | exact .inl h₁ | exact .inr h₁)
         (by first | exact .inl h₂ | exact .inr h₂) hac hcb hbd)

end Book

/-! ### The core -/

section Core

/- The edges of the two layers of the core, by layer and page, larger end first. -/
private def corePage : Bool → Bool → List (ℕ × ℕ)
  | false, false => [(12, 4), (5, 4), (4, 0), (6, 4), (12, 3), (12, 5), (5, 3), (5, 0), (7, 0),
      (6, 0), (9, 7), (8, 7), (10, 7), (7, 1), (7, 6), (9, 2), (9, 8), (8, 2), (10, 8), (11, 10),
      (10, 1), (11, 1), (6, 1)]
  | false, true => [(12, 9), (12, 6), (7, 3), (9, 3), (7, 5), (9, 6), (11, 2), (6, 2), (11, 8),
      (11, 6)]
  | true, false => [(9, 1), (5, 1), (8, 1), (11, 9), (9, 0), (10, 9), (9, 5), (11, 0), (10, 0),
      (10, 2), (10, 4), (10, 3), (10, 6), (10, 5), (12, 2), (7, 2), (4, 2), (12, 7), (7, 4), (4, 3),
      (6, 3), (6, 5), (8, 5)]
  | true, true => [(4, 1), (9, 4), (12, 11), (11, 7), (11, 4), (12, 0), (12, 10), (8, 4), (8, 3),
      (8, 6)]

/- The vertices of the core in their order on the spine of each layer. -/
private def spine : Bool → List ℕ
  | false => [4, 12, 3, 5, 0, 7, 9, 2, 8, 10, 11, 1, 6]
  | true => [1, 9, 11, 0, 10, 2, 12, 7, 4, 3, 6, 5, 8]

/- The position of a vertex of the core on the spine of a layer. -/
private def pos (c : Bool) (x : ℕ) : ℕ := (spine c).idxOf x

/- The edges of a layer of the core. -/
private def coreLayer (c : Bool) : List (ℕ × ℕ) := corePage c false ++ corePage c true

/- The core. The labels are its vertices below `4`; no edge joins two of them. -/
private def core : List (ℕ × ℕ) := coreLayer false ++ coreLayer true

private theorem core_length : core.length = 66 := by decide

private theorem core_nodup : core.Nodup := by decide +kernel

private theorem core_lt : ∀ e ∈ core, e.2 < e.1 ∧ e.1 < 13 ∧ 4 ≤ e.1 := by decide

private theorem pos_inj : ∀ c, ∀ x < 13, ∀ y < 13, pos c x = pos c y → x = y := by decide

/- No two edges on a page of a layer of the core interleave. -/
private theorem pos_flat : ∀ c p, ∀ e ∈ corePage c p, ∀ e' ∈ corePage c p,
    ¬ (min (pos c e.1) (pos c e.2) < min (pos c e'.1) (pos c e'.2) ∧
      min (pos c e'.1) (pos c e'.2) < max (pos c e.1) (pos c e.2) ∧
      max (pos c e.1) (pos c e.2) < max (pos c e'.1) (pos c e'.2)) := by decide +kernel

/- The edges of a page of a layer of the core, by the positions of their ends. -/
private def PageEdge (c p : Bool) (u w : ℕ) : Prop :=
  ∃ e ∈ corePage c p, u = pos c e.1 ∧ w = pos c e.2

private theorem PageEdge.not_cross (c p : Bool) (a b a' b' : ℕ)
    (h : PageEdge c p a b ∨ PageEdge c p b a) (h' : PageEdge c p a' b' ∨ PageEdge c p b' a')
    (h₁ : a < a') (h₂ : a' < b) (h₃ : b < b') : False := by
  obtain ⟨e, he, k⟩ : ∃ e ∈ corePage c p, a = pos c e.1 ∧ b = pos c e.2 ∨
      a = pos c e.2 ∧ b = pos c e.1 := by
    rcases h with ⟨e, he, k⟩ | ⟨e, he, k⟩
    · exact ⟨e, he, .inl k⟩
    · exact ⟨e, he, .inr ⟨k.2, k.1⟩⟩
  obtain ⟨e', he', k'⟩ : ∃ e ∈ corePage c p, a' = pos c e.1 ∧ b' = pos c e.2 ∨
      a' = pos c e.2 ∧ b' = pos c e.1 := by
    rcases h' with ⟨e, he, k⟩ | ⟨e, he, k⟩
    · exact ⟨e, he, .inl k⟩
    · exact ⟨e, he, .inr ⟨k.2, k.1⟩⟩
  exact pos_flat c p e he e' he' (by omega)

end Core

/-! ### The layers -/

section Layer

variable {n : ℕ} {E : List (ℕ × ℕ)} {g : ℕ × ℕ → Bool} {c : Bool}

/- The graph of the entries of colour `c`. -/
private abbrev layer (n : ℕ) (E : List (ℕ × ℕ)) (g : ℕ × ℕ → Bool) (c : Bool) :
    SimpleGraph (Fin n) := edgeGraph n (E.filter fun e => g e == c)

private theorem layer_adj {x y : Fin n} : (layer n E g c).Adj x y ↔ x ≠ y ∧
    (((x : ℕ), (y : ℕ)) ∈ E ∧ g (x, y) = c ∨ ((y : ℕ), (x : ℕ)) ∈ E ∧ g (y, x) = c) := by
  simp [edgeGraph, SimpleGraph.fromRel_adj, List.mem_filter]

/- An assignment of the positions of a list without repetition to two layers is a colouring of its
entries. -/
private theorem feasible_iff (hE : E.Nodup) : GraphThicknessFeasible (n, E, 2) ↔
    ∃ g : ℕ × ℕ → Bool, ∀ c, (layer n E g c).IsPlanar := by
  have key (g : ℕ × ℕ → Bool) (c : Fin 2) :
      edgeClass (n, E, 2) (fun j => finTwoEquiv.symm (g (E.get j))) c =
        E.filter fun e => g e == finTwoEquiv c := by
    conv_rhs => rw [← List.map_get_finRange E, List.filter_map]
    simp only [edgeClass]
    congr 1
    refine List.filter_congr fun j _ => ?_
    rw [Bool.eq_iff_iff]
    simp [Equiv.symm_apply_eq]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun e => if h : e ∈ E then finTwoEquiv (f ⟨E.idxOf e, List.idxOf_lt_length_iff.mpr h⟩)
      else false, fun c => ?_⟩
    have := key (fun e => if h : e ∈ E then
      finTwoEquiv (f ⟨E.idxOf e, List.idxOf_lt_length_iff.mpr h⟩) else false) (finTwoEquiv.symm c)
    rw [Equiv.apply_symm_apply] at this
    rw [layer, ← this]
    convert hf (finTwoEquiv.symm c) using 3
    funext j
    have hj : (⟨E.idxOf (E.get j), List.idxOf_lt_length_iff.mpr (E.get_mem j)⟩ :
        Fin E.length) = j := Fin.ext (by simpa using hE.idxOf_getElem j j.isLt)
    simp only [E.get_mem j, dite_true, hj, Equiv.symm_apply_apply]
  · rintro ⟨g, hg⟩
    refine ⟨fun j => finTwoEquiv.symm (g (E.get j)), fun c => ?_⟩
    rw [key]
    exact hg _

end Layer

/-! ### Labels are not joined outside the core -/

section Separation

variable {n : ℕ} {E : List (ℕ × ℕ)} {g : ℕ × ℕ → Bool} {c : Bool}

/- The vertices of the core. -/
private def coreU (n : ℕ) : Finset (Fin n) := Finset.univ.filter fun v => (v : ℕ) < 13

private theorem card_coreU (hn : 13 ≤ n) : (coreU n).card = 13 := by
  rw [coreU, Fin.card_filter_val_lt]
  omega

/- A planar graph on `n ≥ 3` vertices has at most `3 * n - 6` edges. -/
private theorem ncard_edgeSet_le {V : Type} [Finite V] {G : SimpleGraph V} (hG : G.IsPlanar)
    (hV : 3 ≤ Nat.card V) : G.edgeSet.ncard ≤ 3 * Nat.card V - 6 := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hV ⊢
  have h := (hG.degree_sum_bounds G hV).1
  rw [G.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset] at h
  omega

/- The entries of the core of colour `c` are different edges of layer `c` inside the core. -/
private theorem length_le (hn : 13 ≤ n) (hcore : ∀ e ∈ core, e ∈ E) :
    (core.filter fun e => g e == c).length ≤
      ((layer n E g c).induce (coreU n : Set (Fin n))).edgeSet.ncard := by
  classical
  have hm {e : ℕ × ℕ} (he : e ∈ (core.filter fun e => g e == c).toFinset) :
      e ∈ core ∧ g e = c := by simpa using he
  let v (x : ℕ) (hx : x < 13) : (coreU n : Set (Fin n)) :=
    ⟨⟨x, by omega⟩, by simpa [coreU] using hx⟩
  rw [← List.toFinset_card_of_nodup (core_nodup.filter _), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn
    (fun e => if h : e.2 < e.1 ∧ e.1 < 13 then s(v e.1 h.2, v e.2 (by omega))
      else s(v 0 (by omega), v 0 (by omega)))
    (fun e he => ?_) (fun e he e' he' h => ?_) (Set.toFinite _)
  · obtain ⟨hc, hg⟩ := hm he
    obtain ⟨h₁, h₂, -⟩ := core_lt e hc
    simp only [h₁, h₂, and_self, dite_true, SimpleGraph.mem_edgeSet, SimpleGraph.comap_adj,
      Function.Embedding.subtype_apply, v]
    rw [layer_adj]
    exact ⟨by simp only [ne_eq, Fin.mk.injEq]; omega, .inl ⟨hcore e hc, hg⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := core_lt e (hm he).1
    obtain ⟨h₁', h₂', -⟩ := core_lt e' (hm he').1
    simp only [h₁, h₂, h₁', h₂', and_self, dite_true, Sym2.eq_iff, v, Subtype.mk.injEq,
      Fin.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)

/- Both layers use all the edges that a planar graph allows inside the core. -/
private theorem saturated (hn : 13 ≤ n) (hcore : ∀ e ∈ core, e ∈ E)
    (hg : ∀ c, (layer n E g c).IsPlanar) (c : Bool) :
    3 * (coreU n).card - 6 ≤ ((layer n E g c).induce (coreU n : Set (Fin n))).edgeSet.ncard := by
  rw [card_coreU hn]
  have h (c : Bool) : (core.filter fun e => g e == c).length ≤ 33 := by
    refine (length_le hn hcore).trans ?_
    have := ncard_edgeSet_le (MetaMathlibExt.FiveColor.planar_of_injective_hom (hg c)
      (SimpleGraph.Embedding.induce (coreU n : Set (Fin n))).toHom Subtype.val_injective)
    simpa [card_coreU hn] using this
  have hl := (core.length_eq_length_filter_add fun e => g e == c)
  have h₁ := length_le (g := g) (c := c) hn hcore
  have h₂ := h (!c)
  have e : (core.filter fun e => !(g e == c)) = core.filter fun e => g e == !c :=
    List.filter_congr fun e _ => by cases g e <;> cases c <;> rfl
  rw [e, core_length] at hl
  omega

/- Some walk in layer `c` leads from `x` to the label `a`, with all its other vertices outside
the core. -/
private inductive Reach (E : List (ℕ × ℕ)) (g : ℕ × ℕ → Bool) (a : ℕ) (c : Bool) : ℕ → Prop
  | label {x} (h : (x, a) ∈ E) (hc : g (x, a) = c) (hx : 13 ≤ x) : Reach E g a c x
  | down {x y} (h : (x, y) ∈ E) (hc : g (x, y) = c) (hx : 13 ≤ x) (hy : Reach E g a c y) :
      Reach E g a c x
  | up {x y} (h : (y, x) ∈ E) (hc : g (y, x) = c) (hx : 13 ≤ x) (hy : Reach E g a c y) :
      Reach E g a c x

private theorem Reach.lt (hE : ∀ e ∈ E, e.2 < e.1 ∧ e.1 < n) {a x : ℕ} (h : Reach E g a c x) :
    x < n ∧ a < n := by
  induction h with
  | label h => exact ⟨(hE _ h).2, (hE _ h).1.trans (hE _ h).2⟩
  | down h _ _ _ ih => exact ⟨(hE _ h).2, ih.2⟩
  | up h _ _ _ ih => exact ⟨(hE _ h).1.trans (hE _ h).2, ih.2⟩

private theorem Reach.exists_walk (hE : ∀ e ∈ E, e.2 < e.1 ∧ e.1 < n) {a x : ℕ}
    (h : Reach E g a c x) (hx : x < n) (ha : a < n) :
    ∃ (y : Fin n) (q : (layer n E g c).Walk y ⟨x, hx⟩), (layer n E g c).Adj ⟨a, ha⟩ y ∧
      ∀ v ∈ q.support, 13 ≤ (v : ℕ) := by
  induction h with
  | @label x h hc h13 =>
    refine ⟨⟨x, hx⟩, .nil, layer_adj.mpr ⟨?_, .inr ⟨h, hc⟩⟩, by simpa using h13⟩
    have := (hE _ h).1
    simp only [ne_eq, Fin.mk.injEq]
    simp only at this
    omega
  | @down x y h hc h13 _ ih =>
    have hl := (hE _ h).1
    simp only at hl
    obtain ⟨z, q, hz, hq⟩ := ih (by omega)
    refine ⟨z, q.concat (layer_adj.mpr ⟨?_, .inr ⟨h, hc⟩⟩), hz, fun v hv => ?_⟩
    · simp only [ne_eq, Fin.mk.injEq]
      omega
    · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hq v hv
      · exact h13
  | @up x y h hc h13 _ ih =>
    have hl := hE _ h
    simp only at hl
    obtain ⟨z, q, hz, hq⟩ := ih hl.2
    refine ⟨z, q.concat (layer_adj.mpr ⟨?_, .inl ⟨h, hc⟩⟩), hz, fun v hv => ?_⟩
    · simp only [ne_eq, Fin.mk.injEq]
      omega
    · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hq v hv
      · exact h13

/- In a planar layer, a vertex outside the core is joined to at most one label. -/
private theorem Reach.unique (hn : 13 ≤ n) (hcore : ∀ e ∈ core, e ∈ E)
    (hE : ∀ e ∈ E, e.2 < e.1 ∧ e.1 < n ∧ 4 ≤ e.1) (hg : ∀ c, (layer n E g c).IsPlanar)
    {a b x : ℕ} (ha : a < 4) (hb : b < 4) (h : Reach E g a c x) (h' : Reach E g b c x) :
    a = b := by
  by_contra hab
  have hE' : ∀ e ∈ E, e.2 < e.1 ∧ e.1 < n := fun e he => ⟨(hE e he).1, (hE e he).2.1⟩
  obtain ⟨hx, han⟩ := h.lt hE'
  obtain ⟨-, hbn⟩ := h'.lt hE'
  obtain ⟨y, q, hy, hq⟩ := h.exists_walk hE' hx han
  obtain ⟨z, p, hz, hp⟩ := h'.exists_walk hE' hx hbn
  refine GraphThickness.lemmaX (hg c) (coreU n) (by rw [card_coreU hn]; omega)
    (saturated hn hcore hg c) (a := ⟨a, han⟩) (b := ⟨b, hbn⟩) (by simp [coreU]; omega)
    (by simp [coreU]; omega) (by simpa using hab) ?_ hy ((q.append p.reverse).concat hz.symm) ?_
  · rw [layer_adj]
    rintro ⟨-, ⟨k, -⟩ | ⟨k, -⟩⟩
    · have := (hE _ k).2.2
      simp only at this
      omega
    · have := (hE _ k).2.2
      simp only at this
      omega
  · intro v hv hvb
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hv
    have : 13 ≤ (v : ℕ) := by
      rcases hv with hv | rfl
      · rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp hv with hv | hv
        · exact hq v hv
        · exact hp v (by simpa using hv)
      · exact absurd rfl hvb
    simp only [coreU, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

end Separation

/-! ### The graph of a formula -/

section Gadget

/- The label after `k` among `0`, `1`, `2`, in cyclic order. -/
private def next (k : ℕ) : ℕ := (k + 1) % 3

/- With `m` clauses: the centre of clause `j`, and the link and the port of occurrence `o`. -/
private def centre (j : ℕ) : ℕ := 13 + j

private def link (m o : ℕ) : ℕ := 13 + m + o

private def port (m o : ℕ) : ℕ := 13 + 4 * m + o

/- The second label of the link of occurrence `o`, whose sign is `s o`. -/
private def signLabel (s : ℕ → Bool) (o : ℕ) : ℕ := if s o then next (o % 3) else o % 3

/- The edges that occurrence `o` adds; `r o` is the first occurrence of its variable. -/
private def gadget (m : ℕ) (s : ℕ → Bool) (r : ℕ → ℕ) (o : ℕ) : List (ℕ × ℕ) :=
  [(link m o, 3), (link m o, signLabel s o), (port m o, o % 3), (port m o, next (o % 3)),
    (port m o, link m o), (port m o, centre (o / 3))] ++
    if r o = o then [] else [(link m o, link m (r o))]

private def graph (m : ℕ) (s : ℕ → Bool) (r : ℕ → ℕ) : List (ℕ × ℕ) :=
  core ++ (List.range (3 * m)).flatMap (gadget m s r)

variable {m : ℕ} {s : ℕ → Bool} {r : ℕ → ℕ} {o : ℕ} {e : ℕ × ℕ}

private theorem next_lt (k : ℕ) : next k < 3 := Nat.mod_lt _ (by norm_num)

private theorem next_ne (o : ℕ) : next (o % 3) ≠ o % 3 := by unfold next; omega

private theorem signLabel_lt (s : ℕ → Bool) (o : ℕ) : signLabel s o < 3 := by
  unfold signLabel next
  split_ifs <;> omega

private theorem mem_gadget : e ∈ gadget m s r o ↔
    e = (link m o, 3) ∨ e = (link m o, signLabel s o) ∨ e = (port m o, o % 3) ∨
      e = (port m o, next (o % 3)) ∨ e = (port m o, link m o) ∨ e = (port m o, centre (o / 3)) ∨
      r o ≠ o ∧ e = (link m o, link m (r o)) := by
  unfold gadget
  split_ifs with h <;> simp [h]

private theorem mem_graph : e ∈ graph m s r ↔ e ∈ core ∨ ∃ o < 3 * m, e ∈ gadget m s r o := by
  simp [graph]

private theorem mem_of_gadget (ho : o < 3 * m) (h : e ∈ gadget m s r o) : e ∈ graph m s r :=
  mem_graph.mpr (.inr ⟨o, ho, h⟩)

private theorem graph_lt (hr : ∀ o < 3 * m, r o ≤ o) :
    ∀ e ∈ graph m s r, e.2 < e.1 ∧ e.1 < 13 + 7 * m ∧ 4 ≤ e.1 := by
  intro e he
  rcases mem_graph.mp he with h | ⟨o, ho, h⟩
  · have := core_lt e h
    omega
  · have h₁ := signLabel_lt s o
    have h₂ := next_lt (o % 3)
    have h₃ := hr o ho
    rcases mem_gadget.mp h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hne, rfl⟩ <;>
      simp only [link, port, centre] <;> omega

private theorem fst_gadget (h : e ∈ gadget m s r o) : e.1 = link m o ∨ e.1 = port m o := by
  rcases mem_gadget.mp h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨-, rfl⟩ <;> simp

private theorem graph_nodup (hr : ∀ o < 3 * m, r o ≤ o) : (graph m s r).Nodup := by
  refine List.nodup_append.mpr ⟨core_nodup, List.nodup_flatMap.mpr ⟨fun o ho => ?_, ?_⟩, ?_⟩
  · have h₁ := signLabel_lt s o
    have h₂ := next_lt (o % 3)
    have h₃ := next_ne o
    rw [List.mem_range] at ho
    have h₄ := hr o ho
    unfold gadget link port centre
    split_ifs <;> simp only [List.append_nil, List.cons_append, List.nil_append, List.nodup_cons,
      List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] <;> omega
  · refine (List.pairwise_lt_range (n := 3 * m)).imp_of_mem fun {o o'} ho ho' hlt => ?_
    rw [List.mem_range] at ho ho'
    rw [Function.onFun, List.disjoint_left]
    intro e he he'
    have h₁ := fst_gadget he
    have h₂ := fst_gadget he'
    unfold link port at h₁ h₂
    omega
  · intro e he e' he' heq
    subst heq
    obtain ⟨o, -, h⟩ := List.mem_flatMap.mp he'
    have h₁ := fst_gadget h
    have h₂ := core_lt e he
    unfold link port at h₁
    omega

end Gadget

/-! ### Labels -/

section Label

/- The truth value of occurrence `o`, for the value `a o` of its variable and the sign `s o`. -/
private def truth (a s : ℕ → Bool) (o : ℕ) : Bool := a o == s o

/- The truth values in clause `j` are not all equal. -/
private def Mixed (t : ℕ → Bool) (j : ℕ) : Prop :=
  ¬ (t (3 * j) = t (3 * j + 1) ∧ t (3 * j + 1) = t (3 * j + 2))

/- The label of the link of occurrence `o` in layer `c`, for the values `a`. -/
private def linkLabel (a s : ℕ → Bool) (c : Bool) (o : ℕ) : ℕ :=
  if c = a o then 3 else signLabel s o

/- The label of the port of occurrence `o` in layer `c`, for the truth values `t`. -/
private def portLabel (t : ℕ → Bool) (c : Bool) (o : ℕ) : ℕ :=
  if c = t o then o % 3 else next (o % 3)

private theorem linkLabel_lt (a s : ℕ → Bool) (c : Bool) (o : ℕ) : linkLabel a s c o < 4 := by
  have := signLabel_lt s o
  unfold linkLabel
  split_ifs <;> omega

private theorem portLabel_lt (t : ℕ → Bool) (c : Bool) (o : ℕ) : portLabel t c o < 3 := by
  have := next_lt (o % 3)
  unfold portLabel
  split_ifs <;> omega

end Label

/-! ### Two planar layers give a not-all-equal assignment -/

section Sound

/- Two planar layers of the graph: the edge `e` lies in layer `g e`. -/
private structure Split (m : ℕ) (s : ℕ → Bool) (r : ℕ → ℕ) (g : ℕ × ℕ → Bool) : Prop where
  first_le : ∀ o < 3 * m, r o ≤ o
  planar : ∀ c, (layer (13 + 7 * m) (graph m s r) g c).IsPlanar

/- The value of an occurrence: the layer in which its link is joined to the label `3`. -/
private def value (m : ℕ) (g : ℕ × ℕ → Bool) (o : ℕ) : Bool := g (link m o, 3)

variable {m : ℕ} {s : ℕ → Bool} {r : ℕ → ℕ} {g : ℕ × ℕ → Bool} {c : Bool} {o x : ℕ}

private theorem Split.unique (h : Split m s r g) {k l : ℕ} (hk : k < 4) (hl : l < 4)
    (h₁ : Reach (graph m s r) g k c x) (h₂ : Reach (graph m s r) g l c x) : k = l :=
  Reach.unique (by omega) (fun _ he => mem_graph.mpr (.inl he)) (graph_lt h.first_le) h.planar
    hk hl h₁ h₂

/- A vertex outside the core joined to two labels has one of them in each layer. -/
private theorem Split.two (h : Split m s r g) {k l : ℕ} (hx : 13 ≤ x) (hk : k < 4) (hl : l < 4)
    (hne : k ≠ l) (h₁ : (x, k) ∈ graph m s r) (h₂ : (x, l) ∈ graph m s r) (c : Bool) :
    Reach (graph m s r) g (if c = g (x, k) then k else l) c x := by
  split_ifs with hc
  · exact .label h₁ hc.symm hx
  · refine .label h₂ (Decidable.byContradiction fun hc' => ?_) hx
    have : g (x, l) = g (x, k) := by
      rw [Bool.eq_not.mpr hc', Bool.eq_not.mpr hc, Bool.not_not]
    exact hne (h.unique hk hl (.label h₁ rfl hx) (.label h₂ this hx))

private theorem Split.reach_link (h : Split m s r g) (ho : o < 3 * m) (c : Bool) :
    Reach (graph m s r) g (linkLabel (value m g) s c o) c (link m o) := by
  have := signLabel_lt s o
  exact h.two (by unfold link; omega) (by omega) (by omega) (by omega)
    (mem_of_gadget ho (mem_gadget.mpr (by simp))) (mem_of_gadget ho (mem_gadget.mpr (by simp))) c

/- The port of an occurrence has the label of its place in the layer given by the truth value, and
the next label in the other layer. -/
private theorem Split.reach_port (h : Split m s r g) (ho : o < 3 * m) (c : Bool) :
    Reach (graph m s r) g (portLabel (truth (value m g) s) c o) c (port m o) := by
  have h13 : 13 ≤ port m o := by unfold port; omega
  have hn := next_lt (o % 3)
  have hne := next_ne o
  have hs := signLabel_lt s o
  have hm : (port m o, link m o) ∈ graph m s r := mem_of_gadget ho (mem_gadget.mpr (by simp))
  have hp := h.two h13 (by omega) (by omega) hne.symm
    (mem_of_gadget ho (mem_gadget.mpr (by simp))) (mem_of_gadget ho (mem_gadget.mpr (by simp)))
  -- The port and the link of the occurrence have the same label in the layer of their edge.
  have hl := h.unique (by split_ifs <;> omega) (linkLabel_lt _ _ _ _) (hp (g (port m o, link m o)))
    (.down hm rfl h13 (h.reach_link ho _))
  have key : g (port m o, o % 3) = truth (value m g) s o := by
    unfold linkLabel signLabel at hl
    unfold signLabel at hs
    unfold truth
    generalize g (port m o, link m o) = d at hl
    generalize g (port m o, o % 3) = b at *
    generalize value m g o = v at *
    generalize s o = w at *
    cases b <;> cases d <;> cases v <;> cases w <;> simp at hl hs ⊢ <;> omega
  have := hp c
  rwa [key] at this

/- The occurrences of a variable have the same value. -/
private theorem Split.value_eq (h : Split m s r g) (ho : o < 3 * m) :
    value m g (r o) = value m g o := by
  by_cases hne : r o = o
  · rw [hne]
  have hm : (link m o, link m (r o)) ∈ graph m s r :=
    mem_of_gadget ho (mem_gadget.mpr (by simp [hne]))
  have hl := h.unique (linkLabel_lt _ _ _ _) (linkLabel_lt _ _ _ _) (h.reach_link ho _)
    (.down hm rfl (by unfold link; omega) (h.reach_link ((h.first_le o ho).trans_lt ho) _))
  have h₁ := signLabel_lt s o
  have h₂ := signLabel_lt s (r o)
  unfold linkLabel at hl
  generalize g (link m o, link m (r o)) = d at hl
  generalize value m g o = v at *
  generalize value m g (r o) = v' at *
  cases d <;> cases v <;> cases v' <;> simp at hl ⊢ <;> omega

/- The truth values in a clause are not all equal: two of the three edges at the centre of the
clause lie in one layer, and in that layer the centre has the labels of two ports. -/
private theorem Split.mixed (h : Split m s r g) {j : ℕ} (hj : j < m) :
    Mixed (truth (value m g) s) j := by
  rintro ⟨h₁, h₂⟩
  have hcen (k : ℕ) (hk : k < 3) : ∃ c, Reach (graph m s r) g
      (portLabel (truth (value m g) s) c (3 * j + k)) c (centre j) := by
    have hm : (port m (3 * j + k), centre j) ∈ graph m s r :=
      mem_of_gadget (o := 3 * j + k) (by omega)
        (mem_gadget.mpr (by simp [show (3 * j + k) / 3 = j by omega]))
    exact ⟨_, .up hm rfl (by unfold centre; omega) (h.reach_port (by omega) _)⟩
  obtain ⟨c₀, q₀⟩ := hcen 0 (by omega)
  obtain ⟨c₁, q₁⟩ := hcen 1 (by omega)
  obtain ⟨c₂, q₂⟩ := hcen 2 (by omega)
  generalize truth (value m g) s = t at *
  have hne {k l : ℕ} {c : Bool} (hk : k < l) (hl : l < 3) (ht : t (3 * j + k) = t (3 * j + l))
      (h₁ : Reach (graph m s r) g (portLabel t c (3 * j + k)) c (centre j))
      (h₂ : Reach (graph m s r) g (portLabel t c (3 * j + l)) c (centre j)) : False := by
    have := h.unique ((portLabel_lt _ _ _).trans (by omega)) ((portLabel_lt _ _ _).trans (by omega))
      h₁ h₂
    unfold portLabel next at this
    rw [ht] at this
    split_ifs at this <;> omega
  have : c₀ = c₁ ∨ c₁ = c₂ ∨ c₀ = c₂ := by cases c₀ <;> cases c₁ <;> cases c₂ <;> simp
  rcases this with rfl | rfl | rfl
  · exact hne (by omega) (by omega) h₁ q₀ q₁
  · exact hne (by omega) (by omega) h₂ q₁ q₂
  · exact hne (by omega) (by omega) (h₁.trans h₂) q₀ q₂

end Sound

/-! ### Two planar layers for a not-all-equal assignment -/

section Complete

/- The vertices by kind: those of the core, the centres, the links and the ports. -/
private inductive Vert
  | core (x : ℕ)
  | centre (j : ℕ)
  | link (o : ℕ)
  | port (o : ℕ)

/- The kind of a vertex, for `m` clauses. -/
private def kind (m x : ℕ) : Vert :=
  if x < 13 then .core x
  else if x < 13 + m then .centre (x - 13)
  else if x < 13 + 4 * m then .link (x - (13 + m))
  else .port (x - (13 + 4 * m))

/- The place in clause `j` whose truth value differs from the other two. -/
private def lone (t : ℕ → Bool) (j : ℕ) : ℕ :=
  if t (3 * j + 1) = t (3 * j + 2) then 0 else if t (3 * j) = t (3 * j + 2) then 1 else 2

/- The label of a vertex in layer `c`, for the values `a` of the occurrences and their signs `s`. A
vertex of the core stands for itself, and a centre has the labels of the port at the lone place. -/
private def label (a s : ℕ → Bool) (c : Bool) : Vert → ℕ
  | .core x => x
  | .centre j => portLabel (truth a s) c (3 * j + lone (truth a s) j)
  | .link o => linkLabel a s c o
  | .port o => portLabel (truth a s) c o

/- The layer of an edge. Outside the core, it is one in which both ends have the same label. -/
private def colour (m : ℕ) (a s : ℕ → Bool) (e : ℕ × ℕ) : Bool :=
  match kind m e.1, kind m e.2 with
  | .core _, _ => decide (e ∈ coreLayer true)
  | .link o, .link _ => a o
  | v, w => decide (label a s true v = label a s true w)

/- The group of a vertex in layer `c`: a group for each variable, with an odd number, and one for
each clause, with an even number. -/
private def group (a : ℕ → Bool) (r : ℕ → ℕ) (c : Bool) : Vert → ℕ
  | .core _ => 0
  | .centre j => 2 * j + 2
  | .link o => if c = a o then 2 * r o + 1 else 2 * (o / 3) + 2
  | .port o => 2 * (o / 3) + 2

/- One of three numbers: for the place `k₀`, the next one and the last one. -/
private def pick (k₀ k x y z : ℕ) : ℕ := if k = k₀ then x else if k = next k₀ then y else z

/- The rank of a vertex in its group. In the group of a clause, the link and the port at the lone
place come first, then the centre, then the port and the link at each of the other two places. -/
private def rank (a s : ℕ → Bool) (c : Bool) : Vert → ℕ
  | .core _ => 0
  | .centre _ => 3
  | .link o => if c = a o then o else pick (lone (truth a s) (o / 3)) (o % 3) 1 5 7
  | .port o => pick (lone (truth a s) (o / 3)) (o % 3) 2 4 6

/- The key of a vertex in layer `c`: its label is its anchor. -/
private def key (a s : ℕ → Bool) (r : ℕ → ℕ) (c : Bool) (v : Vert) : Key :=
  mk (pos c (label a s c v)) (group a r c v) (rank a s c v)

variable {m : ℕ} {a s : ℕ → Bool} {r : ℕ → ℕ} {c : Bool} {o : ℕ}

private theorem kind_injective (m : ℕ) : Function.Injective (kind m) := by
  intro x y h
  unfold kind at h
  split_ifs at h <;> simp only [Vert.core.injEq, Vert.centre.injEq, Vert.link.injEq,
    Vert.port.injEq] at h <;> omega

private theorem kind_core {x : ℕ} (hx : x < 13) : kind m x = .core x := by simp [kind, hx]

private theorem kind_centre {j : ℕ} (hj : j < m) : kind m (centre j) = .centre j := by
  simp [kind, centre, hj]

private theorem kind_link (ho : o < 3 * m) : kind m (link m o) = .link o := by
  unfold kind link
  split_ifs <;> first | omega | (congr 1; omega)

private theorem kind_port : kind m (port m o) = .port o := by
  unfold kind port
  split_ifs <;> first | omega | (congr 1; omega)

private theorem lone_lt (t : ℕ → Bool) (j : ℕ) : lone t j < 3 := by
  unfold lone
  split_ifs <;> omega

/- When the truth values of a clause are not all equal, each port has the same label as the port at
the lone place in some layer. -/
private theorem exists_portLabel_eq {t : ℕ → Bool} (h : Mixed t (o / 3)) :
    ∃ c, portLabel t c o = portLabel t c (3 * (o / 3) + lone t (o / 3)) := by
  have ho : o = 3 * (o / 3) + o % 3 := by omega
  have hk : o % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize o / 3 = j at *
  generalize o % 3 = k at *
  subst ho
  unfold Mixed at h
  unfold portLabel lone
  have hd (k : ℕ) (hk : k < 3) : (3 * j + k) % 3 = k := by omega
  have d₀ := hd 0 (by omega)
  have d₁ := hd 1 (by omega)
  have d₂ := hd 2 (by omega)
  rw [Nat.add_zero] at d₀
  interval_cases k <;> cases h₀ : t (3 * j) <;> cases h₁ : t (3 * j + 1) <;>
    cases h₂ : t (3 * j + 2) <;> simp_all [next]

/- Outside the core, the ends of an edge have the same label in its layer. -/
private theorem label_eq (hr : ∀ o < 3 * m, r o ≤ o ∧ a (r o) = a o)
    (ht : ∀ j < m, Mixed (truth a s) j) (ho : o < 3 * m) {e : ℕ × ℕ} (he : e ∈ gadget m s r o)
    (hc : colour m a s e = c) : label a s c (kind m e.1) = label a s c (kind m e.2) := by
  -- It is enough that the labels agree in some layer.
  have key {v w : Vert} (h : ∃ c, label a s c v = label a s c w)
      (hc : decide (label a s true v = label a s true w) = c) : label a s c v = label a s c w := by
    cases c
    · obtain ⟨_ | _, h⟩ := h
      · exact h
      · exact absurd h (of_decide_eq_false hc)
    · exact of_decide_eq_true hc
  have hl := signLabel_lt s o
  have hn := next_lt (o % 3)
  rcases mem_gadget.mp he with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hne, rfl⟩ <;>
    unfold colour at hc
  · rw [kind_link ho, kind_core (by omega)] at hc ⊢
    exact key ⟨a o, by simp [label, linkLabel]⟩ hc
  · rw [kind_link ho, kind_core (by omega)] at hc ⊢
    exact key ⟨!a o, by simp [label, linkLabel]⟩ hc
  · rw [kind_port, kind_core (by omega)] at hc ⊢
    exact key ⟨truth a s o, by simp [label, portLabel]⟩ hc
  · rw [kind_port, kind_core (by omega)] at hc ⊢
    exact key ⟨!truth a s o, by simp [label, portLabel]⟩ hc
  · rw [kind_port, kind_link ho] at hc ⊢
    refine key ⟨!a o, ?_⟩ hc
    cases h₁ : a o <;> cases h₂ : s o <;>
      simp [label, portLabel, linkLabel, signLabel, truth, h₁, h₂]
  · rw [kind_port, kind_centre (by omega)] at hc ⊢
    exact key (exists_portLabel_eq (ht _ (by omega))) hc
  · obtain ⟨h₁, h₂⟩ := hr o ho
    rw [kind_link ho, kind_link (h₁.trans_lt ho)] at hc ⊢
    simp only at hc
    simp [label, linkLabel, h₂, hc]

/- Every edge fits a page of its assigned layer. -/
private theorem fits (hr : ∀ o < 3 * m, r o ≤ o ∧ r (r o) = r o ∧ a (r o) = a o)
    (ht : ∀ j < m, Mixed (truth a s) j) {e : ℕ × ℕ} (he : e ∈ graph m s r)
    (hc : colour m a s e = c) :
    ∃ p, Fits (PageEdge c) p (key a s r c (kind m e.1)) (key a s r c (kind m e.2)) ∨
      Fits (PageEdge c) p (key a s r c (kind m e.2)) (key a s r c (kind m e.1)) := by
  rcases mem_graph.mp he with h | ⟨o, ho, h⟩
  · have hl := core_lt e h
    unfold colour at hc
    rw [kind_core hl.2.1, kind_core (by omega)] at hc ⊢
    simp only at hc
    have : e ∈ coreLayer c := by
      cases c
      · exact (List.mem_append.mp h).resolve_right (of_decide_eq_false hc)
      · exact of_decide_eq_true hc
    rcases List.mem_append.mp this with h | h
    · exact ⟨false, .inl (.core ⟨e, h, rfl, rfl⟩)⟩
    · exact ⟨true, .inl (.core ⟨e, h, rfl, rfl⟩)⟩
  have hL := label_eq (fun o ho => ⟨(hr o ho).1, (hr o ho).2.2⟩) ht ho h hc
  have hl := signLabel_lt s o
  have hn := next_lt (o % 3)
  -- An edge to a label goes to the anchor of its other end.
  have anchor {v : Vert} {x b : ℕ} (hb : group a r c v = b + 1)
      (h : label a s c v = label a s c (.core x)) :
      ∃ p, Fits (PageEdge c) p (key a s r c v) (key a s r c (.core x)) ∨
        Fits (PageEdge c) p (key a s r c (.core x)) (key a s r c v) := by
    refine ⟨false, .inl ?_⟩
    simp only [key, h, hb]
    exact .anchor
  obtain ⟨b, hb⟩ : ∃ b, group a r c (.link o) = b + 1 :=
    Nat.exists_eq_add_one.mpr (by simp only [group]; split_ifs <;> omega)
  rcases mem_gadget.mp h with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hne, rfl⟩
  · rw [kind_link ho, kind_core (by omega)] at hL ⊢
    exact anchor hb hL
  · rw [kind_link ho, kind_core (by omega)] at hL ⊢
    exact anchor hb hL
  · rw [kind_port, kind_core (by omega)] at hL ⊢
    exact anchor (b := 2 * (o / 3) + 1) rfl hL
  · rw [kind_port, kind_core (by omega)] at hL ⊢
    exact anchor (b := 2 * (o / 3) + 1) rfl hL
  · -- The port and the link of an occurrence.
    rw [kind_port, kind_link ho] at hL ⊢
    have hca : c ≠ a o := fun h => by
      have := portLabel_lt (truth a s) c o
      simp only [label, linkLabel, h, ite_true] at hL this
      omega
    simp only [key, hL, group, rank, hca, ite_false, pick]
    split_ifs
    · exact ⟨true, .inr .next⟩
    · exact ⟨true, .inl .next⟩
    · exact ⟨true, .inl .next⟩
  · -- The port of an occurrence and the centre of its clause.
    rw [kind_port, kind_centre (by omega)] at hL ⊢
    simp only [key, hL, group, rank, pick]
    split_ifs
    · exact ⟨true, .inl .next⟩
    · exact ⟨true, .inr .next⟩
    · exact ⟨true, .inr .skip⟩
  · -- The links of an occurrence and of the first occurrence of its variable.
    obtain ⟨h₁, h₂, h₃⟩ := hr o ho
    unfold colour at hc
    rw [kind_link ho, kind_link (h₁.trans_lt ho)] at hc ⊢
    simp only at hc
    simp only [key, label, linkLabel, group, rank, h₂, h₃, hc, ite_true]
    exact ⟨true, .inl (.star (by omega))⟩

/- Different vertices have different keys: the group and the rank determine a vertex outside the
core, and the position on the spine distinguishes the vertices of the core. -/
private theorem key_inj {v w : Vert} (hv : ∀ x, v = .core x → x < 13)
    (hw : ∀ x, w = .core x → x < 13) (h : key a s r c v = key a s r c w) : v = w := by
  obtain ⟨h₁, h₂, h₃⟩ := mk_inj.mp h
  have hlone (o o' : ℕ) (e : o / 3 = o' / 3) :
      lone (truth a s) (o / 3) = lone (truth a s) (o' / 3) := by rw [e]
  have hlt := lone_lt (truth a s)
  unfold rank pick next at h₃
  unfold group at h₂
  rcases v with x | j | o | o <;> rcases w with y | i | p | p <;>
    simp only [Vert.core.injEq, Vert.centre.injEq, Vert.link.injEq, Vert.port.injEq,
      reduceCtorEq] at h₂ h₃ ⊢
  · exact pos_inj c x (hv x rfl) y (hw y rfl) h₁
  all_goals first
    | omega
    | (split_ifs at h₂ h₃ <;> omega)
    | (have := hlone o p
       have := hlt (o / 3)
       split_ifs at h₂ h₃ <;> omega)

/- Values of the variables that make the truth values of every clause not all equal give two planar
layers. -/
private theorem complete (hr : ∀ o < 3 * m, r o ≤ o ∧ r (r o) = r o ∧ a (r o) = a o)
    (ht : ∀ j < m, Mixed (truth a s) j) (c : Bool) :
    (layer (13 + 7 * m) (graph m s r) (colour m a s) c).IsPlanar := by
  have hcore (x y : ℕ) (h : kind m x = .core y) : y < 13 := by
    unfold kind at h
    split_ifs at h with hx
    exact Vert.core.inj h ▸ hx
  refine planar_of_key (κ := fun x => key a s r c (kind m x))
    (fun x y h => Fin.ext (kind_injective m (key_inj (hcore x) (hcore y) h)))
    (fun p x y => Fits (PageEdge c) p (key a s r c (kind m x)) (key a s r c (kind m y)) ∨
      Fits (PageEdge c) p (key a s r c (kind m y)) (key a s r c (kind m x)))
    (fun x y h => ?_) (fun p x y h => h.symm)
    (fun p x y z w h h' => Fits.not_cross (PageEdge.not_cross c) h h')
  rcases (layer_adj.mp h).2 with ⟨h, hc⟩ | ⟨h, hc⟩
  · exact fits hr ht h hc
  · obtain ⟨p, hp⟩ := fits hr ht h hc
    exact ⟨p, hp.symm⟩

end Complete

/-! ### From not-all-equal satisfiability -/

section Formula

open Cslib.Logic.LegacyPL
open NaeThreeSat (NaeThreeSatFeasible)

/- The literal at occurrence `o` of a formula, read clause by clause. -/
private def literal (φ : CNF) (o : ℕ) : ℕ × Bool := φ.flatten.getD o (0, false)

/- The sign of occurrence `o`. -/
private def sign (φ : CNF) (o : ℕ) : Bool := (literal φ o).2

/- The first occurrence of the variable of occurrence `o`. -/
private def first (φ : CNF) (o : ℕ) : ℕ := (φ.flatten.map Prod.fst).idxOf (literal φ o).1

private theorem length_flatten {φ : CNF} (h : ∀ c ∈ φ, c.length = 3) :
    φ.flatten.length = 3 * φ.length := by
  simp [List.length_flatten, List.map_eq_replicate_iff.mpr h, mul_comm]

/- The literals of clause `j` are the occurrences `3 * j`, `3 * j + 1` and `3 * j + 2`. -/
private theorem clause_eq {φ : CNF} (h : ∀ c ∈ φ, c.length = 3) {j : ℕ} (hj : j < φ.length) :
    φ[j] = [literal φ (3 * j), literal φ (3 * j + 1), literal φ (3 * j + 2)] := by
  induction φ generalizing j with
  | nil => simp at hj
  | cons d φ ih =>
    obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp (h d List.mem_cons_self)
    cases j with
    | zero => simp [literal]
    | succ j =>
      have := ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) (Nat.lt_of_succ_lt_succ hj)
      rw [List.getElem_cons_succ, this]
      simp only [literal, List.flatten_cons, List.cons_append, List.nil_append, Nat.mul_succ]
      rfl

private theorem first_spec {φ : CNF} {o : ℕ} (ho : o < φ.flatten.length) :
    first φ o ≤ o ∧ (literal φ (first φ o)).1 = (literal φ o).1 := by
  have hV : o < (φ.flatten.map Prod.fst).length := by rwa [List.length_map]
  have hx : (literal φ o).1 = (φ.flatten.map Prod.fst)[o] := by
    rw [literal, List.getD_eq_getElem _ _ ho, List.getElem_map]
  have hle : first φ o ≤ o := by
    by_contra hlt
    have := List.not_of_lt_findIdx (p := (· == (literal φ o).1)) (not_le.mp hlt)
    simp [hx] at this
  refine ⟨hle, ?_⟩
  have hi : first φ o < (φ.flatten.map Prod.fst).length := hle.trans_lt hV
  have : (φ.flatten.map Prod.fst)[first φ o] = (literal φ o).1 := List.getElem_idxOf hi
  rw [List.getElem_map] at this
  rwa [literal, List.getD_eq_getElem _ _ (by rwa [List.length_map] at hi)]

private theorem first_first {φ : CNF} {o : ℕ} (ho : o < φ.flatten.length) :
    first φ (first φ o) = first φ o := by
  conv_lhs => rw [first, (first_spec ho).2]
  rfl

/- Not-all-equal satisfiability in terms of the values of the occurrences. -/
private theorem nae_iff {n : ℕ} {φ : CNF} (h : NaeThreeSat.WellFormed (n, φ)) :
    NaeThreeSatFeasible (n, φ) ↔ ∃ a : ℕ → Bool,
      (∀ o < 3 * φ.length, a (first φ o) = a o) ∧
        ∀ j < φ.length, Mixed (truth a (sign φ)) j := by
  have h3 : ∀ c ∈ φ, c.length = 3 := fun c hc => (h c hc).1
  have hlen := length_flatten h3
  -- One clause, for an assignment `v` that agrees with `a` on its literals.
  have key (v a : ℕ → Bool) (j : ℕ) (hj : j < φ.length)
      (hv : ∀ k < 3, v (literal φ (3 * j + k)).1 = a (3 * j + k)) :
      (CNFClause.Satisfies v φ[j] ∧ ∃ l ∈ φ[j], ¬ CNFLiteral.Satisfies v l) ↔
        Mixed (truth a (sign φ)) j := by
    have h₀ := hv 0 (by omega)
    have h₁ := hv 1 (by omega)
    have h₂ := hv 2 (by omega)
    rw [Nat.add_zero] at h₀
    rw [clause_eq h3 hj]
    simp only [CNFClause.satisfies_def, CNFLiteral.satisfies_def, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, h₀, h₁, h₂, Mixed, truth, sign]
    generalize a (3 * j) = a₀, a (3 * j + 1) = a₁, a (3 * j + 2) = a₂, (literal φ (3 * j)).2 = s₀,
      (literal φ (3 * j + 1)).2 = s₁, (literal φ (3 * j + 2)).2 = s₂
    revert a₀ a₁ a₂ s₀ s₁ s₂
    decide
  constructor
  · rintro ⟨as, -, hs⟩
    refine ⟨fun o => as.getD (literal φ o).1 false, fun o ho => ?_, fun j hj => ?_⟩
    · simp only [(first_spec (hlen ▸ ho)).2]
    · exact (key (fun x => as.getD x false) _ j hj fun k _ => rfl).mp (hs _ (List.getElem_mem hj))
  · rintro ⟨a, ha, hs⟩
    let v : ℕ → Bool := fun x => a ((φ.flatten.map Prod.fst).idxOf x)
    refine ⟨(List.range n).map v, by simp, fun c hc => ?_⟩
    change c ∈ φ at hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    refine (key _ a j hj fun k hk => ?_).mpr (hs j hj)
    have hl : (literal φ (3 * j + k)).1 < n := by
      refine (h _ hc).2 _ ?_
      rw [clause_eq h3 hj]
      interval_cases k <;> simp
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map, List.getElem_range]
    exact ha (3 * j + k) (by omega)

/- The instance map. A formula that is not well-formed goes to a loop, which is not simple. -/
private def redInst (i : ℕ × CNF) : GraphThicknessTwoInstance :=
  if i.2.all fun c => decide (c.length = 3) && c.all fun l => decide (l.1 < i.1) then
    (13 + 7 * i.2.length, core ++ (List.range i.2.flatten.length).flatMap
      (gadget i.2.length (sign i.2) (first i.2)))
  else (0, [(0, 0)])

private theorem not_wellFormed : ¬ GraphThickness.WellFormed (withBound (0, [(0, 0)])) := by
  rintro ⟨⟨-, h⟩, -⟩
  exact absurd (h (0, 0) (by simp [withBound])).1 (by simp [withBound])

/- The instance map preserves the answer. -/
private theorem redInst_iff (i : ℕ × CNF) :
    (NaeThreeSat.WellFormed i ∧ NaeThreeSatFeasible i) ↔
      (GraphThickness.WellFormed (withBound (redInst i)) ∧
        GraphThicknessFeasible (withBound (redInst i))) := by
  obtain ⟨n, φ⟩ := i
  have hw : (φ.all fun c => decide (c.length = 3) && c.all fun l => decide (l.1 < n)) = true ↔
      NaeThreeSat.WellFormed (n, φ) := by
    simp [NaeThreeSat.WellFormed]
  by_cases h : NaeThreeSat.WellFormed (n, φ)
  · have hlen := length_flatten fun c hc => (h c hc).1
    have hr : ∀ o < 3 * φ.length, first φ o ≤ o := fun o ho => (first_spec (hlen ▸ ho)).1
    have hred : withBound (redInst (n, φ)) =
        (13 + 7 * φ.length, graph φ.length (sign φ) (first φ), 2) := by
      simp only [redInst, hw.mpr h, ite_true, withBound, hlen, graph]
    have hwf : GraphThickness.WellFormed
        (13 + 7 * φ.length, graph φ.length (sign φ) (first φ), 2) := by
      refine ⟨⟨graph_nodup hr, fun e he => ?_⟩, by norm_num⟩
      have h₁ := graph_lt hr e he
      refine ⟨h₁.2.1, h₁.1.trans h₁.2.1, h₁.1.ne', fun h' => ?_⟩
      exact absurd (graph_lt hr _ h').1 h₁.1.asymm
    rw [hred, feasible_iff (graph_nodup hr), nae_iff h]
    constructor
    · rintro ⟨-, a, ha, ht⟩
      exact ⟨hwf, colour φ.length a (sign φ),
        complete (fun o ho => ⟨hr o ho, first_first (hlen ▸ ho), ha o ho⟩) ht⟩
    · rintro ⟨-, g, hg⟩
      have hs : Split φ.length (sign φ) (first φ) g := ⟨hr, hg⟩
      exact ⟨h, value φ.length g, fun o ho => hs.value_eq ho, fun j hj => hs.mixed hj⟩
  · have : redInst (n, φ) = (0, [(0, 0)]) := by
      simp only [redInst, mt hw.mp h]
      rfl
    rw [this]
    exact ⟨fun h' => absurd h'.1 h, fun h' => absurd h'.1 not_wellFormed⟩

end Formula

/-! ### Polynomial time -/

section Poly

open Cslib.Complexity.PolynomialEncoding MetaMathlibExt.BitstringEncoding
open Cslib.Logic.LegacyPL (CNF)

attribute [local fun_prop] BinaryNatGcd.mod2

private theorem polyRaw_redInst : PolyRaw redInst := by
  unfold redInst gadget sign first literal signLabel next link port centre
  fun_prop

/-- **SAT reduces to GRAPH THICKNESS 2.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Mansfield (1983); Garey and Johnson (1979) list the
problem as open problem [OPEN3]. -/
public theorem satDec_polyManyOneRed_graphThicknessTwo :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec graphThicknessTwoDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans NaeThreeSat.satDec_polyManyOneRed_naeThreeSat
    ⟨fun x => bitEncode ((bitDecode (α := ℕ × CNF) x).elim (0, [(0, 0)]) redInst),
      MetaMathlibExt.ComplexityTheory.IsPolyTime.comp (PolyRaw.decodeElim ?_ ?_ polyRaw_redInst _)
        MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  · open FrameLoop in
    exact polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))
  · unfold NaeThreeSat.naeThreeSatDec graphThicknessTwoDec
    rw [bitDecode_bitEncode]
    cases bitDecode (α := ℕ × CNF) x with
    | none => exact (decide_eq_false_iff_not.mpr fun h => not_wellFormed h.1).symm
    | some i => exact decide_eq_decide.mpr (redInst_iff i)

end Poly

end MetaMathlibExt.Complexity.NPComplete.GraphThicknessTwo
