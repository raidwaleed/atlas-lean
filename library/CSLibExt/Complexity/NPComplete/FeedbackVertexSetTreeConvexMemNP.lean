/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [GT7] FEEDBACK VERTEX SET
(not read; unverified);
C. Wang, T. Liu, W. Jiang and K. Xu, "Feedback vertex sets on tree convex bipartite graphs",
Combinatorial Optimization and Applications (COCOA 2012), Lecture Notes in Computer Science 7402
(2012), 95-102, doi:10.1007/978-3-642-31770-5_9 (not read; unverified);
W. Jiang, T. Liu, T. Ren and K. Xu, "Two hardness results on feedback vertex sets", Frontiers in
Algorithmics and Algorithmic Aspects in Information and Management (FAW-AAIM 2011), Lecture Notes
in Computer Science 6681 (2011), 233-243, doi:10.1007/978-3-642-21204-8_26 (not read; unverified);
ISGCI (Information System on Graph Classes and their Inclusions), class tree convex (gc_1150),
problem Feedback vertex set: NP-complete [Wang et al. 2012], NP-complete on star convex
[Jiang et al. 2011] (not read; unverified).
-/
module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetBipartite
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# Tree convexity by a sparse forest certificate

For a yes-instance we construct two lists, each with one row per edge. The first certifies tree
convexity. Its row `(y,x,p,d)` places `x` on the tree side at depth `d` and points from `x` to
a shallower neighbour `p` inside the neighbourhood of `y`, or to itself at that neighbourhood's
unique root. Nontrivial pointers must agree globally. They give a forest which extends to a tree,
so isolated vertices need no rows. We check separately that the vertex count is positive.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex

open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet (FeedbackVertexSetInstance Graph)

@[expose] public section

/-- `G` is a tree convex bipartite graph: for some vertex set `X` with every edge joining `X` to
its complement, there is a tree `T` on `X` in which the neighbourhood of every vertex outside `X`
induces a connected subgraph (a subtree). -/
def IsTreeConvex {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ X : Set (Fin n), G.IsBipartiteWith X Xᶜ ∧
    ∃ T : SimpleGraph X, T.IsTree ∧ ∀ y ∉ X, (T.induce {x : X | G.Adj y x}).Connected

/-- Well-formedness of an instance: a well-formed FEEDBACK VERTEX SET instance whose graph is
tree convex bipartite. -/
def WellFormed (i : FeedbackVertexSetInstance) : Prop :=
  FeedbackVertexSet.WellFormed i ∧ IsTreeConvex (Graph i)

open Classical in
/-- FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS as a decision problem over bitstrings. -/
noncomputable def feedbackVertexSetTreeConvexDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FeedbackVertexSetInstance) x with
  | some i => decide (WellFormed i ∧ FeedbackVertexSet.FeedbackVertexSetFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)
open FeedbackVertexSetBipartite (Arc represents agree forest_of_arcs forest_depth)

private abbrev Row := ℕ × Arc
private abbrev Edge := ℕ × ℕ

private def covers (e : Edge) (r : Row) : Bool :=
  represents e (r.1, r.2.1, r.2.2.2)

private def root (r : Row) : Bool := decide (r.2.1 = r.2.2.1)

private def step (r s : Row) : Bool :=
  root r || (decide (r.1 = s.1) && decide (r.2.2.1 = s.2.1) && decide (s.2.2.2 < r.2.2.2))

private def compatible (r s : Row) : Bool :=
  !decide (r.1 = s.2.1) &&
    (!(root r && root s && decide (r.1 = s.1)) || decide (r.2.1 = s.2.1)) &&
    (root r || root s || agree r.2 s.2)

private def check (n : ℕ) (es : List Edge) (R : List Row) : Bool :=
  decide (0 < n) && (es.all fun e => R.any (covers e)) &&
    (R.all fun r => es.any fun e => covers e r) &&
    (R.all fun r => R.any (step r)) && (R.all fun r => R.all (compatible r))

private lemma covers_iff (e : Edge) (r : Row) : covers e r = true ↔
    e.1 = r.1 ∧ e.2 = r.2.1 ∨ e.2 = r.1 ∧ e.1 = r.2.1 := by simp [covers, represents]

private lemma step_iff (r s : Row) : step r s = true ↔
    r.2.1 = r.2.2.1 ∨ r.1 = s.1 ∧ r.2.2.1 = s.2.1 ∧ s.2.2.2 < r.2.2.2 := by
  simp [step, root, and_assoc]

private lemma compatible_iff (r s : Row) : compatible r s = true ↔
    r.1 ≠ s.2.1 ∧ (r.2.1 = r.2.2.1 → s.2.1 = s.2.2.1 → r.1 = s.1 → r.2.1 = s.2.1) ∧
    (r.2.1 ≠ r.2.2.1 → s.2.1 ≠ s.2.2.1 → agree r.2 s.2 = true) := by
  simp only [compatible, root, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, Bool.and_eq_false_iff]
  tauto

/-! ## Recovering the tree from the certificate -/

private lemma connected_of_rows {V : Type} [Nonempty V] (G : SimpleGraph V)
    (f : V → ℕ) (hf : Function.Injective f) (y : ℕ) (R : List Row)
    (rows : ∀ v, ∃ r ∈ R, r.1 = y ∧ r.2.1 = f v)
    (vertices : ∀ r ∈ R, r.1 = y → ∃ v, r.2.1 = f v)
    (edges : ∀ r ∈ R, ∀ u v, r.2.1 = f u → r.2.2.1 = f v → f u ≠ f v → G.Adj u v)
    (hs : ∀ r ∈ R, ∃ s ∈ R, step r s = true)
    (hc : ∀ r ∈ R, ∀ s ∈ R, compatible r s = true) : G.Connected := by
  have reach (k : ℕ) (r : Row) (hr : r ∈ R) (hy : r.1 = y) (u : V)
      (hu : r.2.1 = f u) (hk : r.2.2.2 = k) :
      ∃ a ∈ R, a.1 = y ∧ a.2.1 = a.2.2.1 ∧ ∃ v, a.2.1 = f v ∧ G.Reachable u v := by
    induction k using Nat.strong_induction_on generalizing r u with
    | ind k ih =>
      obtain ⟨s, hs', h⟩ := hs r hr
      rcases (step_iff r s).1 h with h | ⟨h₁, h₂, h₃⟩
      · exact ⟨r, hr, hy, h, u, hu, .refl _⟩
      have sy := h₁.symm.trans hy
      obtain ⟨v, hv⟩ := vertices s hs' sy
      obtain ⟨a, ha, ay, ar, w, hw, hp⟩ := ih _ (h₃.trans_eq hk) s hs' sy v hv rfl
      refine ⟨a, ha, ay, ar, w, hw, SimpleGraph.Reachable.trans ?_ hp⟩
      by_cases he : f u = f v
      · rw [hf he]
      exact (edges r hr u v hu (h₂.trans hv) he).reachable
  refine ⟨fun u v => ?_⟩
  obtain ⟨r, hr, ry, ru⟩ := rows u
  obtain ⟨s, hs', sy, sv⟩ := rows v
  obtain ⟨a, ha, ay, ar, z, hz, p⟩ := reach _ r hr ry u ru rfl
  obtain ⟨b, hb, by', br, w, hw, q⟩ := reach _ s hs' sy v sv rfl
  have e := ((compatible_iff a b).1 (hc a ha b hb)).2.1 ar br (ay.trans by'.symm)
  have : z = w := hf (hz.symm.trans (e.trans hw))
  exact p.trans (this.symm ▸ q.symm)

private lemma extend_forest {X : Type} [Nonempty X] (f : X → ℕ) (hf : Function.Injective f)
    (R : List Row) (hc : ∀ r ∈ R, ∀ s ∈ R, compatible r s = true) :
    ∃ T : SimpleGraph X, T.IsTree ∧ ∀ r ∈ R, ∀ u v, r.2.1 = f u → r.2.2.1 = f v →
      f u ≠ f v → T.Adj u v := by
  let F := SimpleGraph.fromRel fun u v => ∃ r ∈ R, r.2.1 = f u ∧ r.2.2.1 = f v
  let A := (R.filter fun r => !root r).map Prod.snd
  have mem (r : Row) (hr : r ∈ R) (h : r.2.1 ≠ r.2.2.1) : r.2 ∈ A :=
    List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by simp [root, h]⟩, rfl⟩
  have ac : F.IsAcyclic := by
    refine forest_of_arcs f hf A ?_ ?_
    · intro u v h
      simp only [F, SimpleGraph.fromRel_adj] at h
      have ne := hf.ne h.1
      rcases h.2 with ⟨r, hr, hu, hv⟩ | ⟨r, hr, hv, hu⟩
      · exact ⟨r.2, mem r hr (by rw [hu, hv]; exact ne), by simp [represents, hu, hv]⟩
      · exact ⟨r.2, mem r hr (by rw [hv, hu]; exact Ne.symm ne), by simp [represents, hu, hv]⟩
    · intro a ha b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb
      simp only [List.mem_filter, Bool.not_eq_true', root, decide_eq_false_iff_not] at hr hs
      exact ((compatible_iff r s).1 (hc r hr.1 s hs.1)).2.2 hr.2 hs.2
  obtain ⟨T, hFT, -, hT⟩ := SimpleGraph.connected_top.exists_isTree_le_of_le_of_isAcyclic
    (show F ≤ ⊤ from le_top) ac
  refine ⟨T, hT, fun r hr u v hu hv hn => hFT ?_⟩
  simp only [F, SimpleGraph.fromRel_adj]
  exact ⟨ne_of_apply_ne f hn, .inl ⟨r, hr, hu, hv⟩⟩

private lemma adj_iff {n K : ℕ} {es : List Edge} (hw : FeedbackVertexSet.WellFormed (n, es, K))
    (u v : Fin n) : (Graph (n, es, K)).Adj u v ↔ (u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es := by
  change (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  refine and_iff_right_of_imp fun h e => ?_
  subst v
  exact (hw.2 _ (h.elim id id)).2.2.1 rfl

private lemma cover_adj {n K : ℕ} {es : List Edge} {R : List Row}
    (hw : FeedbackVertexSet.WellFormed (n, es, K)) (he : ∀ e ∈ es, ∃ r ∈ R, covers e r = true)
    {u v : Fin n} (h : (Graph (n, es, K)).Adj u v) :
    ∃ r ∈ R, covers (u.val, v.val) r = true := by
  rcases (adj_iff hw u v).mp h with e | e
  · exact he _ e
  obtain ⟨r, hr, h⟩ := he _ e
  exact ⟨r, hr, (covers_iff _ _).mpr ((covers_iff _ _).mp h).symm⟩

private lemma check_sound {n K : ℕ} {es : List Edge} {R : List Row}
    (hw : FeedbackVertexSet.WellFormed (n, es, K)) (h : check n es R = true) :
    IsTreeConvex (Graph (n, es, K)) := by
  classical
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨hn, he⟩, hr⟩, hs⟩, hc⟩ := h
  simp only [covers_iff] at hr
  let G := Graph (n, es, K)
  let X : Set (Fin n) := {v | ¬∃ r ∈ R, r.1 = v.val}
  have inX {r : Row} (h : r ∈ R) {v : Fin n} (hv : r.2.1 = v.val) : v ∈ X := by
    rintro ⟨s, h', e⟩
    exact ((compatible_iff s r).1 (hc s h' r h)).1 (e.trans hv.symm)
  have other {v : Fin n} (hv : v ∉ X) : ∃ r ∈ R, r.1 = v.val := not_not.mp hv
  have incident (r : Row) (h : r ∈ R) (y : Fin n) (hy : r.1 = y.val) :
      ∃ x : X, G.Adj y x ∧ r.2.1 = x.val.val := by
    obtain ⟨⟨a, b⟩, hab, heq⟩ := hr r h
    obtain ⟨ha, hb, -⟩ := hw.2 _ hab
    rcases heq with ⟨ea, eb⟩ | ⟨eb, ea⟩
    · refine ⟨⟨⟨b, hb⟩, inX h eb.symm⟩, (adj_iff hw _ _).2 (.inl ?_), eb.symm⟩
      rwa [← hy, ← ea]
    · refine ⟨⟨⟨a, ha⟩, inX h ea.symm⟩, (adj_iff hw _ _).2 (.inr ?_), ea.symm⟩
      rwa [← hy, ← eb]
  have cover (u v : Fin n) (h : G.Adj u v) : ∃ r ∈ R,
      r.1 = u.val ∧ r.2.1 = v.val ∨ r.1 = v.val ∧ r.2.1 = u.val := by
    obtain ⟨r, hr, e⟩ := cover_adj hw he h
    exact ⟨r, hr, by simpa only [eq_comm] using (covers_iff _ _).mp e⟩
  have bip : G.IsBipartiteWith X Xᶜ := by
    refine ⟨disjoint_compl_right, fun u v h => ?_⟩
    obtain ⟨r, hr, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩ := cover u v h
    · exact .inr ⟨fun h => h ⟨r, hr, hu⟩, inX hr hv⟩
    · exact .inl ⟨inX hr hu, fun h => h ⟨r, hr, hv⟩⟩
  have : Nonempty X := by
    let u : Fin n := ⟨0, hn⟩
    by_cases hu : u ∈ X
    · exact ⟨u, hu⟩
    obtain ⟨r, hr, hy⟩ := other hu
    obtain ⟨x, -⟩ := incident r hr u hy
    exact ⟨x⟩
  obtain ⟨T, ht, edges⟩ := extend_forest (fun x : X => x.val.val)
    (Fin.val_injective.comp Subtype.val_injective) R hc
  refine ⟨X, bip, T, ht, fun y hy => ?_⟩
  let N := {x : X | G.Adj y x}
  have verts (r : Row) (hr : r ∈ R) (e : r.1 = y.val) : ∃ v : N, r.2.1 = v.val.val.val := by
    obtain ⟨x, hx, h⟩ := incident r hr y e
    exact ⟨⟨x, hx⟩, h⟩
  obtain ⟨r, hr, e⟩ := other hy
  obtain ⟨v, -⟩ := verts r hr e
  have : Nonempty N := ⟨v⟩
  refine connected_of_rows (T.induce N) (fun z => z.val.val.val)
    (Fin.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)) y.val R ?_ verts
    (fun r hr u v => edges r hr u.val v.val) hs hc
  intro z
  obtain ⟨s, hs, h | h⟩ := cover y z.val.val z.property
  · exact ⟨s, hs, h⟩
  exact (hy (inX hs h.2)).elim

/-! ## Choosing the parent within each neighbourhood -/

/-- On a simple path from a local minimum, depths must keep increasing: the previous
vertex already accounts for the unique shallower neighbour. -/
private lemma unique_minimum {V : Type} {G : SimpleGraph V} (d : V → ℕ)
    (hne : ∀ u v, G.Adj u v → d u ≠ d v)
    (hu : ∀ u v w, G.Adj u v → G.Adj u w → d v < d u → d w < d u → v = w)
    {a b : V} (h : G.Reachable a b)
    (ha : ∀ v, G.Adj a v → ¬ d v < d a) (hb : ∀ v, G.Adj b v → ¬ d v < d b) : a = b := by
  obtain ⟨p, hp⟩ := h.exists_isPath
  have aux {x z : V} (q : G.Walk x z) (hq : q.IsPath)
      (hx : ∀ v ∈ q.support, G.Adj x v → ¬ d v < d x)
      (hz : ∀ v, G.Adj z v → ¬ d v < d z) : x = z := by
    induction q with
    | nil => rfl
    | @cons u v w e q ih =>
      obtain ⟨hq, hn⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).1 hq
      have lt : d u < d v := lt_of_le_of_ne
        (not_lt.mp (hx v (List.mem_cons_of_mem _ q.start_mem_support) e)) (hne u v e)
      have eq := ih hq (fun t ht et l => hn (hu v u t e.symm et lt l ▸ ht)) hz
      subst w
      exact (hz u e.symm lt).elim
  exact aux p hp (fun v _ => ha v) hb

private lemma choose_rows (es : List Edge) (good : Row → Prop)
    (h : ∀ e ∈ es, ∃ r, good r ∧ covers e r = true) :
    ∃ R : List Row, R.length = es.length ∧ (∀ r ∈ R, good r) ∧
      (∀ e ∈ es, ∃ r ∈ R, covers e r = true) ∧ (∀ r ∈ R, ∃ e ∈ es, covers e r = true) := by
  choose f hf using (fun e : {e // e ∈ es} => h e.val e.property)
  refine ⟨es.attach.map f, by simp, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr
    exact (hf e).1
  · intro e he
    exact ⟨f ⟨e, he⟩, List.mem_map.2 ⟨_, List.mem_attach _ _, rfl⟩, (hf ⟨e, he⟩).2⟩
  · intro r hr
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨e.val, e.property, (hf e).2⟩

private lemma agree_of_depth {n : ℕ} {X : Set (Fin n)} {T : SimpleGraph X} (d : X → ℕ)
    (hu : ∀ u v w, T.Adj u v → T.Adj u w → d v < d u → d w < d u → v = w)
    {x p a b : X} (hp : T.Adj x p) (hb : T.Adj a b) (lp : d p < d x) (lb : d b < d a) :
    agree (x.val.val, p.val.val, d x) (a.val.val, b.val.val, d a) = true := by
  simp only [agree, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Fin.val_inj, Subtype.val_inj, or_iff_not_imp_left, not_not]
  exact ⟨by rintro rfl; exact hu x p b hp hb lp lb, fun e => e ▸ lp⟩

private lemma check_complete {n K : ℕ} {es : List Edge} (hw : WellFormed (n, es, K)) :
    ∃ R : List Row, check n es R = true ∧ R.length = es.length ∧
      ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n := by
  classical
  obtain ⟨wf, X, bip, T, ht, conn⟩ := hw
  let G := Graph (n, es, K)
  obtain ⟨d, hd, hne, hu⟩ := forest_depth ht.isAcyclic
  let low (y : Fin n) (x : X) := ∀ z : X, G.Adj y z → T.Adj x z → ¬ d z < d x
  let good (r : Row) := ∃ (y : Fin n) (x p : X), y ∉ X ∧ G.Adj y x ∧ G.Adj y p ∧
    (x = p ∧ low y x ∨ T.Adj x p ∧ d p < d x) ∧ r = (y.val, x.val.val, p.val.val, d x)
  have make (y : Fin n) (x : X) (hy : y ∉ X) (h : G.Adj y x) :
      ∃ r, good r ∧ r.1 = y.val ∧ r.2.1 = x.val.val := by
    by_cases l : low y x
    · exact ⟨_, ⟨y, x, x, hy, h, h, .inl ⟨rfl, l⟩, rfl⟩, rfl, rfl⟩
    unfold low at l
    push Not at l
    obtain ⟨p, hp, e, lt⟩ := l
    exact ⟨_, ⟨y, x, p, hy, h, hp, .inr ⟨e, lt⟩, rfl⟩, rfl, rfl⟩
  have existsRow (e : Edge) (he : e ∈ es) : ∃ r, good r ∧ covers e r = true := by
    let u : Fin n := ⟨e.1, (wf.2 e he).1⟩
    let v : Fin n := ⟨e.2, (wf.2 e he).2.1⟩
    have adj := (adj_iff wf u v).2 (.inl he)
    rcases bip.mem_of_adj adj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · obtain ⟨r, hr, h₁, h₂⟩ := make v ⟨u, hu⟩ hv adj.symm
      exact ⟨r, hr, (covers_iff e r).2 (.inr ⟨h₁.symm, h₂.symm⟩)⟩
    · obtain ⟨r, hr, h₁, h₂⟩ := make u ⟨v, hv⟩ hu adj
      exact ⟨r, hr, (covers_iff e r).2 (.inl ⟨h₁.symm, h₂.symm⟩)⟩
  obtain ⟨R, len, hg, cover, back⟩ := choose_rows es good existsRow
  have lookup (y : Fin n) (x : X) (h : G.Adj y x) :
      ∃ r ∈ R, r.1 = y.val ∧ r.2.1 = x.val.val ∧ r.2.2.2 = d x := by
    obtain ⟨r, hr, hc⟩ := cover_adj wf cover h
    obtain ⟨z, a, p, hz, -, -, -, rfl⟩ := hg r hr
    simp only [covers_iff] at hc
    rcases hc with ⟨hy, hx⟩ | ⟨hx, -⟩
    · have eq : x = a := Subtype.ext (Fin.ext hx)
      exact ⟨_, hr, hy.symm, hx.symm, congrArg d eq.symm⟩
    · exact (hz ((Fin.ext hx : x.val = z) ▸ x.property)).elim
  have hpos : 0 < n := by
    obtain ⟨x⟩ := ht.connected.nonempty
    exact Nat.zero_lt_of_lt x.val.isLt
  refine ⟨R, ?_, len, ?_⟩
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨hpos, cover⟩, back⟩, ?_⟩, ?_⟩
    · intro r hr
      obtain ⟨y, x, p, -, -, hp, h, rfl⟩ := hg r hr
      obtain ⟨s, hs, sy, sp, sd⟩ := lookup y p hp
      refine ⟨s, hs, (step_iff _ _).2 ?_⟩
      rcases h with ⟨rfl, -⟩ | ⟨-, lt⟩
      · exact .inl rfl
      · exact .inr ⟨sy.symm, sp.symm, sd.trans_lt lt⟩
    · intro r hr s hs
      obtain ⟨y, x, p, hy, hx, -, h, rfl⟩ := hg r hr
      obtain ⟨z, a, b, hz, ha, -, h', rfl⟩ := hg s hs
      apply (compatible_iff _ _).2
      dsimp only
      refine ⟨fun e => hy ((Fin.ext e : y = a.val).symm ▸ a.property), ?_, ?_⟩
      · intro ex ea ey
        have eq : y = z := Fin.ext ey
        subst z
        have ep : x = p := Subtype.ext (Fin.ext ex)
        have eb : a = b := Subtype.ext (Fin.ext ea)
        subst p b
        have l := (h.resolve_right fun e => lt_irrefl _ e.2).2
        have l' := (h'.resolve_right fun e => lt_irrefl _ e.2).2
        let N := {v : X | G.Adj y v}
        have eq := unique_minimum (G := T.induce N) (fun v => d v.val)
          (fun u v => hne u.val v.val)
          (fun u v w e e' lt lt' => Subtype.ext (hu _ _ _ e e' lt lt'))
          ((conn y hy).preconnected ⟨x, hx⟩ ⟨a, ha⟩)
          (fun v => l v.val v.property) (fun v => l' v.val v.property)
        exact congrArg (fun v : N => v.val.val.val) eq
      · intro ex ea
        obtain ⟨hp, lp⟩ := h.resolve_left fun e => ex (congrArg (fun v : X => v.val.val) e.1)
        obtain ⟨hb, lb⟩ := h'.resolve_left fun e => ea (congrArg (fun v : X => v.val.val) e.1)
        exact agree_of_depth d hu hp hb lp lb
  · intro r hr
    obtain ⟨y, x, p, -, -, -, -, rfl⟩ := hg r hr
    have card : Fintype.card X ≤ n := by
      simpa using Fintype.card_le_of_injective (fun a : X => a.val) Subtype.val_injective
    exact ⟨y.isLt, x.val.isLt, p.val.isLt, (hd x).trans_le card⟩

/-! ## The surviving forest

As in `FeedbackVertexSetBipartite`, consistent parent records certify acyclicity after deletion.
Here acceptance requires the second list to cover each edge in either orientation by a row
`(u,v,p,d)`. If `p = v` it marks `u` for deletion; otherwise it records `v` as the parent of `u`
at child depth `d`. Only distinct marks count against the budget.
-/

private def marks (F : List Row) := (F.filter root).map Prod.fst

private def parents (F : List Row) := (F.filter fun r => !root r).map fun r =>
  (r.1, r.2.1, r.2.2.2)

private def verify (z : FeedbackVertexSetInstance × List Row × List Row) : Bool :=
  let i := z.1
  let es := i.2.1
  let F := z.2.2
  (decide (es.dedup = es) && es.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ es)) && check i.1 es z.2.1 &&
    !decide (i.2.2 < (marks F).dedup.length) && (es.all fun e => F.any (covers e)) &&
    (parents F).all fun a => (parents F).all (agree a)

private lemma sound (i : FeedbackVertexSetInstance) (c : List Row × List Row)
    (h : verify (i, c)) : WellFormed i ∧ FeedbackVertexSet.FeedbackVertexSetFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨R, F⟩ := c
  simp only [verify, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, List.dedup_eq_self,
    not_lt, and_assoc] at h
  obtain ⟨nd, edges, tree, budget, cover, hp⟩ := h
  rw [← List.card_toFinset] at budget
  have wf : FeedbackVertexSet.WellFormed (n, es, K) := ⟨nd, edges⟩
  let S := Finset.univ.filter fun x : Fin n => x.val ∈ marks F
  have mem (v : Fin n) : v ∈ S ↔ v.val ∈ marks F := by simp [S]
  refine ⟨⟨wf, check_sound wf tree⟩, S, le_trans ?_ budget, forest_of_arcs
    (fun v => v.val.val) (Fin.val_injective.comp Subtype.val_injective) _ ?_ hp⟩
  · exact Finset.card_le_card_of_injOn Fin.val (fun x hx => List.mem_toFinset.mpr ((mem x).mp hx))
      Fin.val_injective.injOn
  intro u v huv
  have live (w : (↑Sᶜ : Set (Fin n))) : w.val.val ∉ marks F := by simpa [mem] using w.property
  obtain ⟨r, hr, he⟩ := cover_adj wf cover (u := u.val) (v := v.val) huv
  have hn : ¬root r = true := by
    intro h
    have hm : r.1 ∈ marks F := List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, h⟩, rfl⟩
    simp only [covers_iff] at he
    exact he.elim (fun e => live u (e.1 ▸ hm)) (fun e => live v (e.1 ▸ hm))
  exact ⟨_, List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simpa using hn⟩, rfl⟩, he⟩

private lemma short_rows {n K : ℕ} {es : List Edge} {R : List Row}
    (hl : R.length = es.length)
    (hb : ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) :
    (bitEncode R).length ≤ 16 * ((bitEncode (n, es, K)).length + 1) ^ 2 := by
  have hrow (r : Row) (hr : r ∈ R) : (bitEncode r).length ≤ 7 * n.size + 3 := by
    obtain ⟨hy, hx, hp, hd⟩ := hb r hr
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    linarith only [Nat.size_le_size hy.le, Nat.size_le_size hx.le, Nat.size_le_size hp.le,
      Nat.size_le_size hd.le]
  refine (length_bitEncode_list_le hrow).trans ?_
  simp only [hl, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
  have := PolyRaw.length_le_encode_list es
  rw [sq, mul_left_comm]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **FEEDBACK VERTEX SET IN TREE CONVEX BIPARTITE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetTreeConvex_mem_NP :
    feedbackVertexSetTreeConvexDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have ec := polyCanonical_prod c c
  have ed := polyDecodable_prod d d
  have rc := polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c ec))
  have rd := polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d ed))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ FeedbackVertexSet.FeedbackVertexSetFeasible i)
    (polyCanonical_prod c (polyCanonical_prod (polyCanonical_list ec) c))
    (polyDecodable_prod d (polyDecodable_prod (polyDecodable_list ed) d))
    (polyCanonical_prod rc rc) (polyDecodable_prod rd rd) ?_ (V := verify) ?_ sound
    (Polynomial.C 49 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := FeedbackVertexSetInstance) x <;>
      simp [feedbackVertexSetTreeConvexDec, hx]
  · unfold verify check marks parents covers step compatible root represents agree
    fun_prop
  rintro ⟨n, es, K⟩ ⟨hw, S, budget, ac⟩
  obtain ⟨R, hr, len, small⟩ := check_complete hw
  let V := (↑Sᶜ : Set (Fin n))
  let G := (Graph (n, es, K)).induce V
  obtain ⟨f, hf, ne, hu⟩ := forest_depth (G := G) ac
  have card : Fintype.card V ≤ n := by
    simpa using Fintype.card_le_of_injective (fun v : V => v.val) Subtype.val_injective
  let good (r : Row) := (r.1 < n ∧ r.2.1 < n ∧ r.2.2.1 < n ∧ r.2.2.2 < n) ∧
    if root r then r.1 ∈ S.image Fin.val else
      ∃ u v : V, G.Adj u v ∧ f v < f u ∧ (r.1, r.2.1, r.2.2.2) = (u.val.val, v.val.val, f u)
  have make (e : Edge) (he : e ∈ es) : ∃ r, good r ∧ covers e r = true := by
    let u : Fin n := ⟨e.1, (hw.1.2 e he).1⟩
    let v : Fin n := ⟨e.2, (hw.1.2 e he).2.1⟩
    have del (a b : Fin n) (ha : a ∈ S) : good (a.val, b.val, b.val, 0) := by
      exact ⟨⟨a.isLt, b.isLt, b.isLt, Nat.zero_lt_of_lt a.isLt⟩, by
        simp only [root, decide_true, ite_true]; exact Finset.mem_image_of_mem _ ha⟩
    by_cases ha : u ∈ S
    · exact ⟨_, del u v ha, (covers_iff _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
    by_cases hb : v ∈ S
    · exact ⟨_, del v u hb, (covers_iff _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
    have live (a b : V) (h : G.Adj a b) (l : f b < f a) :
        good (a.val.val, b.val.val, a.val.val, f a) := by
      refine ⟨⟨a.val.isLt, b.val.isLt, a.val.isLt, (hf a).trans_le card⟩, ?_⟩
      simp only [root, decide_eq_true_eq, Fin.val_inj, Subtype.val_inj, h.ne.symm, ite_false]
      exact ⟨a, b, h, l, rfl⟩
    have h : G.Adj ⟨u, by simpa [V]⟩ ⟨v, by simpa [V]⟩ := (adj_iff hw.1 u v).mpr (.inl he)
    rcases (ne _ _ h).lt_or_gt with l | l
    · exact ⟨_, live _ _ h.symm l, (covers_iff _ _).mpr (.inr ⟨rfl, rfl⟩)⟩
    · exact ⟨_, live _ _ h l, (covers_iff _ _).mpr (.inl ⟨rfl, rfl⟩)⟩
  obtain ⟨F, fl, hg, cover, -⟩ := choose_rows es good make
  refine ⟨(R, F), ?_, ?_⟩
  · simp only [verify, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, List.all_eq_true, List.any_eq_true, List.dedup_eq_self,
      not_lt, and_assoc]
    refine ⟨hw.1.1, hw.1.2, hr, ?_, cover, ?_⟩
    · rw [← List.card_toFinset]
      refine le_trans (Finset.card_le_card ?_) ((Finset.card_image_le (f := Fin.val)).trans budget)
      intro x hx
      obtain ⟨r, h, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨hr, e⟩ := List.mem_filter.mp h
      simpa only [e, ite_true] using (hg r hr).2
    have arc (a : Arc) (h : a ∈ parents F) :
        ∃ u v : V, G.Adj u v ∧ f v < f u ∧ a = (u.val.val, v.val.val, f u) := by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      obtain ⟨hr, e⟩ := List.mem_filter.mp hr
      simp only [Bool.not_eq_true'] at e
      simpa only [e, Bool.false_eq_true, ite_false] using (hg r hr).2
    intro a ha b hb
    obtain ⟨u, v, h, l, rfl⟩ := arc a ha
    obtain ⟨x, y, h', l', rfl⟩ := arc b hb
    exact agree_of_depth f hu h h' l l'
  · have := short_rows (K := K) len small
    have := short_rows (K := K) fl (fun r h => (hg r h).1)
    rw [length_bitEncode_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have : 0 < ((bitEncode (n, es, K)).length + 1) ^ 2 := by positivity
    omega

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetTreeConvex
