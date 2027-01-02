/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetStarConvexDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# FEEDBACK VERTEX SET on star convex bipartite graphs belongs to NP

This module proves `feedbackVertexSetStarConvex_mem_NP`: the decision problem
`feedbackVertexSetStarConvexDec` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolyTimeKit (length_bitEncode_sublist)
open MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSet
  (FeedbackVertexSetInstance Graph FeedbackVertexSetFeasible)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The star part of the certificate is a pair `(xs, c)`: a list `xs` representing the centre's
-- side `X` and the centre `c`. A vertex outside `X` is joined only to `X`, and the star on `X`
-- induces a preconnected graph on its neighbourhood exactly when it is adjacent to `c` or has
-- at most one neighbour. It suffices to test the side on edge endpoints.

/-! ## Star convexity on decoded instances -/

/-- `v` occurs in `xs`. -/
private def listed (xs : List ℕ) (v : ℕ) : Bool := decide (v ∈ xs)

/-- If the edge `e` has the end `y`, its other end is `z`. -/
private def leadsTo (y z : ℕ) (e : ℕ × ℕ) : Bool :=
  (!decide (y = e.1) || decide (z = e.2)) && (!decide (y = e.2) || decide (z = e.1))

/-- The end `y` of an edge to `z` is listed, adjacent to the centre `c`, or joined to `z` only. -/
private def endOk (es : List (ℕ × ℕ)) (xs : List ℕ) (c y z : ℕ) : Bool :=
  listed xs y || (decide ((y, c) ∈ es) || decide ((c, y) ∈ es)) || es.all (leadsTo y z)

/-- The star convexity test on a decoded instance and certificate. -/
private def starCheck (i : FeedbackVertexSetInstance) (s : List ℕ × ℕ) : Bool :=
  decide (0 < i.2.2) && decide (s.2 < i.1) && listed s.1 s.2 &&
    i.2.1.all fun e => (listed s.1 e.1 != listed s.1 e.2) &&
      endOk i.2.1 s.1 s.2 e.1 e.2 && endOk i.2.1 s.1 s.2 e.2 e.1

private theorem listed_iff {xs : List ℕ} {v : ℕ} : listed xs v = true ↔ v ∈ xs := by
  simp [listed]

private theorem leadsTo_iff {y z : ℕ} {e : ℕ × ℕ} :
    leadsTo y z e = true ↔ (y = e.1 → z = e.2) ∧ (y = e.2 → z = e.1) := by
  simp only [leadsTo, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, imp_iff_not_or]

private theorem graph_adj {n K : ℕ} {es : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, es, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := by
  change (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- The test at the two ends of every edge, read off at adjacent vertices. -/
private theorem starCheck_adj {n K : ℕ} {es : List (ℕ × ℕ)} {s : List ℕ × ℕ}
    (h : starCheck (n, es, K) s = true) {y z : Fin n} (hyz : (Graph (n, es, K)).Adj y z) :
    (listed s.1 y.val != listed s.1 z.val) = true ∧ endOk es s.1 s.2 y.val z.val = true := by
  simp only [starCheck, Bool.and_eq_true, List.all_eq_true] at h
  rcases (graph_adj.1 hyz).2 with he | he
  · exact ⟨(h.2 _ he).1.1, (h.2 _ he).1.2⟩
  · have hc := (h.2 _ he).1.1
    refine ⟨?_, (h.2 _ he).2⟩
    simpa [bne_comm] using hc

private theorem starCheck_sound {n K : ℕ} {es : List (ℕ × ℕ)} {s : List ℕ × ℕ}
    (h : starCheck (n, es, K) s = true) : IsStarConvex (Graph (n, es, K)) ∧ 0 < K := by
  obtain ⟨xs, c⟩ := s
  have h' := h
  simp only [starCheck, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨hK, hc⟩, hcx⟩, -⟩ := h'
  let X : Set (Fin n) := {v | listed xs v.val = true}
  refine ⟨⟨X, fun u v huv => ?_, ⟨⟨c, hc⟩, hcx⟩, fun y hy => ?_⟩, hK⟩
  · have hb := (starCheck_adj h huv).1
    change listed xs u.val = true ↔ ¬listed xs v.val = true
    revert hb
    cases listed xs u.val <;> cases listed xs v.val <;> simp
  · change ¬listed xs y.val = true at hy
    by_cases hyc : (Graph (n, es, K)).Adj y ⟨c, hc⟩
    · -- Every neighbour of `y` is the centre or adjacent to it in the star.
      have hmem : (⟨⟨c, hc⟩, hcx⟩ : X) ∈ {x : X | (Graph (n, es, K)).Adj y x} := hyc
      have toC (a : {x : X | (Graph (n, es, K)).Adj y x}) :
          ((SimpleGraph.starGraph (⟨⟨c, hc⟩, hcx⟩ : X)).induce
            {x : X | (Graph (n, es, K)).Adj y x}).Reachable a ⟨_, hmem⟩ := by
        by_cases ha : a.val = ⟨⟨c, hc⟩, hcx⟩
        · obtain rfl : a = ⟨_, hmem⟩ := Subtype.ext ha
          exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable
            (by simp [SimpleGraph.starGraph_adj, ha])
      exact fun a b => (toC a).trans (toC b).symm
    · -- Otherwise `y` has at most one neighbour.
      intro a b
      have hab : a = b := by
        have ha := (starCheck_adj (z := a.val.val) h a.property).2
        simp only [endOk, hy, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
          List.all_eq_true, leadsTo_iff] at ha
        rcases ha with hj | hall
        · refine absurd (graph_adj.2 ⟨fun hy' => hy ?_, hj⟩) hyc
          rw [hy']
          exact hcx
        · have key : a.val.val.val = b.val.val.val := by
            rcases (graph_adj.1 (show (Graph (n, es, K)).Adj y b.val.val from b.property)).2
              with he | he
            · exact (hall _ he).1 rfl
            · exact (hall _ he).2 rfl
          exact Subtype.ext (Subtype.ext (Fin.ext key))
      obtain rfl := hab
      exact SimpleGraph.Reachable.refl _

/-- A star induced on a set without its centre is preconnected only if the set has at most one
element. -/
private theorem subsingleton_of_preconnected {V : Type*} {r : V} {S : Set V} (hr : r ∉ S)
    (h : ((SimpleGraph.starGraph r).induce S).Preconnected) : S.Subsingleton := by
  intro a ha b hb
  by_contra hab
  obtain ⟨p⟩ := h ⟨a, ha⟩ ⟨b, hb⟩
  have hne : ¬p.Nil := fun hn => hab (congrArg Subtype.val hn.eq)
  have hadj := p.adj_snd hne
  rw [SimpleGraph.induce_adj, SimpleGraph.starGraph_adj] at hadj
  rcases hadj.2 with h' | h'
  · exact hr (h' ▸ ha)
  · exact hr (h' ▸ (p.getVert 1).property)

private theorem starCheck_complete {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : FeedbackVertexSet.WellFormed (n, es, K)) (hs : IsStarConvex (Graph (n, es, K)))
    (hK : 0 < K) :
    ∃ c xs, starCheck (n, es, K) (c :: xs, c) = true ∧
      xs.Sublist (es.map Prod.fst ++ es.map Prod.snd) ∧ c < n := by
  classical
  obtain ⟨X, hX, c, hstar⟩ := hs
  let G := Graph (n, es, K)
  let sideEnds := (es.map Prod.fst ++ es.map Prod.snd).filter fun v => decide (∃ u ∈ X, u.val = v)
  let xs := c.val.val :: sideEnds
  have mem_es {v : Fin n} {w : Fin n} (h : G.Adj v w) :
      v.val ∈ es.map Prod.fst ++ es.map Prod.snd := by
    rcases (graph_adj.1 h).2 with he | he
    · exact List.mem_append_left _ (List.mem_map.2 ⟨_, he, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨_, he, rfl⟩)
  -- On the ends of edges, the list `xs` names exactly the side `X`.
  have side {v w : Fin n} (h : G.Adj v w) : listed xs v.val = true ↔ v ∈ X := by
    rw [listed_iff]
    simp only [xs, sideEnds, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (hv | ⟨-, u, hu, huv⟩)
      · rw [show v = c.val from Fin.ext hv]
        exact c.property
      · rwa [show v = u from Fin.ext huv.symm]
    · exact fun hv => Or.inr ⟨mem_es h, v, hv, rfl⟩
  have hend {v w : Fin n} (h : G.Adj v w) : endOk es xs c.val.val v.val w.val = true := by
    simp only [endOk, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hv : v ∈ X
    · exact Or.inl (Or.inl ((side h).2 hv))
    by_cases hvc : G.Adj v c.val
    · exact Or.inl (Or.inr (graph_adj.1 hvc).2)
    -- The neighbours of `v` lie in `X` and form a subsingleton.
    have hsub := subsingleton_of_preconnected (S := {x : X | G.Adj v x}) hvc (hstar v hv)
    have nbr {u : Fin n} (hu : G.Adj v u) : u = w := by
      have hu' : u ∈ X := Classical.byContradiction fun h' => hv ((hX v u hu).2 h')
      have hw' : w ∈ X := Classical.byContradiction fun h' => hv ((hX v w h).2 h')
      exact congrArg Subtype.val
        (hsub (show (⟨u, hu'⟩ : X) ∈ {x : X | G.Adj v x} from hu)
          (show (⟨w, hw'⟩ : X) ∈ {x : X | G.Adj v x} from h))
    refine Or.inr (List.all_eq_true.2 fun e he => ?_)
    obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
    refine leadsTo_iff.mpr ⟨fun hve => ?_, fun hve => ?_⟩
    · have hadj : G.Adj v ⟨e.2, h₂⟩ :=
        graph_adj.2 ⟨fun h' => hne (hve.symm.trans (congrArg Fin.val h')), Or.inl (by
          rw [hve]
          exact he)⟩
      exact (congrArg Fin.val (nbr hadj)).symm
    · have hadj : G.Adj v ⟨e.1, h₁⟩ :=
        graph_adj.2 ⟨fun h' => hne ((congrArg Fin.val h').symm.trans hve), Or.inr (by
          rw [hve]
          exact he)⟩
      exact (congrArg Fin.val (nbr hadj)).symm
  refine ⟨c.val.val, sideEnds, ?_, List.filter_sublist, c.val.isLt⟩
  change starCheck (n, es, K) (xs, c.val.val) = true
  simp only [starCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨hK, c.val.isLt⟩, listed_iff.2 List.mem_cons_self⟩, fun e he => ?_⟩
  obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
  have hadj : G.Adj ⟨e.1, h₁⟩ ⟨e.2, h₂⟩ :=
    graph_adj.2 ⟨fun h' => hne (congrArg Fin.val h'), Or.inl he⟩
  refine ⟨⟨?_, hend hadj⟩, hend hadj.symm⟩
  have hx' := hX _ _ hadj
  rw [← side hadj, ← side hadj.symm] at hx'
  dsimp only at hx'
  revert hx'
  cases listed xs e.1 <;> cases listed xs e.2 <;> simp

/-! ## Certifying the forest by cuts -/

open SimpleGraph

-- For each edge left after deletion, some cut separates its ends but not the ends of any
-- other edge. Thus the ends cannot be joined by a walk avoiding the edge.
private def cutCheck (es : List (ℕ × ℕ)) (cuts : List (List ℕ)) : Bool :=
  es.all fun e => cuts.any fun c =>
    !decide (listed c e.1 = listed c e.2) && es.all fun f =>
      decide (f = e) || decide (f = (e.2, e.1)) || decide (listed c f.1 = listed c f.2)

private theorem cutCheck_sound {V : Type} {H : SimpleGraph V} {es : List (ℕ × ℕ)}
    {cuts : List (List ℕ)} (label : V → ℕ) (inj : Function.Injective label)
    (edges : ∀ u v, H.Adj u v → (label u, label v) ∈ es ∨ (label v, label u) ∈ es)
    (h : cutCheck es cuts = true) : H.IsAcyclic := by
  simp only [cutCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq] at h
  have bridge (u v : V) (he : (label u, label v) ∈ es) : H.IsBridge s(u, v) := by
    obtain ⟨c, -, sep, rest⟩ := h _ he
    have same (x y : V) (hxy : s(x, y) ≠ s(u, v)) (hm : (label x, label y) ∈ es) :
        listed c (label x) = listed c (label y) := by
      apply (rest _ hm).resolve_left
      simpa only [ne_eq, Prod.mk.injEq, inj.eq_iff, Sym2.eq_iff] using hxy
    refine isBridge_iff.mpr fun path => sep ?_
    have along {x y : V} (p : (H.deleteEdges {s(u, v)}).Walk x y) :
        listed c (label x) = listed c (label y) := by
      induction p with
      | nil => rfl
      | @cons x y z a _ ih =>
        obtain ⟨adj, ne⟩ := deleteEdges_adj.mp a
        refine Eq.trans ?_ ih
        rcases edges x y adj with hm | hm
        · exact same x y ne hm
        · exact (same y x (fun eq => ne (Sym2.eq_swap.trans eq)) hm).symm
    exact along path.some
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun u v huv => ?_
  rcases edges u v huv with he | he
  · exact bridge u v he
  · rw [Sym2.eq_swap]; exact bridge v u he

-- Use the component of the first endpoint after removing the edge. Only labels occurring
-- on edges need to be recorded, even when there are many isolated vertices.
private theorem cutCheck_complete {V : Type} {H : SimpleGraph V} (ha : H.IsAcyclic)
    (label : V → ℕ) (inj : Function.Injective label) (es : List (ℕ × ℕ)) (vs : List ℕ)
    (edges : ∀ e ∈ es, ∃ u v, H.Adj u v ∧ (label u, label v) = e)
    (ends : ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs) :
    ∃ cuts, cutCheck es cuts = true ∧ cuts.length = es.length ∧ ∀ c ∈ cuts, c.Sublist vs := by
  classical
  have cut (e : {e // e ∈ es}) : ∃ c : List ℕ, c.Sublist vs ∧ listed c e.val.1 ≠ listed c e.val.2 ∧
      ∀ f ∈ es, (f = e.val ∨ f = (e.val.2, e.val.1)) ∨ listed c f.1 = listed c f.2 := by
    obtain ⟨e, he⟩ := e
    obtain ⟨u, v, adj, rfl⟩ := edges e he
    let G := H.deleteEdges {s(u, v)}
    let c := vs.filter fun i => decide (∃ x, label x = i ∧ G.Reachable u x)
    have mem (x : V) (hx : label x ∈ vs) : listed c (label x) = true ↔ G.Reachable u x := by
      simp only [listed_iff, c, List.mem_filter, hx, true_and, decide_eq_true_eq, inj.eq_iff,
        exists_eq_left]
    refine ⟨c, List.filter_sublist, fun eq => ?_, fun f hf => ?_⟩
    · have br := isAcyclic_iff_forall_adj_isBridge.mp ha adj
      exact isBridge_iff.mp br ((mem v (ends _ he).2).mp (eq ▸ (mem u (ends _ he).1).mpr .rfl))
    · obtain ⟨x, y, hxy, rfl⟩ := edges f hf
      by_cases same : s(x, y) = s(u, v)
      · left; simpa only [Prod.mk.injEq, inj.eq_iff, Sym2.eq_iff] using same
      have link : G.Reachable x y := (deleteEdges_adj.mpr ⟨hxy, same⟩).reachable
      right
      rw [Bool.eq_iff_iff, mem x (ends _ hf).1, mem y (ends _ hf).2]
      exact ⟨fun h => h.trans link, fun h => h.trans link.symm⟩
  choose c hc using cut
  refine ⟨es.attach.map c, ?_, by simp, fun l hl => ?_⟩
  · simp only [cutCheck, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
    exact fun e he => ⟨_, List.mem_map_of_mem (List.mem_attach es ⟨e, he⟩), (hc ⟨e, he⟩).2⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hl
    exact (hc e).1

/-! ## Membership -/

private abbrev Certificate := (List ℕ × ℕ) × List ℕ × List (List ℕ)

private def remaining (es : List (ℕ × ℕ)) (d : List ℕ) : List (ℕ × ℕ) :=
  es.filter fun e => !decide (e.1 ∈ d) && !decide (e.2 ∈ d)

-- The checks are for the underlying edge list, the star side and centre, the deletion budget
-- and finally the cuts of the remaining graph.
private def verify (z : FeedbackVertexSetInstance × Certificate) : Bool :=
  let es := z.1.2.1
  let d := z.2.2.1
  (decide (es.dedup = es) && es.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ es)) && starCheck z.1 z.2.1 &&
    decide (d.dedup.length ≤ z.1.2.2) && cutCheck (remaining es d) z.2.2.2

attribute [local fun_prop] PolyRaw.le

private theorem polyVerify : PolyRaw verify := by
  unfold verify remaining cutCheck starCheck endOk listed leadsTo
  simp only [bne_eq, beq_eq_decide]
  fun_prop

private theorem verify_iff (i : FeedbackVertexSetInstance) (s : List ℕ × ℕ) (d : List ℕ)
    (cuts : List (List ℕ)) : verify (i, s, d, cuts) = true ↔
    FeedbackVertexSet.WellFormed i ∧ starCheck i s = true ∧ d.toFinset.card ≤ i.2.2 ∧
      cutCheck (remaining i.2.1 d) cuts = true := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.dedup_eq_self, List.card_toFinset, FeedbackVertexSet.WellFormed,
    and_assoc, ne_eq]

private theorem verify_sound (i : FeedbackVertexSetInstance) (w : Certificate)
    (h : verify (i, w) = true) : WellFormed i ∧ FeedbackVertexSetFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨s, d, cuts⟩ := w
  obtain ⟨hw, hs, hd, hc⟩ := (verify_iff _ _ _ _).mp h
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ d
  have card : S.card ≤ d.toFinset.card :=
    Finset.card_le_card_of_injOn Fin.val (fun _ hv => List.mem_toFinset.mpr
      (Finset.mem_filter.mp hv).2) Fin.val_injective.injOn
  refine ⟨⟨hw, starCheck_sound hs⟩, S, card.trans hd,
    cutCheck_sound (fun v => v.val.val) (Fin.val_injective.comp Subtype.val_injective) ?_ hc⟩
  intro u v huv
  have out (a : (↑Sᶜ : Set (Fin n))) : a.val.val ∉ d := by
    exact fun ha => Finset.mem_compl.mp a.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
  simpa [remaining, out u, out v] using (graph_adj.mp huv).2

-- Encoding the endpoints separately costs no more than framing the pairs.
private theorem length_endpoints (es : List (ℕ × ℕ)) :
    (bitEncode (es.map Prod.fst ++ es.map Prod.snd)).length ≤ (bitEncode es).length := by
  induction es with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.map_cons, PolyRaw.encode_append, PolyRaw.encode_cons, List.length_append,
      length_delimit, PolyRaw.length_encode_prod] at ih ⊢
    omega

private theorem verify_complete {n K : ℕ} {es : List (ℕ × ℕ)}
    (hw : WellFormed (n, es, K)) (hf : FeedbackVertexSetFeasible (n, es, K)) :
    ∃ w, verify ((n, es, K), w) = true ∧ (bitEncode w).length ≤
      (bitEncode (n, es, K)).length * (2 * (bitEncode (n, es, K)).length + 1) +
      16 * (bitEncode (n, es, K)).length + 8 := by
  classical
  obtain ⟨h, hstar, hK⟩ := hw
  obtain ⟨c, xs, hs, hxs, hc⟩ := starCheck_complete h hstar hK
  obtain ⟨S, hcard, ha⟩ := hf
  let vs := es.map Prod.fst ++ es.map Prod.snd
  let d := vs.filter fun i => decide (i ∈ S.image Fin.val)
  let V := (↑Sᶜ : Set (Fin n))
  have sub : d.toFinset ⊆ S.image Fin.val := fun i hi =>
    of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hi)).2
  have ends (e) (he : e ∈ remaining es d) : e.1 ∈ vs ∧ e.2 ∈ vs :=
    ⟨List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp he).1),
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mp he).1)⟩
  have edges (e) (he : e ∈ remaining es d) : ∃ u v : V, ((Graph (n, es, K)).induce V).Adj u v ∧
      (u.val.val, v.val.val) = e := by
    obtain ⟨a, b⟩ := ends e he
    simp only [remaining, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at he
    obtain ⟨h₁, h₂, ne, -⟩ := h.2 e he.1
    have keep (x : Fin n) (hx : x.val ∈ vs) (hn : x.val ∉ d) : x ∈ V :=
      Finset.mem_compl.mpr fun hx' => hn (List.mem_filter.mpr
        ⟨hx, decide_eq_true (Finset.mem_image_of_mem Fin.val hx')⟩)
    exact ⟨⟨_, keep ⟨_, h₁⟩ a he.2.1⟩, ⟨_, keep ⟨_, h₂⟩ b he.2.2⟩,
      graph_adj.mpr ⟨fun eq => ne (congrArg Fin.val eq), Or.inl he.1⟩, rfl⟩
  obtain ⟨cuts, hcuts, hlen, hsub⟩ := cutCheck_complete ha (fun v => v.val.val)
    (Fin.val_injective.comp Subtype.val_injective) _ vs edges ends
  refine ⟨((c :: xs, c), d, cuts), (verify_iff _ _ _ _).mpr ⟨h, hs,
    (Finset.card_le_card sub).trans (Finset.card_image_le.trans hcard), hcuts⟩, ?_⟩
  -- In this witness, the side apart from its centre, the deletions and each cut come from `vs`.
  have short {l : List ℕ} (hl : l.Sublist vs) : (bitEncode l).length ≤ (bitEncode es).length :=
    (length_bitEncode_sublist hl).trans (length_endpoints es)
  have hx := short hxs
  have hd := short (l := d) List.filter_sublist
  have hsize := PolyRaw.length_encode_nat_mono hc.le
  have he := (PolyRaw.length_encode_fst_le (es, K)).trans (PolyRaw.length_encode_snd_le (n, es, K))
  have hcs := PolyRaw.length_encode_list_le cuts (bitEncode (n, es, K)).length fun l hl =>
    (short (hsub l hl)).trans he
  have hl : cuts.length ≤ (bitEncode (n, es, K)).length := by
    rw [hlen]
    exact (List.length_filter_le _ es).trans ((PolyRaw.length_le_encode_list es).trans he)
  have hbound := hcs.trans (Nat.mul_le_mul_right _ hl)
  simp only [PolyRaw.length_encode_prod, PolyRaw.encode_cons, List.length_append,
    length_delimit] at hbound ⊢
  omega

/-- **FEEDBACK VERTEX SET on star convex bipartite graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem feedbackVertexSetStarConvex_mem_NP :
    feedbackVertexSetStarConvexDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_prod cl cn) (polyCanonical_prod cl (polyCanonical_list cl)))
    (polyDecodable_prod (polyDecodable_prod dl dn) (polyDecodable_prod dl (polyDecodable_list dl)))
    (P := fun i => WellFormed i ∧ FeedbackVertexSetFeasible i) (fun x => ?_) polyVerify
    verify_sound (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) +
      Polynomial.C 16 * Polynomial.X + Polynomial.C 8) ?_
  · cases h : bitDecode (α := FeedbackVertexSetInstance) x <;>
      simp [feedbackVertexSetStarConvexDec, h]
  · rintro ⟨n, es, K⟩ ⟨hw, hf⟩
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one] using verify_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetStarConvex
