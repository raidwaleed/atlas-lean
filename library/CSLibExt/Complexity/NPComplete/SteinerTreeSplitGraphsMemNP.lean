/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SteinerTreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Combinatorics.SimpleGraph.Clique
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import MathlibExt.Combinatorics.SimpleGraph.Connectivity

/-!
# Steiner tree in split graphs belongs to NP

For a yes-instance, the witness consists of an edge sublist connecting the terminals within
budget and a clique that meets every edge and dominates every vertex. The verifier checks
well-formedness and unit weights and runs breadth-first search on the selected edges. It
enumerates at most one more vertex than the input has edges, which suffices for a connected
input graph even when the vertex count is written in binary.

As in `SteinerTreeMemNP`, filtering the input edges by membership in a sublist recovers that
sublist when the input edge list has no duplicates.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs

open MetaMathlibExt.Complexity.NPComplete.SteinerTree (SteinerTreeInstance SteinerTreeFeasible)

@[expose] public section

/-- `G` is a split graph: some set of vertices is a clique and its complement is an independent
set. -/
def IsSplitGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, G.IsClique S ∧ G.IsIndepSet Sᶜ

/-- Well-formedness of an instance: it is a well-formed STEINER TREE IN GRAPHS instance, every
edge has weight `1`, and its graph is a connected split graph. -/
def WellFormed (i : SteinerTreeInstance) : Prop :=
  SteinerTree.WellFormed i ∧ (∀ e ∈ i.2.1, e.2.2 = 1) ∧
    (SteinerTree.Graph i i.2.1).Connected ∧ IsSplitGraph (SteinerTree.Graph i i.2.1)

open Classical in
/-- STEINER TREE IN SPLIT GRAPHS as a decision problem over bitstrings. -/
noncomputable def steinerTreeSplitGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SteinerTreeInstance) x with
  | some i => decide (WellFormed i ∧ SteinerTreeFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Edges := List (ℕ × ℕ × ℕ)

private def meets (C : List ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (e.2.2 = 1) && C.any fun v => decide (e.1 = v) || decide (e.2.1 = v)

private def near (E : Edges) (v w : ℕ) : Bool :=
  decide (v = w) || E.any fun e =>
    (decide (e.1 = v) && decide (e.2.1 = w)) || (decide (e.1 = w) && decide (e.2.1 = v))

private def check (n : ℕ) (E : Edges) (V C : List ℕ) : Bool :=
  decide (0 < n) && decide (V.length = n) && decide V.Nodup &&
    V.all (fun v => decide (v < n)) && C.all (fun v => decide (v < n)) &&
    E.all (meets C) && C.all (fun v => C.all (near E v)) && V.all (fun v => C.any (near E v))

private theorem near_iff {i : SteinerTreeInstance} {T : Edges} (v w : Fin i.1) :
    near T v w = true ↔ v = w ∨ (SteinerTree.Graph i T).Adj v w := by
  simp only [near, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.mem_map,
    Prod.mk.injEq, ne_eq, Fin.ext_iff]
  grind

private theorem sound {i : SteinerTreeInstance} {V C : List ℕ} (hw : SteinerTree.WellFormed i)
    (h : check i.1 i.2.1 V C = true) : WellFormed i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    meets, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hn, hl⟩, hd⟩, hv⟩, hc⟩, he⟩, hp⟩, ha⟩ := h
  let S : Set (Fin i.1) := {v | v.val ∈ C}
  let G := SteinerTree.Graph i i.2.1
  have cover : G.IsVertexCover S := by
    intro v w hvw
    simp only [G, SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at hvw
    change v.val ∈ C ∨ w.val ∈ C
    rcases hvw.2 with h | h <;> obtain ⟨e, hem, h'⟩ := List.mem_map.mp h <;>
      obtain ⟨a, hca, h''⟩ := (he e hem).2 <;> simp only [Prod.mk.injEq] at h' <;> grind
  have clique : G.IsClique S := fun v hv w hw hne =>
    ((near_iff (i := i) v w).mp (hp _ hv _ hw)).resolve_left hne
  refine ⟨hw, fun e h => (he e h).1, ?_, S, clique,
    SimpleGraph.isIndepSet_compl_iff_isVertexCover.mpr cover⟩
  have hall : V.toFinset = Finset.range i.1 := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun v h => Finset.mem_range.mpr (hv v (List.mem_toFinset.mp h))
    · rw [List.toFinset_card_of_nodup hd, hl, Finset.card_range]
  have dom (v : Fin i.1) : ∃ w ∈ S, G.Reachable v w := by
    obtain ⟨w, hcw, hnear⟩ := ha v (List.mem_toFinset.mp (hall ▸ Finset.mem_range.mpr v.isLt))
    let u : Fin i.1 := ⟨w, hc w hcw⟩
    refine ⟨u, hcw, ?_⟩
    rcases (near_iff (i := i) v u).mp hnear with rfl | hadj
    · exact .rfl
    · exact hadj.reachable
  have : Nonempty (Fin i.1) := ⟨⟨0, hn⟩⟩
  refine ⟨fun v w => ?_⟩
  obtain ⟨a, hsa, hva⟩ := dom v
  obtain ⟨b, hsb, hwb⟩ := dom w
  by_cases hab : a = b
  · exact hva.trans (hab ▸ hwb.symm)
  exact hva.trans ((clique hsa hsb hab).reachable.trans hwb.symm)

private theorem complete {i : SteinerTreeInstance} (h : WellFormed i) :
    ∃ C : List ℕ, C.length ≤ i.1 ∧ (∀ v ∈ C, v < i.1) ∧
      check i.1 i.2.1 (List.range i.1) C = true := by
  classical
  obtain ⟨hw, hu, hc, S, hcl, hi⟩ := h
  let G := SteinerTree.Graph i i.2.1
  have hdom : ∃ T : Set (Fin i.1), G.IsClique T ∧ G.IsVertexCover T ∧
      ∀ v, ∃ w ∈ T, v = w ∨ G.Adj v w := by
    rcases subsingleton_or_nontrivial (Fin i.1) with hs | ht
    · exact ⟨Set.univ, fun v _ w _ hne => (hne (Subsingleton.elim v w)).elim,
        G.isVertexCover_univ, fun v => ⟨v, Set.mem_univ _, .inl rfl⟩⟩
    have cov := SimpleGraph.isIndepSet_compl_iff_isVertexCover.mp hi
    refine ⟨S, hcl, cov, fun v => ?_⟩
    obtain ⟨w, hvw⟩ := hc.preconnected.exists_adj_of_nontrivial v
    rcases cov hvw with h | h
    · exact ⟨v, h, .inl rfl⟩
    · exact ⟨w, h, .inr hvw⟩
  obtain ⟨T, hT, cov, dom⟩ := hdom
  let C := (List.range i.1).filter fun v => decide (∃ hv : v < i.1, (⟨v, hv⟩ : Fin i.1) ∈ T)
  have mem (v : Fin i.1) : v.val ∈ C ↔ v ∈ T := by simp [C, v.isLt]
  have hb : ∀ v ∈ C, v < i.1 := fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
  refine ⟨C, (List.length_filter_le _ _).trans_eq List.length_range, hb, ?_⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    meets, Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hc.nonempty.some.pos, List.length_range⟩, List.nodup_range⟩,
    fun _ h => List.mem_range.mp h⟩, hb⟩, ?_⟩, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨hv, hw', hne, -⟩ := hw.2.1 e he
    let v : Fin i.1 := ⟨e.1, hv⟩
    let w : Fin i.1 := ⟨e.2.1, hw'⟩
    have hadj : G.Adj v w := ⟨fun h => hne (congrArg Fin.val h),
      .inl (List.mem_map.mpr ⟨e, he, rfl⟩)⟩
    refine ⟨hu e he, ?_⟩
    rcases cov hadj with h | h
    · exact ⟨_, (mem v).mpr h, .inl rfl⟩
    · exact ⟨_, (mem w).mpr h, .inr rfl⟩
  · intro v hv w hw
    let a : Fin i.1 := ⟨v, hb v hv⟩
    let b : Fin i.1 := ⟨w, hb w hw⟩
    exact (near_iff (i := i) a b).mpr (or_iff_not_imp_left.mpr (hT ((mem a).mp hv) ((mem b).mp hw)))
  · intro v hv
    let a : Fin i.1 := ⟨v, List.mem_range.mp hv⟩
    obtain ⟨b, hb', hab⟩ := dom a
    exact ⟨_, (mem b).mpr hb', (near_iff (i := i) a b).mpr hab⟩

/-! ### Terminal reachability by breadth-first search -/

private def search (V : List ℕ) (T : Edges) (a : ℕ) : List ℕ :=
  (fun W : List ℕ => V.filter fun v => W.any fun w => near T w v)^[V.length]
    (V.filter fun v => decide (v = a))

private theorem polySearch {α : Type} [BitstringEncoding α] {V : α → List ℕ} {T : α → Edges}
    {a : α → ℕ} (hv : PolyRaw V) (ht : PolyRaw T) (ha : PolyRaw a) :
    PolyRaw (fun z => search (V z) (T z) (a z)) := by
  obtain ⟨q, hq⟩ := hv.length_bound
  unfold search
  refine PolyRaw.iterate_ctx (by fun_prop) hv (by unfold near; fun_prop) q fun z k _ => ?_
  apply le_trans _ (hq z)
  apply length_bitEncode_sublist
  cases k with
  | zero => exact List.filter_sublist
  | succ k => rw [Function.iterate_succ_apply']; exact List.filter_sublist

private theorem mem_search {i : SteinerTreeInstance} {T : Edges} (a b : Fin i.1) :
    b.val ∈ search (List.range i.1) T a ↔ (SteinerTree.Graph i T).Reachable a b := by
  classical
  let G := SteinerTree.Graph i T
  let start := (List.range i.1).filter fun v => decide (v = a.val)
  let step := fun W : List ℕ => (List.range i.1).filter fun v => W.any fun w => near T w v
  have sub (k : ℕ) : (step^[k] start).Sublist (List.range i.1) := by
    cases k with
    | zero => exact List.filter_sublist
    | succ k => rw [Function.iterate_succ_apply']; exact List.filter_sublist
  have loop (k : ℕ) (v : Fin i.1) : v.val ∈ step^[k] start ↔ v ∈ G.bfsStep^[k] {a} := by
    induction k generalizing v with
    | zero => simp [start, v.isLt, Fin.ext_iff]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', SimpleGraph.mem_bfsStep]
      simp only [step, List.mem_filter, List.mem_range, v.isLt, true_and, List.any_eq_true]
      constructor
      · rintro ⟨w, hw, h⟩
        let u : Fin i.1 := ⟨w, List.mem_range.mp ((sub k).subset hw)⟩
        have hu := (ih u).mp hw
        rcases (near_iff (i := i) u v).mp h with heq | hadj
        · exact .inl (heq ▸ hu)
        · exact .inr ⟨u, hu, hadj⟩
      · rintro (h | ⟨u, hu, h⟩)
        · exact ⟨_, (ih v).mpr h, (near_iff (i := i) v v).mpr (.inl rfl)⟩
        · exact ⟨_, (ih u).mpr hu, (near_iff (i := i) u v).mpr (.inr h)⟩
  rw [← SimpleGraph.mem_reachableFinset, SimpleGraph.reachableFinset,
    SimpleGraph.bfsIterate_eq_iterate_bfsStep, Fintype.card_fin, search, List.length_range]
  exact loop _ b

private theorem vertex_bound {i : SteinerTreeInstance} (hi : WellFormed i) :
    i.1 ≤ i.2.1.length + 1 := by
  -- Forgetting the finite vertex bounds embeds the edge set into the listed endpoint pairs.
  classical
  let G := SteinerTree.Graph i i.2.1
  let L := i.2.1.map fun e => s(e.1, e.2.1)
  have hcard : G.edgeFinset.card ≤ L.toFinset.card := by
    refine Finset.card_le_card_of_injOn (Sym2.map Fin.val) ?_
      (Sym2.map.injective Fin.val_injective).injOn
    rintro ⟨v, w⟩ h
    have ha : G.Adj v w := SimpleGraph.mem_edgeFinset.mp h
    simp only [G, SteinerTree.Graph, Cslib.Complexity.Karp.edgeGraph,
      SimpleGraph.fromRel_adj] at ha
    apply List.mem_toFinset.mpr
    rcases ha.2 with h | h <;> obtain ⟨e, hem, heq⟩ := List.mem_map.mp h <;>
      refine List.mem_map.mpr ⟨e, hem, ?_⟩ <;> simp only [Prod.mk.injEq] at heq <;>
      simp [heq.1, heq.2, Sym2.eq_swap]
  have hb := hi.2.2.1.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at hb
  simpa [L] using hb.trans (Nat.add_le_add_right (hcard.trans (List.toFinset_card_le L)) 1)

/-! ### The typed verifier -/

-- The extra entry supplies one more position, not an edge of the graph. Taking the prefix
-- before forming the range caps the work even on malformed instances.
private def vertices (i : SteinerTreeInstance) : List ℕ :=
  List.range (((0, 0, 0) :: i.2.1).take i.1).length

private theorem vertices_eq {i : SteinerTreeInstance} (hi : WellFormed i) :
    vertices i = List.range i.1 := by
  simp only [vertices, List.length_take, List.length_cons, min_eq_left (vertex_bound hi)]

private def verify (z : SteinerTreeInstance × Edges × List ℕ) : Bool :=
  let i := z.1
  let T := i.2.1.filter fun e => decide (e ∈ z.2.1)
  letI : Decidable (SteinerTree.WellFormed i) := by unfold SteinerTree.WellFormed; infer_instance
  decide (SteinerTree.WellFormed i) && check i.1 i.2.1 (vertices i) z.2.2 &&
    decide ((T.map fun e => e.2.2).sum ≤ i.2.2.2) &&
    i.2.2.1.all fun a => i.2.2.1.all fun b => decide (b ∈ search (vertices i) T a)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum polySearch in
private theorem polyVerify : PolyRaw verify := by
  unfold verify check meets near vertices
  simp only [SteinerTree.WellFormed, ← List.dedup_eq_self, ne_eq, List.decide_forall_mem,
    Bool.decide_and, decide_not]
  simp only [Decidable.imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not]
  fun_prop

/-- **STEINER TREE IN SPLIT GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem steinerTreeSplitGraphs_mem_NP :
    steinerTreeSplitGraphsDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod c (polyCanonical_prod c c))
  have de := polyDecodable_list (polyDecodable_prod d (polyDecodable_prod d d))
  refine mem_NP_of_polyRaw
    (polyCanonical_prod c (polyCanonical_prod ce (polyCanonical_prod (polyCanonical_list c) c)))
    (polyDecodable_prod d (polyDecodable_prod de (polyDecodable_prod (polyDecodable_list d) d)))
    (polyCanonical_prod ce (polyCanonical_list c)) (polyDecodable_prod de (polyDecodable_list d))
    (P := fun i => WellFormed i ∧ SteinerTreeFeasible i) (fun x => ?_) polyVerify
    (fun i t h => ?_) (Polynomial.C 6 * (Polynomial.X + 1) ^ 2) ?_
  · cases h : bitDecode (α := SteinerTreeInstance) x <;> simp [steinerTreeSplitGraphsDec, h]
  · simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨hw, hc⟩, hb⟩, hr⟩ := h
    have hi := sound hw hc
    rw [vertices_eq hi] at hr
    exact ⟨hi, _, List.filter_sublist, hb, hw.2.2.2.2, fun a ha ha' b hb hb' =>
      (mem_search (i := i) ⟨a, ha'⟩ ⟨b, hb'⟩).mp (hr a ha b hb)⟩
  · rintro i ⟨hi, T, hs, hb, ht, hr⟩
    obtain ⟨C, hl, hc, hcheck⟩ := complete hi
    refine ⟨(T, C), ?_, ?_⟩
    · have hT : i.2.1.filter (fun e => decide (e ∈ T)) = T := by
        have h := hs.filter (fun e => decide (e ∈ T))
        rw [List.filter_eq_self.mpr (by simp)] at h
        exact (h.eq_of_length_le ((hi.1.1.filter _).subperm fun _ he =>
          of_decide_eq_true (List.mem_filter.mp he).2).length_le).symm
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, vertices_eq hi, hT]
      refine ⟨⟨⟨hi.1, hcheck⟩, hb⟩, fun a ha b hb => ?_⟩
      exact (mem_search (i := i) ⟨a, ht a ha⟩ ⟨b, ht b hb⟩).mpr (hr a ha _ b hb _)
    · have he : (bitEncode i.2.1).length ≤ (bitEncode i).length := by
        simp only [length_bitEncode_prod]; omega
      have hn := (vertex_bound hi).trans
        (Nat.add_le_add_right ((length_le_length_bitEncode _).trans he) 1)
      have hC := bounded_nat_list_encode_length_le C _ (hl.trans hn)
        (fun v h => (hc v h).trans_le hn)
      have hT := (length_bitEncode_sublist hs).trans he
      rw [length_bitEncode_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      dsimp only
      nlinarith only [hC, hT]

end MetaMathlibExt.Complexity.NPComplete.SteinerTreeSplitGraphs
