/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CompetitiveLocationMedianoidDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.DominatingSet.Hardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# SAT reduces to DISCRETE (r|X_p)-MEDIANOID

This module proves `satDec_polyManyOneRed_competitiveLocationMedianoid`. The reduction goes
through VERTEX COVER and DOMINATING SET.

Let `(n, E, K)` be a DOMINATING SET instance. Give every edge of `E` length `1`, add a hub `n`
joined to every vertex by an edge of length `2`, and let the hub hold the only existing facility.
The original vertices have weight `1` and the hub has weight `0`. There are `min K n` new
facilities, and the target is `n`, the total weight, so every original vertex must be captured.
Every walk from an original vertex to the hub has length at least `2`, and the direct edge attains
it. So a customer is captured exactly when a new facility is at its vertex or at a neighbour of
its vertex in the original graph, that is, when the new facilities dominate it.

The new instance lists all `n` vertices, so `n` must be polynomial in the length of the input. It
is, because the VERTEX COVER instance is given by its adjacency table.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open DominatingSet (DominatingSetInstance DominatingSetFeasible dominatingSetDec
  coverToDomination polyCover coverToDomination_correct)

/-! ### The instance -/

private def medianoidOf (i : DominatingSetInstance) : CompetitiveLocationMedianoidInstance :=
  (i.1 + 1, (i.2.1.map fun e => (e.1, e.2, 1)) ++ (List.range i.1).map fun v => (v, i.1, 2),
    ((List.range i.1).map fun _ => 1) ++ [0], [i.1], min i.2.2 i.1, i.1)

-- The original vertices in the new instance.
private def vert (i : DominatingSetInstance) (v : Fin i.1) : Fin (medianoidOf i).1 :=
  ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩

private theorem vert_injective (i : DominatingSetInstance) : Function.Injective (vert i) := by
  intro v u h
  have hval : (vert i v).val = (vert i u).val := congrArg Fin.val h
  exact Fin.ext hval

private theorem endpoints_medianoidOf (i : DominatingSetInstance) :
    endpoints (medianoidOf i) = i.2.1 ++ (List.range i.1).map fun v => (v, i.1) := by
  simp [endpoints, medianoidOf, Function.comp_def]

private theorem mem_endpoints {i : DominatingSetInstance} {a b : ℕ} :
    (a, b) ∈ endpoints (medianoidOf i) ↔ (a, b) ∈ i.2.1 ∨ a < i.1 ∧ b = i.1 := by
  rw [endpoints_medianoidOf, List.mem_append, List.mem_map]
  refine or_congr_right ⟨?_, fun ⟨h, hb⟩ => ⟨a, List.mem_range.mpr h, by rw [hb]⟩⟩
  rintro ⟨v, hv, he⟩
  cases he
  exact ⟨List.mem_range.mp hv, rfl⟩

private theorem mem_edges {i : DominatingSetInstance} {e : ℕ × ℕ × ℕ} :
    e ∈ (medianoidOf i).2.1 ↔
      (e.1, e.2.1) ∈ i.2.1 ∧ e.2.2 = 1 ∨ e.1 < i.1 ∧ e.2.1 = i.1 ∧ e.2.2 = 2 := by
  obtain ⟨a, b, l⟩ := e
  simp only [medianoidOf, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨⟨u, v⟩, h, rfl, rfl, rfl⟩ | ⟨v, h, rfl, rfl, rfl⟩)
    · exact Or.inl ⟨h, rfl⟩
    · exact Or.inr ⟨h, rfl, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl, rfl⟩)
    · exact Or.inl ⟨(a, b), h, rfl, rfl, rfl⟩
    · exact Or.inr ⟨a, h, rfl, rfl, rfl⟩

-- The new instance is well formed exactly when the old one is.
private theorem wellFormed_iff (i : DominatingSetInstance) :
    WellFormed (medianoidOf i) ↔ DominatingSet.WellFormed i := by
  have hlen : (medianoidOf i).2.2.1.length = (medianoidOf i).1 := by simp [medianoidOf]
  have hfac : ∀ x ∈ (medianoidOf i).2.2.2.1, x < (medianoidOf i).1 := by simp [medianoidOf]
  constructor
  · rintro ⟨⟨hnd, he⟩, -⟩
    rw [endpoints_medianoidOf] at hnd
    refine ⟨hnd.of_append_left, fun ⟨a, b⟩ hab => ?_⟩
    obtain ⟨ha, hb, hne, hrev, -⟩ := he (a, b, 1) (mem_edges.mpr (Or.inl ⟨hab, rfl⟩))
    simp only [mem_endpoints, not_or, not_and] at hne hrev
    replace ha : a < i.1 + 1 := ha
    replace hb : b < i.1 + 1 := hb
    -- An edge of `E` at the hub would repeat or reverse a spoke.
    have hbn : b ≠ i.1 := by
      rintro rfl
      exact (List.disjoint_of_nodup_append hnd) hab
        (List.mem_map.mpr ⟨a, List.mem_range.mpr (by omega), rfl⟩)
    have hbl : b < i.1 := by omega
    have han : a ≠ i.1 := hrev.2 hbl
    exact ⟨show a < i.1 by omega, hbl, hne, hrev.1⟩
  · rintro ⟨hnd, he⟩
    refine ⟨⟨?_, fun ⟨a, b, l⟩ hab => ?_⟩, hlen, hfac⟩
    · rw [endpoints_medianoidOf]
      refine List.nodup_append.mpr ⟨hnd, List.nodup_range.map fun u v h => congrArg Prod.fst h, ?_⟩
      rintro ⟨a, b⟩ ha _ hb rfl
      obtain ⟨v, -, hv⟩ := List.mem_map.mp hb
      cases hv
      exact lt_irrefl _ (he _ ha).2.1
    · simp only [mem_endpoints, not_or, not_and]
      change a < i.1 + 1 ∧ b < i.1 + 1 ∧ _
      rcases mem_edges.mp hab with ⟨h, hl⟩ | ⟨h, hb, hl⟩ <;> simp only at h hl
      · obtain ⟨ha, hb, hne, hrev⟩ := he _ h
        simp only at ha hb hne hrev
        exact ⟨by omega, by omega, hne, ⟨hrev, fun _ => ha.ne⟩, by omega⟩
      · simp only at hb
        subst hb
        exact ⟨by omega, by omega, h.ne, ⟨fun hm => lt_irrefl _ (he _ hm).1,
          fun hn => absurd hn (lt_irrefl _)⟩, by omega⟩

/-! ### Walks -/

section Walks

variable {i : DominatingSetInstance} (hi : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1)

private theorem adj_iff {v w : Fin (medianoidOf i).1} : (Graph (medianoidOf i)).Adj v w ↔
    v ≠ w ∧ ((v.val, w.val) ∈ endpoints (medianoidOf i) ∨
      (w.val, v.val) ∈ endpoints (medianoidOf i)) :=
  SimpleGraph.fromRel_adj _ _ _

include hi in
-- An edge at the hub has length `2`, and every other edge has length `1`.
private theorem edgeLength_eq {v w : Fin (medianoidOf i).1}
    (h : (Graph (medianoidOf i)).Adj v w) :
    edgeLength (medianoidOf i) s(v, w) = if v.val = i.1 ∨ w.val = i.1 then 2 else 1 := by
  unfold edgeLength
  cases hf : (medianoidOf i).2.1.find? fun e => Sym2.map Fin.val s(v, w) = s(e.1, e.2.1) with
  | none =>
    have hno (e : ℕ × ℕ × ℕ) (he : e ∈ (medianoidOf i).2.1) :
        s(v.val, w.val) ≠ s(e.1, e.2.1) :=
      fun heq => List.find?_eq_none.mp hf e he (decide_eq_true heq)
    rcases (adj_iff.mp h).2 with hm | hm <;> obtain ⟨e, he, heq⟩ := List.mem_map.mp hm <;>
      refine absurd ?_ (hno e he) <;> rw [Prod.mk.injEq] at heq
    · rw [heq.1, heq.2]
    · rw [heq.1, heq.2]
      exact Sym2.eq_swap
  | some e =>
    have hs := List.find?_some hf
    simp only [decide_eq_true_eq, Sym2.map_mk, Sym2.eq_iff] at hs
    simp only [Option.map_some, Option.getD_some]
    rcases mem_edges.mp (List.mem_of_find?_eq_some hf) with ⟨hm, hl⟩ | ⟨ha, hb, hl⟩
    · have := hi _ hm
      simp only at this
      rw [ite_eq_right (by omega), hl]
    · rw [ite_eq_left (by omega), hl]

include hi in
private theorem edgeLength_pos {v w : Fin (medianoidOf i).1}
    (h : (Graph (medianoidOf i)).Adj v w) : 1 ≤ edgeLength (medianoidOf i) s(v, w) := by
  rw [edgeLength_eq hi h]
  split_ifs <;> omega

private theorem walkLength_cons {v w u : Fin (medianoidOf i).1}
    (h : (Graph (medianoidOf i)).Adj v w) (p : (Graph (medianoidOf i)).Walk w u) :
    walkLength (medianoidOf i) (.cons h p) =
      edgeLength (medianoidOf i) s(v, w) + walkLength (medianoidOf i) p := by
  simp [walkLength]

include hi in
-- Every walk from an original vertex to the hub has length at least `2`.
private theorem two_le_walkLength {v u : Fin (medianoidOf i).1}
    (p : (Graph (medianoidOf i)).Walk v u) (hv : v.val ≠ i.1) (hu : u.val = i.1) :
    2 ≤ walkLength (medianoidOf i) p := by
  induction p with
  | nil => exact absurd hu hv
  | @cons v w u h p ih =>
    rw [walkLength_cons]
    by_cases hw : w.val = i.1
    · rw [edgeLength_eq hi h, ite_eq_left (Or.inr hw)]
      omega
    · exact (ih hw hu).trans (Nat.le_add_left _ _)

include hi in
-- A walk of length less than `2` has at most one edge.
private theorem eq_or_adj_of_walkLength_lt {v u : Fin (medianoidOf i).1}
    (p : (Graph (medianoidOf i)).Walk v u) (hp : walkLength (medianoidOf i) p < 2) :
    v = u ∨ (Graph (medianoidOf i)).Adj v u := by
  cases p with
  | nil => exact Or.inl rfl
  | cons h p =>
    cases p with
    | nil => exact Or.inr h
    | cons h' p =>
      rw [walkLength_cons, walkLength_cons] at hp
      have := edgeLength_pos hi h
      have := edgeLength_pos hi h'
      omega

private theorem adj_hub {v u : Fin (medianoidOf i).1} (hv : v.val < i.1) (hu : u.val = i.1) :
    (Graph (medianoidOf i)).Adj v u :=
  adj_iff.mpr ⟨fun h => by rw [h] at hv; omega, Or.inl (mem_endpoints.mpr (Or.inr ⟨hv, hu⟩))⟩

-- Two original vertices are adjacent in the new graph exactly when they are in the old one.
private theorem adj_vert {v u : Fin i.1} :
    (Graph (medianoidOf i)).Adj (vert i v) (vert i u) ↔ (DominatingSet.Graph i).Adj u v := by
  rw [adj_iff, DominatingSet.Graph, edgeGraph, SimpleGraph.fromRel_adj, mem_endpoints,
    mem_endpoints]
  have := v.isLt
  have := u.isLt
  refine and_congr ((vert_injective i).ne_iff.trans ne_comm) ?_
  change ((v.val, u.val) ∈ i.2.1 ∨ v.val < i.1 ∧ u.val = i.1) ∨
    ((u.val, v.val) ∈ i.2.1 ∨ u.val < i.1 ∧ v.val = i.1) ↔ _
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inr h
    · omega
    · exact Or.inl h
    · omega
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inl h)

include hi in
-- The new facilities capture the customer at `v` exactly when they dominate `v`.
private theorem captured_iff (Y : Finset (Fin (medianoidOf i).1)) (v : Fin i.1) :
    Captured (medianoidOf i) Y (vert i v) ↔
      ∃ u : Fin i.1, vert i u ∈ Y ∧ (u = v ∨ (DominatingSet.Graph i).Adj u v) := by
  have hv (u : Fin i.1) : (vert i u).val ≠ i.1 := u.isLt.ne
  constructor
  · rintro ⟨y, hy, p, hp⟩
    -- The direct edge to the hub has length `2`.
    let hub : Fin (medianoidOf i).1 := ⟨i.1, Nat.lt_succ_self _⟩
    have hh := adj_hub (i := i) (v := vert i v) (u := hub) v.isLt rfl
    have hlt := hp hub (List.mem_singleton.mpr rfl) (.cons hh .nil)
    rw [walkLength_cons, edgeLength_eq hi hh, ite_eq_left (Or.inr rfl)] at hlt
    replace hlt : walkLength (medianoidOf i) p < 2 := hlt
    have hyn : y.val ≠ i.1 := fun h => (two_le_walkLength hi p (hv v) h).not_gt hlt
    have hyl : y.val < i.1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp y.isLt) hyn
    refine ⟨⟨y.val, hyl⟩, hy, ?_⟩
    rcases eq_or_adj_of_walkLength_lt hi p hlt with h | h
    · exact Or.inl (Fin.ext (congrArg Fin.val h).symm)
    · exact Or.inr (adj_vert.mp h)
  · rintro ⟨u, hu, h⟩
    have far (x : Fin (medianoidOf i).1) (hx : x.val ∈ (medianoidOf i).2.2.2.1)
        (q : (Graph (medianoidOf i)).Walk (vert i v) x) : 2 ≤ walkLength (medianoidOf i) q :=
      two_le_walkLength hi q (hv v) (List.mem_singleton.mp hx)
    rcases h with rfl | h
    · exact ⟨_, hu, .nil, fun x hx q => lt_of_lt_of_le Nat.zero_lt_two (far x hx q)⟩
    · have ha := adj_vert.mpr h
      refine ⟨_, hu, .cons ha .nil, fun x hx q => lt_of_lt_of_le ?_ (far x hx q)⟩
      rw [walkLength_cons, edgeLength_eq hi ha, ite_eq_right (not_or.mpr ⟨hv v, hv u⟩)]
      exact Nat.one_lt_two

end Walks

/-! ### The captured weight -/

private theorem weight_eq (i : DominatingSetInstance) (v : Fin (medianoidOf i).1) :
    weight (medianoidOf i) v = if v.val = i.1 then 0 else 1 := by
  have hv : v.val < i.1 + 1 := v.isLt
  change (((List.range i.1).map fun _ => 1) ++ [0]).getD v.val 0 = _
  split_ifs with h
  · rw [List.getD_append_right _ _ _ _ (by simp [h])]
    simp [h]
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp

-- With weight `0` at the vertex `n` and `1` at the vertices below `n`, a set of vertices has weight
-- at least `n` exactly when it holds every vertex below `n`.
private theorem le_sum_iff {n m : ℕ} (hm : m = n + 1) (P : Fin m → Prop) [DecidablePred P]
    (w : Fin m → ℕ) (hw : ∀ v, w v = if v.val = n then 0 else 1) :
    n ≤ ∑ v ∈ Finset.univ.filter P, w v ↔ ∀ v, v.val ≠ n → P v := by
  subst hm
  have hsum : ∑ v ∈ Finset.univ.filter P, w v =
      (Finset.univ.filter fun v : Fin n => P v.castSucc).card := by
    rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.card_filter]
    simp [hw, (Fin.isLt _).ne]
  rw [hsum]
  constructor
  · intro h v hv
    have hu := Finset.eq_univ_of_card (Finset.univ.filter fun v : Fin n => P v.castSucc)
      (le_antisymm (Finset.card_le_univ _) (by simpa using h))
    have hvn : v.val < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt) hv
    have hmem := Finset.mem_univ (⟨v.val, hvn⟩ : Fin n)
    rw [← hu, Finset.mem_filter] at hmem
    exact hmem.2
  · intro h
    rw [Finset.filter_true_of_mem fun v _ => h v.castSucc v.isLt.ne, Finset.card_univ,
      Fintype.card_fin]

private theorem feasible_iff {i : DominatingSetInstance}
    (hi : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1) :
    CompetitiveLocationMedianoidFeasible (medianoidOf i) ↔ DominatingSetFeasible i := by
  classical
  have hsum (Y : Finset (Fin (medianoidOf i).1)) :
      i.1 ≤ ∑ v ∈ Finset.univ.filter (Captured (medianoidOf i) Y), weight (medianoidOf i) v ↔
        ∀ v : Fin i.1, ∃ u : Fin i.1, vert i u ∈ Y ∧
          (u = v ∨ (DominatingSet.Graph i).Adj u v) := by
    refine (le_sum_iff (n := i.1) (m := (medianoidOf i).1) rfl (Captured (medianoidOf i) Y) _
      (weight_eq i)).trans ?_
    constructor
    · exact fun h v => (captured_iff hi Y v).mp (h _ v.isLt.ne)
    · intro h v hv
      exact (captured_iff hi Y ⟨v.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp v.isLt) hv⟩).mpr (h _)
  constructor
  · rintro ⟨Y, hY, hW⟩
    replace hY : Y.card = min i.2.2 i.1 := hY
    refine ⟨Finset.univ.filter fun u : Fin i.1 => vert i u ∈ Y, ?_, fun v => ?_⟩
    · refine (Finset.card_le_card_of_injOn (vert i) (fun u hu => ?_)
        (vert_injective i).injOn).trans (hY.le.trans (min_le_left _ _))
      exact (Finset.mem_filter.mp hu).2
    · obtain ⟨u, hu, rfl | h⟩ := (hsum Y).mp (by convert hW; rfl) v
      · exact Or.inl (by simpa using hu)
      · exact Or.inr ⟨u, by simpa using hu, h⟩
  · rintro ⟨S, hS, hdom⟩
    have hSn : S.card ≤ i.1 := by simpa using S.card_le_univ
    obtain ⟨T, hST, hT⟩ := Finset.exists_superset_card_eq (n := min i.2.2 i.1)
      (le_min hS hSn) (by simp)
    let Y : Finset (Fin (medianoidOf i).1) := T.map ⟨vert i, vert_injective i⟩
    have hY : Y.card = min i.2.2 i.1 := (Finset.card_map _).trans hT
    refine ⟨Y, hY, ?_⟩
    have key := (hsum Y).mpr fun v => by
      rcases hdom v with h | ⟨u, hu, h⟩
      · exact ⟨v, Finset.mem_map_of_mem _ (hST h), Or.inl rfl⟩
      · exact ⟨u, Finset.mem_map_of_mem _ (hST hu), Or.inr h⟩
    convert key
    rfl

/-! ### The reduction -/

-- The DOMINATING SET instance of a VERTEX COVER string, or a malformed one when the string is not
-- a VERTEX COVER instance.
private def source (x : List Bool) : DominatingSetInstance :=
  (bitDecode (coverToDomination x)).elim (1, [(0, 0)], 0) id

private theorem decode_nil : bitDecode (α := DominatingSetInstance) [] = none := rfl

private theorem source_le (x : List Bool) : (source x).1 ≤ x.length + 1 := by
  unfold source coverToDomination
  cases hx : decodeKG x with
  | none => simp [decode_nil]
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    obtain rfl := decodeKG_eq_some_iff.mp hx
    simp only
    split_ifs with h
    · have hl : (Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect.edgesOfBits
          n bits).length ≤ bits.length :=
        (List.length_filterMap_le _ _).trans (by simp)
      simp only [bitDecode_bitEncode, Option.elim_some, id_eq, DominatingSet.incidenceInstance,
        encodeKG, List.length_append, List.length_cons, List.length_replicate]
      omega
    · simp [decode_nil]

private theorem polySource : PolyRaw source := by
  have hpair : PolyCanonical (ℕ × ℕ) := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hpairD : FrameLoop.PolyDecodable (ℕ × ℕ) :=
    FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat FrameLoop.polyDecodable_nat
  exact PolyRaw.of_bits (polyCover.comp (PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hpair) polyCanonical_nat))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
      (FrameLoop.polyDecodable_prod (FrameLoop.polyDecodable_list hpairD)
        FrameLoop.polyDecodable_nat))
    PolyRaw.id (1, [(0, 0)], 0)))

private theorem polyMedianoid : PolyRaw fun x => medianoidOf (source x) := by
  have hs := polySource
  have hn : PolyRaw fun x => (source x).1 := by fun_prop
  have hK : PolyRaw fun x => (source x).2.2 := by fun_prop
  have hr : PolyRaw fun x => List.range (source x).1 :=
    PolyRaw.range hn (Polynomial.X + 1) fun x => (source_le x).trans (by
      simpa using PolyRaw.length_le_encode_list x)
  have hmin : PolyRaw fun x => min (source x).2.2 (source x).1 :=
    (PolyRaw.ite (PolyRaw.le hK hn) hK hn).congr fun x => by simp [min_def]
  unfold medianoidOf
  fun_prop

private theorem reduce_correct (x : List Bool) :
    vertexCoverDec x = competitiveLocationMedianoidDec (bitEncode (medianoidOf (source x))) := by
  have hsrc : dominatingSetDec (coverToDomination x) = true ↔
      DominatingSet.WellFormed (source x) ∧ DominatingSetFeasible (source x) := by
    unfold dominatingSetDec source
    cases bitDecode (α := DominatingSetInstance) (coverToDomination x) with
    | none => simp [DominatingSet.WellFormed]
    | some i => simp
  rw [coverToDomination_correct, Bool.eq_iff_iff, hsrc]
  simp only [competitiveLocationMedianoidDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_iff]
  exact and_congr_right fun h =>
    (feasible_iff fun e he => ⟨(h.2 e he).1, (h.2 e he).2.1⟩).symm

/-- **SAT reduces to DISCRETE (r|X_p)-MEDIANOID.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Hakimi (1983); Lazar and Tamir (2013). -/
public theorem satDec_polyManyOneRed_competitiveLocationMedianoid :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec competitiveLocationMedianoidDec :=
  (vertexCoverDec_npHard _ Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨fun x => bitEncode (medianoidOf (source x)),
      polyMedianoid.isPolyTime.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.CompetitiveLocationMedianoid
