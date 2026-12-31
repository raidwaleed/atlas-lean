/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ClawFreeDomination
import MathlibExt.Combinatorics.SimpleGraph.RandomlyMatchable

/-!
# Verifying small maximal matchings in subcubic bipartite graphs

The certificate gives a list of dominating edges and a list that contains exactly one endpoint of
every edge. The former need not form a matching: edge domination yields a maximal matching of no
larger size. The degree test counts the distinct neighbors of each endpoint of every edge.
All loops range over lists in the input or certificate, never the binary vertex count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree

open MinimumMaximalMatching (Graph MinimumMaximalMatchingInstance MinimumMaximalMatchingFeasible)
open SimpleGraph BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Edge := ℕ × ℕ

private def unordered (p : Edge) : Sym2 ℕ := s(p.1, p.2)

private abbrev label {n : ℕ} : Sym2 (Fin n) → Sym2 ℕ := Sym2.map Fin.val

variable {n k : ℕ} {es : List Edge}

private theorem listed {e : Sym2 (Fin n)} (he : e ∈ (Graph (n, es, k)).edgeSet) :
    ∃ p ∈ es, unordered p = label e := by
  obtain ⟨⟨u, v⟩⟩ := e
  change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at he
  rcases he.2 with h | h
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, Sym2.eq_swap⟩

private theorem realized (hw : MinimumMaximalMatching.WellFormed (n, es, k)) {p : Edge}
    (hp : p ∈ es) : ∃ e ∈ (Graph (n, es, k)).edgeSet, label e = unordered p := by
  obtain ⟨ha, hb, hab, -⟩ := hw.1.2 p hp
  let a : Fin n := ⟨p.1, ha⟩
  let b : Fin n := ⟨p.2, hb⟩
  exact ⟨s(a, b), (Graph _).mem_edgeSet.mpr ⟨fun h => hab (congrArg Fin.val h), .inl hp⟩, rfl⟩

-- The other endpoints of the edges at `v`, once for each edge.
private def neighbors (es : List Edge) (v : ℕ) : List ℕ :=
  es.flatMap fun p => (if p.1 = v then [p.2] else []) ++ if p.2 = v then [p.1] else []

private theorem mem_neighbors {v w : ℕ} : w ∈ neighbors es v ↔ (v, w) ∈ es ∨ (w, v) ∈ es := by
  simp only [neighbors, List.mem_flatMap, List.mem_append]
  grind

private def subcubic (es : List Edge) : Bool :=
  es.all fun p => decide ((neighbors es p.1).dedup.length ≤ 3) &&
    decide ((neighbors es p.2).dedup.length ≤ 3)

open Classical in
private theorem subcubic_iff (hw : MinimumMaximalMatching.WellFormed (n, es, k)) :
    subcubic es = true ↔ ∀ v, (Graph (n, es, k)).degree v ≤ 3 := by
  have degree (v : Fin n) : (Graph (n, es, k)).degree v = (neighbors es v).dedup.length := by
    rw [← List.card_toFinset, ← card_neighborFinset_eq_degree, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext w
    simp only [Finset.mem_map, mem_neighborFinset, List.mem_toFinset, mem_neighbors]
    refine ⟨fun ⟨_, h, hw⟩ => hw ▸ h.2, fun h => ?_⟩
    have ⟨hlt, hne⟩ : w < n ∧ v.val ≠ w := by have := hw.1.2; grind
    exact ⟨⟨w, hlt⟩, ⟨fun e => hne (congrArg Fin.val e), h⟩, rfl⟩
  simp only [subcubic, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h v => ?_, fun h p hp => ⟨?_, ?_⟩⟩
  · rw [degree]
    by_contra! bad
    obtain ⟨w, hv⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt bad)
    rcases mem_neighbors.mp (List.mem_dedup.mp hv) with hv | hv
    · exact (h _ hv).1.not_gt bad
    · exact (h _ hv).2.not_gt bad
  · exact (degree ⟨p.1, (hw.1.2 p hp).1⟩).symm.trans_le (h _)
  · exact (degree ⟨p.2, (hw.1.2 p hp).2.1⟩).symm.trans_le (h _)

private def hits (p q : Edge) : Bool := decide (p.1 ∈ unordered q) || decide (p.2 ∈ unordered q)

private theorem hits_iff (p q : Edge) : hits p q = true ↔ ∃ x ∈ unordered p, x ∈ unordered q := by
  simp only [hits, unordered, Bool.or_eq_true, decide_eq_true_eq, Sym2.mem_iff, or_and_right,
    exists_or, exists_eq_left]

private def dominates (es ds : List Edge) : Bool :=
  es.all fun p => ds.any fun q => decide (q ∈ es) && hits p q

private theorem dominating_sound (hw : MinimumMaximalMatching.WellFormed (n, es, k))
    {ds : List Edge} (hsize : ds.length ≤ k) (hd : dominates es ds = true) :
    MinimumMaximalMatchingFeasible (n, es, k) := by
  classical
  let G := Graph (n, es, k)
  let D := Finset.univ.filter fun e : G.edgeSet => label e.val ∈ ds.map unordered
  have small : D.card ≤ k := by
    have hinj : Function.Injective (fun e : G.edgeSet => label e.val) :=
      (Sym2.map.injective Fin.val_injective).comp Subtype.val_injective
    refine (Finset.card_le_card_of_injOn _ (t := (ds.map unordered).toFinset) ?_ hinj.injOn).trans
      ((List.toFinset_card_le _).trans (by simpa using hsize))
    exact fun _ he => List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
  have dom : G.lineGraph.IsDominating D := by
    intro e
    obtain ⟨p, hp, eq⟩ := listed (k := k) e.property
    simp only [dominates, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hits_iff] at hd
    obtain ⟨q, hqd, hq, x, hx, hy⟩ := hd p hp
    rw [eq, Sym2.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    obtain ⟨f, hf, ef⟩ := realized hw hq
    have hD : (⟨f, hf⟩ : G.edgeSet) ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, List.mem_map.mpr ⟨q, hqd, ef.symm⟩⟩
    by_cases he : (⟨f, hf⟩ : G.edgeSet) = e
    · exact .inl (he ▸ hD)
    rw [← ef, Sym2.mem_map] at hy
    obtain ⟨w, hw', hval⟩ := hy
    exact .inr ⟨_, hD, lineGraph_adj_iff_exists.mpr ⟨he, v, Fin.ext hval ▸ hw', hv⟩⟩
  obtain ⟨M, hmax, -, hcard⟩ := G.exists_maximal_matching_of_edge_dominating dom
    (Finset.empty_subset D) (by simp [SimpleGraph.IsIndepSet])
  rw [← Set.coe_ncard_eq_encard] at hcard
  refine ⟨M, hmax.1, le_trans (by exact_mod_cast hcard : M.edgeSet.ncard ≤ D.card) small, ?_⟩
  intro u v huv _
  by_cases hu : u ∈ M.verts
  · obtain ⟨w, hw', -⟩ := hmax.1 hu
    exact ⟨w, .inl hw'⟩
  have hv : v ∈ M.verts := by
    by_contra hn
    exact (RandomMatching.maximal_iff_no_free_edge hmax.1).mp hmax hu hn huv
  obtain ⟨w, hw', -⟩ := hmax.1 hv
  exact ⟨w, .inr hw'⟩

private theorem dominating_complete (hw : MinimumMaximalMatching.WellFormed (n, es, k))
    (hf : MinimumMaximalMatchingFeasible (n, es, k)) :
    ∃ ds : List Edge, ds.length ≤ k ∧ (∀ q ∈ ds, q ∈ es) ∧ dominates es ds = true := by
  classical
  obtain ⟨M, -, hsize, hmax⟩ := hf
  choose edge hmem heq using fun e : M.edgeSet => listed (k := k) (M.edgeSet_subset e.property)
  refine ⟨(Finset.univ : Finset M.edgeSet).toList.map edge, ?_, ?_, ?_⟩
  · simpa only [List.length_map, Finset.length_toList, Finset.card_univ,
      Set.fintypeCard_eq_ncard] using hsize
  · exact fun q hq => by obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq; exact hmem e
  · simp only [dominates, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, hits_iff]
    intro p hp
    obtain ⟨⟨⟨u, v⟩⟩, huv, eq⟩ := realized hw hp
    have hit : ∃ e : M.edgeSet, ∃ z ∈ s(u, v), z ∈ e.val := by
      by_cases hm : M.Adj u v
      · exact ⟨⟨s(u, v), hm⟩, u, Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩
      obtain ⟨w, hw' | hw'⟩ := hmax u v huv hm
      · exact ⟨⟨s(u, w), hw'⟩, u, Sym2.mem_mk_left .., Sym2.mem_mk_left ..⟩
      · exact ⟨⟨s(v, w), hw'⟩, v, Sym2.mem_mk_right .., Sym2.mem_mk_left ..⟩
    obtain ⟨e, z, hz, hz'⟩ := hit
    refine ⟨edge e, List.mem_map.mpr ⟨e, by simp, rfl⟩, hmem e, z.val, ?_, ?_⟩
    · rw [← eq]; exact Sym2.mem_map.mpr ⟨z, hz, rfl⟩
    · rw [heq]; exact Sym2.mem_map.mpr ⟨z, hz', rfl⟩

/-! ## The verifier -/

private abbrev Certificate := List Edge × List ℕ

-- The first list of `c` holds the dominating edges. The second list separates the endpoints of
-- every edge.
private def Check (i : MinimumMaximalMatchingInstance) (c : Certificate) : Prop :=
  MinimumMaximalMatching.WellFormed i ∧ (∀ e ∈ i.2.1, e.1 ∈ c.2 ↔ e.2 ∉ c.2) ∧
    subcubic i.2.1 = true ∧ c.1.length ≤ i.2.2 ∧ dominates i.2.1 c.1 = true

private instance instDecidableCheck (i : MinimumMaximalMatchingInstance) (c : Certificate) :
    Decidable (Check i c) := by
  unfold Check MinimumMaximalMatching.WellFormed
  infer_instance

private theorem sound {i : MinimumMaximalMatchingInstance} {c : Certificate} (h : Check i c) :
    WellFormed i ∧ MinimumMaximalMatchingFeasible i := by
  obtain ⟨hw, hc, hd, hs, dom⟩ := h
  refine ⟨⟨hw, ?_, (subcubic_iff hw).mp hd⟩, dominating_sound hw hs dom⟩
  exact (Coloring.mk (fun v : Fin i.1 => decide (v.val ∈ c.2)) fun {u v} h => by
    have := h.2.imp (hc _) (hc _)
    grind).colorable

private theorem complete {i : MinimumMaximalMatchingInstance} (hw : WellFormed i)
    (hf : MinimumMaximalMatchingFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ (bitEncode i).length ^ 2 := by
  classical
  obtain ⟨n, es, k⟩ := i
  obtain ⟨hw, ⟨col⟩, hd⟩ := hw
  obtain ⟨ds, hds, hsub, dom⟩ := dominating_complete hw hf
  let C := (es.flatMap fun e => [e.1, e.2]).filter fun v => ∃ h : v < n, col ⟨v, h⟩ = 0
  refine ⟨(ds, C), ⟨hw, fun e he => ?_, (subcubic_iff hw).mpr hd, hds, dom⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.1.2 e he
    have mem {v : ℕ} (h : v < n) (hv : v = e.1 ∨ v = e.2) : v ∈ C ↔ col ⟨v, h⟩ = 0 := by grind
    have := col.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩) ⟨by simpa using h₃, .inl he⟩
    rw [mem h₁ (.inl rfl), mem h₂ (.inr rfl)]
    omega
  · have hE := PolyRaw.length_le_encode_list es
    have hD := (PolyRaw.length_encode_list_le ds _ fun q hq =>
      PolyRaw.length_encode_mem_le (hsub q hq)).trans
        (Nat.mul_le_mul_right _ ((hds.trans hw.2.2).trans hE))
    have hC := (PolyRaw.length_encode_list_le C (bitEncode n).length fun v hv =>
      PolyRaw.length_encode_nat_mono (of_decide_eq_true (List.mem_filter.mp hv).2).fst.le).trans
        (Nat.mul_le_mul_right _ (show C.length ≤ 2 * (bitEncode es).length from
          (List.length_filter_le _ _).trans (by simp; omega)))
    simp only [PolyRaw.length_encode_prod]
    refine le_trans ?_ (Nat.pow_le_pow_left
      (show 2 * ((bitEncode n).length + (bitEncode es).length) + 2 ≤ _ by omega) 2)
    nlinarith [Nat.zero_le ((bitEncode n).length * (bitEncode es).length)]

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : MinimumMaximalMatchingInstance × Certificate =>
    decide (Check q.1 q.2) := by
  simp only [Check, MinimumMaximalMatching.WellFormed, subcubic, neighbors, dominates, hits,
    unordered, Sym2.mem_iff, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, Bool.decide_iff_dist, beq_eq_decide, List.decide_forall_mem, Bool.decide_eq_true]
  fun_prop

/-- **MINIMUM MAXIMAL MATCHING belongs to NP on bipartite graphs of maximum degree 3.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem minimumMaximalMatchingBipartiteDegreeThree_mem_NP :
    minimumMaximalMatchingBipartiteDegreeThreeDec ∈ Cslib.Complexity.NP := by
  have ce := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have de := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (α := MinimumMaximalMatchingInstance) (β := Certificate)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod ce polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod de polyDecodable_nat))
    (polyCanonical_prod ce (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod de (polyDecodable_list polyDecodable_nat))
    (P := fun i => WellFormed i ∧ MinimumMaximalMatchingFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X ^ 2) fun i h => ?_
  · cases h : bitDecode (α := MinimumMaximalMatchingInstance) x <;>
      simp [minimumMaximalMatchingBipartiteDegreeThreeDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MinimumMaximalMatchingBipartiteDegreeThree
