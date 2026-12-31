/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SpanningTreeFewBranchVerticesDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.List.FinRange

/-!
# SPANNING TREE WITH AT MOST K BRANCH VERTICES belongs to NP

A certificate lists at most `K` exceptions and one record `(v, d, a, b)` per vertex, in order.
Vertex `v` allows only neighbours `a` and `b`, unless it is an exception. Keep exactly the input
edges that both endpoints allow. Each nonzero vertex must have a kept edge to a record of smaller
depth `d`. This makes the kept graph connected. Taking a spanning tree can only decrease degrees,
so every branch vertex belongs to the exception list. Conversely, a solution supplies the
exceptions, the two neighbour slots at each non-branch vertex and depths given by distance to `0`.

The verifier is a Boolean test on the decoded instance and certificate. It also checks that the
edge list is well formed. All loops run over supplied lists, not over the values of binary numbers.
On a yes-instance, every vertex except `0` occurs in the edge list `E`, so one record per vertex
makes at most `2 |E| + 1` records.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev VRec := ℕ × ℕ × ℕ × ℕ

private abbrev Certificate := List ℕ × List VRec

private instance decidableWellFormed (i : SpanningTreeFewBranchVerticesInstance) :
    Decidable (WellFormed i) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def allows (B : List ℕ) (r : VRec) (u : ℕ) : Bool :=
  B.any (fun b => decide (r.1 = b)) || decide (u = r.2.2.1) || decide (u = r.2.2.2)

private def joins (v u : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (e = (v, u)) || decide (e = (u, v))

private def parentStep (E : List (ℕ × ℕ)) (B : List ℕ) (r s : VRec) : Bool :=
  decide (s.2.1 < r.2.1) && allows B r s.1 && allows B s r.1 && E.any (joins r.1 s.1)

private def branchCheck (i : SpanningTreeFewBranchVerticesInstance) (c : Certificate) : Bool :=
  decide (WellFormed i) && !(decide (i.2.2 < c.1.length)) && decide (0 < i.1) &&
    decide (c.2.length = i.1) && decide (c.2.map Prod.fst = List.range c.2.length) &&
    c.2.all fun r => decide (r.1 = 0) || c.2.any (parentStep i.2.1 c.1 r)

private theorem allows_iff {B : List ℕ} {r : VRec} {u : ℕ} :
    allows B r u = true ↔ r.1 ∈ B ∨ u = r.2.2.1 ∨ u = r.2.2.2 := by
  simp [allows, List.any_eq_true, or_assoc]

private theorem joins_iff {E : List (ℕ × ℕ)} {v u : ℕ} :
    E.any (joins v u) = true ↔ (v, u) ∈ E ∨ (u, v) ∈ E := by
  simp [joins, List.any_eq_true, and_or_left, exists_or]

private theorem sound {n K : ℕ} {E : List (ℕ × ℕ)} {B : List ℕ} {R : List VRec}
    (h : branchCheck (n, E, K) (B, R) = true) :
    WellFormed (n, E, K) ∧ SpanningTreeFewBranchVerticesFeasible (n, E, K) := by
  classical
  simp only [branchCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hw, hk⟩, hn⟩, hlen⟩, hkeys⟩, hp⟩ := h
  rw [hlen] at hkeys
  let root : Fin n := ⟨0, hn⟩
  have hrows : ∀ v : Fin n, ∃ r ∈ R, r.1 = v.val := fun v =>
    List.mem_map.mp (hkeys ▸ List.mem_range.mpr v.isLt)
  choose row hrow hkey using hrows
  -- Keep only edges allowed by both endpoints.
  let H : SimpleGraph (Fin n) := {
    Adj := fun v u => (Graph (n, E, K)).Adj v u ∧ allows B (row v) u ∧ allows B (row u) v
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hstep (v : Fin n) (hv : v ≠ root) :
      ∃ u, H.Adj v u ∧ (row u).2.1 < (row v).2.1 := by
    obtain h0 | ⟨s, hs, hpar⟩ := hp _ (hrow v)
    · exact (hv (Fin.ext ((hkey v).symm.trans h0))).elim
    let u : Fin n := ⟨s.1, List.mem_range.mp (hkeys ▸ List.mem_map_of_mem hs)⟩
    have heq : row u = s :=
      List.inj_on_of_nodup_map (hkeys ▸ List.nodup_range) (hrow u) hs (hkey u)
    rw [← heq] at hpar
    simp only [parentStep, Bool.and_eq_true, joins_iff, decide_eq_true_eq, hkey] at hpar
    obtain ⟨⟨⟨hd, hvu⟩, huv⟩, he⟩ := hpar
    have hne' : v ≠ u := by rintro rfl; exact (lt_irrefl _ hd)
    exact ⟨u, ⟨⟨hne', he⟩, hvu, huv⟩, hd⟩
  have reach (v : Fin n) : H.Reachable v root := by
    induction v using (measure fun v => (row v).2.1).wf.induction with
    | h v ih =>
      by_cases hv : v = root
      · rw [hv]
      obtain ⟨u, ha', hd⟩ := hstep v hv
      exact ha'.reachable.trans (ih u hd)
  have : Nonempty (Fin n) := ⟨root⟩
  have hconn : H.Connected := ⟨fun u v => (reach u).trans (reach v).symm⟩
  obtain ⟨T, hTH, ht⟩ := hconn.exists_isTree_le
  refine ⟨hw, T, fun _ _ h => (hTH h).1, ht, ?_⟩
  change (Finset.univ.filter fun v => 2 < T.degree v).card ≤ K
  rw [← Finset.card_map Fin.valEmbedding]
  refine le_trans (Finset.card_le_card ?_) ((List.toFinset_card_le B).trans (not_lt.mp hk))
  intro a ha'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ha'
  apply List.mem_toFinset.mpr
  by_contra hnot
  have hsub : (T.neighborFinset v).map Fin.valEmbedding ⊆ {(row v).2.2.1, (row v).2.2.2} := by
    intro b hb
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hb
    have hok := allows_iff.mp (hTH ((T.mem_neighborFinset v _).mp hu)).2.1
    rw [hkey] at hok
    simpa only [Finset.mem_insert, Finset.mem_singleton, Fin.valEmbedding_apply] using
      hok.resolve_left hnot
  have hd := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hd
  exact (not_lt.mpr hd) (Finset.mem_filter.mp hv).2

-- At most two neighbours can be recorded in two slots, with repetitions or padding if necessary.
open Classical in
private theorem slots {n : ℕ} (T : SimpleGraph (Fin n)) (v : Fin n) :
    ∃ a b : Fin n, ∀ u, T.Adj v u → 2 < T.degree v ∨ u = a ∨ u = b := by
  classical
  by_cases h : 2 < T.degree v
  · exact ⟨v, v, fun _ _ => Or.inl h⟩
  have : Nonempty (Fin n) := ⟨v⟩
  have hsmall : (T.neighborFinset v).card ≤ 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact not_lt.mp h
  obtain he | hl := hsmall.eq_or_lt
  · obtain ⟨a, b, -, hab⟩ := Finset.card_eq_two.mp he
    refine ⟨a, b, fun u hu => Or.inr ?_⟩
    simpa only [hab, Finset.mem_insert, Finset.mem_singleton] using
      (T.mem_neighborFinset v _).mpr hu
  · obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (Nat.le_of_lt_succ hl)
    exact ⟨a, a, fun _ hu => Or.inr (Or.inl (Finset.mem_singleton.mp
      (ha ((T.mem_neighborFinset v _).mpr hu))))⟩

-- All vertices except the root occur among the endpoints in the input.
private theorem vertex_bound {n K : ℕ} {E : List (ℕ × ℕ)} {T : SimpleGraph (Fin n)}
    (hle : T ≤ Graph (n, E, K)) (hc : T.Connected) (root : Fin n) : n ≤ 2 * E.length + 1 := by
  let vs := root.val :: (E.map Prod.fst ++ E.map Prod.snd)
  have hsub : List.range n ⊆ vs := by
    intro a ha
    let v : Fin n := ⟨a, List.mem_range.mp ha⟩
    by_cases hv : v = root
    · exact List.mem_cons.mpr (Or.inl (congrArg Fin.val hv))
    obtain ⟨u, hu, -⟩ := SimpleGraph.exists_parent hc hv
    apply List.mem_cons.mpr
    right
    rcases (hle hu).2 with he | he
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
  simpa [vs, two_mul] using (List.subperm_of_subset List.nodup_range hsub).length_le

private theorem complete {i : SpanningTreeFewBranchVerticesInstance}
    (hw : WellFormed i) (hf : SpanningTreeFewBranchVerticesFeasible i) :
    ∃ c : Certificate, branchCheck i c = true ∧
      (bitEncode c).length ≤ 100 * ((bitEncode i).length + 1) ^ 2 := by
  classical
  have hm : i.2.1.length < (bitEncode i).length := by
    have := length_le_length_bitEncode i.2.1
    rw [length_bitEncode_prod, length_bitEncode_prod i.2]
    omega
  generalize (bitEncode i).length = m at hm ⊢
  obtain ⟨n, E, K⟩ := i
  obtain ⟨T, hle, ht, hk⟩ := hf
  change SimpleGraph (Fin n) at T
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr ht.connected.nonempty
  let root : Fin n := ⟨0, hn⟩
  let S := Finset.univ.filter fun v => 2 < T.degree v
  let B := (S.map Fin.valEmbedding).toList
  have hB : B.length = S.card := by simp [B]
  have hmem (v : Fin n) : v.val ∈ B ↔ 2 < T.degree v := by
    simp [B, S, ← Fin.ext_iff]
  choose a b hslots using slots T
  let row (v : Fin n) : VRec := (v.val, T.dist root v, (a v).val, (b v).val)
  let R := (List.finRange n).map row
  have hR : R.length = n := by simp [R]
  have allow {v u : Fin n} (h : T.Adj v u) : allows B (row v) u = true := by
    apply allows_iff.mpr
    rcases hslots v u h with hd | rfl | rfl
    · exact Or.inl ((hmem v).mpr hd)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  refine ⟨(B, R), ?_, ?_⟩
  · simp only [branchCheck, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.any_eq_true]
    refine ⟨⟨⟨⟨⟨hw, not_lt.mpr (hB.le.trans hk)⟩, hn⟩, hR⟩, ?_⟩, ?_⟩
    · rw [hR]
      simp only [R, List.map_map, ← List.map_coe_finRange_eq_range]
      rfl
    · intro r hr
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      by_cases hv : v = root
      · exact Or.inl (congrArg Fin.val hv)
      obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent ht.connected hv
      refine Or.inr ⟨row u, List.mem_map.mpr ⟨u, List.mem_finRange _, rfl⟩, ?_⟩
      simp only [parentStep, Bool.and_eq_true, decide_eq_true_eq, joins_iff]
      exact ⟨⟨⟨Nat.succ_le_iff.mp hd.le, allow hu⟩, allow hu.symm⟩, (hle hu).2⟩
  · have hv := vertex_bound hle ht.connected root
    have hs {a : ℕ} (h : a < n) : (bitEncode a).length ≤ n := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact (size_le_self a).trans h.le
    have eB : (bitEncode B).length ≤ B.length * (2 * n + 1) := by
      refine length_bitEncode_list_le fun j hj => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_toList.mp hj)
      exact hs v.isLt
    have eR : (bitEncode R).length ≤ R.length * (2 * (7 * n + 3) + 1) := by
      refine length_bitEncode_list_le fun r hr => ?_
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
      obtain ⟨p, hp, hd⟩ := ht.connected.exists_path_of_dist root v
      have hdist : T.dist root v < n := by simpa only [hd, Fintype.card_fin] using hp.length_lt
      have h₁ := hs v.isLt
      have h₂ := hs hdist
      have h₃ := hs (a v).isLt
      have h₄ := hs (b v).isLt
      simp only [row, length_bitEncode_prod]
      omega
    have hBn : B.length ≤ n := by rw [hB]; simpa using S.card_le_univ
    have hn' : n ≤ 2 * (m + 1) := by dsimp only at hm; omega
    rw [hR] at eR
    rw [length_bitEncode_prod]
    nlinarith [Nat.mul_le_mul_right (2 * n + 1) hBn]

private theorem polyRaw_branchCheck : PolyRaw fun z : SpanningTreeFewBranchVerticesInstance ×
    Certificate => branchCheck z.1 z.2 := by
  unfold branchCheck WellFormed parentStep allows joins
  simp only [ne_eq, ← List.dedup_eq_self, List.decide_forall_mem, Bool.decide_and, decide_not]
  fun_prop

/-- **SPANNING TREE WITH AT MOST K BRANCH VERTICES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem spanningTreeFewBranchVertices_mem_NP :
    spanningTreeFewBranchVerticesDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ SpanningTreeFewBranchVerticesFeasible i) (fun x => ?_)
    polyRaw_branchCheck (fun _ _ => sound) (100 * (Polynomial.X + 1) ^ 2) fun i h => ?_
  iterate 2
    · repeat first | exact polyCanonical_nat | apply polyCanonical_prod | apply polyCanonical_list
    · repeat first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  · cases h : bitDecode (α := SpanningTreeFewBranchVerticesInstance) x <;>
      simp [spanningTreeFewBranchVerticesDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.SpanningTreeFewBranchVertices
