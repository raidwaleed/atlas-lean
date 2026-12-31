/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTreeDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# SHORTEST TOTAL PATH LENGTH SPANNING TREE belongs to NP

For an instance with `n` vertices, a certificate lists `n - 1` edges and a table with one row of
distance labels per vertex. The verifier checks that the listed edges belong to the graph and
that every off-diagonal label can decrease by stepping along a listed edge. Thus the labels
bound actual distances from above and certify connectivity, and `n - 1` edges that connect `n`
vertices form a tree. The sum of the labels above the diagonal is compared with the binary
budget. The loops run over listed edges and rows, never up to an input number.

On yes-instances the tree has `n - 1` edges, so `n` is at most one more than the length of the
encoded instance. The table of exact distances then gives an accepted certificate whose encoded
length is at most cubic in that length, even for a very large budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (size_le_self)
open Cslib.Complexity.Karp (edgeGraph)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Cert := Edges × List (List ℕ)
private abbrev Input := ShortestTotalPathLengthSpanningTreeInstance

/-- Whether the list `es` joins `u` and `v`, in either orientation. -/
private def joins (es : Edges) (u v : ℕ) : Bool := decide ((u, v) ∈ es ∨ (v, u) ∈ es)

/-- The label in row `u` and column `v`, or `0` when the table has no such entry. -/
private def label (D : List (List ℕ)) (u v : ℕ) : ℕ := (D.getD u []).getD v 0

/-- The sum of the values `f u v` over `u < v < n`. -/
private def total (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  ((List.range n).map fun u => ((List.range n).map fun v => if u < v then f u v else 0).sum).sum

/-- The instance is well formed, the certificate lists one row per vertex and one edge fewer, all
from the graph, every off-diagonal label decreases along a listed edge, and the labels above the
diagonal sum to at most the budget. -/
private def Pass (i : Input) (c : Cert) : Prop :=
  WellFormed i ∧ c.2.length = i.1 ∧ c.1.length + 1 = i.1 ∧ (∀ e ∈ c.1, joins i.2.1 e.1 e.2) ∧
  (∀ u ∈ List.range c.2.length, ∀ v ∈ List.range c.2.length, u = v ∨
    ∃ p ∈ List.range c.2.length, label c.2 u p < label c.2 u v ∧ joins c.1 v p) ∧
  total c.2.length (label c.2) ≤ i.2.2

private instance instDecidablePass (i : Input) (c : Cert) : Decidable (Pass i c) := by
  unfold Pass WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyPass : PolyRaw fun q : Input × Cert => decide (Pass q.1 q.2) := by
  simp only [Pass, WellFormed, joins, label, total, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, Bool.decide_eq_true, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### Counting edges and distances -/

private theorem adj_iff {n : ℕ} {es : Edges} {u v : Fin n} :
    (edgeGraph n es).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) := by
  simp [edgeGraph]

private theorem card_edges_le (n : ℕ) (es : Edges) :
    Nat.card (edgeGraph n es).edgeSet ≤ es.length := by
  classical
  have h : Sym2.map Fin.val '' (edgeGraph n es).edgeSet ⊆
      ((es.map fun e => s(e.1, e.2)).toFinset : Set (Sym2 ℕ)) := by
    rintro _ ⟨e, he, rfl⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
      rcases (adj_iff.mp he).2 with h | h
      · exact ⟨_, h, rfl⟩
      · exact ⟨_, h, Sym2.eq_swap⟩
  rw [Nat.card_coe_set_eq,
    ← Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective)]
  refine (Set.ncard_le_ncard h).trans ?_
  rw [Set.ncard_coe_finset]
  simpa using List.toFinset_card_le (es.map fun e => s(e.1, e.2))

private theorem vertices_le {n : ℕ} {es : Edges} (h : (edgeGraph n es).Connected) :
    n ≤ es.length + 1 := by
  simpa using h.card_vert_le_card_edgeSet_add_one.trans (Nat.succ_le_succ (card_edges_le n es))

private theorem total_eq (n : ℕ) (f : ℕ → ℕ → ℕ) :
    total n f = ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (u < ·), f u v := by
  change ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n, _ = _
  simp only [Finset.sum_range, Finset.sum_filter, Fin.lt_def]

/-! ### Soundness -/

private theorem soundness {i : Input} {c : Cert} (h : Pass i c) :
    WellFormed i ∧ ShortestTotalPathLengthSpanningTreeFeasible i := by
  obtain ⟨n, es, b⟩ := i
  obtain ⟨t, D⟩ := c
  obtain ⟨hw, hn, ht, hs, hstep, hb⟩ := h
  dsimp only at hn ht hs hstep hb
  subst hn
  simp only [joins, List.mem_range, decide_eq_true_eq] at hs hstep
  have walk (u v : Fin D.length) :
      ∃ w : (edgeGraph D.length t).Walk u v, w.length ≤ label D u v := by
    induction v using WellFounded.induction (measure fun v : Fin D.length => label D u v).wf with
    | h v ih =>
      rcases hstep u u.isLt v v.isLt with huv | ⟨p, hp, hlt, hm⟩
      · obtain rfl := Fin.ext huv
        exact ⟨.nil, Nat.zero_le _⟩
      · obtain ⟨w, hl⟩ := ih ⟨p, hp⟩ hlt
        have hadj : (edgeGraph D.length t).Adj ⟨p, hp⟩ v :=
          adj_iff.mpr ⟨by rintro rfl; exact hlt.false, hm.symm⟩
        exact ⟨w.concat hadj, by rw [SimpleGraph.Walk.length_concat]; exact hl.trans_lt hlt⟩
  have : Nonempty (Fin D.length) := ⟨⟨0, by omega⟩⟩
  have hc : (edgeGraph D.length t).Connected := ⟨fun u v => ⟨(walk u v).choose⟩⟩
  refine ⟨hw, edgeGraph D.length t, fun u v h => ?_,
    SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, le_antisymm ?_
      hc.card_vert_le_card_edgeSet_add_one⟩, le_trans ?_ hb⟩
  · have h := adj_iff.mp h
    exact adj_iff.mpr ⟨h.1, h.2.elim (hs _) fun h => (hs _ h).symm⟩
  · have := card_edges_le D.length t
    rw [Nat.card_fin]
    omega
  · rw [total_eq, totalPathLength]
    gcongr with u _ v _
    obtain ⟨w, hl⟩ := walk u v
    exact (SimpleGraph.dist_le w).trans hl

/-! ### Constructing certificates -/

private theorem complete {i : Input} (hw : WellFormed i)
    (hf : ShortestTotalPathLengthSpanningTreeFeasible i) :
    ∃ c : Cert, Pass i c ∧ (bitEncode c).length ≤ 32 * ((bitEncode i).length + 1) ^ 3 := by
  classical
  obtain ⟨n, es, b⟩ := i
  obtain ⟨G, hle, hG, hb⟩ := hf
  dsimp only at G hle hG hb
  let t : Edges := G.edgeFinset.toList.map fun e => (e.out.1.val, e.out.2.val)
  let D := List.ofFn fun u => List.ofFn fun v => G.dist u v
  have hD (u v : Fin n) : label D u v = G.dist u v := by simp [label, D]
  have out (e : Sym2 (Fin n)) : s(e.out.1, e.out.2) = e := e.out_eq
  have ht : t.length + 1 = n := by simpa [t] using hG.card_edgeFinset
  have hlt : ∀ e ∈ t, e.1 < n ∧ e.2 < n := by
    intro e he
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp he
    exact ⟨Fin.isLt _, Fin.isLt _⟩
  have hdist (u v : Fin n) : G.dist u v < n := by
    obtain ⟨w, hp, he⟩ := hG.connected.exists_path_of_dist u v
    simpa only [he, Fintype.card_fin] using hp.length_lt
  refine ⟨(t, D), ⟨hw, by simp [D], ht, fun e he => ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    rw [Finset.mem_toList, SimpleGraph.mem_edgeFinset, ← out a, SimpleGraph.mem_edgeSet] at ha
    exact decide_eq_true (adj_iff.mp (hle ha)).2
  · dsimp only
    rw [show D.length = n from List.length_ofFn]
    simp only [List.mem_range]
    intro u hu v hv
    by_cases h : v = u
    · exact .inl h.symm
    obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hG.connected
      (s := ⟨u, hu⟩) (v := ⟨v, hv⟩) (by simpa using h)
    refine .inr ⟨p, p.isLt, ?_, decide_eq_true ?_⟩
    · have h₁ := hD ⟨u, hu⟩ p
      have h₂ := hD ⟨u, hu⟩ ⟨v, hv⟩
      dsimp only at h₁ h₂
      omega
    · have hm := List.mem_map_of_mem (f := fun e : Sym2 (Fin n) => (e.out.1.val, e.out.2.val))
        (Finset.mem_toList.mpr (SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hp)))
      rcases Sym2.eq_iff.mp (out s(⟨v, hv⟩, p)) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        rw [h₁, h₂] at hm
      · exact .inl hm
      · exact .inr hm
  · dsimp only
    rw [show D.length = n from List.length_ofFn, total_eq]
    simpa only [hD, totalPathLength] using hb
  · have hn : n ≤ (bitEncode (n, es, b)).length + 1 := by
      have : n ≤ es.length + 1 := vertices_le (hG.connected.mono hle)
      have := PolyRaw.length_le_encode_list es
      simp only [PolyRaw.length_encode_prod]
      omega
    generalize (bitEncode (n, es, b)).length + 1 = N at hn
    have size {k : ℕ} (h : k < n) : (bitEncode k).length ≤ N := by
      rw [BinaryNatEncoding.length_bitEncode]
      have := size_le_self k
      omega
    have ht' := (PolyRaw.length_encode_list_le t (3 * N + 1) fun e he => by
      have := size (hlt e he).1
      have := size (hlt e he).2
      rw [PolyRaw.length_encode_prod]
      omega).trans (Nat.mul_le_mul_right _ (show t.length ≤ N by omega))
    have hD' := (PolyRaw.length_encode_list_le D (N * (2 * N + 1)) fun r hr => by
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hr
      refine (PolyRaw.length_encode_list_le _ N fun d hd => ?_).trans
        (Nat.mul_le_mul_right _ (by simpa using hn))
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hd
      exact size (hdist u v)).trans (Nat.mul_le_mul_right _ (show D.length ≤ N by simpa [D]))
    have : 1 ≤ N := by omega
    rw [PolyRaw.length_encode_prod]
    nlinarith [Nat.pow_le_pow_right this (show 2 ≤ 3 by omega), Nat.pow_le_pow_right this
      (show 1 ≤ 3 by omega), Nat.one_le_pow 3 N this]

/-- **SHORTEST TOTAL PATH LENGTH SPANNING TREE belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem shortestTotalPathLengthSpanningTree_mem_NP :
    shortestTotalPathLengthSpanningTreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have dn := polyDecodable_nat
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := Input) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod ce (polyCanonical_list (polyCanonical_list cn)))
    (polyDecodable_prod de (polyDecodable_list (polyDecodable_list dn)))
    (P := fun i => WellFormed i ∧ ShortestTotalPathLengthSpanningTreeFeasible i) (fun x => ?_)
    polyPass (fun _ _ h => soundness (of_decide_eq_true h)) (32 * (Polynomial.X + 1) ^ 3)
    fun i h => ?_
  · cases h : bitDecode (α := Input) x <;> simp [shortestTotalPathLengthSpanningTreeDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ShortestTotalPathLengthSpanningTree
