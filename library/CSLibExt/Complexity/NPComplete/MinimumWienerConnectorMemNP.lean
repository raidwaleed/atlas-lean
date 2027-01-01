/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWienerConnectorDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# MINIMUM WIENER CONNECTOR belongs to NP

A certificate `(A, R, M)` consists of two tables of natural numbers, `A` for the whole graph and
`R` for the chosen vertices, and a list `M`. The table `A` must have one row for each vertex, so
that the verifier runs over the vertices as positions in a list, not up to a number given in binary.
The chosen vertices are the vertices that occur in `M`.

`check` tests that the edge list, the queries and the bound `K` are as a well-formed instance asks,
that every query is chosen, and that at least one vertex is chosen. For all vertices `u ≠ v`, the
entry of `A` at `(u, v)` must exceed the entry at `(u, p)` for some neighbor `p` of `v`, and the
same must hold for `R` with `u`, `v` and `p` among the chosen vertices. Following these neighbors
gives a walk from `u` to `v` that is no longer than the entry. Hence the graph and the subgraph
induced by the chosen vertices are connected, and the entries bound their distances from above
(`connected_of_steps`). Finally the entries of `R` over the chosen `u < v` must sum to at most `K`.

Conversely, the exact distances pass, by a step along a shortest path (`steps_of_connected`). A
connected graph has at most one more vertex than edges (`vertex_bound`), so a yes-instance has an
accepted certificate of at most `20 (|x| + 2)³` bits, `x` the encoding of the instance (`complete`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le)
open FrameLoop (polyDecodable_nat polyDecodable_list polyDecodable_prod)

private abbrev Edges := List (ℕ × ℕ)
private abbrev Table := List (List ℕ)

-- A table for the whole graph, a table for the chosen vertices, and a list in which they occur.
private abbrev Cert := Table × Table × List ℕ

-- The entry in row `u` and column `v` of a table, or `0` when there is none.
private def entry (R : Table) (u v : ℕ) : ℕ := (R.getD u []).getD v 0

-- For all different `u` and `v` in `L`, some `p ≠ v` in `L` that `E` joins to `v` has a smaller
-- entry in row `u` than `v`.
private def descends (E : Edges) (L : List ℕ) (R : Table) : Bool :=
  L.all fun u => L.all fun v => decide (u = v) || L.any fun p =>
    decide (entry R u p < entry R u v) && !decide (p = v) &&
      (decide ((p, v) ∈ E) || decide ((v, p) ∈ E))

-- The vertices below `n` that occur in `M`, in increasing order.
private def chosen (n : ℕ) (M : List ℕ) : List ℕ := (List.range n).filter fun v => decide (v ∈ M)

-- The sum of the entries `(u, v)` over the `u < v` in `L`.
private def cost (L : List ℕ) (R : Table) : ℕ :=
  (L.map fun u => (L.map fun v => if u < v then entry R u v else 0).sum).sum

-- The check of a certificate against an instance.
private def check (i : MinimumWienerConnectorInstance) (c : Cert) : Bool :=
  decide (c.1.length = i.1) && decide (i.2.1.dedup = i.2.1) && (i.2.1.all fun e =>
    decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      !decide ((e.2, e.1) ∈ i.2.1)) &&
  decide (i.2.2.1.dedup = i.2.2.1) && (i.2.2.1.all fun q => decide (q ∈ chosen c.1.length c.2.2)) &&
  decide (0 < i.2.2.2) && !(chosen c.1.length c.2.2).isEmpty &&
  descends i.2.1 (List.range c.1.length) c.1 && descends i.2.1 (chosen c.1.length c.2.2) c.2.1 &&
  !decide (i.2.2.2 < cost (chosen c.1.length c.2.2) c.2.1)

attribute [local fun_prop] PolyRaw.listSum in
-- The check is a raw polynomial-time map of the instance and the certificate.
private theorem polyRaw_check :
    PolyRaw fun z : MinimumWienerConnectorInstance × Cert => check z.1 z.2 := by
  unfold check descends cost chosen entry
  fun_prop

section Tables

variable {V : Type} {G : SimpleGraph V} {E : Edges} {L : List ℕ} {R : Table} {f : V → ℕ}

-- Let `f` be injective with image `L`, and let two vertices of `G` be adjacent exactly when their
-- images are different and joined by `E`. Then `descends` says that for all `u ≠ v` some neighbor
-- of `v` has a smaller entry in the row of `u` than `v`.
private theorem descends_iff (hf : f.Injective) (hL : ∀ a, a ∈ L ↔ ∃ v, f v = a)
    (hG : ∀ u v, G.Adj u v ↔ f u ≠ f v ∧ ((f u, f v) ∈ E ∨ (f v, f u) ∈ E)) :
    descends E L R = true ↔ ∀ u v, u = v ∨ ∃ p, entry R (f u) (f p) < entry R (f u) (f v) ∧
      G.Adj p v := by
  simp [descends, hL, hG, hf.eq_iff, and_assoc]

-- Let `d` be a function on the pairs of vertices of a graph with at least one vertex. If for all
-- `u ≠ v` some neighbor `p` of `v` has `d u p < d u v`, then the graph is connected and `d` bounds
-- its distances from above.
private theorem connected_of_steps [Nonempty V] {d : V → V → ℕ}
    (h : ∀ u v, u = v ∨ ∃ p, d u p < d u v ∧ G.Adj p v) :
    G.Connected ∧ ∀ u v, G.dist u v ≤ d u v := by
  have walk (u v : V) : ∃ w : G.Walk u v, w.length ≤ d u v := by
    induction v using (measure (d u)).wf.induction with
    | h v ih =>
      obtain rfl | ⟨p, hp, ha⟩ := h u v
      · exact ⟨.nil, Nat.zero_le _⟩
      · obtain ⟨w, hw⟩ := ih p hp
        exact ⟨w.concat ha, by rw [SimpleGraph.Walk.length_concat]; omega⟩
  exact ⟨⟨fun u v => (walk u v).elim fun w _ => ⟨w⟩⟩,
    fun u v => (walk u v).elim fun w hw => (SimpleGraph.dist_le w).trans hw⟩

-- In a connected graph, for all `u ≠ v` some neighbor of `v` is closer to `u` than `v`.
private theorem steps_of_connected (hG : G.Connected) (u v : V) :
    u = v ∨ ∃ p, G.dist u p < G.dist u v ∧ G.Adj p v := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨p, hp, hd⟩ := SimpleGraph.exists_parent hG (Ne.symm h)
  exact ⟨p, by omega, hp.symm⟩

end Tables

variable {n : ℕ} {E : Edges} {M : List ℕ} {R : Table} {S : Finset (Fin n)}

private theorem adj_iff (u v : Fin n) : (edgeGraph n E).Adj u v ↔
    u.val ≠ v.val ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) := by
  simp [edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

private theorem mem_range (a : ℕ) : a ∈ List.range n ↔ ∃ v : Fin n, v.val = a := by
  simp [Fin.exists_iff]

private theorem mem_chosen (hS : ∀ v : Fin n, v.val ∈ M ↔ v ∈ S) (a : ℕ) :
    a ∈ chosen n M ↔ ∃ v : S, v.val.val = a := by
  simp [chosen, ← hS, Fin.exists_iff, and_comm]

-- If `S` consists of the vertices that occur in `M`, then the cost of the chosen vertices is the
-- sum of the entries `(u, v)` over the `u < v` in `S`.
private theorem cost_eq (hS : ∀ v : Fin n, v.val ∈ M ↔ v ∈ S) : cost (chosen n M) R =
    ∑ u ∈ S.attach, ∑ v ∈ S.attach, if u.1 < v.1 then entry R u.1 v.1 else 0 := by
  have hn : (chosen n M).Nodup := List.nodup_range.filter _
  have hM : (chosen n M).toFinset = S.map Fin.valEmbedding := by ext a; simp [mem_chosen hS]
  have key (g : ℕ → ℕ) : ((chosen n M).map g).sum = ∑ v ∈ S.attach, g v.1 := by
    rw [S.sum_attach fun v => g v, ← List.sum_toFinset g hn, hM, Finset.sum_map]
    rfl
  simp only [cost, key]
  rfl

-- An instance with a passing certificate is well formed, and the chosen vertices contain every
-- query and induce a connected subgraph of Wiener index at most `K`.
private theorem sound (i : MinimumWienerConnectorInstance) (c : Cert) (h : check i c = true) :
    WellFormed i ∧ MinimumWienerConnectorFeasible i := by
  obtain ⟨n, E, Q, K⟩ := i
  obtain ⟨A, R, M⟩ := c
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ M
  have hS (v : Fin n) : v.val ∈ M ↔ v ∈ S := by simp [S]
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.dedup_eq_self, not_lt, List.isEmpty_eq_false_iff_exists_mem,
    and_assoc] at h
  obtain ⟨rfl, hE, hE', hQ, hQM, hK, ⟨a, ha⟩, hA, hR, hc⟩ := h
  simp only [mem_chosen hS] at hQM ha
  obtain ⟨r, -⟩ := ha
  have : Nonempty S := ⟨r⟩
  have : Nonempty (Fin A.length) := ⟨r⟩
  have hG := connected_of_steps ((descends_iff Fin.val_injective mem_range adj_iff).mp hA)
  have hH := connected_of_steps ((descends_iff (G := (edgeGraph A.length E).induce (S : Set _))
    (Fin.val_injective.comp Subtype.val_injective) (mem_chosen hS)
    (fun u v => adj_iff u.1 v.1)).mp hR)
  refine ⟨⟨⟨hE, hE'⟩, hG.1, hQ, fun q hq => ?_, hK⟩, S, fun q hq => ?_, hH.1, ?_⟩
  · obtain ⟨v, rfl⟩ := hQM q hq
    exact v.1.isLt
  · obtain ⟨v, rfl⟩ := hQM q hq
    exact ⟨v, v.2, rfl⟩
  · rw [cost_eq hS] at hc
    refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_).trans hc
    split_ifs
    exacts [hH.2 u v, le_rfl]

-- A connected graph has at most one more vertex than its edge list has entries.
private theorem vertex_bound (h : (edgeGraph n E).Connected) : n ≤ E.length + 1 := by
  classical
  have hs : Sym2.map Fin.val '' (edgeGraph n E).edgeSet ⊆
      (E.map fun e => s(e.1, e.2)).toFinset := by
    rintro _ ⟨e, he, rfl⟩
    induction e with
    | mk u v =>
      obtain ⟨-, he | he⟩ := (adj_iff u v).mp he
      · simpa using ⟨_, _, he, .inl ⟨rfl, rfl⟩⟩
      · simpa using ⟨_, _, he, .inr ⟨rfl, rfl⟩⟩
  have h₁ := h.card_vert_le_card_edgeSet_add_one
  have h₂ := Set.ncard_le_ncard hs
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective Fin.val_injective), Set.ncard_coe_finset,
    ← Nat.card_coe_set_eq] at h₂
  have h₃ := (E.map fun e => s(e.1, e.2)).toFinset_card_le
  rw [Nat.card_fin] at h₁
  rw [List.length_map] at h₃
  omega

-- The table of the values of `d`.
private def tableOf (d : Fin n → Fin n → ℕ) : Table := List.ofFn fun u => List.ofFn fun v => d u v

private theorem entry_tableOf (d : Fin n → Fin n → ℕ) (u v : Fin n) :
    entry (tableOf d) u v = d u v := by
  simp [entry, tableOf, List.getD]

-- If the values of `d` are below `n`, then the encoding of the table of `d` has at most
-- `n (2 n (2 n + 1) + 1)` bits.
private theorem tableOf_length {d : Fin n → Fin n → ℕ} (hd : ∀ u v, d u v < n) :
    (bitEncode (tableOf d)).length ≤ n * (2 * (n * (2 * n + 1)) + 1) := by
  refine (length_bitEncode_list_le (List.forall_mem_ofFn_iff.mpr fun u =>
    bounded_nat_list_encode_length_le _ n (by simp) (List.forall_mem_ofFn_iff.mpr (hd u)))).trans ?_
  simp

-- The distances in a connected finite graph are less than its number of vertices.
private theorem dist_lt {V : Type} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    G.dist u v < Fintype.card V := by
  obtain ⟨p, hp, h⟩ := hG.exists_path_of_dist u v
  exact h ▸ hp.length_lt

-- A yes-instance passes some certificate of at most `20 (|x| + 2)³` bits, `x` the encoding of the
-- instance: the exact distances in the graph and in the subgraph induced by a feasible vertex set,
-- and the list of that set.
private theorem complete (i : MinimumWienerConnectorInstance)
    (h : WellFormed i ∧ MinimumWienerConnectorFeasible i) :
    ∃ c : Cert, check i c = true ∧
      (bitEncode c).length ≤ 20 * ((bitEncode i).length + 2) ^ 3 := by
  classical
  obtain ⟨n, E, Q, K⟩ := i
  obtain ⟨⟨⟨hE, hE'⟩, hG, hQ, hQn, hK⟩, S, hQS, hH, hc⟩ := h
  dsimp only [Graph] at *
  let d : Fin n → Fin n → ℕ := fun u v => if h : u ∈ S ∧ v ∈ S then
    ((edgeGraph n E).induce (S : Set (Fin n))).dist ⟨u, h.1⟩ ⟨v, h.2⟩ else 0
  have hd (u v : S) : d u v = ((edgeGraph n E).induce (S : Set (Fin n))).dist u v := by simp [d]
  let M := S.toList.map Fin.val
  have hS (v : Fin n) : v.val ∈ M ↔ v ∈ S := by simp [M, Fin.val_inj]
  refine ⟨(tableOf (edgeGraph n E).dist, tableOf d, M), ?_, ?_⟩
  · have hl : (tableOf (edgeGraph n E).dist).length = n := by simp [tableOf]
    simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, List.dedup_eq_self, not_lt, List.isEmpty_eq_false_iff_exists_mem,
      and_assoc, hl, cost_eq hS, entry_tableOf, hd, mem_chosen hS]
    refine ⟨trivial, hE, hE', hQ, fun q hq => ?_, hK, ⟨_, hH.nonempty.some, rfl⟩, ?_, ?_, hc⟩
    · obtain ⟨v, hv, rfl⟩ := hQS q hq
      exact ⟨⟨v, hv⟩, rfl⟩
    · refine (descends_iff Fin.val_injective mem_range adj_iff).mpr ?_
      simpa only [entry_tableOf] using steps_of_connected hG
    · refine (descends_iff (G := (edgeGraph n E).induce (S : Set (Fin n)))
        (Fin.val_injective.comp Subtype.val_injective) (mem_chosen hS)
        (fun u v => adj_iff u.1 v.1)).mpr ?_
      simpa only [Function.comp_apply, entry_tableOf, hd] using steps_of_connected hH
  · have hSn : S.card ≤ n := by simpa using S.card_le_univ
    have h₁ := tableOf_length fun u v => by simpa using dist_lt hG u v
    have h₂ := tableOf_length (d := d) fun u v => by
      unfold d
      split_ifs
      · exact (dist_lt hH _ _).trans_le (by simpa using hSn)
      · exact u.pos
    have h₃ := bounded_nat_list_encode_length_le M n (by simpa [M] using hSn) (by simp [M])
    have hn := vertex_bound hG
    have hE := decoded_middle_list_length_le (bitDecode_bitEncode (n, E, Q, K))
    calc
      _ ≤ 20 * (n + 1) ^ 3 := by
        simp only [length_bitEncode_prod]
        linarith only [h₁, h₂, h₃, Nat.zero_le n, Nat.zero_le (n ^ 2), Nat.zero_le (n ^ 3)]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- **MINIMUM WIENER CONNECTOR belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumWienerConnector_mem_NP :
    minimumWienerConnectorDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  have hl := polyCanonical_list hn
  have dl := polyDecodable_list dn
  have ht := polyCanonical_list hl
  have dt := polyDecodable_list dl
  refine mem_NP_of_polyRaw (polyCanonical_prod hn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hn hn)) (polyCanonical_prod hl hn)))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn dn)) (polyDecodable_prod dl dn)))
    (polyCanonical_prod ht (polyCanonical_prod ht hl))
    (polyDecodable_prod dt (polyDecodable_prod dt dl))
    (P := fun i => WellFormed i ∧ MinimumWienerConnectorFeasible i) (fun x => ?_) polyRaw_check
    sound (20 * (Polynomial.X + 2) ^ 3) fun i h => ?_
  · cases h : bitDecode (α := MinimumWienerConnectorInstance) x <;>
      simp [minimumWienerConnectorDec, h]
  · simpa using complete i h

end MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector
