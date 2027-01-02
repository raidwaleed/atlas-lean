/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# CONNECTED TRANSITIVE SUBGRAPH belongs to NP

The verifier checks well-formedness on the decoded instance. It requires a positive vertex
count and at least the requested number of distinct retained arcs, all from the input.
For each composable pair of retained arcs it looks for the shortcut. The rank table must list
all vertices in order, with a lower-ranked neighbour for each nonzero vertex in the underlying
undirected graph. Descent then connects every vertex to zero.

For a well-formed, feasible instance, filter the input arcs to those of a witnessing subgraph
and use distances from zero as ranks. Each nonzero vertex is incident to a retained arc, so
the number of vertices is at most twice the number of retained arcs plus one. This gives a
quadratic bound on the encoded length of this witness in the canonical instance length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

open MetaMathlibExt BitstringEncoding TransitiveSubgraph
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Row := ℕ × ℕ
private abbrev Rows := List Row
private abbrev Cert := Rows × Rows
private abbrev Input := TransitiveSubgraphInstance × Cert

-- Use the table length, not the binary vertex count, to enumerate the expected keys.
private def accepts (q : Input) : Prop :=
  let f := q.2.1
  let r := q.2.2
  WellFormed q.1 ∧ 0 < q.1.1 ∧ f.Nodup ∧ (∀ a ∈ f, a ∈ q.1.2.1) ∧ q.1.2.2 ≤ f.length ∧
  (∀ a ∈ f, ∀ b ∈ f, a.2 ≠ b.1 ∨ (a.1, b.2) ∈ f) ∧
  r.length = q.1.1 ∧ r.map Prod.fst = List.range r.length ∧
  ∀ a ∈ r, a.1 = 0 ∨ ∃ b ∈ r, b.2 < a.2 ∧ ((a.1, b.1) ∈ f ∨ (b.1, a.1) ∈ f)

private instance instDecidableAccepts (q : Input) : Decidable (accepts q) := by
  unfold accepts WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le in
private theorem tests_accepts : PolyRaw (fun q : Input => decide (accepts q)) := by
  simp only [accepts, WellFormed, ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or,
    decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-! ### From rows to a subdigraph -/

/-- Forget the endpoint bounds without identifying any two arcs. -/
private def arcs {n : ℕ} (H : Digraph (Fin n)) : Set Row :=
  (fun p : Fin n × Fin n => (p.1.val, p.2.val)) '' {p | H.Adj p.1 p.2}

private theorem arcs_card {n : ℕ} (H : Digraph (Fin n)) :
    (arcs H).ncard = {p : Fin n × Fin n | H.Adj p.1 p.2}.ncard := by
  apply Set.ncard_image_of_injective
  exact fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem arcs_mem {n : ℕ} {H : Digraph (Fin n)} {v w : Fin n} :
    (v.val, w.val) ∈ arcs H ↔ H.Adj v w := by
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    have ha : a = v := Fin.ext (congrArg Prod.fst he)
    have hb : b = w := Fin.ext (congrArg Prod.snd he)
    subst a b
    exact hab
  · exact fun h => ⟨(v, w), h, rfl⟩

private theorem connected_of_ranks {n : ℕ} {f r : Rows} (hn : 0 < n)
    (hloop : ∀ a ∈ f, a.1 ≠ a.2) (hkeys : r.map Prod.fst = List.range n)
    (hstep : ∀ a ∈ r, a.1 = 0 ∨ ∃ b ∈ r, b.2 < a.2 ∧ ((a.1, b.1) ∈ f ∨ (b.1, a.1) ∈ f)) :
    (Graph (n, f, 0)).toSimpleGraphInclusive.Connected := by
  let G : SimpleGraph (Fin n) := (Graph (n, f, 0)).toSimpleGraphInclusive
  let root : Fin n := ⟨0, hn⟩
  have descend (d : ℕ) : ∀ a ∈ r, a.2 = d → ∀ v : Fin n, v.val = a.1 → G.Reachable v root := by
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro a ha hd v hv
      rcases hstep a ha with h | ⟨b, hb, hlt, he⟩
      · have : v = root := Fin.ext (hv.trans h)
        rw [this]
      have hmem : b.1 ∈ List.range n := hkeys ▸ List.mem_map_of_mem hb
      let w : Fin n := ⟨b.1, List.mem_range.mp hmem⟩
      have hadj : G.Adj v w := by
        change (SimpleGraph.fromRel (Graph (n, f, 0)).Adj).Adj v w
        rw [SimpleGraph.fromRel_adj]
        have hne : a.1 ≠ b.1 := he.elim (fun h => hloop _ h) (fun h => (hloop _ h).symm)
        refine ⟨fun eq => hne (hv.symm.trans (congrArg Fin.val eq)), ?_⟩
        change (v.val, b.1) ∈ f ∨ (b.1, v.val) ∈ f
        rwa [hv]
      exact hadj.reachable.trans (ih b.2 (hlt.trans_eq hd) b hb rfl w rfl)
  have reach (v : Fin n) : G.Reachable v root := by
    have hv : v.val ∈ r.map Prod.fst := by rw [hkeys]; exact List.mem_range.mpr v.isLt
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hv
    exact descend a.2 a ha rfl v he.symm
  let : Nonempty (Fin n) := ⟨root⟩
  exact ⟨fun v w => (reach v).trans (reach w).symm⟩

private theorem sound {i : TransitiveSubgraphInstance} {c : Cert} (h : accepts (i, c)) :
    WellFormed i ∧ ConnectedTransitiveSubgraphFeasible i := by
  obtain ⟨n, e, k⟩ := i
  obtain ⟨f, r⟩ := c
  obtain ⟨hw, hn, hf, hfe, hkf, ht, hr, hkeys, hstep⟩ := h
  have hb := hw.1.2
  let H := Graph (n, f, 0)
  have harcs : arcs H = (f.toFinset : Set Row) := by
    ext a
    rw [Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨b, h, rfl⟩
      exact h
    · intro ha
      obtain ⟨h₁, h₂, -⟩ := hb _ (hfe _ ha)
      exact ⟨(⟨a.1, h₁⟩, ⟨a.2, h₂⟩), ha, rfl⟩
  rw [hr] at hkeys
  refine ⟨hw, H, fun _ _ h => hfe _ h, ?_, ?_,
    connected_of_ranks hn (fun a ha => (hb a (hfe a ha)).2.2) hkeys hstep⟩
  · rw [← arcs_card, harcs, Set.ncard_coe_finset, List.toFinset_card_of_nodup hf]
    exact hkf
  · exact ⟨fun a b d hab hbd => (ht (a.val, b.val) hab (b.val, d.val) hbd).resolve_left
      (not_not.mpr rfl)⟩

/-! ### Constructing a short certificate -/

private theorem rank_table {n : ℕ} {f : Rows} (hn : 0 < n) {H : Digraph (Fin n)}
    (hc : H.toSimpleGraphInclusive.Connected) (hm : ∀ a, a ∈ f ↔ a ∈ arcs H) :
    n ≤ 2 * f.length + 1 ∧ ∃ r : Rows, r.length = n ∧ r.map Prod.fst = List.range n ∧
      (∀ a ∈ r, a.1 < n ∧ a.2 < n) ∧
      ∀ a ∈ r, a.1 = 0 ∨ ∃ b ∈ r, b.2 < a.2 ∧ ((a.1, b.1) ∈ f ∨ (b.1, a.1) ∈ f) := by
  let root : Fin n := ⟨0, hn⟩
  let d := H.toSimpleGraphInclusive.dist root
  let row := fun v : Fin n => (v.val, d v)
  let r := (List.finRange n).map row
  have hr (v : Fin n) : row v ∈ r := List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  have step (v : Fin n) (hv : v ≠ root) :
      ∃ w : Fin n, d w < d v ∧ ((v.val, w.val) ∈ f ∨ (w.val, v.val) ∈ f) := by
    obtain ⟨w, hw, hd⟩ := SimpleGraph.exists_parent hc hv
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hw
    exact ⟨w, Nat.lt_of_succ_le hd.le, by rw [hm, hm, arcs_mem, arcs_mem]; exact hw.2⟩
  constructor
  · have hsub : List.range n ⊆ 0 :: (f.map Prod.fst ++ f.map Prod.snd) := by
      intro a ha
      let v : Fin n := ⟨a, List.mem_range.mp ha⟩
      by_cases hv : v = root
      · exact List.mem_cons.mpr (.inl (congrArg Fin.val hv))
      obtain ⟨w, -, h⟩ := step v hv
      apply List.mem_cons_of_mem
      rw [List.mem_append]
      exact h.imp (fun h => List.mem_map.mpr ⟨_, h, rfl⟩) (fun h => List.mem_map.mpr ⟨_, h, rfl⟩)
    have := (List.nodup_range.subperm hsub).length_le
    simp only [List.length_range, List.length_cons, List.length_append, List.length_map] at this
    omega
  refine ⟨r, by simp [r], ?_, ?_, ?_⟩
  · rw [List.map_map]
    exact List.map_coe_finRange_eq_range
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨p, hp, hd⟩ := hc.exists_path_of_dist root v
    refine ⟨v.isLt, ?_⟩
    change H.toSimpleGraphInclusive.dist root v < n
    simpa [hd] using hp.length_lt
  · intro a ha
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
    by_cases hv : v = root
    · exact .inl (congrArg Fin.val hv)
    obtain ⟨w, hw⟩ := step v hv
    exact .inr ⟨row w, hr w, hw⟩

private theorem complete {i : TransitiveSubgraphInstance} (hw : WellFormed i)
    (hf : ConnectedTransitiveSubgraphFeasible i) :
    ∃ c : Cert, accepts (i, c) ∧ (bitEncode c).length ≤
      (bitEncode i).length + (bitEncode i).length * (6 * (bitEncode i).length + 3) := by
  classical
  obtain ⟨n, e, k⟩ := i
  obtain ⟨H, hH, hcard, ht, hc⟩ := hf
  dsimp only at H hH hcard ht hc
  have hn : 0 < n := Fin.pos_iff_nonempty.mpr hc.nonempty
  let f := e.filter fun a => decide (a ∈ arcs H)
  have hsub : f.Sublist e := List.filter_sublist
  have hnd : f.Nodup := hw.1.1.sublist hsub
  have mf (a : Row) : a ∈ f ↔ a ∈ arcs H := by
    simp only [f, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right_of_imp fun ⟨_, ha, he⟩ => he ▸ hH ha
  obtain ⟨hnf, r, lr, hr, br, step⟩ := rank_table hn hc mf
  refine ⟨(f, r), ⟨hw, hn, hnd, fun _ ha => hsub.subset ha, ?_, ?_, lr, by rw [lr, hr], step⟩, ?_⟩
  · have harcs : arcs H = (f.toFinset : Set Row) := by ext; simp [mf]
    rw [← arcs_card, harcs, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd] at hcard
    exact hcard
  · intro a ha b hb
    by_cases h : a.2 = b.1
    · right
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := (mf a).mp ha
      obtain ⟨⟨w, z⟩, hwz, rfl⟩ := (mf b).mp hb
      have : v = w := Fin.ext h
      subst w
      exact (mf _).mpr ⟨(u, z), ht.trans u v z huv hwz, rfl⟩
    · exact .inl h
  · let m := (bitEncode (n, e, k)).length
    have hfm : 2 * (bitEncode f).length + 1 ≤ m := by
      have := length_bitEncode_sublist hsub
      simp only [m, length_bitEncode_prod]
      omega
    have hnm : n ≤ m := by have := length_le_length_bitEncode f; omega
    have hrm : (bitEncode r).length ≤ m * (6 * m + 3) := by
      refine (length_bitEncode_list_le (m := 3 * m + 1) ?_).trans (Nat.mul_le_mul (lr ▸ hnm) ?_)
      · intro a ha
        rw [BinaryNatEncoding.bitEncode_pair_nat_length]
        have := br a ha
        have h₁ := size_le_self a.1
        have h₂ := size_le_self a.2
        omega
      · omega
    rw [length_bitEncode_prod]
    exact Nat.add_le_add hfm hrm

/-- **CONNECTED TRANSITIVE SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem connectedTransitiveSubgraph_mem_NP :
    connectedTransitiveSubgraphDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cr := polyCanonical_list (polyCanonical_prod cn cn)
  have dr := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (α := TransitiveSubgraphInstance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod cr cn))
    (polyDecodable_prod dn (polyDecodable_prod dr dn)) (polyCanonical_prod cr cr)
    (polyDecodable_prod dr dr) (P := fun i => WellFormed i ∧ ConnectedTransitiveSubgraphFeasible i)
    (fun x => ?_) tests_accepts (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X + Polynomial.X * (6 * Polynomial.X + 3)) fun i h => ?_
  · cases hx : bitDecode (α := TransitiveSubgraphInstance) x <;>
      simp [connectedTransitiveSubgraphDec, hx]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph
