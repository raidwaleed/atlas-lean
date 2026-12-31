/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LargestCommonSubgraphDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Logic.Equiv.Fintype

/-!
# LARGEST COMMON SUBGRAPH belongs to NP

The vertex counts are binary: even writing a permutation of the vertices can be too expensive.
Instead the certificate selects edges of the first graph and lists the images of their endpoints.
Pairwise agreement in both directions lets us extend this partial correspondence to a permutation
when the two vertex counts agree. Isolated vertices therefore cost no certificate space.

The verifier compares decoded values, not raw bit strings. As with the original edge-list checks
from BANKS WINNER, it detects duplicate edges even if an endpoint has two different encodings.
`mem_NP_of_polyRaw` handles decoding the instance and certificate.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Pairs := List (ℕ × ℕ)
private abbrev Certificate := Pairs × Pairs

private def Valid (n : ℕ) (E : Pairs) : Prop :=
  E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E

-- The list has exactly one representative of each unordered edge.
private theorem edgeCount {n : ℕ} {E : Pairs} (h : Valid n E) :
    (edgeGraph n E).edgeSet.ncard = E.length := by
  let f : ∀ e ∈ (↑E.toFinset : Set (ℕ × ℕ)), Sym2 (Fin n) := fun e he =>
    s(⟨e.1, (h.2 e (List.mem_toFinset.mp he)).1⟩, ⟨e.2, (h.2 e (List.mem_toFinset.mp he)).2.1⟩)
  have hc : (↑E.toFinset : Set (ℕ × ℕ)).ncard = E.length := by
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup h.1]
  refine (Set.ncard_congr (t := (edgeGraph n E).edgeSet) f ?_ ?_ ?_).symm.trans hc
  · intro e he
    have hm := List.mem_toFinset.mp he
    exact ⟨fun eq => (h.2 e hm).2.2.1 (congrArg Fin.val eq), Or.inl hm⟩
  · intro a b ha hb hab
    rcases Sym2.eq_iff.mp hab with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Prod.ext (congrArg Fin.val hx) (congrArg Fin.val hy)
    · have eq : (a.2, a.1) = b := Prod.ext (congrArg Fin.val hy) (congrArg Fin.val hx)
      exact ((h.2 a (List.mem_toFinset.mp ha)).2.2.2 (eq.symm ▸ List.mem_toFinset.mp hb)).elim
  · intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      change (edgeGraph n E).Adj x y at he
      rcases he with ⟨-, hm | hm⟩
      · exact ⟨(x.val, y.val), List.mem_toFinset.mpr hm, rfl⟩
      · exact ⟨(y.val, x.val), List.mem_toFinset.mpr hm, Sym2.eq_swap⟩

private def Consistent (R : Pairs) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, (a.1 = b.1 ↔ a.2 = b.2)

-- Only pairs of actual vertices are needed, even for a certificate with irrelevant entries.
private theorem extendPairs {R : Pairs} (n : ℕ) (hr : Consistent R) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u v : Fin n, (u.val, v.val) ∈ R → σ u = v := by
  let D := {p : Fin n × Fin n // (p.1.val, p.2.val) ∈ R}
  have h (a b : D) : a.val.1 = b.val.1 ↔ a.val.2 = b.val.2 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    exact hr _ a.property _ b.property
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun a : D => a.val.1)
    (fun a => a.val.2) (fun a b he => Subtype.ext (Prod.ext he ((h a b).mp he)))
    (fun a b he => Subtype.ext (Prod.ext ((h a b).mpr he) he))
  exact ⟨σ, fun u v huv => hσ ⟨(u, v), huv⟩⟩

private def Matches (R : Pairs) (e d : ℕ × ℕ) : Prop :=
  ((e.1, d.1) ∈ R ∧ (e.2, d.2) ∈ R) ∨ ((e.1, d.2) ∈ R ∧ (e.2, d.1) ∈ R)

private def Accept (i : LargestCommonSubgraphInstance) (T : Certificate) : Prop :=
  WellFormed i ∧ i.1 = i.2.2.1 ∧ Valid i.1 T.1 ∧ i.2.2.2.2 ≤ T.1.length ∧
    Consistent T.2 ∧ ∀ e ∈ T.1, e ∈ i.2.1 ∧ ∃ d ∈ i.2.2.2.1, Matches T.2 e d

private theorem sound {i : LargestCommonSubgraphInstance} {T : Certificate} (h : Accept i T) :
    WellFormed i ∧ LargestCommonSubgraphFeasible i := by
  obtain ⟨n, E, m, F, k⟩ := i
  obtain ⟨S, R⟩ := T
  dsimp only [Accept] at h
  obtain ⟨hw, rfl, hs, hk, hr, hedges⟩ := h
  obtain ⟨σ, hσ⟩ := extendPairs n hr
  have he {x y : Fin n} (a : (x.val, y.val) ∈ S) :
      (x.val, y.val) ∈ E ∧ (edgeGraph n F).Adj (σ x) (σ y) := by
    obtain ⟨hE, ⟨u, v⟩, hd, hun⟩ := hedges _ a
    obtain ⟨hu, hv, hne, -⟩ := hw.2.1.2 _ hd
    let p : Fin n := ⟨u, hu⟩
    let q : Fin n := ⟨v, hv⟩
    have hpq : (edgeGraph n F).Adj p q := ⟨fun e => hne (congrArg Fin.val e), Or.inl hd⟩
    refine ⟨hE, ?_⟩
    rcases hun with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rwa [hσ x p hx, hσ y q hy]
    · rw [hσ x q hx, hσ y p hy]
      exact hpq.symm
  let G := edgeGraph n S
  refine ⟨hw, G, G.map σ.toEmbedding, ?_, ?_, ?_, hk.trans (edgeCount hs).ge,
    ⟨SimpleGraph.Iso.map σ G⟩⟩
  · intro x y hxy
    rcases hxy with ⟨hne, a | a⟩
    · exact ⟨hne, Or.inl (he a).1⟩
    · exact ⟨hne, Or.inr (he a).1⟩
  · intro x y hxy
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).mp hxy
    rcases huv with ⟨-, a | a⟩
    · exact (he a).2
    · exact (he a).2.symm
  · rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ σ.toEmbedding.sym2Map.injective]

-- Select the representatives in the original orientation; the graph itself is undirected.
private theorem selectEdges {n : ℕ} {E : Pairs} (h : Valid n E) {G : SimpleGraph (Fin n)}
    (hg : G ≤ edgeGraph n E) : ∃ S : Pairs, Valid n S ∧ S ⊆ E ∧ edgeGraph n S = G := by
  classical
  let P (e : ℕ × ℕ) := ∃ x y : Fin n, e = (x.val, y.val) ∧ G.Adj x y
  let S := E.filter (fun e => decide (P e))
  have mem (e) : e ∈ S ↔ e ∈ E ∧ P e := by simp [S]
  have hsub : S ⊆ E := fun e he => ((mem e).mp he).1
  refine ⟨S, ⟨h.1.filter _, ?_⟩, hsub, ?_⟩
  · intro e he
    obtain ⟨ha, hb, hc, hd⟩ := h.2 _ (hsub he)
    exact ⟨ha, hb, hc, fun hm => hd (hsub hm)⟩
  · have hdir (x y : Fin n) (he : (x.val, y.val) ∈ S) : G.Adj x y := by
      obtain ⟨u, v, huv, ha⟩ := ((mem _).mp he).2
      rwa [Fin.ext (Prod.mk.inj huv).1, Fin.ext (Prod.mk.inj huv).2]
    ext x y
    constructor
    · rintro ⟨-, he | he⟩
      · exact hdir x y he
      · exact (hdir y x he).symm
    · intro hxy
      rcases hg hxy with ⟨hne, he | he⟩
      · exact ⟨hne, Or.inl ((mem _).mpr ⟨he, x, y, rfl, hxy⟩)⟩
      · exact ⟨hne, Or.inr ((mem _).mpr ⟨he, y, x, rfl, hxy.symm⟩)⟩

private theorem short {n k : ℕ} {E F S R : Pairs} (hs : Valid n S) (hlen : S.length ≤ E.length)
    (hr : ∀ a ∈ R, a.1 < n ∧ a.2 < n) (hl : R.length ≤ 2 * E.length) :
    (bitEncode (S, R)).length ≤ 6 * (bitEncode (n, E, n, F, k)).length ^ 2 + 1 := by
  generalize hN : (bitEncode (n, E, n, F, k)).length = N
  simp only [PolyRaw.length_encode_prod] at hN
  have hE := PolyRaw.length_le_encode_list E
  have bound (L : Pairs) (h : ∀ a ∈ L, a.1 < n ∧ a.2 < n) :
      (bitEncode L).length ≤ L.length * (3 * N) := by
    refine (PolyRaw.length_encode_list_le L (3 * (bitEncode n).length + 1) ?_).trans
      (Nat.mul_le_mul_left _ (by omega))
    intro a ha
    rw [PolyRaw.length_encode_prod]
    have hx := PolyRaw.length_encode_nat_mono (h a ha).1.le
    have hy := PolyRaw.length_encode_nat_mono (h a ha).2.le
    omega
  have hS := bound S fun a ha => ⟨(hs.2 a ha).1, (hs.2 a ha).2.1⟩
  have hR := bound R hr
  have h := Nat.mul_le_mul_right (3 * N) (show 2 * S.length + R.length ≤ 2 * N by omega)
  rw [PolyRaw.length_encode_prod]
  nlinarith only [hS, hR, h]

private theorem complete {i : LargestCommonSubgraphInstance}
    (hw : WellFormed i) (hf : LargestCommonSubgraphFeasible i) :
    ∃ T : Certificate, (bitEncode T).length ≤ 6 * (bitEncode i).length ^ 2 + 1 ∧ Accept i T := by
  obtain ⟨n, E, m, F, k⟩ := i
  dsimp only [LargestCommonSubgraphFeasible, GraphG, GraphH] at hf
  obtain ⟨G, H, hg, hh, -, hk, ⟨σ⟩⟩ := hf
  have hnm : n = m := by simpa using Fintype.card_congr σ.toEquiv
  subst m
  obtain ⟨S, hs, hsub, heq⟩ := selectEdges hw.1 hg
  have hlen : S.length ≤ E.length := (List.subperm_of_subset hs.1 hsub).length_le
  let V := S.map Prod.fst ++ S.map Prod.snd
  have hv : ∀ a ∈ V, a < n := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact (hs.2 e he).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      exact (hs.2 e he).2.1
  let R := V.attach.map fun a => (a.val, (σ ⟨a.val, hv _ a.property⟩).val)
  have rep : ∀ a ∈ R, ∃ u : Fin n, a = (u.val, (σ u).val) := by
    intro a ha
    obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha
    exact ⟨⟨b.val, hv _ b.property⟩, rfl⟩
  have entry (u : Fin n) (hu : u.val ∈ V) : (u.val, (σ u).val) ∈ R :=
    List.mem_map.mpr ⟨⟨u.val, hu⟩, List.mem_attach _ _, rfl⟩
  refine ⟨(S, R), short hs hlen ?_ ?_, hw, rfl, hs, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨u, rfl⟩ := rep a ha
    exact ⟨u.isLt, (σ u).isLt⟩
  · simp only [R, List.length_map, List.length_attach, V, List.length_append]
    omega
  · rw [← heq, edgeCount hs] at hk
    exact hk
  · intro a ha b hb
    obtain ⟨u, rfl⟩ := rep a ha
    obtain ⟨v, rfl⟩ := rep b hb
    exact (Fin.ext_iff.symm.trans σ.injective.eq_iff.symm).trans Fin.ext_iff
  · intro e he
    let u : Fin n := ⟨e.1, (hs.2 e he).1⟩
    let v : Fin n := ⟨e.2, (hs.2 e he).2.1⟩
    have hu := entry u (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨e, he, rfl⟩)))
    have hv' := entry v (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨e, he, rfl⟩)))
    have ha : G.Adj u v := by
      rw [← heq]
      exact ⟨fun eq => (hs.2 _ he).2.2.1 (congrArg Fin.val eq), Or.inl he⟩
    refine ⟨hsub he, ?_⟩
    rcases hh (σ.map_adj_iff.mpr ha) with ⟨-, hd | hd⟩
    · exact ⟨_, hd, Or.inl ⟨hu, hv'⟩⟩
    · exact ⟨_, hd, Or.inr ⟨hu, hv'⟩⟩

/-! ### Polynomial time and membership -/

private def check (z : LargestCommonSubgraphInstance × Certificate) : Bool :=
  let : Decidable (WellFormed z.1) := by unfold WellFormed; infer_instance
  @decide (Accept z.1 z.2) (by unfold Accept Valid Consistent Matches; infer_instance)

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw check := by
  classical
  unfold check
  simp only [Accept, WellFormed, Valid, Consistent, Matches, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, Bool.decide_or, decide_not, Bool.decide_iff_dist, beq_eq_decide,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **LARGEST COMMON SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem largestCommonSubgraph_mem_NP :
    largestCommonSubgraphDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod cp
      (polyCanonical_prod cn (polyCanonical_prod cp cn))))
    (polyDecodable_prod dn (polyDecodable_prod dp
      (polyDecodable_prod dn (polyDecodable_prod dp dn))))
    (polyCanonical_prod cp cp) (polyDecodable_prod dp dp)
    (P := fun i => WellFormed i ∧ LargestCommonSubgraphFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (by simpa only [check, decide_eq_true_eq] using h))
    (6 * Polynomial.X ^ 2 + 1) fun i h => ?_
  · unfold largestCommonSubgraphDec
    cases bitDecode (α := LargestCommonSubgraphInstance) x <;> simp
  · obtain ⟨T, hlen, ha⟩ := complete h.1 h.2
    exact ⟨T, by simpa only [check, decide_eq_true_eq] using ha, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.LargestCommonSubgraph
