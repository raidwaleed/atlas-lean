/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PARTITION INTO PERFECT MATCHINGS with K = 2 belongs to NP

The certificate is a list with one colour bit per vertex. The verifier checks that the instance is
well formed, that the list has as many entries as there are vertices, and that every vertex has
exactly one neighbour of its own colour.

The vertex count is binary, but the verifier only loops over the positions of the certificate. In a
solution every vertex occurs on an edge, so there are at most twice as many vertices as edges, and
a yes-instance has an accepted certificate whose encoding is at most three times as long as that of
the instance.

The reduction from SAT is in
`CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoHardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

open PartitionIntoPerfectMatchings (PartitionIntoPerfectMatchingsInstance
  PartitionIntoPerfectMatchingsFeasible)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The distinct vertices `u` and `v` have the same colour and are joined by an edge.
private def Mate (E : List (ℕ × ℕ)) (c : List Bool) (u v : ℕ) : Prop :=
  c.getD v false = c.getD u false ∧ u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E)

private def Check (i : PartitionIntoPerfectMatchingsInstance) (c : List Bool) : Prop :=
  WellFormed i ∧ c.length = i.1 ∧ ∀ u ∈ List.range c.length, ∃ v ∈ List.range c.length,
    Mate i.2.1 c u v ∧ ∀ t ∈ List.range c.length, Mate i.2.1 c u t → t = v

private instance instDecidableCheck (i : PartitionIntoPerfectMatchingsInstance) (c : List Bool) :
    Decidable (Check i c) := by
  unfold Check WellFormed PartitionIntoPerfectMatchings.WellFormed Mate
  infer_instance

variable {n k : ℕ} {E : List (ℕ × ℕ)}

-- Every vertex has exactly one neighbour of its own colour.
private def Paired (E : List (ℕ × ℕ)) (c : Fin n → Bool) : Prop :=
  ∀ u, ∃! v, c v = c u ∧ (edgeGraph n E).Adj u v

private theorem check_ofFn {c : Fin n → Bool} :
    Check (n, E, k) (List.ofFn c) ↔ WellFormed (n, E, k) ∧ Paired E c := by
  have h (u v : Fin n) : Mate E (List.ofFn c) u v ↔ c v = c u ∧ (edgeGraph n E).Adj u v := by
    simp [Mate, edgeGraph, Fin.ext_iff]
  simp only [Check, Paired, ExistsUnique, ← h, List.length_ofFn, List.mem_range, true_and,
    Fin.forall_iff, Fin.exists_iff, Fin.ext_iff, exists_prop]

private theorem feasible_iff :
    PartitionIntoPerfectMatchingsFeasible (n, E, 2) ↔ ∃ c : Fin n → Bool, Paired E c := by
  constructor
  · rintro ⟨l, hl, c, h⟩
    let f := finTwoEquiv ∘ Fin.castLE hl
    have hf : Function.Injective f := finTwoEquiv.injective.comp (Fin.castLE_injective hl)
    refine ⟨f ∘ c, fun u => ?_⟩
    obtain ⟨v, ⟨_, hv, huv⟩, hu⟩ := h (c u) (v := u) rfl
    exact ⟨v, ⟨congrArg f hv, huv⟩, fun t ht => hu t ⟨rfl, hf ht.1, ht.2⟩⟩
  · rintro ⟨c, h⟩
    refine ⟨2, le_rfl, fun u => finTwoEquiv.symm (c u), ?_⟩
    rintro _ u rfl
    obtain ⟨v, ⟨hv, huv⟩, hu⟩ := h u
    exact ⟨v, ⟨rfl, congrArg _ hv, huv⟩, fun t ht =>
      hu t ⟨finTwoEquiv.symm.injective ht.2.1, ht.2.2⟩⟩

-- No isolated vertices: the endpoints of the edges cover the entire range.
private theorem vertex_bound {c : Fin n → Bool} (h : Paired E c) : n ≤ 2 * E.length := by
  have hs : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := fun u hu => by
    obtain ⟨v, ⟨_, _, he⟩, _⟩ := h ⟨u, List.mem_range.mp hu⟩
    exact List.mem_append.mpr (he.imp (List.mem_map_of_mem (f := Prod.fst))
      (List.mem_map_of_mem (f := Prod.snd)))
  simpa [two_mul] using (List.nodup_range.subperm hs).length_le

attribute [local fun_prop] PolyRaw.le in
private theorem polyCheck : PolyRaw fun q : PartitionIntoPerfectMatchingsInstance × List Bool =>
    decide (Check q.1 q.2) := by
  simp only [Check, WellFormed, PartitionIntoPerfectMatchings.WellFormed, Mate,
    ← List.dedup_eq_self, ne_eq, imp_iff_not_or, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **PARTITION INTO PERFECT MATCHINGS with `K = 2` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoPerfectMatchingsTwo_mem_NP :
    partitionIntoPerfectMatchingsTwoDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := PartitionIntoPerfectMatchingsInstance) (β := List Bool)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_list polyCanonical_bool) (polyDecodable_list polyDecodable_bool)
    (P := fun i => WellFormed i ∧ PartitionIntoPerfectMatchingsFeasible i) (fun x => ?_) polyCheck
    ?_ (3 * Polynomial.X) ?_
  · cases h : bitDecode (α := PartitionIntoPerfectMatchingsInstance) x <;>
      simp [partitionIntoPerfectMatchingsTwoDec, h]
  · rintro ⟨n, E, k⟩ c h
    have h : Check (n, E, k) c := of_decide_eq_true h
    obtain ⟨⟨-, rfl⟩, rfl, -⟩ := id h
    have hc := check_ofFn (c := fun u : Fin c.length => c[u]) |>.mp (by simpa using h)
    exact ⟨hc.1, feasible_iff.mpr ⟨_, hc.2⟩⟩
  · rintro ⟨n, E, k⟩ ⟨⟨hw, rfl⟩, hf⟩
    obtain ⟨c, hc⟩ := feasible_iff.mp hf
    refine ⟨List.ofFn c, decide_eq_true (check_ofFn.mpr ⟨⟨hw, rfl⟩, hc⟩), ?_⟩
    have hn := vertex_bound hc
    have hE := PolyRaw.length_le_encode_list E
    simp only [length_bitEncode_bits, List.length_ofFn, PolyRaw.encode_prod, List.length_append,
      length_delimit, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
