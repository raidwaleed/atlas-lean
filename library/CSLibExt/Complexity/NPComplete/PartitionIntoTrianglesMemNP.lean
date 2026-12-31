/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartitionIntoTrianglesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-!
# PARTITION INTO TRIANGLES belongs to NP

A certificate lists the triples of vertex numbers. The verifier works on the decoded instance and
certificate: it checks that the edge list is well formed, that the listed vertices are distinct and
in range and that their number is the vertex count, and that each entry of the certificate has three
elements, any two of them equal or joined by an edge. Every vertex of a yes-instance is an endpoint
of an edge, so the vertex count, although it is written in binary, is at most twice the length of
the edge list. This bounds the encoded length of the certificate that completeness builds.

The module also gives a polynomial-time test `graphCheck` on bit strings `N` and `E`. When `E`
decodes to an edge list, it accepts exactly when this list, with the number that `N` decodes to as
its vertex count, is a well-formed instance. It is the GRAPH COLORING verifier run with the identity
coloring.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)
open GraphColoring.Verification (gcCheck isPolyTime_gcCheck)

/-! ### Certificates on decoded data -/

private abbrev Triples := List (List ℕ)

private def Triangle (E : List (ℕ × ℕ)) (t : List ℕ) : Prop :=
  t.length = 3 ∧ ∀ a ∈ t, ∀ b ∈ t, a = b ∨ (a, b) ∈ E ∨ (b, a) ∈ E

private def Valid (i : PartitionIntoTrianglesInstance) (ts : Triples) : Prop :=
  ts.flatten.length = i.1 ∧ ts.flatten.Nodup ∧ (∀ v ∈ ts.flatten, v < i.1) ∧
    ∀ t ∈ ts, Triangle i.2 t

private theorem valid_of_feasible {i : PartitionIntoTrianglesInstance}
    (h : PartitionIntoTrianglesFeasible i) : ∃ ts, Valid i ts := by
  obtain ⟨ts, hp, ht, ha⟩ := h
  refine ⟨ts.map (List.map Fin.val), ?_⟩
  rw [Valid, ← List.map_flatten, List.length_map, hp.length_eq, List.length_finRange]
  refine ⟨rfl, (hp.symm.nodup (List.nodup_finRange _)).map Fin.val_injective,
    List.forall_mem_map.mpr fun a _ => a.isLt, List.forall_mem_map.mpr fun t hm => ?_⟩
  refine ⟨by rw [List.length_map, (ht t hm).1], List.forall_mem_map.mpr fun a h₁ =>
    List.forall_mem_map.mpr fun b h₂ => ?_⟩
  by_cases he : a = b
  · exact Or.inl (congrArg Fin.val he)
  · exact Or.inr ((SimpleGraph.fromRel_adj _ _ _).mp (ha t hm a h₁ b h₂ he)).2

private theorem Valid.feasible {i : PartitionIntoTrianglesInstance} {ts : Triples}
    (h : Valid i ts) : PartitionIntoTrianglesFeasible i := by
  have lift : ∃ us : List (List (Fin i.1)), us.map (List.map Fin.val) = ts := by
    refine ⟨ts.attach.map (fun t => t.val.attach.map (fun a =>
      ⟨a.val, h.2.2.1 _ (List.mem_flatten.mpr ⟨t.val, t.property, a.property⟩)⟩)), ?_⟩
    simp [Function.comp_def]
  obtain ⟨us, rfl⟩ := lift
  rw [Valid, ← List.map_flatten, List.length_map] at h
  obtain ⟨hlen, hnd, -, ht⟩ := h
  have hd := List.Nodup.of_map _ hnd
  have tri := List.forall_mem_map.mp ht
  refine ⟨us, (hd.subperm (fun a _ => List.mem_finRange a)).perm_of_length_le (by simp [hlen]),
    fun t hm => ⟨by simpa using (tri t hm).1, (List.nodup_flatten.mp hd).1 t hm⟩,
    fun t hm a ha b hb hab => ?_⟩
  exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hab,
    ((tri t hm).2 _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)).resolve_left
      (fun he => hab (Fin.ext he))⟩

/-- Each listed vertex occurs as one of the two endpoints of an input edge. -/
private theorem Valid.vertices_le {i : PartitionIntoTrianglesInstance} {ts : Triples}
    (h : Valid i ts) : i.1 ≤ 2 * i.2.length := by
  have sub : ts.flatten ⊆ i.2.map Prod.fst ++ i.2.map Prod.snd := by
    intro a ha
    obtain ⟨t, ht, hat⟩ := List.mem_flatten.mp ha
    obtain ⟨hl, hadj⟩ := h.2.2.2 t ht
    have hc : 1 < t.toFinset.card := by
      rw [List.toFinset_card_of_nodup ((List.nodup_flatten.mp h.2.1).1 t ht), hl]
      decide
    obtain ⟨b, hb, hne⟩ := Finset.exists_mem_ne hc a
    rw [List.mem_append]
    rcases (hadj a hat b (List.mem_toFinset.mp hb)).resolve_left (Ne.symm hne) with he | he
    · exact Or.inl (List.mem_map_of_mem (f := Prod.fst) he)
    · exact Or.inr (List.mem_map_of_mem (f := Prod.snd) he)
  simpa [h.1, two_mul] using h.2.1.length_le_of_subset sub

private theorem Valid.short {i : PartitionIntoTrianglesInstance} {ts : Triples}
    (h : Valid i ts) : (bitEncode ts).length ≤ 64 * ((bitEncode i).length + 1) ^ 2 := by
  have hsize := h.vertices_le.trans (Nat.mul_le_mul_left 2
    ((PolyRaw.length_le_encode_list i.2).trans (PolyRaw.length_encode_snd_le i)))
  have hl : ts.map List.length = List.replicate ts.length 3 :=
    List.map_eq_replicate_iff.mpr fun t ht => (h.2.2.2 t ht).1
  have ht := h.1
  rw [List.length_flatten, hl, List.sum_replicate, smul_eq_mul] at ht
  have hb : ∀ t ∈ ts, (bitEncode t).length ≤ 3 * (2 * i.1 + 1) := fun t hm => by
    refine (h.2.2.2 t hm).1 ▸ PolyRaw.length_encode_list_le t i.1 fun a ha => ?_
    rw [BinaryNatEncoding.length_bitEncode, Nat.size_le]
    exact (h.2.2.1 a (List.mem_flatten.mpr ⟨t, hm, ha⟩)).trans Nat.lt_two_pow_self
  refine (PolyRaw.length_encode_list_le ts _ hb).trans ?_
  have : ts.length ≤ 2 * (bitEncode i).length := by omega
  nlinarith

/-! ### Well-formed instances via identity colorings -/

@[no_expose] public def graphCheck (N E : List Bool) : Bool :=
  gcCheck (delimit N ++ (delimit E ++ N)) E

open GraphColoring.Verification in
public theorem graphCheck_iff {E : List Bool} {es : List (ℕ × ℕ)} (he : bitDecode E = some es)
    (N : List Bool) : graphCheck N E = true ↔ WellFormed (decodeNat N, es) := by
  have hn : bitDecode (α := ℕ) N = some (decodeNat N) := rfl
  simp only [graphCheck, gcCheck, bitDecode_prod_eq, undelimit_delimit, Option.bind_some,
    hn, he, Option.map_some]
  refine ⟨fun h => (sound h).1, ?_⟩
  rintro ⟨hnd, hw⟩
  simp only [ok, recs, List.zipWith_self, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    bne_iff_ne, List.all_eq_true, List.forall_mem_map, single_iff, allPairs_iff, List.pairwise_map]
  refine ⟨⟨⟨trivial, eq_or_ne _ _⟩, fun e he' => ?_⟩, ?_⟩
  · obtain ⟨hu, hv, hne, -⟩ := hw e he'
    exact ⟨hu, hv, hu, hv, hne, hne⟩
  · refine hnd.imp_of_mem fun {a b} ha hb hne => ?_
    rw [pairOk_iff]
    refine ⟨fun h => hne (Prod.ext h.1 h.2), fun h => ?_, id, id, id, id⟩
    exact (hw b hb).2.2.2 ((show a = (b.2, b.1) from Prod.ext h.1 h.2) ▸ ha)

public theorem polyGraphCheck {N E : List Bool → List Bool} (hn : IsPolyTime N)
    (he : IsPolyTime E) : IsPolyTime fun s => graphCheck (N s) (E s) :=
  (polyPair (polyPack hn (polyPack he hn)) he).comp isPolyTime_gcCheck

/-! ### The verifier -/

private def check (z : PartitionIntoTrianglesInstance × Triples) : Bool :=
  have : Decidable (WellFormed z.1 ∧ Valid z.1 z.2) := by
    unfold WellFormed Valid Triangle
    infer_instance
  decide (WellFormed z.1 ∧ Valid z.1 z.2)

private theorem check_iff {z : PartitionIntoTrianglesInstance × Triples} :
    check z = true ↔ WellFormed z.1 ∧ Valid z.1 z.2 := by
  simp [check]

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [WellFormed, Valid, Triangle, ← List.dedup_eq_self, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem]
  fun_prop

/-- **PARTITION INTO TRIANGLES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partitionIntoTriangles_mem_NP :
    partitionIntoTrianglesDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_prod dn (polyDecodable_list (polyDecodable_prod dn dn)))
    (polyCanonical_list (polyCanonical_list cn)) (polyDecodable_list (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ PartitionIntoTrianglesFeasible i) (fun x => ?_) polyCheck
    (fun i ts h => (check_iff.mp h).imp_right Valid.feasible)
    (Polynomial.C 64 * (Polynomial.X + 1) ^ 2) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := PartitionIntoTrianglesInstance) x <;>
      simp [partitionIntoTrianglesDec, hx]
  · obtain ⟨ts, hts⟩ := valid_of_feasible hf
    exact ⟨ts, check_iff.mpr ⟨hw, hts⟩, by simpa using hts.short⟩

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoTriangles
