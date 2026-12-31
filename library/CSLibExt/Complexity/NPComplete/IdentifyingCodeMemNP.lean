/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IdentifyingCodeDefs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# IDENTIFYING CODE belongs to NP

The verifier checks the simple edge list directly. The certificate consists of a table of vertex
numbers and depths to certify connectivity, and a list of codewords. The verifier checks that the
table has `n > 0` rows with keys `0, …, n - 1` in order. It generates this range from the table
length, not from the binary input `n`. Each nonzero vertex needs a row of smaller depth within
radius one. On a connected graph the radius-one test is just equality or an edge in either
orientation.

For a well-formed instance with an identifying code of size at most `K`, take distances from zero
as depths and list the codewords. Since `K ≤ n` and every nonzero vertex is an edge endpoint,
each list in this witness has length at most twice the edge count plus one.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IdentifyingCode

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Certificate := List (ℕ × ℕ) × List ℕ

private def near (E : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a = b) || E.any fun e => decide (e = (a, b)) || decide (e = (b, a))

private theorem near_iff {n : ℕ} {E : List (ℕ × ℕ)} (a b : Fin n) :
    near E a b = true ↔ a = b ∨ (Cslib.Complexity.Karp.edgeGraph n E).Adj a b := by
  simp only [near, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]
  grind

private theorem near_dist {n : ℕ} {E : List (ℕ × ℕ)}
    (hc : (Cslib.Complexity.Karp.edgeGraph n E).Connected) (a b : Fin n) :
    near E a b = true ↔ (Cslib.Complexity.Karp.edgeGraph n E).dist a b ≤ 1 := by
  rw [near_iff, Nat.le_one_iff_eq_zero_or_eq_one, hc.dist_eq_zero_iff,
    SimpleGraph.dist_eq_one_iff_adj]

private def check (i : IdentifyingCodeInstance) (w : Certificate) : Bool :=
  let E := i.2.1
  let D := w.1
  let C := w.2
  decide (E.dedup = E) && (E.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) &&
    !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) && !decide (i.1 < i.2.2) &&
    decide (0 < i.1) && decide (D.length = i.1) && decide (D.map Prod.fst = List.range D.length) &&
    (D.all fun p => decide (p.1 = 0) || D.any fun q => decide (q.2 < p.2) && near E p.1 q.1) &&
    !decide (i.2.2 < C.length) && (C.all fun c => decide (c < i.1)) &&
    (D.all fun p => C.any fun c => near E c p.1) &&
    D.all fun p => D.all fun q => decide (p.1 = q.1) ||
      C.any fun c => !decide (near E c p.1 = near E c q.1)

private theorem check_sound {n K : ℕ} {E : List (ℕ × ℕ)} {w : Certificate}
    (h : check (n, E, K) w = true) :
    WellFormed (n, E, K) ∧ IdentifyingCodeFeasible (n, E, K) := by
  obtain ⟨D, C⟩ := w
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, List.dedup_eq_self,
    and_assoc] at h
  obtain ⟨hnd, he, hK, hn, hl, ha, hp, hlen, hb, hcover, hsep⟩ := h
  rw [hl] at ha
  let root : Fin n := ⟨0, hn⟩
  have rows (v : Fin n) : ∃ p ∈ D, p.1 = v.val := by
    rw [← List.mem_map, ha]
    exact List.mem_range.mpr v.isLt
  have hlt (p : ℕ × ℕ) (h : p ∈ D) : p.1 < n := by
    rw [← List.mem_range, ← ha]
    exact List.mem_map.mpr ⟨p, h, rfl⟩
  have hc : (Cslib.Complexity.Karp.edgeGraph n E).Connected := by
    have reach (d : ℕ) (v : Fin n) (hv : (v.val, d) ∈ D) :
        (Cslib.Complexity.Karp.edgeGraph n E).Reachable v root := by
      induction d using Nat.strong_induction_on generalizing v with
      | _ d ih =>
        rcases hp _ hv with hz | ⟨⟨u, e⟩, hu, hed, hadj⟩
        · rw [show v = root from Fin.ext hz]
        · let z : Fin n := ⟨u, hlt _ hu⟩
          have hz := ih e hed z hu
          rcases (near_iff v z).mp hadj with he | he
          · exact he ▸ hz
          · exact he.reachable.trans hz
    have allReach (v : Fin n) : (Cslib.Complexity.Karp.edgeGraph n E).Reachable v root := by
      obtain ⟨⟨a, d⟩, ha, he⟩ := rows v
      change a = v.val at he
      exact reach d v (he ▸ ha)
    have : Nonempty (Fin n) := ⟨root⟩
    exact ⟨fun u v => (allReach u).trans (allReach v).symm⟩
  let S := Finset.univ.filter fun v : Fin n => v.val ∈ C
  have mem (v : Fin n) : v ∈ S ↔ v.val ∈ C := by simp [S]
  refine ⟨⟨⟨hnd, he⟩, hc, hK⟩, S, ?_, ?_, ?_⟩
  · refine le_trans ?_ ((List.toFinset_card_le C).trans hlen)
    exact Finset.card_le_card_of_injOn Fin.val (fun v hv => List.mem_toFinset.mpr ((mem v).mp hv))
      Fin.val_injective.injOn
  · intro v
    obtain ⟨p, hp, he⟩ := rows v
    obtain ⟨c, hc', hnear⟩ := hcover p hp
    rw [he] at hnear
    let z : Fin n := ⟨c, hb c hc'⟩
    exact ⟨z, (mem z).mpr hc', (near_dist hc z v).mp hnear⟩
  · intro u v huv
    obtain ⟨p, hp, ep⟩ := rows u
    obtain ⟨q, hq, eq⟩ := rows v
    have hs := hsep p hp q hq
    rw [ep, eq] at hs
    obtain ⟨c, hc', hd⟩ := hs.resolve_left (fun e => huv (Fin.ext e))
    let z : Fin n := ⟨c, hb c hc'⟩
    exact ⟨z, (mem z).mpr hc', fun h => hd (Bool.eq_iff_iff.mpr
      ((near_dist hc z u).trans (h.trans (near_dist hc z v).symm)))⟩

-- Every vertex except zero occurs in the edge list of a connected graph.
private theorem vertex_bound {n : ℕ} {E : List (ℕ × ℕ)}
    (hc : (Cslib.Complexity.Karp.edgeGraph n E).Connected) : n ≤ 2 * E.length + 1 := by
  let r : Fin n := ⟨0, hc.nonempty.some.pos⟩
  let L := 0 :: (E.map Prod.fst ++ E.map Prod.snd)
  have h : (Finset.univ : Finset (Fin n)).card ≤ L.toFinset.card := by
    refine Finset.card_le_card_of_injOn Fin.val (fun v _ => ?_) Fin.val_injective.injOn
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_cons, List.mem_append]
    by_cases hv : v = r
    · exact Or.inl (congrArg Fin.val hv)
    obtain ⟨p, hp, -⟩ := SimpleGraph.exists_parent hc hv
    rw [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hp
    rcases hp.2 with he | he
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨_, he, rfl⟩))
    · exact Or.inr (Or.inr (List.mem_map.mpr ⟨_, he, rfl⟩))
  simpa [L, two_mul] using h.trans (List.toFinset_card_le L)

private theorem check_complete {n K : ℕ} {E : List (ℕ × ℕ)}
    (hw : WellFormed (n, E, K)) (hf : IdentifyingCodeFeasible (n, E, K)) :
    ∃ w : Certificate, check (n, E, K) w = true ∧
      (bitEncode w).length ≤ 22 * (bitEncode (n, E, K)).length ^ 2 := by
  obtain ⟨hE, hc, hk⟩ := hw
  obtain ⟨S, hs, hcover, hsep⟩ := hf
  simp only [Graph] at hc hk hs hcover hsep
  let r : Fin n := ⟨0, hc.nonempty.some.pos⟩
  let row (v : Fin n) := (v.val, (Cslib.Complexity.Karp.edgeGraph n E).dist r v)
  let D := (List.finRange n).map row
  let C := S.toList.map Fin.val
  have hD : D.length = n := by simp [D]
  have hC : C.length ≤ K := by simpa [C] using hs
  have hb : ∀ c ∈ C, c < n := by
    intro c h
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    exact v.isLt
  have mem (c : Fin n) (h : c ∈ S) : c.val ∈ C :=
    List.mem_map.mpr ⟨c, Finset.mem_toList.mpr h, rfl⟩
  refine ⟨(D, C), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not, not_lt, List.all_eq_true, List.any_eq_true, List.dedup_eq_self,
      and_assoc]
    refine ⟨hE.1, hE.2, hk, r.pos, hD, ?_, ?_, hC, hb, ?_, ?_⟩
    · rw [hD, List.map_map]
      exact List.map_coe_finRange_eq_range
    · intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      by_cases hv : v = r
      · exact Or.inl (congrArg Fin.val hv)
      obtain ⟨u, hu, hd⟩ := SimpleGraph.exists_parent hc hv
      exact Or.inr ⟨row u, List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩,
        Nat.lt_of_succ_le hd.le, (near_iff v u).mpr (Or.inr hu)⟩
    · intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨c, h, hd⟩ := hcover v
      exact ⟨c, mem c h, (near_dist hc c v).mpr hd⟩
    · intro p hp q hq
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hq
      by_cases he : u = v
      · exact Or.inl (congrArg Fin.val he)
      obtain ⟨c, h, hd⟩ := hsep u v he
      exact Or.inr ⟨c, mem c h, fun heq => hd ((near_dist hc c u).symm.trans
        ((Bool.eq_iff_iff.mp heq).trans (near_dist hc c v)))⟩
  · have hn : n ≤ (bitEncode (n, E, K)).length := by
      simp only [length_bitEncode_prod]
      have hvertices := vertex_bound hc
      have hedges := length_le_length_bitEncode E
      omega
    have ed := length_bitEncode_list_le (l := D) (m := 3 * n + 1) (by
      intro p hp
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp hp
      obtain ⟨w, hw, hl⟩ := hc.exists_path_of_dist r v
      have hd : (row v).2 < n := by simpa [hl, row] using hw.length_lt
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have hkey := (size_le_self (row v).1).trans v.isLt.le
      have hdepth := (size_le_self (row v).2).trans hd.le
      omega)
    have ec := bounded_nat_list_encode_length_le C n (hC.trans hk) hb
    rw [hD] at ed
    rw [length_bitEncode_prod]
    nlinarith [Nat.mul_le_mul hn hn, r.pos]

/-- **IDENTIFYING CODE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem identifyingCode_mem_NP :
    identifyingCodeDec ∈ Cslib.Complexity.NP := by
  have pairs := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have decPairs := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (α := IdentifyingCodeInstance) (β := Certificate)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod pairs polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod decPairs polyDecodable_nat))
    (polyCanonical_prod pairs (polyCanonical_list polyCanonical_nat))
    (polyDecodable_prod decPairs (polyDecodable_list polyDecodable_nat))
    (P := fun i => WellFormed i ∧ IdentifyingCodeFeasible i) (V := fun z => check z.1 z.2)
    ?_ ?_ (fun _ _ => check_sound) (Polynomial.C 22 * Polynomial.X ^ 2) ?_
  · intro x
    cases h : bitDecode (α := IdentifyingCodeInstance) x <;> simp [identifyingCodeDec, h]
  · unfold check near
    fun_prop
  · rintro ⟨n, E, K⟩ ⟨hw, hf⟩
    simpa using check_complete hw hf

end MetaMathlibExt.Complexity.NPComplete.IdentifyingCode
