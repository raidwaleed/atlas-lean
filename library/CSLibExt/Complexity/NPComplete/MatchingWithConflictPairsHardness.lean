/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MatchingWithConflictPairsMemNP
import CSLibExt.Complexity.NPComplete.ZeroForcingNumberHardness
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# SAT reduces to MATCHING WITH CONFLICT PAIRS

Use Karp's reductions from SAT to CLIQUE and then INDEPENDENT-SET. Replace vertex `i` by
one edge with ends `2i` and `2i + 1`. All the edges are disjoint; the conflicts record
adjacency in the original graph. Thus taking `k` edges without a conflict is exactly choosing
`k` independent vertices.

The list characterization of a matching comes from `MatchingWithConflictPairsMemNP`. We
reuse the unary loops and adjacency test of `ZeroForcingNumberHardness` to enumerate even
isolated vertices and to write the conflicts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect CliqueReduction
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst)
open ZeroForcingNumber (linked linked_iff polyLinked polyFlatMapRange polyLength polyAffine
  front rest restStep unaryFields)

private def marker (i : ℕ) : ℕ × ℕ := (2 * i, 1 + 2 * i)

private theorem marker_inj : Function.Injective marker := by
  intro i j h
  simp [marker] at h
  omega

-- Both orientations of a conflict are harmless and each is listed only for distinct vertices.
private def conflicts (es : Bits) (n : ℕ) :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if linked es i j then [(marker i, marker j)] else []

private def target (es : Bits) (n k : ℕ) : MatchingWithConflictPairsInstance :=
  (2 * n, (List.range n).map marker, conflicts es n, k)

private theorem mem_conflicts {es : Bits} {n : ℕ} {c : (ℕ × ℕ) × (ℕ × ℕ)} :
    c ∈ conflicts es n ↔ ∃ i < n, ∃ j < n, linked es i j = true ∧ c = (marker i, marker j) := by
  simp only [conflicts, List.mem_flatMap, List.mem_range]
  refine exists_congr fun i => and_congr_right fun _ =>
    exists_congr fun j => and_congr_right fun _ => ?_
  cases h : linked es i j <;> simp

private theorem target_wellFormed (es : Bits) (n k : ℕ) : WellFormed (target es n k) := by
  refine ⟨⟨List.nodup_range.map marker_inj, fun e he => ?_⟩, fun c hc => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have := List.mem_range.mp hi
    refine ⟨?_, ?_, ?_, fun hr => ?_⟩
    · simp only [target, marker]; omega
    · simp only [target, marker]; omega
    · simp only [marker]; omega
    · obtain ⟨j, _, hj⟩ := List.mem_map.mp hr
      simp only [marker, Prod.mk.injEq] at hj
      omega
  · obtain ⟨i, hi, j, hj, hl, rfl⟩ := mem_conflicts.mp hc
    refine ⟨List.mem_map_of_mem (List.mem_range.mpr hi),
      List.mem_map_of_mem (List.mem_range.mpr hj), fun h => ?_⟩
    simp [linked, marker_inj h] at hl

private theorem feasible_iff {n k : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length) :
    MatchingWithConflictPairsFeasible (target (bitEncode (edgesOfBits n bs)) n k) ↔
      ∃ S, (toGraph n bs).IsNIndepSet k S := by
  let es := bitEncode (edgesOfBits n bs)
  have hw := target_wellFormed es n k
  let f : Fin n → ℕ × ℕ := fun i => marker i.val
  have hf : Function.Injective f := fun _ _ h => Fin.ext (marker_inj h)
  constructor
  · intro h
    obtain ⟨L, hK, hE, hnd, hfree⟩ := list_of_feasible hw h
    let S := Finset.univ.filter fun i => f i ∈ L
    have hS (i : Fin n) : i ∈ S ↔ f i ∈ L := by simp [S]
    refine ⟨S, fun i hi j hj _ hij => ?_, ?_⟩
    · have hc : (f i, f j) ∈ conflicts es n :=
        mem_conflicts.mpr ⟨i, i.isLt, j, j.isLt, (linked_iff hl i j).mpr hij, rfl⟩
      rcases hfree _ hc with h | h
      · exact h (f i) ((hS i).mp hi) rfl
      · exact h (f j) ((hS j).mp hj) rfl
    · have him : S.image f = L.toFinset := by
        ext p
        rw [Finset.mem_image, List.mem_toFinset]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (hS i).mp hi
        · intro hp
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (hE p hp)
          exact ⟨⟨i, List.mem_range.mp hi⟩, (hS _).mpr hp, rfl⟩
      have hn : L.Nodup := List.Nodup.of_map _ (List.nodup_append.mp hnd).1
      rw [← Finset.card_image_of_injective S hf, him, List.toFinset_card_of_nodup hn]
      exact hK
  · rintro ⟨S, hS⟩
    let L := S.toList.map f
    have avoid (i : ℕ) (hi : i < n) (hn : (⟨i, hi⟩ : Fin n) ∉ S) :
        ∀ p ∈ L, s((marker i).1, (marker i).2) ≠ s(p.1, p.2) := by
      intro p hp h
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      simp only [f, marker, Sym2.eq_iff] at h
      exact hn ((show j = ⟨i, hi⟩ from Fin.ext (by dsimp; omega)) ▸ Finset.mem_toList.mp hj)
    refine feasible_of_list (i := target es n k) hw.1 (L := L) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact List.mem_map_of_mem (List.mem_range.mpr i.isLt)
    · simp only [L, List.map_map, Function.comp_def, f, marker, List.nodup_append]
      refine ⟨S.nodup_toList.map ?_, S.nodup_toList.map ?_, ?_⟩
      · intro i j h
        dsimp only at h
        exact Fin.ext (by omega)
      · intro i j h
        dsimp only at h
        exact Fin.ext (by omega)
      · intro a ha b hb
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
        omega
    · simp [target, L, hS.card_eq]
    · intro c hc
      obtain ⟨i, hi, j, hj, hij, rfl⟩ := mem_conflicts.mp hc
      have hadj := (linked_iff hl ⟨i, hi⟩ ⟨j, hj⟩).mp hij
      by_cases hm : (⟨i, hi⟩ : Fin n) ∈ S
      · exact Or.inr (avoid j hj fun h => hS.isIndepSet hm h hadj.ne hadj)
      · exact Or.inl (avoid i hi hm)

/-! ### Writing the two lists in polynomial time -/

private theorem polyMarker {u : Bits → Bits} (hu : IsPolyTime u) :
    IsPolyTime fun x => bitEncode (marker (u x).length) := by
  have he : IsPolyTime fun x => encodeNat (2 * (u x).length) := by
    simpa only [Nat.zero_add] using polyAffine hu 0 2
  exact polyPack he (polyAffine hu 1 2)

private def block (es : Bits) (i j : ℕ) : Bits :=
  if linked es i j then delimit (bitEncode (marker i, marker j)) else []

private theorem polyBlock {e u v : Bits → Bits} (he : IsPolyTime e) (hu : IsPolyTime u)
    (hv : IsPolyTime v) : IsPolyTime fun x => block (e x) (u x).length (v x).length :=
  polyIte (polyLinked he hu hv) ((polyPack (polyMarker hu) (polyMarker hv)).comp polyDelimit)
    (polyConst [])

private theorem polyConflicts {e v : Bits → Bits} (he : IsPolyTime e) (hv : IsPolyTime v) :
    IsPolyTime fun x => bitEncode (conflicts (e x) (v x).length) := by
  have enc (es : Bits) (n : ℕ) : bitEncode (conflicts es n) =
      (List.range n).flatMap fun i => (List.range n).flatMap (block es i) := by
    rw [bitEncode_eq_flatMap, conflicts, List.flatMap_assoc]
    refine List.flatMap_congr fun i _ => ?_
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun j _ => ?_
    cases h : linked es i j <;> simp [block, h]
  simp only [enc]
  refine polyFlatMapRange (f := fun x i => (List.range (v x).length).flatMap (block (e x) i)) ?_ hv
  refine polyFlatMapRange (f := fun s => block (e (firstFrame s)) (afterFrame s).length) ?_
    (polyFirstFrame.comp hv)
  exact polyBlock ((polyFirstFrame.comp polyFirstFrame).comp he)
    (polyFirstFrame.comp polyAfterFrame) polyAfterFrame

-- The edge list is the second field of the DENSEST k-SUBGRAPH converter's output.
-- The preceding maps always give a full matrix, even on a failed SAT parse (`noKG`).
private def fromGraph (x : Bits) : Bits :=
  bitEncode (target (firstFrame (afterFrame (cliqueToDensest x)))
    (front (rest x)).length (front x).length)

private theorem polyFromGraph : IsPolyTime fromGraph := by
  have hk : IsPolyTime front := polyScan _ _ _
  have hn : IsPolyTime (fun x => front (rest x)) := (polyScan restStep _ true).comp hk
  have he := (isPolyTime_cliqueToDensest.comp polyAfterFrame).comp polyFirstFrame
  have hsize : IsPolyTime fun x => encodeNat (2 * (front (rest x)).length) := by
    simpa only [Nat.zero_add] using polyAffine hn 0 2
  have hm : IsPolyTime fun x => bitEncode ((List.range (front (rest x)).length).map marker) := by
    simp only [bitEncode_eq_flatMap, List.flatMap_map]
    exact polyFlatMapRange (f := fun _ i => delimit (bitEncode (marker i)))
      ((polyMarker polyAfterFrame).comp polyDelimit) hn
  exact polyPack hsize (polyPack hm (polyPack (polyConflicts he hn) (hk.comp polyLength)))

private theorem fromGraph_correct {n k : ℕ} {bs : Bits} (hl : bs.length = (pairs n).length) :
    indSetDec (encodeKG k n bs) = matchingWithConflictPairsDec (fromGraph (encodeKG k n bs)) := by
  classical
  have he : firstFrame (afterFrame (cliqueToDensest (encodeKG k n bs))) =
      bitEncode (edgesOfBits n bs) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hl, ite_true]
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode (edgesOfBits n bs)) ++ bitEncode (k, k.choose 2)))) = _
    simp
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hl, fromGraph, he,
    encodeKG, (unaryFields k _).1, (unaryFields k _).2, (unaryFields n _).1]
  simp only [List.length_replicate, matchingWithConflictPairsDec, bitDecode_bitEncode,
    decide_eq_true_eq, target_wellFormed, true_and, feasible_iff hl]

/-- **SAT reduces to MATCHING WITH CONFLICT PAIRS.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Darmann, Pferschy, Schauer and Woeginger (2011). -/
public theorem satDec_polyManyOneRed_matchingWithConflictPairs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec matchingWithConflictPairsDec := by
  refine ⟨fromGraph ∘ flipKG ∘ reduceClique,
    isPolyTime_reduceClique.comp (isPolyTime_flipKG.comp polyFromGraph), fun x => ?_⟩
  simp only [Function.comp_apply, satDec_eq_cliqueDec_reduceClique, cliqueDec_eq_indSetDec_flipKG]
  unfold reduceClique
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact fromGraph_correct (n := 0) (k := 1) (bs := []) rfl
  | some φ =>
    simp only [toClique, flipKG, decodeKG_encodeKG]
    exact fromGraph_correct (by simp [cliqueBits])

end MetaMathlibExt.Complexity.NPComplete.MatchingWithConflictPairs
