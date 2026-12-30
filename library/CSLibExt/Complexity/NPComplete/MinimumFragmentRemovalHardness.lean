/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumFragmentRemovalDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Data.Fin.Embedding

/-!
# SAT reduces to MINIMUM FRAGMENT REMOVAL via VERTEX COVER
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval

open MinimumErrorCorrection (MinimumErrorCorrectionInstance)
open BitstringEncoding ComplexityTheory Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

private def side (n i : ℕ) : Fin 2 := if i < n then 0 else 1

private def cell (i : ℕ) (e : ℕ × ℕ) : ℕ :=
  if i = e.1 then 0 else if i = e.2 then 1 else 2

private def row (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :=
  (side n i).val :: es.map (cell i)

private def matrix (n k m : ℕ) (es : List (ℕ × ℕ)) : MinimumErrorCorrectionInstance :=
  (es.length + 1, (List.range m).map (row n es), k)

private theorem matrix_wellFormed (n k m : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (matrix n k m es) := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨by simp [matrix, row], ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact (side n i).isLt.le
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  unfold cell
  split_ifs <;> decide

private theorem conflict_iff {n : ℕ} {bits : List Bool} (i j : ℕ) :
    let es := edgesOfBits n bits
    (∃ t : Fin (es.length + 1), ConflictAt (row n es i) (row n es j) t) ↔
      side n i ≠ side n j ∨ (i, j) ∈ es ∨ (j, i) ∈ es := by
  intro es
  have first : ConflictAt (row n es i) (row n es j) 0 ↔ side n i ≠ side n j := by
    unfold ConflictAt row side
    split_ifs <;> simp [List.getD]
  have next (p : ℕ) (hp : p < es.length) :
      ConflictAt (row n es i) (row n es j) (p + 1) ↔ (i, j) = es[p] ∨ (j, i) = es[p] := by
    have hlt : es[p].1 < es[p].2 := (edge_increasing (List.getElem_mem hp)).1
    have readCell (a : ℕ) : (row n es a).getD (p + 1) 2 = cell a es[p] := by
      rw [List.getD_eq_getElem _ _ (by simp [row, hp])]
      simp [row]
    rw [ConflictAt, readCell, readCell, Prod.ext_iff, Prod.ext_iff]
    generalize es[p] = e at hlt ⊢
    grind [cell]
  constructor
  · rintro ⟨⟨_ | p, ht⟩, h⟩
    · exact .inl (first.mp h)
    · have hp := Nat.lt_of_succ_lt_succ ht
      rcases (next p hp).mp h with he | he
      · exact .inr (.inl (List.mem_iff_getElem.mpr ⟨p, hp, he.symm⟩))
      · exact .inr (.inr (List.mem_iff_getElem.mpr ⟨p, hp, he.symm⟩))
  · rintro (h | h | h)
    · exact ⟨⟨0, by omega⟩, first.mpr h⟩
    · obtain ⟨p, hp, he⟩ := List.getElem_of_mem h
      exact ⟨⟨p + 1, Nat.succ_lt_succ hp⟩, (next p hp).mpr (.inl he.symm)⟩
    · obtain ⟨p, hp, he⟩ := List.getElem_of_mem h
      exact ⟨⟨p + 1, Nat.succ_lt_succ hp⟩, (next p hp).mpr (.inr he.symm)⟩

private theorem adj_iff {n k m : ℕ} {bits : List Bool}
    (a b : Fin (matrix n k m (edgesOfBits n bits)).2.1.length) :
    (fragmentConflictGraph (matrix n k m (edgesOfBits n bits))).Adj a b ↔
      side n a.val ≠ side n b.val ∨ (a.val, b.val) ∈ edgesOfBits n bits ∨
        (b.val, a.val) ∈ edgesOfBits n bits := by
  have getRow (u : Fin (matrix n k m (edgesOfBits n bits)).2.1.length) :
      (matrix n k m (edgesOfBits n bits)).2.1.get u = row n (edgesOfBits n bits) u.val := by
    cases u
    simp [matrix]
  rw [fragmentConflictGraph, SimpleGraph.fromRel_adj]
  simp only [getRow]
  simp only [matrix, conflict_iff]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.imp Ne.symm Or.symm
  · intro h
    refine ⟨?_, .inl h⟩
    rintro rfl
    rcases h with h | h | h
    · exact h rfl
    · exact (edge_increasing h).1.false
    · exact (edge_increasing h).1.false

private theorem cover_iff {n k m : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) (hm : n + k < m) :
    (∃ s : Finset (Fin n), s.card = k ∧ (toGraph n bits).IsVertexCover (s : Set (Fin n))) ↔
      MinimumFragmentRemovalFeasible (matrix n k m (edgesOfBits n bits)) := by
  let M := matrix n k m (edgesOfBits n bits)
  have hlen : M.2.1.length = m := by simp [M, matrix]
  let orig : Fin n ↪ Fin M.2.1.length := Fin.castLEEmb (by omega)
  constructor
  · rintro ⟨s, hs, hc⟩
    refine ⟨s.map orig, (Finset.card_map _).le.trans hs.le,
      ⟨SimpleGraph.Coloring.mk (fun u => side n u.val.val) ?_⟩⟩
    intro u v huv
    have covered (a b : ↥((↑(s.map orig) : Set (Fin M.2.1.length))ᶜ))
        (he : (a.val.val, b.val.val) ∈ edgesOfBits n bits) : False := by
      obtain ⟨hab, hb'⟩ := edge_increasing he
      let i : Fin n := ⟨_, hab.trans hb'⟩
      let j : Fin n := ⟨_, hb'⟩
      have hij : (toGraph n bits).Adj i j :=
        ⟨fun h => hab.ne (congrArg (@Fin.val n) h), (mem_edges hb hab hb').mp he⟩
      rcases hc hij with hi | hj
      · exact a.property (Finset.mem_map.mpr ⟨i, hi, Fin.ext rfl⟩)
      · exact b.property (Finset.mem_map.mpr ⟨j, hj, Fin.ext rfl⟩)
    rcases (adj_iff (n := n) (k := k) (m := m) (bits := bits) u.val v.val).mp huv with h | h | h
    · exact h
    · exact (covered u v h).elim
    · exact (covered v u h).elim
  · rintro ⟨R, hR, ⟨c⟩⟩
    change R.card ≤ k at hR
    let removed := Finset.univ.filter fun i => orig i ∈ R
    have bound : removed.card ≤ k := by
      apply le_trans _ hR
      exact Finset.card_le_card_of_injOn orig (fun _ h => (Finset.mem_filter.mp h).2)
        orig.injective.injOn
    obtain ⟨s, hsub, hs⟩ := Finset.exists_superset_card_eq bound (by simpa using hk)
    have hsmall :
        (R ∪ Finset.univ.map orig).card < (Finset.univ : Finset (Fin M.2.1.length)).card := by
      apply lt_of_le_of_lt (Finset.card_union_le _ _)
      simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    rw [Finset.mem_union, not_or] at hw
    have hw' : n ≤ w.val := by
      by_contra! h
      exact hw.2 (Finset.mem_map.mpr ⟨⟨w.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    let kept := (↑R : Set (Fin M.2.1.length))ᶜ
    let z : kept := ⟨w, hw.1⟩
    have diff (i : Fin n) (hi : i ∉ s) : orig i ∈ kept :=
      fun h => hi (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    have cross (i : Fin n) (hi : i ∉ s) : c ⟨orig i, diff i hi⟩ ≠ c z := by
      apply c.valid
      apply (adj_iff (n := n) (k := k) (m := m) (bits := bits) (orig i) w).mpr
      left
      change side n i.val ≠ side n w.val
      simp [side, i.isLt, not_lt.mpr hw']
    refine ⟨s, hs, ?_⟩
    intro i j hij
    by_contra! h
    obtain ⟨hi, hj⟩ := h
    have hne : c ⟨orig i, diff i hi⟩ ≠ c ⟨orig j, diff j hj⟩ := by
      apply c.valid
      apply (adj_iff (n := n) (k := k) (m := m) (bits := bits) (orig i) (orig j)).mpr
      right
      rcases lt_or_gt_of_ne hij.1 with h | h
      · exact .inl ((mem_edges hb h j.isLt).mpr hij.2)
      · exact .inr ((mem_edges hb h i.isLt).mpr ((adjBits_comm _ _ _ _).trans hij.2))
    have := cross i hi
    have := cross j hj
    omega

open Computability (encodeNat decodeNat decode_encodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks frameMarks_frames marksStep)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyDecode polyEncode)

private abbrev Bits := List Bool

/-- Binary indices are computable in polynomial time from their unary representations.
The index and edge-frame calculations here adapt `polyCount`, `writeIncidence_eq` and
`countEdges` in `ConnectedDominatingSetHardness.lean`. -/
private theorem polyIndex : IsPolyTime (fun x : Bits => encodeNat x.length) := by
  have read (p : Bits) : firstFrame (delimit p) = p := by
    simpa using firstFrame_delimit p []
  simpa only [Function.comp_def, read] using
    CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame

-- The context holds a binary row number followed by the encoded edge list.
private def emitCell (p ctx : Bits) : Bits :=
  let e := frameAt (encodeNat p.length) (afterFrame ctx)
  let i := decodeNat (firstFrame ctx)
  if decide (i = decodeNat (firstFrame e)) then delimit (encodeNat 0)
  else if decide (i = decodeNat (afterFrame e)) then delimit (encodeNat 1)
  else delimit (encodeNat 2)

private theorem polyEmitCell : IsPolyTime fun s => emitCell (firstFrame s) (afterFrame s) := by
  have hi := polyAfterFrame.comp polyFirstFrame
  have he := polyFrameAt (polyFirstFrame.comp polyIndex) (polyAfterFrame.comp polyAfterFrame)
  exact polyIte (polyNatEq hi (he.comp polyFirstFrame)) (polyConst _)
    (polyIte (polyNatEq hi (he.comp polyAfterFrame)) (polyConst _) (polyConst _))

private theorem emitCell_eq (i : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) (hp : p < es.length) :
    emitCell (List.replicate p false) (delimit (encodeNat i) ++ bitEncode es) =
      delimit (bitEncode (cell i es[p])) := by
  have getEdge : frameAt (encodeNat p) (bitEncode es) =
      delimit (encodeNat es[p].1) ++ encodeNat es[p].2 := by
    change frameAt _ ((es.map bitEncode).map delimit).flatten = bitEncode es[p]
    simp only [frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]
    rw [List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map]
  simp only [emitCell, List.length_replicate, afterFrame_delimit, firstFrame_delimit, getEdge,
    decode_encodeNat, decide_eq_true_eq, cell]
  split_ifs <;> rfl

-- The row context holds the binary vertex count followed by the same edge list.
private def emitRow (u ctx : Bits) : Bits :=
  let i := encodeNat u.length
  let es := afterFrame ctx
  let tag := if decide (decodeNat i < decodeNat (firstFrame ctx)) then encodeNat 0 else encodeNat 1
  delimit (delimit tag ++ (List.range (frameMarks es).length).flatMap fun p =>
    emitCell (List.replicate p false) (delimit i ++ es))

private theorem polyMarks : IsPolyTime frameMarks := polyScan marksStep _ false

private theorem polyEmitRow : IsPolyTime fun s => emitRow (firstFrame s) (afterFrame s) := by
  have hi := polyFirstFrame.comp polyIndex
  have he := polyAfterFrame.comp polyAfterFrame
  have ht := polyIte (polyNatLt hi (polyAfterFrame.comp polyFirstFrame))
    (polyConst (encodeNat 0)) (polyConst (encodeNat 1))
  exact (polyPack ht (polyTabulate (he.comp polyMarks) (polyPack hi he)
    (f := emitCell) polyEmitCell)).comp polyDelimit

private theorem marks_length (es : List (ℕ × ℕ)) :
    (frameMarks (bitEncode es)).length = es.length := by
  change (frameMarks ((es.map bitEncode).map delimit).flatten).length = _
  rw [frameMarks_frames, List.length_replicate, List.length_map]

private theorem emitRow_eq (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) :
    emitRow (List.replicate i false) (delimit (encodeNat n) ++ bitEncode es) =
      delimit (bitEncode (row n es i)) := by
  have cells : ((List.range es.length).flatMap fun p =>
      emitCell (List.replicate p false) (delimit (encodeNat i) ++ bitEncode es)) =
      bitEncode (es.map (cell i)) := by
    rw [bitEncode_eq_flatMap (List.map _ _), List.flatMap_map, List.flatMap_def,
      List.flatMap_def]
    congr 1
    apply List.ext_getElem (by simp)
    intro p _ hp
    rw [List.getElem_map, List.getElem_range, List.getElem_map]
    exact emitCell_eq i es p (by simpa using hp)
  simp only [emitRow, List.length_replicate, firstFrame_delimit, afterFrame_delimit,
    marks_length, decode_encodeNat, decide_eq_true_eq, cells, row, bitEncode_cons, side]
  split <;> rfl

private def reduce (x : Bits) : Bits :=
  let y := cliqueToDensest x
  let n := firstFrame y
  let es := firstFrame (afterFrame y)
  let k := firstFrame (afterFrame (afterFrame y))
  if y.isEmpty then [] else if decide (decodeNat n < decodeNat k) then [] else
    let rows := (List.range x.length).flatMap fun i =>
      emitRow (List.replicate i false) (delimit n ++ es)
    delimit (encodeNat (frameMarks es ++ [true]).length) ++ (delimit rows ++ k)

private theorem polyReduce : IsPolyTime reduce := by
  have hx : IsPolyTime (fun x : Bits => x) := polyDecode polyEncode
  have hy := isPolyTime_cliqueToDensest
  have hn := hy.comp polyFirstFrame
  have he := (hy.comp polyAfterFrame).comp polyFirstFrame
  have hk := ((hy.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have hr := polyTabulate hx (polyPack hn he) (f := emitRow) polyEmitRow
  have hw := (polyAppend (he.comp polyMarks) (polyConst [true])).comp polyIndex
  exact polyIte (hy.comp polyIsEmpty) (polyConst [])
    (polyIte (polyNatLt hn hk) (polyConst []) (polyPack hw (polyPack hr hk)))

private theorem reduce_encode {n : ℕ} {bits : Bits} (hb : bits.length = (pairs n).length)
    (k : ℕ) : reduce (encodeKG k n bits) = if n < k then [] else
      bitEncode (matrix n k (encodeKG k n bits).length (edgesOfBits n bits)) := by
  let es := edgesOfBits n bits
  have hy : cliqueToDensest (encodeKG k n bits) = delimit (encodeNat n) ++
      (delimit (bitEncode es) ++ (delimit (encodeNat k) ++ encodeNat (k.choose 2))) := by
    simp only [cliqueToDensest, decodeKG_encodeKG, hb, ↓reduceIte]
    rfl
  have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
    rw [hy]
    cases encodeNat n <;> rfl
  simp only [reduce, hne, Bool.false_eq_true, ↓reduceIte]
  rw [hy]
  simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, decide_eq_true_eq,
    List.length_append, marks_length, List.length_cons, List.length_nil, emitRow_eq]
  split
  · rfl
  · change _ = delimit (encodeNat (es.length + 1)) ++
      (delimit (bitEncode ((List.range (encodeKG k n bits).length).map (row n es))) ++ encodeNat k)
    rw [bitEncode_eq_flatMap (List.map _ _), List.flatMap_map]

/-- The map preserves the vertex-cover decision. The split on decoding and length is adapted
from `ConnectedDominatingSetHardness.lean` (`reduceVC_correct`). -/
private theorem reduce_correct (x : Bits) :
    vertexCoverDec x = minimumFragmentRemovalDec (reduce x) := by
  have reject (hy : cliqueToDensest x = []) : minimumFragmentRemovalDec (reduce x) = false := by
    rw [show reduce x = [] by simp [reduce, hy]]
    rfl
  cases hd : decodeKG x with
  | none =>
    rw [reject (by simp [cliqueToDensest, hd])]
    exact kgDec_of_decodeKG_eq_none hd
  | some v =>
    obtain ⟨k, n, bits⟩ := v
    rw [decodeKG_eq_some_iff] at hd
    subst x
    rw [Bool.eq_iff_iff, vertexCoverDec, kgDec_encodeKG_eq_true]
    by_cases hb : bits.length = (pairs n).length
    · rw [and_iff_right hb, reduce_encode hb]
      split
      next hk =>
        refine iff_of_false ?_ (by exact Bool.false_ne_true)
        rintro ⟨s, rfl, _⟩
        exact hk.not_ge (by simpa using Finset.card_le_univ s)
      next hk =>
        have hm : n + k < (encodeKG k n bits).length := by simp [encodeKG]; omega
        rw [minimumFragmentRemovalDec, bitDecode_bitEncode]
        simp only [decide_eq_true_eq, matrix_wellFormed, true_and]
        exact cover_iff hb (not_lt.mp hk) hm
    · rw [reject (by simp [cliqueToDensest, hb])]
      simp [hb]

/-- **SAT reduces to MINIMUM FRAGMENT REMOVAL.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Lancia, Bafna, Istrail, Lippert, and Schwartz (2001),
Theorem 5. -/
public theorem satDec_polyManyOneRed_minimumFragmentRemoval :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumFragmentRemovalDec := by
  apply (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
  exact ⟨reduce, polyReduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.MinimumFragmentRemoval
