/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DominatingSetCircleGraphDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Data.List.Pairwise

/-!
# NP membership for DOMINATING SET on circle graphs

The certificate is a list of vertex positions in the input chord list. The verifier checks
well-formedness, the size bound, and whether every vertex is selected or crosses a selected
chord. Undecodable instances and certificates are rejected.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Bits := List Bool
private abbrev Chord := ℕ × ℕ

private def countFrames (x : Bits) : ℕ := (marks [false] x).length

private theorem polyCountFrames : PolyCount countFrames :=
  PolyCount.length (show IsPolyTime (marks [false]) from polyBlocks _ _ _)

private def indices (x : Bits) : Bits :=
  (List.range (countFrames x)).flatMap fun j => delimit (bitEncode j)

private def readChord (a : Bits) : Chord :=
  (decodeNat (firstFrame a), decodeNat (afterFrame a))

private def separated (ctx k : Bits) : Bool :=
  let C := firstFrame ctx
  let j := afterFrame ctx
  let a := readChord (frameAt j C)
  let b := readChord (frameAt k C)
  !decide (decodeNat j < decodeNat k) ||
    (!decide (a.1 = b.1) && (!decide (a.1 = b.2) &&
      (!decide (a.2 = b.1) && !decide (a.2 = b.2))))

private def distinctFrom (ctx j : Bits) : Bool :=
  allF separated (delimit (firstFrame ctx) ++ j) (afterFrame ctx)

private def crosses (a b : Chord) : Prop :=
  a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2

private instance instDecidableCrosses (a b : Chord) : Decidable (crosses a b) :=
  inferInstanceAs (Decidable (a.1 < b.1 ∧ b.1 < a.2 ∧ a.2 < b.2))

private def covers (ctx u : Bits) : Bool :=
  let C := firstFrame ctx
  let v := afterFrame ctx
  let a := readChord (frameAt u C)
  let b := readChord (frameAt v C)
  decide (decodeNat u = decodeNat v) || (decide (crosses a b) || decide (crosses b a))

private def dominated (ctx v : Bits) : Bool :=
  anyF covers (delimit (firstFrame ctx) ++ v) (afterFrame ctx)

private def checks (C K W : Bits) : Bool :=
  let I := indices C
  (decide (0 < decodeNat K) && (frameLt K C || frameCountEq K C)) &&
    (allF (fun _ a => decide ((readChord a).1 < (readChord a).2)) [] C &&
      allF distinctFrom (delimit C ++ I) I) &&
    (!decide (decodeNat K < decodeNat (bitEncode (countFrames W))) &&
      allF (fun c u => frameLt u c) C W && allF dominated (delimit C ++ W) I)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := DominatingSetCircleGraphInstance) q.1).isSome &&
    (bitDecode (α := List ℕ) q.2).isSome &&
    checks (firstFrame q.1) (afterFrame q.1) q.2

private theorem polyIndices : IsPolyTime indices := by
  have hj : PolyCount (fun s => (firstFrame s).length) := PolyCount.length polyFirstFrame
  exact Cslib.Complexity.PolynomialEncoding.polyFlatMapRange
    (f := fun _ j => delimit (bitEncode j)) polyCountFrames (hj.binary.comp polyDelimit)

private theorem polySeparated : IsPolyTime fun s => separated (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have j := f.comp r
  have a := polyFrameAt j (f.comp f)
  have b := polyFrameAt r (f.comp f)
  have l := a.comp f
  have h := a.comp r
  have l' := b.comp f
  have h' := b.comp r
  let neq {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :=
    polyNotB (polyNatEq hx hy)
  exact (polyNotB (polyNatLt j r)).combine Bool.or
    ((neq l l').combine Bool.and ((neq l h').combine Bool.and
      ((neq h l').combine Bool.and (neq h h'))))

private theorem polyCovers : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have v := f.comp r
  have a := polyFrameAt r (f.comp f)
  have b := polyFrameAt v (f.comp f)
  have cross {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => decide (crosses (readChord (x s)) (readChord (y s))) := by
    convert (polyNatLt (hx.comp f) (hy.comp f)).combine Bool.and
      ((polyNatLt (hy.comp f) (hx.comp r)).combine Bool.and (polyNatLt (hx.comp r) (hy.comp r)))
      using 2 with s
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    simp [crosses, readChord]
  exact (polyNatEq r v).combine Bool.or ((cross a b).combine Bool.or (cross b a))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp hu
  have w := r.comp hu
  have C := x.comp f
  have K := x.comp r
  have I := C.comp polyIndices
  have hd := polyAllF polySeparated (polyPack (f.comp f) r) (f.comp r)
  have hc := polyAnyF polyCovers (polyPack (f.comp f) r) (f.comp r)
  have step := (polyNatLt (polyConst []) K).combine Bool.and
    ((polyFrameLt K C).combine Bool.or (polyFrameCountEq K C))
  have orient := polyAllF (P := fun _ a => decide ((readChord a).1 < (readChord a).2))
    (polyNatLt (r.comp f) (r.comp r)) (polyConst []) C
  have disj := polyAllF (P := distinctFrom) hd (polyPack C I) I
  have budget := polyNotB (polyNatLt K (w.comp polyCountFrames.binary))
  have bounds := polyAllF (P := fun c u => frameLt u c) (polyFrameLt r f) C w
  have dom := polyAllF (P := dominated) hc (polyPack C w) I
  have pn := polyDecodable_nat
  have dec := polyDecodable_prod (polyDecodable_list (polyDecodable_prod pn pn)) pn
  refine polyFromRaw (((dec _ x).combine Bool.and (polyDecodable_list pn _ w)).combine Bool.and
    ((step.combine Bool.and (orient.combine Bool.and disj)).combine Bool.and
      ((budget.combine Bool.and bounds).combine Bool.and dom))) fun ⟨a, b⟩ => ?_
  have he : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, checks]
  rfl

private theorem framePayloads {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (hx : bitDecode x = some l) : ∃ ps, undelimitBlocks x = some ps ∧ ps.length = l.length := by
  change (undelimitBlocks x).bind (List.mapM (bitDecode (α := α))) = some l at hx
  obtain ⟨ps, hs, hp⟩ := Option.bind_eq_some_iff.mp hx
  exact ⟨ps, hs, (length_eq_of_mapM_eq_some _ hp).symm⟩

private theorem countFrames_decode {α : Type} [BitstringEncoding α] {x : Bits} {l : List α}
    (h : bitDecode x = some l) : countFrames x = l.length := by
  obtain ⟨ps, hs, hl⟩ := framePayloads h
  rw [countFrames, blocks_decode_sound hs, marks_frames, List.flatten_replicate_singleton,
    List.length_replicate, hl]

private theorem indices_decode {x : Bits} {C : List Chord} (h : bitDecode x = some C) :
    bitDecode (indices x) = some (List.range C.length) := by
  rw [indices, countFrames_decode h, ← Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
    bitDecode_bitEncode]

private theorem checkAll {α : Type} [BitstringEncoding α] {xs ctx : Bits} {l : List α}
    {f : Bits → Bits → Bool} {P : α → Prop} (hx : bitDecode xs = some l)
    (hs : ∀ b a, bitDecode b = some a → (f ctx b = true ↔ P a)) :
    allF f ctx xs = true ↔ ∀ a ∈ l, P a := by
  classical
  rw [allF_decode (Q := fun a => decide (P a)) hx (fun b a hb => by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hs b a hb])]
  simp [List.all_eq_true]

private theorem readChord_eq {a : Bits} {p : Chord} (h : bitDecode a = some p) :
    readChord a = p := by
  obtain ⟨hl, hr⟩ := decode_pair_fields (show bitDecode a = some (p.1, p.2) from h)
  exact Prod.ext (Option.some.inj hl) (Option.some.inj hr)

private theorem readChord_at {x : Bits} {C : List Chord} (hx : bitDecode x = some C) (j : Bits) :
    readChord (frameAt j x) = C.getD (decodeNat j) (0, 0) := by
  by_cases hj : decodeNat j < C.length
  · rw [List.getD_eq_getElem _ _ hj]
    exact readChord_eq (frameAt_decode hx hj)
  · obtain ⟨ps, hs, hl⟩ := framePayloads hx
    simp only [frameAt, hs]
    rw [List.getD_eq_default ps [] (by omega), List.getD_eq_default C (0, 0) (by omega)]
    rfl

private def endpoints (c : Chord) : List ℕ := [c.1, c.2]

private theorem separated_iff {x : Bits} {C : List Chord} (hx : bitDecode x = some C)
    (j k : Bits) : separated (delimit x ++ j) k = true ↔
      (decodeNat j < decodeNat k →
        (endpoints (C.getD (decodeNat j) (0, 0))).Disjoint
          (endpoints (C.getD (decodeNat k) (0, 0)))) := by
  simp only [separated, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, readChord_at hx]
  rw [or_iff_not_imp_left, not_not]
  simp [endpoints, List.disjoint_left, forall_eq_or_imp, and_assoc]

private theorem distinct_iff {x : Bits} {C : List Chord} (hx : bitDecode x = some C) :
    allF distinctFrom (delimit x ++ indices x) (indices x) = true ↔
      C.Pairwise (fun a b => (endpoints a).Disjoint (endpoints b)) := by
  have h := indices_decode hx
  rw [checkAll h (P := fun j => ∀ k ∈ List.range C.length, j < k →
    (endpoints (C.getD j (0, 0))).Disjoint (endpoints (C.getD k (0, 0))))]
  · rw [List.pairwise_iff_getElem]
    simp only [List.mem_range]
    constructor
    · intro hp i j hi hj hlt
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using hp i hi j hj hlt
    · intro hp i hi j hj hlt
      simpa only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] using hp i j hi hj hlt
  · intro b j hb
    simp only [distinctFrom, firstFrame_delimit, afterFrame_delimit]
    exact checkAll h fun c k hc => by
      simpa only [Option.some.inj hb, Option.some.inj hc] using separated_iff hx b c

private theorem covers_iff {x : Bits} {C : List Chord} (hx : bitDecode x = some C) (u v : Bits) :
    covers (delimit x ++ v) u = true ↔ decodeNat u = decodeNat v ∨
      crosses (C.getD (decodeNat u) (0, 0)) (C.getD (decodeNat v) (0, 0)) ∨
      crosses (C.getD (decodeNat v) (0, 0)) (C.getD (decodeNat u) (0, 0)) := by
  simp only [covers, firstFrame_delimit, afterFrame_delimit, readChord_at hx, Bool.or_eq_true,
    decide_eq_true_eq]

private def selected (C : List Chord) (D : List ℕ) : Finset (Fin C.length) :=
  Finset.univ.filter fun v => v.val ∈ D

private theorem selected_card (C : List Chord) (D : List ℕ) : (selected C D).card ≤ D.length := by
  have sub : (selected C D).image Fin.val ⊆ D.toFinset := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    simpa [selected] using hv
  rw [← Finset.card_image_of_injective (selected C D) Fin.val_injective]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

private theorem domination_iff {x w : Bits} {C : List Chord} {D : List ℕ}
    (hx : bitDecode x = some C) (hw : bitDecode w = some D) (hb : ∀ u ∈ D, u < C.length) :
    allF dominated (delimit x ++ w) (indices x) = true ↔
      (circleGraph C).IsDominating ↑(selected C D) := by
  have step (v : Bits) : dominated (delimit x ++ w) v = true ↔ ∃ u ∈ D,
      u = decodeNat v ∨ crosses (C.getD u (0, 0)) (C.getD (decodeNat v) (0, 0)) ∨
        crosses (C.getD (decodeNat v) (0, 0)) (C.getD u (0, 0)) := by
    classical
    simp only [dominated, firstFrame_delimit, afterFrame_delimit]
    rw [anyF_decode (Q := fun u => decide (u = decodeNat v ∨
      crosses (C.getD u (0, 0)) (C.getD (decodeNat v) (0, 0)) ∨
        crosses (C.getD (decodeNat v) (0, 0)) (C.getD u (0, 0)))) hw (fun b u h => by
        rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Option.some.inj h, covers_iff hx])]
    simp [List.any_eq_true]
  rw [checkAll (indices_decode hx) (fun b v h => by simpa only [Option.some.inj h] using step b)]
  simp only [List.mem_range, SimpleGraph.IsDominating, selected, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have adj (u v : Fin C.length) : (circleGraph C).Adj u v ↔
      u ≠ v ∧ (crosses C[u] C[v] ∨ crosses C[v] C[u]) := Iff.rfl
  constructor
  · intro h v
    obtain ⟨u, hu, eq | hc⟩ := h v v.isLt
    · exact Or.inl (eq ▸ hu)
    · let i : Fin C.length := ⟨u, hb u hu⟩
      by_cases he : i = v
      · exact Or.inl (he ▸ hu)
      · refine Or.inr ⟨i, hu, (adj i v).mpr ⟨he, ?_⟩⟩
        simpa only [List.getD_eq_getElem _ _ (hb u hu), List.getD_eq_getElem _ _ v.isLt,
          Fin.getElem_fin, i] using hc
  · intro h v hv
    rcases h ⟨v, hv⟩ with hm | ⟨u, hu, ha⟩
    · exact ⟨v, hm, Or.inl rfl⟩
    · refine ⟨u, hu, Or.inr ?_⟩
      simpa only [List.getD_eq_getElem _ _ u.isLt, List.getD_eq_getElem _ _ hv, Fin.getElem_fin]
        using ((adj u ⟨v, hv⟩).mp ha).2

private theorem verify_iff {x w : Bits} {C : List Chord} {K : ℕ} {D : List ℕ}
    (hx : bitDecode x = some (C, K)) (hw : bitDecode w = some D) :
    verify (x, w) = true ↔ WellFormed (C, K) ∧ D.length ≤ K ∧
      (∀ u ∈ D, u < C.length) ∧ (circleGraph C).IsDominating ↑(selected C D) := by
  obtain ⟨hC, hK⟩ := decode_pair_fields hx
  have horient : allF (fun _ a => decide ((readChord a).1 < (readChord a).2))
      [] (firstFrame x) = true ↔ ∀ c ∈ C, c.1 < c.2 :=
    checkAll hC fun _ _ h => by simp [readChord_eq h]
  have hb : allF (fun c u => frameLt u c) (firstFrame x) w = true ↔ ∀ u ∈ D, u < C.length :=
    checkAll hw fun b u h => by simp [frameLt_decode hC, Option.some.inj h]
  have hnd : (C.flatMap endpoints).Nodup ↔
      (∀ c ∈ C, (endpoints c).Nodup) ∧
        C.Pairwise (fun a b => (endpoints a).Disjoint (endpoints b)) :=
    List.nodup_flatMap
  simp only [verify, checks, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true,
    horient, distinct_iff hC, frameLt_decode hC, frameCountEq_decode hC, Option.some.inj hK,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    BinaryNatEncoding.bitEncode_nat, decode_encodeNat, countFrames_decode hw, hb]
  constructor
  · rintro ⟨⟨⟨hp, hk⟩, ho, hd⟩, ⟨hl, hbound⟩, hdom⟩
    refine ⟨⟨ho, hnd.mpr ⟨fun c hc => ?_, hd⟩, hp, ?_⟩, hl, hbound,
      (domination_iff hC hw hbound).mp hdom⟩
    · simpa [endpoints] using (ho c hc).ne
    · exact hk.elim Nat.le_of_lt fun eq => eq.ge
  · rintro ⟨⟨ho, hd, hp, hk⟩, hl, hbound, hdom⟩
    exact ⟨⟨⟨hp, (Nat.lt_or_eq_of_le hk).imp_right Eq.symm⟩, ho, (hnd.mp hd).2⟩,
      ⟨hl, hbound⟩, (domination_iff hC hw hbound).mpr hdom⟩

/-- **DOMINATING SET on circle graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem dominatingSetCircleGraph_mem_NP :
    dominatingSetCircleGraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (2 * Polynomial.X + 1), verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DominatingSetCircleGraphInstance) x with
  | none => simp [dominatingSetCircleGraphDec, hx, verify]
  | some i =>
    obtain ⟨C, K⟩ := i
    simp only [dominatingSetCircleGraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hW, S, hK, hS⟩
      let D := S.toList.map Fin.val
      have hD : ∀ u ∈ D, u < C.length := by
        intro u hu
        obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
        exact v.isLt
      have hsel : selected C D = S := by
        ext v
        simp [selected, D, Fin.val_injective.eq_iff]
      have hlen : D.length = S.card := by simp [D]
      have hn : C.length ≤ x.length := decoded_fst_list_length_le hx
      have hsize : S.card ≤ C.length := by simpa using S.card_le_univ
      have hs := bounded_nat_list_encode_length_le D C.length (hlen.trans_le hsize) hD
      refine ⟨bitEncode D, ?_, (verify_iff hx (bitDecode_bitEncode D)).mpr
        ⟨hW, hlen ▸ hK, hD, hsel ▸ hS⟩⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact hs.trans (Nat.mul_le_mul hn (by omega))
    · rintro ⟨w, -, hw⟩
      cases h : bitDecode (α := List ℕ) w with
      | none => simp [verify, h] at hw
      | some D =>
        obtain ⟨hW, hK, -, hdom⟩ := (verify_iff hx h).mp hw
        exact ⟨hW, selected C D, (selected_card C D).trans hK, hdom⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetCircleGraph
