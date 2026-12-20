/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.GraphColoringBoxicityTwoDefs
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop

/-!
# GRAPH K-COLORABILITY on graphs of boxicity at most two belongs to NP

Both `n` and `K` are binary. Alongside the sparse coloring certificate, give a table of
rectangles keyed by vertex, covering only the edge endpoints. Its two pairs are the lower
and upper corners. We check the intersection pattern on all pairs of rows, including a row
against itself to require nonempty rectangles. No uniqueness check is needed: choosing one
row per key preserves all the tests. Unlisted vertices get separate points beyond the table.

The table uses the row format and length bound of interval graph completion on line graphs.
Ranking both ends of each axis together preserves ties, including contact at a corner.
We scan for edges with `MinimumEquivalentDigraph.stepOkRaw` in both directions: this test
includes equality of the keys, as required for the diagonal checks.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo

open BitstringEncoding Computability ComplexityTheory
open GraphColoring (GraphColoringInstance)
open GraphColoring.Verification (gcCheck ok isPolyTime_gcCheck)
open IntervalGraphCompletionLineGraphs (Pair Row listed ranks short)
open MinimumEquivalentDigraph (stepOkRaw stepOkRaw_eq stepOk DAdj polyPairEqRaw)
open ClosureCertificatesRaw (fstEqRaw polyFstEqRaw)
open Complexity.KeyTheorems.PHCollapse (Bits polyFromRaw polyConst)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open ComplexityTheory.IsPolyTime (combine)

private abbrev Cert := List Pair × List Row

private def Model (E : List Pair) (L : List Row) : Prop :=
  (∀ e ∈ E, (∃ x ∈ L, e.1 = x.1) ∧ ∃ y ∈ L, e.2 = y.1) ∧
  ∀ x ∈ L, ∀ y ∈ L, (x.1 = y.1 ∨ listed E x.1 y.1 ↔ x.2.1 ≤ y.2.2 ∧ y.2.1 ≤ x.2.2)

/-! ### From a table to a rectangle representation -/

private theorem meet {a b c d : ℝ × ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff,
    and_iff_right hab, and_iff_left hcd]

private theorem realize {E : List Pair} {L : List Row} (n : ℕ) (h : Model E L) :
    BoxicityTwo.BoxicityTwoFeasible (n, E) := by
  classical
  let has (v : Fin n) := ∃ x ∈ L, v.val = x.1
  let bound := L.toFinset.sup (fun x => x.2.2.1)
  let point (v : Fin n) : Pair := (bound + 1 + v.val, 0)
  let box (v : Fin n) := if hv : has v then hv.choose.2 else (point v, point v)
  have mem (v : Fin n) (hv : has v) : (v.val, box v) ∈ L := by
    have hx : (v.val, box v) = hv.choose := Prod.ext hv.choose_spec.2 (by simp [box, hv])
    rw [hx]
    exact hv.choose_spec.1
  have valid (v : Fin n) : (box v).1 ≤ (box v).2 := by
    by_cases hv : has v
    · exact ((h.2 _ (mem v hv) _ (mem v hv)).mp (.inl rfl)).1
    · simp [box, hv]
  have absent (u v : Fin n) (hu : ¬has u) : ¬listed E u v := by
    rintro (he | he)
    · exact hu (h.1 _ he).1
    · exact hu (h.1 _ he).2
  have apart (u v : Fin n) (huv : u ≠ v) (hu : ¬has u)
      (a : (box u).1 ≤ (box v).2) (b : (box v).1 ≤ (box u).2) : False := by
    have ha := a.1
    have hb := b.1
    by_cases hv : has v
    · have hs : (box v).2.1 ≤ bound := Finset.le_sup (f := fun x : Row => x.2.2.1)
        (List.mem_toFinset.mpr (mem v hv))
      simp only [box, dite_eq_right hu, point] at ha
      change bound + 1 + u.val ≤ (box v).2.1 at ha
      omega
    · simp only [box, dite_eq_right hu, dite_eq_right hv, point] at ha hb
      exact huv (Fin.ext (by omega))
  have pattern (u v : Fin n) (huv : u ≠ v) :
      listed E u v ↔ (box u).1 ≤ (box v).2 ∧ (box v).1 ≤ (box u).2 := by
    by_cases hu : has u
    · by_cases hv : has v
      · exact (or_iff_right (Fin.val_ne_of_ne huv)).symm.trans (h.2 _ (mem u hu) _ (mem v hv))
      · exact iff_of_false (fun e => absent v u hv e.symm) (fun p => apart v u huv.symm hv p.2 p.1)
    · exact iff_of_false (absent u v hu) (fun p => apart u v huv hu p.1 p.2)
  let cast (p : Pair) : ℝ × ℝ := (p.1, p.2)
  have le (a b : Pair) : cast a ≤ cast b ↔ a ≤ b :=
    and_congr Nat.cast_le Nat.cast_le
  have hv (v : Fin n) := (le _ _).mpr (valid v)
  refine ⟨fun v => cast (box v).1, fun v => cast (box v).2, hv, fun u v huv => ?_⟩
  rw [meet (hv u) (hv v), le, le, ← pattern u v huv]
  exact (SimpleGraph.fromRel_adj _ u v).trans (and_iff_right huv)

/-! ### From real rectangles to a short certificate -/

private theorem compress {n : ℕ} {E : List Pair} (h : BoxicityTwo.BoxicityTwoFeasible (n, E)) :
    ∃ lo hi : Fin n → Pair, (∀ v, (lo v).1 < 2 * n ∧ (lo v).2 < 2 * n ∧
      (hi v).1 < 2 * n ∧ (hi v).2 < 2 * n) ∧
      ∀ u v : Fin n, (u.val = v.val ∨ listed E u v ↔ lo u ≤ hi v ∧ lo v ≤ hi u) := by
  obtain ⟨a, b, hab, hadj⟩ := h
  obtain ⟨r, hr, hr'⟩ := ranks (fun v => (a v).1) (fun v => (b v).1)
  obtain ⟨s, hs, hs'⟩ := ranks (fun v => (a v).2) (fun v => (b v).2)
  let f (p : ℝ × ℝ) := (r p.1, s p.2)
  have le (u v : Fin n) : f (a u) ≤ f (b v) ↔ a u ≤ b v :=
    and_congr (hr' u v _ (by simp) _ (by simp)) (hs' u v _ (by simp) _ (by simp))
  refine ⟨f ∘ a, f ∘ b, fun v => ⟨(hr v).1, (hs v).1, (hr v).2, (hs v).2⟩, fun u v => ?_⟩
  simp only [Function.comp_apply, le]
  by_cases huv : u = v
  · subst v; simp [hab u]
  · rw [or_iff_right (Fin.val_ne_of_ne huv), ← meet (hab u) (hab v), ← hadj u v huv]
    exact (and_iff_right huv).symm

private theorem certificate {x : Bits} {n K : ℕ} {E : List Pair}
    (hx : bitDecode x = some (n, E, K)) (hw : WellFormed (n, E, K))
    (hf : GraphColoring.GraphColoringFeasible (n, E, K)) :
    ∃ (C : List Pair) (L : List Row), ok n K E C = true ∧ Model E L ∧
      (bitEncode (C, L)).length ≤ 512 * (x.length + 1) ^ 3 := by
  obtain ⟨C, hc, hlen, hcol⟩ := GraphColoring.Verification.complete hw.1 hf
  obtain ⟨lo, hi, hb, hp⟩ := compress hw.2.2
  let row (v : Fin n) : Row := (v.val, lo v, hi v)
  -- Keep repeated endpoints. This needs no deduplication and gives exactly two rows per edge.
  let ends (e : {p // p ∈ E}) : List (Fin n) :=
    [⟨e.val.1, (hw.1.2 _ e.property).1⟩, ⟨e.val.2, (hw.1.2 _ e.property).2.1⟩]
  let L := (E.attach.flatMap ends).map row
  refine ⟨C, L, hc, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    have key (v : Fin n) (hv : v ∈ ends ⟨e, he⟩) : row v ∈ L :=
      List.mem_map_of_mem (List.mem_flatMap.mpr ⟨⟨e, he⟩, List.mem_attach .., hv⟩)
    obtain ⟨hu, hv, -⟩ := hw.1.2 e he
    exact ⟨⟨_, key ⟨e.1, hu⟩ (by simp [ends]), rfl⟩,
      ⟨_, key ⟨e.2, hv⟩ (by simp [ends]), rfl⟩⟩
  · simp only [L, List.forall_mem_map]
    exact fun u _ v _ => hp u v
  · -- The shared size bound permits an additional list of edges; ours omits it.
    have hL : L.length ≤ 2 * E.length := by simp [L, List.length_flatMap, ends, Nat.mul_comm]
    have hsize := short hx hlen hcol (F := []) (by simp) (by simp) hL (by
      simp only [L, List.forall_mem_map]
      exact fun v _ => ⟨v.isLt, hb v⟩)
    refine le_trans ?_ hsize
    change (delimit (bitEncode C) ++ bitEncode L).length ≤
      (delimit (bitEncode C) ++ (delimit [] ++ bitEncode L)).length
    simp [length_delimit]

/-! ### Bit-string verifier -/

private def covers (L e : Bits) : Bool :=
  anyF fstEqRaw (firstFrame e) L && anyF fstEqRaw (afterFrame e) L

-- Test whether the lower corner of x is below the upper corner of y in both coordinates.
private def crosses (x y : Bits) : Bool :=
  let a := firstFrame (afterFrame x)
  let b := afterFrame (afterFrame y)
  !decide (decodeNat (firstFrame b) < decodeNat (firstFrame a)) &&
    !decide (decodeNat (afterFrame b) < decodeNat (afterFrame a))

private def compareBoxes (c y : Bits) : Bool :=
  let x := afterFrame c
  let step := stepOkRaw (firstFrame c)
  (step (firstFrame x) (firstFrame y) || step (firstFrame y) (firstFrame x)) ==
    (crosses x y && crosses y x)

private def against (c x : Bits) : Bool :=
  allF compareBoxes (delimit (firstFrame c) ++ x) (afterFrame c)

private def verify (q : Bits × Bits) : Bool :=
  let E := firstFrame (afterFrame q.1)
  let K := afterFrame (afterFrame q.1)
  let L := afterFrame q.2
  gcCheck q.1 (firstFrame q.2) && (bitDecode (α := Cert) q.2).isSome &&
    decide (0 < decodeNat K) && !decide (decodeNat (firstFrame q.1) < decodeNat K) &&
    allF covers L E && allF against (delimit E ++ L) L

private theorem crosses_eq {x y : Bits} {a b : Row}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    crosses x y = decide (a.2.1 ≤ b.2.2) := by
  obtain ⟨hx₁, hx₂⟩ := decode_pair_fields (decode_pair_fields (decode_pair_fields hx).2).1
  obtain ⟨hy₁, hy₂⟩ := decode_pair_fields (decode_pair_fields (decode_pair_fields hy).2).2
  rw [Bool.eq_iff_iff]
  simp only [crosses, Option.some.inj hx₁, Option.some.inj hx₂, Option.some.inj hy₁,
    Option.some.inj hy₂, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    decide_eq_true_eq, Prod.le_def]

private theorem table_iff {e l : Bits} {E : List Pair} {L : List Row}
    (he : bitDecode e = some E) (hl : bitDecode l = some L) :
    (allF covers l e && allF against (delimit e ++ l) l) = true ↔ Model E L := by
  have key (k : Bits) : anyF fstEqRaw k l = L.any fun a => decide (decodeNat k = a.1) := by
    refine anyF_decode hl fun x a hx => ?_
    rw [fstEqRaw, Option.some.inj (decode_pair_fields hx).1, decide_eq_decide, eq_comm]
  have cov (p : Bits) (d : Pair) (hd : bitDecode p = some d) : covers l p =
      (L.any (fun a => decide (d.1 = a.1)) && L.any fun a => decide (d.2 = a.1)) := by
    obtain ⟨hu, hv⟩ := decode_pair_fields hd
    rw [covers, key, key, Option.some.inj hu, Option.some.inj hv]
  have h (x : Bits) (a : Row) (hx : bitDecode x = some a) :
      against (delimit e ++ l) x = (L.all fun b =>
        (stepOk E a.1 b.1 || stepOk E b.1 a.1) ==
        (decide (a.2.1 ≤ b.2.2) && decide (b.2.1 ≤ a.2.2))) := by
    simp only [against, firstFrame_delimit, afterFrame_delimit]
    apply allF_decode hl
    intro y b hy
    simp only [compareBoxes, firstFrame_delimit, afterFrame_delimit, crosses_eq hx hy,
      crosses_eq hy hx, stepOkRaw_eq he, Option.some.inj (decode_pair_fields hx).1,
      Option.some.inj (decode_pair_fields hy).1]
  have link (u v : ℕ) : (stepOk E u v || stepOk E v u) = true ↔ u = v ∨ listed E u v := by
    simp only [stepOk, DAdj, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, listed]
    grind
  have beq (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
    rw [beq_iff_eq, Bool.eq_iff_iff]
  rw [allF_decode he cov, allF_decode hl h]
  simp only [Model, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq, link,
    decide_eq_true_eq]

private theorem verify_iff {x w : Bits} {n K : ℕ} {E C : List Pair} {L : List Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some (C, L)) :
    verify (x, w) = true ↔ ok n K E C = true ∧ (0 < K ∧ K ≤ n) ∧ Model E L := by
  obtain ⟨hn, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hc, hl⟩ := decode_pair_fields hw
  simp only [verify, gcCheck, hx, hc, hw, Option.isSome_some, Bool.and_true,
    Option.some.inj hn, Option.some.inj hk, Bool.and_assoc, table_iff he hl,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    and_assoc]

/-! ### Polynomial time -/

private theorem polyCompare : IsPolyTime fun s => compareBoxes (firstFrame s) (afterFrame s) := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have le {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => crosses (x s) (y s) := by
    have a := (hx.comp g).comp f
    have b := (hy.comp g).comp g
    exact combine Bool.and (polyNotB (polyNatLt (b.comp f) (a.comp f)))
      (polyNotB (polyNatLt (b.comp g) (a.comp g)))
  have step {x y : Bits → Bits} (hx : IsPolyTime x) (hy : IsPolyTime y) :
      IsPolyTime fun s => stepOkRaw (firstFrame (firstFrame s)) (firstFrame (x s))
        (firstFrame (y s)) :=
    combine Bool.or (polyNatEq (hx.comp f) (hy.comp f))
      (polyAnyF polyPairEqRaw (polyPack (hx.comp f) (hy.comp f)) (f.comp f))
  have x := f.comp g
  exact combine (· == ·) (combine Bool.or (step x g) (step g x))
    (combine Bool.and (le x g) (le g x))

private theorem polyVerify : IsPolyTime verify := by
  have f := polyFirstFrame
  have g := polyAfterFrame
  have body : IsPolyTime fun s => against (firstFrame s) (afterFrame s) :=
    polyAllF polyCompare (polyPack (f.comp f) g) (f.comp g)
  have unframe : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := f.comp unframe
  have w := g.comp unframe
  have E := (x.comp g).comp f
  have K := (x.comp g).comp g
  have L := w.comp g
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have cert : PolyDecodable Cert := polyDecodable_prod (polyDecodable_list pair)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod pair pair)))
  have color := (polyPair x (w.comp f)).comp isPolyTime_gcCheck
  have pos := polyNatLt (polyConst []) K
  have bounds := combine Bool.and (combine Bool.and (combine Bool.and color (cert _ w)) pos)
    (polyNotB (polyNatLt (x.comp f) K))
  have search := polyFstEqRaw f g
  have cover : IsPolyTime fun s => covers (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyAnyF search (g.comp f) f) (polyAnyF search (g.comp g) f)
  have all := combine Bool.and (combine Bool.and bounds (polyAllF cover L E))
    (polyAllF body (polyPack E L) L)
  refine polyFromRaw all fun ⟨a, b⟩ => ?_
  change verify (unframeBits (firstFrame (delimit (bitEncode a) ++ bitEncode b)),
    unframeBits (afterFrame (delimit (bitEncode a) ++ bitEncode b))) = _
  simp only [firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-- **GRAPH K-COLORABILITY ON GRAPHS OF BOXICITY AT MOST 2 belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringBoxicityTwo_mem_NP :
    graphColoringBoxicityTwoDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 512 * (Polynomial.X + 1) ^ 3, verify, polyVerify, fun x => ?_⟩
  unfold graphColoringBoxicityTwoDec
  cases hx : bitDecode (α := GraphColoringInstance) x with
  | none => simp [verify, gcCheck, hx]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨C, L, hc, hm, hb⟩ := certificate hx hw hf
      exact ⟨bitEncode (C, L), by simpa using hb,
        (verify_iff hx (bitDecode_bitEncode _)).mpr ⟨hc, hw.2.1, hm⟩⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c =>
        obtain ⟨C, L⟩ := c
        obtain ⟨hc, hk, hm⟩ := (verify_iff hx hw).mp h
        obtain ⟨hg, hf⟩ := GraphColoring.Verification.sound hc
        exact ⟨⟨hg, hk, realize n hm⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.GraphColoringBoxicityTwo
