/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentSetTwoDirDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.IndependentSetBZeroCPGMemNP
import CSLibExt.Complexity.NPComplete.IndependentSetBoxicityTwoMemNP
import CSLibExt.Complexity.NPComplete.IntervalGraphCompletionLineGraphsMemNP
import CSLibExt.Complexity.NPComplete.TwoDirRecognitionMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Analysis.Convex.Segment

/-!
# INDEPENDENT SET on 2-DIR graphs belongs to NP

A horizontal or vertical segment is the closed box spanned by its two endpoints, so a 2-DIR
representation is a rectangle model whose rectangles are non-degenerate segments. The certificate
is the one of `IndependentSetBoxicityTwoMemNP`: a row `((v, slot), (lo, hi))` for each endpoint
`v` of an input edge, with natural corners. The verifier runs that module's verifier and also
checks that every row's box `(lo, hi)` is a horizontal or vertical segment with `lo ≠ hi`.

A vertex without a row is isolated. All such vertices join the independent set and get pairwise
disjoint horizontal unit segments at heights above every listed segment; the segments with
natural endpoints give a 2-DIR representation by
`TwoDirRecognition.isTwoDir_of_gridSegments`. Conversely, ranking the x-coordinates and the
y-coordinates of the endpoints separately (`IntervalGraphCompletionLineGraphs.ranks`) keeps every
comparison between coordinates of the same axis, hence which segments meet and which coordinates
are equal, and keeps every coordinate below `2 * n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open IndependentSetBZeroCPG (Row Bits touch row proper proper_iff touch_iff Listed Small)
open IndependentSetBoxicityTwo (Valid pairOk pairOk_iff)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)
open TwoDirRecognition (IsAxisSegment toPoint segPoints)

/-! ### Horizontal and vertical segments are boxes -/

-- One coordinate of a point of the segment from `x` to `y`: exactly the values between them.
private theorem between {x y z : ℝ} :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = x + t * (y - x)) ↔ min x y ≤ z ∧ z ≤ max x y := by
  change _ ↔ z ∈ Set.uIcc x y
  rw [← segment_eq_uIcc, segment_eq_image']
  simp only [Set.mem_image, Set.mem_Icc, smul_eq_mul]
  constructor
  · rintro ⟨t, h₀, h₁, rfl⟩
    exact ⟨t, ⟨h₀, h₁⟩, rfl⟩
  · rintro ⟨t, ⟨h₀, h₁⟩, rfl⟩
    exact ⟨t, h₀, h₁, rfl⟩

-- A segment of the plane with a constant coordinate is the box spanned by its endpoints.
private theorem axisSegment_eq_Icc {a b : ℝ × ℝ} (h : a.2 = b.2 ∨ a.1 = b.1) :
    SimpleGraph.Segment a b = Set.Icc (a ⊓ b) (a ⊔ b) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  ext ⟨p₁, p₂⟩
  simp only [SimpleGraph.Segment, Set.mem_ofPred_eq, Set.mem_Icc, Prod.mk_le_mk, Prod.mk_inf_mk,
    Prod.mk_sup_mk]
  rcases h with h | h <;> dsimp only at h <;> subst h <;>
    simp only [inf_idem, sup_idem, sub_self, mul_zero, add_zero]
  · constructor
    · rintro ⟨t, h₀, h₁, h₂, h₃⟩
      obtain ⟨hl, hu⟩ := between.mp ⟨t, h₀, h₁, h₂⟩
      exact ⟨⟨hl, h₃.ge⟩, hu, h₃.le⟩
    · rintro ⟨⟨hl, h₃⟩, hu, h₄⟩
      obtain ⟨t, h₀, h₁, h₂⟩ := between.mpr ⟨hl, hu⟩
      exact ⟨t, h₀, h₁, h₂, le_antisymm h₄ h₃⟩
  · constructor
    · rintro ⟨t, h₀, h₁, h₂, h₃⟩
      obtain ⟨hl, hu⟩ := between.mp ⟨t, h₀, h₁, h₃⟩
      exact ⟨⟨h₂.ge, hl⟩, h₂.le, hu⟩
    · rintro ⟨⟨h₂, hl⟩, h₃, hu⟩
      obtain ⟨t, h₀, h₁, h₄⟩ := between.mpr ⟨hl, hu⟩
      exact ⟨t, h₀, h₁, le_antisymm h₃ h₂, h₄⟩

-- Two boxes with ordered corners meet exactly when each lower corner lies below the other upper
-- corner.
private theorem Icc_meet {α : Type} [Lattice α] {a b c d : α} (hab : a ≤ b) (hcd : c ≤ d) :
    (Set.Icc a b ∩ Set.Icc c d).Nonempty ↔ a ≤ d ∧ c ≤ b := by
  rw [Set.Icc_inter_Icc, Set.nonempty_Icc, sup_le_iff, le_inf_iff, le_inf_iff]
  tauto

/-! ### The verifier -/

-- The row `r` holds a horizontal or vertical segment.
private def segRaw (_ r : Bits) : Bool := proper (row r).2

-- The verifier of `IndependentSetBoxicityTwoMemNP`, with every row's box a segment.
private def verify (q : Bits × Bits) : Bool :=
  IndependentSetBoxicityTwo.verify q && allF segRaw q.2 q.2

private theorem polyVerify : IsPolyTime verify := by
  have hUnframe : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hUnframe
  have hw := polyAfterFrame.comp hUnframe
  obtain ⟨-, -, r₁, r₂, r₃, r₄⟩ := IndependentSetBoxicityTwo.polyFields polyAfterFrame
  have hSeg : IsPolyTime fun b => segRaw (firstFrame b) (afterFrame b) :=
    combine Bool.or (combine Bool.and (polyNatEq r₁ r₃) (polyNatLt r₂ r₄))
      (combine Bool.and (polyNatEq r₂ r₄) (polyNatLt r₁ r₃))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
    (combine Bool.and (combine Bool.and (IndependentSetBoxicityTwo.polyInstanceOk hx)
      (IndependentSetBoxicityTwo.polyRowsOk hx hw)) (polyAllF hSeg hw hw)) fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify, IndependentSetBoxicityTwo.verify]

private theorem verify_iff {x w : Bits} {n K : ℕ} {E : List (ℕ × ℕ)} {rs : List Row}
    (hx : bitDecode x = some (n, E, K)) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ Valid (n, E, K) rs ∧ ∀ r ∈ rs, proper r.2 = true := by
  rw [verify, Bool.and_eq_true, IndependentSetBoxicityTwo.verify_iff hx hw,
    allF_decode hw (Q := fun r => proper r.2) fun b r hb => by
      rw [segRaw, IndependentSetBZeroCPG.row_eq hb]]
  simp only [List.all_eq_true]

/-! ### Soundness -/

-- The segment of the vertex `u`: the box of its first row, or without a row the horizontal unit
-- segment at height `top + u`.
private def place (rs : List Row) (top u : ℕ) : IndependentSetBZeroCPG.Seg :=
  match rs.find? fun r => r.1.1 == u with
  | some r => r.2
  | none => ((0, top + u), (1, top + u))

private theorem place_of_listed {rs : List Row} {u : ℕ} (top : ℕ) (h : Listed rs u) :
    ∃ r ∈ rs, r.1.1 = u ∧ place rs top u = r.2 := by
  cases hf : rs.find? (fun r => r.1.1 == u) with
  | none =>
    obtain ⟨r, hr, rfl⟩ := h
    simpa using List.find?_eq_none.mp hf r hr
  | some r =>
    exact ⟨r, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf,
      by simp [place, hf]⟩

private theorem place_of_unlisted {rs : List Row} {u : ℕ} (top : ℕ) (h : ¬Listed rs u) :
    place rs top u = ((0, top + u), (1, top + u)) := by
  have hf : rs.find? (fun r => r.1.1 == u) = none :=
    List.find?_eq_none.mpr fun r hr hu => h ⟨r, hr, (beq_iff_eq.mp hu).symm⟩
  simp [place, hf]

private theorem sound {n K : ℕ} {E : List (ℕ × ℕ)} {rs : List Row} (h : Valid (n, E, K) rs)
    (hs : ∀ r ∈ rs, proper r.2 = true) :
    WellFormed (n, E, K) ∧ TriangleFreeIndependentSetFeasible (n, E, K) := by
  obtain ⟨⟨hw, -, hk, hkn⟩, hf⟩ := IndependentSetBoxicityTwo.sound h
  refine ⟨⟨hw, ?_, hk, hkn⟩, hf⟩
  obtain ⟨-, -, -, he, hr⟩ := h
  -- Every listed segment lies below height `top`.
  obtain ⟨top, below⟩ : ∃ top, ∀ r ∈ rs, r.2.2.2 < top :=
    ⟨(rs.map fun r => r.2.2.2).sum + 1, fun r h =>
      Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem h))⟩
  have shape (u : ℕ) : proper (place rs top u) = true := by
    by_cases hu : Listed rs u
    · obtain ⟨r, hm, -, hp⟩ := place_of_listed top hu
      exact hp ▸ hs r hm
    · rw [place_of_unlisted top hu]
      simp [proper]
  have ends {u v : Fin n} (ha : (Graph (n, E, K)).Adj u v) : Listed rs u ∧ Listed rs v := by
    rcases ha.2 with ha | ha
    · exact he _ ha
    · exact (he _ ha).symm
  -- The segment of an unlisted vertex lies above all listed segments and at a height of its own.
  have high {u v : ℕ} (huv : u ≠ v) (hu : ¬Listed rs u) :
      ¬(Set.Icc (place rs top u).1 (place rs top u).2 ∩
        Set.Icc (place rs top v).1 (place rs top v).2).Nonempty := by
    rintro ⟨z, ⟨hz₁, hz₂⟩, hz₃, hz₄⟩
    rw [place_of_unlisted top hu] at hz₁ hz₂
    have h₁ := (Prod.le_def.mp hz₁).2
    have h₂ := (Prod.le_def.mp hz₂).2
    have h₃ := (Prod.le_def.mp hz₃).2
    have h₄ := (Prod.le_def.mp hz₄).2
    dsimp only at h₁ h₂
    by_cases hv : Listed rs v
    · obtain ⟨r, hm, -, hp⟩ := place_of_listed top hv
      have := below r hm
      rw [hp] at h₄
      omega
    · rw [place_of_unlisted top hv] at h₃ h₄
      dsimp only at h₃ h₄
      omega
  refine TwoDirRecognition.isTwoDir_of_gridSegments (fun u => place rs top u.val)
    (fun u => (proper_iff _).mp (shape u.val)) fun u v huv => ?_
  by_cases hu : Listed rs u.val
  · by_cases hv : Listed rs v.val
    · obtain ⟨r, hrm, hru, hrp⟩ := place_of_listed top hu
      obtain ⟨s, hsm, hsv, hsp⟩ := place_of_listed top hv
      have hp := (hr r hrm).2.2 s hsm
      rw [pairOk_iff (by rw [hru, hsv]; exact Fin.val_ne_of_ne huv), hru, hsv,
        IndependentSetBZeroCPG.linked_iff (i := (n, E, K)) huv] at hp
      rw [← touch_iff (shape u.val) (shape v.val), hrp, hsp]
      exact hp.1.symm
    · refine iff_of_false (fun ha => hv (ends ha).2) fun hm => ?_
      rw [Set.inter_comm] at hm
      exact high (Fin.val_ne_of_ne huv.symm) hv hm
  · exact iff_of_false (fun ha => hu (ends ha).1) (high (Fin.val_ne_of_ne huv) hu)

/-! ### Completeness and the certificate size -/

private theorem complete {n K : ℕ} {E : List (ℕ × ℕ)} (hw : WellFormed (n, E, K))
    (hf : TriangleFreeIndependentSetFeasible (n, E, K)) :
    ∃ rs : List Row, (Valid (n, E, K) rs ∧ ∀ r ∈ rs, proper r.2 = true) ∧
      rs.length = 2 * E.length ∧ ∀ r ∈ rs, Small n r := by
  obtain ⟨he, ⟨rep, hax, hadj⟩, hk, hkn⟩ := hw
  obtain ⟨s, hs, hind⟩ := hf
  obtain ⟨f, hfn, hfs, hfi⟩ := IndependentSetBZeroCPG.slots s hk hs
  -- The box spanned by each segment, with its corner coordinates ranked on each axis.
  let lo (v : Fin n) := toPoint (rep v).1 ⊓ toPoint (rep v).2
  let hi (v : Fin n) := toPoint (rep v).1 ⊔ toPoint (rep v).2
  have hlh (v : Fin n) : lo v ≤ hi v := inf_le_sup
  have hbox (v : Fin n) : segPoints (rep v) = Set.Icc (lo v) (hi v) := by
    rw [show segPoints (rep v) = SimpleGraph.Segment (toPoint (rep v).1) (toPoint (rep v).2)
      from rfl]
    exact axisSegment_eq_Icc (hax v).2
  obtain ⟨rx, hrx, hx⟩ :=
    IntervalGraphCompletionLineGraphs.ranks (fun v => (lo v).1) (fun v => (hi v).1)
  obtain ⟨ry, hry, hy⟩ :=
    IntervalGraphCompletionLineGraphs.ranks (fun v => (lo v).2) (fun v => (hi v).2)
  have ex (u v : Fin n) : rx (lo u).1 ≤ rx (hi v).1 ↔ (lo u).1 ≤ (hi v).1 :=
    hx u v _ (by simp) _ (by simp)
  have ex' (u v : Fin n) : rx (hi u).1 ≤ rx (lo v).1 ↔ (hi u).1 ≤ (lo v).1 :=
    hx u v _ (by simp) _ (by simp)
  have ey (u v : Fin n) : ry (lo u).2 ≤ ry (hi v).2 ↔ (lo u).2 ≤ (hi v).2 :=
    hy u v _ (by simp) _ (by simp)
  have ey' (u v : Fin n) : ry (hi u).2 ≤ ry (lo v).2 ↔ (hi u).2 ≤ (lo v).2 :=
    hy u v _ (by simp) _ (by simp)
  let box (v : Fin n) : IndependentSetBZeroCPG.Seg :=
    ((rx (lo v).1, ry (lo v).2), (rx (hi v).1, ry (hi v).2))
  have hproper (v : Fin n) : proper (box v) = true := by
    rw [proper_iff]
    obtain ⟨hne, h⟩ := hax v
    rcases h with h | h
    · have hlt : (lo v).1 < (hi v).1 :=
        inf_lt_sup.mpr fun h' => hne (Prod.ext h' h)
      have heq : (lo v).2 = (hi v).2 := by
        simp only [lo, hi, Prod.snd_inf, Prod.snd_sup, h, inf_idem, sup_idem]
      have hr : rx (lo v).1 < rx (hi v).1 := lt_of_not_ge fun h' => hlt.not_ge ((ex' v v).mp h')
      exact ⟨Prod.lt_iff.mpr (Or.inl ⟨hr, by simp [box, heq]⟩), Or.inr (by simp [box, heq])⟩
    · have hlt : (lo v).2 < (hi v).2 :=
        inf_lt_sup.mpr fun h' => hne (Prod.ext h h')
      have heq : (lo v).1 = (hi v).1 := by
        simp only [lo, hi, Prod.fst_inf, Prod.fst_sup, h, inf_idem, sup_idem]
      have hr : ry (lo v).2 < ry (hi v).2 := lt_of_not_ge fun h' => hlt.not_ge ((ey' v v).mp h')
      exact ⟨Prod.lt_iff.mpr (Or.inr ⟨by simp [box, heq], hr⟩), Or.inl (by simp [box, heq])⟩
  have hb (v : Fin n) : (box v).1 ≤ (box v).2 := ((proper_iff _).mp (hproper v)).1.le
  have meet (u v : Fin n) (huv : u ≠ v) :
      touch (box u) (box v) = true ↔ (Graph (n, E, K)).Adj u v := by
    rw [touch_iff (hproper u) (hproper v), Icc_meet (hb u) (hb v), hadj u v huv, hbox, hbox,
      Icc_meet (hlh u) (hlh v), Prod.le_def, Prod.le_def, Prod.le_def, Prod.le_def]
    exact and_congr (and_congr (ex u v) (ey u v)) (and_congr (ex v u) (ey v u))
  -- Two rows per edge, one for each endpoint.
  let R (a : ℕ) : Row :=
    if h : a < n then ((a, f ⟨a, h⟩), box ⟨a, h⟩) else ((a, 0), box ⟨0, hk.trans_le hkn⟩)
  have hR (v : Fin n) : R v.val = ((v.val, f v), box v) := by simp [R, v.isLt]
  let rs := E.flatMap fun e => [R e.1, R e.2]
  have mem₁ {e : ℕ × ℕ} (h : e ∈ E) : R e.1 ∈ rs := List.mem_flatMap.mpr ⟨e, h, by simp⟩
  have mem₂ {e : ℕ × ℕ} (h : e ∈ E) : R e.2 ∈ rs := List.mem_flatMap.mpr ⟨e, h, by simp⟩
  have rows {r : Row} (hr : r ∈ rs) : ∃ v : Fin n, r = ((v.val, f v), box v) := by
    obtain ⟨e, hm, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨h₁, h₂, -⟩ := he.2 e hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨⟨e.1, h₁⟩, hR ⟨e.1, h₁⟩⟩
    · exact ⟨⟨e.2, h₂⟩, hR ⟨e.2, h₂⟩⟩
  refine ⟨rs, ⟨⟨he, hk, hkn, fun e h => ?_, fun r hr => ?_⟩, fun r hr => ?_⟩, ?_, fun r hr => ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := he.2 e h
    exact ⟨⟨_, mem₁ h, by rw [hR ⟨e.1, h₁⟩]⟩, ⟨_, mem₂ h, by rw [hR ⟨e.2, h₂⟩]⟩⟩
  · obtain ⟨u, rfl⟩ := rows hr
    refine ⟨(IndependentSetBoxicityTwo.ordered_iff _).mpr (Prod.le_def.mp (hb u)), hfn u,
      fun t ht => ?_⟩
    obtain ⟨v, rfl⟩ := rows ht
    by_cases huv : u = v
    · subst huv
      simp [pairOk]
    rw [pairOk_iff (Fin.val_ne_of_ne huv), IndependentSetBZeroCPG.linked_iff (i := (n, E, K)) huv]
    exact ⟨meet u v huv, hfi u v huv, fun ha hu hv => hind ((hfs u).mp hu) ((hfs v).mp hv) huv ha⟩
  · obtain ⟨u, rfl⟩ := rows hr
    exact hproper u
  · simp [rs, List.length_flatMap, mul_comm]
  · obtain ⟨u, rfl⟩ := rows hr
    exact ⟨u.isLt, hfn u, (hrx u).1, (hry u).1, (hrx u).2, (hry u).2⟩

/-- **INDEPENDENT SET on 2-DIR graphs belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem independentSetTwoDir_mem_NP :
    independentSetTwoDirDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 64 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TriangleFreeIndependentSetInstance) x with
  | none =>
    simp [independentSetTwoDirDec, hx, verify, IndependentSetBoxicityTwo.verify,
      IndependentSetBoxicityTwo.instanceOk]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [independentSetTwoDirDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, h, hl, hb⟩ := complete hw hf
      exact ⟨bitEncode rs, IndependentSetBZeroCPG.certificate_length hx hl hb,
        (verify_iff hx (bitDecode_bitEncode rs)).mpr h⟩
    · rintro ⟨w, -, h⟩
      have hd : (bitDecode (α := List Row) w).isSome := by
        simp only [verify, IndependentSetBoxicityTwo.verify, IndependentSetBoxicityTwo.rowsOk,
          Bool.and_eq_true] at h
        exact h.1.2.1.1
      obtain ⟨rs, hr⟩ := Option.isSome_iff_exists.mp hd
      obtain ⟨h₁, h₂⟩ := (verify_iff hx hr).mp h
      exact sound h₁ h₂

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoDir
