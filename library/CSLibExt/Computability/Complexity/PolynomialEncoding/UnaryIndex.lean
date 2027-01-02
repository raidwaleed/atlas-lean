/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time loops and lookups with unary indices

An index is the length of a bit string. A loop can therefore take its bound from any
polynomial-time string map, and its body can use the index to look up a pair of natural
numbers in a framed list. Neither operation assumes a bound on a number read in binary.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.MaximumLeafSpanningTree (inListRaw pairEqRaw pairEqRaw_eq)

/-- A unary range can be traversed in polynomial time with a fixed list of tags at each
index, provided the body for each tag runs in polynomial time. -/
public theorem polyFlatMapRangeProduct {α : Type*} (ts : List α) {g : List Bool → List Bool}
    (hg : IsPolyTime g) (f : List Bool → ℕ × α → List Bool)
    (hf : ∀ t, IsPolyTime fun s => f (firstFrame s) ((afterFrame s).length, t)) :
    IsPolyTime fun x => ((List.range (g x).length).product ts).flatMap (f x) := by
  simp only [List.product, List.flatMap_assoc, List.flatMap_map]
  have hi : IsPolyTime (fun x : List Bool => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  refine polyRange (f := fun x i => ts.flatMap fun t => f x (i, t)) ?_ hi hg
  induction ts with
  | nil => exact polyConst []
  | cons t ts ih => exact polyAppend (hf t) ih

/-- Search a framed list of pairs of natural numbers for the ordered pair `(i, j)`.
In particular, searching for an edge in one direction does not test its reverse. -/
public def containsPair (es : List Bool) (i j : ℕ) : Bool :=
  inListRaw es (bitEncode (i, j))

/-- Searching the canonical encoding of a pair list agrees with membership in that list. -/
public theorem containsPair_iff (es : List (ℕ × ℕ)) (i j : ℕ) :
    containsPair (bitEncode es) i j = true ↔ (i, j) ∈ es := by
  unfold containsPair inListRaw
  rw [anyF_decode (Q := fun e => decide ((i, j) = e)) (bitDecode_bitEncode es)
    (fun _ _ h => pairEqRaw_eq (bitDecode_bitEncode (i, j)) h)]
  simp

/-- Searching for two unary indices in a framed pair list takes polynomial time when
all three input strings are computed in polynomial time. -/
public theorem polyContainsPair {es i j : List Bool → List Bool} (he : IsPolyTime es)
    (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun x => containsPair (es x) (i x).length (j x).length := by
  apply polyAnyF (P := pairEqRaw) _
    (polyPack (PolyCount.length hi).binary (PolyCount.length hj).binary) he
  exact IsPolyTime.combine Bool.and
    (polyNatEq (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (polyNatEq (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame))

end Cslib.Complexity.PolynomialEncoding.FrameLoop
