/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ZeroForcingNumberHardness
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

namespace MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

open Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec zeroForcingNumberDec :=
  satDec_polyManyOneRed_zeroForcingNumber

-- The empty graph with parameter zero is a yes-instance, unlike the sentinel parameter one.
example : zeroForcingNumberDec (convertGraph target (encodeKG 0 0 [])) = true := by
  rw [← convert_correct target rfl target_correct (by rfl), vertexCoverDec,
    kgDec_encodeKG_eq_true]
  exact ⟨rfl, ∅, rfl, fun i => Fin.elim0 i⟩

example : zeroForcingNumberDec (convertGraph target noKG) = false := by
  rw [noKG, ← convert_correct target rfl target_correct (by rfl)]
  exact vertexCoverDec_noKG

-- A single edge makes the zero vertex-cover budget insufficient.
example : zeroForcingNumberDec (convertGraph target (encodeKG 0 2 [true])) = false := by
  rw [← convert_correct target rfl target_correct (by rfl), Bool.eq_false_iff, ne_eq,
    vertexCoverDec, kgDec_encodeKG_eq_true]
  rintro ⟨_, C, hc, hC⟩
  have h := hC (v := 0) (w := 1) ⟨by decide, rfl⟩
  simp [Finset.card_eq_zero.mp hc] at h

-- A missing unary separator leaves no suffix, while two adjacent separators encode a zero.
example : front [true, true] = [true, true] ∧ rest [true, true] = [] := by decide

example : front (rest [true, false, false, true]) = [] ∧
    rest (rest [true, false, false, true]) = [true] := by decide

-- Ordered lookup and undirected adjacency differ on reversed pairs and loops.
example :
    let es := BitstringEncoding.bitEncode ([(0, 1), (2, 2)] : List (ℕ × ℕ))
    hit es 1 0 = false ∧ linked es 1 0 = true ∧ hit es 2 2 = true ∧ linked es 2 2 = false := by
  decide

-- An incomplete frame cannot witness an edge.
example : linked [true] 0 1 = false := by decide

end MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber
